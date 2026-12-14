"""Posting queue of the panel (tab Postagem): videos go to Facebook Pages and to the Instagram accounts
linked to them, through Meta's Graph API.

Videos come in four ways: sent from the panel, dropped in output/postagem/entrada (moved in), copied from
the Google Drive folder (one subfolder per Page: the Page is the destination and <video>.txt or _legenda.txt
the caption; the file stays in Drive), or picked up when the panel makes a new one (clonagem, tela
dividida, clickbait). Each item has a caption, destinations
("fb:<page id>" / "ig:<page id>") and a time. Facebook more than NATIVO_MIN_S ahead is scheduled at Meta
right away (it goes out even with this PC off); everything else is posted by the worker here when the
time comes, so the panel has to be open then.

Files in output/postagem/: fila.json (queue + settings), contas.json (page tokens; never sent to the page),
videos/ (the queue's own copies), entrada/ (watched folder), _lixeira/ (removed items).
"""
import copy
import hashlib
import http.client
import json
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from collections import Counter
from datetime import datetime, timedelta
from pathlib import Path
from statistics import median
from urllib.parse import unquote, urlencode

import idiomas
import persistencia
import roleta
from idiomas import IDIOMAS

ROOT = Path(__file__).resolve().parents[2]  # flowkit/
OUTPUT = ROOT / "output"
DIR = Path(os.environ.get("POSTAGEM_DIR") or OUTPUT / "postagem")
VIDEOS, ENTRADA, LIXEIRA = DIR / "videos", DIR / "entrada", DIR / "_lixeira"
FILA_FILE, CONTAS_FILE = DIR / "fila.json", DIR / "contas.json"
ROLETA_FILE = DIR / "roleta.json"  # copy of the "Roleta de Paginas" artifact database
# overridable so a fake Graph server can stand in during tests
GRAPH = os.environ.get("POSTAGEM_GRAPH", "https://graph.facebook.com").rstrip("/")
GRAPH_VIDEO = os.environ.get("POSTAGEM_GRAPH_VIDEO", "https://graph-video.facebook.com").rstrip("/")
VERSAO = os.environ.get("GRAPH_VERSION", "v24.0")
VIDEO_EXTS = (".mp4", ".mov", ".m4v", ".webm")
NATIVO_MIN_S = 20 * 60      # Meta wants a scheduled post at least 10 min ahead; below this the worker posts it
MAX_FUTURO_S = 29 * 86400   # the shortest limit Meta has for scheduled videos
ESTAVEL_S = 30              # a Kakashi video this fresh may still be being written
ENVIO_INTERVALO_S = 150     # between two sends to Meta: ~24 an hour, never a burst (a burst got the app blocked)
TOKENS_CHECAR_S = 1800      # between two tests of the Page tokens
IG_ESPERA_S = 10            # between two checks of Instagram's processing
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

lock = threading.RLock()
wake = threading.Event()


class Recusa(ValueError):
    """A request the user has to fix (shown as is)."""


class Confirmar(Recusa):
    """27/11/2026: a manual action that breaks a rule the user may still overrule (the same MP4 on another Page, a second
    copy on the Page that day): the page asks and sends it again with "confirmar": true."""


class GraphError(RuntimeError):
    def __init__(self, msg: str, code=None, subcode=None):
        super().__init__(msg)
        self.code = code
        self.subcode = subcode

    @property
    def bloqueio(self) -> bool:
        """Meta cut the app off as a whole (not one Page or one video): nothing can be posted until it lifts."""
        return self.code == 200 and any(s in str(self) for s in ("API access blocked", "Cannot call API for app"))


# ─── Storage ────────────────────────────────────────────────


# 27/11/2026 (docs/analises/zerum-x-kakashi-contingencias.md, item 0): every state file (fila, contas, roleta, radar,
# repostagem, vendas001) goes through persistencia.py: .tmp + fsync + os.replace, with a .bak of the previous file. A
# broken file comes back from the .bak (the broken one is kept as .corrompido). When neither opens, the file is never
# started empty and written over: it enters protected mode (ESTADO_PROTEGIDO, no writes to it, a Discord alert) and the
# user decides (fix it by hand and restart the panel, or liberar_protecao() to start it empty, keeping the bad copy).
# The .bak is refreshed at most every BAK_INTERVALO_S per file: radar.json is ~5 MB and saved many times per collection,
# and copying it each time doubled the disk writes. The .bak is only read when the main file is broken, which the fsync
# + atomic replace already make rare, so a .bak up to 10 min old is enough.
BAK_INTERVALO_S = 600
LOG_MAX = 500  # lines kept in fila["log"] (40 until 27/11/2026; ~160 bytes each: ~80 KB on a ~230 KB fila.json)
ESTADO_PROTEGIDO: dict | None = None  # None, or {"arquivo", "nome", "erro", "desde", "arquivos": [one per file]}
_protegidos: dict[str, dict] = {}  # normalized path -> {"arquivo", "nome", "erro", "desde", "dono", "relida", ...}
_restaurados: list[str] = []       # files that came back from their .bak, logged and sent to Discord by the worker
_bak_em: dict[str, float] = {}     # normalized path -> when its .bak was last refreshed
_estado_lock = threading.RLock()


def _chave_arq(path) -> str:
    return os.path.normcase(os.path.abspath(str(path)))


def _ler_json(path, default):
    """(data, None) when the file (or its .bak) opened; (copy of default, None) when neither exists; (copy of default,
    error) when it exists but cannot be used. A file that opens with broken JSON comes back from the .bak (persistencia);
    one that cannot even be opened (locked) is left alone: restoring would put an older copy over a good file."""
    p = Path(path)
    bak = persistencia.bak_path_for(p)
    if not p.exists() and not bak.exists():
        return copy.deepcopy(default), None
    erro = ""
    if p.exists():
        raw = None
        for n in range(3):
            try:
                raw = p.read_text(encoding="utf-8")
                break
            except OSError as e:  # Windows: another process holding it for a moment
                erro = f"nao consegui abrir: {e}"
                time.sleep(0.2 * (n + 1))
        if raw is None:
            return copy.deepcopy(default), erro
        try:
            if raw.strip():
                return json.loads(raw), None
            erro = "arquivo vazio"
        except ValueError as e:
            erro = f"JSON quebrado: {e}"
    dados = persistencia.safe_read_json(p, default=None)  # restores from the .bak, keeping the broken one aside
    if dados is not None:
        with _estado_lock:
            _restaurados.append(f"{p.name} ({erro or 'arquivo sumiu'})")
        print(f"[postagem] {p.name} estava estragado ({erro or 'sumiu'}): voltou do .bak", file=sys.stderr)
        return dados, None
    return copy.deepcopy(default), (erro or "o arquivo sumiu") + "; o .bak tambem nao abre"


def _atualizar_flag() -> None:
    global ESTADO_PROTEGIDO
    regs = [{k: r[k] for k in ("arquivo", "nome", "erro", "desde")} for r in _protegidos.values()]
    ESTADO_PROTEGIDO = {**regs[0], "arquivos": regs} if regs else None


def _proteger(path, erro: str, dono: str = "", relida: bool = False) -> None:
    k = _chave_arq(path)
    with _estado_lock:
        if k in _protegidos:
            return
        _protegidos[k] = {"arquivo": str(path), "nome": Path(path).name, "erro": str(erro)[:300],
                          "desde": int(time.time()), "dono": dono, "relida": relida, "avisado": False}
        _atualizar_flag()
    print(f"[postagem] MODO PROTEGIDO: {Path(path).name} nao abre ({erro}). Nada e gravado nele ate voce decidir.",
          file=sys.stderr)


def protegido(path) -> bool:
    return _chave_arq(path) in _protegidos


def ler_estado(path, default, *, dono: str = "", relida: bool = False):
    """Read a state file through _ler_json; a file that exists but neither it nor its .bak opens enters protected mode
    (the default is returned, and _write refuses to write over it). `relida`: the caller reads the file again on every
    use (contas, roleta), so a file fixed by hand leaves protected mode by itself on the next good read."""
    dados, erro = _ler_json(path, default)
    if erro:
        _proteger(path, erro, dono, relida)
    elif relida and (reg := _protegidos.get(_chave_arq(path))) and reg.get("relida"):
        with _estado_lock:
            _protegidos.pop(_chave_arq(path), None)
            _atualizar_flag()
    return dados


def liberar_protecao(arquivo: str | None = None) -> list[str]:
    """The user's call: the protected file(s) (by name or path; None = all) start over from what is in memory (the
    empty default). The bad file is kept as <name>.corrompido.<time> first, so nothing is lost."""
    soltos = []
    with _estado_lock:
        for k, reg in list(_protegidos.items()):
            if arquivo and arquivo not in (reg["nome"], reg["arquivo"]) and _chave_arq(arquivo) != k:
                continue
            p = Path(reg["arquivo"])
            if p.exists():
                try:
                    os.replace(p, p.with_name(f"{p.name}.corrompido.{int(time.time())}"))
                except OSError:
                    pass
            del _protegidos[k]
            soltos.append(reg["nome"])
        _atualizar_flag()
    return soltos


def apagar_estado(path) -> None:
    """Delete a state file on purpose (disconnecting the accounts): its .bak too, or the next read would bring it back."""
    for f in (Path(path), persistencia.bak_path_for(path)):
        f.unlink(missing_ok=True)


def _load(path: Path, default):
    """Read a JSON file (a broken one comes back from its .bak); default when it cannot be used. No protected mode."""
    return _ler_json(path, default)[0]


_gravacao_bloqueada: dict[str, float] = {}


def _write(path: Path, data, indent: int = 2) -> None:
    """Atomic write with fsync and .bak (persistencia). A protected file is never written (logged once a minute)."""
    k = _chave_arq(path)
    if k in _protegidos:
        agora = time.time()
        if agora - _gravacao_bloqueada.get(k, 0) > 60:
            _gravacao_bloqueada[k] = agora
            print(f"[postagem] {Path(path).name} em modo protegido: gravacao ignorada", file=sys.stderr)
        return
    agora = time.time()
    fazer_bak = agora - _bak_em.get(k, 0) >= BAK_INTERVALO_S or not persistencia.bak_path_for(path).exists()
    for tent in range(3):
        try:
            persistencia.atomic_write_json(path, data, indent=indent, backup=fazer_bak)
            break
        except PermissionError:  # Windows: a reader holding the file blocks os.replace for a moment
            if tent == 2:
                raise
            time.sleep(0.2 * (tent + 1))
    if fazer_bak:
        _bak_em[k] = agora


fila = ler_estado(FILA_FILE, {}, dono="postagem")
if not isinstance(fila, dict):  # valid JSON but not the queue: protected as well, never written over
    _proteger(FILA_FILE, "fila.json nao e um objeto JSON", "postagem")
    fila = {}
fila.setdefault("seq", 0)
fila.setdefault("itens", [])
fila.setdefault("log", [])
fila.setdefault("config", {}).setdefault("auto_kakashi", True)
fila["config"].setdefault("destinos_padrao", [])
fila["config"].setdefault("pasta_drive", os.environ.get("POSTAGEM_DRIVE", r"G:\Meu Drive\Postagens"))
fila["config"].setdefault("drive_ig", False)
fila.setdefault("drive_vistos", {})  # path inside the Drive folder -> [size, mtime] already copied
fila["config"].setdefault("horarios_padrao", ["11:00", "14:00", "17:00"])  # posting times of every Page...
if not fila["config"].get("dia_11h"):  # 19/11/2026: the day starts at 11h, so the old 0h/3h/6h start there (once)
    if fila["config"]["horarios_padrao"] == ["00:00", "03:00", "06:00"]:
        fila["config"]["horarios_padrao"] = ["11:00", "14:00", "17:00"]
    fila["config"]["dia_11h"] = True
fila["config"].setdefault("horarios_paginas", {})  # ...unless it has its own: page id -> times
fila["config"].setdefault("rodizio", [])  # page ids the _Rodízio folder shares its videos among
fila["config"].setdefault("avatar_paginas", None)  # avatar number -> page id; None until learned from the history
fila["config"].setdefault("rodizio_cont", {})  # page id -> videos it got from the rotation (breaks ties)
fila["config"].setdefault("limpar_dias", 3)  # posted videos leave the list and this PC after these days
fila["config"].setdefault("sem_agendamento_meta", [])  # page ids where Meta holds SCHEDULED Reels: sent as PUBLISHED at their time
# 27/11/2026: publishing protections from the Zerum comparison (docs/analises/zerum-x-kakashi-publicacao.md). Every rule
# has its key here and is switched off with False / 0 / "" / an empty list, without touching the code.
_cfg0 = fila["config"]
_cfg0.setdefault("envio_incerto", True)        # item 1: a send cut after it went out is "incerto", never sent again blind
_cfg0.setdefault("incertos_travam", 3)         # ...and this many in one Roleta day stop the Page until the next (0 = off)
_cfg0.setdefault("perfis_bloqueados", {})      # profile id -> {desde, msg, nome}: Meta blocked that profile's app (code 200)
_cfg0.setdefault("sem_acesso", {})             # page id -> {desde, motivo, nome}: no usable profile reaches the Page
_cfg0.setdefault("cascata_atraso", True)       # item 19: a video moved to now + 21 min pushes the Page's next ones too
_cfg0.setdefault("rampa_pagina_nova", True)    # item 2: a new Page posts rampa[0] videos on its first day, rampa[1] on the
_cfg0.setdefault("rampa", [1, 2])              # second, then its normal quota...
_cfg0.setdefault("rampa_formatura_views", 1000)  # ...unless one of its new videos already made this many views
_cfg0.setdefault("sem_rampa", [])              # page ids the ramp never applies to
_cfg0.setdefault("md5_entre_paginas", "bloquear")  # item 3: the same MP4 on another Page: "bloquear", "avisar" or ""
_cfg0.setdefault("pagina_morta", {"posts": 14, "mediana": 100})  # item 4: no new videos for a Page this dead ({} = off)
_cfg0.setdefault("uma_copy_por_dia", True)     # item 13: a Phase Page never gets a second copy in a Roleta day
_cfg0.setdefault("variacao_min", 35)           # item 16: +-minutes drawn once per video over its automatic time (0 = off)
_cfg0.setdefault("horario_aprendido", {"ativo": True, "min_posts": 30})  # item 15: times learned from the radar
_cfg0.setdefault("vaga_vazia_rascunho", True)  # item 5: an empty new-video slot of tomorrow takes a ready draft
_cfg0.setdefault("vaga_vazia_antecedencia_h", 12)  # ...once the slot is this close (the day's own video is not coming)
_cfg0.setdefault("ensaio_diario", True)        # item 11: at noon, what "Agendar sugeridos" would schedule tomorrow
_cfg0.setdefault("dm_conferida", {})           # item 7: page id -> "YYYY-MM-DD" the DM automation was checked by hand
_cfg0.setdefault("exigir_dm", False)           # ...and with this on, a Page without it gets no new videos
_cfg0.setdefault("etiqueta_ia", True)          # 09/12/2026: Facebook Reels go out with Meta's AI label (is_ai_generated)
# 27/11/2026 (contingências, item 2): free space on the drive of output/, checked every hour
_cfg0.setdefault("disco_aviso_gb", 5)          # below this, a Discord alert (at most once every 6h)
_cfg0.setdefault("disco_minimo_gb", 1)         # below this, no new video is copied in (Drive, entrada, Kakashi) until freed
fila.setdefault("incertos_dia", {})    # page id -> {"dia": Roleta day, "n": uncertain sends that day} (the radar reads it)
fila.setdefault("paginas_mortas", {})  # page id -> {"desde", "posts", "mediana"} (item 4)
fila.setdefault("md5_paginas", {})     # md5 of a posted MP4 -> {page id: when}: outlives the cleaning of posted items


def _salvar() -> None:
    with lock:
        _write(FILA_FILE, fila)


def _log(msg: str) -> None:
    """Never raises (27/11/2026, contingências item 2): the worker logs its errors here, and a full disk or a locked
    fila.json used to raise again inside the except and kill the thread in silence."""
    try:
        with lock:
            fila["log"] = (fila.get("log", []) + [{"em": int(time.time()), "msg": msg}])[-LOG_MAX:]
            _salvar()
    except Exception as e:
        try:
            print(f"[postagem] log nao gravado ({e}): {msg}", file=sys.stderr)
        except Exception:
            pass


def _item(iid) -> dict | None:
    return next((i for i in fila["itens"] if i["id"] == iid), None)


def contas() -> dict:
    c = ler_estado(CONTAS_FILE, {"paginas": []}, dono="postagem", relida=True)
    return c if isinstance(c, dict) else {"paginas": []}


def _pagina(pid: str) -> dict | None:
    return next((p for p in contas().get("paginas", []) if p["id"] == pid), None)


def _quando_txt(t) -> str:
    return time.strftime("%d/%m %H:%M", time.localtime(t))


def _dentro(base: Path, rel: str) -> Path | None:
    p = (base / rel).resolve()
    return p if base.resolve() in p.parents else None


# ─── Graph API ──────────────────────────────────────────────


def _http(method: str, url: str, data=None, headers=None, timeout=120) -> dict:
    req = urllib.request.Request(url, data=data, method=method, headers=headers or {})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", "replace")
        try:
            err = json.loads(body)["error"]
        except (ValueError, KeyError, TypeError):
            raise GraphError(f"HTTP {e.code}: {body[:300]}") from None
        if err.get("code") == 190:
            raise GraphError("token invalido, incompleto ou vencido: gere outro no Graph API Explorer e conecte "
                             "de novo (1. Contas)", 190) from None
        msg = err.get("error_user_msg") or err.get("message") or body[:300]
        raise GraphError(f"{msg} (codigo {err.get('code')})", err.get("code"), err.get("error_subcode")) from None
    except (urllib.error.URLError, TimeoutError) as e:
        # URLError: the connection failed while it was being made or the request was still going out (DNS, refused,
        # reset while sending), so Meta never got a whole request: code "rede", safe to try again. A timeout (code None)
        # may come after Meta already did it. 27/11/2026: this note used to say such a timeout "stays an error for the
        # user to look at", but the worker retried it by itself 3 times (a possible double post). Now, on the call that
        # publishes, a timeout or a connection cut after the request went out is "incerto" (_publicar) and is never
        # sent again blind (_postar_devidos, _resolver_incertos).
        rede = isinstance(e, urllib.error.URLError) and not isinstance(e.reason, TimeoutError)
        raise GraphError(f"sem conexao com a Meta: {getattr(e, 'reason', e)}", "rede" if rede else None) from None


def _publicar(fn, *args, **kwargs):
    """27/11/2026 (item 1): the one call that makes the post exist (the Reels "finish", the one-shot video upload,
    Instagram's media_publish). Cut after it went out (a timeout waiting for the answer, "Remote end closed connection
    without response", a reset in the middle of the answer), Meta may have posted it: GraphError "incerto". A cut
    while the request was still going out stays "rede" (nothing reached Meta)."""
    try:
        return fn(*args, **kwargs)
    except GraphError as e:
        if e.code is None and str(e).startswith("sem conexao com a Meta"):
            raise GraphError(f"{e} (a resposta da Meta nao chegou)", "incerto") from None
        raise
    except (OSError, http.client.HTTPException, ValueError) as e:  # RemoteDisconnected is an OSError too
        raise GraphError(f"a conexao caiu depois do envio: {e}", "incerto") from None


def graph(method: str, path: str, token: str, **params) -> dict:
    url, auth = f"{GRAPH}/{VERSAO}/{path}", {"Authorization": f"OAuth {token}"}
    if method in ("GET", "DELETE"):
        return _http(method, url + ("?" + urlencode(params) if params else ""), headers=auth)
    return _http("POST", url, urlencode(params).encode(), {**auth, "Content-Type": "application/x-www-form-urlencoded"})


def _pedacos(path: Path, antes=b"", depois=b""):
    yield antes
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            yield chunk
    yield depois


def _rupload(url: str, token: str, path: Path) -> dict:
    """The binary upload Reels (Facebook) and resumable Instagram uploads use."""
    size = path.stat().st_size
    return _http("POST", url, _pedacos(path), {"Authorization": f"OAuth {token}", "offset": "0",
                                               "file_size": str(size), "Content-Length": str(size),
                                               "Content-Type": "application/octet-stream"}, timeout=1800)


def e_reels(info: dict) -> bool:
    return info.get("h", 0) > info.get("w", 0) and 3 <= info.get("dur", 0) <= 90


def _recusou_ia(e: GraphError) -> bool:
    """Meta refused the call because of is_ai_generated itself (an API version that does not know it), not the video."""
    return "is_ai_generated" in str(e) and getattr(e, "code", None) != "incerto"


def fb_reels(pagina: dict, path: Path, legenda: str, quando=None, ia: bool = False) -> dict:
    tok, pid = pagina["token"], pagina["id"]
    r = graph("POST", f"{pid}/video_reels", tok, upload_phase="start")
    vid = r["video_id"]
    up = _rupload(r.get("upload_url") or f"https://rupload.facebook.com/video-upload/{VERSAO}/{vid}", tok, path)
    if up.get("success") is False:
        raise GraphError(f"o envio do arquivo falhou: {up}")
    fim = {"upload_phase": "finish", "video_id": vid, "description": legenda}
    fim.update({"video_state": "SCHEDULED", "scheduled_publish_time": int(quando)} if quando
               else {"video_state": "PUBLISHED"})
    if ia:  # 09/12/2026: Meta's "AI info" label, self-declared on the finish (pedido do usuario: bloqueios sem a etiqueta)
        fim["is_ai_generated"] = "true"
    try:  # start and upload alone publish nothing; the finish does
        try:
            r = _publicar(graph, "POST", f"{pid}/video_reels", tok, **fim)
        except GraphError as e:
            if not (ia and _recusou_ia(e)):
                raise
            # a refused parameter publishes nothing: the same finish again, without the label, and the item says so
            fim.pop("is_ai_generated")
            ia = False
            _log(f"A Meta recusou a etiqueta de IA ({e}); o video foi sem ela · {pagina.get('nome', pid)}")
            r = _publicar(graph, "POST", f"{pid}/video_reels", tok, **fim)
    except GraphError as e:
        e.video_id = vid  # recorded with an uncertain send, for whoever checks it at Meta
        raise
    if not r.get("success"):
        raise GraphError(f"a Meta nao confirmou a publicacao: {r}")
    return {"id": vid, "tipo": "reels", "link": f"https://www.facebook.com/reel/{vid}", "ia": ia}


def fb_video(pagina: dict, path: Path, legenda: str, quando=None) -> dict:
    """Plain Page video (not vertical, or longer than a Reel): one multipart upload."""
    campos = {"description": legenda}
    if quando:
        campos.update(published="false", scheduled_publish_time=str(int(quando)))
    sep = f"----kakashi{time.time_ns()}"
    antes = "".join(f'--{sep}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n' for k, v in campos.items())
    antes += f'--{sep}\r\nContent-Disposition: form-data; name="source"; filename="{path.name}"\r\n'
    antes += "Content-Type: video/mp4\r\n\r\n"
    depois = f"\r\n--{sep}--\r\n".encode()
    antes = antes.encode()
    size = len(antes) + path.stat().st_size + len(depois)
    r = _publicar(_http, "POST", f"{GRAPH_VIDEO}/{VERSAO}/{pagina['id']}/videos", _pedacos(path, antes, depois),
                  {"Authorization": f"OAuth {pagina['token']}", "Content-Type": f"multipart/form-data; boundary={sep}",
                   "Content-Length": str(size)}, timeout=1800)
    return {"id": r["id"], "tipo": "video", "link": f"https://www.facebook.com/watch/?v={r['id']}"}


def ig_reels(pagina: dict, path: Path, legenda: str) -> dict:
    tok, ig = pagina["token"], pagina.get("ig_id")
    if not ig:
        raise GraphError("essa Pagina nao tem Instagram ligado")
    r = graph("POST", f"{ig}/media", tok, media_type="REELS", upload_type="resumable", caption=legenda,
              share_to_feed="true")
    cid = r["id"]
    _rupload(r.get("uri") or f"https://rupload.facebook.com/ig-api-upload/{VERSAO}/{cid}", tok, path)
    for _ in range(90):  # Instagram processes the video before it can be published (up to ~15 min)
        st = graph("GET", cid, tok, fields="status_code,status")
        if st.get("status_code") == "FINISHED":
            break
        if st.get("status_code") in ("ERROR", "EXPIRED"):
            raise GraphError(f"o Instagram recusou o video: {st.get('status') or st.get('status_code')}")
        time.sleep(IG_ESPERA_S)
    else:
        raise GraphError("o Instagram demorou demais para processar o video")
    mid = _publicar(graph, "POST", f"{ig}/media_publish", tok, creation_id=cid)["id"]
    try:
        link = graph("GET", mid, tok, fields="permalink").get("permalink", "")
    except GraphError:
        link = ""
    return {"id": mid, "tipo": "reels", "link": link}


def _enviar(dest: str, pagina: dict, path: Path, legenda: str, info: dict, quando=None, ia: bool = False) -> dict:
    """ia: Meta's AI label. Only the Facebook Reels API takes it (is_ai_generated); a plain Page video and Instagram
    have no such field, so they go without it (the result says "ia": False)."""
    if dest.startswith("ig:"):
        return ig_reels(pagina, path, legenda)
    if e_reels(info):
        return fb_reels(pagina, path, legenda, quando, ia=ia)
    return fb_video(pagina, path, legenda, quando)


# ─── Accounts & AdsPower + API Bulk Setup ───────────────────

FOTOS_PAGINAS = DIR / "fotos_paginas"
IMAGE_EXTS = (".jpg", ".jpeg", ".png", ".webp", ".jfif")
AVATAR_DIR_PADRAO = Path(os.environ.get("AVATAR_DIR", r"C:\Users\diego\Downloads\Avatares -20261018T145532Z-1-001\Avatares"))
AVATAR_DRIVE_PADRAO = Path(os.environ.get("AVATAR_DRIVE_DIR", r"G:\Meu Drive\Non Shop\001\Avatares"))


def _idioma(val) -> str:
    return idiomas.norm(val)


def _mapa_idiomas_avatares() -> dict[str, str]:
    """Avatar number (str) -> 'en' | 'es' | 'de', combining AVATAR_DIR/_idiomas.json and roleta.json."""
    out: dict[str, str] = {}
    S = roleta_dados() or {}
    for avid, a in (S.get("avatares") or {}).items():
        n = roleta.numero_avatar(S, avid)
        if n and roleta.idioma_de(a) != "en":
            out[n] = roleta.idioma_de(a)
    for pasta in (AVATAR_DIR_PADRAO, AVATAR_DRIVE_PADRAO):
        f_id = pasta / "_idiomas.json"
        if f_id.is_file():
            dados = _load(f_id, {})
            if isinstance(dados, dict):
                for k, v in dados.items():
                    ks = str(k).strip().lstrip("0") or "0"
                    if ks.isdigit():
                        out[ks] = _idioma(v)
    return out


def _mapa_fotos_avatares(idioma: str = "en") -> dict[int, Path]:
    """Avatar number -> photo file path, isolated per language (AVATAR_DIR, AVATAR_DIR/es, AVATAR_DIR/de)."""
    fotos: dict[int, Path] = {}
    lang = _idioma(idioma)
    pastas = (
        (AVATAR_DIR_PADRAO / idiomas.AVATAR_SUB[lang], AVATAR_DRIVE_PADRAO.parent / idiomas.AVATAR_DRIVE[lang])
        if lang != "en"
        else (AVATAR_DIR_PADRAO, AVATAR_DRIVE_PADRAO)
    )
    for pasta in pastas:
        if not pasta.is_dir():
            continue
        for f in pasta.iterdir():
            if f.is_file() and f.name.lower().endswith(IMAGE_EXTS):
                m = re.search(r"\d+", f.name)
                if m:
                    fotos[int(m.group())] = f
    return dict(sorted(fotos.items()))


def _perfis_lista(c: dict) -> list[dict]:
    """Connected Facebook profiles (AdsPower accounts). Migrates legacy single token_usuario on the fly."""
    perfis = []
    for pf in (c.get("perfis") or []):
        if isinstance(pf, dict) and pf.get("token_usuario"):
            d = dict(pf)
            d["idioma"] = _idioma(d.get("idioma"))
            d.setdefault("app_id", c.get("app_id", ""))
            d.setdefault("app_secret", c.get("app_secret", ""))
            perfis.append(d)
    if not perfis and c.get("token_usuario"):
        perfis.append({
            "id": c.get("usuario_id") or "principal",
            "nome": c.get("usuario_nome") or "Conta Principal",
            "rotulo": c.get("usuario_rotulo") or "Conta de postagem dos videos",
            "idioma": "en",
            "app_id": c.get("app_id", ""),
            "app_secret": c.get("app_secret", ""),
            "token_usuario": c["token_usuario"],
            "token_vence": c.get("token_vence", 0),
            "longo": bool(c.get("longo", False)),
            "conectado_em": c.get("conectado_em", 0),
        })
    return perfis


def _buscar_paginas(token: str) -> list[dict]:
    try:
        r = graph("GET", "me/accounts", token,
                  fields="id,name,access_token,about,picture{url,is_silhouette},instagram_business_account{id,username}",
                  limit=100)
    except GraphError:
        r = graph("GET", "me/accounts", token, fields="id,name,access_token,instagram_business_account{id,username}",
                  limit=100)
    paginas = []
    for p in r.get("data", []):
        ig = p.get("instagram_business_account") or {}
        pic = (p.get("picture") or {}).get("data") or {}
        item = {"id": p["id"], "nome": p["name"].strip(), "token": p["access_token"],
                "ig_id": ig.get("id", ""), "ig_nome": ig.get("username", "")}
        if "about" in p or pic:
            item["bio"] = (p.get("about") or "").strip()
            item["foto_url"] = pic.get("url", "")
            item["sem_foto"] = bool(pic.get("is_silhouette", False))
        paginas.append(item)
    if not paginas:
        raise Recusa("Esse token nao ve nenhuma Pagina. Gere de novo marcando pages_show_list e autorizando as Paginas.")
    return paginas


def _mesclar_pagina(antiga: dict | None, nova: dict, perfil_id: str = "", rotulo: str = "", idioma: str | None = None, forcar_idioma: bool = False) -> dict:
    """Keep local metadata (configurada, avatar_foto, criada_em, idioma) when refreshing a Page from Meta."""
    base = dict(antiga or {})
    base.update(nova)
    if perfil_id:
        base["perfil_id"] = perfil_id
    if rotulo:
        base["perfil_rotulo"] = rotulo
    if forcar_idioma and idioma:
        base["idioma"] = _idioma(idioma)
    elif idioma and not base.get("idioma"):
        base["idioma"] = _idioma(idioma)
    else:
        base["idioma"] = _idioma(base.get("idioma"))
    if base.get("bio") and not base.get("sem_foto", False):
        base.setdefault("configurada", True)
    return base


def _registrar_novas_sem_sched(novos_ids: list[str]) -> None:
    """New Pages default to direct publishing at the scheduled time so Meta's native scheduler never holds them."""
    if not novos_ids:
        return
    with lock:
        sem_sched = fila["config"].setdefault("sem_agendamento_meta", [])
        mudou = False
        for pid in novos_ids:
            if pid not in sem_sched:
                sem_sched.append(pid)
                mudou = True
        if mudou:
            _salvar()


def _roleta_entrar(paginas: list[dict], antes: set[str]) -> list[str]:
    """A Page that just showed up on Facebook joins the Roleta in Phase 1, as "Adicionar pagina do dia" does there,
    unless the Roleta already has one by that name. The posting queue follows the new Roleta by itself.
    The names are matched against every connected Page, so a new "Vida in natura" is not taken for the
    Roleta's "Vida natural", which already belongs to the connected "Vida natural"."""
    entram = []
    novas = [p for p in paginas if p["id"] not in antes]
    with roleta_lock:
        S = roleta_dados()
        if not S or not novas:
            return []
        casadas = set(roleta.casar_paginas(S, paginas).values())
        ordem = max([p.get("ordem") or 0 for p in S["paginas"].values()] + [0])
        for p in novas:
            if p["id"] in casadas:
                continue
            ordem += 1
            S["paginas"][f"fb{p['id']}"] = {
                "nome": p["nome"], "idioma": _idioma(p.get("idioma")), "fase": 1, "ordem": ordem,
                "criadaEm": datetime.now().date().isoformat(),
                # 27/11/2026: its first posting day (the next Roleta day that has not started), for the ramp (_rampa)
                "primeiroDia": (dia_da_roleta() + timedelta(days=1)).date().isoformat(),
                "formatoFixo": "", "avatarOficial": None, "formatoViral": "", "novoViral": "", "historico": []}
            rep = _rep()
            if rep and hasattr(rep, "metodo_ativo") and rep.metodo_ativo():
                # 13/12/2026 (Método): every Page runs the same model, so a new one enters it from its first day
                S["paginas"][f"fb{p['id']}"].update(modelo="repostagem", repostagemDesde=int(time.time() * 1000))
            entram.append(p["nome"])
        if entram:
            S["alterada_em"] = int(time.time())
            _write(ROLETA_FILE, S)
    return entram


PERFIL_BLOQUEADO_SUB = 5258005  # Meta's subcode for "API access blocked" on one profile's app


def _app_bloqueado(e: Exception) -> bool:
    """Meta blocked the app of one profile (code 200, subcode 5258005 or "API access blocked")."""
    return isinstance(e, GraphError) and e.code == 200 and (
        e.subcode == PERFIL_BLOQUEADO_SUB or "API access blocked" in str(e))


def _perfis_bloqueados_agora(bloqueados: dict[str, tuple[dict, GraphError]], lidos: set[str]) -> None:
    """27/11/2026 (onda 0): since 26/11 every hourly refresh logged "API access blocked (codigo 200)" for the three
    profiles. A profile whose app Meta blocked is recorded in perfis_bloqueados (logged and sent to Discord at most once a
    day); one that answers again leaves it. This never calls _bloquear: the other profiles' apps go on posting."""
    hoje, novos = datetime.now().date().isoformat(), []
    with lock:
        reg = fila["config"].setdefault("perfis_bloqueados", {})
        for pf_id in lidos:
            reg.pop(pf_id, None)
        for pf_id, (pf, e) in bloqueados.items():
            atual = reg.get(pf_id) or {"desde": int(time.time())}
            atual.update(msg=str(e)[:300], nome=pf.get("rotulo") or pf.get("nome") or pf_id)
            if atual.get("avisado") != hoje:
                atual["avisado"] = hoje
                novos.append(atual["nome"])
            reg[pf_id] = atual
        _salvar()
    if novos:
        _log(f"Meta: app bloqueado no(s) perfil(is) {', '.join(novos)} (API access blocked, codigo 200). As Paginas so "
             "desse(s) perfil(is) ficam sem acesso; os outros perfis seguem postando. Aviso 1 vez por dia.")
        _alerta_discord(f"perfis_bloqueados:{hoje}", f"⛔ **Meta bloqueou o app do(s) perfil(is) {', '.join(novos)}** "
                        "(API access blocked, código 200). As Páginas só desse perfil ficam sem acesso até liberar.")


def _marcar_sem_acesso(paginas: list[tuple[str, str, str]]) -> None:
    """27/11/2026 (item 12): Pages no usable profile reaches any more ([(id, name, why)]) get the "sem acesso" mark (and
    one Discord alert when they get it). Their posts become "nao_conferivel" (_conferir_meta) and leave with the cleaning;
    nothing is sent to them until access comes back."""
    novas = []
    with lock:
        reg = fila["config"].setdefault("sem_acesso", {})
        for pid, nome, motivo in paginas:
            if pid not in reg:
                reg[pid] = {"desde": int(time.time()), "motivo": motivo, "nome": nome}
                novas.append(f"{nome} ({motivo})")
            elif reg[pid].get("motivo") != motivo:
                reg[pid]["motivo"] = motivo
        if paginas:
            _salvar()
    if novas:
        _log(f"Sem acesso: {'; '.join(novas)}. Os posts dela(s) ficam como nao conferiveis e nada mais e enviado.")
        _alerta_discord(f"sem_acesso:{','.join(sorted(p for p, _, _ in paginas))}",
                        f"🔒 **Página(s) sem acesso no Kakashi:** {'; '.join(novas)[:1500]}.")


def _liberar_acesso(pids) -> None:
    with lock:
        reg = fila["config"].setdefault("sem_acesso", {})
        voltaram = [reg.pop(pid)["nome"] for pid in list(pids) if pid in reg]
        if voltaram:
            _salvar()
    if voltaram:
        _log(f"Acesso de volta: {', '.join(voltaram)}.")


def atualizar_paginas(_body: dict | None = None) -> str:
    """Fetch the Page list again across all connected Facebook profiles (AdsPower): new Pages (and newly linked
    Instagrams) come in, with their Drive folder and Phase 1 Roleta entry."""
    c = contas()
    perfis = _perfis_lista(c)
    if not perfis:
        raise Recusa("Conecte uma vez pelo Graph API Explorer (Atualizar conexao) para liberar este botao.")
    agora = time.time()
    ativos = [pf for pf in perfis if pf.get("token_vence", 0) > agora]
    if not ativos:
        raise Recusa("O token de usuario venceu (dura cerca de 60 dias). Gere outro no Graph API Explorer e use "
                     "Atualizar conexao; a postagem continua funcionando enquanto isso.")
    antes = {p["id"]: p for p in c.get("paginas", [])}
    por_id: dict[str, dict] = {}
    erros_pf = []
    perfis_lidos = set()
    bloqueados: dict[str, tuple[dict, GraphError]] = {}
    for pf in ativos:
        try:
            lote = _buscar_paginas(pf["token_usuario"])
            perfis_lidos.add(pf.get("id") or "")
            for p in lote:
                por_id[p["id"]] = _mesclar_pagina(por_id.get(p["id"]) or antes.get(p["id"]), p,
                                                  pf.get("id", ""), pf.get("rotulo") or pf.get("nome", ""),
                                                  idioma=pf.get("idioma") or "en")
        except (GraphError, Recusa) as e:
            erros_pf.append(f"{pf.get('rotulo') or pf.get('nome') or 'Perfil'}: {e}")
            if _app_bloqueado(e):
                bloqueados[pf.get("id") or ""] = (pf, e)
    lidas = set(por_id)  # Pages a profile that answered sees now
    _perfis_bloqueados_agora(bloqueados, perfis_lidos)

    def do_perfil(p: dict, pf_id: str) -> bool:  # a Page saved before profiles existed belongs to the only one
        return (p.get("perfil_id") or "") == pf_id or (len(perfis) == 1 and not p.get("perfil_id"))
    presas = [(pid, p["nome"], f"perfil {pf.get('rotulo') or pf.get('nome') or pf_id} com o app bloqueado pela Meta")
              for pid, p in antes.items() if pid not in lidas
              for pf_id, (pf, _e) in bloqueados.items() if do_perfil(p, pf_id)]
    if not por_id and erros_pf:
        _marcar_sem_acesso(presas)
        recusa = Recusa(f"A Meta nao deixou atualizar: {'; '.join(erros_pf)}")
        recusa.so_bloqueio = len(bloqueados) == len(erros_pf)  # already logged once a day by _perfis_bloqueados_agora
        raise recusa
    if len(perfis) > 1:
        for pid, p in antes.items():
            if pid not in por_id and (p.get("perfil_id") or "") not in perfis_lidos:
                por_id[pid] = p
    paginas = list(por_id.values())
    novos_ids = [p["id"] for p in paginas if p["id"] not in antes]
    novas = [p["nome"] for p in paginas if p["id"] not in antes]
    na_roleta = _roleta_entrar(paginas, set(antes))
    _registrar_novas_sem_sched(novos_ids)
    sairam = [p["nome"] for pid, p in antes.items() if pid not in por_id]
    _liberar_acesso(lidas)
    _marcar_sem_acesso(presas + [(pid, p["nome"], "sumiu da conta: nenhum perfil conectado ve a Pagina")
                                 for pid, p in antes.items() if pid not in por_id])
    ig_novos = [p["nome"] for p in paginas if p["ig_id"] and p["id"] in antes and not antes[p["id"]].get("ig_id")]
    c.update(paginas=paginas, perfis=perfis, atualizado_em=int(time.time()))
    _write(CONTAS_FILE, c)
    try:
        criar_pastas_drive()
    except OSError:
        pass
    partes = ([f"Pagina(s) nova(s): {', '.join(novas)}"] if novas else []) + \
        ([f"entrou na Roleta na Fase 1: {', '.join(na_roleta)}"] if na_roleta else []) + \
        ([f"Instagram ligado agora: {', '.join(ig_novos)}"] if ig_novos else []) + \
        ([f"sairam (sem acesso): {', '.join(sairam)}"] if sairam else []) + \
        ([f"aviso: {'; '.join(erros_pf)}"] if erros_pf else [])
    return ". ".join(partes) + "." if partes else f"Nada novo: as mesmas {len(paginas)} Paginas."


SEM_VALIDADE_S = 20 * 365 * 86400  # a token that never expires still needs a date for the screens


def _token_sem_validade(token: str) -> bool:
    """A business portfolio System User token generated with expiry "Never" reports expires_at 0 in debug_token.
    That token is used as it comes: the fb_exchange_token swap is for personal tokens and, in English,
    would fall back to the old app of the disabled profile."""
    try:
        d = (graph("GET", "debug_token", token, input_token=token) or {}).get("data") or {}
    except GraphError:
        return False
    return bool(d.get("is_valid")) and int(d.get("expires_at") or 0) == 0


def conectar(body: dict) -> str:
    """User token (Graph API Explorer) -> the Pages it manages, each with its own token and linked Instagram.
    Supports Multi-Perfil (AdsPower) with isolated per-profile Meta App ID / Secret and language ('en', 'es' or 'de')."""
    token = str(body.get("token") or "").strip()
    if not token:
        raise Recusa("Cole o token de usuario.")
    atual = contas()
    perfis_atuais = _perfis_lista(atual)
    rotulo = str(body.get("rotulo") or "").strip()
    modo = str(body.get("modo") or "somar").strip().lower()
    tem_idioma_body = "idioma" in body and str(body.get("idioma") or "").strip() != ""
    idioma = _idioma(body.get("idioma")) if tem_idioma_body else "en"
    app_id_in = str(body.get("app_id") or "").strip()
    secret_in = str(body.get("app_secret") or "").strip()
    pf_ref = next((pf for pf in perfis_atuais if (rotulo and pf.get("rotulo", "").lower() == rotulo.lower())
                   or (app_id_in and pf.get("app_id") == app_id_in)), None)
    app_id = app_id_in or (pf_ref.get("app_id", "") if pf_ref else "") or (atual.get("app_id", "") if idioma == "en" else "")
    secret = secret_in or (pf_ref.get("app_secret", "") if pf_ref and (not app_id_in or app_id_in == pf_ref.get("app_id")) else "") or (
        atual.get("app_secret", "") if app_id == atual.get("app_id", "") else "")
    longo, vence = False, int(time.time()) + 3600
    if _token_sem_validade(token):  # System User of a business portfolio: never expires, no swap
        longo, vence = True, int(time.time()) + SEM_VALIDADE_S
        app_id, secret = app_id_in, secret_in  # only what was typed: the saved app has nothing to do with it
    elif app_id and secret:
        try:
            r = _http("GET", f"{GRAPH}/{VERSAO}/oauth/access_token?" + urlencode(
                {"grant_type": "fb_exchange_token", "client_id": app_id, "client_secret": secret, "fb_exchange_token": token}))
        except GraphError as e:
            if app_id_in:
                raise
            raise Recusa(f"O App ID salvo ({app_id}) nao aceitou este token: {e}. Preencha App ID e App Secret "
                         "do app deste perfil.") from None
        token, longo = r["access_token"], True
        vence = int(time.time()) + int(r.get("expires_in") or 60 * 86400)  # long-lived user tokens last ~60 days
    lote = _buscar_paginas(token)
    try:
        me = graph("GET", "me", token, fields="id,name")
        me_id = str(me.get("id") or "").strip()
        me_nome = str(me.get("name") or "").strip()
    except GraphError:
        me_id, me_nome = "", ""
    if not me_id:
        me_id = "pf_" + hashlib.md5((rotulo or lote[0]["id"]).encode()).hexdigest()[:10]
    if not me_nome:
        me_nome = rotulo or f"Perfil ({len(lote)} Paginas)"
    rotulo_final = rotulo or me_nome
    agora = int(time.time())
    antes_map = {p["id"]: p for p in atual.get("paginas", [])}
    ja = set(antes_map)
    if len(perfis_atuais) == 1:
        pf0 = perfis_atuais[0]
        for p in antes_map.values():
            p.setdefault("perfil_id", pf0.get("id", "principal"))
            p.setdefault("perfil_rotulo", pf0.get("rotulo") or pf0.get("nome", "Conta principal"))
            p.setdefault("idioma", _idioma(pf0.get("idioma")))
    novo_pf = {"id": me_id, "nome": me_nome, "rotulo": rotulo_final, "idioma": idioma,
               "app_id": app_id, "app_secret": secret, "token_usuario": token,
               "token_vence": vence, "longo": longo, "conectado_em": agora}
    if modo == "substituir" or not perfis_atuais:
        perfis_finais = [novo_pf]
        paginas = [_mesclar_pagina(antes_map.get(p["id"]), p, me_id, rotulo_final, idioma=idioma, forcar_idioma=True) for p in lote]
    else:
        perfis_finais = []
        trocou = False
        for pf in perfis_atuais:
            if pf.get("id") == me_id or (rotulo and pf.get("rotulo", "").lower() == rotulo.lower()) or (
                    pf.get("id") == "principal" and len(perfis_atuais) == 1 and any(p["id"] in ja for p in lote)):
                novo_pf["rotulo"] = rotulo or pf.get("rotulo") or me_nome
                if not tem_idioma_body:
                    idioma = _idioma(pf.get("idioma"))
                    novo_pf["idioma"] = idioma
                if not app_id:
                    novo_pf["app_id"] = pf.get("app_id", "")
                if not secret:
                    novo_pf["app_secret"] = pf.get("app_secret", "")
                rotulo_final = novo_pf["rotulo"]
                perfis_finais.append(novo_pf)
                trocou = True
            else:
                perfis_finais.append(pf)
        if not trocou:
            perfis_finais.append(novo_pf)
        por_id = dict(antes_map)
        for p in lote:
            por_id[p["id"]] = _mesclar_pagina(por_id.get(p["id"]), p, me_id, rotulo_final, idioma=idioma, forcar_idioma=tem_idioma_body)
        paginas = list(por_id.values())
    melhor_pf = max(perfis_finais, key=lambda x: x.get("token_vence", 0))
    pf_base = perfis_finais[0]
    _write(CONTAS_FILE, {"app_id": pf_base.get("app_id") or atual.get("app_id", "") or app_id,
                         "app_secret": pf_base.get("app_secret") or atual.get("app_secret", "") or secret,
                         "longo": bool(melhor_pf.get("longo")),
                         "conectado_em": agora, "token_usuario": melhor_pf["token_usuario"],
                         "token_vence": melhor_pf["token_vence"], "perfis": perfis_finais, "paginas": paginas})
    with lock:  # Meta answered, so whatever block there was is over
        if [fila.pop(k, None) for k in ("bloqueio", "tokens_caidos")] != [None, None]:
            _salvar()
        if fila["config"].setdefault("perfis_bloqueados", {}).pop(me_id, None):
            _salvar()
    _liberar_acesso(p["id"] for p in lote)
    n_ig = sum(1 for p in paginas if p["ig_id"])
    try:
        novas = criar_pastas_drive()
    except OSError:
        novas = None
    novos_ids = [p["id"] for p in paginas if p["id"] not in ja]
    if ja and novos_ids:
        _registrar_novas_sem_sched(novos_ids)
    na_roleta = _roleta_entrar(paginas, ja) if ja else []
    msg_pf = f" ({len(perfis_finais)} perfis somados)" if len(perfis_finais) > 1 else ""
    return f"{len(paginas)} Pagina(s) conectada(s){msg_pf}, {n_ig} com Instagram." + (
        "" if longo else " Sem o App Secret o token vence em cerca de 1 hora.") + (
        f" {novas} pasta(s) nova(s) no Google Drive." if novas else "") + (
        f" Entrou na Roleta na Fase 1: {', '.join(na_roleta)}." if na_roleta else "")


def remover_perfil(body: dict) -> str:
    """Remove a specific Facebook profile (AdsPower account) from contas.json."""
    pid = str(body.get("id") or "").strip()
    tirar_pags = bool(body.get("remover_paginas", False))
    c = contas()
    perfis = _perfis_lista(c)
    alvo = next((pf for pf in perfis if pf.get("id") == pid), None)
    if not alvo:
        raise Recusa("Perfil nao encontrado.")
    restantes = [pf for pf in perfis if pf.get("id") != pid]
    paginas = c.get("paginas", [])
    if tirar_pags:
        paginas = [p for p in paginas if p.get("perfil_id") != pid]
    if not restantes and not paginas:
        apagar_estado(CONTAS_FILE)
        return f"Perfil '{alvo.get('rotulo') or alvo.get('nome')}' removido e contas desconectadas."
    melhor = max(restantes, key=lambda x: x.get("token_vence", 0)) if restantes else {}
    c.update(perfis=restantes, paginas=paginas,
             token_usuario=melhor.get("token_usuario", ""), token_vence=melhor.get("token_vence", 0))
    _write(CONTAS_FILE, c)
    return f"Perfil '{alvo.get('rotulo') or alvo.get('nome')}' removido. {len(paginas)} Pagina(s) continuam ativas."


def _enviar_foto_pagina(pagina: dict, img_path: Path) -> dict:
    """Upload a profile picture to a Facebook Page via Graph API POST /{page-id}/picture."""
    if not img_path or not img_path.is_file():
        raise Recusa("Foto nao encontrada para enviar.")
    tmp_jpg = None
    alvo = img_path
    if img_path.suffix.lower() not in (".jpg", ".jpeg", ".png"):
        DIR.mkdir(parents=True, exist_ok=True)
        tmp_jpg = DIR / f"_tmp_pic_{time.time_ns()}.jpg"
        res = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(img_path),
                              "-frames:v", "1", "-q:v", "2", str(tmp_jpg)],
                             capture_output=True, creationflags=NO_WINDOW)
        if res.returncode == 0 and tmp_jpg.is_file():
            alvo = tmp_jpg
    try:
        mime = "image/png" if alvo.suffix.lower() == ".png" else "image/jpeg"
        nome_arq = "avatar.png" if mime == "image/png" else "avatar.jpg"
        sep = f"----kakashipic{time.time_ns()}"
        antes = (
            f'--{sep}\r\nContent-Disposition: form-data; name="redirect"\r\n\r\nfalse\r\n'
            f'--{sep}\r\nContent-Disposition: form-data; name="source"; filename="{nome_arq}"\r\n'
            f'Content-Type: {mime}\r\n\r\n'
        ).encode()
        depois = f"\r\n--{sep}--\r\n".encode()
        body = antes + alvo.read_bytes() + depois
        req = urllib.request.Request(
            f"{GRAPH}/{VERSAO}/{pagina['id']}/picture?redirect=false",
            data=body,
            method="POST",
            headers={"Authorization": f"OAuth {pagina['token']}",
                     "Content-Type": f"multipart/form-data; boundary={sep}",
                     "Content-Length": str(len(body))},
        )
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                raw = r.read()
                try:
                    return json.loads(raw or b"{}")
                except ValueError:
                    return {"success": True}
        except urllib.error.HTTPError as e:
            err_body = e.read().decode("utf-8", "replace")
            try:
                err = json.loads(err_body)["error"]
                msg = err.get("error_user_msg") or err.get("message") or err_body[:300]
                raise GraphError(f"{msg} (codigo {err.get('code')})", err.get("code")) from None
            except (ValueError, KeyError, TypeError):
                raise GraphError(f"HTTP {e.code}: {err_body[:300]}") from None
    finally:
        if tmp_jpg:
            tmp_jpg.unlink(missing_ok=True)


def configurar_paginas_massa(body: dict) -> str:
    """Configure multiple Pages in bulk via Meta's Official Graph API (profile picture, bio/about, website)
    plus automatic Kakashi setup (Google Drive folder, Roleta Phase 1, Rodizio, and direct publishing)."""
    itens = body.get("itens") or []
    if not itens:
        raise Recusa("Selecione pelo menos uma Pagina para configurar.")
    criar_drv = bool(body.get("criar_drive", True))
    por_roleta = bool(body.get("entrar_roleta", True))
    por_rodizio = bool(body.get("entrar_rodizio", True))
    envio_dir = bool(body.get("envio_direto", True))
    c = contas()
    paginas = c.get("paginas", [])
    por_id = {p["id"]: p for p in paginas}
    fotos_av = {lang: _mapa_fotos_avatares(lang) for lang in IDIOMAS}
    n_foto, n_bio, n_cfg = 0, 0, 0
    erros_api = []
    alvos_pags = []
    fez_chamada_meta = False
    for it in itens:
        pid = str(it.get("id") or "").strip()
        p = por_id.get(pid)
        if not p:
            continue
        alvos_pags.append(p)
        if fez_chamada_meta:
            time.sleep(0.8)
            fez_chamada_meta = False
        bio = str(it.get("bio") or "").strip()
        site = str(it.get("site") or "").strip()
        av_num = it.get("avatar_num")
        usar_up = bool(it.get("usar_upload"))
        if bio or site:
            if bio != (p.get("bio") or "") or site:
                params = {}
                if bio:
                    params["about"] = bio[:255]
                if site:
                    params["website"] = site
                try:
                    fez_chamada_meta = True
                    graph("POST", pid, p["token"], **params)
                    if bio:
                        p["bio"] = bio[:255]
                    p["configurada"] = True
                    n_bio += 1
                except GraphError as e:
                    erros_api.append(f"{p['nome']} (bio): {e}")
        img_path = None
        if usar_up:
            cand = FOTOS_PAGINAS / f"{pid}.jpg"
            if cand.is_file():
                img_path = cand
        elif av_num is not None and str(av_num).strip().isdigit():
            mapa_lang = fotos_av[_idioma(p.get("idioma"))]
            img_path = mapa_lang.get(int(av_num))
        if img_path:
            try:
                fez_chamada_meta = True
                _enviar_foto_pagina(p, img_path)
                p["sem_foto"] = False
                p["configurada"] = True
                p["avatar_foto"] = f"upload:{pid}" if usar_up else int(av_num)
                try:
                    pic_r = graph("GET", f"{pid}/picture", p["token"], redirect="false", fields="url,is_silhouette")
                    pic_d = pic_r.get("data") or pic_r
                    if pic_d.get("url"):
                        p["foto_url"] = pic_d["url"]
                except GraphError:
                    pass
                n_foto += 1
            except (GraphError, Recusa) as e:
                erros_api.append(f"{p['nome']} (foto): {e}")
        if not bio and not img_path:
            p["configurada"] = True
        n_cfg += 1
    if not alvos_pags:
        raise Recusa("Nenhuma das Paginas selecionadas esta conectada.")
    _write(CONTAS_FILE, c)
    na_roleta = []
    if por_roleta:
        with roleta_lock:
            S = roleta_dados()
            casadas = set(roleta.casar_paginas(S, paginas).values()) if S else set()
        na_roleta = _roleta_entrar(paginas, casadas - {p["id"] for p in alvos_pags})
    with lock:
        if por_rodizio:
            rod = fila["config"].setdefault("rodizio", [])
            for p in alvos_pags:
                if p["id"] not in rod:
                    rod.append(p["id"])
        if envio_dir:
            sem_sched = fila["config"].setdefault("sem_agendamento_meta", [])
            for p in alvos_pags:
                if p["id"] not in sem_sched:
                    sem_sched.append(p["id"])
        _salvar()
    novas_drv = None
    if criar_drv:
        try:
            novas_drv = criar_pastas_drive()
        except OSError:
            novas_drv = None
    partes = [f"{n_cfg} Pagina(s) configurada(s)"]
    if n_foto:
        partes.append(f"{n_foto} foto(s) de perfil enviada(s) na Meta")
    if n_bio:
        partes.append(f"{n_bio} bio(s) atualizada(s) na Meta")
    if na_roleta:
        partes.append(f"entrou na Fase 1 da Roleta: {', '.join(na_roleta)}")
    if novas_drv:
        partes.append(f"{novas_drv} pasta(s) criada(s) no Drive")
    resumo = ", ".join(partes) + "."
    if erros_api:
        falta_perm = any("permission" in e.lower() or "200" in e or "100" in e for e in erros_api)
        dica = " (Para alterar foto/bio via API, inclua a permissao pages_manage_metadata ao gerar o token no Graph API Explorer.)" if falta_perm else ""
        resumo += f" Avisos da Meta: {'; '.join(erros_api[:4])}{dica}"
    _log(f"Configuracao em massa (AdsPower + API): {resumo}")
    return resumo


def definir_idioma(body: dict) -> str:
    """Change the language ('en', 'es' or 'de') of a connected Facebook profile or a single Page, keeping Roleta in sync."""
    lang = _idioma(body.get("idioma"))
    pf_id = str(body.get("perfil_id") or "").strip()
    pg_id = str(body.get("pagina_id") or "").strip()
    c = contas()
    perfis = _perfis_lista(c)
    paginas = c.get("paginas", [])
    afetadas = set()
    if pf_id:
        for pf in perfis:
            if pf.get("id") == pf_id:
                pf["idioma"] = lang
        for p in paginas:
            if p.get("perfil_id") == pf_id or (len(perfis) == 1 and pf_id == perfis[0].get("id")):
                p["idioma"] = lang
                afetadas.add(p["id"])
    elif pg_id:
        for p in paginas:
            if p["id"] == pg_id:
                p["idioma"] = lang
                afetadas.add(p["id"])
    else:
        raise Recusa("Informe o perfil ou a Pagina para mudar o idioma.")
    c.update(perfis=perfis, paginas=paginas)
    _write(CONTAS_FILE, c)
    if afetadas:
        with roleta_lock:
            S = roleta_dados()
            if S:
                # Match across all languages before flipping so existing Roleta entry updates cleanly
                todas_r = roleta.paginas(S)
                casadas_todas = roleta._casar_grupo(todas_r, paginas)
                mudou_r = False
                for rid, fbid in casadas_todas.items():
                    if fbid in afetadas and S["paginas"].get(rid, {}).get("idioma") != lang:
                        S["paginas"][rid]["idioma"] = lang
                        mudou_r = True
                if mudou_r:
                    S["alterada_em"] = int(time.time())
                    _write(ROLETA_FILE, S)
    wake.set()
    nome_lang = idiomas.rotulo(lang)
    return f"{len(afetadas)} Página(s) marcada(s) como {nome_lang}."


def contas_publico() -> dict:
    c = contas()
    pags = c.get("paginas", [])
    perfis = _perfis_lista(c)
    agora = time.time()
    vence = max([pf.get("token_vence", 0) for pf in perfis] + [c.get("token_vence", 0)])
    pode_at = any(pf.get("token_vence", 0) > agora for pf in perfis) or bool(c.get("token_usuario"))
    sem_sched = set(fila["config"].get("sem_agendamento_meta") or [])
    return {
        "app_id": c.get("app_id", ""),
        "tem_secret": bool(c.get("app_secret")),
        "longo": c.get("longo", False) or any(pf.get("longo") for pf in perfis),
        "conectado_em": c.get("conectado_em", 0),
        "pode_atualizar": pode_at,
        "token_vence": vence,
        "perfis": [{
            "id": pf.get("id", ""),
            "nome": pf.get("nome", ""),
            "rotulo": pf.get("rotulo") or pf.get("nome") or "Perfil Facebook",
            "idioma": _idioma(pf.get("idioma")),
            "app_id": pf.get("app_id", ""),
            "tem_secret": bool(pf.get("app_secret")),
            "conectado_em": pf.get("conectado_em", 0),
            "token_vence": pf.get("token_vence", 0),
            "longo": bool(pf.get("longo", False)),
            "paginas": sum(1 for p in pags if p.get("perfil_id") == pf.get("id")) or (len(pags) if len(perfis) == 1 else 0),
        } for pf in perfis],
        "paginas": [{
            "id": p["id"],
            "nome": p["nome"],
            "idioma": _idioma(p.get("idioma")),
            "ig_id": p.get("ig_id", ""),
            "ig_nome": p.get("ig_nome", ""),
            "perfil_id": p.get("perfil_id", ""),
            "perfil_rotulo": p.get("perfil_rotulo", ""),
            "bio": p.get("bio", ""),
            "foto_url": p.get("foto_url", ""),
            "sem_foto": bool(p.get("sem_foto", False)),
            "configurada": bool(p.get("configurada", False)),
            "avatar_foto": p.get("avatar_foto"),
            "tem_upload_foto": (FOTOS_PAGINAS / f"{p['id']}.jpg").is_file(),
            "envio_direto": p["id"] in sem_sched,
        } for p in pags],
    }


def _validar_destinos(destinos) -> list[str]:
    ok = []
    for d in destinos or []:
        rede, _, pid = str(d).partition(":")
        p = _pagina(pid)
        if rede not in ("fb", "ig") or not p:
            raise Recusa("Um dos destinos nao esta mais conectado. Atualize a pagina.")
        if rede == "ig" and not p.get("ig_id"):
            raise Recusa(f"A Pagina {p['nome']} nao tem Instagram ligado.")
        if d not in ok:
            ok.append(d)
    return ok


# ─── Videos coming in ───────────────────────────────────────


def probe(path: Path) -> dict:
    res = subprocess.run(["ffprobe", "-v", "error", "-show_entries",
                          "stream=codec_type,codec_name,width,height,pix_fmt:stream_tags=rotate"
                          ":stream_side_data=rotation:format=duration", "-of", "json", str(path)],
                         capture_output=True, text=True, encoding="utf-8", errors="replace", creationflags=NO_WINDOW)
    try:
        d = json.loads(res.stdout or "{}")
    except ValueError:
        d = {}
    streams = d.get("streams", [])
    v = next((s for s in streams if s.get("codec_type") == "video"), {})
    a = next((s for s in streams if s.get("codec_type") == "audio"), {})
    w, h = v.get("width", 0), v.get("height", 0)
    rot = v.get("tags", {}).get("rotate") or next((x.get("rotation") for x in v.get("side_data_list", [])
                                                     if "rotation" in x), 0)
    if abs(int(float(rot or 0))) % 180 == 90:  # phone videos: stored sideways, shown upright
        w, h = h, w
    try:
        dur = round(float(d.get("format", {}).get("duration") or 0), 1)
    except ValueError:
        dur = 0
    return {"w": w, "h": h, "dur": dur, "vcodec": v.get("codec_name", ""), "pix": v.get("pix_fmt", ""),
            "acodec": a.get("codec_name", "")}


def avisos(info: dict) -> list[str]:
    if not info.get("w"):
        return []
    out, w, h, dur = [], info["w"], info["h"], info["dur"]
    if h <= w:
        out.append("Nao e vertical: no Facebook vai como video comum e no Instagram o Reels fica com faixas.")
    elif abs(w / h - 9 / 16) > 0.03:
        out.append("Vertical, mas nao e 9:16: pode ser cortado nas bordas.")
    if dur < 3:
        out.append("Curto demais: Reels pede pelo menos 3 s.")
    if h > w and dur > 90:
        out.append("Mais de 90 s: no Facebook vai como video comum (Reels vai ate 90 s).")
    if dur > 15 * 60:
        out.append("Mais de 15 min: o Instagram nao aceita.")
    if not info.get("acodec"):
        out.append("Video sem audio.")
    return out


def _compativel(path: Path, info: dict) -> bool:
    return (path.suffix.lower() == ".mp4" and info["vcodec"] == "h264" and info["pix"] in ("yuv420p", "")
            and info["acodec"] in ("aac", ""))


def _slug(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")[:50] or "video"


def adicionar(src: Path, origem: str, nome: str, mover=False, destinos=None, legenda="", quando=None, idioma: str | None = None) -> dict:
    """Copy (or move) a video into the queue as a draft; checking and converting run in the background.
    27/11/2026 (item 3): a caller that already names the Pages (the radar's Escala Cruzada) is refused when the same
    file already is, or was, on another Page; the Drive (a Page's folder) and the Repostagem (its own Page) are checked
    later, in _preparar, and kept from scheduling (_agendar)."""
    md5 = None
    if destinos and origem not in ("drive", "repostagem"):
        md5 = _md5_arquivo(src)
        with lock:
            outras = _md5_conflito({"md5": md5}, {str(d).partition(":")[2] for d in destinos})
        if outras and fila["config"].get("md5_entre_paginas") == "bloquear":
            raise Recusa(f"O mesmo MP4 ja esta (ou ja foi) em {_nomes_paginas(outras)}: a Meta trata como conteudo "
                         "repetido. Precisa de um video regerado.")
    VIDEOS.mkdir(parents=True, exist_ok=True)
    with lock:
        seq = fila["seq"] = fila["seq"] + 1
    dest = VIDEOS / f"{seq:04d}_{_slug(Path(nome).stem)}{src.suffix.lower()}"
    (shutil.move if mover else shutil.copy2)(str(src), str(dest))
    dest_list = list(destinos or [])
    lang = _idioma(idioma) if idioma in IDIOMAS else _idioma_video(nome, origem, dest_list)
    item = {"id": seq, "origem": origem, "nome": nome, "idioma": lang, "arquivo": dest.name, "fonte": "" if mover else str(src),
            "legenda": legenda,
            "destinos": dest_list, "quando": quando,  # no Page until the user picks one (or its Drive folder says)
            "status": "preparando", "andamento": "Conferindo o video...", "resultados": {}, "info": {},
            "avisos": [], "erro": "", "criado": int(time.time())}
    if md5:
        item["md5"] = md5
    with lock:
        fila["itens"].append(item)
        _salvar()
    threading.Thread(target=_preparar, args=(seq,), daemon=True).start()
    return item


def _preparar(iid: int) -> None:
    with lock:
        item = _item(iid)
        if not item:
            return
        path = VIDEOS / item["arquivo"]
    info, erro = probe(path), ""
    if info["w"] and not _compativel(path, info):
        with lock:
            item["andamento"] = "Convertendo para MP4 (H.264 + AAC)..."
        conv = path.with_name(path.stem + "_mp4.mp4")
        res = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(path),
                              "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                              "-c:a", "aac", "-b:a", "160k", "-movflags", "+faststart", str(conv)],
                             capture_output=True, text=True, encoding="utf-8", errors="replace", creationflags=NO_WINDOW)
        if res.returncode == 0:
            path.unlink(missing_ok=True)
            path, info = conv, probe(conv)
        else:
            conv.unlink(missing_ok=True)
            erro = "Nao consegui converter para MP4: " + (res.stderr.strip().splitlines() or ["ffmpeg falhou"])[-1][:200]
    if not info["w"]:
        erro = "Nao consegui ler este video (arquivo corrompido ou formato estranho)."
    md5 = None if erro else _md5_arquivo(path)  # 27/11/2026 (item 3): the file that is uploaded
    with lock:
        item = _item(iid)
        if not item:
            return
        item.update(arquivo=path.name, info=info, avisos=avisos(info) + aviso_nome(item), andamento="", erro=erro,
                    status="erro" if erro else "rascunho")
        if md5:
            item["md5"] = md5
            _md5_depois_de_preparar(item)
        _salvar()


def _fontes_kakashi() -> list[tuple[str, Path]]:
    """Finished videos the other tabs make: (origin, file)."""
    out = []
    clones = OUTPUT / "clone"
    if clones.is_dir():
        for c in clones.iterdir():
            if c.is_dir() and not c.name.startswith("_"):
                out += [("kakashi", v) for v in (c / "final").glob("final_*.mp4") if v.name != "final_sem_legenda.mp4"]
    out += [("tela_dividida", v) for v in (OUTPUT / "tela_dividida" / "saidas").glob("*.mp4")]
    out += [("clickbait", v) for v in (OUTPUT / "clickbait" / "saidas").glob("*.mp4")]
    out += [("lipsync", v) for v in (OUTPUT / "lipsync" / "saidas").glob("*.mp4") if not v.stem.endswith("_sem_legenda")]
    return out


def _nome_fonte(origem: str, p: Path) -> str:
    return f"{p.parents[1].name} · {p.stem.removeprefix('final_')}.mp4" if origem == "kakashi" else p.name


def _marcar_vistos() -> None:
    """Everything that exists now counts as seen: only videos made from here on enter by themselves."""
    vistos = {}
    for _, p in _fontes_kakashi():
        try:
            vistos[p.relative_to(OUTPUT).as_posix()] = int(p.stat().st_mtime)
        except OSError:
            pass
    with lock:
        fila["vistos"] = vistos
        _salvar()


def _scan_kakashi() -> None:
    if not fila["config"]["auto_kakashi"]:
        return
    agora, novos = time.time(), []
    with lock:
        vistos = fila["vistos"]
        for origem, p in _fontes_kakashi():
            try:
                mt = int(p.stat().st_mtime)
            except OSError:
                continue
            rel = p.relative_to(OUTPUT).as_posix()
            if vistos.get(rel) == mt or agora - mt < ESTAVEL_S:
                continue
            vistos[rel] = mt  # a video made again (new file) comes in again
            novos.append((origem, p))
        if novos:
            _salvar()
    for origem, p in novos:
        try:
            adicionar(p, origem, _nome_fonte(origem, p))
            _log(f"Entrou na fila: {_nome_fonte(origem, p)}")
        except OSError as e:
            _log(f"Nao consegui copiar {p.name}: {e}")


_tamanhos: dict[str, int] = {}


def _scan_entrada() -> None:
    """A file dropped in the folder comes in once its size stops changing (the copy finished)."""
    ENTRADA.mkdir(parents=True, exist_ok=True)
    vivos = {}
    for f in ENTRADA.iterdir():
        if not (f.is_file() and f.suffix.lower() in VIDEO_EXTS):
            continue
        try:
            size = f.stat().st_size
        except OSError:
            continue
        if size and _tamanhos.get(f.name) == size:
            try:
                adicionar(f, "pasta", f.name, mover=True)
                _log(f"Entrou na fila (pasta de entrada): {f.name}")
                continue
            except OSError:  # still locked by whatever is copying it
                pass
        vivos[f.name] = size
    _tamanhos.clear()
    _tamanhos.update(vivos)


INVALIDOS = re.compile(r'[<>:"/\\|?*\x00-\x1f]')


def _drive() -> Path:
    return Path(fila["config"]["pasta_drive"])


def _pastas_paginas() -> dict[str, dict]:
    """Drive subfolder name -> Page. Two Pages with the same name get the id after it."""
    paginas = contas().get("paginas", [])
    nomes = [INVALIDOS.sub("", p["nome"]).strip().rstrip(".") or "Pagina" for p in paginas]
    return {(n if nomes.count(n) == 1 else f"{n} ({p['id']})"): p for n, p in zip(nomes, paginas)}


RODIZIO = idiomas.RODIZIO["en"]  # English rotation folder
RODIZIO_ES = idiomas.RODIZIO["es"]  # Spanish rotation folder
RODIZIO_DE = idiomas.RODIZIO["de"]  # German rotation folder
RODIZIO_POR_IDIOMA = dict(idiomas.RODIZIO)  # one rotation folder per language
RODIZIO_IDIOMAS = idiomas.rodizios()  # folder name (and its spellings) -> language
LEIA_ME = """COMO ORGANIZAR OS VÍDEOS PARA POSTAGEM
======================================

Cada pasta aqui dentro tem o nome de uma Página. O vídeo colocado na pasta
de uma Página vai ser postado nessa Página.

  Nome da Página\\
      receita bolo.mp4
      receita bolo.txt      <- legenda deste vídeo (mesmo nome do vídeo)
      _legenda.txt          <- legenda dos vídeos da pasta que não têm .txt próprio

  _Rodízio\\
      Avatar 27 copy 25.mp4 <- sem Página definida: o painel olha o número do avatar
                               no nome e manda para a Página desse avatar (mapa em
                               "Rodízio e horários" no painel). Avatar fora do mapa
                               vai para a Página do rodízio com menos vídeos na fila.

  _Rodízio ES\\  e  _Rodízio DE\\
      Igual ao _Rodízio, mas só para as Páginas em espanhol (ES) e em alemão (DE).
      Cada idioma tem a sua numeração de avatares.

Regras:
- Vídeo vertical (9:16), MP4, de 3 a 90 segundos.
- Nome do arquivo sem caracteres estranhos; o .txt da legenda com o mesmo nome do vídeo.
- Não renomeie nem apague as pastas das Páginas.
- Não tire o vídeo da pasta depois de colocado: o painel copia e lembra o que já pegou.
- Para o painel achar a Página pelo avatar, o nome tem que ter "Avatar" e o número
  (ex.: "Avatar 27 copy 25.mp4"). Duas copys do mesmo avatar: mude só o "copy N".

Cada vídeo entra na fila do painel como rascunho, já com a Página e o próximo
horário livre dela. Nada é postado sem revisão.
"""


def criar_pastas_drive() -> int | None:
    """One subfolder per connected Page, the rotation folder and the guide for whoever fills them.
    None when the Drive is not there (app closed, other letter)."""
    base = _drive()
    if not base.is_dir():
        if not base.parent.is_dir():
            return None
        base.mkdir()
    novas = 0
    for nome in [*_pastas_paginas(), *RODIZIO_POR_IDIOMA.values()]:
        if not (base / nome).is_dir():
            (base / nome).mkdir()
            novas += 1
    guia = base / "LEIA-ME.txt"
    try:  # the panel's own guide is kept current; one somebody rewrote is left alone
        atual = guia.read_text(encoding="utf-8-sig") if guia.exists() else None
    except (OSError, UnicodeDecodeError):
        atual = ""
    if atual is None or atual != LEIA_ME and atual.startswith(LEIA_ME.splitlines()[0]):
        guia.write_text(LEIA_ME, encoding="utf-8-sig")
    return novas


def _horarios(pid: str) -> list[tuple[int, int]]:
    """The Page's posting times in the order of a Roleta day: from FIM_DO_DIA_H on, then the ones of the next morning."""
    cfg = fila["config"]
    # 27/11/2026 (item 15): the Page's own times win; else the ones learned from its radar (_horario_aprendido); else
    # the default
    lista = cfg["horarios_paginas"].get(pid) or _horario_aprendido(pid) or cfg["horarios_padrao"]
    return sorted((tuple(map(int, h.split(":"))) for h in lista), key=lambda hm: (hm[0] < FIM_DO_DIA_H, hm))


def _horario(pid: str, dia: datetime, h: int, m: int = 0) -> int:
    """A Page's posting time on a Roleta day, a few broken minutes past it (h:02, h:17...): the Pages do not all post
    on the hour. The same Page, day and time always get the same minutes, so a taken slot is recognized as taken.
    A time before FIM_DO_DIA_H (02:00, say) is the next morning's: the Roleta day runs from 11h to 11h."""
    quebra = int(hashlib.md5(f"{pid}|{dia:%Y-%m-%d}|{h}:{m}".encode()).hexdigest(), 16) % 27 + 2  # 2-28 min
    base = dia + timedelta(days=1) if h < FIM_DO_DIA_H else dia
    return int(base.replace(hour=h, minute=m).timestamp()) + quebra * 60


def _livre_no_dia(pid: str, dia: datetime, agora: float) -> int | None:
    """The Page's first posting time on that day no other video of it holds yet (from 15 min from now)."""
    ocupados = {i["quando"] for i in fila["itens"] if i.get("quando") and i["quando"] > agora
                and any(d.partition(":")[2] == pid for d in i["destinos"])}
    for h, m in _horarios(pid):
        t = _horario(pid, dia, h, m)
        if t > agora + 15 * 60 and t not in ocupados and t <= _limite(dia):
            return t
    return None


def _dias(n=29) -> list[datetime]:
    hoje = datetime.now().replace(hour=0, minute=0, second=0, microsecond=0)
    return [hoje + timedelta(days=d) for d in range(n)]


def proximo_horario(pid: str) -> int | None:
    """The Page's next posting time no other video of it holds yet, on the posting day only (see _dias_postagem)."""
    agora = time.time()
    return next((t for dia in _dias_postagem(agora) if (t := _livre_no_dia(pid, dia, agora))), None)


def roleta_dados() -> dict | None:
    if not ROLETA_FILE.exists() and not persistencia.bak_path_for(ROLETA_FILE).exists():
        return None
    return ler_estado(ROLETA_FILE, None, dono="postagem", relida=True)


ROLETA_COLECOES = ("paginas", "avatares", "dias", "config")
ROLETA_ID = re.compile(r"^[A-Za-z0-9_-]{1,60}$")
roleta_lock = threading.Lock()


def _roleta_versao() -> str:
    try:
        return str(ROLETA_FILE.stat().st_mtime_ns)
    except OSError:
        return "0"


def roleta_db() -> dict:
    """Everything the Roleta page (/postagem-roleta) shows; versao changes with every save."""
    with roleta_lock:
        S = roleta_dados() or {}
        return {"versao": _roleta_versao(), "dados": {c: S.get(c, {}) for c in ROLETA_COLECOES}}


def _mesclar(a: dict, b: dict) -> dict:
    """update() as the page expects it on claude.ai: nested objects merge, anything else is replaced."""
    out = dict(a)
    for k, v in b.items():
        out[k] = _mesclar(out[k], v) if isinstance(v, dict) and isinstance(out.get(k), dict) else v
    return out


def roleta_gravar(body: dict) -> dict:
    """One write from the Roleta page: {op: set|update|delete, caminho: "paginas/pg01", dados}. The panel's worker
    sees the new file and places its avatar drafts again by the changed Roleta."""
    op, caminho, dados = body.get("op"), str(body.get("caminho") or ""), body.get("dados")
    col, _, doc = caminho.partition("/")
    if col not in ROLETA_COLECOES or not ROLETA_ID.match(doc) or op not in ("set", "update", "delete"):
        raise Recusa("Gravacao invalida da Roleta.")
    if op != "delete" and not isinstance(dados, dict):
        raise Recusa("Gravacao invalida da Roleta.")
    with roleta_lock:
        S = roleta_dados() or {}
        docs = S.setdefault(col, {})
        if op == "set":
            docs[doc] = dados
        elif op == "update":
            if doc not in docs:
                raise Recusa("Esse item da Roleta nao existe mais. Recarregue a pagina.")
            docs[doc] = _mesclar(docs[doc], dados)
        else:
            docs.pop(doc, None)
        S["alterada_em"] = int(time.time())
        _write(ROLETA_FILE, S)
        versao = _roleta_versao()
    wake.set()  # the queue follows now, not at the next pass
    return {"versao": versao}


# 19/11/2026 (the user's rule): the Roleta day turns at 11h, and posting starts then. A post from 11h of the 19th to
# 10h59 of the 20th is the 19th's, on the Pages of the 19th's Roleta. Automatic times run from 11h until HORA_LIMITE_H
# of the next morning (6h); 6h-11h is left empty. Before, from 16/11, the day was the calendar day and the times went
# from 0h to 10h.
FIM_DO_DIA_H = 11
INTERVALO_PAGINA_S = 3 * 3600  # between two posts of the same Page
# 02/12/2026 (regra do usuário): o último horário automático passou de 6h para 10h30 da manhã seguinte, para caberem
# os 3 vídeos por Página com 3h entre eles também quando o primeiro sai de madrugada (00h19, 03h19, 06h19).
HORA_LIMITE_H = 10  # the latest automatic time of a Roleta day: 10h30 of the next morning
HORA_LIMITE_M = 30
LIMITE_TXT = f"{HORA_LIMITE_H}h{HORA_LIMITE_M:02d}" if HORA_LIMITE_M else f"{HORA_LIMITE_H}h"


def _limite(dia: datetime) -> float:
    """The latest automatic posting time of a Roleta day: HORA_LIMITE_H:HORA_LIMITE_M of the next morning (of the same
    day if it were after FIM_DO_DIA_H)."""
    base = dia + timedelta(days=1) if HORA_LIMITE_H < FIM_DO_DIA_H else dia
    return base.replace(hour=HORA_LIMITE_H, minute=HORA_LIMITE_M, second=0, microsecond=0).timestamp()


def dia_da_roleta(t: float | None = None) -> datetime:
    """The Roleta day a moment belongs to (midnight of its date): the day turns at FIM_DO_DIA_H, not at midnight, so
    02h of the 20th is still the 19th."""
    return datetime.fromtimestamp((t or time.time()) - FIM_DO_DIA_H * 3600).replace(hour=0, minute=0, second=0, microsecond=0)


def _dias_postagem(agora: float | None = None) -> list[datetime]:
    """The one day new videos are placed on: the next Roleta day that has not started yet. 19/11/2026: the day runs from
    11h to 11h, so tomorrow's videos (the Roleta of the next day locks at noon and the Clonagem and the employee make
    them in the afternoon) arrive while today's posting is going on; they go to tomorrow, as a video arriving after 10h
    did when the day ran from 0h to 10h. A video arriving before 11h goes to the day that starts at 11h.
    16/11/2026: a video never goes further than that. Before, a video whose avatar's Page was full went to the first
    day ahead where the avatar had another Page (up to 29 days), took the copy number there and pushed that Page's own
    video further still (23 videos spread from 17/11 to 02/12). A video that does not fit stays a draft without a Page."""
    return [dia_da_roleta(agora or time.time()) + timedelta(days=1)]


def _janela(dia: datetime) -> tuple[float, float]:
    """A Roleta day as posting time: from FIM_DO_DIA_H of its date until FIM_DO_DIA_H of the next one."""
    return dia.replace(hour=FIM_DO_DIA_H).timestamp(), (dia + timedelta(days=1)).replace(hour=FIM_DO_DIA_H).timestamp()


def _mesmo_dia_roleta(a: float, b: float) -> bool:
    """Both times in the same Roleta day (a post before FIM_DO_DIA_H belongs to the day before)."""
    return dia_da_roleta(a) == dia_da_roleta(b)


def _da_pagina(pid: str, de: float, ate: float) -> list[dict]:
    return [i for i in fila["itens"] if i.get("quando") and de <= i["quando"] < ate
            and any(d.partition(":")[2] == pid for d in i["destinos"])]


def _vaga_no_dia(pid: str, dia: datetime, agora: float) -> int | None:
    """The Page's earliest time in that Roleta day at least INTERVALO_PAGINA_S away from its other posts: from its
    first posting time (with broken minutes), or 15 min from now on the current day, until HORA_LIMITE_H (10h30 of the
    next morning)."""
    de, ate = _janela(dia)
    lim = min(ate, _limite(dia))
    h, m = _horarios(pid)[0]
    # on the current day: 15 min from now plus the Page's own broken minutes, so the Pages do not all start together
    quebra = _horario(pid, dia, FIM_DO_DIA_H) - de
    ini = -(-int(max(_horario(pid, dia, h, m), agora + 15 * 60 + quebra)) // 60) * 60  # a whole minute
    if time.localtime(ini).tm_min == 0:
        ini += 2 * 60  # never on the hour
    perto = [i["quando"] for i in _da_pagina(pid, de - INTERVALO_PAGINA_S, ate + INTERVALO_PAGINA_S)] + [
        r["em"] for i in fila["itens"] for d, r in i.get("resultados", {}).items()
        if d.partition(":")[2] == pid and r.get("estado") == "ok" and de - INTERVALO_PAGINA_S <= r.get("em", 0) < ate + INTERVALO_PAGINA_S
    ]
    livre = lambda t: ini <= t <= lim and all(abs(t - o) >= INTERVALO_PAGINA_S for o in perto)
    if _fonte_horarios(pid) == "aprendido":
        # 27/11/2026 (item 15): a Page on learned times takes the first of its own times that is free; the default
        # Pages keep the earliest time 3h from the others, as before
        if t := next((t for h2, m2 in _horarios(pid) if livre(t := _horario(pid, dia, h2, m2))), None):
            return t
    for t in sorted({int(ini), *(int(o + INTERVALO_PAGINA_S) for o in perto)}):
        if livre(t):
            return t
    return None


# A Roleta day per phase: (videos of one avatar, videos of the Page). Phases 1-2: 1 video of each of the 3 avatars;
# phase 3: 3 videos of the official avatar, variations of the video that went viral
COTA_FASE = {3: (3, 3)}
COTA_PADRAO = (1, roleta.AVATARES_POR_PAGINA)


def _no_dia(pid: str, dia: datetime) -> list[dict]:
    """The Page's videos in that Roleta day; one that failed did not go out, so it holds no place. 27/11/2026: an
    uncertain send ("incerto", Meta may have posted it) does hold its place."""
    return [i for i in _da_pagina(pid, *_janela(dia)) if i["status"] != "erro" or _tem_incerto(i)]


def _tem_incerto(item: dict) -> bool:
    return any(r.get("estado") == "incerto" for r in item.get("resultados", {}).values())


VAGAS_REPOSTAGEM = 3  # a Repostagem Page posts 3 a day: new copies + reposts of its own MP4s
EXTRA_PASSOS: list = []  # worker steps other modules add (repostagem.py)


def _rep():
    return sys.modules.get("repostagem")  # loaded by the panel; read here only, so no import cycle


def _cabe_repostagem(rid: str, pid: str, dia: datetime, n: str | None, nome: str | None) -> bool:
    """Repostagem (13/11/2026): only the day's avatar, as many new copies as the day has (repostagem.ineditos_do_dia:
    1 with a champion, 2 without one, with or without an outlier to repost; the old "3 with nothing to repost" ended on
    13/11/2026), never a copy the Page already posted, and room left for the reposts."""
    if n is None:
        return False  # an avatar without a Page never goes to a Repostagem Page: it has 1 avatar a day
    itens = _no_dia(pid, dia)
    ineditos = [i for i in itens if not i.get("repost_de")]
    rep = _rep()
    cota = rep.ineditos_do_dia(rid, dia.date().isoformat()) if rep else 2
    if len(itens) >= VAGAS_REPOSTAGEM or len(ineditos) >= cota:
        return False
    if rep and hasattr(rep, "copia_cabe"):
        # 13/12/2026 (Método): only a copy of the day's plan, which may repeat a copy the Page already tested
        return rep.copia_cabe(rid, pid, dia, nome)
    return not (nome and rep and rep.copia_ja_na_pagina(pid, nome))


def _cabe(S: dict, rid: str, pid: str, dia: datetime, n: str | None = None, nome: str | None = None) -> bool:
    """With n, one of the Page's avatars of that day: it has room for its own video (1 in phases 1-2, 3 for the official
    one), up to the Page's daily limit (por_pagina). Without n, a video of an avatar the Roleta left without a Page:
    it only takes a place the Page still has that day after reserving its own Roleta avatars."""
    lim = _rampa(pid, dia, S, rid)  # 27/11/2026: a new Page posts less in its first days
    if lim is not None and len(_no_dia(pid, dia)) >= lim:
        return False
    if roleta.modelo_no_dia(S, rid, dia.date().isoformat()) == "repostagem":  # 13/12/2026: the model of that day
        return _cabe_repostagem(rid, pid, dia, n, nome)
    por_avatar, por_pagina = COTA_FASE.get(S["paginas"].get(rid, {}).get("fase"), COTA_PADRAO)
    itens = _no_dia(pid, dia)
    if len(itens) >= por_pagina:
        return False
    if nome and _copia_do_dia_conflito(pid, dia, nome):
        return False  # 27/11/2026 (item 13): one copy per Page a day is a rule now, not only a warning
    if n is not None:
        return sum(1 for i in itens if _avatar(i["nome"]) == n) < por_avatar
    return True


def _idioma_video(nome: str, origem: str = "", destinos: list[str] | None = None, S: dict | None = None) -> str:
    """Infer 'en', 'es' or 'de' for a video from its Drive folder (_Rodízio ES/DE), destination Page, lipsync origin, or avatar."""
    seg0 = str(nome or "").replace("\\", "/").split("/", 1)[0]
    if seg0 in RODIZIO_IDIOMAS:
        return RODIZIO_IDIOMAS[seg0]
    if destinos:
        pag = _pagina(str(destinos[0]).partition(":")[2])
        if pag:
            return _idioma(pag.get("idioma"))
    if lang_nome := (idiomas.de_nome(nome) or idiomas.de_sufixo(nome)):
        return lang_nome
    if origem == "lipsync":
        return "es"
    n = _avatar(str(nome or ""))
    if n:
        mapa_id = _mapa_idiomas_avatares()
        if mapa_id.get(n, "en") != "en":
            return mapa_id[n]
        S_use = S if S is not None else roleta_dados()
        if S_use:
            langs = {roleta.idioma_de(a) for avid, a in (S_use.get("avatares") or {}).items() if roleta.numero_avatar(S_use, avid) == n}
            if len(langs) == 1 and langs != {"en"}:
                return langs.pop()
    return "en"


def _vaga_sem_pagina(S: dict, casadas: dict, dia: datetime, agora: float, idioma: str = "en",
                     nome: str | None = None) -> tuple[dict, int] | None:
    """An avatar the Roleta leaves without a Page that day: the Page of phases 1-2 (of the same language) with the
    fewest posts in that Roleta day (counting slots reserved by its own Roleta avatars) that still has room.
    27/11/2026: never a Page that takes no new videos (_sem_ineditos: no access, dead, DM not checked)."""
    lang = _idioma(idioma)
    plano_dia = roleta.plano(S, dia.date().isoformat(), idioma=lang)
    livres = [(rid, p) for rid, pid in casadas.items()
              if roleta.idioma_de(S["paginas"].get(rid)) == lang
              and S["paginas"].get(rid, {}).get("fase") != 3 and not roleta.repostagem(S["paginas"].get(rid))
              and not S["paginas"].get(rid, {}).get("pausada") and (p := _pagina(pid)) and not _sem_ineditos(pid)]

    def _ocupacao(item_rp: tuple[str, dict]) -> tuple[int, int, int]:
        rid, p = item_rp
        itens = _no_dia(p["id"], dia)
        meus = {roleta.numero_avatar(S, a) for a in plano_dia.get(rid, []) if a}
        faltam_meus = sum(1 for m in meus if m and sum(1 for i in itens if _avatar(i["nome"]) == m) == 0)
        return (len(itens) + faltam_meus, len(itens), S["paginas"].get(rid, {}).get("prioridade") or 999)

    for rid, p in sorted(livres, key=_ocupacao):
        por_pagina = COTA_FASE.get(S["paginas"].get(rid, {}).get("fase"), COTA_PADRAO)[1]
        if _ocupacao((rid, p))[0] >= por_pagina:
            continue
        if _cabe(S, rid, p["id"], dia, nome=nome) and (t := _vaga_no_dia(p["id"], dia, agora)):
            return p, t
    return None


def _vaga_roleta(nome: str, idioma: str | None = None) -> tuple[dict, int] | None:
    """For an "Avatar N" video: the Page that avatar has on the Roleta (strictly matching its language 'en', 'es' or 'de'),
    on the first day (from today) that Page still has room (see COTA_FASE)."""
    S, n = roleta_dados(), _avatar(nome)
    if not S or not n:
        return None
    lang = _idioma(idioma) if idioma in IDIOMAS else _idioma_video(nome, S=S)
    casadas, agora = roleta.casar_paginas(S, contas().get("paginas", []), idioma=lang), time.time()
    for dia in _dias_postagem(agora):  # 16/11/2026: one day only; a video that does not fit stays a draft
        rid = roleta.avatar_para_pagina(S, dia.date().isoformat(), idioma=lang).get(n)
        pagina = _pagina(casadas.get(rid, ""))
        if pagina and _sem_ineditos(pagina["id"]):
            pagina = None  # 27/11/2026: its Page takes no new videos (no access, dead, DM): the stock goes elsewhere
        if not pagina:
            if lugar := _vaga_sem_pagina(S, casadas, dia, agora, idioma=lang, nome=nome):
                return lugar
            continue
        if _cabe(S, rid, pagina["id"], dia, n, nome) and (t := _vaga_no_dia(pagina["id"], dia, agora)):
            rep = _rep()
            if rep and roleta.repostagem(S["paginas"].get(rid)):
                t = rep.horario_inedito(pagina["id"], dia, agora) or t
            return pagina, t
    return None


def _escolher_rodizio(idioma: str | None = None) -> dict | None:
    """The rotation Page with the fewest videos waiting in the queue (filtered by language when given)."""
    paginas = [p for p in (_pagina(pid) for pid in fila["config"]["rodizio"]) if p]
    if idioma in IDIOMAS:
        paginas = [p for p in paginas if _idioma(p.get("idioma")) == idioma]
    if not paginas:
        return None
    vivos = ("preparando", "rascunho", "agendado")
    espera = {p["id"]: sum(1 for i in fila["itens"] if i["status"] in vivos
                           and any(d.partition(":")[2] == p["id"] for d in i["destinos"])) for p in paginas}
    cont = fila["config"]["rodizio_cont"]
    p = min(paginas, key=lambda p: (espera[p["id"]], cont.get(p["id"], 0)))
    cont[p["id"]] = cont.get(p["id"], 0) + 1
    return p


AVATAR_RE = re.compile(r"avatar(?:[\s_-]*es)?[\s_-]*0*(\d+)", re.I)
COPIA_RE = re.compile(r"\bcopy\s*(\d+)", re.I)  # the Drive has both "copy 28" and "copy29"
NUMERO_RE = re.compile(r"^(?:final_download_)?0*(\d+)(?: \(\d+\))?$")  # "12.mp4", "final_download_12", "4 (2)"


def _avatar(nome: str, solto=False) -> str | None:
    """Avatar number in a video name ("_Rodízio/Avatar 27 copy 25.mp4" -> "27"); solto also takes a bare
    number, as the first batches were named."""
    m = AVATAR_RE.search(nome)
    if m:
        return m.group(1)
    m = solto and NUMERO_RE.match(Path(nome.split(" · ")[-1].replace(" (rodízio)", "")).stem)
    return m.group(1) if m else None


def aviso_nome(item: dict) -> list[str]:
    """The name is the only record of a video's avatar and copy, and a posted video leaves the queue in days."""
    nome, arquivo = item["nome"], item["nome"].rsplit("/", 1)[-1]
    if item.get("origem") in ("clickbait", "tela_dividida") or arquivo.startswith(("isca_clickbait", "saida_tela_dividida")) or " · " in nome:
        return []  # those have no avatar of their own, or the name says the base they came from
    falta = [t for t, achou in (("avatar", _avatar(nome, solto=True)), ("copy", COPIA_RE.search(nome))) if not achou]
    return [f'Nome sem {" nem ".join(falta)}: o radar não vai saber o que é este vídeo. Use o padrão "Avatar 4 copy 25" no arquivo.'] if falta else []


def _avatares_do_historico() -> dict:
    """Avatar -> Page as it was done by hand so far (the latest post of each avatar wins)."""
    mapa = {}
    for i in sorted(fila["itens"], key=lambda i: i["id"]):
        fb = [d.partition(":")[2] for d in i["destinos"] if d.startswith("fb:")]
        n = len(fb) == 1 and i["resultados"] and _avatar(i["nome"], solto=True)
        if n and _pagina(fb[0]):
            mapa[n] = fb[0]
    return mapa


def _pagina_avatar(nome: str) -> dict | None:
    pid = fila["config"]["avatar_paginas"].get(_avatar(nome) or "")
    return _pagina(pid) if pid else None


def _destinos_drive(pagina: dict) -> list[str]:
    return [f"fb:{pagina['id']}"] + ([f"ig:{pagina['id']}"] if pagina["ig_id"] and fila["config"]["drive_ig"] else [])


def roleta_publica() -> dict | None:
    """Active day's Roleta for the page: uses the day of the current pending queue (or today if empty)."""
    S = roleta_dados()
    if not S:
        return None
    ativos = [i.get("quando") for i in fila.get("itens", []) if i.get("status") in ("rascunho", "agendado") and i.get("quando")]
    if ativos:
        datas = [time.strftime("%Y-%m-%d", time.localtime(q - FIM_DO_DIA_H * 3600)) for q in ativos]
        data_ref = Counter(datas).most_common(1)[0][0]
    else:
        data_ref = dia_da_roleta().date().isoformat()  # o dia que está no ar (vira às 11h)
    casadas, plano = roleta.casar_paginas(S, contas().get("paginas", [])), roleta.plano(S, data_ref)
    return {"data": data_ref, "alterada_em": S.get("alterada_em") or S.get("copiada_em", 0), "paginas": [
        {"nome": p.get("nome", ""), "idioma": roleta.idioma_de(p), "fase": p.get("fase") or 1, "pagina": casadas.get(p["id"], ""), "pausada": bool(p.get("pausada")),
         "modelo": "repostagem" if roleta.repostagem(p) else "fases",
         "avatares": [roleta.numero_avatar(S, a) for a in plano.get(p["id"], []) if a]} for p in roleta.paginas(S)]}


def _lugar_auto(nome: str, idioma: str | None = None) -> tuple[dict, int | None] | None:
    """Where the panel puts an avatar video by itself: the Roleta of the day when there is one, else the fixed map."""
    if roleta_dados():
        return _vaga_roleta(nome, idioma=idioma)
    p = _pagina_avatar(nome)
    if p and idioma in IDIOMAS and _idioma(p.get("idioma")) != idioma:
        return None
    return (p, proximo_horario(p["id"])) if p else None


def _aplicar_avatares(refazer=False) -> int:
    """Drafts without a Page get their avatar's one (Roleta of the day, or the fixed map). With refazer, the drafts
    the panel placed itself whose time is gone (or all of them, refazer="todos") are placed again."""
    n, agora = 0, time.time()
    rascunhos = sorted((i for i in fila["itens"] if i["status"] in ("preparando", "rascunho") and not i["resultados"]),
                       key=lambda i: i["id"])
    for i in rascunhos:  # all freed first, so an older video is not kept out of a slot a newer one still holds
        if i.get("auto") and (refazer == "todos" or refazer and (i.get("quando") or 0) < agora + 15 * 60):
            i["destinos"], i["quando"] = [], None
    for i in rascunhos:
        if i["destinos"]:
            continue
        lang = i.get("idioma") if i.get("idioma") in IDIOMAS else _idioma_video(i["nome"], i.get("origem", ""))
        lugar = _lugar_auto(i["nome"], idioma=lang)
        if lugar and _md5_bloqueia(i, {lugar[0]["id"]}):
            continue  # 27/11/2026 (item 3): this MP4 is already on another Page; it stays a draft without a Page
        if lugar:
            # 27/11/2026 (item 16): +-variacao_min drawn once for the video, inside the Page's rules
            quando = _variar(i, lugar[0]["id"], lugar[1], agora) if lugar[1] else lugar[1]
            i["destinos"], i["quando"], i["auto"], i["idioma"] = _destinos_drive(lugar[0]), quando, True, _idioma(lugar[0].get("idioma"))
            n += 1
    return n


_reposicao = {"ultima": 0.0, "roleta": None}


def _repor_auto() -> None:
    """A new copy of the Roleta (roleta_sync.py) places every draft the panel placed again at once; besides that,
    every 10 minutes a draft whose suggested time went by moves to the avatar's next slot (on the Roleta, the
    avatar may be on another Page that day)."""
    try:
        marca = ROLETA_FILE.stat().st_mtime
    except OSError:
        marca = None
    if _reposicao["roleta"] is None:
        _reposicao["roleta"] = marca  # the copy the panel opened with was already applied by iniciar()
    elif marca != _reposicao["roleta"]:
        _reposicao["roleta"] = marca
        with lock:
            antes = {i["id"]: (i["destinos"], i["quando"]) for i in fila["itens"]}
            _aplicar_avatares(refazer="todos")
            mudaram = sum(1 for i in fila["itens"] if antes.get(i["id"]) != (i["destinos"], i["quando"]))
            _salvar()
        if mudaram:  # views typed in the Roleta change nothing here: only a new Page or time is worth a line
            _log(f"Roleta de Paginas mudou: {mudaram} rascunho(s) foram para a Pagina do avatar no dia.")
        return
    if time.time() - _reposicao["ultima"] < 600:
        return
    _reposicao["ultima"] = time.time()
    with lock:
        if _aplicar_avatares(refazer=True):
            _salvar()


def _tam_fonte(item: dict) -> int | None:
    if "fonte_tam" in item:
        return item["fonte_tam"]
    try:  # older items: the copy here, unless it was converted
        return (VIDEOS / item["arquivo"]).stat().st_size
    except OSError:
        return None


def _ja_na_fila(nome_arquivo: str, tam: int) -> dict | None:
    """The same Drive video already in the queue: moved to another folder, or touched again by Drive while syncing."""
    return next((i for i in fila["itens"] if i["origem"] == "drive" and i.get("fonte")
                 and Path(i["fonte"]).name == nome_arquivo and _tam_fonte(i) == tam), None)


def _tirar_duplicados() -> None:
    """Drafts that are the same Drive video twice (two panels open at once, or a video moved between folders)
    keep one: the one whose Drive file is still where it was."""
    grupos: dict[tuple, list] = {}
    for i in fila["itens"]:
        if i["origem"] == "drive" and i.get("fonte") and i["status"] in ("preparando", "rascunho") and not i["resultados"]:
            grupos.setdefault((Path(i["fonte"]).name, _tam_fonte(i)), []).append(i)
    sobra = [i["id"] for g in grupos.values() if len(g) > 1
             for i in sorted(g, key=lambda i: (Path(i["fonte"]).is_file(), i["status"] == "rascunho", i["id"]))[:-1]]
    if sobra:
        remover({"ids": sobra})
        _log(f"{len(sobra)} video(s) repetido(s) do Drive tirados da fila (ficam na _lixeira por "
             f"{fila['config']['limpar_dias']} dias).")


def _legenda_drive(video: Path) -> str:
    for txt in (video.with_suffix(".txt"), video.parent / "_legenda.txt"):
        if txt.is_file():
            raw = txt.read_bytes()
            for enc in ("utf-8-sig", "cp1252"):  # Notepad saves either
                try:
                    return raw.decode(enc).strip()[:2200]
                except UnicodeDecodeError:
                    pass
    return ""


_drive_marcas: dict[str, list] = {}


def _scan_drive() -> None:
    """Copy new videos from the Drive folder; one comes in once its size and date stop changing (synced)."""
    base = _drive()
    if not base.is_dir():
        return
    pastas, vivos = _pastas_paginas(), {}
    for f in [*base.glob("*"), *base.glob("*/*")]:
        if not (f.is_file() and f.suffix.lower() in VIDEO_EXTS):
            continue
        try:
            st = f.stat()
        except OSError:
            continue
        rel, marca = f.relative_to(base).as_posix(), [st.st_size, int(st.st_mtime)]
        if fila["drive_vistos"].get(rel) == marca:
            continue
        if not st.st_size or _drive_marcas.get(rel) != marca:
            vivos[rel] = marca
            continue
        idioma_rod = RODIZIO_IDIOMAS.get(f.parent.name) if f.parent != base else None
        rodizio = idioma_rod is not None
        na_pasta = f.parent != base and not rodizio  # a Page's folder decides, whatever the name says
        with lock:
            repetido = _ja_na_fila(f.name, st.st_size)
            lugar = None if na_pasta else _lugar_auto(f.name, idioma=idioma_rod)
            pagina = pastas.get(f.parent.name) if na_pasta else lugar and lugar[0]
            por_avatar = bool(pagina) and not na_pasta
            if repetido:  # moved to another folder: no second copy, but a Page it now has fills an empty draft
                fila["drive_vistos"][rel] = marca
                if pagina and repetido["status"] in ("preparando", "rascunho") and not repetido["destinos"]:
                    repetido["destinos"] = _destinos_drive(pagina)
                    repetido["quando"] = lugar[1] if lugar else proximo_horario(pagina["id"])
                    repetido["auto"] = not na_pasta
                    repetido["idioma"] = _idioma(pagina.get("idioma"))
                _salvar()
                continue
            if not pagina and rodizio:
                pagina = _escolher_rodizio(idioma=idioma_rod)
            destinos, quando = [], None
            if pagina:
                destinos = _destinos_drive(pagina)  # the time is a suggestion: the video still comes in as a draft
                quando = lugar[1] if por_avatar else proximo_horario(pagina["id"])
            nome = rel  # the Page shows on the card and can change with the Roleta, so it stays out of the name
            lang_item = _idioma(pagina.get("idioma")) if pagina else (idioma_rod or _idioma_video(rel, "drive"))
        try:  # outside the lock: a copy from Drive can take a while
            novo = adicionar(f, "drive", nome, destinos=destinos, legenda=_legenda_drive(f), quando=quando, idioma=lang_item)
        except OSError as e:  # still downloading from Drive, or locked
            _log(f"Nao consegui copiar do Drive {rel}: {e}")
            continue
        with lock:
            novo["fonte_tam"] = st.st_size
            if pagina and not na_pasta:
                novo["auto"] = True  # placed by the panel: placed again if its time goes by while still a draft
                if quando:  # 27/11/2026 (item 16): the same +-minutes drawn once, as _aplicar_avatares does
                    novo["quando"] = quando = _variar(novo, pagina["id"], quando)
            fila["drive_vistos"][rel] = marca
            _salvar()
        aviso = ("" if pagina else " · pasta sem Pagina conectada, marque o destino" if na_pasta
                 else " · sem Pagina (avatar fora do mapa e rodizio vazio), escolha o destino")
        _log(f"Entrou na fila (Google Drive): {nome}" + (f" · sugerido {_quando_txt(quando)}" if quando else "") + aviso)
    _drive_marcas.clear()
    _drive_marcas.update(vivos)


def lista_kakashi() -> list[dict]:
    na_fila = {i["fonte"] for i in fila["itens"] if i.get("fonte")}
    out = []
    for origem, p in _fontes_kakashi():
        try:
            mt = int(p.stat().st_mtime)
        except OSError:
            continue
        out.append({"fonte": p.relative_to(OUTPUT).as_posix(), "origem": origem, "nome": _nome_fonte(origem, p),
                    "mtime": mt, "na_fila": str(p) in na_fila})
    return sorted(out, key=lambda x: x["mtime"], reverse=True)[:60]


def _fonte(rel: str) -> tuple[str, Path] | None:
    f = _dentro(OUTPUT, rel)
    return next(((o, p) for o, p in _fontes_kakashi() if f and p.resolve() == f), None)


# ─── Posting ────────────────────────────────────────────────


def _restantes(item: dict) -> list[str]:
    # a destination with a result is done; an "erro" one waits for "Tentar de novo"
    return [d for d in item["destinos"] if d not in item["resultados"]]


def _devidos(item: dict, agora: float) -> list[tuple[str, bool]]:
    """(destination, scheduled at Meta?) that should be sent now."""
    if item.get("so_pc") and os.environ.get("GITHUB_ACTIONS"):
        return []  # its video never reached the Nuvem: the PC posts it (rodar_nuvem clears the mark each round)
    out, q = [], item.get("quando")
    sem_sched = set(fila["config"].get("sem_agendamento_meta") or [])
    for d in _restantes(item):
        pid = d.partition(":")[2]
        if not q or q <= agora:
            out.append((d, False))
        elif d.startswith("fb:") and pid not in sem_sched and q > agora + 120:
            out.append((d, True))
    return out


def _status_final(item: dict, agora: float) -> str:
    """Once every destination has its result: an error wins; a post Meta is still holding for later stays
    "agendado" (and can still be called back to draft) until its time comes, then it counts as posted."""
    res = item["resultados"].values()
    if any(r["estado"] in ("erro", "incerto") for r in res):  # an uncertain send waits for the user under "Com erro"
        return "erro"
    if (item.get("quando") or 0) > agora and any(r["estado"] == "agendado_meta" for r in res):
        return "agendado"
    return "postado"


def _acompanhar_meta() -> None:
    """Move posts scheduled at Meta to "Postados" when their time comes (and back, for ones marked too early)."""
    agora, mudou = time.time(), False
    with lock:
        for item in fila["itens"]:
            if (item["status"] in ("agendado", "postado") and item["resultados"] and not _restantes(item)
                    and not item.get("andamento")):
                novo = _status_final(item, agora)
                if novo != "erro" and novo != item["status"]:
                    item["status"] = novo
                    mudou = True
        if mudou:
            _salvar()


def _nome_destino(dest: str) -> str:
    rede, _, pid = dest.partition(":")
    p = _pagina(pid) or {"nome": pid, "ig_nome": ""}
    return f"Instagram @{p.get('ig_nome') or p['nome']}" if rede == "ig" else f"Facebook {p['nome']}"


def _bloquear(e: GraphError) -> None:
    """Meta blocked the app: stop sending, and give back what has not gone out yet as drafts (keeping its time), so
    nothing bursts out late on its own when access returns."""
    with lock:
        if fila.get("bloqueio"):
            return
        fila["bloqueio"] = {"msg": str(e), "em": int(time.time())}
        voltaram = 0
        for item in fila["itens"]:
            if item["status"] == "agendado" and _restantes(item) and not item.get("andamento"):
                item["status"] = "rascunho" if not item["resultados"] else "erro"
                voltaram += 1
        _salvar()
    _log(f"A Meta bloqueou o acesso do app ({e}). Nada sera postado ate liberar"
         + (f"; {voltaram} video(s) agendado(s) voltaram para Rascunhos." if voltaram else "."))


# 27/11/2026 (contingências, item 1): a send to a Page whose profile has its app blocked (the Janaina F, subcode 5258005)
# used to call _bloquear and give back the whole agenda. Now it marks that profile and its Pages (sem acesso), gives back
# only their scheduled videos and the other Pages go on. The global block stays for a block with no known profile and
# for a second profile blocked within BLOQUEIO_GLOBAL_JANELA_S (then it is the app as a whole).
BLOQUEIO_GLOBAL_JANELA_S = 30 * 60
_bloqueios_envio: dict[str, float] = {}  # profile id -> when a send to one of its Pages hit the app block


def _perfil_do_bloqueio(e: GraphError, pagina: dict | None) -> str:
    """The profile id a send's block belongs to, or "" when it is not a profile's block (or the profile is unknown)."""
    if not pagina:
        return ""
    c = contas()
    perfis = _perfis_lista(c)
    pf_id = str(pagina.get("perfil_id") or "")
    if not pf_id and len(perfis) == 1:  # a Page saved before profiles existed belongs to the only one
        pf_id = str(perfis[0].get("id") or "")
    if not pf_id:
        return ""
    marcado = pf_id in (fila["config"].get("perfis_bloqueados") or {})
    return pf_id if (_app_bloqueado(e) or marcado) else ""


def _bloquear_perfil(pf_id: str, e: GraphError, pid: str, dest: str = "", nome_item: str = "") -> bool:
    """Profile pf_id has its app blocked: record it (perfis_bloqueados), mark its Pages without access and give back
    their scheduled videos as drafts (keeping their time). False (nothing done) when another profile hit the block in
    the last BLOQUEIO_GLOBAL_JANELA_S: then the caller blocks everything (_bloquear)."""
    agora = time.time()
    with lock:
        for k in [k for k, t in _bloqueios_envio.items() if agora - t > BLOQUEIO_GLOBAL_JANELA_S]:
            del _bloqueios_envio[k]
        _bloqueios_envio[pf_id] = agora
        outros = sorted(k for k in _bloqueios_envio if k != pf_id)
    if outros:
        _log(f"App bloqueado em {len(outros) + 1} perfis diferentes em menos de "
             f"{BLOQUEIO_GLOBAL_JANELA_S // 60} min: bloqueio geral.")
        return False
    c = contas()
    perfis = _perfis_lista(c)
    pf = next((x for x in perfis if str(x.get("id") or "") == pf_id), {"id": pf_id, "nome": pf_id})
    rotulo = pf.get("rotulo") or pf.get("nome") or pf_id
    _perfis_bloqueados_agora({pf_id: (pf, e)}, set())
    do_perfil = [p for p in c.get("paginas", []) if (p.get("perfil_id") or "") == pf_id
                 or (len(perfis) == 1 and not p.get("perfil_id")) or p.get("id") == pid]
    _marcar_sem_acesso([(p["id"], p.get("nome") or p["id"], f"perfil {rotulo} com o app bloqueado pela Meta")
                        for p in do_perfil])
    pids = {p["id"] for p in do_perfil}
    voltaram = 0
    with lock:
        for item in fila["itens"]:
            rest = _restantes(item)
            if (item["status"] == "agendado" and rest and not item.get("andamento")
                    and all(d.partition(":")[2] in pids for d in rest)):
                item["status"] = "rascunho" if not item["resultados"] else "erro"
                voltaram += 1
        _salvar()
    _log(f"App bloqueado no perfil {rotulo} ao enviar"
         + (f" · {_nome_destino(dest)} · {nome_item}" if dest else "")
         + f". So as Paginas desse perfil param ({len(pids)}); {voltaram} video(s) delas voltaram para Rascunhos "
           "(com o horario). As outras Paginas seguem postando.")
    return True


_bloq = {"checado": 0.0}


def _ainda_bloqueado() -> bool:
    """Every 30 minutes, ask Meta again with one Page token; clear the block once it answers."""
    if not fila.get("bloqueio"):
        return False
    agora = time.time()
    if agora - _bloq["checado"] < 1800:
        return True
    _bloq["checado"] = agora
    paginas = contas().get("paginas", [])
    if not paginas:
        return True
    try:
        graph("GET", "me", paginas[0]["token"], fields="id")
    except GraphError:
        return True
    with lock:
        fila.pop("bloqueio", None)
        _salvar()
    _log("A Meta liberou o acesso do app de novo. Agende os rascunhos quando quiser.")
    return False


_tokens = {"checado": 0.0}


def _checar_tokens() -> None:
    """Every TOKENS_CHECAR_S each Page's token is tried. Meta ends them all at once when the password changes or for
    security, and until a post or a reading fails nothing says so. No answer from Meta says nothing about the tokens."""
    agora = time.time()
    if agora - _tokens["checado"] < TOKENS_CHECAR_S:
        return
    _tokens["checado"] = agora
    paginas, caidas, ids = contas().get("paginas", []), [], []
    for p in paginas:
        try:
            graph("GET", "me", p["token"], fields="id")
        except GraphError as e:
            if e.code in ("rede", None):
                return
            if e.code == 190:
                caidas.append(p["nome"].strip())
                ids.append(p["id"])
        time.sleep(0.2)
    with lock:
        antes = fila.get("tokens_caidos")
        if caidas:
            fila["tokens_caidos"] = {"em": antes["em"] if antes else int(agora), "paginas": caidas, "ids": ids, "total": len(paginas)}
        else:
            fila.pop("tokens_caidos", None)
        if caidas != (antes or {}).get("paginas", []):
            _salvar()
    if caidas and not antes:
        _log(f"A Meta derrubou a conexao de {len(caidas)} de {len(paginas)} Pagina(s): reconecte em 1. Contas.")
        _alerta_discord("tokens_caidos", f"⚠️ **Conexão da Meta caiu em {len(caidas)} de {len(paginas)} Página(s):** {', '.join(caidas[:10])}. Reconecte em `1. Contas`.")
    elif antes and not caidas:
        _log("A conexao com a Meta voltou em todas as Paginas.")


CONFERIR_DEPOIS_S = 180       # Meta needs a moment after the time to publish a scheduled Reel
CONFERIR_DESISTE_S = 6 * 3600  # not out after this long: count it as failed
CONFERIR_SEGURADO_S = 2 * 3600  # still "scheduled" at Meta this long after its time: Meta is holding the Page's posts


def _conferir_meta() -> None:
    """A post only counts once Meta shows it: after its time, each Facebook video is looked up again. One Meta
    refused or removed becomes an error (with "Tentar de novo"); while the app is blocked, nothing is checked."""
    if _ainda_bloqueado():
        return
    agora, alvos = time.time(), []
    with lock:
        for item in fila["itens"]:
            for dest, r in item["resultados"].items():
                if not dest.startswith("fb:") or r["estado"] not in ("ok", "agendado_meta") or r.get("conf"):
                    continue
                desde = (item.get("quando") or r["em"]) if r["estado"] == "agendado_meta" else r["em"]
                if desde + CONFERIR_DEPOIS_S <= agora and r.get("conf_prox", 0) <= agora:
                    alvos.append((item["id"], dest, r["id"], desde))
    for iid, dest, vid, desde in alvos[:10]:
        pid = dest.partition(":")[2]
        pagina = _pagina(pid)
        if not pagina or pid in (fila["config"].get("sem_acesso") or {}):
            # 27/11/2026 (item 12): it used to be skipped in silence, so these posts were never confirmed nor cleaned
            if not pagina:
                _marcar_sem_acesso([(pid, ((fila["config"].get("sem_acesso") or {}).get(pid) or {}).get("nome") or pid,
                                     "a Pagina nao esta mais conectada no Kakashi")])
            with lock:
                item = _item(iid)
                if (r := item and item["resultados"].get(dest)) and not r.get("conf"):
                    r["conf"] = "nao_conferivel"
                    _salvar()
            continue
        novo = {}
        try:
            v = graph("GET", vid, pagina["token"], fields="status,published,permalink_url")
            st = v.get("status") or {}
            falhas = [f.get("message") for fase in ("uploading_phase", "processing_phase", "publishing_phase")
                      for f in ((st.get(fase) or {}).get("errors") or [])]
            fase = (st.get("publishing_phase") or {}).get("publish_status")
            # Meta answers published=True for a Reel it still holds as scheduled: only the publishing phase tells
            if v.get("published") and fase in (None, "published"):
                link = v.get("permalink_url") or ""
                novo = {"conf": "ok", **({"link": link if link.startswith("http") else "https://www.facebook.com" + link}
                                          if link else {})}
            elif st.get("video_status") == "error" or falhas:
                novo = {"estado": "erro", "erro": "a Meta recusou o video depois do envio"
                        + (f": {'; '.join(m for m in falhas if m)}" if any(falhas) else "")}
            elif fase == "scheduled" and agora - desde > CONFERIR_SEGURADO_S:
                novo = {"estado": "erro", "segurado": True,
                        "erro": "a Meta segurou o video: ficou agendado e nao publicou no horario"}
            elif agora - desde > CONFERIR_DESISTE_S:
                novo = {"estado": "erro", "erro": f"a Meta nao publicou o video (ficou como "
                                                  f"{st.get('video_status') or 'nao publicado'})"}
            else:
                novo = {"conf_prox": agora + 600}
        except GraphError as e:
            if e.bloqueio:
                _bloquear(e)
                return
            if e.code == 100:
                novo = {"estado": "erro", "erro": "o video nao existe mais na Pagina (apagado pela Meta ou por alguem)"}
            else:
                novo = {"conf_prox": agora + 600}
        with lock:
            item = _item(iid)
            r = item and item["resultados"].get(dest)
            if not r:
                continue
            r.update(novo)
            if novo.get("estado") == "erro":
                item["status"] = "erro"
            _salvar()
        if novo.get("segurado"):
            _destravar_agendados_meta(dest.partition(":")[2])
        elif novo.get("estado") == "erro":
            _log(f"ERRO · {_nome_destino(dest)} · {item['nome']} · {novo['erro']}")


_envio = {"ultimo": 0.0}


def _na_fila_de_envio() -> int:
    agora = time.time()
    return sum(len(_devidos(i, agora)) for i in fila["itens"] if i["status"] == "agendado")


def _ritmo_txt() -> str:
    n = _na_fila_de_envio()
    if n <= 1:
        return ""
    num = lambda x: f"{x:.1f}".rstrip("0").rstrip(".").replace(".", ",")  # 2,5 / 3
    return (f" Os envios para a Meta saem um a cada {num(ENVIO_INTERVALO_S / 60)} min, o mais cedo primeiro "
            f"({n} na fila, cerca de {num(total / 3600) + ' h' if (total := n * ENVIO_INTERVALO_S) >= 3600 else f'{total // 60:.0f} min'}): "
            "deixe o Kakashi aberto ate terminar.")


NUVEM_ESPERA_MAX_S = 15 * 60  # longest the PC waits for the cloud check before posting anyway
_inicio_painel = time.time()


def _esperando_nuvem() -> bool:
    """On the PC, no send before the cloud state was checked (nuvem_sync imported what GitHub Actions posted while
    the PC was off). On 11/11/2026 the panel posted an overdue video a minute before that import and the Reel went
    out twice. The cloud runner itself never waits; without the cloud tools, nothing to wait for."""
    if os.environ.get("GITHUB_ACTIONS"):
        return False
    try:
        import nuvem_sync
    except Exception:
        return False
    if not nuvem_sync.RCLONE_EXE.is_file() or nuvem_sync._estado_sync.get("checou_nuvem"):
        return False
    if time.time() - _inicio_painel > NUVEM_ESPERA_MAX_S:
        if not _esperando_nuvem.__dict__.get("avisou"):
            _esperando_nuvem.avisou = True
            _log("Nuvem: nao consegui conferir o que o GitHub Actions postou em 15 min; voltando a postar mesmo assim.")
        return False
    if not _esperando_nuvem.__dict__.get("logou"):
        _esperando_nuvem.logou = True
        _log("Nuvem: esperando conferir o que foi postado com o PC desligado antes de postar.")
    return True


# Last lock before posting a LATE video (13/11/2026: the cloud had posted 131 videos at night, the PC did not get
# that state back and re-posted 4 of them). A video this late is checked on the Page first.
TRAVA_ATRASO_S = 10 * 60
TRAVA_TOLERANCIA_S = 0.25  # Meta's length vs our ffprobe: up to 0.15 s apart on 13/11/2026


def _ja_na_meta(iid: int, dest: str, pagina: dict) -> dict | None:
    """The result to record when the Page already has this video: a Facebook video with the same length (within
    TRAVA_TOLERANCIA_S) posted since the item entered the queue, whose id no item of the queue knows. Only an unknown
    post counts (normally every post on the Page is in the queue), so a video the queue already holds never blocks
    another one. If Meta cannot be asked, None: the video goes out as before."""
    return _procurar_na_meta(iid, dest, pagina)[0]


def _procurar_na_meta(iid: int, dest: str, pagina: dict) -> tuple[dict | None, bool]:
    """_ja_na_meta, plus whether Meta could be asked at all (27/11/2026: an uncertain send is never sent again when
    Meta did not answer)."""
    with lock:
        item = _item(iid)
        if not item or not dest.startswith("fb:"):
            return None, False
        dur = float((item.get("info") or {}).get("dur") or 0)
        desde = int(min(item.get("criado") or time.time(), item.get("quando") or time.time())) - 3600
        conhecidos = {r.get("id") for i in fila["itens"] for r in i.get("resultados", {}).values() if r.get("id")}
        if item.get("repost_de") and (rep := _rep()):
            conhecidos |= rep.ids_do_mp4(item["repost_de"])
        # 15/11/2026: a cancelled repost (14/11 06:09) took the 02:09 Reel of another item of the same Page and the
        # same length (01:25), which then went out twice. A video belongs to the waiting item whose time is closest.
        meu_q = int(item.get("quando") or desde)
        rivais = [(int(i.get("quando") or 0), float((i.get("info") or {}).get("dur") or 0)) for i in fila["itens"]
                  if i is not item and i.get("status") in ("agendado", "erro") and dest in i.get("destinos", [])
                  and (i.get("resultados", {}).get(dest) or {}).get("estado") != "ok"]
    if not dur:
        return None, False
    try:
        dados = graph("GET", f"{pagina['id']}/videos", pagina["token"], fields="id,created_time,length",
                      since=desde, limit=50)
    except (GraphError, OSError, http.client.HTTPException) as e:
        _log(f"Trava: nao consegui conferir na Meta ({e}) · {_nome_destino(dest)}")
        return None, False
    for v in dados.get("data", []):
        if not v.get("id") or v["id"] in conhecidos:
            continue
        tam = float(v.get("length") or 0)
        if abs(tam - dur) <= TRAVA_TOLERANCIA_S:
            try:
                em = int(datetime.strptime(v["created_time"], "%Y-%m-%dT%H:%M:%S%z").timestamp())
            except (KeyError, ValueError):
                em = int(time.time())
            if any(q and abs(tam - d) <= TRAVA_TOLERANCIA_S and abs(em - q) < abs(em - meu_q) for q, d in rivais):
                continue
            return {"id": v["id"], "tipo": "reels", "link": f"https://www.facebook.com/reel/{v['id']}/",
                    "estado": "ok", "em": em, "conf": "ok", "trava": True}, True
    return None, True


def _postar_devidos() -> None:
    """One send to Meta per pass, at most one every ENVIO_INTERVALO_S, the earliest time first. A video scheduled
    far ahead is handed to Meta in its turn (Meta then holds it); one whose time is less than NATIVO_MIN_S away
    waits for its time and goes out directly. 27/11/2026: a send cut after it went out is "incerto" (never retried by
    itself, see _resolver_incertos), and a Page without access or with incertos_travam uncertain sends today waits."""
    if fila.get("bloqueio") or time.time() - _envio["ultimo"] < ENVIO_INTERVALO_S or _esperando_nuvem():
        return
    agora = time.time()
    with lock:
        caidas = (fila.get("tokens_caidos") or {}).get("ids", [])  # those wait for the reconnection, with no error
        paradas = _paginas_sem_envio()  # no access, or stopped by uncertain sends: they wait too, with no error
        alvos = sorted((i.get("quando") or 0, i["id"], d, meta) for i in fila["itens"] if i["status"] == "agendado"
                       for d, meta in _devidos(i, agora) if d.partition(":")[2] not in caidas
                       and d.partition(":")[2] not in paradas)
    for _, iid, dest, meta in alvos:
        pid = dest.partition(":")[2]
        with lock:
            item = _item(iid)
            if not item or item["status"] != "agendado" or dest in item["resultados"]:
                continue
            if novo := _respiro(item, dest, agora):
                lim_item = _limite(dia_da_roleta(item.get("quando") or agora))
                if novo > lim_item and not item["resultados"]:
                    # 02/12/2026 (regra do usuário): adiar passaria das 10h30 da manhã; volta para rascunho
                    item["status"] = "rascunho"
                    _salvar()
                    _log(f"Voltou para rascunho · {_nome_destino(dest)} · {item['nome']} · com 3h do ultimo video "
                         f"passaria das {LIMITE_TXT} da manha")
                    continue
                if novo != item.get("quando"):
                    item["quando"] = novo
                    _cascata(item, pid)
                    _salvar()
                    _log(f"Adiado para {_quando_txt(novo)} · {_nome_destino(dest)} · {item['nome']} · 3h depois do ultimo video da Pagina")
                continue
            if meta and item.get("quando") and item["quando"] - time.time() < NATIVO_MIN_S:
                item["quando"] = int(time.time() + NATIVO_MIN_S + 60)
                _cascata(item, pid)  # 27/11/2026 (item 19): the Page's next videos move too, keeping the 3h
                _salvar()
            item["andamento"] = f"Enviando para {_nome_destino(dest)}..."
            if fila["config"].get("envio_incerto", True):
                # 27/11/2026 (item 1): marked before the upload; if the panel dies in the middle, iniciar() turns it
                # into an uncertain send instead of sending it again
                item["enviando_desde"], item["enviando_dest"] = int(time.time()), dest
                _salvar()
            path, legenda, info = VIDEOS / item["arquivo"], item["legenda"], item["info"]
            ia = bool(fila["config"].get("etiqueta_ia", True))  # 09/12/2026: switch "Etiqueta de IA" (Postagem)
            quando = item["quando"] if meta else None
            pagina = _pagina(pid)
            # A late video is checked on the Page before going out; a repost always is (since 15/11/2026): the same
            # MP4 goes to the same Page more than once, and that is where the duplicates of 15/11 came from.
            atrasado = (not meta and (item.get("quando") or agora) < agora - TRAVA_ATRASO_S) or bool(item.get("repost_de"))
            nome_item = item["nome"]
        if os.environ.get("GITHUB_ACTIONS") and not path.is_file():
            # 15/11/2026: two reposts reached the Nuvem without their MP4 and burnt 3 tries into "erro". The video is
            # on the PC: leave it scheduled for the PC instead of failing it here.
            with lock:
                if item := _item(iid):
                    _fim_envio(item)
                    item["so_pc"] = True
                    _salvar()
            _log(f"Arquivo nao chegou a Nuvem; fica para o PC postar quando voltar · {_nome_destino(dest)} · {nome_item}")
            continue
        if atrasado and pagina and (achado := _ja_na_meta(iid, dest, pagina)):
            with lock:
                if item := _item(iid):
                    item["resultados"][dest] = achado
                    _fim_envio(item)
                    item.pop("tentativas", None)
                    if not _restantes(item):
                        item["status"] = _status_final(item, time.time())
                    _salvar()
            _log(f"Ja estava na Meta, nao repostei · {_nome_destino(dest)} · {nome_item} · saiu em "
                 f"{_quando_txt(achado['em'])} (mesma duracao, video que a fila nao conhecia)")
            continue
        bloqueio, restrita, incerto = None, False, False
        try:
            if not pagina:
                raise GraphError("essa Pagina nao esta mais conectada")
            res = _enviar(dest, pagina, path, legenda, info, quando, ia=ia)
            res["estado"] = "agendado_meta" if quando else "ok"
            if dest.startswith("ig:"):
                res["conf"] = "ok"  # Instagram only answers once the Reel is out, with its link
        except (GraphError, OSError, KeyError) as e:
            if isinstance(e, GraphError) and e.code == "rede":  # internet down for a moment: same video next turn
                _envio["ultimo"] = time.time()
                with lock:
                    if item := _item(iid):
                        _fim_envio(item)
                        _salvar()
                _log(f"Sem internet agora; tento de novo em {f'{ENVIO_INTERVALO_S / 60:g}'.replace('.', ',')} min · {_nome_destino(dest)}")
                return
            if isinstance(e, GraphError) and e.code == 190:  # the token fell before the check saw it: test them now
                _envio["ultimo"] = time.time()
                _tokens["checado"] = 0
                with lock:
                    if item := _item(iid):
                        _fim_envio(item)
                        _salvar()
                _log(f"Token recusado; o video espera a reconexao · {_nome_destino(dest)}")
                return
            if isinstance(e, GraphError) and e.code == "incerto" and fila["config"].get("envio_incerto", True):
                # 27/11/2026 (item 1): Meta may have posted it and only the answer got lost. Before, this was a
                # "temporary failure" retried 3 times by itself, and the video could go out twice
                incerto = True
                res = {"estado": "incerto", "meta": bool(quando),
                       "erro": f"envio incerto ({e}): a Meta pode ter publicado. O Kakashi confere na Pagina e nao "
                               "reenvia sozinho",
                       **({"id_envio": e.video_id} if getattr(e, "video_id", None) else {})}
            else:
                res = {"estado": "erro", "erro": str(e)}
            if isinstance(e, GraphError) and (e.bloqueio or _app_bloqueado(e)):
                bloqueio = e
            restrita = isinstance(e, GraphError) and e.code == RESTRICAO_COD
        _envio["ultimo"] = time.time()
        if bloqueio and (pf_bloq := _perfil_do_bloqueio(bloqueio, pagina)):
            # 27/11/2026 (contingências, item 1): the app of this Page's profile is blocked, not the whole Kakashi:
            # only that profile's Pages stop; the others go on (the global block needs a second profile in 30 min)
            with lock:
                if item := _item(iid):
                    _fim_envio(item)
                    _salvar()
            if _bloquear_perfil(pf_bloq, bloqueio, pid, dest, nome_item):
                return
        if res.get("estado") == "erro" and not bloqueio and not restrita:
            with lock:
                item = _item(iid)
                tent = int((item or {}).get("tentativas") or 0) + 1
                if item and tent < 3:
                    item["tentativas"] = tent
                    _fim_envio(item)
                    item["quando"] = int(max(item.get("quando") or 0, time.time()) + 600)
                    _salvar()
                    _log(f"Falha temporaria ({res['erro']}); tentativa automatica {tent}/3 em 10 min · {_nome_destino(dest)} · {item['nome']}")
                    continue
        res["em"] = int(time.time())
        with lock:
            item = _item(iid)
            if item:
                if res.get("estado") != "erro":
                    item.pop("tentativas", None)
                item["resultados"][dest] = res
                _fim_envio(item)
                if not _restantes(item):
                    item["status"] = _status_final(item, time.time())
                if res.get("estado") in ("ok", "agendado_meta"):
                    _md5_registrar(item, pid)
                _salvar()
        if item and res.get("id") and dest.startswith("fb:"):
            radar_mod = sys.modules.get("radar")
            if radar_mod and hasattr(radar_mod, "registrar_item"):
                try:
                    radar_mod.registrar_item(item, dest, res["id"])
                except Exception:
                    pass
        verbo = {"ok": "Postado", "agendado_meta": f"Agendado na Meta para {_quando_txt(quando or 0)}",
                 "incerto": "ENVIO INCERTO"}.get(res["estado"], "ERRO")
        _log(f"{verbo} · {_nome_destino(dest)} · {item['nome'] if item else iid}" +
             (f" · {res['erro']}" if res.get("erro") else ""))
        if incerto:
            _alerta_discord(f"incerto:{iid}:{dest}", f"⚠️ **Envio incerto** (a conexão caiu depois do envio; a Meta pode ter "
                            f"publicado)\nPágina: **{_nome_destino(dest)}**\nVídeo: `{item['nome'] if item else iid}`\n"
                            "O Kakashi confere na Página e não reenvia sozinho.")
            _contar_incerto(pid)
        elif res.get("estado") == "erro" and not bloqueio:
            _alerta_discord(f"erro:{iid}:{dest}", f"❌ **Falha ao postar vídeo (após 3 tentativas)**\nPágina: **{_nome_destino(dest)}**\nVídeo: `{item['nome'] if item else iid}`\nMotivo: {res.get('erro', '')}")
        if bloqueio:
            _bloquear(bloqueio)
        if restrita:
            _pagina_restrita(pid, res["erro"])
        break


def _respiro(item: dict, dest: str, agora: float) -> int | None:
    """A video whose time came late (the PC slept, a retry, a time typed by hand) must still be INTERVALO_PAGINA_S away
    from the Page's other videos already with Meta: posting several at once is what got a Page limited. Returns the
    new time, or None when this one can go. Caller holds `lock`."""
    q = max(item.get("quando") or agora, agora)  # a late one goes out now, not at its old time

    def saiu(o: dict) -> float | None:  # when the other video goes (or went) out on the Page
        r = o["resultados"].get(dest) or {}
        return r.get("em") if r.get("estado") == "ok" else o.get("quando") if r.get("estado") == "agendado_meta" else None

    perto = [t for o in fila["itens"] if o is not item and (t := saiu(o)) and abs(t - q) < INTERVALO_PAGINA_S]
    if not perto:
        return None
    # Round UP to the next full minute (+ 59) so novo - max(perto) is always >= INTERVALO_PAGINA_S
    novo = ((int(max(max(perto) + INTERVALO_PAGINA_S, agora + 15 * 60)) + 59) // 60) * 60
    return novo if novo != item.get("quando") else None


def _cascata(item: dict, pid: str) -> int:
    """27/11/2026 (item 19, written as a known flaw in Kakashi/Postagem.md since 11/11): when a video's time moves later
    (now + 21 min for Meta's scheduler, or _respiro), the Page's next videos not handed to Meta yet move too, each
    INTERVALO_PAGINA_S after the one before, so the queue never shows two of them less than 3h apart. Caller holds
    `lock`. Returns how many moved."""
    if not fila["config"].get("cascata_atraso", True) or not item.get("quando"):
        return 0
    dest = f"fb:{pid}"
    seguintes = sorted((o for o in fila["itens"] if o is not item and o.get("quando") and o["quando"] >= item["quando"] - 60
                        and o["status"] in ("rascunho", "agendado") and not o.get("andamento")
                        and any(d.partition(":")[2] == pid for d in o["destinos"])
                        and not (o["resultados"].get(dest) or o["resultados"].get(f"ig:{pid}"))),
                       key=lambda o: (o["quando"], o["id"]))
    anterior, mudaram, voltaram = item["quando"], 0, 0
    for o in seguintes:
        if o["quando"] - anterior >= INTERVALO_PAGINA_S:
            break  # far enough: the ones after it already were
        novo = -(-int(anterior + INTERVALO_PAGINA_S) // 60) * 60
        if time.localtime(novo).tm_min == 0:
            novo += 2 * 60  # never on the hour
        if novo > _limite(dia_da_roleta(o["quando"])):
            # 02/12/2026 (regra do usuário): nada passa das 10h30 da manhã seguinte; sem horário, volta para rascunho
            o["status"], voltaram = "rascunho", voltaram + 1
            continue
        o["quando"], anterior, mudaram = novo, novo, mudaram + 1
    if mudaram:
        _log(f"{_nome_destino(dest)}: {mudaram} video(s) seguinte(s) andaram junto para manter 3h entre os videos")
    if voltaram:
        _log(f"{_nome_destino(dest)}: {voltaram} video(s) voltaram para rascunho: com 3h entre eles passariam das "
             f"{LIMITE_TXT} da manha")
    return mudaram


def _fim_envio(item: dict) -> None:
    item["andamento"] = ""
    item.pop("enviando_desde", None)
    item.pop("enviando_dest", None)


# ─── Uncertain sends (27/11/2026, item 1 of the Zerum comparison) ───
# A send whose connection was cut after it went out (or while the panel died in the middle of it) may have been posted.
# It is never sent again by itself: the Page is looked up (_ja_na_meta, same length and an id the queue does not know);
# found, it counts as posted; not found or no answer from Meta, it waits for the user ("Reenviar mesmo assim" runs the
# same lookup first; "Marcar como postado"). incertos_travam of them in one Roleta day stop the Page until the next one.
INCERTO_ESPERA_S = 5 * 60   # Meta needs a moment to list a video it has just taken
INCERTO_CHECAGENS = 3       # automatic lookups of one uncertain send, 10 min apart


def _travada_incertos(pid: str, dia: str | None = None) -> int:
    """How many uncertain sends stopped the Page today (0 when it is not stopped)."""
    lim = int(fila["config"].get("incertos_travam") or 0)
    reg = fila.get("incertos_dia", {}).get(pid) or {}
    hoje = dia or dia_da_roleta().date().isoformat()
    return reg.get("n", 0) if lim and reg.get("dia") == hoje and reg.get("n", 0) >= lim else 0


def _paginas_sem_envio() -> set[str]:
    """Pages nothing is sent to now: no access while still connected (a profile with the app blocked: its videos wait;
    a Page gone from every profile fails as before, "essa Pagina nao esta mais conectada") or stopped by uncertain
    sends today. Caller holds `lock`."""
    hoje = dia_da_roleta().date().isoformat()
    conectadas = {p["id"] for p in contas().get("paginas", [])}
    return (set(fila["config"].get("sem_acesso") or {}) & conectadas) | {
        pid for pid in fila.get("incertos_dia", {}) if _travada_incertos(pid, hoje)}


def _contar_incerto(pid: str) -> None:
    hoje = dia_da_roleta().date().isoformat()
    lim = int(fila["config"].get("incertos_travam") or 0)
    with lock:
        dias = fila.setdefault("incertos_dia", {})
        for p in [p for p, r in dias.items() if r.get("dia") != hoje]:
            del dias[p]  # only today's count matters
        reg = dias.setdefault(pid, {"dia": hoje, "n": 0})
        reg["n"] += 1
        travou = bool(lim) and reg["n"] == lim
        if travou:
            reg["desde"] = int(time.time())
        _salvar()
    if travou:
        nome = _nome_destino(f"fb:{pid}")
        _log(f"{nome}: {lim} envios incertos hoje. A Pagina nao recebe envios ate o dia seguinte (o dia vira as {FIM_DO_DIA_H}h).")
        _alerta_discord(f"incertos:{pid}:{hoje}", f"⛔ **{nome}: {lim} envios incertos hoje.** A Página fica sem envios até o "
                        f"dia seguinte (vira às {FIM_DO_DIA_H}h). Confira na Página o que saiu e use “Reenviar mesmo assim” "
                        "ou “Marcar como postado” na aba Postagem.")


def _achado_para(r: dict, achado: dict, item: dict) -> dict:
    """What the lookup found, as the result: a scheduled send that is there stays "agendado_meta" (checked later by
    _conferir_meta) while its time has not come."""
    if r.get("meta") and (item.get("quando") or 0) > time.time():
        return {k: v for k, v in achado.items() if k not in ("conf",)} | {"estado": "agendado_meta"}
    return achado


def _resolver_incertos() -> None:
    """Worker step: each uncertain Facebook send is looked up on its Page (INCERTO_CHECAGENS times, 10 min apart);
    found, it counts as posted. Nothing is ever sent again from here."""
    if not fila["config"].get("envio_incerto", True) or fila.get("bloqueio"):
        return
    agora = time.time()
    with lock:
        alvos = [(i["id"], d) for i in fila["itens"] for d, r in i["resultados"].items()
                 if r.get("estado") == "incerto" and d.startswith("fb:") and r.get("checagens", 0) < INCERTO_CHECAGENS
                 and r.get("checar_em", r.get("em", 0) + INCERTO_ESPERA_S) <= agora]
    for iid, dest in alvos[:3]:
        pagina = _pagina(dest.partition(":")[2])
        achado, respondeu = _procurar_na_meta(iid, dest, pagina) if pagina else (None, False)
        with lock:
            item = _item(iid)
            r = item and item["resultados"].get(dest)
            if not r or r.get("estado") != "incerto":
                continue
            if achado:
                item["resultados"][dest] = _achado_para(r, achado, item)
                if not _restantes(item):
                    item["status"] = _status_final(item, time.time())
                _md5_registrar(item, dest.partition(":")[2])
            else:
                r.update(checagens=r.get("checagens", 0) + 1, checar_em=int(agora) + 600,
                         conferido="nao_achado" if respondeu else "sem_resposta")
            _salvar()
        if achado:
            _log(f"Envio incerto conferido: estava na Meta (saiu {_quando_txt(achado['em'])}) · {_nome_destino(dest)} · {item['nome']}")


def _reconciliar_envios() -> int:
    """On opening: a video still marked as being sent means the panel closed in the middle of the upload. Meta may have
    it, so it becomes an uncertain send for that destination instead of going out again. Caller holds `lock`."""
    n = 0
    for item in fila["itens"]:
        dest = item.pop("enviando_dest", None)
        desde = item.pop("enviando_desde", None)
        if not dest or not desde or dest in item["resultados"] or not fila["config"].get("envio_incerto", True):
            continue
        item["resultados"][dest] = {"estado": "incerto", "em": int(desde), "meta": bool(item.get("quando") and
                                                                                      item["quando"] > desde + NATIVO_MIN_S),
                                    "erro": "envio incerto: o painel fechou no meio do envio. O Kakashi confere na "
                                            "Pagina e nao reenvia sozinho"}
        if not _restantes(item):
            item["status"] = _status_final(item, time.time())
        n += 1
    return n


def incerto(body: dict) -> str:
    """The user's call on an uncertain send: {"id", "acao": "reenviar" | "postado", "dest" (optional: all of them)}.
    "reenviar" looks the video up on the Page first: found, it is marked posted; Meta not answering, nothing is sent."""
    acao = body.get("acao")
    if acao not in ("reenviar", "postado"):
        raise Recusa("Acao invalida.")
    with lock:
        item = _item(body.get("id"))
        if not item:
            raise Recusa("Video nao encontrado na fila.")
        dests = [d for d, r in item["resultados"].items() if r.get("estado") == "incerto"
                 and (not body.get("dest") or d == body.get("dest"))]
        if not dests:
            raise Recusa("Esse video nao tem envio incerto.")
        if item.get("andamento"):
            raise Recusa("Esse video esta sendo enviado agora. Espere terminar.")
    if acao == "postado":
        with lock:
            for d in dests:
                r = item["resultados"][d]
                item["resultados"][d] = {"estado": "ok", "em": r.get("em") or int(time.time()), "conf": "ok", "manual": True,
                                         **({"id": r["id_envio"]} if r.get("id_envio") else {})}
                _md5_registrar(item, d.partition(":")[2])
            if not _restantes(item):
                item["status"] = _status_final(item, time.time())
            _salvar()
        _log(f"Marcado como postado pelo usuario (envio incerto) · {item['nome']}")
        return "Marcado como postado."
    achados, sem_resposta, reenviar = [], [], []
    for d in dests:
        pagina = _pagina(d.partition(":")[2])
        if d.startswith("fb:"):
            achado, respondeu = _procurar_na_meta(item["id"], d, pagina) if pagina else (None, False)
            if achado:
                achados.append((d, achado))
                continue
            if not respondeu:
                sem_resposta.append(d)
                continue
        reenviar.append(d)  # Instagram cannot be looked up: the user decided
    with lock:
        for d, achado in achados:
            item["resultados"][d] = _achado_para(item["resultados"][d], achado, item)
            _md5_registrar(item, d.partition(":")[2])
        for d in reenviar:
            item["resultados"].pop(d, None)
        if reenviar:
            item["status"] = "agendado"
            if (item.get("quando") or 0) < time.time():
                item["quando"] = int(time.time())
        elif not _restantes(item):
            item["status"] = _status_final(item, time.time())
        _salvar()
    if reenviar:
        wake.set()
    partes = ([f"ja estava na Meta em {', '.join(_nome_destino(d) for d, _ in achados)}: marcado como postado, sem reenviar"]
              if achados else []) + \
        ([f"a Meta nao respondeu para conferir {', '.join(map(_nome_destino, sem_resposta))}: nada foi reenviado, tente "
          "de novo em instantes"] if sem_resposta else []) + \
        ([f"reenviando para {', '.join(map(_nome_destino, reenviar))} (nao estava na Pagina)"] if reenviar else [])
    _log(f"Envio incerto · {item['nome']} · " + "; ".join(partes))
    msg = "; ".join(partes)
    if sem_resposta and not achados and not reenviar:
        raise Recusa(msg[0].upper() + msg[1:] + ".")
    return msg[0].upper() + msg[1:] + "."


RESTRICAO_COD = 368  # Meta: "for security reasons your account has limited access for a few days"


def _destravar_agendados_meta(pid: str) -> None:
    """Meta's native Reel scheduler held a SCHEDULED video past its time without publishing it. Instead of pausing the
    Page and throwing its videos back to draft, switch this Page to direct publishing at the scheduled time
    (video_state='PUBLISHED', meta=False), delete the stuck scheduled uploads at Meta, and keep the videos scheduled
    in the queue (3 hours apart). If the Page is truly restricted (e.g. code 368), direct publishing will report it."""
    with lock:
        sem_sched = fila["config"].setdefault("sem_agendamento_meta", [])
        if pid not in sem_sched:
            sem_sched.append(pid)
        na_meta = [(i["id"], d, r["id"]) for i in fila["itens"] for d, r in i["resultados"].items()
                   if d.partition(":")[2] == pid and r.get("id") and not i["andamento"]
                   and (r.get("segurado") or (r.get("estado") == "agendado_meta" and r.get("conf") != "ok"))]
    tirados = {(iid, d) for iid, d, vid in na_meta if _tirar_da_meta(pid, vid)}
    reagendados = []
    with lock:
        for i in fila["itens"]:
            if i["andamento"]:
                continue
            for d in [d for d, r in i["resultados"].items() if d.partition(":")[2] == pid
                      and ((i["id"], d) in tirados or r.get("segurado"))]:
                i["resultados"].pop(d, None)
                i["status"] = "agendado"
                if i not in reagendados:
                    reagendados.append(i)
        _horarios_na_pagina(pid, reagendados)
        _salvar()
    nome = (_pagina(pid) or {}).get("nome", pid)
    _log(f"{nome}: agendador da Meta segurou o Reel; {len(reagendados)} video(s) passaram para envio direto (PUBLISHED) pelo Kakashi.")


def _pagina_restrita(pid: str, erro: str, motivo: str = "a Meta limitou a Página (código 368)") -> None:
    """Meta refused a post because the Page is limited (code 368), or is holding its scheduled Reels. Trying its next
    videos would only collect the same answer, so the Page is paused on the Roleta at once (Reativar brings it back,
    phase kept). What Meta holds for it and has not published is deleted there, or Meta could publish them all at once
    when it lets the Page go; those, and the ones it refused, come back as drafts on that same Page, kept off the
    Roleta's moves, with suggested times 3 hours apart (a draft with no time would go out at once on "Agendar"), for the
    user to schedule once the Page is fine. Its videos not handed to Meta yet go to the
    Pages their avatars have that day, still scheduled."""
    with roleta_lock:
        S = roleta_dados() or {}
    rid = next((r for r, p in roleta.casar_paginas(S, contas().get("paginas", [])).items() if p == pid), None) if S else None
    pausou = bool(rid) and not S["paginas"][rid].get("pausada")
    if pausou:
        p = S["paginas"][rid]
        hist = (p.get("historico") or []) + [{"data": datetime.now().date().isoformat(),
                                              "texto": f"Pausada sozinha: {motivo}"}]
        roleta_gravar({"op": "update", "caminho": f"paginas/{rid}", "dados": {"pausada": True, "historico": hist[-20:]}})
    with lock:
        na_meta = [(i["id"], d, r["id"]) for i in fila["itens"] for d, r in i["resultados"].items()
                   if d.partition(":")[2] == pid and r.get("id") and not i["andamento"]
                   and (r.get("segurado") or (r.get("estado") == "agendado_meta" and r.get("conf") != "ok"))]
    tirados = {(iid, d) for iid, d, vid in na_meta if _tirar_da_meta(pid, vid)}
    mudaram, parados, voltaram = 0, 0, []
    with lock:
        for i in fila["itens"]:
            if i["andamento"]:
                continue
            for d in [d for d, r in i["resultados"].items() if d.partition(":")[2] == pid
                      and ((i["id"], d) in tirados or (r.get("estado") == "erro" and not r.get("id")))]:
                i["resultados"].pop(d)  # nothing of it went out on this Page
                if not i["resultados"]:
                    i.update(status="rascunho", quando=None, auto=False)  # same Page, off the Roleta's moves
                    voltaram.append(i)
        _horarios_na_pagina(pid, voltaram)
        presos = [i for i in fila["itens"] if i["status"] == "agendado" and i.get("auto") and not i["resultados"]
                  and not i["andamento"] and any(d.partition(":")[2] == pid for d in i["destinos"])]
        for i in presos:
            i["destinos"], i["quando"] = [], None
        lang_restrita = _idioma((_pagina(pid) or {}).get("idioma"))
        for i in presos:
            lugar = _lugar_auto(i["nome"], idioma=i.get("idioma") or lang_restrita)
            if lugar and lugar[1]:
                i["destinos"], i["quando"] = _destinos_drive(lugar[0]), lugar[1]
                mudaram += 1
            else:
                i["status"] = "rascunho"  # nowhere to go yet: it waits as a draft
                parados += 1
        _salvar()
    nome = (_pagina(pid) or {}).get("nome", pid)
    texto = (f"{nome}: {motivo}." + (" Pausada na Roleta." if pausou else "")
             + (f" {len(tirados)} agendamento(s) cancelado(s) na Meta." if tirados else "")
             + (f" {len(voltaram)} video(s) voltaram para rascunho nela." if voltaram else "")
             + (f" {mudaram} video(s) foram para outras Paginas." if mudaram else "")
             + (f" {parados} voltaram para rascunho." if parados else ""))
    _log(texto)
    radar = sys.modules.get("radar")  # loaded by the panel; read here only, so no import cycle
    if pausou and radar and hasattr(radar, "_enviar_aviso"):
        radar._enviar_aviso(f"⛔ **{nome}: {motivo}**. Ela foi pausada na Roleta"
                            + (f", {len(tirados)} agendamento(s) foram cancelados na Meta" if tirados else "")
                            + (f" e {len(voltaram)} vídeo(s) voltaram para rascunho nela" if voltaram else "")
                            + ". Confira a Página no Meta Business Suite; quando estiver normal, use Reativar na aba Páginas da Roleta.")


def _horarios_na_pagina(pid: str, itens: list[dict]) -> None:
    """Suggested times on the Page for these drafts, in order, each 3 hours from the Page's other videos. Caller holds
    `lock`."""
    agora = time.time()
    for i in itens:
        i["quando"] = next((t for dia in _dias_postagem(agora) if (t := _vaga_no_dia(pid, dia, agora))), None)


def _tirar_da_meta(pid: str, vid: str) -> bool:
    """Deletes at Meta a video it holds and has not published. False when it is out, or Meta did not answer (the next
    detection tries again)."""
    p = _pagina(pid)
    if not p:
        return False
    try:
        v = graph("GET", vid, p["token"], fields="status")
        if ((v.get("status") or {}).get("publishing_phase") or {}).get("publish_status") == "published":
            return False
        graph("DELETE", vid, p["token"])
    except GraphError as e:
        return e.code == 100  # already gone at Meta
    return True


_auto = {"paginas": 0.0}


def _auto_paginas() -> None:
    """On opening and every hour: new Pages show up by themselves (and join the Roleta) while any saved user
    token lasts."""
    agora = time.time()
    c = contas()
    perfis = _perfis_lista(c)
    if agora - _auto["paginas"] < 3600 or not any(pf.get("token_vence", 0) > agora for pf in perfis):
        return
    _auto["paginas"] = agora
    try:
        msg = atualizar_paginas()
    except Recusa as e:
        if not getattr(e, "so_bloqueio", False):  # 27/11/2026: a blocked app is logged once a day, not every hour
            _log(f"Atualizacao automatica das Paginas: {e}")
        return
    if not msg.startswith("Nada novo"):
        _log(f"Paginas atualizadas sozinhas. {msg}")


_limpeza = {"ultima": 0.0}


def _esvaziar_lixeira(agora: float, dias: int) -> None:
    """Files taken off the queue are deleted for good limpar_dias after they went to the trash."""
    if not LIXEIRA.is_dir():
        return
    apagados, total = 0, 0
    with lock:
        quando = fila.setdefault("lixeira_em", {})
        presentes = {f.name: f for f in LIXEIRA.iterdir() if f.is_file()}
        for nome in list(quando):
            if nome not in presentes:
                del quando[nome]
        for nome, f in presentes.items():
            # a file already there without a date (from before this rule) gets the full wait from now
            if agora - quando.setdefault(nome, int(agora)) < dias * 86400:
                continue
            try:
                total += f.stat().st_size
                f.unlink()
                del quando[nome]
                apagados += 1
            except OSError:
                pass
        _salvar()
    if apagados:
        _log(f"Limpeza: {apagados} arquivo(s) da _lixeira com mais de {dias} dias apagados do PC ({total / 1e6:.0f} MB).")


def _limpar_postados() -> None:
    """Once an hour: posted videos older than limpar_dias leave the list and their copy here is deleted (the post
    stays on Facebook/Instagram), and the trash is emptied by the same rule. They do not come back: Drive and
    Kakashi remember what they already handed over."""
    agora = time.time()
    if agora - _limpeza["ultima"] < 3600:
        return
    _limpeza["ultima"] = agora
    dias = fila["config"]["limpar_dias"]
    _esvaziar_lixeira(agora, dias)

    def saiu(i: dict) -> float:  # when it went out: its time, or the last answer from Meta
        return max([i.get("quando") or 0] + [r.get("em", 0) for r in i["resultados"].values()])
    with lock:
        # only what Meta confirmed: a post that never showed up keeps its video here to send again. 27/11/2026: a post
        # of a Page without access ("nao_conferivel") leaves too, or it would stay forever (item 12)
        velhos = [i for i in fila["itens"] if i["status"] == "postado" and saiu(i) < agora - dias * 86400
                  and all(r.get("conf") in ("ok", "nao_conferivel") for r in i["resultados"].values())]
        for i in velhos:
            fila["itens"].remove(i)
        # 27/11/2026: a Page that left Kakashi (not connected any more) with nothing of hers left in the queue stops
        # being "sem acesso": there is nothing to wait for or check, and the mark would stay on the strip forever
        conectadas = {pg["id"] for pg in contas().get("paginas", [])}
        na_fila = {d.partition(":")[2] for i in fila["itens"] for d in i.get("destinos", [])}
        reg = fila["config"].setdefault("sem_acesso", {})
        for pid in [pid for pid in reg if pid not in conectadas and pid not in na_fila]:
            del reg[pid]
            _salvar()
        md5s = fila.setdefault("md5_paginas", {})
        for md5 in list(md5s):  # what went out more than MD5_GUARDA_DIAS ago is forgotten
            md5s[md5] = {p: t for p, t in md5s[md5].items() if t > agora - MD5_GUARDA_DIAS * 86400}
            if not md5s[md5]:
                del md5s[md5]
        if velhos:
            _salvar()
    if not velhos:
        return
    total = 0
    for i in velhos:
        f = VIDEOS / i["arquivo"]
        try:
            total += f.stat().st_size
            f.unlink()
        except OSError:
            pass
    _log(f"Limpeza: {len(velhos)} video(s) postado(s) ha mais de {dias} dias sairam da lista e foram apagados "
         f"do PC ({total / 1e6:.0f} MB).")


def _sincronizar_nuvem(forcar: bool = False) -> None:
    try:
        import nuvem_sync
        nuvem_sync.exportar_para_nuvem(forcar=forcar)
    except Exception:
        pass


# 27/11/2026 (contingências, item 6): an alert is marked as sent only after Discord took it. Before, the key was written
# first and the error swallowed, so a Discord hiccup lost the alert for 6h. Now a failed one waits in _alertas_pendentes
# and the worker tries it again (_reenviar_alertas), at most once every ALERTA_RETENTAR_S, for up to a day.
ALERTA_RETENTAR_S = 600
ALERTA_DESISTIR_S = 86400
_alertas_pendentes: dict[str, dict] = {}  # key -> {"texto", "tentou", "desde"}
_alertas_enviando: set[str] = set()
_webhook_cache: dict = {"marca": None, "url": ""}


def _webhook_discord() -> str:
    """The radar's webhook (radar.json config), read again only when radar.json changes (it is ~5 MB)."""
    f = DIR / "radar.json"
    try:
        marca = f.stat().st_mtime_ns
    except OSError:
        return ""
    if _webhook_cache["marca"] != marca:
        dados = _load(f, {})
        r_cfg = (dados.get("config") if isinstance(dados, dict) else None) or {}
        _webhook_cache.update(marca=marca, url=r_cfg.get("webhook") or r_cfg.get("webhook_relatorio") or "")
    return _webhook_cache["url"]


def _enviar_discord(texto: str) -> bool:
    url = _webhook_discord()
    if not url:
        return False
    corpo = json.dumps({"content": texto[:1900], "allowed_mentions": {"parse": []}}).encode()
    req = urllib.request.Request(url, corpo, {"Content-Type": "application/json", "User-Agent": "Kakashi-Postagem/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=15):
            return True
    except Exception:
        return False


def _alerta_discord(chave: str, texto: str) -> bool:
    """Send an operational alert to the Discord webhook configured in radar.json (at most once every 6h per key).
    True when it went out (now or within the last 6h); False when it did not (it is tried again by the worker)."""
    try:
        agora = int(time.time())
        with lock:
            alertas = fila.setdefault("alertas_discord", {})
            if agora - int(alertas.get(chave) or 0) < 6 * 3600:
                return True
            pend = _alertas_pendentes.get(chave)
            if pend and agora - pend["tentou"] < ALERTA_RETENTAR_S:
                pend["texto"] = texto
                return False
            if chave in _alertas_enviando:
                return False
            _alertas_enviando.add(chave)
        try:
            ok = _enviar_discord(texto)
        finally:
            with lock:
                _alertas_enviando.discard(chave)
        with lock:
            if not ok:
                _alertas_pendentes[chave] = {"texto": texto, "tentou": agora,
                                             "desde": (pend or {}).get("desde") or agora}
                for k in sorted(_alertas_pendentes, key=lambda k: _alertas_pendentes[k]["desde"])[:-100]:
                    del _alertas_pendentes[k]  # never more than 100 waiting
                return False
            _alertas_pendentes.pop(chave, None)
            alertas = fila.setdefault("alertas_discord", {})
            for k in [k for k, t in alertas.items() if agora - int(t or 0) > 7 * 86400]:
                del alertas[k]  # 27/11/2026: keys now carry a day or ids; old ones would pile up
            alertas[chave] = agora
        try:
            _salvar()
        except Exception:
            pass
        return True
    except Exception:
        return False


def _reenviar_alertas() -> None:
    """Worker step: alerts Discord did not take go again, each at most once every ALERTA_RETENTAR_S, for up to a day."""
    agora = time.time()
    with lock:
        for k in [k for k, p in _alertas_pendentes.items() if agora - p["desde"] > ALERTA_DESISTIR_S]:
            del _alertas_pendentes[k]
        devidos = [(k, p["texto"]) for k, p in _alertas_pendentes.items() if agora - p["tentou"] >= ALERTA_RETENTAR_S]
    for k, texto in devidos:
        _alerta_discord(k, texto)


def _checar_atrasos() -> None:
    """Warn on Discord if scheduled videos are overdue by >45 min and no upload happened in the last 15 min."""
    if fila.get("bloqueio"):
        return
    agora = time.time()
    if _envio["ultimo"] and agora - _envio["ultimo"] < 15 * 60:
        return
    with lock:
        caidas = set((fila.get("tokens_caidos") or {}).get("ids", [])) | _paginas_sem_envio()  # those wait on purpose
        atrasados = [
            i for i in fila.get("itens", [])
            if i.get("status") == "agendado" and i.get("quando") and agora - i["quando"] > 45 * 60
            and any(d.partition(":")[2] not in caidas for d, _ in _devidos(i, agora))
        ]
    if atrasados and (_envio["ultimo"] == 0 or agora - _envio["ultimo"] >= 15 * 60):
        mais_antigo = min(i["quando"] for i in atrasados)
        _alerta_discord(
            f"atraso:{int(mais_antigo // 3600)}",
            f"⚠️ **Alerta de Fila Atrasada no Kakashi:** {len(atrasados)} vídeo(s) estão agendados desde {_quando_txt(mais_antigo)} aguardando envio."
        )


def _manter_acordado() -> None:
    if sys.platform != 'win32':
        return
    try:
        import ctypes
        with lock:
            tem_pendente = any(i['status'] == 'agendado' and _restantes(i) for i in fila['itens'])
        ctypes.windll.kernel32.SetThreadExecutionState(0x80000001 if tem_pendente else 0x80000000)
    except Exception:
        pass


# 27/11/2026 (contingências, item 2): the worker must never die in silence. _log never raises, each step and the turn
# itself are guarded, ULTIMA_VOLTA says when the loop last moved (the panel warns when it stops) and garantir_worker()
# starts the thread again if it died. The free space of output/'s drive is checked every hour (_checar_disco).
ULTIMA_VOLTA: float = 0.0        # time.time() of the loop's last sign of life (start of a turn and after each step)
PASSO_ATUAL: dict = {}           # {"nome", "desde"} of the step running now (empty between turns)
DISCO_CHEIO: bool = False        # free space under disco_minimo_gb: no new video is copied in until it is freed
DISCO: dict = {"livre_gb": None, "checado": 0.0}
DISCO_CHECAR_S = 3600
DISCO_CHEIO_CHECAR_S = 300       # while full, looked at every 5 min so the copies resume soon after space is freed
_worker_thread: threading.Thread | None = None
_worker_lock = threading.Lock()
_PASSOS_DE_VIDEO = ("_scan_entrada", "_scan_drive", "_scan_kakashi")  # the steps that copy new videos in
_PASSOS_PROTEGIDO = ("_manter_acordado", "_avisar_estado", "_reenviar_alertas", "_checar_disco")  # run even then


def _pasta_existente(p: Path) -> Path:
    p = Path(p)
    while not p.exists() and p.parent != p:
        p = p.parent
    return p


def _checar_disco(forcar: bool = False) -> None:
    global DISCO_CHEIO
    agora = time.time()
    if not forcar and agora - DISCO["checado"] < (DISCO_CHEIO_CHECAR_S if DISCO_CHEIO else DISCO_CHECAR_S):
        return
    DISCO["checado"] = agora
    cfg = fila.get("config", {})
    aviso, minimo = float(cfg.get("disco_aviso_gb", 5) or 0), float(cfg.get("disco_minimo_gb", 1) or 0)
    try:
        livre = shutil.disk_usage(str(_pasta_existente(DIR))).free / 1024 ** 3
    except OSError:
        return
    DISCO["livre_gb"] = round(livre, 2)
    estava = DISCO_CHEIO
    DISCO_CHEIO = bool(minimo) and livre < minimo
    if DISCO_CHEIO and not estava:
        _log(f"DISCO QUASE CHEIO: {livre:.1f} GB livres (minimo {minimo:g} GB). Nenhum video novo entra na fila "
             "(Drive, pasta de entrada, Kakashi) ate liberar espaco.")
        _alerta_discord("disco_cheio", f"🛑 **Disco quase cheio no PC do Kakashi:** {livre:.1f} GB livres. Nenhum vídeo "
                        "novo entra na fila até liberar espaço (os agendados seguem saindo).")
    elif estava and not DISCO_CHEIO:
        _log(f"Espaco em disco liberado ({livre:.1f} GB livres): os videos novos voltam a entrar.")
    if aviso and livre < aviso and not DISCO_CHEIO:
        _alerta_discord("disco_baixo", f"⚠️ **Pouco espaço em disco no PC do Kakashi:** {livre:.1f} GB livres (aviso "
                        f"abaixo de {aviso:g} GB; abaixo de {minimo:g} GB os vídeos novos param de entrar).")


def _avisar_estado() -> None:
    """Worker step: files restored from their .bak and files in protected mode are logged and sent to Discord once
    (the queue cannot log while it is being loaded, before _alerta_discord exists). A protected file read again on
    every use (contas, roleta) is tried again here, so the worker resumes by itself once it is fixed by hand."""
    for r in [r for r in list(_protegidos.values()) if r.get("relida")]:
        if ler_estado(r["arquivo"], None, dono=r.get("dono", ""), relida=True) is not None:
            _log(f"{r['nome']} voltou a abrir: saiu do modo protegido.")
    with _estado_lock:
        restaurados, _restaurados[:] = list(_restaurados), []
        novos = [r for r in _protegidos.values() if not r.get("avisado")]
        for r in novos:
            r["avisado"] = True
    if restaurados:
        _log(f"Arquivo(s) estragado(s) voltaram da copia de seguranca (.bak): {', '.join(restaurados)}. O estragado "
             "ficou guardado como .corrompido.")
        _alerta_discord(f"restaurado:{int(time.time())}", "♻️ **Kakashi: arquivo estragado voltou da cópia de segurança "
                        f"(.bak):** {', '.join(restaurados)[:1500]}. O estragado ficou guardado como `.corrompido`.")
    for r in novos:
        parada = r.get("dono") == "postagem"
        _log(f"MODO PROTEGIDO: {r['nome']} nao abre e o .bak tambem nao ({r['erro']}). Nada e gravado nele ate voce "
             "decidir" + (": a rotina de postagem fica parada." if parada else "."))
        _alerta_discord(f"estado_protegido:{r['nome']}", f"🛑 **Kakashi em modo protegido: `{r['nome']}` não abre** e a "
                        f"cópia `.bak` também não ({r['erro'][:300]}). Nada é gravado nele até você decidir (corrigir à "
                        "mão e reiniciar o painel, ou começar vazio)." + (" A rotina de postagem fica parada." if parada else ""))


def _passos() -> tuple:
    return (_manter_acordado, _avisar_estado, _reenviar_alertas, _checar_disco, _sincronizar_nuvem, _checar_tokens,
            _auto_paginas, _scan_entrada, _scan_drive, _scan_kakashi, _ler_radar_postagem, _repor_auto, *EXTRA_PASSOS,
            _preencher_vagas_vazias, _postar_devidos, _acompanhar_meta, _conferir_meta, _resolver_incertos,
            _checar_atrasos, _limpar_postados, _md5_pendentes, _ensaio_diario)


def _pular_passo(passo) -> bool:
    """A step that must not run now: everything but the alerts while one of the queue's own files (fila, contas,
    roleta) is protected; a module's steps while its file is protected; the video copies while the disk is full."""
    nome = getattr(passo, "__name__", "")
    donos = {r.get("dono") for r in list(_protegidos.values())} - {"", None}
    if nome in _PASSOS_PROTEGIDO and getattr(passo, "__module__", None) == __name__:
        return False
    if "postagem" in donos:
        return True
    if getattr(passo, "__module__", None) in donos:
        return True
    return DISCO_CHEIO and nome in _PASSOS_DE_VIDEO


def _worker() -> None:
    global ULTIMA_VOLTA
    while True:
        try:
            ULTIMA_VOLTA = time.time()
            for passo in _passos():
                if _pular_passo(passo):
                    continue
                PASSO_ATUAL.update(nome=getattr(passo, "__name__", "?"), desde=time.time())
                try:
                    passo()
                except Exception as e:  # keep the loop alive whatever one pass hits
                    _log(f"Erro interno ({getattr(passo, '__name__', '?')}): {e}")
                ULTIMA_VOLTA = time.time()
            PASSO_ATUAL.clear()
        except Exception as e:  # even the guard failed (a bad EXTRA_PASSOS entry...): next turn
            try:
                print(f"[postagem] volta da rotina falhou: {e}", file=sys.stderr)
            except Exception:
                pass
        try:
            wake.wait(10)
            wake.clear()
        except Exception:
            time.sleep(10)


def _ligar_worker() -> threading.Thread:
    global _worker_thread
    with _worker_lock:
        if _worker_thread is None or not _worker_thread.is_alive():
            _worker_thread = threading.Thread(target=_worker, daemon=True, name="postagem-worker")
            _worker_thread.start()
        return _worker_thread


def garantir_worker() -> bool:
    """The panel calls this every minute: True when the worker thread had died and was started again. False when it is
    alive, or when iniciar() never started it (starting it without iniciar would skip its reconciliation of sends cut
    in the middle)."""
    global _worker_thread
    with _worker_lock:
        if _worker_thread is None or _worker_thread.is_alive():
            return False
        _worker_thread = threading.Thread(target=_worker, daemon=True, name="postagem-worker")
        _worker_thread.start()
    _log("A rotina de postagem tinha parado: religada.")
    return True


def iniciar() -> None:
    if any(r.get("dono") == "postagem" for r in list(_protegidos.values())):
        # 27/11/2026 (contingências, item 0): fila/contas/roleta did not open. Nothing is reconciled, synced with the
        # Nuvem or written: the worker only sends the alert and waits for the user
        _ligar_worker()
        return
    _sincronizar_nuvem(forcar=True)
    with lock:
        if "vistos" not in fila:
            _marcar_vistos()
        if n_inc := _reconciliar_envios():  # 27/11/2026: closed in the middle of a send: uncertain, not sent again
            _log(f"{n_inc} envio(s) ficaram incertos: o painel fechou no meio do envio. O Kakashi confere na Pagina.")
        for item in fila["itens"]:
            item["andamento"] = ""  # whatever was running when the panel closed starts over
        if fila["config"]["avatar_paginas"] is None:
            fila["config"]["avatar_paginas"] = _avatares_do_historico()
            if fila["config"]["avatar_paginas"]:
                _log(f"Mapa Avatar -> Pagina montado pelo que ja foi postado: {len(fila['config']['avatar_paginas'])} "
                     "avatar(es). Confira em Rodizio e horarios.")
        _salvar()
    _tirar_duplicados()
    with lock:
        if roleta_dados() and not fila["config"].get("roleta_migrada"):
            # drafts the fixed map placed before the Roleta was here count as the panel's own: placed again by it
            base = _drive()
            for i in fila["itens"]:
                if (i["origem"] == "drive" and i.get("fonte") and i["status"] in ("preparando", "rascunho")
                        and not i["resultados"] and Path(i["fonte"]).parent in (base, *(base / r for r in RODIZIO_POR_IDIOMA.values()))):
                    i["auto"] = True
            fila["config"]["roleta_migrada"] = True
        if roleta_dados():  # on opening, the panel's drafts are placed by today's Roleta and the current rules
            antes = {i["id"]: (i["destinos"], i["quando"]) for i in fila["itens"]}
            _aplicar_avatares(refazer="todos")
            if n := sum(1 for i in fila["itens"] if antes.get(i["id"]) != (i["destinos"], i["quando"])):
                _log(f"Roleta de Paginas: {n} rascunho(s) foram para a Pagina do avatar no dia da Roleta.")
        if n := _aplicar_avatares():
            _log(f"{n} rascunho(s) sem Pagina receberam a Pagina do seu avatar.")
        _salvar()
    for item in list(fila["itens"]):
        if item["status"] == "preparando":
            threading.Thread(target=_preparar, args=(item["id"],), daemon=True).start()
    try:
        criar_pastas_drive()
    except OSError:
        pass
    _ligar_worker()


# ─── Distribution rules (27/11/2026, from the Zerum comparison) ───
# docs/analises/zerum-x-kakashi-publicacao.md, items 2, 3, 4, 5, 7, 11, 13, 15 and 16. Each one reads its key in
# fila["config"] (see the top of this file) and is switched off there.


def _pids(item: dict) -> set[str]:
    return {d.partition(":")[2] for d in item.get("destinos", [])}


def _nomes_paginas(pids) -> str:
    sem = fila["config"].get("sem_acesso") or {}
    return ", ".join(((_pagina(p) or {}).get("nome") or (sem.get(p) or {}).get("nome") or p).strip() for p in pids)


# ── Item 3: the same MP4 never on two Pages ──
# Meta treats the same file on two Pages as repeated content. Until now only the copy number (copia_ja_na_pagina) and
# the champion's exclusivity kept it apart, so a manual placement, the Escala Cruzada or a Drive re-import could send
# one file to two Pages. A repost on its own Page is the same file on purpose and is never blocked.
MD5_GUARDA_DIAS = 120  # how long a posted MP4 is remembered after the cleaning took it off the list
_md5_cache: dict[tuple, str] = {}


def _md5_arquivo(path: Path) -> str | None:
    """The md5 of the whole file, cached by path + size + mtime so a GB file is read once."""
    try:
        st = Path(path).stat()
    except OSError:
        return None
    chave = (str(path), st.st_size, st.st_mtime_ns)
    if chave not in _md5_cache:
        h = hashlib.md5()
        try:
            with open(path, "rb") as f:
                while chunk := f.read(1 << 20):
                    h.update(chunk)
        except OSError:
            return None
        _md5_cache[chave] = h.hexdigest()
    return _md5_cache[chave]


def _md5_conflito(item: dict, pids) -> list[str]:
    """The Pages besides `pids` where this same MP4 already is (in the queue, posted, or posted and cleaned up)."""
    md5 = item.get("md5")
    if not md5:
        return []
    outras = set(fila.get("md5_paginas", {}).get(md5, {}))
    for o in fila["itens"]:
        if o is not item and o.get("md5") == md5 and (item.get("id") is None or o["id"] != item["id"]):
            outras |= _pids(o) | {d.partition(":")[2] for d in o.get("resultados", {})}
    return sorted(outras - set(pids))


def _md5_bloqueia(item: dict, pids) -> bool:
    return fila["config"].get("md5_entre_paginas") == "bloquear" and bool(_md5_conflito(item, pids))


def _md5_depois_de_preparar(item: dict) -> None:
    """Once the md5 is known: a video the panel placed by itself on a Page while the same file is on another one goes
    back to a draft without a Page (a Page's Drive folder or the user's choice keeps it, and scheduling asks first).
    Caller holds `lock`."""
    if fila["config"].get("md5_entre_paginas") != "bloquear" or item.get("repost_de") or not item.get("auto"):
        return
    if item["destinos"] and (outras := _md5_conflito(item, _pids(item))):
        item["destinos"], item["quando"] = [], None
        item["avisos"].append(f"O mesmo MP4 ja esta (ou ja foi) em {_nomes_paginas(outras)}: ficou sem Pagina. "
                              "Precisa de um video regerado.")
        _log(f"Mesmo MP4 em outra Pagina ({_nomes_paginas(outras)}): {item['nome']} ficou sem Pagina")


def _md5_registrar(item: dict, pid: str, quando: float | None = None) -> None:
    """Caller holds `lock`."""
    if item.get("md5"):
        fila.setdefault("md5_paginas", {}).setdefault(item["md5"], {})[pid] = int(quando or time.time())


def _md5_pendentes() -> None:
    """Worker step: the md5 of videos that came in before this rule, a few per pass (each file is read once)."""
    with lock:
        alvos = [(i["id"], VIDEOS / i["arquivo"]) for i in fila["itens"]
                 if "md5" not in i and i["status"] != "preparando" and i.get("arquivo")][:3]
    for iid, f in alvos:
        md5 = _md5_arquivo(f)
        with lock:
            item = _item(iid)
            if not item or "md5" in item:
                continue
            item["md5"] = md5 or ""  # "": the file is gone, not tried again
            for d, r in item["resultados"].items():
                if r.get("estado") in ("ok", "agendado_meta"):
                    _md5_registrar(item, d.partition(":")[2], r.get("em"))
            _salvar()


# ── Radar data (read only): dead Pages (item 4), the ramp's early graduation (item 2), learned times (item 15) ──
RADAR_LER_S = 600            # the radar is read again every 10 minutes...
APRENDER_S = 3600            # ...and the posting times are learned again every hour
MADURO_S = 24 * 3600         # a younger video says nothing yet (radar.MADURO_H)
HORA_MIN_POSTS = 3           # a 1-hour band needs this many new videos of the Page to be compared
RADAR_REPOSTS = ("Repost", "Remix")  # radar.REPOSTS: never in a Page's normal
_radar_pg: dict = {"lido": 0.0, "aprendido_em": 0.0, "formadas": set(), "aprendidos": {}}


def _radar_posts() -> dict:
    radar = sys.modules.get("radar")  # loaded by the panel; read here only, so no import cycle
    posts = (getattr(radar, "estado", None) or {}).get("posts") if radar else None
    if posts is None:
        posts = _load(DIR / "radar.json", {}).get("posts") or {}
    return dict(posts)


def _ineditos_por_pagina(posts: dict, agora: float, formatura: int = 0) -> tuple[dict[str, list], set[str]]:
    """(page id -> [(created, views)] of its new videos at least MADURO_S old, the Pages with a new video of
    `formatura` views or more at any age)."""
    por_pagina, formadas = {}, set()
    for p in posts.values():
        dest = str(p.get("dest") or "")
        if not dest.startswith("fb:") or p.get("views") is None or p.get("formato") in RADAR_REPOSTS:
            continue
        pid = dest.partition(":")[2]
        if formatura and p["views"] >= formatura:
            formadas.add(pid)
        if p.get("criado") and agora - p["criado"] >= MADURO_S:
            por_pagina.setdefault(pid, []).append((int(p["criado"]), int(p["views"])))
    return por_pagina, formadas


def _calc_horarios_aprendidos(por_pagina: dict[str, list], min_posts: int) -> dict[str, dict]:
    """27/11/2026 (item 15): a Page with min_posts new videos measured gets the 3 one-hour bands with the best median
    score (views / the Page's median), at least INTERVALO_PAGINA_S apart and inside the posting window (11h to 10h30),
    instead of the default 11h/14h/17h. The radar's own faixa_horario has 6-hour bands, too wide to give 3 times 3h
    apart, so the bands here are of one hour."""
    janela = (HORA_LIMITE_H - FIM_DO_DIA_H) % 24  # 23: from 11h to 9h (one-hour bands that end by 10h30)
    passo = INTERVALO_PAGINA_S // 3600
    out = {}
    for pid, lista in por_pagina.items():
        n = len(lista)
        if n < min_posts:
            out[pid] = {"horarios": None, "posts": n, "motivo": f"{n} inéditos medidos no radar; aprende com {min_posts}"}
            continue
        base = median(v for _, v in lista) or 1
        por_hora: dict[int, list] = {}
        for criado, v in lista:
            por_hora.setdefault(time.localtime(criado).tm_hour, []).append(v / base)
        cands = sorted(((median(s), len(s), h) for h, s in por_hora.items()
                        if len(s) >= HORA_MIN_POSTS and (h - FIM_DO_DIA_H) % 24 < janela), reverse=True)
        escolhidos = []
        for sc, k, h in cands:
            pos = (h - FIM_DO_DIA_H) % 24
            if all(abs(pos - p2) >= passo for p2, _, _ in escolhidos):
                escolhidos.append((pos, h, sc))
            if len(escolhidos) == 3:
                break
        if len(escolhidos) < 3:
            out[pid] = {"horarios": None, "posts": n,
                        "motivo": f"{n} inéditos, mas só {len(escolhidos)} faixa(s) de 1h com {HORA_MIN_POSTS}+ vídeos "
                                  "e 3h entre elas: fica o padrão"}
            continue
        escolhidos.sort()
        out[pid] = {"horarios": [f"{h:02d}:00" for _, h, _ in escolhidos], "posts": n,
                    "motivo": f"aprendido de {n} inéditos: " + ", ".join(
                        f"{h}h ({str(round(sc, 1)).replace('.', ',')}× a mediana)" for _, h, sc in escolhidos)}
    return out


def _atualizar_mortas(por_pagina: dict[str, list]) -> None:
    """27/11/2026 (item 4): a Page with pagina_morta["posts"] new videos measured and a median below
    pagina_morta["mediana"] views takes no new videos from the automatic placement (it is not paused: reposts and what
    is already scheduled go on). The radar's ranking already says "quase sem entrega" below 100; now it acts on it.
    One alert when a Page becomes dead."""
    regra = fila["config"].get("pagina_morta") or {}
    conectadas = {p["id"]: p["nome"] for p in contas().get("paginas", [])}
    novas, sairam = [], []
    with lock:
        mortas = fila.setdefault("paginas_mortas", {})
        agora_m = {}
        if regra:
            n_min, med_max = int(regra.get("posts") or 14), float(regra.get("mediana") or 100)
            for pid, lista in por_pagina.items():
                recentes = sorted(lista, reverse=True)[:max(n_min, 30)]
                if pid in conectadas and len(recentes) >= n_min and (med := median(v for _, v in recentes)) < med_max:
                    agora_m[pid] = (len(recentes), med)
        sairam = [pid for pid in mortas if pid not in agora_m]
        novas = [pid for pid in agora_m if pid not in mortas]
        for pid in sairam:
            del mortas[pid]
        mudou = bool(novas or sairam)
        for pid, (n, med) in agora_m.items():
            antes = dict(mortas.get(pid) or {"desde": int(time.time())})
            mortas[pid] = {**antes, "posts": n, "mediana": round(med), "nome": conectadas.get(pid, pid)}
            mudou = mudou or antes.get("mediana") != round(med)
        if mudou:
            _salvar()
    if novas:
        txt = ", ".join(f"{conectadas.get(p, p)} (mediana {fila['paginas_mortas'][p]['mediana']} em "
                        f"{fila['paginas_mortas'][p]['posts']})" for p in novas)
        _log(f"Pagina(s) morta(s): {txt}. Deixam de receber ineditos novos (reposts e agendados seguem); decida se pausa.")
        _alerta_discord(f"morta:{','.join(sorted(novas))}", f"💀 **Página(s) quase sem entrega:** {txt}. Elas deixam de "
                        "receber inéditos novos na colocação automática (reposts e agendados seguem). Decida se pausa.")
    if sairam:
        _log(f"Voltaram a receber ineditos (nao estao mais mortas): {', '.join(conectadas.get(p, p) for p in sairam)}.")


def _ler_radar_postagem(forcar: bool = False) -> None:
    """Worker step: reads the radar (never writes it) for the dead Pages, the ramp and the learned times."""
    agora = time.time()
    if not forcar and agora - _radar_pg["lido"] < RADAR_LER_S:
        return
    _radar_pg["lido"] = agora
    cfg = fila["config"]
    por_pagina, formadas = _ineditos_por_pagina(_radar_posts(), agora, int(cfg.get("rampa_formatura_views") or 0))
    _radar_pg["formadas"] = formadas
    if forcar or agora - _radar_pg["aprendido_em"] >= APRENDER_S:
        _radar_pg["aprendido_em"] = agora
        ha = cfg.get("horario_aprendido") or {}
        _radar_pg["aprendidos"] = _calc_horarios_aprendidos(por_pagina, int(ha.get("min_posts") or 30))
    _atualizar_mortas(por_pagina)


def _horario_aprendido(pid: str) -> list[str] | None:
    ha = fila["config"].get("horario_aprendido") or {}
    return (_radar_pg["aprendidos"].get(pid) or {}).get("horarios") if ha.get("ativo") else None


def _fonte_horarios(pid: str) -> str:
    if fila["config"]["horarios_paginas"].get(pid):
        return "proprio"
    return "aprendido" if _horario_aprendido(pid) else "padrao"


def _horarios_uso(pid: str) -> dict:
    """Which posting times the Page uses and why (shown under Rodízio e horários)."""
    cfg, fonte = fila["config"], _fonte_horarios(pid)
    ap = _radar_pg["aprendidos"].get(pid) or {}
    if fonte == "proprio":
        return {"lista": cfg["horarios_paginas"][pid], "fonte": fonte, "motivo": "horários próprios da Página"}
    if fonte == "aprendido":
        return {"lista": ap["horarios"], "fonte": fonte, "motivo": ap.get("motivo", "")}
    ativo = (cfg.get("horario_aprendido") or {}).get("ativo")
    return {"lista": cfg["horarios_padrao"], "fonte": fonte,
            "motivo": "horário aprendido desligado" if not ativo else ap.get("motivo") or "sem inéditos medidos no radar"}


# ── Item 2: a new Page's ramp ──
def _rid_da_pagina(S: dict, pid: str) -> str | None:
    return next((r for r, p in roleta.casar_paginas(S, contas().get("paginas", [])).items() if p == pid), None)


def _primeiro_dia(p: dict):
    """A Roleta Page's first posting day: primeiroDia (written since 27/11/2026), else the day after criadaEm."""
    try:
        if p.get("primeiroDia"):
            return datetime.fromisoformat(str(p["primeiroDia"])[:10]).date()
        if p.get("criadaEm"):
            return datetime.fromisoformat(str(p["criadaEm"])[:10]).date() + timedelta(days=1)
    except ValueError:
        pass
    return None


def _rampa(pid: str, dia: datetime, S: dict | None = None, rid: str | None = None) -> int | None:
    """27/11/2026 (item 2): the most videos a new Page posts on that Roleta day (rampa[0] on its first day, rampa[1]
    on the second...), None when the ramp does not apply: its normal quota then. A Page graduates early when one of its
    new videos made rampa_formatura_views (radar). Restriction is the costliest thing in the operation; a Page that
    posts 3 videos from day one looks like a bot."""
    cfg = fila["config"]
    rampa = [int(x) for x in (cfg.get("rampa") or [])]
    if not cfg.get("rampa_pagina_nova") or not rampa or pid in (cfg.get("sem_rampa") or []):
        return None
    if S is None:
        S = roleta_dados()
    if not S:
        return None
    if rid is None:
        rid = _rid_da_pagina(S, pid)
    inicio = _primeiro_dia((S.get("paginas") or {}).get(rid) or {})
    if not inicio:
        return None
    idade = max(0, (dia.date() - inicio).days)
    if idade >= len(rampa) or pid in _radar_pg["formadas"]:
        return None
    return rampa[idade]


def _cota_total(pid: str, dia: datetime) -> int:
    """Videos a Page can have in a Roleta day for the bulk actions: VAGAS_REPOSTAGEM, or less on a new Page's ramp."""
    lim = _rampa(pid, dia)
    return VAGAS_REPOSTAGEM if lim is None else min(VAGAS_REPOSTAGEM, lim)


# ── Item 13: one copy per Page a day ──
def _copia_de(nome: str) -> str | None:
    m = COPIA_RE.search(nome or "")
    return f"copy {int(m.group(1))}" if m else None


def _criativo(copia: str) -> str:
    """Copies the radar knows as the same creative count as one (as in _avisos_dia)."""
    radar = sys.modules.get("radar")
    criativos = ((getattr(radar, "estado", None) or {}).get("config") or {}).get("criativos") or {}
    return (criativos.get(copia) or {}).get("nome") or copia


def _pagina_repostagem(pid: str, S: dict | None = None) -> bool:
    S = S if S is not None else roleta_dados()
    rid = _rid_da_pagina(S, pid) if S else None
    return bool(rid) and roleta.repostagem(S["paginas"].get(rid))


def _copia_do_dia_conflito(pid: str, dia: datetime, nome: str, ignorar: dict | None = None) -> str | None:
    """27/11/2026 (item 13): the Phase rule "uma copy por Página por dia" (Regras/Fases.md) used to be only a warning
    (_avisos_dia). The other copy the Page already has that Roleta day, when this video is a different one. The
    Repostagem Pages run 2 copies a day on purpose and never repeat one (copia_ja_na_pagina): the caller leaves them out."""
    if not fila["config"].get("uma_copy_por_dia"):
        return None
    copia = _copia_de(nome)
    if not copia:
        return None
    meu = _criativo(copia)
    for i in _no_dia(pid, dia):
        if i is ignorar or i.get("repost_de"):
            continue
        outra = _copia_de(i["nome"])
        if outra and _criativo(outra) != meu:
            return outra
    return None


# ── Items 4, 7 and 12 together: a Page that takes no new videos ──
def _sem_ineditos(pid: str) -> str | None:
    """Why the automatic placement gives this Page no new video (None: it takes them)."""
    cfg = fila["config"]
    if pid in (cfg.get("sem_acesso") or {}):
        return "sem acesso"
    if cfg.get("pagina_morta") and pid in fila.get("paginas_mortas", {}):
        return "Pagina morta"
    if cfg.get("exigir_dm") and not (cfg.get("dm_conferida") or {}).get(pid):
        return "DM nao conferida"
    return None


def _travas_manuais(item: dict) -> list[str]:
    """Rules a manual scheduling asks about before going (items 3 and 13). Caller holds `lock`."""
    out, pids = [], _pids(item)
    if fila["config"].get("md5_entre_paginas") == "bloquear" and not item.get("repost_de") and \
            (outras := _md5_conflito(item, pids)):
        out.append(f"O mesmo MP4 ja esta (ou ja foi) em {_nomes_paginas(outras)}: precisa de um video regerado.")
    if fila["config"].get("uma_copy_por_dia"):
        dia = dia_da_roleta(item.get("quando") or time.time())
        S = roleta_dados()
        for pid in sorted(pids):
            if not _pagina_repostagem(pid, S) and (outra := _copia_do_dia_conflito(pid, dia, item["nome"], ignorar=item)):
                out.append(f"Uma copy por Pagina por dia: {_nomes_paginas([pid])} ja tem a {outra} nesse dia e este "
                           f"video e a {_copia_de(item['nome'])}.")
    return out


# ── Item 16: real variation in the times ──
def _variar(item: dict, pid: str, t: int, agora: float | None = None) -> int:
    """27/11/2026: the minutes came from a hash (_horario), so 15 Pages of one app posted at 11h, 14h and 17h plus a
    few minutes every day. Now each video draws +-variacao_min once (random, kept in the item as variacao_s, so a
    placed video does not move at every pass) over its automatic time. The drawn time only stands if it keeps the rules:
    inside the Roleta day's window (11h to 10h30), 15 min from now, INTERVALO_PAGINA_S from the Page's other videos,
    ENVIO_INTERVALO_S from any other video and never on the hour; else half of it, else the time as it was.
    Caller holds `lock`."""
    v = int(fila["config"].get("variacao_min") or 0)
    if not v or not t:
        return t
    agora = agora or time.time()
    if "variacao_s" not in item:
        item["variacao_s"] = random.randint(-v * 60, v * 60)
    var = int(item["variacao_s"])
    dia = dia_da_roleta(t)
    de, ate = _janela(dia)
    lim = min(ate, _limite(dia))
    perto = [o["quando"] for o in _da_pagina(pid, de - INTERVALO_PAGINA_S, ate + INTERVALO_PAGINA_S)
             if o is not item and o["status"] != "erro"] + [
        r["em"] for o in fila["itens"] if o is not item for d, r in o.get("resultados", {}).items()
        if d.partition(":")[2] == pid and r.get("estado") == "ok"]
    outros = [o["quando"] for o in fila["itens"] if o is not item and o.get("quando")
              and o["status"] in ("rascunho", "agendado")]
    for d in (var, int(var / 2), 0):
        c = (int(t + d) // 60) * 60
        if time.localtime(c).tm_min == 0:
            c += 2 * 60
        if (de <= c <= lim and c >= agora + 15 * 60 and all(abs(c - o) >= INTERVALO_PAGINA_S for o in perto)
                and all(abs(c - o) >= ENVIO_INTERVALO_S for o in outros)):
            return c
    return t


# ── Item 5: an empty slot takes a ready draft ──
TRAVA_VESPERA_H = 12  # repostagem.TRAVAR_AMANHA_H: the next day locks at noon
_vagas_vazias = {"ultima": 0.0}


def _copia_ja_teve(pid: str, nome: str, dia: datetime | None = None) -> bool:
    """The Page already had this copy. With `dia` (a Phase Page), the copy of that day itself does not count: there the
    rule is the opposite, one copy for all the day's videos (_copia_do_dia_conflito)."""
    copia = _copia_de(nome)
    if not copia:
        return False
    if dia is not None and copia in {_copia_de(i["nome"]) for i in _no_dia(pid, dia)}:
        return False
    rep = _rep()
    if rep:
        return rep.copia_ja_na_pagina(pid, nome)
    return any(i["status"] != "erro" and pid in _pids(i) and _copia_de(i["nome"]) == copia for i in fila["itens"])


def _preencher_vagas_vazias(agora: float | None = None) -> int:
    """27/11/2026 (item 5, the middle way the analysis suggested): from noon, once tomorrow's Roleta is locked, a
    new-video slot of tomorrow whose avatar of the day has no video in the queue at all takes, when it is less than
    vaga_vazia_antecedencia_h away, the oldest ready draft without a Page of the same language whose copy the Page never
    had, that passes the same-MP4, one-copy-a-day and dead-Page rules. It changes the Roleta's "one avatar per Page a
    day" only for a slot that would stay empty. The draft stays a draft (origem_vaga "rascunho_pronto", off the Roleta's
    moves): nothing is scheduled by itself. The Repostagem is only read for its number of new-video slots."""
    cfg = fila["config"]
    if not cfg.get("vaga_vazia_rascunho"):
        return 0
    agora = agora or time.time()
    if agora - _vagas_vazias["ultima"] < 600:
        return 0
    _vagas_vazias["ultima"] = agora
    if FIM_DO_DIA_H <= datetime.fromtimestamp(agora).hour < TRAVA_VESPERA_H:
        return 0  # the day that just started is on; tomorrow's is not locked yet
    S = roleta_dados()
    dia = _dias_postagem(agora)[0]
    data = dia.date().isoformat()
    if not S or not ((S.get("dias") or {}).get(data) or {}).get("paginas"):
        return 0
    antecedencia = float(cfg.get("vaga_vazia_antecedencia_h") or 0) * 3600
    rep, feitos = _rep(), []
    paginas_c = contas().get("paginas", [])
    with lock:
        prontos = sorted((i for i in fila["itens"] if i["status"] == "rascunho" and not i["destinos"]
                          and not i.get("repost_de") and (i.get("info") or {}).get("w") and not i.get("erro")),
                         key=lambda i: i["id"])
        for lang in IDIOMAS:
            if not prontos:
                break
            casadas = roleta.casar_paginas(S, paginas_c, idioma=lang)
            plano = roleta.plano(S, data, idioma=lang)
            for rid, pid in casadas.items():
                p_r = S["paginas"].get(rid) or {}
                pag = _pagina(pid)
                if not pag or p_r.get("pausada") or roleta.idioma_de(p_r) != lang or _sem_ineditos(pid):
                    continue
                meus = {roleta.numero_avatar(S, a) for a in plano.get(rid, []) if a}
                if roleta.repostagem(p_r):
                    cota = rep.ineditos_do_dia(rid, data) if rep else 2
                else:
                    cota = COTA_FASE.get(p_r.get("fase"), COTA_PADRAO)[1]
                no_dia = _no_dia(pid, dia)
                ineditos = [i for i in no_dia if not i.get("repost_de")]
                # a video of the day's avatar still waiting without a Page is not an empty slot (it may be placed yet)
                pendentes = [i for i in fila["itens"] if i["status"] in ("preparando", "rascunho") and not i["destinos"]
                             and _avatar(i["nome"]) in meus and _idioma(i.get("idioma")) == lang]
                vazias = cota - len(ineditos) - len(pendentes)
                lim = _rampa(pid, dia, S, rid)
                if lim is not None:
                    vazias = min(vazias, lim - len(no_dia))
                for _ in range(max(0, vazias)):
                    t = _vaga_no_dia(pid, dia, agora)
                    if not t or t - agora > antecedencia:
                        break
                    fases = not roleta.repostagem(p_r)
                    metodo = not fases and rep and hasattr(rep, "metodo_ativo") and rep.metodo_ativo(data)
                    i = next((i for i in prontos if _idioma(i.get("idioma")) == lang
                              # 13/12/2026 (Método): only a copy of the day's plan; before it, never a copy it had
                              and (rep.copia_cabe(rid, pid, dia, i["nome"]) if metodo
                                   else not _copia_ja_teve(pid, i["nome"], dia if fases else None))
                              and not _md5_bloqueia(i, {pid})
                              and not (fases and _copia_do_dia_conflito(pid, dia, i["nome"]))), None)
                    if not i:
                        break
                    prontos.remove(i)
                    i.update(destinos=_destinos_drive(pag), idioma=_idioma(pag.get("idioma")), auto=False,
                             origem_vaga="rascunho_pronto",
                             motivo=f"vaga vazia de {data[8:]}/{data[5:7]}: o avatar do dia nao tinha video")
                    i["quando"] = _variar(i, pid, t, agora)
                    feitos.append(f"{i['nome']} → {pag['nome'].strip()} {_quando_txt(i['quando'])}")
        if feitos:
            _salvar()
    if feitos:
        _log(f"Vaga vazia: {len(feitos)} rascunho(s) pronto(s) foram para vagas que ficariam vazias (continuam rascunho): "
             + "; ".join(feitos[:6]))
    return len(feitos)


# ── Item 11: the noon rehearsal of "Agendar sugeridos" ──
ENSAIO_HORA = 12       # the next day locks at noon
ENSAIO_GUARDA = 14     # rehearsal files kept
_ensaio = {"checado": 0.0}


def _ensaio_arquivo(data: str) -> Path:
    return DIR / f"ensaio_{data}.json"


def ensaiar(agora: float | None = None) -> dict:
    """What "Agendar sugeridos" would schedule for tomorrow, without scheduling anything: the same code (_sugeridos)
    runs on a copy of the queue, which is then put back. Written to ensaio_<day>.json (Page, time, video, reason)."""
    agora = agora or time.time()
    dia = _dias_postagem(agora)[0]
    data, (de, ate) = dia.date().isoformat(), _janela(dia)
    with lock:
        guardados, padrao = fila["itens"], list(fila["config"].get("destinos_padrao") or [])
        fila["itens"] = copy.deepcopy(guardados)
        try:
            lista, cont = _sugeridos(None, "", agora)
        finally:
            fila["itens"], fila["config"]["destinos_padrao"] = guardados, padrao
    previstos = []
    for f in lista:
        it = f["item"]
        if not (de <= it["quando"] < ate):
            continue
        pid = it["destinos"][0].partition(":")[2]
        previstos.append({"item": it["id"], "video": it["nome"], "pagina_id": pid, "pagina": _nomes_paginas([pid]),
                          "destinos": it["destinos"], "quando": it["quando"], "horario": _quando_txt(it["quando"]),
                          "motivo": f["motivo"]})
    previstos.sort(key=lambda x: x["quando"])
    dados = _load(_ensaio_arquivo(data), {})
    dados.update(data=data, feito_em=int(agora), previstos=previstos, fora_do_dia=len(lista) - len(previstos),
                 contagem=cont)
    _write(_ensaio_arquivo(data), dados)
    return dados


def comparar_ensaio(data: str, agora: float | None = None) -> dict | None:
    """The day after the rehearsal (once that day has started): what was really scheduled for it, against what the
    rehearsal said. A hit is the same video on the same Page; the % is over the rehearsal's videos. Written in the
    same file, once."""
    f = _ensaio_arquivo(data)
    dados = _load(f, None) if f.exists() else None
    agora = agora or time.time()
    if not dados or dados.get("comparacao"):
        return None
    de, ate = _janela(datetime.fromisoformat(data))
    if agora < de:
        return None
    with lock:
        reais = {i["id"]: i for i in fila["itens"] if i.get("quando") and de <= i["quando"] < ate
                 and (i["status"] in ("agendado", "postado") or i["resultados"])}
        previstos = dados.get("previstos") or []
        detalhes, acertos = [], 0
        for p in previstos:
            r = reais.get(p["item"])
            certo = bool(r) and p["pagina_id"] in _pids(r)
            acertos += certo
            detalhes.append({"item": p["item"], "video": p["video"], "pagina": p["pagina"], "acertou": certo,
                             "agendado": bool(r), "diferenca_min": round((r["quando"] - p["quando"]) / 60) if certo else None})
        ids = {p["item"] for p in previstos}
        fora = [{"item": i["id"], "video": i["nome"], "pagina": _nomes_paginas(sorted(_pids(i))),
                 "horario": _quando_txt(i["quando"])} for iid, i in reais.items() if iid not in ids]
    dados["comparacao"] = {"em": int(agora), "previstos": len(previstos), "acertos": acertos,
                           "pct": round(100 * acertos / len(previstos)) if previstos else None,
                           "agendados": len(reais), "fora_do_ensaio": fora, "detalhes": detalhes}
    _write(f, dados)
    return dados["comparacao"]


def _ensaio_diario() -> None:
    """Worker step: from noon, once a day, compare today's rehearsal and rehearse tomorrow."""
    if not fila["config"].get("ensaio_diario", True):
        return
    agora = time.time()
    if agora - _ensaio["checado"] < 600 or datetime.fromtimestamp(agora).hour < ENSAIO_HORA:
        return
    _ensaio["checado"] = agora
    if comp := comparar_ensaio(dia_da_roleta(agora).date().isoformat(), agora):
        _log(f"Ensaio de hoje: {comp['acertos']} de {comp['previstos']} batem com o que foi agendado"
             + (f" ({comp['pct']}%)" if comp["pct"] is not None else "") + f"; {len(comp['fora_do_ensaio'])} fora do ensaio.")
    amanha = _dias_postagem(agora)[0].date().isoformat()
    if _ensaio_arquivo(amanha).exists():
        return
    d = ensaiar(agora)
    _log(f"Ensaio de {amanha[8:]}/{amanha[5:7]}: {len(d['previstos'])} video(s) seriam agendados por \"Agendar "
         "sugeridos\" (nada foi agendado).")
    for velho in sorted(DIR.glob("ensaio_*.json"))[:-ENSAIO_GUARDA]:
        velho.unlink(missing_ok=True)


def ensaios() -> dict:
    """GET /api/postagem/ensaio: the latest rehearsals, newest first."""
    arquivos = sorted(DIR.glob("ensaio_*.json"), reverse=True)[:7]
    return {"ligado": bool(fila["config"].get("ensaio_diario", True)), "hora": ENSAIO_HORA,
            "ensaios": [d for f in arquivos if (d := _load(f, None))]}


# ── Item 7: DM checked ──
def dm_conferida(body: dict) -> str:
    """{"pagina": id, "conferida": true|false}: the day the Page's "comment to get a message" automation was checked
    by hand (Meta does not let the Graph API read it). With exigir_dm, a Page without it gets no new videos."""
    pid = str(body.get("pagina") or "")
    p = _pagina(pid)
    if not p:
        raise Recusa("Pagina nao encontrada.")
    with lock:
        reg = fila["config"].setdefault("dm_conferida", {})
        if body.get("conferida", True):
            reg[pid] = datetime.now().date().isoformat()
            msg = f"DM de {p['nome'].strip()} conferida em {datetime.now():%d/%m}."
        else:
            reg.pop(pid, None)
            msg = f"DM de {p['nome'].strip()} desmarcada."
        _salvar()
    wake.set()
    return msg


def _paginas_info() -> dict:
    """Page id -> its marks for the panel: no access, dead, stopped by uncertain sends, ramp, DM, times in use."""
    cfg = fila["config"]
    S, paginas = roleta_dados(), contas().get("paginas", [])
    rid_de = {pid: rid for rid, pid in roleta.casar_paginas(S, paginas).items()} if S else {}
    dia, hoje = _dias_postagem()[0], dia_da_roleta().date().isoformat()
    bloq = cfg.get("perfis_bloqueados") or {}
    out = {}
    for p in paginas:
        pid = p["id"]
        info = {"horarios": _horarios_uso(pid), "dm": (cfg.get("dm_conferida") or {}).get(pid)}
        if s := (cfg.get("sem_acesso") or {}).get(pid):
            info["sem_acesso"] = s
        if cfg.get("pagina_morta") and (m := fila.get("paginas_mortas", {}).get(pid)):
            info["morta"] = m
        if n := _travada_incertos(pid, hoje):
            info["travada"] = n
        if S and (lim := _rampa(pid, dia, S, rid_de.get(pid))) is not None:
            info["rampa"] = {"limite": lim, "dia": dia.date().isoformat()}
        if p.get("perfil_id") in bloq:
            info["perfil_bloqueado"] = bloq[p["perfil_id"]].get("nome") or p["perfil_id"]
        out[pid] = info
    return out


# ─── Actions from the page ──────────────────────────────────


def _editavel(body: dict) -> dict:
    item = _item(body.get("id"))
    if not item:
        raise Recusa("Video nao encontrado na fila.")
    if item["status"] not in ("rascunho", "erro", "preparando"):
        raise Recusa("Volte o video para rascunho antes de mudar.")
    return item


def _aplicar(item: dict, body: dict) -> None:
    legenda = str(body.get("legenda") or "").strip()
    if len(legenda) > 2200:
        raise Recusa("Legenda grande demais: o Instagram aceita ate 2200 caracteres.")
    if legenda.count("#") > 30:
        raise Recusa("O Instagram aceita no maximo 30 hashtags.")
    quando = body.get("quando")
    quando = int(quando) if quando else None
    if quando and quando < time.time() - 60:
        raise Recusa("Esse horario ja passou.")
    if quando and quando > time.time() + MAX_FUTURO_S:
        raise Recusa("Agende para no maximo 29 dias a frente.")
    destinos = _validar_destinos(body.get("destinos"))
    if destinos != item["destinos"] or quando != item["quando"]:
        item.pop("auto", None)  # the user chose: the panel no longer moves it
    if destinos:
        pag0 = _pagina(destinos[0].partition(":")[2])
        if pag0:
            item["idioma"] = _idioma(pag0.get("idioma"))
    item.update(legenda=legenda, destinos=destinos, quando=quando)


def salvar(body: dict) -> str:
    with lock:
        _aplicar(_editavel(body), body)
        _salvar()
    return "Salvo."


def _agendar(item: dict, confirmar: bool = False) -> None:
    if item["status"] == "preparando":
        raise Recusa("Espere o video terminar de ser conferido.")
    if item.get("erro") and not item["info"].get("w"):
        raise Recusa(item["erro"])
    if not item["destinos"]:
        raise Recusa("Marque pelo menos um destino.")
    if not confirmar and (travas := _travas_manuais(item)):
        # 27/11/2026 (items 3 and 13): the page asks, and "confirmar" overrules; a bulk action cannot, so it skips it
        raise Confirmar(" ".join(travas) + " Quer agendar mesmo assim?")
    item["resultados"] = {d: r for d, r in item["resultados"].items() if r["estado"] != "erro"}  # retry the failed
    if not _restantes(item):
        if _tem_incerto(item):
            raise Recusa("Envio incerto: a Meta pode ter publicado. Use \"Reenviar mesmo assim\" (confere na Pagina "
                         "antes) ou \"Marcar como postado\".")
        raise Recusa("Esse video ja foi para todos os destinos marcados.")
    item["status"] = "agendado"
    fila["config"]["destinos_padrao"] = list(item["destinos"])


def _sem_bloqueio() -> None:
    if fila.get("bloqueio"):
        raise Recusa("A Meta bloqueou o acesso do app: nada pode ser agendado ate liberar (veja o aviso no topo "
                     "da Postagem).")


def agendar(body: dict) -> str:
    _sem_bloqueio()
    with lock:
        item = _editavel(body)
        _aplicar(item, body)
        try:
            _agendar(item, confirmar=bool(body.get("confirmar")))
        except Confirmar:
            _salvar()  # the edits stay; only the scheduling waits for the confirmation
            raise
        _salvar()
        q, dests = item["quando"], _restantes(item)
    threading.Thread(target=_sincronizar_nuvem, kwargs={"forcar": True}, daemon=True).start()
    wake.set()
    if not q:
        return "Postando agora..."
    msg = f"Agendado para {_quando_txt(q)}."
    sem_sched = set(fila["config"].get("sem_agendamento_meta") or [])
    fb_meta = any(d.startswith("fb:") and d.partition(":")[2] not in sem_sched for d in dests) and q - time.time() >= NATIVO_MIN_S
    fb_direto = any(d.startswith("fb:") and d.partition(":")[2] in sem_sched for d in dests) and q - time.time() >= NATIVO_MIN_S
    if fb_meta:
        msg += " Facebook: vai agendado direto na Meta."
    if fb_direto:
        msg += " Facebook: o Kakashi publica direto no horario (sem usar o agendador da Meta)."
    if any(d.startswith("ig:") for d in dests) or fb_direto or q - time.time() < NATIVO_MIN_S:
        msg += " Deixe o painel aberto nesse horario."
    return msg + _ritmo_txt()


def destinos_lote(body: dict) -> str:
    """The same destinations (one Page, or its Facebook + Instagram) for many videos at once."""
    destinos = _validar_destinos(body.get("destinos"))
    if not destinos:
        raise Recusa("Escolha uma Pagina.")
    feitos, pulados = 0, 0
    with lock:
        for iid in body.get("ids") or []:
            item = _item(iid)
            if not item:
                continue
            if item["status"] not in ("rascunho", "erro", "preparando"):
                pulados += 1
                continue
            item["destinos"] = list(destinos)
            item.pop("auto", None)
            feitos += 1
        _salvar()
    if not feitos:
        raise Recusa("Nenhum dos selecionados pode mudar: so rascunhos e videos com erro.")
    return (f"{feitos} video(s) agora vao para {' e '.join(map(_nome_destino, destinos))}." +
            (f" {pulados} ja postado(s) ou agendado(s) ficaram como estavam." if pulados else ""))


def _dentro_da_regra(pid: str, t: int, ignorar: int | None = None) -> int | None:
    """16/11/2026: the first time from t on that is INTERVALO_PAGINA_S away from every other video of the Page (posted,
    scheduled or draft with a time) and not after HORA_LIMITE_H of its Roleta day; None when that day has no such time."""
    dia = dia_da_roleta(t)
    de, ate = _janela(dia)
    lim = min(ate, _limite(dia))
    perto = [i["quando"] for i in _da_pagina(pid, de - INTERVALO_PAGINA_S, ate + INTERVALO_PAGINA_S)
             if i["id"] != ignorar and i["status"] != "erro" and i.get("quando")] + [
        r["em"] for i in fila["itens"] if i["id"] != ignorar for d, r in i.get("resultados", {}).items()
        if d.partition(":")[2] == pid and r.get("estado") == "ok" and de - INTERVALO_PAGINA_S <= r.get("em", 0) < ate + INTERVALO_PAGINA_S]
    for c in sorted({int(t), *(int(o + INTERVALO_PAGINA_S) for o in perto if o + INTERVALO_PAGINA_S > t)}):
        if c <= lim and all(abs(c - o) >= INTERVALO_PAGINA_S for o in perto):
            return c
    return None


def _espalhado(pid: str, t: int, ignorar: int | None = None) -> int | None:
    """16/11/2026: the first time from t on that follows the Page's rule (_dentro_da_regra) and is ENVIO_INTERVALO_S
    away from every other scheduled video of any Page. The worker sends one video every ENVIO_INTERVALO_S (~24 an hour,
    the guard against Meta blocking the app); "Agendar todos" at 00h50 put ~50 videos between 01h05 and 01h29, and
    they went out up to 1h30 late. None when the day has no such time until HORA_LIMITE_H."""
    for _ in range(500):
        t2 = _dentro_da_regra(pid, int(t), ignorar) if pid else int(t)
        if not t2:
            return None
        perto = [i["quando"] for i in fila["itens"] if i["id"] != ignorar and i["status"] == "agendado"
                 and i.get("quando") and abs(i["quando"] - t2) < ENVIO_INTERVALO_S]
        if not perto:
            return t2
        t = max(perto) + ENVIO_INTERVALO_S
    return None


def lote(body: dict) -> str:
    """Schedule drafts from inicio, each Page's videos spaced by intervalo_h (the Pages a few minutes apart, so they
    do not all post at once): the ones in "ids" (ticked on the page), else every draft (only the ones going to
    "pagina" when given)."""
    _sem_bloqueio()
    inicio, passo = int(body.get("inicio") or 0), float(body.get("intervalo_h") or 0) * 3600
    pid = str(body.get("pagina") or "")
    ids = body.get("ids")

    def da_pagina(i: dict) -> bool:
        if ids is not None:
            return i["id"] in ids
        return not pid or any(d.partition(":")[2] == pid for d in i["destinos"])
    if inicio < time.time() - 60:
        raise Recusa("Escolha um horario no futuro para o primeiro.")
    if passo < 15 * 60:
        raise Recusa("Deixe pelo menos 15 minutos entre um video e outro.")
    feitos, pulados, vez, fora_regra, confirmar = [], 0, {}, 0, 0
    limite_lote = _limite(dia_da_roleta(inicio))  # nada do lote passa disso (10h30 da manhã seguinte ao dia do início)
    with lock:
        for item in sorted((i for i in fila["itens"] if i["status"] == "rascunho" and da_pagina(i)), key=lambda i: i["id"]):
            pg = item["destinos"][0].partition(":")[2] if item["destinos"] else ""
            desloc = 0 if not vez and pg not in vez else int(hashlib.md5(pg.encode()).hexdigest(), 16) % 27 * 60
            vez.setdefault(pg, [0, desloc])
            quando = inicio + vez[pg][1] + vez[pg][0] * passo
            vez[pg][0] += 1
            # 02/12/2026 (regra do usuário): o lote usa o horário escolhido para TODOS os rascunhos, também os da
            # Roleta de outro dia (antes eles ficavam no dia deles e foram agendados à tarde), e nunca passa do
            # limite do dia em que o lote começa (10h30 da manhã seguinte). O que não cabe fica em rascunho.
            if not item["destinos"] or quando > time.time() + MAX_FUTURO_S:
                pulados += 1
                continue
            # 16/11/2026: 3h de todo vídeo da Página (inclusive os já postados) e nunca depois do limite do dia (desde
            # 02/12, 10h30 da manhã seguinte); antes o lote só espaçava os vídeos dele e pôs 01h19 a 1h de um das 00h22
            ajustado = _espalhado(pg, int(quando), ignorar=item["id"])
            dia_aj = dia_da_roleta(ajustado) if ajustado else None
            # 27/11/2026: a new Page's ramp (_cota_total) counts here too
            if (not ajustado or ajustado > limite_lote
                    or (pg and len([x for x in _no_dia(pg, dia_aj) if x["id"] != item["id"]]) >= _cota_total(pg, dia_aj))):
                fora_regra += 1  # sem horário até o limite do dia, ou a Página já tem os 3 vídeos do dia
                continue
            quando = ajustado
            antes_q = item["quando"]
            item["quando"] = int(quando)
            try:
                _agendar(item)
            except Confirmar:
                item["quando"], confirmar = antes_q, confirmar + 1
                continue
            except Recusa:
                pulados += 1
                continue
            feitos.append(item["quando"])
        _salvar()
    threading.Thread(target=_sincronizar_nuvem, kwargs={"forcar": True}, daemon=True).start()
    wake.set()
    regra = (f" {fora_regra} ficaram em rascunho: a Pagina ja tem 3 videos no dia (ou o limite da Pagina nova) ou nao "
             f"tem horario com 3h dos outros videos entre as {FIM_DO_DIA_H}h e as {LIMITE_TXT} da manha seguinte."
             if fora_regra else "") + _txt_confirmar(confirmar)
    if not feitos:
        raise Recusa("Nenhum video agendado: escolha a Pagina deles primeiro." + regra)
    feitos.sort()
    return (f"{len(feitos)} video(s) agendado(s), com {passo / 3600:g} h ou mais entre os videos de cada Pagina, de "
            f"{_quando_txt(feitos[0])} a {_quando_txt(feitos[-1])}." +
            (f" {pulados} ficaram de fora (sem Pagina ou alem de 29 dias)." if pulados else "") + regra + _ritmo_txt())


def _ler_horarios(texto: str) -> list[str]:
    """ "10, 15h, 18:30, 20h45" -> ["10:00", "15:00", "18:30", "20:45"]"""
    out = []
    for parte in re.split(r"[,;\s]+", str(texto or "").strip()):
        if not parte:
            continue
        m = re.fullmatch(r"(\d{1,2})(?:[:h](\d{2}))?h?", parte.lower())
        if not m or int(m.group(1)) > 23 or int(m.group(2) or 0) > 59:
            raise Recusa(f"Horario que nao entendi: '{parte}'. Use por exemplo 10, 15h ou 18:30.")
        h = f"{int(m.group(1)):02d}:{int(m.group(2) or 0):02d}"
        if h not in out:
            out.append(h)
    return sorted(out)


def avatares(body: dict) -> str:
    """Save the Avatar -> Page map ({"mapa": {"27": page id or ""}}) and give drafts without a Page their avatar's."""
    mapa = {}
    for n, pid in (body.get("mapa") or {}).items():
        n = str(n).strip().lstrip("0") or "0"
        if not n.isdigit():
            raise Recusa(f"Avatar invalido: {n}")
        if pid and _pagina(str(pid)):
            mapa[n] = str(pid)
    with lock:
        fila["config"]["avatar_paginas"] = mapa
        aplicados = _aplicar_avatares()
        _salvar()
    return f"Mapa salvo: {len(mapa)} avatar(es) com Pagina." + (
        f" {aplicados} rascunho(s) sem Pagina receberam a do seu avatar." if aplicados else "")


def paginas_config(body: dict) -> str:
    """Rotation Pages and posting times (the default and each Page's own)."""
    padrao = _ler_horarios(body.get("horarios_padrao"))
    if not padrao:
        raise Recusa("Deixe pelo menos um horario padrao.")
    proprios = {}
    for pid, texto in (body.get("horarios") or {}).items():
        if not _pagina(pid):
            continue
        h = _ler_horarios(texto)
        if h:
            proprios[pid] = h
    rodizio = [pid for pid in body.get("rodizio") or [] if _pagina(pid)]
    with lock:
        fila["config"].update(horarios_padrao=padrao, horarios_paginas=proprios, rodizio=rodizio)
        _salvar()
    return f"Salvo: {len(rodizio)} Pagina(s) no rodizio, horario padrao {', '.join(padrao)}."


def _sugeridos(ids, pid: str, agora: float) -> tuple[list[dict], dict]:
    """The core of "Agendar sugeridos" (27/11/2026: split out so the noon rehearsal runs the very same code on a copy of
    the queue). Caller holds `lock`; schedules for real. Returns ([{item, motivo}], counts)."""
    feitos, cont = [], {"sem_pagina": 0, "repost_vencido": 0, "sem_vaga": 0, "confirmar": 0}
    for item in sorted((i for i in fila["itens"] if i["status"] == "rascunho"), key=lambda i: i["id"]):
        if ids is not None and item["id"] not in ids or ids is None and pid and \
                not any(d.partition(":")[2] == pid for d in item["destinos"]):
            continue
        if not item["destinos"]:
            cont["sem_pagina"] += 1
            continue
        motivo = _motivo_sugerido(item)
        if not item["quando"] or item["quando"] < agora + 60:
            if item.get("repost_de"):
                cont["repost_vencido"] += 1  # a repost belongs to its day's plan: one whose day went by is not moved
                continue
            lugar = item.get("auto") and _lugar_auto(item["nome"])
            if lugar:
                item["destinos"], item["quando"] = _destinos_drive(lugar[0]), lugar[1]
                motivo = "o horario tinha passado: nova vaga do avatar na Roleta"
            else:
                item["quando"] = _vaga_dentro_das_regras(item["destinos"][0].partition(":")[2], agora)
                motivo = "sem horario (ou ja passou): proxima vaga da Pagina dentro das regras"
        try:
            if not item["quando"]:
                raise Recusa("sem horario livre")
            # 16/11/2026: no ritmo de envio do painel (ENVIO_INTERVALO_S) e na regra da Página (3h, até as 10h)
            espalhado = _espalhado(item["destinos"][0].partition(":")[2], item["quando"], ignorar=item["id"])
            if not espalhado:
                raise Recusa("sem horario livre")
            item["quando"] = espalhado
            _agendar(item)
        except Confirmar:
            cont["confirmar"] += 1
            continue
        except Recusa:
            cont["sem_vaga"] += 1
            continue
        feitos.append({"item": item, "motivo": motivo})
    return feitos, cont


def _motivo_sugerido(item: dict) -> str:
    """Why the rehearsal would schedule this draft (read before anything changes it)."""
    if item.get("origem_vaga") == "rascunho_pronto":
        return item.get("motivo") or "vaga vazia: rascunho pronto"
    if item.get("repost_de"):
        return item.get("motivo") or "repost do plano da Repostagem"
    if item.get("auto"):
        n = _avatar(item["nome"])
        return f"horario sugerido pela Roleta (Avatar {n} nessa Pagina no dia)" if n else "horario sugerido pelo rodizio"
    return "horario escolhido a mao no rascunho"


def _txt_confirmar(n: int) -> str:
    return (f" {n} pedem confirmacao (o mesmo MP4 em outra Pagina ou outra copy na Pagina no dia): agende um por um."
            if n else "")


def agendar_sugeridos(body: dict) -> str:
    """Schedule drafts at their own time; one without a time (or with one already gone) gets the next free
    time of its Page. Takes the ticked ones ("ids"), else every draft (of "pagina" when given)."""
    _sem_bloqueio()
    ids, pid, agora = body.get("ids"), str(body.get("pagina") or ""), time.time()
    with lock:
        lista, cont = _sugeridos(ids, pid, agora)
        _salvar()
    feitos = sorted(f["item"]["quando"] for f in lista)
    threading.Thread(target=_sincronizar_nuvem, kwargs={"forcar": True}, daemon=True).start()
    wake.set()
    fora = (f" {cont['sem_pagina']} sem Pagina ficaram de fora." if cont["sem_pagina"] else "") + \
           (f" {cont['repost_vencido']} repost(s) de um dia que ja passou ficaram em rascunho." if cont["repost_vencido"] else "") + \
           (f" {cont['sem_vaga']} sem vaga dentro das regras ficaram em rascunho." if cont["sem_vaga"] else "") + \
           _txt_confirmar(cont["confirmar"])
    if not feitos:
        raise Recusa("Nenhum video agendado." + fora)
    return (f"{len(feitos)} video(s) agendado(s) nos horarios sugeridos, de {_quando_txt(feitos[0])} "
            f"a {_quando_txt(feitos[-1])}." + fora + _ritmo_txt())


def _vaga_dentro_das_regras(pid: str, agora: float) -> int | None:
    """For a draft whose suggested time is gone and that the panel did not place itself: the posting day, if the Page
    has fewer than 3 videos there, at a time 3h away from its other posts and up to 10h30 of the next morning (never a
    later day)."""
    for dia in _dias_postagem(agora):
        if len(_no_dia(pid, dia)) < _cota_total(pid, dia) and (t := _vaga_no_dia(pid, dia, agora)):
            return t
    return None


def cancelar(body: dict) -> str:
    """Back to draft. What Meta already holds as scheduled is deleted there; what was posted stays posted."""
    with lock:
        item = _item(body.get("id"))
        if not item or item["status"] != "agendado":
            raise Recusa("Esse video nao esta agendado.")
        if item["andamento"]:
            raise Recusa("Esse video esta sendo enviado agora. Espere terminar.")
        na_meta = [(d, r) for d, r in item["resultados"].items() if r["estado"] == "agendado_meta"]
        item["status"] = "rascunho"
        _salvar()
    falhas = []
    for d, r in na_meta:
        p = _pagina(d.partition(":")[2])
        try:
            if not p:
                raise GraphError("Pagina desconectada")
            graph("DELETE", r["id"], p["token"])
            with lock:
                item["resultados"].pop(d, None)
        except GraphError as e:
            falhas.append(f"{_nome_destino(d)}: {e}")
    with lock:
        _salvar()
    if falhas:
        return "Voltou para rascunho, mas nao consegui tirar o agendamento da Meta em " + "; ".join(falhas)
    return "Voltou para rascunho." + (" O agendamento na Meta foi apagado." if na_meta else "")


def reagendar(body: dict) -> str:
    """New time for a scheduled video. What Meta already holds is taken back there; the worker sends it again
    for the new time (scheduled at Meta again when it is far enough ahead). Destinations already posted stay posted."""
    _sem_bloqueio()
    with lock:
        item = _item(body.get("id"))
        if not item or item["status"] != "agendado":
            raise Recusa("So da para mudar o horario de videos agendados.")
        if item["andamento"]:
            raise Recusa("Esse video esta sendo enviado agora. Espere terminar.")
        try:
            novo = int(body.get("quando") or 0)
        except (TypeError, ValueError):
            novo = 0
        if not novo:
            raise Recusa("Escolha o novo horario.")
        if novo < time.time() + 60:
            raise Recusa("Escolha um horario daqui a pelo menos 1 minuto.")
        if novo > time.time() + MAX_FUTURO_S:
            raise Recusa("Agende para no maximo 29 dias a frente.")
        if item.get("quando") == novo:
            raise Recusa("Esse ja e o horario do video.")
        if not [d for d in item["destinos"] if item["resultados"].get(d, {}).get("estado") != "ok"]:
            raise Recusa("Esse video ja foi postado em todos os destinos.")
        na_meta = [(d, r) for d, r in item["resultados"].items() if r["estado"] == "agendado_meta"]
        item["andamento"] = "Mudando o horario..."  # keeps the worker off it while Meta is updated
    falhas = []
    for d, r in na_meta:
        p = _pagina(d.partition(":")[2])
        try:
            if not p:
                raise GraphError("Pagina desconectada")
            graph("DELETE", r["id"], p["token"])
            with lock:
                item["resultados"].pop(d, None)
        except GraphError as e:
            falhas.append(f"{_nome_destino(d)}: {e}")
    with lock:
        item["andamento"] = ""
        if falhas:  # the old post is still scheduled at Meta: keep the old time so the panel tells the truth
            _salvar()
            raise Recusa("Nao consegui tirar o agendamento antigo da Meta em " + "; ".join(falhas) +
                         ". O horario continua o mesmo.")
        item["quando"] = novo
        _salvar()
    wake.set()
    return f"Novo horario: {_quando_txt(novo)}." + (" O agendamento antigo foi apagado na Meta e o video vai ser"
                                                     " reagendado em instantes." if na_meta else "")


def remover(body: dict) -> str:
    """One video ({"id"}) or several ({"ids"}); scheduled ones stay until they go back to draft."""
    tirados, presos = [], 0
    with lock:
        for iid in body.get("ids") or [body.get("id")]:
            item = _item(iid)
            if not item:
                continue
            if item["status"] == "agendado" or item["andamento"]:
                presos += 1
                continue
            fila["itens"].remove(item)
            tirados.append(item)
        _salvar()
    if not tirados:
        raise Recusa("Volte o video para rascunho antes de remover." if presos else "Video nao encontrado na fila.")
    LIXEIRA.mkdir(parents=True, exist_ok=True)
    for item in tirados:
        f = VIDEOS / item["arquivo"]
        if f.is_file():
            shutil.move(str(f), str(LIXEIRA / f.name))
            with lock:  # the trash is emptied counting from now (the moved file keeps its old date)
                fila.setdefault("lixeira_em", {})[f.name] = int(time.time())
    _salvar()
    msg = ("Tirado da fila" if len(tirados) == 1 else f"{len(tirados)} videos tirados da fila") + \
        f" (ficam em output/postagem/_lixeira por {fila['config']['limpar_dias']} dias)."
    return msg + (f" {presos} agendado(s) ficaram: volte para rascunho antes de tirar." if presos else "")


def importar(body: dict) -> str:
    achado = _fonte(str(body.get("fonte") or ""))
    if not achado:
        raise Recusa("Video nao encontrado.")
    origem, p = achado
    if any(i.get("fonte") == str(p) for i in fila["itens"]):
        raise Recusa("Esse video ja esta na fila.")
    adicionar(p, origem, _nome_fonte(origem, p))
    return f"'{_nome_fonte(origem, p)}' entrou na fila."


def configurar(body: dict) -> str:
    if "etiqueta_ia" in body and "auto_kakashi" not in body:
        ligar = bool(body.get("etiqueta_ia"))
        with lock:
            fila["config"]["etiqueta_ia"] = ligar
            _salvar()
        return ("Os Reels do Facebook vão sair com a etiqueta de IA da Meta." if ligar
                else "Os Reels vão sair sem a etiqueta de IA.")
    ligar = bool(body.get("auto_kakashi"))
    if ligar and not fila["config"]["auto_kakashi"]:
        _marcar_vistos()
    with lock:
        fila["config"]["auto_kakashi"] = ligar
        _salvar()
    return ("Os videos novos do Kakashi vao entrar na fila como rascunho." if ligar
            else "Os videos do Kakashi nao entram mais sozinhos.")


def configurar_drive(body: dict) -> str:
    pasta = str(body.get("pasta") or "").strip().strip('"')
    if not pasta:
        raise Recusa("Escreva o caminho da pasta do Google Drive.")
    with lock:
        if pasta != fila["config"]["pasta_drive"]:
            fila["drive_vistos"] = {}  # another folder: everything in it is new
        fila["config"].update(pasta_drive=pasta, drive_ig=bool(body.get("ig")))
        _salvar()
    try:
        novas = criar_pastas_drive()
    except OSError as e:
        raise Recusa(f"Nao consegui criar as pastas: {e}")
    if novas is None:
        raise Recusa(f"Nao achei {Path(pasta).parent}. O Google Drive para computador esta aberto?")
    return f"Pasta salva. {novas} pasta(s) de Pagina criada(s)." if novas else "Pasta salva."


def desconectar(_body: dict) -> str:
    apagar_estado(CONTAS_FILE)
    return "Contas desconectadas (tokens apagados deste PC)."


def abrir_pasta(body: dict) -> str:
    alvo = {"entrada": ENTRADA, "videos": VIDEOS, "drive": _drive()}.get(body.get("what"), ENTRADA)
    if body.get("what") == "drive" and not alvo.is_dir():
        raise Recusa("A pasta do Google Drive nao foi encontrada.")
    alvo.mkdir(parents=True, exist_ok=True)
    os.startfile(alvo)
    return "ok"


CRIATIVO_MAX_PCT = 70  # on Phase 1 Pages, no creative above this share of a day's videos, summing every Page: the rest
# tests new creatives, so the next winner shows up while the current one still works...
CRIATIVO_MIN_VIDEOS = 4  # ...once that day has this many: 1 of 1 says nothing


def _avisos_dia() -> dict[int, list[str]]:
    """Item id -> warnings about its day: its Page already has another copy that day (one copy per Page a day), its
    creative passes CRIATIVO_MAX_PCT of the day's videos on Phase 1 Pages, or the radar found its copy did not work.
    Copies the radar knows as the same creative count as one. Nothing is held back."""
    radar = sys.modules.get("radar")  # loaded by the panel; read here only, so no import cycle
    dados = getattr(radar, "estado", None) or {}
    criativos, fracas = dados.get("config", {}).get("criativos", {}), dados.get("fracas", {})
    av_fracos, av_mantidos = dados.get("avatares_fracos", {}), set(dados.get("avatares_fracos_ignorados", []))
    S = roleta_dados() or {}
    casadas_d = roleta.casar_paginas(S, contas().get("paginas", [])) if S else {}
    rep_pids = {pid for rid, pid in casadas_d.items() if roleta.repostagem(S["paginas"][rid])}
    fase1 = {pid for rid, pid in casadas_d.items()
             if roleta.fase_efetiva(S["paginas"][rid]) == 1 and not S["paginas"][rid].get("pausada")}
    rep = _rep()
    familia = (lambda c, nome: rep.familia(c, nome)) if rep else (lambda c, nome: nome)
    vistos, out, do_dia = {}, {}, {}
    ativos = ("preparando", "rascunho", "agendado")
    for i in sorted(fila["itens"], key=lambda i: (i.get("quando") or 0, i["id"])):
        m = i.get("quando") and i["status"] != "erro" and COPIA_RE.search(i["nome"])
        if not m:
            continue
        copia = f"copy {int(m.group(1))}"
        criativo = (criativos.get(copia) or {}).get("nome") or copia
        dia = time.localtime(i["quando"] - FIM_DO_DIA_H * 3600)
        data = time.strftime("%Y-%m-%d", dia)
        n = _avatar(i["nome"])
        if n in av_fracos and n not in av_mantidos and i["status"] in ativos:
            f = av_fracos[n]
            out.setdefault(i["id"], []).append(f"O Avatar {n} não funcionou: {f['videos']} vídeos em {f['paginas']} Páginas, nenhum bom, "
                                               f"{str(f['mediana']).replace('.', ',')}× o normal.")
        if copia in fracas and i["status"] in ativos:
            f = fracas[copia]
            out.setdefault(i["id"], []).append(f"A {copia} não funcionou: {f['videos']} vídeos somando as Páginas e nenhum bom "
                                               f"(o melhor fez {f['melhor']:,} views).".replace(",", "."))
        for pid in {d.partition(":")[2] for d in i["destinos"]}:
            antes = vistos.setdefault((pid, data), (criativo, copia))
            if antes[0] != criativo and i["status"] in ativos and pid not in rep_pids:
                nome = (_pagina(pid) or {}).get("nome", "A Pagina")
                out.setdefault(i["id"], []).append(f"Uma copy por Página por dia: {nome} já tem a {antes[1]} em "
                                                   f"{time.strftime('%d/%m', dia)} e este vídeo é a {copia}.")
            if pid in fase1:
                lang_pg = _idioma((_pagina(pid) or {}).get("idioma"))
                do_dia.setdefault((lang_pg, data), []).append((i, familia(copia, criativo)))
    for (lang_pg, data), lista in do_dia.items():
        if len(lista) < CRIATIVO_MIN_VIDEOS:
            continue
        for criativo, n in Counter(c for _, c in lista).items():
            if 100 * n <= CRIATIVO_MAX_PCT * len(lista):
                continue
            tag_l = f" [{idiomas.SIGLA[lang_pg]}]" if lang_pg != "en" else ""
            texto = (f"{criativo}{tag_l} está em {n} de {len(lista)} vídeos da Fase 1 e da Repostagem em {data[8:]}/{data[5:7]}: o limite é "
                     f"{CRIATIVO_MAX_PCT}%, deixe pelo menos {100 - CRIATIVO_MAX_PCT}% para testar criativos novos.")
            for i, c in lista:
                if c == criativo and i["status"] in ativos and texto not in out.get(i["id"], []):
                    out.setdefault(i["id"], []).append(texto)
    if fila["config"].get("md5_entre_paginas"):  # 27/11/2026 (item 3)
        for i in fila["itens"]:
            if i["status"] in ativos and i["destinos"] and not i.get("repost_de") and (outras := _md5_conflito(i, _pids(i))):
                out.setdefault(i["id"], []).append(f"O mesmo MP4 já está (ou já foi) em {_nomes_paginas(outras)}: a Meta "
                                                   "trata como conteúdo repetido. Precisa de um vídeo regerado.")
    return out


def estado() -> dict:
    with lock:
        extra = _avisos_dia()
        base = _drive()
        drive = {"pasta": str(base), "existe": base.is_dir(), "ig": fila["config"]["drive_ig"],
                 "paginas": sum(1 for n in _pastas_paginas() if (base / n).is_dir()) if base.is_dir() else 0}
        itens = [
            {
                **i,
                "idioma": i.get("idioma") if i.get("idioma") in IDIOMAS else _idioma_video(i["nome"], i.get("origem", ""), i.get("destinos"), S=None),
                "avisos": [*i.get("avisos", []), *extra.get(i["id"], [])],
            }
            for i in fila["itens"]
        ]
        return {"contas": contas_publico(), "itens": itens, "config": fila["config"], "bloqueio": fila.get("bloqueio"),
                "roleta": roleta_publica(), "avatares_fotos": list(_mapa_fotos_avatares("en")),
                "avatares_fotos_es": list(_mapa_fotos_avatares("es")),
                "avatares_fotos_por_idioma": {lang: list(_mapa_fotos_avatares(lang)) for lang in IDIOMAS},
                "avatares_idiomas": _mapa_idiomas_avatares(),
                # 27/11/2026: marks of each Page (no access, dead, uncertain sends, ramp, DM, times) for the panel
                "paginas_info": _paginas_info(),
                "entrada": str(ENTRADA), "drive": drive, "log": fila["log"][-30:]}


ACOES = {"conectar": conectar, "desconectar": desconectar, "remover-perfil": remover_perfil, "idioma": definir_idioma,
         "configurar-massa": configurar_paginas_massa, "salvar": salvar, "agendar": agendar, "lote": lote,
         "destinos-lote": destinos_lote, "paginas-config": paginas_config, "agendar-sugeridos": agendar_sugeridos,
         "atualizar-paginas": atualizar_paginas, "avatares": avatares,
         "cancelar": cancelar, "reagendar": reagendar, "remover": remover, "importar": importar, "config": configurar, "drive": configurar_drive,
         "abrir-pasta": abrir_pasta, "incerto": incerto, "dm-conferida": dm_conferida}


# ─── HTTP (called by painel.py's Handler) ───────────────────


def get(h, path: str) -> None:
    if path == "/api/postagem/estado":
        return h.send_json(estado())
    if path == "/api/postagem/kakashi":
        return h.send_json(lista_kakashi())
    if path == "/api/postagem/roleta-db":
        return h.send_json(roleta_db())
    if path == "/api/postagem/ensaio":
        return h.send_json(ensaios())
    if path == "/postagem-roleta":
        return h.send_file(Path(__file__).with_name("roleta.html"), "text/html; charset=utf-8")
    if path.startswith("/postagem-foto-pagina/"):
        pid = re.sub(r"[^a-zA-Z0-9_-]", "", path[len("/postagem-foto-pagina/"):])
        return h.send_file(FOTOS_PAGINAS / f"{pid}.jpg", "image/jpeg")
    if path.startswith("/postagem-video/"):
        return h.send_file(_dentro(VIDEOS, path[len("/postagem-video/"):]))
    if path.startswith("/postagem-fonte/"):
        achado = _fonte(path[len("/postagem-fonte/"):])
        return h.send_file(achado[1] if achado else None, "video/mp4")
    h.send_error(404)


def post(h, path: str) -> None:
    if path == "/api/postagem/upload-foto-pagina":
        pid = re.sub(r"[^a-zA-Z0-9_-]", "", unquote(h.headers.get("X-Page-Id", "")))
        name = Path(unquote(h.headers.get("X-Filename", "foto.jpg"))).name
        if not pid or not _pagina(pid):
            return h.send_json({"ok": False, "msg": "Pagina nao encontrada."}, 400)
        if Path(name).suffix.lower() not in IMAGE_EXTS:
            return h.send_json({"ok": False, "msg": "Use JPG, PNG, WEBP ou JFIF."}, 400)
        FOTOS_PAGINAS.mkdir(parents=True, exist_ok=True)
        tmp = FOTOS_PAGINAS / f"_up_{pid}_{time.time_ns()}{Path(name).suffix.lower()}"
        if not h.save_upload(tmp):
            tmp.unlink(missing_ok=True)
            return h.send_json({"ok": False, "msg": "Arquivo vazio ou grande demais."}, 400)
        dest = FOTOS_PAGINAS / f"{pid}.jpg"
        if tmp.suffix.lower() in (".jpg", ".jpeg"):
            shutil.move(str(tmp), str(dest))
        else:
            res = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(tmp),
                                  "-frames:v", "1", "-q:v", "2", str(dest)],
                                 capture_output=True, creationflags=NO_WINDOW)
            tmp.unlink(missing_ok=True)
            if res.returncode != 0 or not dest.is_file():
                return h.send_json({"ok": False, "msg": "Nao consegui converter a imagem para JPG."}, 400)
        return h.send_json({"ok": True, "msg": "Foto pronta para enviar na Pagina.", "pid": pid})
    if path == "/api/postagem/upload":
        name = Path(unquote(h.headers.get("X-Filename", "video.mp4"))).name
        if Path(name).suffix.lower() not in VIDEO_EXTS:
            return h.send_json({"ok": False, "msg": "Use MP4, MOV, M4V ou WEBM."}, 400)
        DIR.mkdir(parents=True, exist_ok=True)
        tmp = DIR / f"_upload_{time.time_ns()}{Path(name).suffix.lower()}"
        if not h.save_upload(tmp):
            tmp.unlink(missing_ok=True)
            return h.send_json({"ok": False, "msg": "Arquivo vazio ou grande demais (max 400 MB)"}, 400)
        adicionar(tmp, "upload", name, mover=True)
        return h.send_json({"ok": True, "msg": f"'{name}' entrou na fila."})
    acao = ACOES.get(path[len("/api/postagem/"):])
    if not acao and path != "/api/postagem/roleta-db":
        return h.send_error(404)
    length = int(h.headers.get("Content-Length") or 0)
    body = json.loads(h.rfile.read(length) or b"{}")
    if path == "/api/postagem/roleta-db":
        try:
            return h.send_json({"ok": True, **roleta_gravar(body)})
        except Recusa as e:
            return h.send_json({"ok": False, "msg": str(e)}, 400)
    try:
        return h.send_json({"ok": True, "msg": acao(body)})
    except Confirmar as e:  # 27/11/2026: the page asks and sends it again with "confirmar": true
        return h.send_json({"ok": False, "confirmar": True, "msg": str(e)}, 409)
    except Recusa as e:
        return h.send_json({"ok": False, "msg": str(e)}, 400)
    except GraphError as e:
        return h.send_json({"ok": False, "msg": f"A Meta respondeu: {e}"}, 502)
