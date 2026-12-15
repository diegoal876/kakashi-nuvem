"""Idiomas da operação do Kakashi: uma tabela só para EN, ES, DE e ED.

Cada idioma é uma estrutura isolada (avatares com numeração própria, _Rodízio próprio, Roleta própria).
Para um idioma novo, acrescente uma linha em cada dicionário abaixo.

14/12/2026 (decisão do usuário): "ed" é a frente de ED (disfunção erétil) para a Alemanha. É uma estrutura própria
(avatares, Drive, _Rodízio, Roleta), mas FALA alemão, dublada do inglês como a perda de peso do alemão: tudo o que é
fala (Whisper, voz, tradução, ritmo, CTA falado) usa fala(lang), que dá "de" para ela. A aveia (INGREDIENTE_DE) é só da
perda de peso, nunca do ED. Nunca recebe vídeo nem avatar do alemão, e vice-versa.
"""
from __future__ import annotations

import re

IDIOMAS = ("en", "es", "de", "ed")
PADRAO = "en"

SIGLA = {"en": "EN", "es": "ES", "de": "DE", "ed": "ED"}
BANDEIRA = {"en": "🇺🇸", "es": "🇪🇸", "de": "🇩🇪", "ed": "🩺"}
NOME = {"en": "Inglês", "es": "Espanhol", "de": "Alemão", "ed": "ED Alemanha"}
NOME_EN = {"en": "English", "es": "Spanish", "de": "German", "ed": "German"}  # para prompts do Flow/Gemini (a fala)
WHISPER = {"en": "en", "es": "es", "de": "de", "ed": "de"}
# Língua falada de cada estrutura: o ED fala alemão
FALA = {"en": "en", "es": "es", "de": "de", "ed": "de"}
# Selo da última cena. "|" quebra a linha do selo (finalizar.build_ass).
# DE desde 01/12/2026: o fim diz que o link está nos comentários (antes era KOMMENTIERE JA).
CTA = {"en": "COMMENT YES", "es": "COMENTA SÍ", "de": "LINK IN DEN|KOMMENTAREN", "ed": "LINK IN DEN|KOMMENTAREN"}
CTA_ANTIGOS = ("COMENTA SI", "KOMMENTIERE JA")  # selos padrão de antes: seguem o idioma do vídeo como os de hoje
RODIZIO = {"en": "_Rodízio", "es": "_Rodízio ES", "de": "_Rodízio DE", "ed": "_Rodízio ED"}
AVATAR_SUB = {"en": "", "es": "es", "de": "de", "ed": "ed"}                       # subpasta de AVATAR_DIR
AVATAR_DRIVE = {"en": "Avatares", "es": "Avatares ES", "de": "Avatares DE", "ed": "Avatares ED"}
FALAS = {"en": "falas.json", "es": "falas_es.json", "de": "falas_de.json", "ed": "falas_ed.json"}  # o ED tem a sua tradução alemã
NOME_AVATAR = {"en": "avatar", "es": "avatar_es", "de": "avatar_de", "ed": "avatar_ed"}  # prefixo das pastas de saída
PREF_CHAVE = {"en": "av", "es": "es_av", "de": "de_av", "ed": "ed_av"}               # ids dos avatares na Roleta
CHAVE_RADAR = {"en": "", "es": "es:", "de": "de:", "ed": "ed:"}
SUFIXO = {"en": "", "es": "_es", "de": "_de", "ed": "_ed"}                         # sufixo de arquivo (lipsync etc.)

# Modelo do faster-whisper por idioma (finalizar.py). Um modelo que não está no PC cai para
# WHISPER_MODELO_RESERVA sem erro e sem baixar nada (o turbo só entra quando já estiver em cache).
WHISPER_MODELO = {"en": "small", "es": "large-v3-turbo", "de": "large-v3-turbo", "ed": "large-v3-turbo"}
WHISPER_MODELO_RESERVA = "small"

# Verbo e palavra do CTA falado (selo ancorado no verbo). Grafia já normalizada: minúsculas, sem acento.
CTA_VERBOS = {
    "en": ("comment", "comments", "commenting", "commented"),
    "es": ("comenta", "comente", "comentar", "comentame", "comentenme", "comenten", "comentalo"),
    # "Der Link ist in den Kommentaren"; o "kommentiere JA" de antes continua ancorando cenas já gravadas
    "de": ("link", "links", "kommentiere", "kommentier", "kommentiert", "kommentieren", "kommentiers"),
}
CTA_PALAVRA = {"en": ("yes",), "es": ("si",), "de": ("kommentaren", "kommentare", "kommentar", "kommis", "ja")}
CTA_VERBOS["ed"] = CTA_VERBOS["de"]  # o ED fala alemão
CTA_PALAVRA["ed"] = CTA_PALAVRA["de"]
CTA_JANELA = {"de": 5, "ed": 5}  # quantas palavras depois do verbo a palavra do CTA pode vir (padrão 3)

# Alemão (01/12/2026): o ingrediente falado é aveia, nunca bicarbonato.
INGREDIENTE_DE = "Haferflocken"
CTA_FALA_DE = "Der Link ist in den Kommentaren."


def selos_padrao() -> set[str]:
    """Selos padrão (de hoje e de antes), em maiúsculas, com e sem a quebra de linha."""
    out = set()
    for c in list(CTA.values()) + list(CTA_ANTIGOS):
        out |= {c.upper(), c.upper().replace("|", " ")}
    return out

# Vícios de fala removidos na limpeza (finalizar.py), nunca quando a palavra está no roteiro.
# Comparados depois da normalização (sem acento): "äh" vira "ah". No espanhol "eh" fica de fora (é legítimo).
VICIOS = {
    "en": ("aa", "aaa", "aaaa", "ah", "ahh", "ee", "eee", "eeee", "eh", "er", "erm", "hm", "hmm", "mhm",
           "oh", "ohh", "oo", "ooo", "oooo", "uh", "uhh", "uhhh", "um", "umm", "ummm"),
    "es": ("ehh", "ehhh", "eeh", "eee", "mmm", "mm", "mhm", "hmm", "hm", "emm", "emmm", "umm", "ummm",
           "ahh", "aaa", "uhh", "ehm"),
    "de": ("äh", "ähm", "äähm", "öhm", "öh", "hm", "hmm", "mhm", "mm", "mmm", "ehm", "ähh"),
}
VICIOS["ed"] = VICIOS["de"]
# Falhas de voz típicas do Veo (iguais em todo idioma)
FALHAS_VOZ_VEO = ("oshou", "oshow", "ooohhss", "oohs", "aah", "aahs", "uuh", "uuhs")


def fala(lang) -> str:
    """Língua falada da estrutura: 'ed' -> 'en'. Use em tudo o que é fala (Whisper, voz, falas, dublagem, CTA falado)."""
    return FALA.get(norm(lang), PADRAO)


def dublado(lang) -> bool:
    """True se a estrutura fala outra língua que não o inglês da base (ES, DE, ED): precisa de tradução e dublagem."""
    return fala(lang) != PADRAO


def norm(valor, padrao: str = PADRAO) -> str:
    """'ES', ' de ', 'Espanhol'... -> 'es' / 'de'; qualquer outra coisa -> padrao."""
    s = str(valor or "").strip().lower()
    if s in IDIOMAS:
        return s
    for lang, nome in NOME.items():
        if s and s in (nome.lower(), NOME_EN[lang].lower()):
            return lang
    return padrao


def valido(valor) -> bool:
    return str(valor or "").strip().lower() in IDIOMAS


def ou_none(valor) -> str | None:
    """Idioma válido ou None (para filtros opcionais)."""
    s = str(valor or "").strip().lower()
    return s if s in IDIOMAS else None


def tag(lang) -> str:
    """'🇩🇪 DE'."""
    lang = norm(lang)
    return f"{BANDEIRA[lang]} {SIGLA[lang]}"


def rotulo(lang) -> str:
    """'🇩🇪 Alemão (DE)'."""
    lang = norm(lang)
    return f"{BANDEIRA[lang]} {NOME[lang]} ({SIGLA[lang]})"


def de_nome(nome) -> str | None:
    """Idioma pelo nome da pasta/arquivo ('avatar_de_3', 'Avatar 5 copy2_es.mp4'); None se não der para saber."""
    n = str(nome or "").lower()
    for lang in IDIOMAS:
        if lang != PADRAO and NOME_AVATAR[lang] in n:
            return lang
    return None


def de_sufixo(nome) -> str | None:
    """Arquivo terminado em _es / _de (antes da extensão). O 'es' aceita espaço, ponto ou hífen antes (era assim);
    o 'de' só com _, porque 'de' no fim do nome é comum em português e espanhol ('receita de.mp4')."""
    nome = str(nome or "")
    if re.search(r"(?:^|[_\s.-])es(?:\.[a-z0-9]+)?$", nome, re.I):
        return "es"
    for lang in IDIOMAS:
        if lang not in (PADRAO, "es") and re.search(rf"_{lang}(?:\.[a-z0-9]+)?$", nome, re.I):
            return lang
    return None


def de_pasta_avatar(nome_pasta) -> str | None:
    """'es', 'Avatares ES', 'de', 'Avatares DE' -> idioma."""
    n = str(nome_pasta or "").strip().lower()
    for lang in IDIOMAS:
        if lang != PADRAO and n in (AVATAR_SUB[lang], AVATAR_DRIVE[lang].lower()):
            return lang
    return None


def rodizios() -> dict[str, str]:
    """Nome da pasta de rodízio (com variações sem acento e com _) -> idioma."""
    out = {}
    for lang, pasta in RODIZIO.items():
        for v in {pasta, pasta.replace("í", "i")}:
            out[v] = lang
            out[v.replace(" ", "_")] = lang
    return out
