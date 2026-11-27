"""Atomic JSON persistence with .tmp -> fsync -> .bak backup and automatic recovery.

Mirrors Zerum's `broker-storage.mjs` atomic write and corruption recovery pattern:
1. Writes JSON to a temporary `.tmp` file in the same directory.
2. Flushes and calls `os.fsync()` so bytes are committed to disk.
3. Copies/moves the previous valid file to `<file>.bak`.
4. Atomically replaces `<file>` with `<file>.tmp` via `os.replace()`.
5. On read, if `<file>` is missing or corrupted (truncated by power loss/crash),
   automatically falls back to `<file>.bak` and restores `<file>`.
"""
from __future__ import annotations

import copy
import json
import os
import shutil
import threading
from pathlib import Path
from typing import Any

_WRITE_LOCK = threading.RLock()


def bak_path_for(path: Path | str) -> Path:
    p = Path(path)
    return p.with_name(p.name + ".bak")


def atomic_write_json(path: Path | str, data: Any, *, indent: int = 2, backup: bool = True) -> None:
    """Atomically write `data` as UTF-8 JSON to `path`, maintaining a `.bak` backup.

    `backup=False` não copia o arquivo atual para o `.bak` (usado ao restaurar
    do `.bak`, para não trocar o backup bom pelo arquivo corrompido)."""
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, indent=indent, ensure_ascii=False) + "\n"
    encoded = payload.encode("utf-8")
    bak = bak_path_for(target)

    with _WRITE_LOCK:
        tmp = target.with_name(f".{target.name}.{os.getpid()}.{threading.get_ident()}.tmp")
        try:
            with open(tmp, "wb") as f:
                f.write(encoded)
                f.flush()
                try:
                    os.fsync(f.fileno())
                except OSError:
                    pass
            if backup and target.is_file() and target.stat().st_size > 0:
                try:
                    shutil.copy2(target, bak)
                except OSError:
                    pass
            os.replace(tmp, target)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass


def safe_read_json(path: Path | str, default: Any = None, *, restore_from_bak: bool = True) -> Any:
    """Read JSON from `path`; if corrupted or missing, recover from `<path>.bak` if available."""
    target = Path(path)
    bak = bak_path_for(target)

    if target.is_file():
        try:
            raw = target.read_text(encoding="utf-8")
            if raw.strip():
                return json.loads(raw)
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    if bak.is_file():
        try:
            raw_bak = bak.read_text(encoding="utf-8")
            if raw_bak.strip():
                parsed = json.loads(raw_bak)
                if restore_from_bak:
                    try:
                        # Guarda o arquivo corrompido à parte e restaura sem
                        # tocar no .bak (antes o corrompido ia por cima dele).
                        if target.is_file():
                            try:
                                os.replace(target, target.with_name(target.name + ".corrompido"))
                            except OSError:
                                pass
                        atomic_write_json(target, parsed, backup=False)
                    except OSError:
                        pass
                return parsed
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    return copy.deepcopy(default)
