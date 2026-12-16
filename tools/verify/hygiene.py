"""Gate 1: Rocq source hygiene, encoding, solver caches, and shim parity checks."""

from __future__ import annotations

import hashlib
import os
import re
from dataclasses import dataclass
from pathlib import Path

from .config import StageConfig
from .coq_parse import strip_coq_comments

_CACHE_SUFFIXES = (".lia.cache", ".nia.cache", ".nra.cache")
_BUILD_OUTPUT_SUFFIXES = (".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o")
_SEC_OPEN = re.compile(r"^\s*Section\s+([A-Za-z0-9_']+)\s*\.")
_SEC_CLOSE = re.compile(r"^\s*End\s+([A-Za-z0-9_']+)\s*\.")
_MUTABLE_RE = re.compile(r"\bref\b|:=|\bmutable\b")


class GateError(RuntimeError):
    """Raised when a verification gate fails."""


@dataclass(frozen=True)
class HygieneResult:
    """Outputs computed by Gate 1."""

    admitted_count: int
    section_scoped_declarations: int
    files_checked: int
    shim_sha256: dict[str, str]
    zarith_shim_sha256: str
    shim_identical_to_fval: bool


def _resolve_ref_dir(rocq_dir: Path, ref_dir: str, env_var: str) -> Path | None:
    if not ref_dir and not env_var:
        return None
    override = os.environ.get(env_var, "") if env_var else ""
    raw = override or ref_dir
    if not raw:
        return None
    p = Path(raw)
    return p if p.is_absolute() else (rocq_dir / p)


def run_hygiene(cfg: StageConfig, rocq_dir: Path) -> HygieneResult:
    """Execute Gate 1 source hygiene checks in `rocq_dir`."""
    h = cfg.hygiene
    files = list(cfg.rocq_files)
    hits: list[str] = []
    admitted = 0
    section_decls = 0

    if h.check_exact_v_files:
        on_disk = sorted(p.name for p in rocq_dir.glob("*.v"))
        if sorted(files) != on_disk:
            raise GateError(f"ERROR: .v files on disk {on_disk} differ from audited list {sorted(files)}")

    forbidden_pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in h.forbidden_keywords) + r")\b")
    sec_pat = (
        re.compile(r"\b(" + "|".join(re.escape(k) for k in h.section_keywords) + r")\b") if h.section_keywords else None
    )

    for fname in files:
        fpath = rocq_dir / fname
        if not fpath.is_file():
            hits.append(f"{fname}: file is missing")
            continue
        raw = fpath.read_bytes()
        if h.check_cr and b"\r" in raw:
            hits.append(f"{fname}: CR line ending")
        if h.check_tab and b"\t" in raw:
            hits.append(f"{fname}: TAB character")
        if h.check_ascii and any(c > 127 for c in raw):
            hits.append(f"{fname}: non-ASCII byte")

        decoded = raw.decode("utf-8", errors="replace")
        lines = decoded.splitlines()
        if h.max_lines > 0 and len(lines) > h.max_lines:
            hits.append(f"{fname}: exceeds {h.max_lines} lines ({len(lines)})")

        text = strip_coq_comments("\n".join(lines)) if h.strip_comments else "\n".join(lines)

        if h.allow_section_scoped and sec_pat is not None:
            stack: list[str] = []
            for lineno, line in enumerate(text.splitlines(), 1):
                mo = _SEC_OPEN.match(line)
                if mo:
                    stack.append(mo.group(1))
                mc = _SEC_CLOSE.match(line)
                if mc:
                    if not stack or stack[-1] != mc.group(1):
                        hits.append(f"{fname}:{lineno}: End {mc.group(1)} closes no open Section")
                    else:
                        stack.pop()
                for m in forbidden_pat.finditer(line):
                    if m.group(1) == "Admitted":
                        admitted += 1
                    hits.append(f"{fname}:{lineno}: {line.strip()}")
                for m in sec_pat.finditer(line):
                    if stack:
                        section_decls += 1
                    else:
                        hits.append(f"{fname}:{lineno}: top-level {m.group(1)}: {line.strip()}")
            if stack:
                hits.append(f"{fname}: unclosed Section {stack}")
        else:
            combined_kws = tuple(h.forbidden_keywords) + (tuple(h.section_keywords) if sec_pat is not None else ())
            combined_pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in combined_kws) + r")\b")
            for lineno, line in enumerate(text.splitlines(), 1):
                for m in combined_pat.finditer(line):
                    if m.group(1) == "Admitted":
                        admitted += 1
                    hits.append(f"{fname}:{lineno}: {line.strip()}")

    if h.check_caches:
        for p in sorted(rocq_dir.rglob("*")):
            if p.name.endswith(_CACHE_SUFFIXES):
                hits.append(f"{p.relative_to(rocq_dir)}: solver cache file in source tree")

    if h.check_build_outputs:
        for p in sorted(rocq_dir.rglob("*")):
            if p.name.endswith(_BUILD_OUTPUT_SUFFIXES) or p.name == "_build":
                hits.append(f"{p.relative_to(rocq_dir)}: build output in source tree")

    for dead in h.forbidden_shims:
        if (rocq_dir / dead).exists():
            hits.append(f"{dead}: forbidden dead shim exists")

    ref_dir = _resolve_ref_dir(rocq_dir, h.shim_ref_dir, h.shim_ref_env_var)
    shim_ref_checked = ref_dir is not None and ref_dir.is_dir()
    if h.shim_ref_required and not shim_ref_checked:
        hits.append(f"reference shim directory is missing: {ref_dir}")

    shim_sha: dict[str, str] = {}
    for name in h.shims:
        mine = rocq_dir / name
        if not mine.is_file():
            hits.append(f"{name} is missing")
            continue
        raw = mine.read_bytes()
        if h.check_cr and b"\r" in raw:
            hits.append(f"{name}: CR line ending")
        if h.check_ascii and any(c > 127 for c in raw):
            hits.append(f"{name}: non-ASCII byte")
        if h.check_shim_purity and name.endswith(".ml"):
            txt = raw.decode("utf-8", errors="replace")
            if "Obj.magic" in txt:
                hits.append(f"{name}: contains Obj.magic")
            if "==" in txt:
                hits.append(f"{name}: contains physical equality (==)")
            if _MUTABLE_RE.search(txt):
                hits.append(f"{name}: contains mutable state")
        if shim_ref_checked and ref_dir is not None:
            ref = ref_dir / name
            if not ref.is_file():
                hits.append(f"reference shim {ref} is missing")
            elif raw != ref.read_bytes():
                hits.append(f"{name} is not byte-identical to {ref}")
        shim_sha[name] = hashlib.sha256(raw).hexdigest()

    for script in h.check_scripts:
        sp = rocq_dir / script
        if sp.is_file():
            raw = sp.read_bytes()
            if (h.check_cr and b"\r" in raw) or (h.check_ascii and any(c > 127 for c in raw)):
                hits.append(f"{script}: CR line ending or non-ASCII byte")

    if hits:
        msg = "ERROR: Source hygiene failures:\n" + "\n".join(f"  {item}" for item in hits)
        raise GateError(msg)

    return HygieneResult(
        admitted_count=admitted,
        section_scoped_declarations=section_decls,
        files_checked=len(files),
        shim_sha256=shim_sha,
        zarith_shim_sha256=shim_sha.get("zarith_shim.ml", ""),
        shim_identical_to_fval=shim_ref_checked,
    )
