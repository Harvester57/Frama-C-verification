"""Gate 4: Extracted OCaml parity, hygiene audit, and optional ExtractDiff.v parity."""

from __future__ import annotations

import hashlib
import re
import shutil
from dataclasses import dataclass
from pathlib import Path

from .config import StageConfig
from .coq_parse import (
    alpha_equivalent,
    extract_extraction_directives,
    extract_extraction_roots,
    ocaml_globals_of,
    split_ocaml_blocks,
    strip_coq_comments,
)
from .hygiene import GateError

_MUTABLE_RE = re.compile(r"\bref\b|:=|\bmutable\b")


@dataclass(frozen=True)
class DiffParityResult:
    """Parity statistics between Extract.v and ExtractDiff.v."""

    directive_count: int
    core_blocks_in_diff_module: dict[str, int]
    core_blocks_alpha_renamed: dict[str, int] | None
    core_operations: int
    diff_operations: int


@dataclass(frozen=True)
class ExtractionResult:
    """Outputs computed by Gate 4."""

    extracted_sha256: dict[str, str]
    extracted_stats: dict[str, dict[str, int | str]]
    ocaml_loc: dict[str, int]
    fresh_paths: dict[str, Path]
    diff_parity: DiffParityResult | None


def _find_extracted(build_default: Path, filename: str) -> Path:
    matches = sorted(build_default.rglob(filename))
    if not matches:
        raise GateError(f"ERROR: extraction did not produce {filename} under {build_default}")
    return matches[0]


def _check_extracted_hygiene(cfg: StageConfig, label: str, fresh: bytes) -> None:
    e = cfg.extraction
    if e.check_cr and b"\r" in fresh:
        raise GateError(f"ERROR: CR byte in {label}")
    if e.check_ascii and any(c > 127 for c in fresh):
        raise GateError(f"ERROR: non-ASCII byte in {label}")
    text = fresh.decode("utf-8")
    if e.forbid_obj_magic and "Obj.magic" in text:
        raise GateError(f"ERROR: Found Obj.magic in {label}")
    if e.forbid_rdefinitions and "Rdefinitions" in text:
        raise GateError(f"ERROR: Found Rdefinitions in {label}")
    if e.forbid_classical and "Classical" in text:
        raise GateError(f"ERROR: Found Classical in {label}")
    if e.forbid_float_module and re.search(r"Float\.", text):
        raise GateError(f"ERROR: Found Float. primitive in {label}")
    if label.endswith(".ml"):
        if e.forbid_assert_false and "assert false" in text:
            raise GateError(f"ERROR: Found unreachable assert false in {label}")
        if e.forbid_physical_eq and "==" in text:
            raise GateError(f"ERROR: Found physical equality (==) in {label}")
        if e.forbid_mutable_refs and _MUTABLE_RE.search(text):
            raise GateError(f"ERROR: Found mutable state in {label}")


def _check_diff_parity(cfg: StageConfig, rocq_dir: Path) -> DiffParityResult:
    e = cfg.extraction
    for name in ("Extract.v", "ExtractDiff.v"):
        text = (rocq_dir / name).read_text(encoding="utf-8")
        if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", text, re.M):
            raise GateError(f"ERROR: {name} must not state theorems or lemmas")
    diff_raw = (rocq_dir / "ExtractDiff.v").read_text(encoding="utf-8")
    if re.search(r"^\s*Print\s+Assumptions\b", diff_raw, re.M):
        raise GateError("ERROR: the axiom audit (Print Assumptions) belongs to Extract.v")

    core_clean = strip_coq_comments((rocq_dir / "Extract.v").read_text(encoding="utf-8"))
    diff_clean = strip_coq_comments(diff_raw)
    core_directives = extract_extraction_directives(core_clean, include_all_extraction=e.include_all_extraction)
    diff_directives = extract_extraction_directives(diff_clean, include_all_extraction=e.include_all_extraction)
    if not core_directives or core_directives != diff_directives:
        raise GateError("ERROR: Extract.v and ExtractDiff.v state different extraction directives")

    shared: dict[str, int] = {}
    renamed: dict[str, int] = {}
    for ext in ("ml", "mli"):
        core_text = (rocq_dir / "extracted" / f"{e.core_module}.{ext}").read_text(encoding="utf-8")
        diff_text = (rocq_dir / "extracted" / f"{e.diff_module}.{ext}").read_text(encoding="utf-8")
        core_blocks = split_ocaml_blocks(core_text, split_module_headers=e.split_module_headers)
        diff_blocks = split_ocaml_blocks(diff_text, split_module_headers=e.split_module_headers)
        diff_set = set(diff_blocks)
        core_globals = ocaml_globals_of(core_text) if e.alpha_rename_diff else set()
        diff_globals = ocaml_globals_of(diff_text) if e.alpha_rename_diff else set()
        missing: list[str] = []
        alpha = 0
        for block in core_blocks:
            if block in diff_set:
                continue
            if e.alpha_rename_diff and any(alpha_equivalent(block, d, core_globals, diff_globals) for d in diff_blocks):
                alpha += 1
            else:
                missing.append(block.splitlines()[0])
        if missing:
            raise GateError(
                f"ERROR: {len(missing)} blocks of {e.core_module}.{ext} are not in {e.diff_module}.{ext}: {missing[:3]}"
            )
        shared[ext] = len(core_blocks)
        renamed[ext] = alpha

    return DiffParityResult(
        directive_count=len(core_directives),
        core_blocks_in_diff_module=shared,
        core_blocks_alpha_renamed=renamed if e.alpha_rename_diff else None,
        core_operations=len(extract_extraction_roots(core_clean)),
        diff_operations=len(extract_extraction_roots(diff_clean)),
    )


def run_extraction(cfg: StageConfig, rocq_dir: Path, build_dir: Path) -> ExtractionResult:
    """Execute Gate 4 extraction verification and hygiene checks."""
    e = cfg.extraction
    build_default = build_dir / "default"
    extracted_dir = rocq_dir / "extracted"
    extracted_dir.mkdir(parents=True, exist_ok=True)

    modules = [e.core_module] + ([e.diff_module] if e.diff_module else [])
    expected_names = [f"{mod}.{ext}" for mod in modules for ext in ("ml", "mli")]

    sha: dict[str, str] = {}
    stats: dict[str, dict[str, int | str]] = {}
    fresh_paths: dict[str, Path] = {}

    for fname in expected_names:
        fresh_path = _find_extracted(build_default, fname)
        fresh_paths[fname] = fresh_path
        fresh_bytes = fresh_path.read_bytes()
        rel_label = f"extracted/{fname}"
        dst = extracted_dir / fname

        if e.compare_committed:
            if not dst.is_file():
                raise GateError(f"ERROR: committed file {rel_label} is missing")
            committed_bytes = dst.read_bytes()
            if e.check_cr and (b"\r" in fresh_bytes or b"\r" in committed_bytes):
                raise GateError(f"ERROR: CR byte in {rel_label} (fresh or committed)")
            if fresh_bytes != committed_bytes:
                raise GateError(
                    f"ERROR: the fresh extraction differs from the committed {rel_label} "
                    f"({len(fresh_bytes)} bytes against {len(committed_bytes)})"
                )
        else:
            shutil.copy2(fresh_path, dst)

        _check_extracted_hygiene(cfg, rel_label, fresh_bytes)
        digest = hashlib.sha256(fresh_bytes).hexdigest()
        sha[rel_label] = digest
        stats[fname] = {
            "lines": len(fresh_bytes.decode("utf-8").splitlines()),
            "bytes": len(fresh_bytes),
            "sha256": digest,
        }

    if e.check_extra_files:
        extras = sorted(p.name for p in extracted_dir.iterdir() if p.name not in expected_names)
        if extras:
            raise GateError(f"ERROR: unexpected files in extracted/: {extras}")

    diff_parity = _check_diff_parity(cfg, rocq_dir) if e.check_diff_parity else None

    loc_files = list(e.ocaml_loc_files)
    if not loc_files:
        loc_files = list(cfg.hygiene.shims) + [f"extracted/{name}" for name in expected_names]
    ocaml_loc = {rel: len((rocq_dir / rel).read_text(encoding="utf-8").splitlines()) for rel in loc_files}

    return ExtractionResult(
        extracted_sha256=sha,
        extracted_stats=stats,
        ocaml_loc=ocaml_loc,
        fresh_paths=fresh_paths,
        diff_parity=diff_parity,
    )
