"""Gate 2: Clean offline Rocq 9.2 build via dune."""

from __future__ import annotations

import os
import shutil
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from .config import SiblingDep, StageConfig
from .hygiene import GateError

_CACHE_SUFFIXES = (".lia.cache", ".nia.cache", ".nra.cache")


@dataclass(frozen=True)
class BuildResult:
    """Outputs computed by Gate 2."""

    build_time_seconds: float
    build_log_text: str
    stage_warning_count: int


def resolve_dep_dir(rocq_dir: Path, dep: SiblingDep) -> Path:
    """Resolve a sibling theory directory, honoring any environment variable override."""
    override = os.environ.get(dep.env_var, "") if dep.env_var else ""
    raw = override or dep.dir
    p = Path(raw)
    return p if p.is_absolute() else (rocq_dir / p)


def _copy_theory(src_dir: Path, dst_dir: Path, exclude: tuple[str, ...]) -> None:
    dst_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src_dir / "dune", dst_dir / "dune")
    excluded = set(exclude)
    for vfile in sorted(src_dir.glob("*.v")):
        if vfile.name not in excluded:
            shutil.copy2(vfile, dst_dir / vfile.name)


def run_build(
    cfg: StageConfig,
    rocq_dir: Path,
    work_dir: Path,
    build_dir: Path,
    build_log: Path,
) -> BuildResult:
    """Execute Gate 2 clean offline dune build."""
    b = cfg.build
    dep_paths: list[Path] = []
    for dep in b.deps:
        dep_path = resolve_dep_dir(rocq_dir, dep)
        if not dep_path.is_dir():
            if dep.required:
                raise GateError(f"ERROR: Required sibling theory directory not found: {dep_path}")
            continue
        dep_paths.append(dep_path)

    if b.in_place:
        cwd = rocq_dir
    else:
        shutil.copy2(rocq_dir / "dune-project", work_dir / "dune-project")
        for dep, dep_path in zip(b.deps, dep_paths, strict=False):
            _copy_theory(dep_path, work_dir / dep.subdir, dep.exclude)
        stage_dst = work_dir / b.stage_subdir if b.stage_subdir else work_dir
        stage_dst.mkdir(parents=True, exist_ok=True)
        shutil.copy2(rocq_dir / "dune", stage_dst / "dune")
        for vname in cfg.rocq_files:
            shutil.copy2(rocq_dir / vname, stage_dst / vname)
        cwd = work_dir

    cmd: list[str] = ["dune", "build"]
    if b.no_buffer:
        cmd.append("--no-buffer")
    if b.jobs > 0:
        cmd.extend(["-j", str(b.jobs)])
    cmd.extend(["--build-dir", str(build_dir)])

    start = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=b.timeout_seconds if b.timeout_seconds > 0 else None,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        out_text = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
        build_log.write_text(out_text, encoding="utf-8", newline="\n")
        raise GateError(f"ERROR: dune build timed out after {b.timeout_seconds}s") from exc

    elapsed = round(time.monotonic() - start, 3)
    log_text = proc.stdout
    build_log.write_text(log_text, encoding="utf-8", newline="\n")

    if proc.returncode != 0:
        tail = "\n".join(log_text.splitlines()[-80:])
        raise GateError(f"ERROR: dune build failed (exit {proc.returncode}):\n{tail}")

    scan_roots = [rocq_dir] + (dep_paths if b.check_caches_in_deps else [])
    cache_hits: list[str] = []
    for root in scan_roots:
        for p in sorted(root.rglob("*")):
            if p.name.endswith(_CACHE_SUFFIXES):
                cache_hits.append(str(p))
    if cache_hits:
        raise GateError("ERROR: solver cache files found in source tree:\n" + "\n".join(cache_hits))

    log_lines = log_text.splitlines()
    stage_warnings = 0
    if b.warning_prefix:
        for i in range(len(log_lines) - 1):
            if log_lines[i].startswith(b.warning_prefix) and log_lines[i + 1].startswith("Warning:"):
                if any(sub in log_lines[i + 1] for sub in b.warning_ignore_substrings):
                    continue
                stage_warnings += 1

    return BuildResult(
        build_time_seconds=elapsed,
        build_log_text=log_text,
        stage_warning_count=stage_warnings,
    )
