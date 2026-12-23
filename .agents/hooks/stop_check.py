#!/usr/bin/env python3
"""Antigravity Stop hook for Frama-C-Verification.

Runs fast deterministic hygiene and ledger checks when tracked or untracked
repository files have changed. Caps forced retries at MAX_RETRIES per turn to
prevent infinite loops.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

MAX_RETRIES = 3

_LF_EXTENSIONS = {
    ".py",
    ".sh",
    ".v",
    ".ml",
    ".mli",
    ".md",
    ".toml",
    ".json",
    ".yml",
    ".yaml",
}
_FORBIDDEN_CACHE_SUFFIXES = (".lia.cache", ".nia.cache", ".nra.cache")
_ROCQ_FORBIDDEN_RE = re.compile(
    r"^\s*(?:Admitted\s*\.|(?:Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\s+[A-Za-z_])",
    re.MULTILINE,
)


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and text[i] == "*" and text[i + 1] == ")":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _state_file(payload: dict[str, Any]) -> Path:
    art_dir = str(payload.get("artifactDirectoryPath") or "").strip()
    if art_dir:
        base = Path(art_dir) / "scratch"
    else:
        base = Path(tempfile.gettempdir()) / "antigravity-stop-hooks"
    base.mkdir(parents=True, exist_ok=True)
    return base / "stop_check_tries.json"


def _load_retries(state_path: Path, key: str) -> int:
    try:
        data = json.loads(state_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            return int(data.get(key, 0))
    except OSError, ValueError, json.JSONDecodeError:
        pass
    return 0


def _save_retries(state_path: Path, key: str, count: int) -> None:
    data: dict[str, int] = {}
    try:
        loaded = json.loads(state_path.read_text(encoding="utf-8"))
        if isinstance(loaded, dict):
            data = {str(k): int(v) for k, v in loaded.items() if isinstance(v, int)}
    except OSError, ValueError, json.JSONDecodeError:
        pass
    if count <= 0:
        data.pop(key, None)
    else:
        data[key] = count
    try:
        state_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    except OSError:
        pass


def _git_changed_files(repo_root: Path) -> list[str]:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "status", "--porcelain", "-uall"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except OSError, subprocess.SubprocessError:
        return []
    if proc.returncode != 0:
        return []
    files: list[str] = []
    for line in proc.stdout.splitlines():
        if len(line) < 4:
            continue
        rel = line[3:].strip()
        if " -> " in rel:
            rel = rel.split(" -> ", 1)[1].strip()
        rel = rel.strip('"').replace("\\", "/")
        if rel:
            files.append(rel)
    return sorted(set(files))


def _run_cmd(args: list[str], cwd: Path, timeout_s: int = 45) -> tuple[bool, str]:
    env = dict(os.environ)
    env["PYTHONIOENCODING"] = "utf-8"
    try:
        proc = subprocess.run(
            args,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False, f"Timed out after {timeout_s}s: {' '.join(args)}"
    except OSError as exc:
        return False, f"Failed to execute {' '.join(args)}: {exc}"
    if proc.returncode == 0:
        return True, ""
    combined = (proc.stdout + "\n" + proc.stderr).strip().splitlines()
    tail = "\n".join(combined[-25:])
    return False, f"Command failed (rc={proc.returncode}): {' '.join(args)}\n{tail}"


def run_repo_checks(repo_root: Path, changed: list[str]) -> list[str]:
    failures: list[str] = []

    # 1. Fast file-level hygiene on modified/untracked files.
    changed_py: list[str] = []
    for rel in changed:
        full = repo_root / rel
        if rel.endswith(_FORBIDDEN_CACHE_SUFFIXES):
            failures.append(f"Forbidden Rocq cache artifact present: {rel}")
            continue
        if not full.is_file():
            continue
        ext = full.suffix.lower()
        if ext in _LF_EXTENSIONS:
            try:
                raw = full.read_bytes()
            except OSError:
                continue
            if b"\r\n" in raw:
                failures.append(f"CRLF line endings detected in {rel} (LF required).")
            if ext == ".v" and "/tests/" not in f"/{rel}":
                text = raw.decode("utf-8", errors="replace")
                m = _ROCQ_FORBIDDEN_RE.search(_strip_rocq_comments(text))
                if m:
                    failures.append(f"Forbidden Rocq command {m.group(0).strip()!r} in {rel}.")
        if ext == ".py":
            changed_py.append(rel)

    # 2. Extraction directive audit when Rocq or extraction ledger files changed.
    needs_extraction = any(
        rel.endswith(".v") or rel.startswith("ledger/extraction") or rel.startswith("tools/ledger/check_extraction")
        for rel in changed
    )
    if needs_extraction and (repo_root / "tools/ledger/check_extraction.py").is_file():
        ok, msg = _run_cmd([sys.executable, "tools/ledger/check_extraction.py"], repo_root, timeout_s=30)
        if not ok:
            failures.append(msg)

    # 3. Ledger & generated docs freshness when ledger/docs/README/stages changed.
    needs_ledger = any(rel.startswith(("ledger/", "tools/ledger/")) or rel == "README.md" for rel in changed)
    if needs_ledger:
        for script, timeout_s in (
            ("tools/ledger/build_ledger.py", 90),
            ("tools/ledger/render_docs.py", 45),
        ):
            if (repo_root / script).is_file():
                ok, msg = _run_cmd([sys.executable, script, "--check"], repo_root, timeout_s=timeout_s)
                if not ok:
                    failures.append(msg)

    # 4. Ruff lint on changed Python files.
    if changed_py:
        ok, msg = _run_cmd([sys.executable, "-m", "ruff", "check", *changed_py], repo_root, timeout_s=30)
        if not ok:
            failures.append(msg)

    return failures


def evaluate_stop(payload: dict[str, Any], repo_root: Path | None = None) -> dict[str, Any]:
    if os.environ.get("AGY_SKIP_STOP_HOOK") == "1":
        return {}

    reason = str(payload.get("terminationReason") or "NO_TOOL_CALL")
    if reason != "NO_TOOL_CALL":
        return {}

    root = repo_root if repo_root is not None else Path(__file__).resolve().parents[2]
    conv_id = str(payload.get("conversationId") or "default")
    retry_key = f"{conv_id}::{root}"
    state_path = _state_file(payload)

    continuation_active = bool(payload.get("continuationActive", False))
    if not continuation_active:
        _save_retries(state_path, retry_key, 0)

    changed = _git_changed_files(root)
    if not changed:
        _save_retries(state_path, retry_key, 0)
        return {}

    failures = run_repo_checks(root, changed)
    if not failures:
        _save_retries(state_path, retry_key, 0)
        return {}

    tries = _load_retries(state_path, retry_key)
    if tries >= MAX_RETRIES:
        _save_retries(state_path, retry_key, 0)
        return {}

    _save_retries(state_path, retry_key, tries + 1)
    summary = "\n\n".join(failures)
    return {
        "decision": "continue",
        "reason": (
            f"[Frama-C-Verification Stop Hook — attempt {tries + 1}/{MAX_RETRIES}] "
            f"Fix the following verification failures before stopping:\n\n{summary}"
        ),
    }


def main() -> int:
    try:
        raw = sys.stdin.read()
        payload = json.loads(raw) if raw.strip() else {}
    except OSError, ValueError, json.JSONDecodeError:
        sys.stdout.write("{}\n")
        return 0

    result = evaluate_stop(payload)
    sys.stdout.write(json.dumps(result, ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
