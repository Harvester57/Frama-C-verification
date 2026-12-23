#!/usr/bin/env python3
"""Unified pre-merge verification gate for Frama-C-Verification + verified fork waves.

    python tools/ledger/verify_wave.py --fork ../frama-c-verified [--base-ref main]
    python tools/ledger/verify_wave.py --fork ../frama-c-verified --causal-check --image framac-dropin-src:local

Runs all six wave gates, collects pass/fail/skip results, prints a structured summary table,
and exits 0 iff every executed gate passes (non-zero otherwise):

  Gate 1 - Fork checks:
    audit_manifest.py, sync_from_verification.py --check-patched-files, render_readme.py --check
  Gate 2 - Digest & determinism checks:
    manifest_digest consistency across fork manifest, wiring_audit.json, live_coverage.json,
    and summary.json; stages_stale == []; live_coverage.json second_run non-null with
    functions_compared > 0 and deterministic classification agreement
  Gate 3 - Ledger checks:
    check_extraction.py, build_ledger.py --check, render_docs.py --check,
    ratchet.py --check --base-ref <base_ref>, snapshot_surfaces.py --check --offline --fork <fork>,
    and non_tcb.py --check
  Gate 4 - Hygiene checks:
    zero CRLF in changed text files across both repos, zero emojis in changed text files across
    both repos, zero .lia.cache/.nia.cache/.nra.cache files in both repos, and zero
    flagged_sites in ledger/wiring_audit.json
  Gate 5 - Test suite:
    pytest -q tools/ledger/tests/
  Gate 6 - Optional causal liveness check (--causal-check):
    causal_audit.py --fork <fork> --image <image> --diff-against <base_ref>
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import ledgerlib
import wiring

MANIFEST_REL = Path("verified") / "VERIFIED_MANIFEST.json"
WIRING_REL = Path("ledger") / "wiring_audit.json"
WIRING_ALLOWLIST_REL = Path("ledger") / "wiring_allowlist.toml"
COVERAGE_REL = Path("ledger") / "live_coverage.json"
SUMMARY_REL = Path("ledger") / "summary.json"
LIVENESS_REL = Path("ledger") / "liveness.json"

CACHE_GLOBS = ("*.lia.cache", "*.nia.cache", "*.nra.cache")

BINARY_EXTENSIONS = frozenset(
    {
        ".a",
        ".cma",
        ".cmi",
        ".cmo",
        ".cmt",
        ".cmti",
        ".cmx",
        ".cmxa",
        ".cmxs",
        ".dll",
        ".exe",
        ".gif",
        ".gz",
        ".ico",
        ".jpeg",
        ".jpg",
        ".o",
        ".obj",
        ".pdf",
        ".png",
        ".pyc",
        ".pyo",
        ".so",
        ".tar",
        ".vo",
        ".vok",
        ".vos",
        ".webp",
        ".whl",
        ".zip",
    }
)

# Unicode emoji ranges (astral pictographs/emoticons/symbols, BMP dingbats/misc symbols/emoji presentation).
EMOJI_RE = re.compile("[\U0001f000-\U0001faff\u2600-\u26ff\u2700-\u27bf\u23e9-\u23fa\ufe0f]")


@dataclass
class CheckResult:
    gate: str
    name: str
    status: str  # "PASS", "FAIL", "SKIP"
    detail: str
    output: str = ""

    @property
    def passed(self) -> bool:
        return self.status in ("PASS", "SKIP")


def _utf8_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONIOENCODING"] = "utf-8"
    return env


def _run_cmd(
    cmd: list[str],
    cwd: Path,
    *,
    gate: str,
    name: str,
    timeout: int | None = None,
) -> CheckResult:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_utf8_env(),
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return CheckResult(gate=gate, name=name, status="FAIL", detail=str(exc))

    combined = "\n".join(part for part in (proc.stdout.strip(), proc.stderr.strip()) if part)
    first_line = ""
    if combined:
        lines = [ln.strip() for ln in combined.splitlines() if ln.strip()]
        first_line = lines[-1] if proc.returncode == 0 else lines[0]
        if len(first_line) > 100:
            first_line = first_line[:97] + "..."
    if proc.returncode == 0:
        return CheckResult(
            gate=gate,
            name=name,
            status="PASS",
            detail=first_line or "ok",
            output=combined,
        )
    detail = f"exit {proc.returncode}" + (f": {first_line}" if first_line else "")
    return CheckResult(
        gate=gate,
        name=name,
        status="FAIL",
        detail=detail,
        output=combined,
    )


def _git_output(repo: Path, *args: str) -> tuple[int, bytes]:
    proc = subprocess.run(
        ["git", "-C", str(repo), "-c", "core.quotepath=off", *args],
        capture_output=True,
        check=False,
    )
    return proc.returncode, proc.stdout


def _git_ref_exists(repo: Path, ref: str) -> bool:
    rc, _ = _git_output(repo, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    return rc == 0


def compute_manifest_digest(fork: Path) -> str:
    """Compute the manifest digest identical to tools/ledger/wiring_audit.py and coverage_instrument.py."""
    manifest_path = fork / MANIFEST_REL
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    digest = hashlib.sha256()
    for entry in sorted(manifest["files"], key=lambda e: e["path"]):
        digest.update(f"{entry['path']}\0{entry['sha256']}\n".encode())
    for layer in sorted(manifest.get("patched_upstream_files", {})):
        for rel in sorted(manifest["patched_upstream_files"][layer]):
            content = (fork / rel).read_bytes().replace(b"\r\n", b"\n")
            digest.update(f"{layer}\0{rel}\0{hashlib.sha256(content).hexdigest()}\n".encode())
    return digest.hexdigest()


# --------------------------------------------------------------------------- Gate 1: Fork checks


def run_gate_1_fork(fork: Path, repo_root: Path) -> list[CheckResult]:
    gate = "Gate 1"
    if not fork.is_dir():
        return [
            CheckResult(gate, "audit_manifest.py", "FAIL", f"fork directory not found: {fork}"),
            CheckResult(
                gate, "sync_from_verification.py --check-patched-files", "FAIL", f"fork directory not found: {fork}"
            ),
            CheckResult(gate, "render_readme.py --check", "FAIL", f"fork directory not found: {fork}"),
        ]

    py = sys.executable
    return [
        _run_cmd(
            [py, "verified/scripts/audit_manifest.py"],
            cwd=fork,
            gate=gate,
            name="audit_manifest.py",
        ),
        _run_cmd(
            [
                py,
                "verified/scripts/sync_from_verification.py",
                "--check-patched-files",
                "--verification-repo",
                str(repo_root.resolve()),
            ],
            cwd=fork,
            gate=gate,
            name="sync_from_verification.py --check-patched-files",
        ),
        _run_cmd(
            [py, "verified/scripts/render_readme.py", "--check"],
            cwd=fork,
            gate=gate,
            name="render_readme.py --check",
        ),
    ]


# --------------------------------------------------------------------------- Gate 2: Digest & determinism


def _load_json_file(path: Path) -> tuple[dict[str, Any] | None, str | None]:
    if not path.is_file():
        return None, f"missing file: {path}"
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return None, f"failed to read {path}: {exc}"
    if not isinstance(data, dict):
        return None, f"{path} is not a JSON object"
    return data, None


def run_gate_2_digest_and_determinism(fork: Path, repo_root: Path) -> list[CheckResult]:
    gate = "Gate 2"
    results: list[CheckResult] = []

    manifest_path = fork / MANIFEST_REL
    wiring_data, wiring_err = _load_json_file(repo_root / WIRING_REL)
    coverage_data, coverage_err = _load_json_file(repo_root / COVERAGE_REL)
    summary_data, summary_err = _load_json_file(repo_root / SUMMARY_REL)

    # Check 2.1: manifest_digest consistency across fork manifest, wiring_audit, live_coverage (and summary)
    digest_errors: list[str] = []
    fork_digest = ""
    if not manifest_path.is_file():
        digest_errors.append(f"missing fork manifest: {manifest_path}")
    else:
        try:
            fork_digest = compute_manifest_digest(fork)
        except (OSError, KeyError, json.JSONDecodeError) as exc:
            digest_errors.append(f"failed to compute fork manifest_digest: {exc}")

    if wiring_err:
        digest_errors.append(wiring_err)
    if coverage_err:
        digest_errors.append(coverage_err)
    if summary_err:
        digest_errors.append(summary_err)

    wiring_digest = (wiring_data or {}).get("manifest_digest")
    coverage_digest = (coverage_data or {}).get("manifest_digest")
    if wiring_data is not None and (not isinstance(wiring_digest, str) or not wiring_digest.strip()):
        digest_errors.append("ledger/wiring_audit.json missing non-empty manifest_digest")
    if coverage_data is not None and (not isinstance(coverage_digest, str) or not coverage_digest.strip()):
        digest_errors.append("ledger/live_coverage.json missing non-empty manifest_digest")
    summary_digest: Any = None
    if summary_data is not None:
        summary_live = summary_data.get("liveness")
        if isinstance(summary_live, dict):
            summary_digest = summary_live.get("manifest_digest")
        if not isinstance(summary_digest, str) or not summary_digest.strip():
            digest_errors.append("ledger/summary.json missing non-empty liveness.manifest_digest")

    if not digest_errors:
        digests = {
            "VERIFIED_MANIFEST.json": fork_digest,
            "ledger/wiring_audit.json": str(wiring_digest),
            "ledger/live_coverage.json": str(coverage_digest),
            "ledger/summary.json": str(summary_digest),
        }
        unique = set(digests.values())
        if len(unique) != 1:
            mismatch = "; ".join(f"{k}={v[:12]}" for k, v in digests.items())
            results.append(
                CheckResult(
                    gate,
                    "manifest_digest consistency",
                    "FAIL",
                    f"manifest_digest mismatch ({mismatch})",
                    output="\n".join(f"{k}: {v}" for k, v in digests.items()),
                )
            )
        else:
            results.append(
                CheckResult(
                    gate,
                    "manifest_digest consistency",
                    "PASS",
                    f"all match {fork_digest[:12]}",
                )
            )
    else:
        results.append(
            CheckResult(
                gate,
                "manifest_digest consistency",
                "FAIL",
                digest_errors[0],
                output="\n".join(digest_errors),
            )
        )

    # Check 2.2: stages_stale == [] wherever present
    stale_errors: list[str] = []
    checked_sources: list[str] = []
    if summary_data is None:
        stale_errors.append(summary_err or "missing ledger/summary.json")
    else:
        checked_sources.append("ledger/summary.json")
        live_block = summary_data.get("liveness")
        if not isinstance(live_block, dict):
            stale_errors.append("ledger/summary.json missing liveness object")
        else:
            if not live_block.get("measured", False):
                stale_errors.append(
                    f"ledger/summary.json liveness.measured is not true ({live_block.get('why_not', 'unknown')})"
                )
            stages_stale = live_block.get("stages_stale")
            if stages_stale is None:
                stale_errors.append("ledger/summary.json liveness missing stages_stale")
            elif stages_stale != []:
                stale_errors.append(f"ledger/summary.json stages_stale non-empty: {stages_stale}")

    for label, payload in (
        ("ledger/wiring_audit.json", wiring_data),
        ("ledger/live_coverage.json", coverage_data),
    ):
        if payload is not None and "stages_stale" in payload:
            checked_sources.append(label)
            if payload["stages_stale"] != []:
                stale_errors.append(f"{label} stages_stale non-empty: {payload['stages_stale']}")

    liveness_path = repo_root / LIVENESS_REL
    if liveness_path.is_file():
        liveness_data, liveness_err = _load_json_file(liveness_path)
        if liveness_err:
            stale_errors.append(liveness_err)
        elif liveness_data is not None and "stages_stale" in liveness_data:
            checked_sources.append("ledger/liveness.json")
            if liveness_data["stages_stale"] != []:
                stale_errors.append(f"ledger/liveness.json stages_stale non-empty: {liveness_data['stages_stale']}")

    if stale_errors:
        results.append(
            CheckResult(
                gate,
                "stages_stale == []",
                "FAIL",
                stale_errors[0],
                output="\n".join(stale_errors),
            )
        )
    else:
        src_note = ", ".join(checked_sources) if checked_sources else "no stages_stale fields present"
        results.append(CheckResult(gate, "stages_stale == []", "PASS", f"empty ({src_note})"))

    # Check 2.3: live_coverage.json second_run determinism
    det_errors: list[str] = []
    if coverage_data is None:
        det_errors.append(coverage_err or "missing ledger/live_coverage.json")
    else:
        second_run = coverage_data.get("second_run")
        if second_run is None:
            det_errors.append("ledger/live_coverage.json second_run is null (second determinism run required)")
        elif not isinstance(second_run, dict):
            det_errors.append(
                f"ledger/live_coverage.json second_run must be an object, got {type(second_run).__name__}"
            )
        else:
            fn_compared = second_run.get("functions_compared")
            if not isinstance(fn_compared, int) or isinstance(fn_compared, bool) or fn_compared <= 0:
                det_errors.append(
                    f"ledger/live_coverage.json second_run.functions_compared must be > 0, got {fn_compared!r}"
                )
            other_kinds = second_run.get("called_by_other_kinds_of_process")
            if other_kinds:
                det_errors.append(
                    f"second_run.called_by_other_kinds_of_process non-empty ({len(other_kinds)} functions)"
                )
            one_input = second_run.get("one_input_marks_differing")
            if one_input:
                det_errors.append(f"second_run.one_input_marks_differing non-empty ({len(one_input)} functions)")
            if "taken_on" in second_run and not str(second_run["taken_on"]).strip():
                det_errors.append("second_run.taken_on is empty")

        compared = coverage_data.get("compared_with_the_uninstrumented_build")
        if isinstance(compared, dict) and "upstream_suites_identical" in compared:
            if compared["upstream_suites_identical"] is not True:
                det_errors.append(
                    "live_coverage.json compared_with_the_uninstrumented_build.upstream_suites_identical is not true"
                )

    if det_errors:
        results.append(
            CheckResult(
                gate,
                "live_coverage second_run determinism",
                "FAIL",
                det_errors[0],
                output="\n".join(det_errors),
            )
        )
    else:
        sr = (coverage_data or {})["second_run"]
        results.append(
            CheckResult(
                gate,
                "live_coverage second_run determinism",
                "PASS",
                f"functions_compared={sr['functions_compared']}, taken_on={sr.get('taken_on', 'n/a')}",
            )
        )

    return results


# --------------------------------------------------------------------------- Gate 3: Ledger checks


def run_gate_3_ledger(fork: Path, repo_root: Path, base_ref: str) -> list[CheckResult]:
    gate = "Gate 3"
    py = sys.executable
    tools_dir = repo_root / "tools" / "ledger"
    results = [
        _run_cmd([py, str(tools_dir / "check_extraction.py")], cwd=repo_root, gate=gate, name="check_extraction.py"),
        _run_cmd(
            [py, str(tools_dir / "build_ledger.py"), "--check"],
            cwd=repo_root,
            gate=gate,
            name="build_ledger.py --check",
        ),
        _run_cmd(
            [py, str(tools_dir / "render_docs.py"), "--check"], cwd=repo_root, gate=gate, name="render_docs.py --check"
        ),
        _run_cmd(
            [py, str(tools_dir / "ratchet.py"), "--check", "--base-ref", base_ref],
            cwd=repo_root,
            gate=gate,
            name=f"ratchet.py --check --base-ref {base_ref}",
        ),
        _run_cmd(
            [
                py,
                str(tools_dir / "snapshot_surfaces.py"),
                "--check",
                "--offline",
                "--fork",
                str(fork.resolve()),
                "--repo-root",
                str(repo_root.resolve()),
            ],
            cwd=repo_root,
            gate=gate,
            name="snapshot_surfaces.py --check",
        ),
    ]
    non_tcb = tools_dir / "non_tcb.py"
    if non_tcb.is_file():
        results.append(
            _run_cmd(
                [py, str(non_tcb), "--check", "--repo-root", str(repo_root.resolve())],
                cwd=repo_root,
                gate=gate,
                name="non_tcb.py --check",
            )
        )
    else:
        results.append(
            CheckResult(
                gate,
                "non_tcb.py --check",
                "FAIL",
                "missing required gate script: tools/ledger/non_tcb.py",
            )
        )
    return results


# --------------------------------------------------------------------------- Gate 4: Hygiene checks


def _changed_files(repo: Path, base_ref: str | None) -> list[Path]:
    """Files changed relative to base_ref plus staged, unstaged, and untracked non-ignored files."""
    if not repo.is_dir():
        return []
    rel_paths: set[str] = set()
    commands: list[tuple[str, ...]] = [
        ("diff", "--name-only", "-z"),
        ("diff", "--cached", "--name-only", "-z"),
        ("ls-files", "--others", "--exclude-standard", "-z"),
    ]
    if base_ref and _git_ref_exists(repo, base_ref):
        commands.insert(0, ("diff", "--name-only", "-z", base_ref))

    for args in commands:
        rc, out = _git_output(repo, *args)
        if rc == 0 and out:
            for item in out.decode("utf-8", errors="replace").split("\0"):
                if item:
                    rel_paths.add(item)

    return sorted((repo / rel for rel in rel_paths if (repo / rel).is_file()), key=lambda p: p.as_posix())


def _is_binary(path: Path, data: bytes) -> bool:
    if path.suffix.lower() in BINARY_EXTENSIONS:
        return True
    return b"\x00" in data[:8192]


def _find_cache_files(repo: Path) -> list[str]:
    if not repo.is_dir():
        return []
    rc, out = _git_output(repo, "ls-files", "-z", "--cached", "--others", "--", *CACHE_GLOBS)
    if rc == 0:
        found = [p for p in out.decode("utf-8", errors="replace").split("\0") if p and (repo / p).exists()]
        return sorted(set(found))
    # Fallback for non-git directories
    found_walk: list[str] = []
    for pattern in CACHE_GLOBS:
        for match in repo.rglob(pattern):
            if ".git" not in match.parts and "_build" not in match.parts:
                found_walk.append(match.relative_to(repo).as_posix())
    return sorted(set(found_walk))


def _resolve_fork_base_ref(fork: Path) -> str | None:
    for candidate in ("origin/verified-main", "verified-main"):
        if _git_ref_exists(fork, candidate):
            return candidate
    return None


def _count_flagged_sites(wiring_data: dict[str, Any]) -> tuple[int, dict[str, int]]:
    totals = wiring_data.get("totals")
    totals_flagged = int(totals.get("flagged_sites", 0)) if isinstance(totals, dict) else 0
    sites_list = wiring_data.get("sites")
    sites_count = len(sites_list) if isinstance(sites_list, list) else 0
    by_rule_raw = totals.get("flagged_sites_by_rule", {}) if isinstance(totals, dict) else {}
    nonzero_rules = (
        {str(k): int(v) for k, v in sorted(by_rule_raw.items()) if isinstance(v, int) and v > 0}
        if isinstance(by_rule_raw, dict)
        else {}
    )
    by_rule_sum = sum(nonzero_rules.values())
    funcs_flagged = int(totals.get("functions_with_a_flagged_site", 0)) if isinstance(totals, dict) else 0
    total_flagged = max(totals_flagged, sites_count, by_rule_sum, funcs_flagged)
    return total_flagged, nonzero_rules


def run_gate_4_hygiene(fork: Path, repo_root: Path, base_ref: str) -> list[CheckResult]:
    gate = "Gate 4"
    results: list[CheckResult] = []

    fork_base = _resolve_fork_base_ref(fork) if fork.is_dir() else None
    repo_changed = _changed_files(repo_root, base_ref)
    fork_changed = _changed_files(fork, fork_base)

    crlf_hits: list[str] = []
    emoji_hits: list[str] = []
    scanned_count = 0

    for label, root, paths in (
        ("verification", repo_root, repo_changed),
        ("fork", fork, fork_changed),
    ):
        for path in paths:
            try:
                data = path.read_bytes()
            except OSError:
                continue
            if _is_binary(path, data):
                continue
            scanned_count += 1
            rel = path.relative_to(root).as_posix()
            if b"\r" in data:
                crlf_hits.append(f"{label}:{rel}")
            text = data.decode("utf-8", errors="replace")
            for lineno, line in enumerate(text.splitlines(), start=1):
                match = EMOJI_RE.search(line)
                if match:
                    code = f"U+{ord(match.group(0)):04X}"
                    emoji_hits.append(f"{label}:{rel}:{lineno} ({code})")
                    break

    # Check 4.1: zero CRLF
    if crlf_hits:
        results.append(
            CheckResult(
                gate,
                "zero CRLF in changed files",
                "FAIL",
                f"{len(crlf_hits)} file(s) contain CR/CRLF: {crlf_hits[0]}",
                output="\n".join(crlf_hits),
            )
        )
    else:
        results.append(
            CheckResult(
                gate,
                "zero CRLF in changed files",
                "PASS",
                f"0 violations across {scanned_count} changed text file(s)",
            )
        )

    # Check 4.2: zero emojis
    if emoji_hits:
        results.append(
            CheckResult(
                gate,
                "zero emojis in changed files",
                "FAIL",
                f"{len(emoji_hits)} file(s) contain emoji: {emoji_hits[0]}",
                output="\n".join(emoji_hits),
            )
        )
    else:
        results.append(
            CheckResult(
                gate,
                "zero emojis in changed files",
                "PASS",
                f"0 violations across {scanned_count} changed text file(s)",
            )
        )

    # Check 4.3: zero .lia/.nia/.nra cache files
    cache_hits = [f"verification:{p}" for p in _find_cache_files(repo_root)] + [
        f"fork:{p}" for p in _find_cache_files(fork)
    ]
    if cache_hits:
        results.append(
            CheckResult(
                gate,
                "zero Rocq solver cache files",
                "FAIL",
                f"{len(cache_hits)} cache file(s) found: {cache_hits[0]}",
                output="\n".join(cache_hits),
            )
        )
    else:
        results.append(CheckResult(gate, "zero Rocq solver cache files", "PASS", "0 .lia/.nia/.nra.cache files"))

    # Check 4.4: zero flagged_sites in ledger/wiring_audit.json
    wiring_data, wiring_err = _load_json_file(repo_root / WIRING_REL)
    if wiring_err or wiring_data is None:
        results.append(
            CheckResult(
                gate,
                "zero flagged_sites in wiring_audit.json",
                "FAIL",
                wiring_err or "missing ledger/wiring_audit.json",
            )
        )
    else:
        total_flagged, nonzero_rules = _count_flagged_sites(wiring_data)
        if total_flagged > 0:
            breakdown = ", ".join(f"{k}={v}" for k, v in nonzero_rules.items()) or "unattributed"
            results.append(
                CheckResult(
                    gate,
                    "zero flagged_sites in wiring_audit.json",
                    "FAIL",
                    f"flagged_sites={total_flagged} ({breakdown})",
                    output=f"flagged_sites={total_flagged}\nrules={json.dumps(nonzero_rules, sort_keys=True)}",
                )
            )
        else:
            results.append(CheckResult(gate, "zero flagged_sites in wiring_audit.json", "PASS", "flagged_sites=0"))

    # Check 4.5: wiring_allowlist.toml strict schema & CAUSAL enforcement
    allowlist_path = repo_root / WIRING_ALLOWLIST_REL
    if allowlist_path.is_file():
        entries, allow_errs = wiring.validate_allowlist(allowlist_path)
        if allow_errs:
            results.append(
                CheckResult(
                    gate,
                    "wiring_allowlist.toml valid",
                    "FAIL",
                    allow_errs[0],
                    output="\n".join(allow_errs),
                )
            )
        else:
            results.append(
                CheckResult(
                    gate,
                    "wiring_allowlist.toml valid",
                    "PASS",
                    f"{len(entries)} reviewed CAUSAL entry/entries",
                )
            )

    return results


# --------------------------------------------------------------------------- Gate 5: Test suite


def run_gate_5_tests(repo_root: Path, test_target: str = "tools/ledger/tests/") -> list[CheckResult]:
    gate = "Gate 5"
    return [
        _run_cmd(
            [sys.executable, "-m", "pytest", "-q", test_target],
            cwd=repo_root,
            gate=gate,
            name=f"pytest -q {test_target}",
        )
    ]


# --------------------------------------------------------------------------- Gate 6: Optional causal check


def run_gate_6_causal(
    fork: Path,
    repo_root: Path,
    base_ref: str,
    image: str,
    enabled: bool,
) -> list[CheckResult]:
    gate = "Gate 6"
    name = "causal_audit.py"
    if not enabled:
        return [CheckResult(gate, name, "SKIP", "not requested (pass --causal-check to enable)")]
    script = repo_root / "tools" / "ledger" / "causal_audit.py"
    if not script.is_file():
        return [CheckResult(gate, name, "FAIL", f"missing script: {script}")]
    return [
        _run_cmd(
            [
                sys.executable,
                str(script),
                "--fork",
                str(fork.resolve()),
                "--image",
                image,
                "--diff-against",
                base_ref,
            ],
            cwd=repo_root,
            gate=gate,
            name=name,
        )
    ]


# --------------------------------------------------------------------------- Reporting & CLI


def format_summary_table(results: list[CheckResult]) -> str:
    headers = ("Gate", "Check", "Status", "Detail")
    rows = [(r.gate, r.name, r.status, r.detail) for r in results]
    widths = [max(len(headers[i]), *(len(row[i]) for row in rows)) if rows else len(headers[i]) for i in range(4)]
    # Keep detail column readable without excessive padding.
    widths[3] = min(widths[3], 90)
    lines = [
        f"{headers[0]:<{widths[0]}}  {headers[1]:<{widths[1]}}  {headers[2]:<{widths[2]}}  {headers[3]}",
        f"{'-' * widths[0]}  {'-' * widths[1]}  {'-' * widths[2]}  {'-' * widths[3]}",
    ]
    for gate, name, status, detail in rows:
        lines.append(f"{gate:<{widths[0]}}  {name:<{widths[1]}}  {status:<{widths[2]}}  {detail}")

    passed = sum(1 for r in results if r.status == "PASS")
    failed = sum(1 for r in results if r.status == "FAIL")
    skipped = sum(1 for r in results if r.status == "SKIP")
    verdict = "PASS" if failed == 0 else "FAIL"
    lines.append("")
    lines.append(f"OVERALL: {verdict} ({passed} passed, {failed} failed, {skipped} skipped)")
    return "\n".join(lines)


def run_all_gates(
    fork: Path,
    repo_root: Path,
    *,
    base_ref: str = "main",
    causal_check: bool = False,
    image: str = "framac-dropin-src:local",
) -> list[CheckResult]:
    results: list[CheckResult] = []
    results.extend(run_gate_1_fork(fork, repo_root))
    results.extend(run_gate_2_digest_and_determinism(fork, repo_root))
    results.extend(run_gate_3_ledger(fork, repo_root, base_ref))
    results.extend(run_gate_4_hygiene(fork, repo_root, base_ref))
    results.extend(run_gate_5_tests(repo_root))
    results.extend(run_gate_6_causal(fork, repo_root, base_ref, image, causal_check))
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run all pre-merge wave verification gates.")
    parser.add_argument("--fork", type=Path, required=True, help="Path to verified Frama-C fork checkout.")
    parser.add_argument("--base-ref", default="main", help="Git base ref for ratchet, diff hygiene, and causal check.")
    parser.add_argument(
        "--causal-check",
        action="store_true",
        help="Also run Gate 6 (causal_audit.py) on newly promoted Class A operations.",
    )
    parser.add_argument(
        "--image",
        default="framac-dropin-src:local",
        help="Docker image for Gate 6 causal_audit.py (default: framac-dropin-src:local).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=ledgerlib.REPO_ROOT,
        help="Path to Frama-C-Verification checkout (default: current repository root).",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    fork = args.fork.resolve()

    results = run_all_gates(
        fork,
        repo_root,
        base_ref=args.base_ref,
        causal_check=args.causal_check,
        image=args.image,
    )
    print(format_summary_table(results))

    failures = [r for r in results if r.status == "FAIL"]
    if failures:
        print("\n--- Failure Details ---")
        for fail in failures:
            print(f"\n[{fail.gate}] {fail.name}: {fail.detail}")
            if fail.output:
                tail = "\n".join(fail.output.splitlines()[-40:])
                print(tail)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
