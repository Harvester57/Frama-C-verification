"""Unit tests for tools/ledger/snapshot_surfaces.py --check and tools/ledger/verify_wave.py."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any

import pytest
import snapshot_surfaces
import verify_wave


def _write_files(root: Path, files: dict[str, bytes | str]) -> None:
    root.mkdir(parents=True, exist_ok=True)
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = content.encode() if isinstance(content, str) else content
        path.write_bytes(raw)


def _git_init_commit(repo: Path, files: dict[str, bytes | str], message: str = "init") -> None:
    _write_files(repo, files)
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "core.autocrlf", "false"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "commit.gpgsign", "false"], check=True)
    subprocess.run(["git", "-C", str(repo), "add", "-A"], check=True)
    subprocess.run(
        [
            "git",
            "-C",
            str(repo),
            "-c",
            "user.name=test",
            "-c",
            "user.email=test@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "--no-gpg-sign",
            "-qm",
            message,
        ],
        check=True,
    )


def _make_fork_and_repo(tmp_path: Path, *, init_git: bool = True) -> tuple[Path, Path, str]:
    """Create a minimal consistent synthetic fork + verification repo pair and return (fork, repo, digest)."""
    fork = tmp_path / "frama-c-verified"
    repo = tmp_path / "Frama-C-Verification"

    core_bytes = b"let api_f x = x\n"
    patched_bytes = b"let caller x = Demo_core_rocq.api_f x\n"
    core_sha = hashlib.sha256(core_bytes).hexdigest()

    manifest = {
        "schema_version": 1,
        "files": [{"path": "src/demo_core_rocq.ml", "kind": "extracted_core", "sha256": core_sha}],
        "patched_upstream_files": {"layer1": ["src/patched.ml"]},
    }
    fork_files: dict[str, bytes | str] = {
        "README.md": "# Verified Fork\n\nClean description with no extra figures.\n",
        "src/demo_core_rocq.ml": core_bytes,
        "src/patched.ml": patched_bytes,
        "verified/VERIFIED_MANIFEST.json": json.dumps(manifest, indent=2) + "\n",
    }
    if init_git:
        _git_init_commit(fork, fork_files)
    else:
        _write_files(fork, fork_files)
    digest = verify_wave.compute_manifest_digest(fork)

    wiring_audit = {
        "schema": 1,
        "manifest_digest": digest,
        "totals": {
            "flagged_sites": 0,
            "flagged_sites_by_rule": {"constant_arguments": 0, "result_ignored": 0},
            "functions_with_a_flagged_site": 0,
        },
        "sites": [],
        "functions": [],
    }
    live_coverage = {
        "schema": 1,
        "manifest_digest": digest,
        "second_run": {
            "functions_compared": 42,
            "call_counts_differing": 1,
            "taken_on": "2026-12-22",
        },
        "compared_with_the_uninstrumented_build": {
            "upstream_suites_identical": True,
        },
    }
    summary = {
        "liveness": {
            "measured": True,
            "manifest_digest": digest,
            "stages_stale": [],
        }
    }
    repo_files: dict[str, bytes | str] = {
        "ledger/wiring_audit.json": json.dumps(wiring_audit, indent=1) + "\n",
        "ledger/live_coverage.json": json.dumps(live_coverage, indent=1) + "\n",
        "ledger/summary.json": json.dumps(summary, indent=1) + "\n",
    }
    if init_git:
        fork_snap = snapshot_surfaces.fork_readme(fork)
        external_surfaces = {
            "taken_on": "2026-12-01",
            "note": "Read once on the day stated.",
            "fork_readme": fork_snap,
            "github_issues": {"issues": 1, "rows": []},
        }
        repo_files["ledger/snapshots/external_surfaces.json"] = json.dumps(external_surfaces, indent=1) + "\n"
        _git_init_commit(repo, repo_files)
    else:
        _write_files(repo, repo_files)
    return fork, repo, digest


# --------------------------------------------------------------------------- snapshot_surfaces.py --check


@pytest.mark.unit
def test_snapshot_surfaces_check_passes_when_fresh(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    snap_path = repo / snapshot_surfaces.OUTPUT
    before = snap_path.read_bytes()

    rc = snapshot_surfaces.main(["--check", "--offline", "--fork", str(fork), "--repo-root", str(repo)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "current" in out
    assert "fork_readme" in out
    assert snap_path.read_bytes() == before


@pytest.mark.unit
def test_snapshot_surfaces_check_fails_with_diff_when_stale_without_rewriting(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    snap_path = repo / snapshot_surfaces.OUTPUT
    before = snap_path.read_bytes()

    # Edit the fork README so sha256, lines, and uncommitted_changes drift.
    (fork / "README.md").write_bytes(b"# Verified Fork\n\nExtra line with 99 claims.\n")

    rc = snapshot_surfaces.main(["--check", "--offline", "--fork", str(fork), "--repo-root", str(repo)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "fork_readme.sha256" in out
    assert "--- committed" in out
    assert "+++ fresh" in out
    # Must NOT rewrite external_surfaces.json in --check mode.
    assert snap_path.read_bytes() == before


@pytest.mark.unit
def test_snapshot_surfaces_check_fails_when_snapshot_missing(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    (repo / snapshot_surfaces.OUTPUT).unlink()

    rc = snapshot_surfaces.main(["--check", "--offline", "--fork", str(fork), "--repo-root", str(repo)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "missing snapshot" in out


@pytest.mark.unit
def test_snapshot_surfaces_check_fails_on_gh_error_unless_offline(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)

    def _no_gh(_raw: Path | None) -> dict[str, Any]:
        raise FileNotFoundError("gh not installed")

    monkeypatch.setattr(snapshot_surfaces, "github_issues", _no_gh)
    rc = snapshot_surfaces.main(["--check", "--fork", str(fork), "--repo-root", str(repo)])
    captured = capsys.readouterr()
    assert rc == 2
    assert "gh not installed" in captured.err

    def _gh_failed(_raw: Path | None) -> dict[str, Any]:
        raise subprocess.CalledProcessError(1, ["gh", "issue", "list"])

    monkeypatch.setattr(snapshot_surfaces, "github_issues", _gh_failed)
    rc_err = snapshot_surfaces.main(["--check", "--fork", str(fork), "--repo-root", str(repo)])
    captured_err = capsys.readouterr()
    assert rc_err == 2
    assert "snapshot_surfaces --check error" in captured_err.err

    rc_offline = snapshot_surfaces.main(["--check", "--offline", "--fork", str(fork), "--repo-root", str(repo)])
    captured_offline = capsys.readouterr()
    assert rc_offline == 0
    assert "github_issues: skipped (--offline)" in captured_offline.out


@pytest.mark.unit
def test_snapshot_surfaces_check_detects_upstream_packages_drift(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    pkg = tmp_path / "frama-c"
    _git_init_commit(pkg, {"docs/upstream/frama-c/01_bug.md": "# Bug 1\n\nDetails.\n"})

    snap_path = repo / snapshot_surfaces.OUTPUT
    snap = json.loads(snap_path.read_text(encoding="utf-8"))
    snap["upstream_packages"] = snapshot_surfaces.upstream_packages(pkg)
    snap_path.write_bytes((json.dumps(snap, indent=1) + "\n").encode("utf-8"))

    assert (
        snapshot_surfaces.main(
            ["--check", "--offline", "--fork", str(fork), "--packages", str(pkg), "--repo-root", str(repo)]
        )
        == 0
    )

    (pkg / "docs/upstream/frama-c/01_bug.md").write_bytes(b"# Bug 1\n\nModified 100% details.\n")
    rc = snapshot_surfaces.main(
        ["--check", "--offline", "--fork", str(fork), "--packages", str(pkg), "--repo-root", str(repo)]
    )
    out = capsys.readouterr().out
    assert rc == 1
    assert "upstream_packages" in out


# --------------------------------------------------------------------------- Gate 2: Digest & determinism


@pytest.mark.unit
def test_gate2_passes_on_matching_digests_and_valid_second_run(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    assert len(results) == 3
    assert all(r.status == "PASS" for r in results), results


@pytest.mark.unit
def test_gate2_fails_when_second_run_is_null(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    cov_path = repo / "ledger/live_coverage.json"
    cov = json.loads(cov_path.read_text(encoding="utf-8"))
    cov["second_run"] = None
    cov_path.write_bytes((json.dumps(cov, indent=1) + "\n").encode())

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["live_coverage second_run determinism"].status == "FAIL"
    assert "null" in by_name["live_coverage second_run determinism"].detail


@pytest.mark.unit
@pytest.mark.parametrize("bad_count", [0, -5, False, None, "42"])
def test_gate2_fails_when_functions_compared_not_positive_int(tmp_path: Path, bad_count: Any) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    cov_path = repo / "ledger/live_coverage.json"
    cov = json.loads(cov_path.read_text(encoding="utf-8"))
    cov["second_run"]["functions_compared"] = bad_count
    cov_path.write_bytes((json.dumps(cov, indent=1) + "\n").encode())

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["live_coverage second_run determinism"].status == "FAIL"
    assert "functions_compared" in by_name["live_coverage second_run determinism"].detail


@pytest.mark.unit
def test_gate2_fails_when_second_run_disagrees_on_process_kinds(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    cov_path = repo / "ledger/live_coverage.json"
    cov = json.loads(cov_path.read_text(encoding="utf-8"))
    cov["second_run"]["called_by_other_kinds_of_process"] = ["src/demo.api_f"]
    cov_path.write_bytes((json.dumps(cov, indent=1) + "\n").encode())

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["live_coverage second_run determinism"].status == "FAIL"
    assert "called_by_other_kinds_of_process" in by_name["live_coverage second_run determinism"].detail


@pytest.mark.unit
@pytest.mark.parametrize("target", ["wiring_audit", "live_coverage", "fork_file"])
def test_gate2_fails_when_manifest_digest_mismatches(tmp_path: Path, target: str) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    if target == "wiring_audit":
        p = repo / "ledger/wiring_audit.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        data["manifest_digest"] = "0" * 64
        p.write_bytes((json.dumps(data, indent=1) + "\n").encode())
    elif target == "live_coverage":
        p = repo / "ledger/live_coverage.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        data["manifest_digest"] = "f" * 64
        p.write_bytes((json.dumps(data, indent=1) + "\n").encode())
    else:
        (fork / "src/patched.ml").write_bytes(b"let caller x = x + 1\n")

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["manifest_digest consistency"].status == "FAIL"
    assert "mismatch" in by_name["manifest_digest consistency"].detail


@pytest.mark.unit
def test_gate2_fails_when_stages_stale_non_empty(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    summary_path = repo / "ledger/summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    summary["liveness"]["stages_stale"] = ["ival-verified"]
    summary_path.write_bytes((json.dumps(summary, indent=1) + "\n").encode())

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["stages_stale == []"].status == "FAIL"
    assert "ival-verified" in by_name["stages_stale == []"].detail


@pytest.mark.unit
def test_gate2_fails_when_summary_json_missing(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    (repo / "ledger/summary.json").unlink()

    results = verify_wave.run_gate_2_digest_and_determinism(fork, repo)
    by_name = {r.name: r for r in results}
    assert by_name["manifest_digest consistency"].status == "FAIL"
    assert "summary.json" in by_name["manifest_digest consistency"].detail
    assert by_name["stages_stale == []"].status == "FAIL"
    assert "summary.json" in by_name["stages_stale == []"].detail


# --------------------------------------------------------------------------- Gate 4: Hygiene


@pytest.mark.unit
def test_gate4_passes_on_clean_repos(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    results = verify_wave.run_gate_4_hygiene(fork, repo, "HEAD")
    assert len(results) == 4
    assert all(r.status == "PASS" for r in results), results


@pytest.mark.unit
@pytest.mark.parametrize("mode", ["totals", "sites_list", "by_rule", "functions_count"])
def test_gate4_fails_when_flagged_sites_positive(tmp_path: Path, mode: str) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    wa_path = repo / "ledger/wiring_audit.json"
    wa = json.loads(wa_path.read_text(encoding="utf-8"))
    if mode == "totals":
        wa["totals"]["flagged_sites"] = 2
        wa["totals"]["flagged_sites_by_rule"]["constant_arguments"] = 2
    elif mode == "sites_list":
        wa["sites"] = [{"file": "src/a.ml", "line": 10, "rule": "result_ignored"}]
    elif mode == "by_rule":
        wa["totals"]["flagged_sites_by_rule"]["result_ignored"] = 1
    else:
        wa["totals"]["functions_with_a_flagged_site"] = 1
    wa_path.write_bytes((json.dumps(wa, indent=1) + "\n").encode("utf-8"))

    results = verify_wave.run_gate_4_hygiene(fork, repo, "HEAD")
    by_name = {r.name: r for r in results}
    assert by_name["zero flagged_sites in wiring_audit.json"].status == "FAIL"
    assert "flagged_sites=" in by_name["zero flagged_sites in wiring_audit.json"].detail


@pytest.mark.unit
@pytest.mark.parametrize("where", ["repo", "fork"])
def test_gate4_fails_on_crlf_in_changed_file(tmp_path: Path, where: str) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    target_dir = repo if where == "repo" else fork
    (target_dir / "new_file.py").write_bytes(b"print('hi')\r\n")

    results = verify_wave.run_gate_4_hygiene(fork, repo, "HEAD")
    by_name = {r.name: r for r in results}
    assert by_name["zero CRLF in changed files"].status == "FAIL"
    assert "new_file.py" in by_name["zero CRLF in changed files"].detail


@pytest.mark.unit
@pytest.mark.parametrize("where,codepoint", [("repo", "\U0001f680"), ("fork", "\u2705")])
def test_gate4_fails_on_emoji_in_changed_file(tmp_path: Path, where: str, codepoint: str) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    target_dir = repo if where == "repo" else fork
    (target_dir / "notes.md").write_bytes(f"Status: {codepoint} ok\n".encode())

    results = verify_wave.run_gate_4_hygiene(fork, repo, "HEAD")
    by_name = {r.name: r for r in results}
    assert by_name["zero emojis in changed files"].status == "FAIL"
    assert "notes.md:1" in by_name["zero emojis in changed files"].detail
    assert f"U+{ord(codepoint):04X}" in by_name["zero emojis in changed files"].detail


@pytest.mark.unit
@pytest.mark.parametrize("where,ext", [("repo", ".lia.cache"), ("repo", ".nia.cache"), ("fork", ".nra.cache")])
def test_gate4_fails_on_rocq_solver_cache_file(tmp_path: Path, where: str, ext: str) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path)
    target_dir = repo if where == "repo" else fork
    (target_dir / f"proof{ext}").write_bytes(b"cache\n")

    results = verify_wave.run_gate_4_hygiene(fork, repo, "HEAD")
    by_name = {r.name: r for r in results}
    assert by_name["zero Rocq solver cache files"].status == "FAIL"
    assert f"proof{ext}" in by_name["zero Rocq solver cache files"].detail


# --------------------------------------------------------------------------- Gate 1, Gate 3, Gate 5, Gate 6 & CLI


@pytest.mark.unit
def test_gate1_fork_checks_pass_and_fail(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    scripts = fork / "verified" / "scripts"
    scripts.mkdir(parents=True, exist_ok=True)
    (scripts / "audit_manifest.py").write_bytes(b"print('AUDIT PASSED')\n")
    (scripts / "sync_from_verification.py").write_bytes(
        b"import sys\nassert '--check-patched-files' in sys.argv\nassert '--verification-repo' in sys.argv\nprint('OK')\n"
    )
    (scripts / "render_readme.py").write_bytes(b"import sys\nassert '--check' in sys.argv\nprint('README current')\n")

    ok_results = verify_wave.run_gate_1_fork(fork, repo)
    assert len(ok_results) == 3
    assert all(r.status == "PASS" for r in ok_results), ok_results

    (scripts / "render_readme.py").write_bytes(b"import sys\nprint('README stale')\nsys.exit(1)\n")
    fail_results = verify_wave.run_gate_1_fork(fork, repo)
    by_name = {r.name: r for r in fail_results}
    assert by_name["audit_manifest.py"].status == "PASS"
    assert by_name["render_readme.py --check"].status == "FAIL"


@pytest.mark.unit
def test_gate3_ledger_checks_and_required_non_tcb(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)
    tools_dir = repo / "tools" / "ledger"
    tools_dir.mkdir(parents=True, exist_ok=True)
    for script in ("check_extraction.py", "build_ledger.py", "render_docs.py", "ratchet.py", "snapshot_surfaces.py"):
        (tools_dir / script).write_bytes(b"print('ok')\n")

    # Without non_tcb.py -> FAIL (must never silently skip)
    res_missing = verify_wave.run_gate_3_ledger(fork, repo, "main")
    by_name = {r.name: r for r in res_missing}
    assert by_name["non_tcb.py --check"].status == "FAIL"
    assert not by_name["non_tcb.py --check"].passed
    assert not all(r.passed for r in res_missing)

    # With failing non_tcb.py -> FAIL
    (tools_dir / "non_tcb.py").write_bytes(
        b"import sys\nassert '--check' in sys.argv\nprint('non-tcb violation')\nsys.exit(1)\n"
    )
    res_fail = verify_wave.run_gate_3_ledger(fork, repo, "main")
    assert {r.name: r.status for r in res_fail}["non_tcb.py --check"] == "FAIL"

    # With stale snapshot_surfaces.py -> FAIL
    (tools_dir / "non_tcb.py").write_bytes(b"print('non-tcb ok')\n")
    (tools_dir / "snapshot_surfaces.py").write_bytes(b"import sys\nprint('stale')\nsys.exit(1)\n")
    res_stale = verify_wave.run_gate_3_ledger(fork, repo, "main")
    assert {r.name: r.status for r in res_stale}["snapshot_surfaces.py --check"] == "FAIL"
    assert {r.name: r.status for r in res_stale}["non_tcb.py --check"] == "PASS"


@pytest.mark.unit
def test_gate5_tests_passes_and_fails(tmp_path: Path) -> None:
    test_file = tmp_path / "test_sample.py"
    test_file.write_bytes(b"def test_ok():\n    assert 1 + 1 == 2\n")
    res_pass = verify_wave.run_gate_5_tests(tmp_path, str(test_file))
    assert len(res_pass) == 1 and res_pass[0].status == "PASS"

    test_file.write_bytes(b"def test_bad():\n    assert 1 == 2\n")
    res_fail = verify_wave.run_gate_5_tests(tmp_path, str(test_file))
    assert len(res_fail) == 1 and res_fail[0].status == "FAIL"


@pytest.mark.unit
def test_gate6_causal_skip_missing_pass_fail(tmp_path: Path) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)

    # Disabled -> SKIP
    skipped = verify_wave.run_gate_6_causal(fork, repo, "main", "img:local", enabled=False)
    assert len(skipped) == 1 and skipped[0].status == "SKIP"

    # Enabled, missing script -> FAIL
    missing = verify_wave.run_gate_6_causal(fork, repo, "main", "img:local", enabled=True)
    assert len(missing) == 1 and missing[0].status == "FAIL"

    # Enabled, passing stub verifying CLI flags
    causal = repo / "tools" / "ledger" / "causal_audit.py"
    causal.parent.mkdir(parents=True, exist_ok=True)
    causal.write_bytes(
        b"import sys\n"
        b"assert '--fork' in sys.argv\n"
        b"assert '--image' in sys.argv and 'img:local' in sys.argv\n"
        b"assert '--diff-against' in sys.argv and 'main' in sys.argv\n"
        b"print('causal ok')\n"
    )
    passed = verify_wave.run_gate_6_causal(fork, repo, "main", "img:local", enabled=True)
    assert len(passed) == 1 and passed[0].status == "PASS"

    # Enabled, failing stub -> FAIL
    causal.write_bytes(b"import sys\nprint('CAUSALLY_DEAD: Mod.op')\nsys.exit(1)\n")
    failed = verify_wave.run_gate_6_causal(fork, repo, "main", "img:local", enabled=True)
    assert len(failed) == 1 and failed[0].status == "FAIL"


@pytest.mark.unit
def test_main_summary_table_and_exit_codes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    fork, repo, _ = _make_fork_and_repo(tmp_path, init_git=False)

    monkeypatch.setattr(
        verify_wave,
        "run_all_gates",
        lambda *_args, **_kwargs: [
            verify_wave.CheckResult("Gate 1", "audit", "PASS", "ok"),
            verify_wave.CheckResult("Gate 6", "causal_audit.py", "SKIP", "disabled"),
        ],
    )
    rc_ok = verify_wave.main(["--fork", str(fork), "--repo-root", str(repo)])
    out_ok = capsys.readouterr().out
    assert rc_ok == 0
    assert "OVERALL: PASS (1 passed, 0 failed, 1 skipped)" in out_ok
    assert verify_wave.EMOJI_RE.search(out_ok) is None

    monkeypatch.setattr(
        verify_wave,
        "run_all_gates",
        lambda *_args, **_kwargs: [
            verify_wave.CheckResult("Gate 1", "audit", "PASS", "ok"),
            verify_wave.CheckResult("Gate 2", "second_run", "FAIL", "second_run is null", output="detail line"),
        ],
    )
    rc_fail = verify_wave.main(["--fork", str(fork), "--repo-root", str(repo)])
    out_fail = capsys.readouterr().out
    assert rc_fail == 1
    assert "OVERALL: FAIL (1 passed, 1 failed, 0 skipped)" in out_fail
    assert "--- Failure Details ---" in out_fail
    assert "detail line" in out_fail
