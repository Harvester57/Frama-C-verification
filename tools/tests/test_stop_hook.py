"""Unit tests for .agents/hooks/stop_check.py."""

from __future__ import annotations

import importlib.util
import subprocess
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
HOOK_PATH = REPO_ROOT / ".agents" / "hooks" / "stop_check.py"


def _load_hook() -> Any:
    spec = importlib.util.spec_from_file_location("fc_verif_stop_check", HOOK_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _init_temp_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.email", "test@example.com"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.name", "Test"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "commit.gpgsign", "false"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "core.autocrlf", "false"], check=True)
    (repo / "clean.txt").write_bytes(b"ok\n")
    subprocess.run(["git", "-C", str(repo), "add", "clean.txt"], check=True)
    subprocess.run(["git", "-C", str(repo), "commit", "-q", "-m", "init"], check=True)
    return repo


def test_stop_hook_passes_on_clean_tree(tmp_path: Path) -> None:
    mod = _load_hook()
    repo = _init_temp_repo(tmp_path)
    art = tmp_path / "art"
    res = mod.evaluate_stop(
        {
            "conversationId": "c1",
            "terminationReason": "NO_TOOL_CALL",
            "continuationActive": False,
            "artifactDirectoryPath": str(art),
        },
        repo_root=repo,
    )
    assert res == {}


def test_stop_hook_catches_crlf_and_admitted_and_caps_retries(tmp_path: Path) -> None:
    mod = _load_hook()
    repo = _init_temp_repo(tmp_path)
    art = tmp_path / "art"
    bad_v = repo / "Proof.v"
    bad_v.write_bytes(b"Lemma foo : True.\r\nAdmitted.\r\n")

    for attempt in range(1, 4):
        res = mod.evaluate_stop(
            {
                "conversationId": "c2",
                "terminationReason": "NO_TOOL_CALL",
                "continuationActive": attempt > 1,
                "artifactDirectoryPath": str(art),
            },
            repo_root=repo,
        )
        assert res["decision"] == "continue"
        assert f"attempt {attempt}/3" in res["reason"]
        assert "CRLF" in res["reason"]
        assert "Admitted" in res["reason"]

    # 4th attempt hits MAX_RETRIES cap and allows stop so the agent cannot loop forever.
    capped = mod.evaluate_stop(
        {
            "conversationId": "c2",
            "terminationReason": "NO_TOOL_CALL",
            "continuationActive": True,
            "artifactDirectoryPath": str(art),
        },
        repo_root=repo,
    )
    assert capped == {}

    # Fixing the file allows immediate stop on a fresh turn.
    bad_v.write_bytes(b"Lemma foo : True.\nProof. exact I. Qed.\n")
    ok = mod.evaluate_stop(
        {
            "conversationId": "c2",
            "terminationReason": "NO_TOOL_CALL",
            "continuationActive": False,
            "artifactDirectoryPath": str(art),
        },
        repo_root=repo,
    )
    assert ok == {}


def test_stop_hook_skips_non_normal_termination(tmp_path: Path) -> None:
    mod = _load_hook()
    repo = _init_temp_repo(tmp_path)
    (repo / "bad.lia.cache").write_bytes(b"cache")
    res = mod.evaluate_stop(
        {
            "conversationId": "c3",
            "terminationReason": "USER_CANCELED",
            "continuationActive": False,
            "artifactDirectoryPath": str(tmp_path / "art"),
        },
        repo_root=repo,
    )
    assert res == {}


def test_stop_hook_uses_90s_timeout_for_build_ledger(tmp_path: Path) -> None:
    mod = _load_hook()
    repo = _init_temp_repo(tmp_path)
    (repo / "tools" / "ledger").mkdir(parents=True)
    (repo / "tools" / "ledger" / "build_ledger.py").write_bytes(b"print('ok')\n")
    (repo / "tools" / "ledger" / "render_docs.py").write_bytes(b"print('ok')\n")

    recorded: list[tuple[list[str], int]] = []

    def fake_run_cmd(args: list[str], cwd: Path, timeout_s: int = 45) -> tuple[bool, str]:
        assert cwd == repo
        recorded.append((args, timeout_s))
        return True, ""

    orig_run_cmd = mod._run_cmd
    mod._run_cmd = fake_run_cmd
    try:
        failures = mod.run_repo_checks(repo, ["ledger/summary.json"])
    finally:
        mod._run_cmd = orig_run_cmd

    assert failures == []
    timeouts = {args[1]: t for args, t in recorded}
    assert timeouts["tools/ledger/build_ledger.py"] == 90
    assert timeouts["tools/ledger/render_docs.py"] == 45
