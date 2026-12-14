"""The recorder of `frama-c` calls, and what the replay record says about a stage's report and calls."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import replay_stage
import replays

RECORDER = Path(__file__).resolve().parents[1] / "frama_c_recorder.py"


def git_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    for rel, text in files.items():
        path = tmp_path / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    return tmp_path


def recorded(
    tmp_path: Path, program: str, **how: Any
) -> tuple[subprocess.CompletedProcess[bytes], list[dict[str, Any]]]:
    """Run a Python one-liner through the recorder, the interpreter standing for the real `frama-c`."""
    calls = tmp_path / "calls.jsonl"
    ran = subprocess.run(
        [sys.executable, str(RECORDER), sys.executable, str(calls), "-c", program, "x.c"], cwd=tmp_path, **how
    )
    return ran, replay_stage.read_calls(calls.read_text(encoding="utf-8"), work=str(tmp_path) + os.sep)


@pytest.mark.unit
def test_the_recorder_passes_a_call_on_and_writes_it_down(tmp_path: Path) -> None:
    program = "import sys; sys.stdout.write('out\\n'); sys.stdout.flush(); sys.stderr.write('err\\n'); sys.exit(3)"
    ran, calls = recorded(tmp_path, program, capture_output=True)
    assert ran.returncode == 3, "the exit code is the program's"
    assert ran.stdout.replace(b"\r\n", b"\n") + ran.stderr.replace(b"\r\n", b"\n") == b"out\nerr\n"
    assert len(calls) == 1
    call = calls[0]
    assert call["argv"] == ["frama-c", "-c", program, "x.c"], "the call is named as the script wrote it"
    assert (call["exit_code"], call["signal"], call["ended"]) == (3, None, True)
    assert call["output_bytes"] == len(ran.stdout) + len(ran.stderr)
    assert len(call["output_sha256"]) == 64
    assert replays.source_files_of(call) == ["x.c"]


@pytest.mark.unit
@pytest.mark.skipif(os.name == "nt", reason="two pipes cannot be told apart on Windows; the recorder runs in the image")
def test_the_recorder_keeps_the_two_streams_apart_or_together_as_the_caller_had_them(tmp_path: Path) -> None:
    program = "import sys; print('a', flush=True); print('b', file=sys.stderr, flush=True); print('c', flush=True)"
    apart, calls = recorded(tmp_path, program, capture_output=True)
    assert (apart.stdout, apart.stderr) == (b"a\nc\n", b"b\n")
    assert calls[0]["streams"] == "stdout, then stderr"
    together, calls = recorded(tmp_path, program, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert together.stdout == b"a\nb\nc\n", "the order of the lines is the order the caller would have seen"
    assert calls[1]["streams"] == "stdout and stderr together"


@pytest.mark.unit
@pytest.mark.skipif(os.name == "nt", reason="signals of the image")
def test_a_call_ended_by_a_signal_ends_its_recorder_the_same_way(tmp_path: Path) -> None:
    program = "import os, signal; print('before', flush=True); os.kill(os.getpid(), signal.SIGTERM)"
    ran, calls = recorded(tmp_path, program, capture_output=True)
    assert ran.returncode == -15
    assert (calls[0]["exit_code"], calls[0]["signal"], calls[0]["ended"]) == (None, 15, True)


@pytest.mark.unit
def test_a_call_with_no_line_for_its_end_is_kept_without_an_exit_code() -> None:
    lines = [
        {"call": "1-1", "event": "start", "argv": ["frama-c", "-version"], "cwd": "/tmp/work/a-verified/diff"},
        {"call": "2-2", "event": "start", "argv": ["frama-c", "bug.c"], "cwd": "/tmp/tmp.x"},
        {
            "call": "1-1",
            "event": "end",
            "exit_code": 0,
            "signal": None,
            "seconds": 0.1,
            "streams": "stdout, then stderr",
            "output_bytes": 20,
            "output_sha256": "ab",
        },
    ]
    calls = replay_stage.read_calls("\n".join(json.dumps(line) for line in lines) + "\n\n")
    assert [c["argv"][1] for c in calls] == ["-version", "bug.c"], "in the order they started"
    assert (calls[0]["cwd"], calls[0]["exit_code"], calls[0]["ended"]) == ("a-verified/diff", 0, True)
    assert (calls[1]["cwd"], calls[1]["exit_code"], calls[1]["ended"]) == ("/tmp/tmp.x", None, False)
    assert replays.source_files_of(calls[0]) == [] and replays.source_files_of(calls[1]) == ["bug.c"]
    assert replay_stage.read_calls("") == []


TREE = {
    "a-verified/diff/run_diff.sh": "frama-c -version\n./probe.exe\n",
    "a-verified/diff/diff_report.json": '{"live_defects": []}\n',
    "a-verified/rocq/extracted/a_core_rocq.ml": "let x = 1\n",
    "b-verified/diff/run_diff.sh": 'eval "$(opam env)"\nframa-c bug.c\n',
    "b-verified/diff/diff_report.json": "{}\n",
    replays.RECORDER: "# the recorder\n",
}


def calls_entry(root: Path, stage: str, calls: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        "taken_on": "2026-12-12",
        "image": {"name": "i:local", "id": "sha256:aa"},
        "script_status": "passed",
        "inputs": replays.inputs_digest(root, stage, "differential"),
        "recorder": replays.blob_of(root, replays.RECORDER),
        "recorder_in_front_of": "/home/opam/.opam/5.5/bin/frama-c",
        "calls": calls,
    }


@pytest.mark.unit
def test_a_stage_runs_no_frama_c_on_a_source_file_only_when_that_was_observed(tmp_path: Path) -> None:
    root = git_repo(tmp_path, TREE)
    stages = ["a-verified", "b-verified"]
    nothing = replays.calls_of(root, "a-verified", replays.load_calls(root))
    assert (nothing["recorded"], nothing["runs_no_frama_c_on_a_source_file"]) == (False, None)
    version = {"argv": ["frama-c", "-version"], "cwd": "a-verified/diff", "exit_code": 0, "ended": True}
    on_a_file = {"argv": ["frama-c", "-eva", "/tmp/x/bug.c"], "cwd": "/tmp/x", "exit_code": None, "ended": False}
    replays.merge_calls(root, {"a-verified": calls_entry(root, "a-verified", [version])}, stages)
    replays.merge_calls(root, {"b-verified": calls_entry(root, "b-verified", [])}, stages)
    recorded_calls = replays.load_calls(root)
    seen = replays.calls_of(root, "a-verified", recorded_calls)
    assert seen["runs_no_frama_c_on_a_source_file"] is True and seen["calls_recorded"] == 1
    # A script that sets PATH again may have gone round the recorder: no call seen says nothing.
    around = replays.calls_of(root, "b-verified", recorded_calls)
    assert around["scripts_that_can_go_round_the_recorder"] == ["b-verified/diff/run_diff.sh"]
    assert around["runs_no_frama_c_on_a_source_file"] is None
    # With no call at all the recorder may have been gone round in a way the list of texts misses.
    replays.merge_calls(root, {"a-verified": calls_entry(root, "a-verified", [])}, stages)
    silent = replays.calls_of(root, "a-verified", replays.load_calls(root))
    assert (silent["current"], silent["runs_no_frama_c_on_a_source_file"]) == (True, None)
    # One call on a source file is enough.
    replays.merge_calls(root, {"a-verified": calls_entry(root, "a-verified", [version, on_a_file])}, stages)
    seen = replays.calls_of(root, "a-verified", replays.load_calls(root))
    assert (seen["runs_no_frama_c_on_a_source_file"], seen["calls_on_a_source_file"]) == (False, 1)
    assert seen["calls_without_an_end"] == 1
    # After an edit of an input the calls are those of another script.
    (root / "a-verified/diff/run_diff.sh").write_text("frama-c other.c\n", encoding="utf-8")
    stale = replays.calls_of(root, "a-verified", replays.load_calls(root))
    assert (stale["current"], stale["calls"], stale["runs_no_frama_c_on_a_source_file"]) == (False, [], None)
    # Calls recorded by another version of the recorder are not those the tree's recorder would write.
    (root / "a-verified/diff/run_diff.sh").write_text(TREE["a-verified/diff/run_diff.sh"], encoding="utf-8")
    assert replays.calls_of(root, "a-verified", replays.load_calls(root))["current"] is True
    (root / replays.RECORDER).write_text("# another recorder\n", encoding="utf-8")
    other = replays.calls_of(root, "a-verified", replays.load_calls(root))
    assert (other["current"], other["made_with_the_recorder_in_the_tree"], other["calls"]) == (False, False, [])
    # A stage replayed without a recorder loses its entry.
    replays.merge_calls(root, {"b-verified": None}, stages)
    assert sorted(replays.load_calls(root)["stages"]) == ["a-verified"]


@pytest.mark.unit
def test_the_record_says_whether_the_report_in_the_tree_is_the_one_the_replay_wrote(tmp_path: Path) -> None:
    root = git_repo(tmp_path, TREE)
    stages = ["a-verified", "b-verified"]
    entry = {"status": "passed", "taken_on": "2026-12-12", "images": {"i:local": "sha256:aa"}}

    def record(stage: str, **more: Any) -> None:
        inputs = replays.inputs_digest(root, stage, "differential")
        replays.merge(root, "differential", {stage: dict(entry, inputs=inputs, **more)}, stages)

    record("a-verified", report=replays.report_blob(root, "a-verified"))
    record("b-verified")
    built = replays.build(root, stages)["by_stage"]
    assert built["a-verified"]["differential"]["report_written_by_the_replay"] is True
    assert built["a-verified"]["differential"]["images"] == {"i:local": "sha256:aa"}
    assert built["b-verified"]["differential"]["report_written_by_the_replay"] is None, "the record has no blob"
    # A report edited after the replay is not the one the run wrote, though the inputs are unchanged.
    (root / "a-verified/diff/diff_report.json").write_text('{"live_defects": [{"id": "x"}]}\n', encoding="utf-8")
    after = replays.build(root, stages)["by_stage"]["a-verified"]["differential"]
    assert (after["inputs_unchanged_since"], after["report_written_by_the_replay"]) == (True, False)
    assert replays.report_blob(root, "c-verified") == ""
