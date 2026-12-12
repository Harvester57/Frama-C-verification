"""The committed record of the last offline replay of each stage's scripts: `ledger/replay.json`.

A stage has two scripts: the proof script (`rocq/verify.sh`: build, `Print Assumptions`, extraction,
OCaml compilation) and the differential script (`diff/run_diff.sh`: the extracted code against
stock Frama-C and C compilers). `python tools/ledger/replay_stage.py --record` runs them in offline
containers and writes one entry per stage and per kind here: the status the script ended with, the
day, the images by name and id, for a differential script the version stock Frama-C printed in
that image, and a digest of the script's inputs in the tree.

The ledger build runs nothing. It reads the record, recomputes each digest from the tree, and
separates three cases per kind: the script passed and its inputs are unchanged since; the script
did not pass; the inputs changed after the replay, so the entry says nothing about the tree as it
is. A stage with no entry is listed as not replayed.

For a differential script that passed, the entry also holds the git blob id of the report the run
wrote (`report`). The build compares it with the report in the tree: when they are equal, the
committed report is the one a recorded run wrote, and not a file edited since.

`ledger/frama_c_calls.json` holds, per stage, the calls of `frama-c` its differential script made
during the recorded replay (`frama_c_recorder.py`). A stage is said to run no `frama-c` on a
source file only when the recorder was in place and saw at least one call, no script of the
stage has text that goes round it, and no recorded call names a source file. The list of such
texts is not complete, which is why a stage with no recorded call at all is never said to.

What the digest covers: the tracked files of the stage's own `rocq/` folder (proof) or of its
`diff/` folder and `rocq/extracted/` (differential), without the report files the scripts write.
It does not cover the sibling theories a stage builds on, the images, or the shared tools; a
change there leaves an entry `current` although a new replay could end differently.
"""

from __future__ import annotations

import hashlib
import json
import posixpath
import re
import subprocess
from pathlib import Path
from typing import Any

from ledgerlib import dump_json, read_text, tracked_files, write_text

RECORD = "ledger/replay.json"
CALLS = "ledger/frama_c_calls.json"
KINDS = ("proof", "differential")
NOTE = (
    "Written by tools/ledger/replay_stage.py --record. One entry per stage and kind of script: the status of the "
    "last offline replay, its day, images and a digest of the script's inputs. Nothing here is recomputed by the "
    "ledger build except the digests."
)
_REPORT = re.compile(r"(?:^|/)[\w.-]*report[\w.-]*\.json$|\.log$")
_IMAGE_DEFAULT = re.compile(r"\$\{\w+:-([\w./-]+:[\w.-]+)\}")
CALLS_NOTE = (
    "Written by tools/ledger/replay_stage.py --diff --record. Per stage: the calls of frama-c its differential "
    "script made during the recorded replay, as tools/ledger/frama_c_recorder.py wrote them down. The output of "
    "a call is not kept, only its size and SHA-256."
)
# Ways a script reaches `frama-c` without the recorder that is first on PATH.
_ROUND_THE_RECORDER = re.compile(r"\bopam\s+(?:env|exec|switch)\b|[\w/.-]*/bin/frama-c\b|\bPATH=")
_SOURCE_ARGUMENT = re.compile(r"[\w./+-]+\.(?:c|i|h)")


def script_of(root: Path, stage: str, kind: str) -> str | None:
    """The script of that kind, relative to the repository root, or None.

    A stage without `rocq/verify.sh` whose top-level `verify.sh` runs both parts (`hptmap-verified`)
    has that one script for both kinds.
    """
    own = f"{stage}/rocq/verify.sh" if kind == "proof" else f"{stage}/diff/run_diff.sh"
    if (root / own).is_file():
        return own
    whole = f"{stage}/verify.sh"
    if (root / whole).is_file() and not (root / stage / "rocq" / "verify.sh").is_file():
        return whole
    return None


def drives_docker(root: Path, script: str) -> bool:
    """True when the script creates its own containers and therefore runs on the host."""
    return "docker create" in read_text(root / script)


def images_named(root: Path, script: str) -> list[str]:
    """Image names a host-side script takes as defaults (`${VAR:-name:tag}`)."""
    return sorted(set(_IMAGE_DEFAULT.findall(read_text(root / script))))


def input_files(root: Path, stage: str, kind: str) -> list[str]:
    folders = [f"{stage}/rocq/*"] if kind == "proof" else [f"{stage}/diff/*", f"{stage}/rocq/extracted/*"]
    files = {f for f in tracked_files(root, *folders) if not _REPORT.search(f)}
    script = script_of(root, stage, kind)
    if script:
        files.add(script)
    return sorted(f for f in files if (root / f).is_file())


def inputs_digest(root: Path, stage: str, kind: str) -> str:
    """SHA-256 over the git blob ids of the input files (so line-ending conversion does not change it)."""
    files = input_files(root, stage, kind)
    if not files:
        return ""
    ids = subprocess.run(
        ["git", "-C", str(root), "hash-object", "--stdin-paths"],
        input="\n".join(files) + "\n",
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    ).stdout.split()
    if len(ids) != len(files):
        raise SystemExit(f"replay record: could not hash the inputs of {stage} ({kind})")
    joined = "".join(f"{path}\0{blob}\n" for path, blob in zip(files, ids, strict=True))
    return hashlib.sha256(joined.encode("utf-8")).hexdigest()


# The file that stands in front of `frama-c` during a replay; a record names the version that made it.
RECORDER = "tools/ledger/frama_c_recorder.py"


def blob_of(root: Path, path: str) -> str:
    """The git blob id of a file of the tree, or an empty string."""
    if not (root / path).is_file():
        return ""
    found = subprocess.run(["git", "-C", str(root), "hash-object", path], capture_output=True, text=True, check=True)
    return found.stdout.strip()


def report_blob(root: Path, stage: str) -> str:
    """The git blob id of the stage's differential report in the tree, or an empty string."""
    return blob_of(root, f"{stage}/diff/diff_report.json")


def round_the_recorder(root: Path, stage: str) -> list[str]:
    """Scripts of the stage's `diff/` folder with text that can reach `frama-c` without the recorder."""
    found = []
    for rel in tracked_files(root, f"{stage}/diff/*"):
        if rel.endswith((".sh", ".py")) and _ROUND_THE_RECORDER.search(read_text(root / rel)):
            found.append(rel)
    return sorted(found)


def source_paths_of(call: dict[str, Any]) -> list[str]:
    """The source files a recorded call was given, each with the directory the call read it from."""
    found = set()
    for token in call["argv"][1:]:
        if _SOURCE_ARGUMENT.fullmatch(token):
            found.add(token if token.startswith("/") else posixpath.normpath(posixpath.join(call["cwd"], token)))
    return sorted(found)


def source_files_of(call: dict[str, Any]) -> list[str]:
    """Names of the source files a recorded call was given, without their directories."""
    return sorted({posixpath.basename(path) for path in source_paths_of(call)})


def load_calls(root: Path) -> dict[str, Any]:
    path = root / CALLS
    if not path.is_file():
        return {"note": CALLS_NOTE, "stages": {}}
    record: dict[str, Any] = json.loads(read_text(path))
    return record


def merge_calls(root: Path, entries: dict[str, dict[str, Any] | None], stages: list[str]) -> None:
    """Replace the calls of the stages replayed; a stage replayed without a recorder loses its entry."""
    record = load_calls(root)
    record["note"] = CALLS_NOTE
    for stage, entry in entries.items():
        if entry is None:
            record["stages"].pop(stage, None)
        else:
            record["stages"][stage] = entry
    record["stages"] = {s: e for s, e in sorted(record["stages"].items()) if s in stages}
    write_text(root / CALLS, dump_json(record))


def calls_of(root: Path, stage: str, recorded: dict[str, Any]) -> dict[str, Any]:
    """How the recorded calls of a stage stand against the tree.

    `runs_no_frama_c_on_a_source_file` is True only when it was observed: the recorder saw at least
    one call, no script of the stage has text that goes round it, the inputs are those of the
    replay, the recorder is the one in the tree, and no call names a source file. It is None
    when that cannot be told.
    """
    entry = recorded.get("stages", {}).get(stage)
    if entry is None:
        return {"recorded": False, "current": None, "calls": [], "runs_no_frama_c_on_a_source_file": None}
    same_recorder = bool(entry.get("recorder")) and entry.get("recorder") == blob_of(root, RECORDER)
    current = same_recorder and entry["inputs"] == inputs_digest(root, stage, "differential")
    around = round_the_recorder(root, stage)
    on_sources = [call for call in entry["calls"] if source_files_of(call)]
    observed: bool | None = None
    if current and not around and entry["calls"]:
        # With no call at all the recorder may have been gone round in a way the list above misses.
        observed = not on_sources
    return {
        "recorded": True,
        "current": current,
        "made_with_the_recorder_in_the_tree": same_recorder,
        "taken_on": entry["taken_on"],
        "image": entry["image"],
        "script_status": entry["script_status"],
        "scripts_that_can_go_round_the_recorder": around,
        "calls": entry["calls"] if current else [],
        "calls_recorded": len(entry["calls"]),
        "calls_on_a_source_file": len(on_sources),
        "calls_without_an_end": sum(1 for call in entry["calls"] if not call["ended"]),
        # Of those, the calls whose program was not set to be killed with its recorder: it may have run on.
        "calls_whose_program_may_have_run_on": sum(
            1 for call in entry["calls"] if not call["ended"] and not call.get("dies_with_the_recorder")
        ),
        "runs_no_frama_c_on_a_source_file": observed,
    }


def load(root: Path) -> dict[str, Any]:
    path = root / RECORD
    if not path.is_file():
        return {"note": NOTE, **{kind: {} for kind in KINDS}}
    record: dict[str, Any] = json.loads(read_text(path))
    return record


def merge(root: Path, kind: str, entries: dict[str, dict[str, Any]], stages: list[str] | None = None) -> None:
    """Replace the entries of `kind` for the stages named; the others stay.

    With `stages`, the record keeps entries of those directories only: a companion directory has
    scripts the tool can replay, and its own committed report, but it is not a stage.
    """
    record = load(root)
    record["note"] = NOTE
    for other in KINDS:
        record.setdefault(other, {})
    record[kind].update(entries)
    for other in KINDS:
        record[other] = {
            stage: entry for stage, entry in sorted(record[other].items()) if stages is None or stage in stages
        }
    write_text(root / RECORD, dump_json(record))


def build(root: Path, stages: list[str]) -> dict[str, Any]:
    """Per kind: which stages have a script, and how the recorded replay of each stands against the tree."""
    record = load(root)
    out: dict[str, Any] = {"path": RECORD, "kinds": {}, "by_stage": {}}
    unknown = {s for kind in KINDS for s in record.get(kind, {})} - set(stages)
    if unknown:
        raise SystemExit(f"{RECORD}: entries for directories that are not stages: {sorted(unknown)}")
    for kind in KINDS:
        with_script = [s for s in stages if script_of(root, s, kind)]
        passed, not_passed, changed, missing = [], [], [], []
        images: dict[str, set[str]] = {}
        versions: set[str] = set()
        days: set[str] = set()
        for stage in with_script:
            entry = record.get(kind, {}).get(stage)
            if entry is None:
                missing.append(stage)
                continue
            current = entry.get("inputs") == inputs_digest(root, stage, kind)
            out["by_stage"].setdefault(stage, {})[kind] = {
                "status": entry["status"],
                "taken_on": entry["taken_on"],
                "inputs_unchanged_since": current,
                "images": entry.get("images", {}),
                **{key: entry[key] for key in ("frama_c", "last_line") if entry.get(key)},
            }
            if kind == "differential":
                # True: the report in the tree is the one the recorded run wrote. None: the record has no blob.
                out["by_stage"][stage][kind]["report_written_by_the_replay"] = (
                    entry["report"] == report_blob(root, stage) if entry.get("report") else None
                )
            if not current:
                changed.append(stage)
                continue
            days.add(entry["taken_on"])
            for name, image_id in entry.get("images", {}).items():
                images.setdefault(name, set()).add(image_id)
            if entry.get("frama_c"):
                versions.add(entry["frama_c"])
            if entry["status"] == "passed":
                passed.append(stage)
            else:
                not_passed.append({"stage": stage, "status": entry["status"], "last_line": entry.get("last_line", "")})
        out["kinds"][kind] = {
            "stages_with_a_script": len(with_script),
            "stages_without_a_script": sorted(set(stages) - set(with_script)),
            "passed": len(passed),
            "not_passed": not_passed,
            "inputs_changed_since_the_replay": changed,
            "not_replayed": missing,
            "days": sorted(days),
            "images": {name: sorted(ids) for name, ids in sorted(images.items())},
            "frama_c": sorted(versions),
        }
    return out
