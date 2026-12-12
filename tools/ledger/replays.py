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

What the digest covers: the tracked files of the stage's own `rocq/` folder (proof) or of its
`diff/` folder and `rocq/extracted/` (differential), without the report files the scripts write.
It does not cover the sibling theories a stage builds on, the images, or the shared tools; a
change there leaves an entry `current` although a new replay could end differently.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path
from typing import Any

from ledgerlib import dump_json, read_text, tracked_files, write_text

RECORD = "ledger/replay.json"
KINDS = ("proof", "differential")
NOTE = (
    "Written by tools/ledger/replay_stage.py --record. One entry per stage and kind of script: the status of the "
    "last offline replay, its day, images and a digest of the script's inputs. Nothing here is recomputed by the "
    "ledger build except the digests."
)
_REPORT = re.compile(r"(?:^|/)[\w.-]*report[\w.-]*\.json$|\.log$")
_IMAGE_DEFAULT = re.compile(r"\$\{\w+:-([\w./-]+:[\w.-]+)\}")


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
                **{key: entry[key] for key in ("frama_c", "last_line") if entry.get(key)},
            }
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
