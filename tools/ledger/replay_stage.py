"""Replay a stage's `rocq/verify.sh` or `diff/run_diff.sh` in an offline container and bring its report back.

    python tools/ledger/replay_stage.py --image rte-rocq:local kernel-spec-verified
    python tools/ledger/replay_stage.py --image rte-rocq:local --jobs 6 --refresh-extracted --all
    python tools/ledger/replay_stage.py --diff --image framac-dropin-src:local kernel-spec-verified

One container per stage, without network and without a bind mount (AGENTS.md, Section 2): the
stage directory and the `rocq/` folder of every stage its build reads are copied in, `verify.sh`
runs under a timeout on a writable copy, and `rocq/rocq_report.json` is copied back. The container
is removed whatever happens.

Not every `verify.sh` compares its fresh extraction with the committed one: some overwrite
`rocq/extracted/` and pass. A run whose script passes while the extraction it left differs from
the committed files is therefore reported as `stale`, which is a failure.

`--refresh-extracted` is for a change that is meant to alter the extracted OCaml (an edited
`Extract.v` or theory). When `verify.sh` stops at an extraction that differs from the committed
one, the stage is built once more with its clean-up disabled, the fresh extraction replaces
`rocq/extracted/`, and the unmodified `verify.sh` runs again on the result. When the script
passes, the extraction it left is brought back as well. The files that changed are listed in the
result, so a changed extraction is never taken silently.

`--diff` runs the stage's differential script instead, in an image that holds stock Frama-C, and
brings back `diff/diff_report.json` when the script passes. Besides the folders above it copies
every stage directory (and `dropin-integration`) that a file of the stage's `diff/` folder names.
During that run a `frama-c` placed first on `PATH` writes down each call the script makes
(`frama_c_recorder.py`: arguments, directory, exit code, a hash of the output) and passes it on to
the program of the image. The script is not edited. A script that sets `PATH` again (`opam env`)
or creates its own containers goes round the recorder; `replays.py` says for which stages that
can happen.

`--dependents` adds every directory whose build reads a named stage (its theory, or a file its
script compares with): a change to a theory can leave the committed extraction of the stages built
on it stale, and only their own replay shows it.

A script that creates its own containers (`hptmap-verified/verify.sh`, which runs the proof and
the differential part; `cil-transform-verified/diff/run_diff.sh`) is run on the host as it is. It
writes its reports in place, and a host shell that could not start a process is tried again.

`--record` writes the status of every stage replayed to `ledger/replay.json` with the day, the
image ids and a digest of the script's inputs (`replays.py`). It is refused together with
`--refresh-extracted`: the record is of a run that changes nothing. For a differential script
that passed, the entry also holds the git blob id of the report the run wrote, and the calls of
`frama-c` are written to `ledger/frama_c_calls.json`.

`--all` takes every directory that has the script. A directory with an extraction file and no
such script is named on the output.

The result of every run is printed as one JSON line and, with `--results`, written to a file.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

import ledgerlib
import replays

_THEORY_NAME = re.compile(r"\(name\s+(\w+)\)")
_THEORIES = re.compile(r"\(theories\s+([^)]+)\)")
_SIBLING = re.compile(r"\.\./\.\./([\w.-]+)/rocq\b")
_SKIP = {"_build", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache"}

# Runs inside the container for `--diff`. $1 stage directory, $2 timeout in seconds.
_INNER_DIFF = r"""
set -u
stage="$1"; limit="$2"
mkdir -p /tmp/out
cp -r /tmp/src /tmp/work
real="$(command -v frama-c || true)"
if [ -n "$real" ] && [ -f /tmp/frama_c_recorder.py ] && command -v python3 > /dev/null; then
  # A `frama-c` first on PATH that writes each call down and passes it on to the real one.
  mkdir -p /tmp/recorder
  printf '#!/bin/sh\nexec python3 /tmp/frama_c_recorder.py "%s" /tmp/out/frama_c_calls.jsonl "$@"\n' "$real" \
    > /tmp/recorder/frama-c
  chmod +x /tmp/recorder/frama-c
  export PATH="/tmp/recorder:$PATH"
  echo "$real" > /tmp/out/frama_c_path
fi
cd "/tmp/work/$stage/diff"
timeout "$limit" bash ./run_diff.sh > /tmp/out/diff.log 2>&1
echo "$?" > /tmp/out/rc
echo 0 > /tmp/out/refreshed
[ -f diff_report.json ] && cp diff_report.json /tmp/out/diff_report.json
exit 0
"""

# Runs inside the container. $1 stage directory, $2 timeout in seconds, $3 "refresh" or "check".
_INNER = r"""
set -u
stage="$1"; limit="$2"; mode="$3"
mkdir -p /tmp/out
cp -r /tmp/src /tmp/work
cd "/tmp/work/$stage/rocq"
timeout "$limit" bash ./verify.sh > /tmp/out/verify.log 2>&1
rc=$?
refreshed=0
if [ "$rc" -ne 0 ] && [ "$mode" = refresh ] && [ -d extracted ]; then
  # Build once more and keep the build directory: `rm` is shadowed for this pass only,
  # VERIFY_KEEP_BUILD_DIR=1 preserves tools/verify's temp dir, and every mktemp lands under /tmp/keep.
  mkdir -p /tmp/keep
  ( rm() { :; }; export -f rm; VERIFY_KEEP_BUILD_DIR=1 TMPDIR=/tmp/keep timeout "$limit" bash ./verify.sh > /tmp/out/capture.log 2>&1 )
  for committed in extracted/*; do
    fresh="$(find /tmp/keep -path '*/default/*' -name "$(basename "$committed")" -newer /tmp/out/verify.log | head -n 1)"
    if [ -n "$fresh" ] && ! cmp -s "$fresh" "$committed"; then
      cp -f "$fresh" "$committed"
      refreshed=1
    fi
  done
  command rm -rf /tmp/keep
  if [ "$refreshed" -eq 1 ]; then
    cp /tmp/out/verify.log /tmp/out/verify_before_refresh.log
    timeout "$limit" bash ./verify.sh > /tmp/out/verify.log 2>&1
    rc=$?
  fi
fi
echo "$rc" > /tmp/out/rc
echo "$refreshed" > /tmp/out/refreshed
[ -f rocq_report.json ] && cp rocq_report.json /tmp/out/rocq_report.json
[ -d extracted ] && cp -r extracted /tmp/out/extracted
exit 0
"""


def theory_directories(root: Path) -> dict[str, str]:
    """Rocq theory name -> the directory whose `rocq/dune` declares it."""
    out = {}
    for dune in ledgerlib.tracked_files(root, "*/rocq/dune"):
        name = _THEORY_NAME.search(ledgerlib.read_text(root / dune))
        if name:
            out[name.group(1)] = dune.split("/")[0]
    return out


def needed_directories(root: Path, stage: str, theories: dict[str, str]) -> list[str]:
    """Directories whose `rocq/` folder the build of `stage` reads, the stage excluded.

    Read from two places, transitively: the `(theories ...)` field of `rocq/dune`, and every
    `../../<directory>/rocq` path written in `rocq/verify.sh` (a script may compare its integer shim
    with a sibling's without depending on the sibling's theory).
    """
    seen: list[str] = []
    todo = [stage]
    while todo:
        current = todo.pop()
        found: set[str] = set()
        dune = root / current / "rocq" / "dune"
        if dune.is_file():
            deps = _THEORIES.search(ledgerlib.read_text(dune))
            found.update(theories[name] for name in (deps.group(1).split() if deps else []) if name in theories)
        script = root / current / "rocq" / "verify.sh"
        if script.is_file():
            found.update(
                name for name in _SIBLING.findall(ledgerlib.read_text(script)) if (root / name / "rocq").is_dir()
            )
        stage_toml = root / current / "rocq" / "stage.toml"
        if stage_toml.is_file():
            found.update(
                name for name in _SIBLING.findall(ledgerlib.read_text(stage_toml)) if (root / name / "rocq").is_dir()
            )
        for name in sorted(found):
            if name != stage and name not in seen:
                seen.append(name)
                todo.append(name)
    return sorted(seen)


def mentioned_directories(root: Path, stage: str) -> list[str]:
    """Top-level directories with a `rocq/` folder, and `dropin-integration`, named by a file of `<stage>/diff/`."""
    candidates = {f.split("/")[0] for f in ledgerlib.tracked_files(root, "*/rocq/dune")} | {"dropin-integration"}
    candidates.discard(stage)
    found: set[str] = set()
    for rel in ledgerlib.tracked_files(root, f"{stage}/diff/*"):
        path = root / rel
        if path.suffix in {".json", ".log"} or path.stat().st_size > 2_000_000:
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        found.update(name for name in candidates if name in text)
    return sorted(found)


def read_calls(text: str, work: str = "/tmp/work/") -> list[dict[str, Any]]:
    """The calls of `frama-c` a run made, from the lines its recorder wrote, in the order they started.

    A call with no line for its end was killed together with its recorder: it is kept, with no
    exit code, and `dies_with_the_recorder` says whether the program was killed at that moment
    too. Directories are given from the copy of the repository the run worked in.
    """
    calls: dict[str, dict[str, Any]] = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        entry = json.loads(line)
        if entry["event"] == "start":
            cwd = entry["cwd"]
            calls[entry["call"]] = {
                "argv": entry["argv"],
                "cwd": cwd[len(work) :] if cwd.startswith(work) else cwd,
                "exit_code": None,
                "signal": None,
                "ended": False,
                "dies_with_the_recorder": bool(entry.get("dies_with_the_recorder")),
            }
        elif entry["call"] in calls:
            calls[entry["call"]].update(
                {
                    "exit_code": entry["exit_code"],
                    "signal": entry["signal"],
                    "ended": True,
                    "seconds": entry["seconds"],
                    "streams": entry["streams"],
                    "output_bytes": entry["output_bytes"],
                    "output_sha256": entry["output_sha256"],
                }
            )
    return list(calls.values())


def _ignore(_folder: str, names: list[str]) -> set[str]:
    return {name for name in names if name in _SKIP}


def _run(command: list[str], timeout: float | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)


_HOST_SHELL_FAILURE = re.compile(r"cygheap|dofork|fork: retry")


def _outputs(root: Path, stage: str) -> dict[str, str]:
    """Content hashes of the files a script of the stage may write in place."""
    found = [p for p in (root / stage).rglob("*report*.json") if not _SKIP & set(p.parts)]
    found += [p for p in (root / stage / "rocq" / "extracted").glob("*") if p.is_file()]
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in found}


def _host_bash() -> str:
    """The bash that runs a host-side script.

    On Windows a bare `bash` may resolve to the WSL launcher, whose `/tmp` the Docker client of the
    host cannot read; the scripts are written for the bash shipped with Git.
    """
    if os.name != "nt":
        return "bash"
    git = shutil.which("git")
    if git:
        # git.exe sits in `cmd`, `bin` or `mingw64/bin` of the installation.
        for home in list(Path(git).resolve().parents)[:3]:
            for candidate in (home / "bin" / "bash.exe", home / "usr" / "bin" / "bash.exe"):
                if candidate.is_file():
                    return str(candidate)
    return "bash"


UNIFIED_TRACK_B_IMAGES = (
    "frama-c-verification-track-b:local",
    "ghcr.io/harvester57/frama-c-verification-track-b:latest",
)
DEFAULT_DIFF_IMAGES = (
    "framac-dropin-src:local",
    "ghcr.io/harvester57/frama-c-verified-fork:official",
)


def resolve_default_image(diff: bool = False) -> str:
    """Resolve the default Docker image: unified Track B base for proof, stock Frama-C for diff."""
    listed = _run(["docker", "images", "--format", "{{.Repository}}:{{.Tag}}"])
    available = set(listed.stdout.splitlines()) if listed.returncode == 0 else set()
    preferred = DEFAULT_DIFF_IMAGES if diff else UNIFIED_TRACK_B_IMAGES
    for candidate in preferred:
        if candidate in available:
            return candidate
    if not diff:
        for fallback in ("rte-rocq:local", *sorted(img for img in available if img.endswith("-rocq:local"))):
            if fallback in available:
                return fallback
    return preferred[0]


def _host_script_images(root: Path, script: str) -> list[str]:
    """Images a host-side script uses, respecting standard env overrides."""
    defaults = replays.images_named(root, script)
    resolved: list[str] = []
    for img in defaults:
        if img.endswith("-rocq:local"):
            override = os.environ.get("HPTMAP_ROCQ_IMAGE") if "hptmap" in script else os.environ.get("DIFF_ROCQ_IMAGE")
            resolved.append(override or img)
        elif "framac" in img:
            override = os.environ.get("HPTMAP_FRAMAC_IMAGE") if "hptmap" in script else os.environ.get("DIFF_IMAGE")
            resolved.append(override or img)
        else:
            resolved.append(img)
    return sorted(set(resolved))


def replay_on_host(
    root: Path, stage: str, script: str, limit: int, logs: Path, write_outputs: bool = True
) -> dict[str, Any]:
    """Run a script that creates its own offline containers. It writes its reports in place."""
    started = time.monotonic()
    images = _host_script_images(root, script)
    result: dict[str, Any] = {
        "stage": stage,
        "image": ", ".join(images),
        "status": "error",
        "changed": [],
        "host_script": script,
    }
    before = _outputs(root, stage)
    saved_reports: dict[Path, bytes] = {}
    if not write_outputs:
        for p in (root / stage).rglob("*report*.json"):
            if not _SKIP & set(p.parts) and p.is_file():
                saved_reports[p] = p.read_bytes()
    text = ""
    try:
        for attempt in range(3):
            ran = subprocess.run(
                [_host_bash(), script],
                cwd=root,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=2 * limit,
            )
            text = ran.stdout + ran.stderr
            # A host shell that could not start a process is not a result of the script: run it again.
            if ran.returncode == 0 or not _HOST_SHELL_FAILURE.search(text) or attempt == 2:
                break
        result["exit_code"] = ran.returncode
        result["status"] = "passed" if ran.returncode == 0 else "failed"
    except subprocess.TimeoutExpired:
        result["status"] = "timeout"
    finally:
        if not write_outputs:
            for p, data in saved_reports.items():
                if not p.is_file() or p.read_bytes() != data:
                    p.write_bytes(data)
    logs.mkdir(parents=True, exist_ok=True)
    (logs / f"{stage}.host.log").write_bytes(text.encode("utf-8"))
    kept = [line for line in text.strip().split("\n") if line.strip() and not _HOST_SHELL_FAILURE.search(line)]
    result["last_line"] = (kept or [""])[-1][:200]
    after = _outputs(root, stage)
    result["changed"] = sorted(path for path in after if before.get(path) != after[path])
    if result["status"] == "passed":
        result["report"] = replays.report_blob(root, stage)
    result["seconds"] = round(time.monotonic() - started, 1)
    return result


def replay(
    root: Path,
    stage: str,
    image: str,
    limit: int,
    refresh: bool,
    logs: Path,
    diff: bool = False,
    write_outputs: bool = True,
) -> dict[str, Any]:
    """Run one stage; returns what happened, including the files of the working tree it changed."""
    started = time.monotonic()
    result: dict[str, Any] = {"stage": stage, "image": image, "status": "error", "changed": []}
    script = "diff/run_diff.sh" if diff else "rocq/verify.sh"
    located = replays.script_of(root, stage, "differential" if diff else "proof")
    if located is None:
        return dict(result, detail=f"no {script}")
    if replays.drives_docker(root, located):
        return replay_on_host(root, stage, located, limit, logs, write_outputs=write_outputs)
    theories = theory_directories(root)
    siblings = needed_directories(root, stage, theories)
    whole = mentioned_directories(root, stage) if diff else []
    result["siblings"] = sorted(set(siblings) | set(whole))
    staging = Path(tempfile.mkdtemp(prefix="replay-"))
    container = ""
    try:
        shutil.copytree(root / stage, staging / "src" / stage, ignore=_ignore)
        if not diff and (root / "tools" / "verify").is_dir():
            shutil.copytree(root / "tools" / "verify", staging / "src" / "tools" / "verify", ignore=_ignore)
        for sibling in whole:
            shutil.copytree(root / sibling, staging / "src" / sibling, ignore=_ignore)
        for sibling in siblings:
            if sibling not in whole:
                shutil.copytree(root / sibling / "rocq", staging / "src" / sibling / "rocq", ignore=_ignore)
        (staging / "inner.sh").write_bytes((_INNER_DIFF if diff else _INNER).encode("utf-8"))
        inside_files = [(staging / "src", "/tmp/src"), (staging / "inner.sh", "/tmp/inner.sh")]
        if diff:
            inside_files.append((Path(__file__).with_name("frama_c_recorder.py"), "/tmp/frama_c_recorder.py"))
        created = _run(
            [
                "docker",
                "create",
                "--network=none",
                "--entrypoint",
                "bash",
                image,
                "-lc",
                f"bash /tmp/inner.sh {stage} {limit} {'refresh' if refresh else 'check'}",
            ]
        )
        if created.returncode != 0:
            return dict(result, detail="docker create failed: " + created.stderr.strip()[-300:])
        container = created.stdout.strip()
        for source, inside in inside_files:
            copied = _run(["docker", "cp", str(source), f"{container}:{inside}"])
            if copied.returncode != 0:
                return dict(result, detail="docker cp failed: " + copied.stderr.strip()[-300:])
        # Three passes at most in refresh mode, each bounded by `timeout` inside the container.
        ran = _run(["docker", "start", "-a", container], timeout=3 * limit + 600)
        out = staging / "out"
        fetched = _run(["docker", "cp", f"{container}:/tmp/out", str(out)])
        if fetched.returncode != 0:
            return dict(result, detail="no output: " + (ran.stderr.strip() or fetched.stderr.strip())[-300:])
        logs.mkdir(parents=True, exist_ok=True)
        for log in out.glob("*.log"):
            shutil.copyfile(log, logs / f"{stage}.{log.name}")
        code = int((out / "rc").read_text().strip() or "1")
        result["exit_code"] = code
        result["refreshed"] = (out / "refreshed").read_text().strip() == "1"
        log_text = (out / ("diff.log" if diff else "verify.log")).read_text(encoding="utf-8", errors="replace")
        result["last_line"] = (log_text.strip().split("\n") or [""])[-1][:200]
        if diff and (out / "frama_c_path").is_file():
            # Also after a run that did not pass: the calls it made are calls that ran.
            written = out / "frama_c_calls.jsonl"
            result["frama_c"] = {
                "recorder": replays.blob_of(root, replays.RECORDER),
                "recorder_in_front_of": (out / "frama_c_path").read_text().strip(),
                "calls": read_calls(written.read_text(encoding="utf-8") if written.is_file() else ""),
            }
        if code == 0:
            result["status"] = "passed"
        elif code == 124:
            result["status"] = "timeout"
        else:
            result["status"] = "failed"
        # Nothing is brought back from a run that did not pass: the working tree keeps its last good
        # report. After a pass: the report and, in refresh mode, the extraction as the script left it.
        if diff and (out / "diff_report.json").is_file() and code != 0:
            shutil.copyfile(out / "diff_report.json", logs / f"{stage}.diff_report.json")
        if not diff and code != 0 and result["refreshed"] and (out / "extracted").is_dir():
            # The fresh extraction that did not pass, kept beside the logs for diagnosis.
            shutil.copytree(out / "extracted", logs / f"{stage}.extracted_fresh", dirs_exist_ok=True)
        if code == 0 and not diff and not refresh and (out / "extracted").is_dir():
            # Some scripts overwrite `extracted/` with the fresh extraction instead of comparing the
            # two, and pass whatever was committed. Without `--refresh-extracted` that is a failure here.
            committed = root / stage / "rocq" / "extracted"
            stale = [
                f.name
                for f in sorted((out / "extracted").iterdir())
                if f.is_file()
                and (not (committed / f.name).is_file() or f.read_bytes() != (committed / f.name).read_bytes())
            ]
            if stale:
                result["status"] = "stale"
                result["detail"] = "the extraction the script left differs from the committed files: " + ", ".join(
                    stale
                )
                return result
        if code == 0 and write_outputs:
            pairs = [(out / "rocq_report.json", root / stage / "rocq" / "rocq_report.json")]
            if diff:
                pairs = [(out / "diff_report.json", root / stage / "diff" / "diff_report.json")]
            if refresh and not diff and (out / "extracted").is_dir():
                # Also after a first-time pass: some scripts overwrite `extracted/` with the fresh
                # extraction instead of comparing the two, and then pass whatever was committed.
                pairs += [
                    (f, root / stage / "rocq" / "extracted" / f.name) for f in sorted((out / "extracted").iterdir())
                ]
            for fresh, target in pairs:
                if fresh.is_file() and (not target.is_file() or fresh.read_bytes() != target.read_bytes()):
                    target.write_bytes(fresh.read_bytes())
                    result["changed"].append(target.relative_to(root).as_posix())
            if diff and (out / "diff_report.json").is_file():
                # The report in the tree is now the one this run wrote.
                result["report"] = replays.report_blob(root, stage)
        return result
    except subprocess.TimeoutExpired:
        return dict(result, status="timeout", detail="docker start exceeded the outer limit")
    finally:
        if container:
            _run(["docker", "rm", "-f", container])
        shutil.rmtree(staging, ignore_errors=True)
        result["seconds"] = round(time.monotonic() - started, 1)


def _image_id(name: str) -> str:
    found = _run(["docker", "image", "inspect", "--format", "{{.Id}}", name])
    return found.stdout.strip() if found.returncode == 0 else ""


def _stock_version(image: str) -> str:
    """What `frama-c -version` prints in the image, or an empty string."""
    created = _run(["docker", "create", "--network=none", "--entrypoint", "bash", image, "-lc", "frama-c -version"])
    if created.returncode != 0:
        return ""
    container = created.stdout.strip()
    try:
        ran = _run(["docker", "start", "-a", container], timeout=300)
        return (ran.stdout.strip().split("\n") or [""])[-1].strip() if ran.returncode == 0 else ""
    finally:
        _run(["docker", "rm", "-f", container])


def record(root: Path, kind: str, results: list[dict[str, Any]], image: str) -> None:
    """Write the entries of this run to the committed record. A harness error is recorded as such."""
    today = datetime.date.today().isoformat()
    ids: dict[str, str] = {}
    versions: dict[str, str] = {}

    def stock(names: list[str]) -> str:
        """The version of the first of these images that has a `frama-c` command."""
        for name in names:
            if name not in versions:
                versions[name] = _stock_version(name)
            if versions[name]:
                return versions[name]
        return ""

    by_kind: dict[str, dict[str, dict[str, Any]]] = {kind: {}}
    calls: dict[str, dict[str, Any] | None] = {}
    for result in results:
        stage = result["stage"]
        names = [name for name in result["image"].split(", ") if name]
        for name in names:
            if name not in ids:
                ids[name] = _image_id(name)
        entry: dict[str, Any] = {
            "status": result["status"],
            "taken_on": today,
            "images": {name: ids[name] for name in names},
        }
        if result["status"] != "passed":
            entry["last_line"] = result.get("last_line") or result.get("detail", "")
        calls[stage] = None
        if "frama_c" in result:
            calls[stage] = {
                "taken_on": today,
                "image": {"name": names[0], "id": ids[names[0]]},
                "script_status": result["status"],
                "inputs": replays.inputs_digest(root, stage, "differential"),
                **result["frama_c"],
            }
        covered = [kind]
        if "host_script" in result:
            # One script of the host may be the stage's script of both kinds.
            covered = [k for k in replays.KINDS if replays.script_of(root, stage, k) == result["host_script"]]
        for k in covered:
            located = replays.script_of(root, stage, k)
            written = dict(entry, script=located, inputs=replays.inputs_digest(root, stage, k))
            if k == "differential" and result.get("report"):
                written["report"] = result["report"]
            # A host script names its images itself; a container run uses the one image it was given.
            version = stock(names if "host_script" in result else [image]) if k == "differential" else ""
            if version:
                written["frama_c"] = version
            by_kind.setdefault(k, {})[stage] = written
    registered = [s["dir"] for s in ledgerlib.load_registry()]
    for stage in sorted({r["stage"] for r in results} - set(registered)):
        print(f"not recorded: {stage} is not a registered stage", flush=True)
    for k, entries in by_kind.items():
        replays.merge(root, k, entries, registered)
    if kind == "differential":
        replays.merge_calls(root, {s: c for s, c in calls.items() if s in registered}, registered)


def main() -> int:
    parser = argparse.ArgumentParser(description="Replay a stage's verify.sh or run_diff.sh in an offline container.")
    parser.add_argument("stages", nargs="*", help="stage directories, for example kernel-spec-verified")
    parser.add_argument("--all", action="store_true", help="every directory with rocq/verify.sh and rocq/Extract.v")
    parser.add_argument(
        "--image",
        default="",
        help="Track B image (default: unified frama-c-verification-track-b:local / GHCR image) or stock Frama-C for --diff",
    )
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=1500, help="seconds for one run of verify.sh")
    parser.add_argument("--refresh-extracted", action="store_true")
    parser.add_argument(
        "--dependents",
        action="store_true",
        help="also replay every directory whose build reads a named stage",
    )
    parser.add_argument("--diff", action="store_true", help="run diff/run_diff.sh instead (image with stock Frama-C)")
    parser.add_argument("--logs", type=Path, default=Path(tempfile.gettempdir()) / "replay-logs")
    parser.add_argument("--results", type=Path, help="write the results as a JSON list")
    parser.add_argument(
        "--record",
        action="store_true",
        help=f"write the status of every stage replayed to {replays.RECORD}",
    )
    args = parser.parse_args()
    if not args.image:
        args.image = resolve_default_image(args.diff)
    root = ledgerlib.REPO_ROOT
    stages = list(args.stages)
    kind = "differential" if args.diff else "proof"
    if args.record and args.refresh_extracted:
        parser.error("--record is for a run that changes nothing: replay with --refresh-extracted first")
    if args.all:
        stages = sorted(
            directory
            for directory in {f.split("/")[0] for f in ledgerlib.tracked_files(root, "*/rocq/Extract.v")}
            if replays.script_of(root, directory, kind)
        )
    if not stages:
        parser.error("name at least one stage, or pass --all")
    candidates = sorted({f.split("/")[0] for f in ledgerlib.tracked_files(root, "*/rocq/Extract.v")})
    if args.dependents and not args.all:
        theories = theory_directories(root)
        named = set(stages)
        for candidate in candidates:
            if (
                candidate not in named
                and replays.script_of(root, candidate, kind)
                and named & set(needed_directories(root, candidate, theories))
            ):
                stages.append(candidate)
        print("replaying: " + " ".join(stages), flush=True)
    if args.diff:
        # A script that runs both parts is the stage's proof script: it is replayed, and recorded
        # for both kinds, by a run without --diff.
        both = [st for st in stages if replays.script_of(root, st, "proof") == replays.script_of(root, st, kind)]
        for stage in both:
            print(f"not replayed here: {stage} runs its differential part from its proof script", flush=True)
        stages = [st for st in stages if st not in both]
    if args.all:
        # Never skipped silently: a directory with an extraction file and no script of this kind.
        for directory in candidates:
            if directory not in stages and not replays.script_of(root, directory, kind):
                print(f"not replayed: {directory} has no {kind} script", flush=True)
    results = []

    def show(result: dict[str, Any]) -> None:
        results.append(result)
        shown = dict(result)
        if "frama_c" in shown:
            shown["frama_c"] = {"calls": len(result["frama_c"]["calls"])}
        print(json.dumps(shown, sort_keys=True), flush=True)

    # A script that creates its own containers copies its results out through the host's shell, and
    # some of them go on when that copy fails. Beside other jobs it has failed; alone it has not. Such
    # scripts are replayed after the others, one at a time.
    located = {st: replays.script_of(root, st, kind) for st in stages}
    alone = [st for st, script in located.items() if script is not None and replays.drives_docker(root, script)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futures = [
            pool.submit(replay, root, stage, args.image, args.timeout, args.refresh_extracted, args.logs, args.diff)
            for stage in stages
            if stage not in alone
        ]
        for future in concurrent.futures.as_completed(futures):
            show(future.result())
    for stage in alone:
        show(replay(root, stage, args.image, args.timeout, args.refresh_extracted, args.logs, args.diff))
    results.sort(key=lambda r: r["stage"])
    if args.results:
        args.results.write_bytes((json.dumps(results, indent=1, sort_keys=True) + "\n").encode("utf-8"))
    if args.record:
        record(root, kind, results, args.image)
    bad = [r["stage"] for r in results if r["status"] != "passed"]
    print(f"{len(results) - len(bad)} of {len(results)} passed" + (f"; not passed: {', '.join(bad)}" if bad else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
