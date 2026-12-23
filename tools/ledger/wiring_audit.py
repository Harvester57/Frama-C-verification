#!/usr/bin/env python3
"""Run `wiring_audit.ml` offline: on its fixtures, or on a build of the verified fork.

    python tools/ledger/wiring_audit.py fixtures --image framac-dropin-src:local
    python tools/ledger/wiring_audit.py fork --fork ../frama-c-verified --image framac-dropin-src:local

`fixtures` compiles the audit and the files of `tests/wiring_fixtures/` in a container created with
`--network=none`, runs the audit on them and compares what it reports inside each top-level value
with `expected.json`. `fork` packs the fork's working tree (tracked files as they are on disk),
builds it in such a container, runs the audit over the typed trees of the build and writes
`ledger/wiring_audit.json`, keyed by the content digest of the fork's manifest.

Containers follow AGENTS.md Section 2: no bind mount, inputs copied in, a writable copy inside.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import subprocess
import sys
import tarfile
import time
from pathlib import Path
from typing import Any

import ledgerlib

HERE = Path(__file__).resolve().parent
AUDIT = HERE / "wiring_audit.ml"
FIXTURES = HERE / "tests" / "wiring_fixtures"
REPORT = "ledger/wiring_audit.json"
MANIFEST = "verified/VERIFIED_MANIFEST.json"
# Compilation order of the fixtures: the stand-ins for extracted modules first.
FIXTURE_ORDER = ("z", "cil_core_rocq", "rte_core_rocq", "specialized_plugins_core_rocq", "cases")

_BUILD_AUDIT = (
    "opam exec -- ocamlfind ocamlopt -package compiler-libs.common -linkpkg wiring_audit.ml -o wiring_audit "
    "> audit_build.log 2>&1 || { head -80 audit_build.log; exit 91; }"
)

_FIXTURES = rf"""
set -u
cp -r /tmp/src /tmp/w && cd /tmp/w || exit 90
{_BUILD_AUDIT}
cd wiring_fixtures || exit 90
for f in {" ".join(FIXTURE_ORDER)}; do
  opam exec -- ocamlfind ocamlc -bin-annot -w -a -c $f.ml || exit 92
done
ls *.cmt > cmts.txt
../wiring_audit --out /tmp/w/report.json --cmt-list cmts.txt || exit 93
"""

_FORK = r"""
set -u
mkdir -p /tmp/w /tmp/work && cp /tmp/src/wiring_audit.ml /tmp/src/patched_added.txt /tmp/w/ && cd /tmp/w || exit 90
BUILD_AUDIT
tar -xf /tmp/src/src.tar -C /tmp/work && cd /tmp/work || exit 90
opam exec -- python3 verified/scripts/audit_manifest.py > /tmp/w/audit.log 2>&1 || { tail -5 /tmp/w/audit.log; exit 94; }
opam exec -- dune build @install > /tmp/w/build.log 2>&1 || { tail -40 /tmp/w/build.log; exit 95; }
cd _build/default || exit 90
find . -name '*.cmt' -not -path '*/.ppx/*' | sed 's|^\./||' | sort > /tmp/w/cmts.txt
/tmp/w/wiring_audit --out /tmp/w/report.json --cmt-list /tmp/w/cmts.txt --patched-added /tmp/w/patched_added.txt || exit 93
wc -l < /tmp/w/cmts.txt > /tmp/w/cmt_count.txt
find /tmp/work -name '*.ml' -not -path '*/_build/*' | wc -l > /tmp/w/ml_count.txt
"""


def unread(report: dict[str, Any]) -> list[str]:
    """Why a report cannot be used: a typed tree the audit could not read, or none read at all."""
    problems = [f"unreadable typed tree: {item}" for item in report["unreadable"][:5]]
    if len(report["unreadable"]) > 5:
        problems.append(f"... and {len(report['unreadable']) - 5} more unreadable typed trees")
    if not report["implementations_read"]:
        problems.append("the audit read no implementation")
    return problems


def run(command: list[str], **kw: Any) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", **kw)


def offline(
    image: str, sources: dict[str, Path | bytes], script: str, wanted: list[str]
) -> tuple[int, str, dict[str, bytes]]:
    """Run `script` in a container without network; `sources` land in /tmp/src, `wanted` come back from /tmp/w."""
    created = run(["docker", "create", "--network=none", "--entrypoint", "bash", image, "-lc", script])
    if created.returncode != 0:
        return 2, created.stderr[-400:], {}
    container = created.stdout.strip()
    try:
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w") as tar:
            for name, source in sorted(sources.items()):
                data = source if isinstance(source, bytes) else source.read_bytes()
                info = tarfile.TarInfo(f"src/{name}")
                info.size = len(data)
                info.mode = 0o644
                info.mtime = int(time.time())
                tar.addfile(info, io.BytesIO(data))
        copied = subprocess.run(
            ["docker", "cp", "-", f"{container}:/tmp"], input=packed.getvalue(), capture_output=True
        )
        if copied.returncode != 0:
            return 2, copied.stderr.decode("utf-8", "replace")[-400:], {}
        ran = subprocess.run(["docker", "start", "-a", container], capture_output=True)
        log = (ran.stdout + ran.stderr).decode("utf-8", errors="replace")
        found: dict[str, bytes] = {}
        for name in wanted:
            got = subprocess.run(["docker", "cp", f"{container}:/tmp/w/{name}", "-"], capture_output=True)
            if got.returncode == 0:
                with tarfile.open(fileobj=io.BytesIO(got.stdout)) as tar:
                    member = tar.extractfile(tar.getmembers()[0])
                    if member is not None:
                        found[name] = member.read()
        return ran.returncode, log, found
    finally:
        run(["docker", "rm", "-f", container])


def by_value(report: dict[str, Any], source: str) -> tuple[dict[str, list[str]], dict[str, dict[str, int]]]:
    """Rules reported inside each top-level value of one source file, and the result origins of its adapters."""
    rules: dict[str, set[str]] = {}
    for site in report["sites"]:
        if site["file"].endswith(source):
            rules.setdefault(site["inside"], set()).add(site["rule"])
    results = {
        value["value"]: {"core": value["results_core"], "native": value["results_native"]}
        for value in report["values_calling_a_core"]
        if value["file"].endswith(source)
    }
    return {name: sorted(found) for name, found in rules.items()}, results


def run_sources(image: str, modules: dict[str, str], order: tuple[str, ...]) -> tuple[list[str], dict[str, Any]]:
    """Compile and audit synthetic `.ml` modules offline inside `image` (`--network=none`)."""
    sources: dict[str, Path | bytes] = {"wiring_audit.ml": AUDIT}
    for name in order:
        sources[f"wiring_fixtures/{name}.ml"] = modules[name].encode("utf-8")
    script = rf"""
set -u
cp -r /tmp/src /tmp/w && cd /tmp/w || exit 90
{_BUILD_AUDIT}
cd wiring_fixtures || exit 90
for f in {" ".join(order)}; do
  opam exec -- ocamlfind ocamlc -bin-annot -w -a -c $f.ml || exit 92
done
ls *.cmt > cmts.txt
../wiring_audit --out /tmp/w/report.json --cmt-list cmts.txt || exit 93
"""
    code, log, found = offline(image, sources, script, ["report.json"])
    if code != 0 or "report.json" not in found:
        return [f"the audit did not run (exit {code}): {log[-1500:]}"], {}
    report = json.loads(found["report.json"])
    return unread(report), report


def run_fixtures(image: str) -> tuple[list[str], dict[str, Any]]:
    """Differences between what the audit reports on the fixtures and `expected.json` (none: they agree)."""
    sources: dict[str, Path | bytes] = {"wiring_audit.ml": AUDIT}
    sources.update({f"wiring_fixtures/{name}.ml": FIXTURES / f"{name}.ml" for name in FIXTURE_ORDER})
    code, log, found = offline(image, sources, _FIXTURES, ["report.json"])
    if code != 0 or "report.json" not in found:
        return [f"the audit did not run (exit {code}): {log[-1500:]}"], {}
    report = json.loads(found["report.json"])
    expected = json.loads(ledgerlib.read_text(FIXTURES / "expected.json"))
    rules, results = by_value(report, "cases.ml")
    problems = unread(report)
    for name, wanted in expected["sites"].items():
        if rules.get(name, []) != sorted(wanted):
            problems.append(f"{name}: reports {rules.get(name, [])}, expected {sorted(wanted)}")
    for name in sorted(set(rules) - set(expected["sites"])):
        problems.append(f"{name}: reports {rules[name]}, not expected")
    for name, wanted in expected["results"].items():
        if results.get(name) != wanted:
            problems.append(f"{name}: results {results.get(name)}, expected {wanted}")
    counted = {
        (call["inside"], call["callee"]): {"sites": call["sites"], "references": call["references"]}
        for call in report["core_calls"]
        if call["file"].endswith("cases.ml")
    }
    named: dict[tuple[str, str], list[str]] = {}
    for site in report["sites"]:
        if site["file"].endswith("cases.ml"):
            named.setdefault((site["inside"], site["rule"]), []).extend(a["callee"] for a in site["applications"])
    for name, rules_wanted in expected["applications"].items():
        for rule, wanted in rules_wanted.items():
            if sorted(named.get((name, rule), [])) != sorted(wanted):
                problems.append(
                    f"{name}: {rule} names {sorted(named.get((name, rule), []))}, expected {sorted(wanted)}"
                )
    for name, callees in expected["references"].items():
        for callee, wanted in callees.items():
            if counted.get((name, callee)) != wanted:
                problems.append(f"{name}: counts {counted.get((name, callee))} for {callee}, expected {wanted}")
    return problems, report


def fork_checkout(fork: Path) -> dict[str, Any]:
    """Which commit of the fork a measurement reads, and whether its tracked files differ from it.

    `origin_verified_main` is the remote-tracking branch as this checkout last fetched it (no fetch
    is made here); the measurement is of the published branch only when it equals `commit` and
    `tracked_changes` is 0.
    """
    head = run(["git", "-C", str(fork), "rev-parse", "HEAD"])
    origin = run(["git", "-C", str(fork), "rev-parse", "--verify", "--quiet", "refs/remotes/origin/verified-main"])
    status = run(["git", "-C", str(fork), "status", "--porcelain", "--untracked-files=no"])
    if head.returncode != 0 or status.returncode != 0:
        raise SystemExit(f"{fork} is not a git checkout: {head.stderr.strip()[:200]}")
    return {
        "commit": head.stdout.strip(),
        "tracked_changes": sum(1 for line in status.stdout.splitlines() if line.strip()),
        "origin_verified_main": origin.stdout.strip() if origin.returncode == 0 else "",
    }


def pack(fork: Path, *paths: str) -> tuple[bytes, int]:
    """The fork's working tree as a tar archive: tracked files as on disk, modes of the git index.

    With `paths`, only the tracked files under them (used for a directory of this repository)."""
    listed = run(["git", "-C", str(fork), "ls-files", "-s", "-z", "--", *paths]).stdout.split("\0")
    packed = io.BytesIO()
    count = 0
    with tarfile.open(fileobj=packed, mode="w") as tar:
        for item in listed:
            if not item:
                continue
            meta, path = item.split("\t", 1)
            source = fork / path
            if not source.is_file():
                continue
            data = source.read_bytes()
            info = tarfile.TarInfo(path)
            info.size = len(data)
            info.mode = int(meta.split()[0][-3:], 8)
            info.mtime = int(time.time())
            tar.addfile(info, io.BytesIO(data))
            count += 1
    return packed.getvalue(), count


def manifest_digest(fork: Path) -> str:
    """The digest `verified/scripts/coverage_instrument.py digest` prints: manifest files and patched files."""
    manifest = json.loads((fork / MANIFEST).read_text(encoding="utf-8"))
    digest = hashlib.sha256()
    for entry in sorted(manifest["files"], key=lambda e: e["path"]):
        digest.update(f"{entry['path']}\0{entry['sha256']}\n".encode())
    for layer in sorted(manifest.get("patched_upstream_files", {})):
        for path in sorted(manifest["patched_upstream_files"][layer]):
            content = (fork / path).read_bytes().replace(b"\r\n", b"\n")
            digest.update(f"{layer}\0{path}\0{hashlib.sha256(content).hexdigest()}\n".encode())
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description="Run wiring_audit.ml offline, on its fixtures or on the fork.")
    parser.add_argument("command", choices=("fixtures", "fork"))
    parser.add_argument("--image", required=True)
    parser.add_argument("--fork", type=Path, default=ledgerlib.REPO_ROOT.parent / "frama-c-verified")
    parser.add_argument("--out", type=Path, default=ledgerlib.REPO_ROOT / REPORT)
    parser.add_argument("--raw", type=Path, default=None, help="also write the audit's own report here")
    parser.add_argument("--report", type=Path, default=None, help="reduce this report of an earlier run: no build")
    args = parser.parse_args()
    if args.command == "fixtures":
        problems, report = run_fixtures(args.image)
        for problem in problems:
            print(problem)
        if args.raw and report:
            args.raw.write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8", newline="\n")
        print(
            "fixtures: the audit agrees with expected.json"
            if not problems
            else f"fixtures: {len(problems)} differences"
        )
        return 1 if problems else 0
    image = run(["docker", "image", "inspect", "--format", "{{.Id}}", args.image]).stdout.strip()
    if not image.startswith("sha256:"):
        print(f"no such image: {args.image}")
        return 1
    if args.report:
        import wiring

        report = json.loads(args.report.read_text(encoding="utf-8"))
        if unread(report):
            print("\n".join(unread(report)))
            return 1
        result = wiring.summarize(report, args.fork, manifest_digest(args.fork), image)
        result["fork_checkout"] = fork_checkout(args.fork)
        ledgerlib.write_text(args.out, ledgerlib.dump_json(result))
        print(f"wrote {args.out}")
        return 0
    import wiring  # the post-processing lives with the ledger code: it needs the manifest and the stages

    manifest = json.loads((args.fork / MANIFEST).read_text(encoding="utf-8"))
    _, changed = wiring.fork_changes(args.fork, manifest["upstream_base_commit"])
    patched_added = "".join(
        f"{path}\t{','.join(str(n) for n in sorted(lines))}\n"
        for path, lines in sorted(changed.items())
        if path.endswith(".ml")
    ).encode("utf-8")
    checkout = fork_checkout(args.fork)
    archive, count = pack(args.fork)
    print(f"packed {count} files of {args.fork}", flush=True)
    script = _FORK.replace("BUILD_AUDIT", _BUILD_AUDIT)
    sources: dict[str, Path | bytes] = {
        "wiring_audit.ml": AUDIT,
        "patched_added.txt": patched_added,
        "src.tar": archive,
    }
    code, log, found = offline(args.image, sources, script, ["report.json", "cmt_count.txt", "ml_count.txt"])
    if code != 0 or "report.json" not in found:
        print(f"the audit did not run (exit {code}): {log[-2500:]}")
        return 1
    if args.raw:
        args.raw.write_bytes(found["report.json"])
    report = json.loads(found["report.json"])
    print(
        f"typed trees listed: {found.get('cmt_count.txt', b'?').decode().strip()}; "
        f"implementations read: {report['implementations_read']}; "
        f".ml files in the tree: {found.get('ml_count.txt', b'?').decode().strip()}",
        flush=True,
    )
    problems = unread(report)
    if problems:
        # A record of what the audit could not read would read as "nothing flagged".
        print("\n".join(problems))
        print("no record written")
        return 1
    result = wiring.summarize(report, args.fork, manifest_digest(args.fork), image)
    if fork_checkout(args.fork) != checkout:
        print("the fork checkout changed while the audit ran; no record written")
        return 1
    result["fork_checkout"] = checkout
    ledgerlib.write_text(args.out, ledgerlib.dump_json(result))
    print(f"wrote {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
