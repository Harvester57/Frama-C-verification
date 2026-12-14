#!/usr/bin/env python3
"""Step 7 Tier 2 of docs/ALIGNMENT_PLAN.md Phase 3: revert one issue's hunks, see which results move back.

    python tools/ledger/ablation_tier2.py stage --tier1 DIR --out DIR2
    python tools/ledger/ablation_tier2.py run --out DIR2 --image framac-dropin-src:local
    python tools/ledger/ablation_tier2.py compare --tier1 DIR --out DIR2 [--record]

`--tier1` is the directory of a Tier 1 run (`ablation.py stage` and `run`) whose record is
`ledger/ablation.json`. `stage` selects the issues, locates their hunks and writes one overlay tar per
issue whose hunks separate; `run` builds and tests them in one offline container; `compare` writes
`ledger/ablation_tier2.json` with `--record`. The rules are in `TIER2_RULES`.
"""

from __future__ import annotations

import argparse
import datetime
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ablation  # noqa: E402

HERE = ablation.HERE
ROOT = ablation.ROOT
SCRIPT = HERE / "ablation_tier2.sh"
RECORD = ROOT / "ledger" / "ablation_tier2.json"
HOOKS = ROOT / "ledger" / "hooks.json"
THRESHOLD = 5
ISSUE = re.compile(r"#(\d{1,4})\b")
FILE_SPAN = re.compile(r"^[\w./{},-]*?(\.(ml|mli|h|c|mlw|mly|mll)|\.\{[\w,]+\}|/dune|^dune)$")
HUNK = re.compile(rb"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@ ?(.*)$")

TIER2_RULES = """\
Fixed before the run, from ledger/ablation.json and the inputs of its Tier 1 run:
- Credit: a classification entry (at the source commit) credits issue N when its text contains #N. An
  issue is selected when it is credited in the entries of at least 5 cases with an output (a log, or a
  generated output whose case it is) that differs from the upstream base at the last Tier 1 step.
- Location: the hook rows of ledger/hooks.json whose issue cell names #N. A code span of a row's upstream
  file cell that names a file is a file; the spans after it, up to the next file, are its functions
  (identifier before any parenthesis, after the last dot). A file is the changed path (base to last step)
  that ends with the span; no match or more than one is recorded. A hunk of `git diff -U0` from the base
  to the last step, in an upstream file of the issue, is the issue's when the issue names no function for
  that file, or when the hunk's header or changed lines contain one of the names. Files the layers add
  are not reverted.
- Entangled: a hunk of the issue that another issue's row also claims (by the same rule). The issue is
  then recorded as layer-attributed (entangled hunks), with the other issues, and not run. An issue with
  no hook row, or no hunk found, is recorded as such and not run.
- Run: the issue's hunks are reverted in the last step's tree (checked by tree hash), built, and the
  suites of its credited cases are run. A control run of the last step's tree on the union of those suites
  is compared with the Tier 1 logs of the last step.
- Result per credited case, over its outputs (its logs and the generated outputs whose case it is, as
  ablation.COMPARE_RULES defines them): back (all equal the base's, Tier 1 step 0), kept (all equal the
  last step's) or other. Collateral: the other outputs of the suites run that differ from the last
  step's; collateral_cram: the cram tests (ablation.COMPARE_RULES) whose output differs from the
  control's.
- Archives are unpacked with their members' times set to the time of unpacking, as in Tier 1.
  plugins_lost and plugins_added compare a variant's installed plug-ins with the control's."""


# ---------------------------------------------------------------- inputs


def entries(data: dict[str, Any]) -> list[tuple[str, str]]:
    """(case key, entry text) of a classification file, read as written (see ablation.COMPARE_RULES)."""
    if "classified_diffs" in data:
        return [(ablation.key_of(e["log"])[0], json.dumps(e)) for e in data["classified_diffs"]]
    if "soundness_fixes" in data or "precision_diffs" in data:
        return [
            (k, json.dumps(v)) for sec in ("soundness_fixes", "precision_diffs") for k, v in data.get(sec, {}).items()
        ]
    return [(k, json.dumps(v)) for k, v in data.items()]


def credits(dropin: Path) -> dict[int, dict[str, list[str]]]:
    """issue -> case key -> layers whose entry for that case names the issue."""
    out: dict[int, dict[str, list[str]]] = {}
    for f in sorted(dropin.glob("*/ptests_classification.json")):
        layer = f.parent.name
        for key, text in entries(json.loads(f.read_text(encoding="utf-8"))):
            for n in sorted({int(i) for i in ISSUE.findall(text)}):
                out.setdefault(n, {}).setdefault(key, []).append(layer)
    return out


def expand(span: str) -> list[str]:
    m = re.search(r"\{([^}]+)\}", span)
    if not m:
        return [span]
    return [x for alt in m.group(1).split(",") for x in expand(span[: m.start()] + alt.strip() + span[m.end() :])]


def ident(span: str) -> str | None:
    head = span.split("(", 1)[0].strip()
    names = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", head.rsplit(".", 1)[-1] if "." in head else head)
    return names[-1] if names else None


def parse_cell(cell: str) -> list[tuple[str, list[str]]]:
    """[(file span, [function names])] of an upstream-file cell."""
    files: list[tuple[str, list[str]]] = []
    group: list[tuple[str, list[str]]] = []
    for span in re.findall(r"`([^`]+)`", cell):
        span = span.strip()
        if FILE_SPAN.match(span):
            group = [(f, []) for f in expand(span)]
            files.extend(group)
        elif group:
            name = ident(span)
            for _, fns in group:
                if name and name not in fns:
                    fns.append(name)
    return files


def hook_rows(hooks: dict[str, Any]) -> list[dict[str, Any]]:
    rows = []
    for t in hooks["tables"]:
        cols = t["columns"]
        icols = [i for i, c in enumerate(cols) if "Issue" in c]
        fcols = [i for i, c in enumerate(cols) if "Upstream" in c or c == "Files" or "share/libc" in c]
        if not icols or not fcols:
            continue
        for r in t["rows"]:
            issues = {int(n) for i in icols for n in ISSUE.findall(r[i])}
            files = [pf for i in fcols for pf in parse_cell(r[i])]
            if issues and files:
                rows.append({"table": t["id"], "layer": t["layer"], "issues": sorted(issues), "files": files})
    return rows


def split_lines(data: bytes) -> list[bytes]:
    parts = data.split(b"\n")
    lines = [p + b"\n" for p in parts[:-1]]
    return lines + ([parts[-1]] if parts[-1] else [])


def hunks(clone: Path, base_tree: str, final_tree: str, path: str) -> list[dict[str, Any]]:
    raw = ablation.git(
        clone, "diff", "-U0", "--no-color", "--no-ext-diff", base_tree, final_tree, "--", path, binary=True
    )
    out: list[dict[str, Any]] = []
    for ln in raw.split(b"\n"):
        m = HUNK.match(ln)
        if m:
            o, ol, n, nl, header = m.groups()
            out.append(
                {
                    "old": (int(o), 1 if ol is None else int(ol)),
                    "new": (int(n), 1 if nl is None else int(nl)),
                    "text": header.decode("utf-8", "replace"),
                }
            )
        elif out and ln[:1] in (b"+", b"-") and not ln.startswith((b"+++ ", b"--- ")):
            out[-1]["text"] += "\n" + ln.decode("utf-8", "replace")
    return out


def revert(final: bytes, base: bytes, chosen: list[dict[str, Any]]) -> bytes:
    """`final` with the chosen hunks of the -U0 diff base -> final set back to base."""
    fl, bl = split_lines(final), split_lines(base)
    for h in sorted(chosen, key=lambda h: h["new"][0], reverse=True):
        (o, ol), (n, nl) = h["old"], h["new"]
        ni = n - 1 if nl else n
        oi = o - 1 if ol else o
        fl[ni : ni + nl] = bl[oi : oi + ol]
    return b"".join(fl)


def claims(h: dict[str, Any], functions: list[str]) -> bool:
    if not functions:
        return True
    words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", h["text"]))
    return any(f in words for f in functions)


# ---------------------------------------------------------------- stage


def stage(tier1: Path, out: Path) -> None:
    steps = json.loads((tier1 / "in" / "steps.json").read_text(encoding="utf-8"))
    rec = json.loads(ablation.RECORD.read_text(encoding="utf-8"))
    if rec["target_commit"] != steps["target_commit"] or rec["source_commit"] != steps["source_commit"]:
        raise SystemExit("ledger/ablation.json is not the record of this Tier 1 directory")
    clone, base_tree = tier1 / "tree", steps["base_tree"]
    final_tree = steps["steps"][-1]["tree"]
    if ablation.git(clone, "write-tree").strip() != final_tree:
        raise SystemExit("the Tier 1 clone's index is not the last step's tree")
    generated = rec["final"].get("generated", {}).get("by_key", {})
    changed_final = set(rec["final"]["by_key"]) | {g["case"] for g in generated.values() if g["case"]}
    credit = credits(tier1 / "ver" / "dropin-integration")
    selected = sorted(
        (n for n, ks in credit.items() if len(set(ks) & changed_final) >= THRESHOLD),
        key=lambda n: (-len(set(credit[n]) & changed_final), n),
    )
    rows = hook_rows(json.loads(HOOKS.read_text(encoding="utf-8")))
    changed = [
        ln.split("\t", 1)
        for ln in ablation.git(clone, "diff-tree", "-r", "--name-status", base_tree, final_tree).splitlines()
    ]
    status_of = {p: s for s, p in changed if not p.startswith(ablation.EXCLUDED)}

    def resolve(span: str) -> list[str]:
        return sorted(p for p in status_of if p == span or p.endswith("/" + span))

    hunk_cache: dict[str, list[dict[str, Any]]] = {}

    def file_hunks(path: str) -> list[dict[str, Any]]:
        if path not in hunk_cache:
            hunk_cache[path] = hunks(clone, base_tree, final_tree, path)
        return hunk_cache[path]

    # every row's claim on every hunk, to find entanglement
    claim: dict[tuple[str, int], set[int]] = {}
    for r in rows:
        for span, fns in r["files"]:
            for p in resolve(span):
                if status_of[p] != "M":
                    continue
                for i, h in enumerate(file_hunks(p)):
                    if claims(h, fns):
                        claim.setdefault((p, i), set()).update(r["issues"])

    work_in = out / "in"
    if out.exists():
        shutil.rmtree(out)
    (work_in / "variants").mkdir(parents=True)
    suites_all = sorted(steps["suites"], key=len, reverse=True)

    def suite_of(key: str) -> str:
        return next(s for s in suites_all if key.startswith(s + "/"))

    issues: list[dict[str, Any]] = []
    variants: list[dict[str, Any]] = []
    for n in selected:
        keys = sorted(set(credit[n]) & changed_final)
        entry: dict[str, Any] = {"issue": n, "credited_cases": keys}
        mine = [r for r in rows if n in r["issues"]]
        entry["hook_rows"] = [{"table": r["table"], "layer": r["layer"], "files": r["files"]} for r in mine]
        if not mine:
            entry["status"] = "not located: no hook row"
            issues.append(entry)
            continue
        files: dict[str, list[int]] = {}
        unresolved, added = [], []
        for r in mine:
            for span, fns in r["files"]:
                ps = resolve(span)
                if len(ps) != 1:
                    unresolved.append({"span": span, "matches": ps})
                    continue
                p = ps[0]
                if status_of[p] == "A":
                    added.append(p)
                    continue
                chosen = [i for i, h in enumerate(file_hunks(p)) if claims(h, fns)]
                files.setdefault(p, [])
                files[p] = sorted(set(files[p]) | set(chosen))
        entry["unresolved_spans"], entry["added_files_not_reverted"] = unresolved, sorted(set(added))
        entry["hunks"] = {p: [list(file_hunks(p)[i]["new"]) for i in ix] for p, ix in files.items()}
        others = sorted({o for p, ix in files.items() for i in ix for o in claim.get((p, i), set())} - {n})
        if not any(files.values()):
            entry["status"] = (
                "not located: no hunk names the row's functions"
                if files
                else "not located: the rows name only files the layers add"
                if added
                else "not located: no file of the rows matched a changed path"
            )
        elif others:
            entry["status"] = "layer-attributed (entangled hunks)"
            entry["entangled_with"] = others
            entry["shared_hunks"] = {
                p: [list(file_hunks(p)[i]["new"]) for i in ix if claim.get((p, i), set()) - {n}]
                for p, ix in files.items()
            }
        else:
            entry["status"] = "run"
        issues.append(entry)
        if entry["status"] != "run":
            continue
        # the variant: the last step's tree with the issue's hunks reverted
        paths = sorted(p for p, ix in files.items() if ix)
        for p in paths:
            final = ablation.git(clone, "show", f"{final_tree}:{p}", binary=True)
            base = ablation.git(clone, "show", f"{base_tree}:{p}", binary=True)
            if revert(final, base, file_hunks(p)) != base:
                raise SystemExit(f"{p}: reverting every hunk does not give the base's file")
            (clone / p).write_bytes(revert(final, base, [file_hunks(p)[i] for i in files[p]]))
        ablation.git(clone, "add", "--", *paths)
        tree = ablation.git(clone, "write-tree").strip()
        for p in paths:
            (clone / p).write_bytes(ablation.git(clone, "show", f"{final_tree}:{p}", binary=True))
        ablation.git(clone, "add", "--", *paths)
        if ablation.git(clone, "write-tree").strip() != final_tree:
            raise SystemExit("the clone did not return to the last step's tree")
        v = len(variants) + 1
        with open(work_in / "variants" / f"v{v:02d}.tar", "wb") as f:
            subprocess.run(
                ["git", "-C", str(clone), "archive", "--format=tar", tree, "--", *paths], stdout=f, check=True
            )
        suites = sorted({suite_of(k) for k in keys})
        variants.append({"variant": v, "issue": n, "tree": tree, "files": paths, "suites": suites})
        entry["variant"] = v
        print(f"#{n}: variant {v}, {sum(len(ix) for ix in files.values())} hunks in {len(paths)} files")
    for e in issues:
        if e["status"] != "run":
            print(f"#{e['issue']}: {e['status']}" + (f" with {e['entangled_with']}" if "entangled_with" in e else ""))
    union = sorted({s for v in variants for s in v["suites"]})
    shutil.copyfile(tier1 / "in" / "overlay.tar", work_in / "overlay.tar")
    shutil.copytree(tier1 / "in" / "steps", work_in / "steps")
    (work_in / "tier2.json").write_text(
        json.dumps(
            {
                "tier1": {k: steps[k] for k in ("target", "target_commit", "base", "source_commit", "base_tree")},
                "image": steps["image"],
                "final_tree": final_tree,
                "control_suites": union,
                "selected": selected,
                "issues": issues,
                "variants": variants,
            },
            indent=1,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    shutil.copyfile(SCRIPT, work_in / "ablation_tier2.sh")
    print(f"{len(selected)} issues selected, {len(variants)} to run; control on {len(union)} suites")


# ---------------------------------------------------------------- run


def run(out: Path, image: str) -> int:
    work_in, work_out = out / "in", out / "out"
    for f in ("ablation_tier2.sh", "tier2.json"):
        if b"\r" in (work_in / f).read_bytes():
            raise SystemExit(f"{f} has CR bytes")
    if work_out.exists():
        shutil.rmtree(work_out)
    work_out.mkdir(parents=True)
    name = f"ablation-tier2-{int(time.time())}"
    try:
        subprocess.run(
            ["docker", "create", "--network=none", "--name", name, image, "bash", "/tmp/work/ablation_tier2.sh"],
            check=True,
            capture_output=True,
        )
        subprocess.run(["docker", "cp", str(work_in), f"{name}:/tmp/work"], check=True)
        start = time.time()
        with open(out / "console.txt", "w", encoding="utf-8") as console:
            rc = subprocess.run(["docker", "start", "-a", name], stdout=console, stderr=subprocess.STDOUT).returncode
        subprocess.run(["docker", "cp", f"{name}:/tmp/out/.", str(work_out)], check=False)
    finally:
        subprocess.run(["docker", "rm", "-f", name], capture_output=True)
    meta = {
        "image": image,
        "container_exit": rc,
        "seconds": round(time.time() - start, 1),
        "taken_on": datetime.date.today().isoformat(),
    }
    (work_out / "run.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    status = (work_out / "status.txt").read_text().strip() if (work_out / "status.txt").exists() else "no status"
    print(f"container exit {rc} after {meta['seconds']} s: {status}")
    return 0 if status == "done" else 1


# ---------------------------------------------------------------- compare


def compare(tier1: Path, out: Path) -> dict[str, Any]:
    t2 = json.loads((out / "in" / "tier2.json").read_text(encoding="utf-8"))
    work_out = out / "out"
    ran = {
        r["variant"]: r
        for r in (json.loads(ln) for ln in (work_out / "variants.jsonl").read_text(encoding="utf-8").splitlines() if ln)
    }

    base_tree = t2["tier1"]["base_tree"]
    oracles = ablation.oracle_paths(ablation.git(tier1 / "tree", "ls-tree", "-r", "--name-only", base_tree).split("\n"))

    def hashes(path: Path, absent: Path) -> dict[str, str]:
        """Digests of a run's outputs: each case's logs, and each generated output (ablation.read_generated)."""
        logs = {k: ablation.digest(v) for k, v in ablation.read_logs(path).items()}
        return {**logs, **ablation.read_generated(path, absent, oracles)}

    t1 = tier1 / "out"
    base = hashes(t1 / "logs0.tgz", t1 / "absent0.txt")
    last_step = max(int(p.name[4:-4]) for p in t1.glob("logs*.tgz"))
    final = hashes(t1 / f"logs{last_step}.tgz", t1 / f"absent{last_step}.txt")

    def outputs(case: str, *runs: dict[str, str]) -> list[str]:
        """A case's outputs: its logs, and the generated outputs whose case it is."""
        gens = {g for h in runs for g in h if g != case and ablation.case_of_generated(g) == case}
        return [case, *sorted(gens)]

    def plugins(v: int) -> set[str] | None:
        p = work_out / f"plugins_v{v}.txt"
        return set(p.read_text(encoding="utf-8").split()) if p.exists() else None

    def cram(v: int) -> dict[str, str]:
        p = work_out / f"ptests_v{v}.log"
        return ablation.ptests_report(p.read_text(encoding="utf-8", errors="replace"))["cram"] if p.exists() else {}

    control_cram = cram(0)

    control: dict[str, Any] = {"status": ran.get(0, {}).get("status", "not run")}
    control_plugins = plugins(0)
    if control_plugins is not None:
        control["installed_plugins"] = len(control_plugins)
    if control["status"] == "ran":
        c = hashes(work_out / "logs_v00.tgz", work_out / "absent_v0.txt")
        control["outputs"] = len(c)
        control["differ_from_tier1_last_step"] = sorted(k for k in c if c[k] != final.get(k))
        control["missing"] = sorted(
            k for k in final if k not in c and any(k.startswith(s + "/") for s in t2["control_suites"])
        )
    results = []
    for e in t2["issues"]:
        r = {k: v for k, v in e.items() if k not in ("hook_rows",)}
        v = e.get("variant")
        if v is not None:
            row = ran.get(v, {"status": "not reached"})
            r["run"] = {k: row[k] for k in row if k not in ("variant", "issue")}
            mine_plugins = plugins(v)
            if mine_plugins is not None and control_plugins is not None:
                r["run"]["plugins_lost"] = sorted(control_plugins - mine_plugins)
                r["run"]["plugins_added"] = sorted(mine_plugins - control_plugins)
            if row.get("status") == "ran":
                h = hashes(work_out / f"logs_v{v:02d}.tgz", work_out / f"absent_v{v}.txt")
                verdict = {}
                mine: set[str] = set()
                for k in e["credited_cases"]:
                    outs = outputs(k, h, base, final)
                    mine |= set(outs)
                    verdict[k] = (
                        "back"
                        if all(h.get(o) == base.get(o) for o in outs)
                        else "kept"
                        if all(h.get(o) == final.get(o) for o in outs)
                        else "other"
                    )
                r["cases"] = verdict
                r["back"] = sum(x == "back" for x in verdict.values())
                r["kept"] = sum(x == "kept" for x in verdict.values())
                r["other"] = sum(x == "other" for x in verdict.values())
                r["collateral"] = sorted(k for k in h if k not in mine and h[k] != final.get(k))
                mine_cram = cram(v)
                r["collateral_cram"] = sorted(
                    k for k in mine_cram.keys() | control_cram.keys() if mine_cram.get(k) != control_cram.get(k)
                )
        results.append(r)
    run_meta = (
        json.loads((work_out / "run.json").read_text(encoding="utf-8")) if (work_out / "run.json").exists() else {}
    )
    return {
        "schema": 1,
        "taken_on": run_meta.get("taken_on"),
        "rules": TIER2_RULES,
        "threshold": THRESHOLD,
        "image": t2["image"],
        **t2["tier1"],
        "final_tree": t2["final_tree"],
        "control": control,
        "issues": results,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["stage", "run", "compare"])
    ap.add_argument("--tier1", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--image", default="framac-dropin-src:local")
    ap.add_argument("--record", action="store_true")
    a = ap.parse_args()
    if a.command == "stage":
        if a.tier1 is None:
            raise SystemExit("--tier1 is required")
        stage(a.tier1, a.out)
        return 0
    if a.command == "run":
        return run(a.out, a.image)
    if a.tier1 is None:
        raise SystemExit("--tier1 is required")
    result = compare(a.tier1, a.out)
    for r in result["issues"]:
        extra = (
            f" back {r['back']} kept {r['kept']} other {r['other']} collateral {len(r['collateral'])}"
            if "back" in r
            else ""
        )
        print(f"#{r['issue']:<4} {r['status']}{extra}")
    print("control:", {k: (len(v) if isinstance(v, list) else v) for k, v in result["control"].items()})
    text = json.dumps(result, indent=1) + "\n"
    (out_file := a.out / "out" / "compare.json").write_text(text, encoding="utf-8", newline="\n")
    if a.record:
        RECORD.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {RECORD.relative_to(ROOT).as_posix()}")
    else:
        print(f"wrote {out_file}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
