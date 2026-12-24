#!/usr/bin/env python3
"""Step 7 Tier 1 of docs/ALIGNMENT_PLAN.md Phase 3: which patch layer changes which Frama-C test result.

    python tools/ledger/ablation.py stage --fork ../frama-c-verified --image framac-dropin-src:local --out DIR
    python tools/ledger/ablation.py run --out DIR --image framac-dropin-src:local
    python tools/ledger/ablation.py compare --out DIR [--record]

`stage` reads the fork's manifest at `--target` (default verified-main): its upstream base and the
commit of this repository its layers were synced from. In a scratch clone of the fork, at the upstream
base, it builds the cumulative steps: step k adds patch layer k, in the order of the fork's
`sync_from_verification.apply_upstream_patches` (its own apply functions, the patches of this
repository at the source commit, and the layer's added files from the target, chosen by the manifest's
`layer`); the last step adds the built-in verified_eva_domains plugin, which is not a patch layer. The
last tree must equal the target's outside `EXCLUDED` (it is checked). Each step's changed files are
written as an overlay tar, checked again by tree hash in the container. The suites are those of the
fork's `run_fork_assessment.py` less `EXCLUDED_SUITES`.

`run` executes ablation_tier1.sh in one container created with `--network=none` (AGENTS.md Section 2:
inputs copied in, outputs copied out, container removed): upstream base, then each step, each built and
tested, the result logs kept.

`compare` reads those logs; its rules are in `COMPARE_RULES`. `--record` writes `ledger/ablation.json`.
"""

from __future__ import annotations

import argparse
import ast
import datetime
import hashlib
import importlib.util
import io
import json
import re
import shutil
import subprocess
import sys
import tarfile
import time
from collections.abc import Iterable
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRIPT = HERE / "ablation_tier1.sh"
RECORD = ROOT / "ledger" / "ablation.json"
SRC_IN_IMAGE = "/home/opam/frama-c"
EXCLUDED = (
    "verified/",
    ".github/",
    "README.md",
    "plugins/wp/share/why3/frama_c_wp/membytes_be.mlw",
    "plugins/wp/share/why3/frama_c_wp/membytes_le.mlw",
)
EXCLUDED_SUITES = {
    "plugins/wp/tests/wp_manual": "its only test, manual.i, is DONTRUN outside config_qualif, so the "
    "default config defines no ptests_config alias there and dune exits 1 when it is named",
}
# Patch layers in the fork's apply order, with the manifest layers whose files they add.
LAYERS = [
    ("kernel_patch", ["kernel"]),
    ("engine_patch", ["engine"]),
    ("non_eva_patch", ["non_eva"]),
    ("v4_patch", ["v4"]),
    ("v5_patch", ["v5"]),
    ("hptmap_kernel_patch", ["hptmap_kernel"]),
    ("v6_patch", ["v6"]),
    ("eva_ext_patch", ["eva_ext"]),
    ("eva_core_v7_patch", ["eva_v7"]),
    ("wp_full_v8_patch", []),
    ("cil_acsl_full_v8_patch", []),
    ("wp_gap_v9_patch", ["wp_gap_v9"]),
    ("eva_gap_v9_patch", ["eva_gap_v9"]),
    ("eva_tail_v10_patch", ["eva_tail_v10"]),
    ("glue_v10_patch", []),
    ("kernel_v11_patch", []),
    ("wp_rte_ks_v12_patch", []),
    ("s1_abstract_interp_v13_patch", []),
    ("s2_eva_domains_v14_patch", []),
    ("s3_kernel_non_eva_v15_patch", []),
    ("s4_eva_ext_gap_v16_patch", []),
    ("tcb_class_b_v17_patch", []),
    ("pipeline_compat_v18_patch", []),
    ("v19_eva_b", []),
    ("v19_parser_kernel_b", []),
    ("v19_wp_eacsl_plugins_b", []),
    ("v20_eacsl", []),
    ("v20_eva_engine", []),
    ("v20_wp", []),
    ("v21_s1_abstract_interp", []),
    ("v21_s2_domains", []),
    ("v21_eva_logic_engine", []),
    ("v21_wp_eacsl_kernel", []),
    ("eva_domains", ["eva_domains"]),
]
COMPARE_RULES = """\
A case is a result log pair (<stem>.res.log, <stem>.err.log) of a result directory; its key is
<suite>/<stem>, or <suite>/<config>/<stem> for result_<config>. Fixed before the run:
- Step 0 (the upstream base) is checked against that commit's oracles in both directions: every log
  against its oracle (<stem>.res.oracle, or a file named as the log as wp_tip keeps them; an absent
  oracle reads as empty, as ptests reads it), and every oracle of a result directory the run produced
  against a log.
- The case set must be the same at every step that ran; any key added or lost is listed.
- delta(k): the keys whose logs differ between step k and the last step before it that ran (named when
  it is not k-1). cumulative(k): the keys whose logs differ between step k and step 0.
- A classification file (dropin-integration/<layer>/ptests_classification.json at the source commit)
  is read as written: kernel_v11's `classified_diffs[].log`, the WP files' `soundness_fixes` and
  `precision_diffs`, the others' top-level keys. first(k) is the set of keys of layer k's file that no
  earlier layer's file holds. For each patch layer, delta(k) is compared with first(k), and the file as a
  whole with cumulative(k); each difference is listed with where the key was changed or credited
  instead. Nothing is edited to fit. The issue numbers an entry names (#N in its text, the rule
  ablation_tier2 credits by) are kept: file_issues per layer, credited_issues per key of `final`.
- A generated output is a file of an oracle directory of the base tree other than the logs' oracles
  (gen_*.c, *.dot, *.csv, ...; not the `dune` files ptests writes there); the result file of the same
  name is kept, or listed as absent when the run did not write it. Its key is <suite>/<file>, or
  <suite>/<config>/<file>. Step 0's are checked against the base's oracles; between steps they are
  compared as the logs are (generated_delta, generated_cumulative). Its case is its name without gen_, up
  to the configuration number, when that is a case of the run; it is credited through that case only.
  An output whose name gives no case of the run is listed under no_case and is neither credited nor
  uncredited.
- ptests' own report is read from each step's log: a `File "<path>"` line names an oracle that differs
  (a log's, keyed as its case; a generated output's; or a cram test, <dir>/<name>.t or
  <dir>/<name>.t/run.t, whose expected output is in the test file), and a `return code` line names a
  case whose command failed. A cram test is keyed by its .t path; its output at a step is the text ptests
  prints for it (none when it passes), compared between steps as the logs are (cram_delta,
  cram_cumulative). At each step the keys ptests reports are set against cumulative, generated_cumulative
  and cram_cumulative together; each difference is listed (reported_not_computed, computed_not_reported).
- files_written_by_the_build lists, per step, the source files that `git status --porcelain` shows with
  a work-tree mark after that step's build and tests: files the build changed or created. The overlay
  and the layer files are staged before the build and are not listed. They are restored before the
  next step is applied.
- The archives are unpacked with their members' times set to the time of unpacking (tar --touch).
  git archive gives every member the second the archive was written, so two steps can carry the same
  time, and dune, which keeps a directory's listing while the directory's time is unchanged, did not
  see a directory a step added. installed_plugins counts the plug-ins dune installed at a step;
  plugins_lost and plugins_added are against step 0.
- build_seconds and ptests_seconds are the wall times of this one run. The steps share one dune build
  directory, so a test whose inputs a step leaves unchanged is not run again; they do not measure a
  layer."""


def written_by_the_build(status: str) -> list[str]:
    """Paths of `git status --porcelain` lines whose work-tree column is set. A line whose only mark is
    in the index column is a file staged before the build (the overlay or a layer file)."""
    return [ln[3:] for ln in status.splitlines() if len(ln) > 3 and ln[1] != " "]


def git(repo: Path | str, *args: str, binary: bool = False) -> Any:
    cmd = ["git", "-C", str(repo), *args]
    if binary:
        b = subprocess.run(cmd, capture_output=True)
        if b.returncode != 0:
            raise SystemExit(f"git {' '.join(args[:4])} failed: {b.stderr[-400:]!r}")
        return b.stdout
    p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
    if p.returncode != 0:
        raise SystemExit(f"git {' '.join(args[:4])} failed: {p.stderr[-400:]}")
    return p.stdout


def image_facts(image: str) -> dict[str, str]:
    image_id = subprocess.run(
        ["docker", "image", "inspect", image, "--format", "{{.Id}}"], capture_output=True, text=True, check=True
    ).stdout.strip()
    name = f"ablation-facts-{int(time.time())}"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                name,
                image,
                "git",
                "-C",
                SRC_IN_IMAGE,
                "rev-parse",
                "HEAD",
            ],
            capture_output=True,
            check=True,
        )
        commit = subprocess.run(
            ["docker", "start", "-a", name], capture_output=True, text=True, check=True
        ).stdout.strip()
    finally:
        subprocess.run(["docker", "rm", "-f", name], capture_output=True)
    return {"name": image, "id": image_id, "commit": commit}


# ---------------------------------------------------------------- stage


def stage(fork: Path, target: str, image: str, out: Path) -> None:
    manifest = json.loads(git(fork, "show", f"{target}:verified/VERIFIED_MANIFEST.json"))
    base, source = manifest["upstream_base_commit"], manifest["source_commit"]
    facts = image_facts(image)
    work_in, tree_dir, tool = out / "in", out / "tree", out / "tool"
    if out.exists():
        shutil.rmtree(out)
    for d in (work_in / "steps", tool, out / "ver"):
        d.mkdir(parents=True)

    # Overlay from the image's tree to the upstream base: added/modified files in overlay.tar,
    # deleted files in overlay_delete.txt (checked by exact git write-tree hash at step 0).
    status = git(fork, "diff", "--no-renames", "--name-status", facts["commit"], base).splitlines()
    bad = [s for s in status if not s.startswith(("A\t", "M\t", "D\t"))]
    if bad:
        raise SystemExit(f"unexpected diff status between image and upstream base: {bad[:5]}")
    add_mod = [s.split("\t", 1)[1] for s in status if s.startswith(("A\t", "M\t"))]
    deleted = [s.split("\t", 1)[1] for s in status if s.startswith("D\t")]
    names = add_mod + deleted
    (work_in / "overlay_delete.txt").write_text(
        ("\n".join(deleted) + "\n") if deleted else "", encoding="utf-8", newline="\n"
    )
    if add_mod:
        # Build overlay.tar directly via git ls-tree + git show instead of `git archive`
        # so paths marked `export-ignore` in Frama-C's .gitattributes (e.g. /doc/**) are kept.
        modes: dict[str, int] = {}
        for line in git(fork, "ls-tree", "-r", base, "--", *add_mod).splitlines():
            meta, path = line.split("\t", 1)
            modes[path] = 0o755 if meta.split()[0] == "100755" else 0o644
        with tarfile.open(work_in / "overlay.tar", "w") as tf:
            for path in add_mod:
                blob = git(fork, "show", f"{base}:{path}", binary=True)
                ti = tarfile.TarInfo(name=path)
                ti.size = len(blob)
                ti.mode = modes.get(path, 0o644)
                tf.addfile(ti, io.BytesIO(blob))
    else:
        (work_in / "overlay.tar").write_bytes(b"")
    base_tree = git(fork, "rev-parse", f"{base}^{{tree}}").strip()

    # Suites of the fork's assessment.
    src = git(fork, "show", f"{target}:verified/scripts/run_fork_assessment.py")
    suites = next(
        ast.literal_eval(n.value)
        for n in ast.parse(src).body
        if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "PTESTS_SUITES"
    )
    kept = [s for s in suites if s not in EXCLUDED_SUITES]
    (work_in / "suites.txt").write_text("\n".join(kept) + "\n", encoding="utf-8", newline="\n")

    # Scratch clone at the base; patches at the source commit; the target's sync script.
    subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(fork), str(tree_dir)], check=True)
    git(tree_dir, "config", "core.autocrlf", "false")
    git(tree_dir, "config", "core.filemode", "false")
    git(tree_dir, "checkout", "-q", base)
    archive = git(ROOT, "archive", "--format=tar", source, "dropin-integration", binary=True)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tf:
        tf.extractall(out / "ver", filter="data")
    (tool / "sync_from_verification.py").write_text(
        git(fork, "show", f"{target}:verified/scripts/sync_from_verification.py"), encoding="utf-8", newline="\n"
    )
    spec = importlib.util.spec_from_file_location("fork_sync", tool / "sync_from_verification.py")
    if spec is None or spec.loader is None:
        raise SystemExit("cannot load the fork's sync_from_verification.py")
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    ver, di = out / "ver", out / "ver" / "dropin-integration"

    created = set()
    for p in di.rglob("*.patch"):
        created |= set(
            re.findall(
                r"^diff --git a/(\S+) b/\S+\nnew file mode", p.read_text(encoding="utf-8", errors="replace"), flags=re.M
            )
        )
    if git(fork, "diff", "--name-only", "--diff-filter=DRT", base, target).split():
        raise SystemExit("the target deletes or renames upstream files")
    added = git(fork, "diff", "--name-only", "--diff-filter=A", base, target).split("\n")
    cores = [a for a in added if a and not a.startswith(EXCLUDED) and a not in created]
    by_path = {f["path"]: f["layer"] for f in manifest["files"]}
    dirs: dict[str, set[str]] = {}
    for path, layer in by_path.items():
        dirs.setdefault(path.rsplit("/", 1)[0], set()).add(layer)

    def layer_of(path: str) -> str | None:
        if path in by_path:
            return by_path[path]
        parts = path.split("/")
        for n in range(len(parts) - 1, 1, -1):
            prefix = "/".join(parts[:n])
            found = {lay for d, ls in dirs.items() if d == prefix or d.startswith(prefix + "/") for lay in ls}
            if found:
                return found.pop() if len(found) == 1 else None
        return None

    core_layer = {c: layer_of(c) for c in cores}
    if None in core_layer.values():
        raise SystemExit(
            f"added files of no single manifest layer: {[c for c, lay in core_layer.items() if lay is None]}"
        )
    placed = {lay for _, ls in LAYERS for lay in ls}
    unplaced = sorted({lay for lay in core_layer.values() if lay} - placed)
    if unplaced:
        raise SystemExit(f"manifest layers placed in no step: {unplaced}")

    def patches(sub: str, names: list[str]) -> list[Path]:
        return [di / sub / "patches" / f"{n}.patch" for n in names]

    def v9b(root: Path) -> None:
        dune = root / "src" / "lib" / "dune"
        txt = dune.read_text(encoding="utf-8")
        if "frama-c.verified_eva_gap_cores" not in txt:
            m = list(re.finditer(r"\(re_export frama-c\.verified_[^\n)]+\)", txt))
            if not m:
                raise SystemExit("no re_export form in src/lib/dune")
            sync.write_lf(dune, txt[: m[-1].end()] + " (re_export frama-c.verified_eva_gap_cores)" + txt[m[-1].end() :])
        sync.apply_patch_list(
            patches("eva_gap_v9_patch", [s for s in sync.EVA_GAP_V9_SUBPATCHES if s != "lib_reexport"]), root
        )

    apply = {
        "kernel_patch": lambda r: sync.apply_patch_list([di / "kernel_patch" / "verified-kernel.patch"], r),
        "engine_patch": lambda r: sync.apply_patch_list([di / "engine_patch" / "verified-engine.patch"], r),
        "non_eva_patch": lambda r: sync.apply_patch_list([di / "non_eva_patch" / "verified-non-eva.patch"], r),
        "v4_patch": lambda r: sync.apply_patch_list(patches("v4_patch", sync.V4_SUBPATCHES), r),
        "v5_patch": lambda r: sync.apply_patch_list(patches("v5_patch", sync.V5_SUBPATCHES), r),
        "hptmap_kernel_patch": lambda r: sync.apply_hptmap_kernel_patches(ver, r),
        "v6_patch": lambda r: sync.apply_v6_patches(ver, r),
        "eva_ext_patch": lambda r: sync.apply_eva_ext_patches(ver, r),
        "eva_core_v7_patch": lambda r: sync.apply_eva_core_v7_patches(ver, r),
        "wp_full_v8_patch": lambda r: sync.apply_patch_list(patches("wp_full_v8_patch", sync.WP_FULL_V8_SUBPATCHES), r),
        "cil_acsl_full_v8_patch": lambda r: sync.apply_patch_list(
            patches("cil_acsl_full_v8_patch", sync.CIL_ACSL_FULL_V8_SUBPATCHES), r
        ),
        "wp_gap_v9_patch": lambda r: sync.apply_patch_list(patches("wp_gap_v9_patch", sync.WP_GAP_V9_SUBPATCHES), r),
        "eva_gap_v9_patch": v9b,
        "eva_tail_v10_patch": lambda r: sync.apply_v10_patches(ver, r),
        "glue_v10_patch": lambda r: sync.apply_v10b_patches(ver, r),
        "kernel_v11_patch": lambda r: sync.apply_v11_patches(ver, r),
        "eva_domains": lambda _root: None,
    }

    def write_tree() -> str:
        git(tree_dir, "add", "-A")
        return git(tree_dir, "write-tree").strip()

    trees = [write_tree()]
    if trees[0] != base_tree:
        raise SystemExit(f"the scratch clone's base tree is {trees[0]}, not {base_tree}")
    steps = []
    for k, (name, layers) in enumerate(LAYERS, start=1):
        files = sorted(c for c, lay in core_layer.items() if lay in layers)
        for c in files:
            dest = tree_dir / c
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(git(fork, "show", f"{target}:{c}", binary=True))
        apply[name](tree_dir)
        t = write_tree()
        changes = [
            ln.split("\t", 1) for ln in git(tree_dir, "diff-tree", "-r", "--name-status", trees[-1], t).splitlines()
        ]
        if any(s not in ("A", "M") for s, _ in changes):
            raise SystemExit(f"step {name} deletes or renames files")
        with open(work_in / "steps" / f"step{k:02d}.tar", "wb") as f:
            subprocess.run(
                ["git", "-C", str(tree_dir), "archive", "--format=tar", t, "--", *[p for _, p in changes]],
                stdout=f,
                check=True,
            )
        steps.append(
            {
                "step": k,
                "name": name,
                "manifest_layers": layers,
                "core_files": len(files),
                "added": sum(s == "A" for s, _ in changes),
                "modified": sum(s == "M" for s, _ in changes),
                "tree": t,
            }
        )
        print(f"step {k:2d} {name:24s} +{steps[-1]['added']:3d} ~{steps[-1]['modified']:3d} {t[:12]}")
        trees.append(t)
    target_tree = git(fork, "rev-parse", f"{target}^{{tree}}").strip()
    rest = [
        d
        for d in git(tree_dir, "diff-tree", "-r", "--name-status", trees[-1], target_tree).splitlines()
        if not d.split("\t", 1)[1].startswith(EXCLUDED)
    ]
    if rest:
        raise SystemExit(f"the last step differs from {target} outside {EXCLUDED}: {rest[:10]}")
    record = {
        "image": facts,
        "target": target,
        "target_commit": git(fork, "rev-parse", target).strip(),
        "base": base,
        "base_name": f"upstream-{base[:10]}",
        "base_tree": base_tree,
        "source_commit": source,
        "overlay_files": len(names),
        "suites": kept,
        "excluded_suites": EXCLUDED_SUITES,
        "excluded_paths": list(EXCLUDED),
        "patch_created_files": len(created),
        "steps": steps,
    }
    (work_in / "steps.json").write_text(json.dumps(record, indent=1) + "\n", encoding="utf-8", newline="\n")
    shutil.copyfile(SCRIPT, work_in / "ablation_tier1.sh")
    print(f"{len(steps)} steps; the last equals {target} outside {', '.join(EXCLUDED)}")


# ---------------------------------------------------------------- run


def run(out: Path, image: str) -> int:
    work_in, work_out = out / "in", out / "out"
    for f in ("ablation_tier1.sh", "suites.txt", "steps.json"):
        if b"\r" in (work_in / f).read_bytes():
            raise SystemExit(f"{f} has CR bytes")
    if work_out.exists():
        shutil.rmtree(work_out)
    work_out.mkdir(parents=True)
    name = f"ablation-tier1-{int(time.time())}"
    try:
        subprocess.run(
            ["docker", "create", "--network=none", "--name", name, image, "bash", "/tmp/work/ablation_tier1.sh"],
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


def key_of(member: str) -> tuple[str, str, str, str, str]:
    parts = member.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite, suffix, log = "/".join(parts[2:i]), parts[i][len("result") :], parts[-1]
    kind = ".res" if log.endswith(".res.log") else ".err"
    stem = log[: -len(kind + ".log")]
    key = f"{suite}/{stem}" if not suffix else f"{suite}/{suffix.lstrip('_')}/{stem}"
    return key, suite, suffix, stem, kind


ISSUE_REF = re.compile(r"#(\d{1,4})\b")


def classification_entries(data: dict[str, Any]) -> list[tuple[str, str]]:
    """(case key, entry text) of a classification file at the source commit, read as written."""
    if "classified_diffs" in data:
        return [(key_of(e["log"])[0], json.dumps(e)) for e in data["classified_diffs"]]
    if "soundness_fixes" in data or "precision_diffs" in data:
        return [
            (k, json.dumps(v)) for sec in ("soundness_fixes", "precision_diffs") for k, v in data.get(sec, {}).items()
        ]
    return [(k, json.dumps(v)) for k, v in data.items()]


def classification_keys(data: dict[str, Any]) -> set[str]:
    return {k for k, _ in classification_entries(data)}


def classification_issues(data: dict[str, Any]) -> dict[str, list[int]]:
    """case key -> the issue numbers (#N) its entry's text names."""
    out: dict[str, set[int]] = {}
    for k, text in classification_entries(data):
        out.setdefault(k, set()).update(int(n) for n in ISSUE_REF.findall(text))
    return {k: sorted(v) for k, v in out.items()}


def member_bytes(tf: tarfile.TarFile, m: tarfile.TarInfo) -> bytes:
    f = tf.extractfile(m)
    if f is None:
        raise SystemExit(f"{m.name}: not a regular file")
    return f.read()


def is_log(member: str) -> bool:
    return member.endswith((".res.log", ".err.log"))


def generated_key(member: str) -> tuple[str, str, str, str]:
    """(key, suite, suffix, file name) of a generated output `_build/default/<suite>/result<suffix>/<file>`."""
    parts = member.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite, suffix, name = "/".join(parts[2:i]), parts[i][len("result") :], parts[-1]
    key = f"{suite}/{name}" if not suffix else f"{suite}/{suffix.lstrip('_')}/{name}"
    return key, suite, suffix, name


def case_of_generated(key: str) -> str:
    """The case a generated output's name points to: `gen_` dropped, up to the configuration number."""
    head, name = key.rsplit("/", 1)
    m = re.match(r"^(?:gen_)?(.+?\.\d+)\.", name)
    return f"{head}/{m.group(1)}" if m else key


def read_logs(path: Path) -> dict[str, dict[str, bytes]]:
    logs: dict[str, dict[str, bytes]] = {}
    with tarfile.open(path) as tf:
        for m in tf.getmembers():
            if m.isfile() and is_log(m.name):
                key, _, _, _, kind = key_of(m.name)
                logs.setdefault(key, {})[kind] = member_bytes(tf, m)
    return logs


ORACLE_DIR = re.compile(r"/oracle[^/]*/[^/]+$")


def oracle_paths(tree_paths: Iterable[str]) -> set[str]:
    """The files of a tree's oracle directories, also without a leading src/."""
    return {q for p in tree_paths for q in ([p, p[4:]] if p.startswith("src/") else [p]) if ORACLE_DIR.search(q)}


def read_generated(path: Path, absent: Path | None = None, oracles: set[str] | None = None) -> dict[str, str]:
    """Digest of each generated output of a step's archive; `absent` for those listed as not produced.
    With `oracles`, only the result files whose oracle is one of those paths (ptests writes a `dune` file
    into each oracle directory; it is not an output)."""
    out: dict[str, str] = {}

    def kept(member: str) -> str | None:
        key, suite, suffix, name = generated_key(member)
        return key if oracles is None or f"{suite}/oracle{suffix}/{name}" in oracles else None

    with tarfile.open(path) as tf:
        for m in tf.getmembers():
            if m.isfile() and not is_log(m.name) and (key := kept(m.name)):
                out[key] = hashlib.sha256(member_bytes(tf, m)).hexdigest()
    if absent is not None and absent.exists():
        for ln in absent.read_text(encoding="utf-8").splitlines():
            if ln.strip() and (key := kept(ln.strip())):
                out[key] = "absent"
    return out


PTESTS_FILE = re.compile(r'^File "([^"]+)", line \d+')
PTESTS_RC = re.compile(r'^% dune build @"?([^"]+?)"?: return code')


def ptests_report(text: str) -> dict[str, Any]:
    """What ptests reports in a step's log. A `File "<path>"` line names an oracle that differs: a log's
    (keyed as its case), a generated output's (keyed as the output), or a cram test (<dir>/<name>.t, or
    <dir>/<name>.t/run.t; keyed by its .t path, with the digest of the text printed for it). A `return
    code` line names the case whose command failed."""
    lines = text.splitlines()
    logs: set[str] = set()
    generated: set[str] = set()
    cram: dict[str, str] = {}
    other: set[str] = set()
    codes: set[str] = set()
    for i, ln in enumerate(lines):
        if m := PTESTS_RC.match(ln):
            parts = m.group(1).split("/")
            j = next((k for k, p in enumerate(parts) if p.startswith("result")), None)
            s = re.match(r"^(.+?\.\d+)\.", parts[-1])
            if j is None or s is None:
                other.add(m.group(1))
                continue
            suite, suffix = "/".join(parts[:j]), parts[j][len("result") :]
            codes.add(f"{suite}/{s.group(1)}" if not suffix else f"{suite}/{suffix.lstrip('_')}/{s.group(1)}")
            continue
        if not (m := PTESTS_FILE.match(ln)):
            continue
        p = m.group(1)
        if o := re.match(r"^(.+)/oracle([^/]*)/([^/]+)$", p):
            suite, suffix, name = o.groups()
            head = suite if not suffix else f"{suite}/{suffix.lstrip('_')}"
            if name.endswith((".res.oracle", ".err.oracle", ".res.log", ".err.log")):
                logs.add(f"{head}/{name.rsplit('.', 2)[0]}")
            else:
                generated.add(f"{head}/{name}")
        elif c := re.match(r"^(.+?\.t)(?:/.*)?$", p):
            end = next((k for k in range(i + 1, len(lines)) if lines[k].startswith(('File "', "% "))), len(lines))
            cram[c.group(1)] = hashlib.sha256("\n".join(lines[i:end]).encode("utf-8")).hexdigest()
        else:
            other.add(p)
    return {"logs": logs, "generated": generated, "cram": cram, "return_codes": codes, "other": other}


def reported(report: dict[str, Any]) -> set[str]:
    """Every key a ptests report names."""
    return report["logs"] | report["generated"] | set(report["cram"]) | report["return_codes"] | report["other"]


def digest(entry: dict[str, bytes]) -> str:
    return hashlib.sha256(entry.get(".res", b"") + b"\0--err--\0" + entry.get(".err", b"")).hexdigest()


def compare(out: Path, fork: Path) -> dict[str, Any]:
    steps_json = json.loads((out / "in" / "steps.json").read_text(encoding="utf-8"))
    work_out = out / "out"
    names = [steps_json["base_name"]] + [s["name"] for s in steps_json["steps"]]
    ran = [json.loads(ln) for ln in (work_out / "steps.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    base = steps_json["base"]
    base_paths = set(git(fork, "ls-tree", "-r", "--name-only", base).split("\n"))
    oracles = oracle_paths(base_paths)

    def oracle(path: str) -> bytes | None:
        for c in (path, "src/" + path):
            if c in base_paths:
                return git(fork, "show", f"{base}:{c}", binary=True)
        return None

    hashes: dict[int, dict[str, str]] = {}
    keysets: dict[int, set[str]] = {}
    gen: dict[int, dict[str, str]] = {}
    reports: dict[int, dict[str, Any]] = {}
    for r in ran:
        if r["status"] == "ran":
            logs = read_logs(work_out / f"logs{r['step']}.tgz")
            hashes[r["step"]] = {k: digest(v) for k, v in logs.items()}
            keysets[r["step"]] = set(logs)
            gen[r["step"]] = read_generated(
                work_out / f"logs{r['step']}.tgz", work_out / f"absent{r['step']}.txt", oracles
            )
            log = work_out / f"ptests{r['step']}.log"
            if log.exists():
                reports[r["step"]] = ptests_report(log.read_text(encoding="utf-8", errors="replace"))
    control: dict[str, Any] = {"logs": 0, "differ": [], "oracles_without_log": []}
    if 0 in reports:
        control["ptests_reported"] = sorted(reported(reports[0]))
    if 0 in gen:
        control["generated"] = len(gen[0])
        control["generated_absent"] = sorted(x for x, h in gen[0].items() if h == "absent")
        control["generated_differ"] = []
        with tarfile.open(work_out / "logs0.tgz") as tf:
            for m in tf.getmembers():
                if m.isfile() and not is_log(m.name):
                    key, suite, suffix, name = generated_key(m.name)
                    if key not in gen[0]:
                        continue
                    exp = oracle(f"{suite}/oracle{suffix}/{name}")
                    if member_bytes(tf, m).replace(b"\r\n", b"\n") != (exp or b"").replace(b"\r\n", b"\n"):
                        control["generated_differ"].append(key)
    if 0 in keysets:
        result_dirs = set()
        with tarfile.open(work_out / "logs0.tgz") as tf:
            for m in tf.getmembers():
                if not m.isfile() or not is_log(m.name):
                    continue
                key, suite, suffix, stem, kind = key_of(m.name)
                result_dirs.add((suite, suffix))
                control["logs"] += 1
                exp = oracle(f"{suite}/oracle{suffix}/{stem}{kind}.oracle")
                if exp is None:
                    exp = oracle(f"{suite}/oracle{suffix}/{stem}{kind}.log")
                if member_bytes(tf, m).replace(b"\r\n", b"\n") != (exp or b"").replace(b"\r\n", b"\n"):
                    control["differ"].append(f"{key}{kind}")
        for suite, suffix in sorted(result_dirs):
            prefix = f"{suite}/oracle{suffix}/"
            for p in sorted(base_paths):
                q = p[4:] if p.startswith("src/") and p[4:].startswith(prefix) else p
                if (
                    q.startswith(prefix)
                    and "/" not in q[len(prefix) :]
                    and q.endswith((".res.oracle", ".err.oracle", ".res.log", ".err.log"))
                ):
                    stem = q[len(prefix) :].rsplit(".", 2)[0]
                    key = f"{suite}/{stem}" if not suffix else f"{suite}/{suffix.lstrip('_')}/{stem}"
                    if key not in keysets[0]:
                        control["oracles_without_log"].append(q)
    ran_steps = sorted(keysets)
    case_sets = (
        {
            names[k]: {"added": sorted(keysets[k] - keysets[0]), "lost": sorted(keysets[0] - keysets[k])}
            for k in ran_steps
            if k and (keysets[k] != keysets[0])
        }
        if 0 in keysets
        else {}
    )
    delta: dict[int, list[str]] = {}
    cumulative: dict[int, list[str]] = {}
    against: dict[int, int] = {}
    for prev, k in zip(ran_steps, ran_steps[1:], strict=False):
        delta[k] = sorted(x for x in keysets[k] | keysets[prev] if hashes[k].get(x) != hashes[prev].get(x))
        cumulative[k] = sorted(x for x in keysets[k] | keysets[0] if hashes[k].get(x) != hashes[0].get(x))
        against[k] = prev
    changed_at: dict[str, list[int]] = {}
    for k, keys in delta.items():
        for x in keys:
            changed_at.setdefault(x, []).append(k)
    gdelta: dict[int, list[str]] = {}
    gcumulative: dict[int, list[str]] = {}
    gchanged_at: dict[str, list[int]] = {}
    for prev, k in zip(ran_steps, ran_steps[1:], strict=False):
        gk, gp, g0 = gen[k], gen[prev], gen[0]
        gdelta[k] = sorted(x for x in gk.keys() | gp.keys() if gk.get(x) != gp.get(x))
        gcumulative[k] = sorted(x for x in gk.keys() | g0.keys() if gk.get(x) != g0.get(x))
        for x in gdelta[k]:
            gchanged_at.setdefault(x, []).append(k)
    cram = {k: reports[k]["cram"] if k in reports else {} for k in ran_steps}
    cdelta: dict[int, list[str]] = {}
    ccumulative: dict[int, list[str]] = {}
    cchanged_at: dict[str, list[int]] = {}
    reconciled: dict[int, dict[str, Any]] = {}
    for prev, k in zip(ran_steps, ran_steps[1:], strict=False):
        ck, cp, c0 = cram[k], cram[prev], cram[0]
        cdelta[k] = sorted(x for x in ck.keys() | cp.keys() if ck.get(x) != cp.get(x))
        ccumulative[k] = sorted(x for x in ck.keys() | c0.keys() if ck.get(x) != c0.get(x))
        for x in cdelta[k]:
            cchanged_at.setdefault(x, []).append(k)
        if k in reports:
            said = reported(reports[k])
            computed = set(cumulative[k]) | set(gcumulative[k]) | set(ccumulative[k])
            reconciled[k] = {
                "ptests_reported": len(said),
                "return_codes": sorted(reports[k]["return_codes"]),
                "reported_not_computed": sorted(said - computed),
                "computed_not_reported": sorted(computed - said),
            }

    prev_record: dict[str, Any] = {}
    prev_p = subprocess.run(
        ["git", "-C", str(ROOT), "show", "HEAD:ledger/ablation.json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if prev_p.returncode == 0:
        prev_record = json.loads(prev_p.stdout)

    def file_of(layer: str) -> dict[str, list[int]] | None:
        p = subprocess.run(
            [
                "git",
                "-C",
                str(ROOT),
                "show",
                f"{steps_json['source_commit']}:dropin-integration/{layer}/ptests_classification.json",
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        if p.returncode != 0:
            return None
        data = json.loads(p.stdout)
        # Once Step 7 has replaced the hand-written classification files with generated ones,
        # keep the former hand-written lists recorded in HEAD:ledger/ablation.json.
        if isinstance(data, dict) and "classifications" in data:
            if layer == "unified_patch":
                return prev_record.get("unified_patch_issues")
            return prev_record.get("file_issues", {}).get(layer)
        return classification_issues(data)

    patch_layers = [s["name"] for s in steps_json["steps"] if s["name"] != "eva_domains"]
    issues_in = {n: file_of(n) for n in patch_layers + ["unified_patch"]}
    files = {n: (set(v) if v is not None else None) for n, v in issues_in.items()}
    credited_in: dict[str, list[str]] = {}
    for n in patch_layers:
        for x in sorted(files[n] or ()):
            credited_in.setdefault(x, []).append(n)

    def credited_issues(x: str) -> dict[str, list[int]]:
        return {n: (issues_in[n] or {})[x] for n in credited_in.get(x, [])}

    layers: list[dict[str, Any]] = []
    seen: set[str] = set()
    for s in steps_json["steps"]:
        k, n = s["step"], s["name"]
        f = files.get(n)
        entry: dict[str, Any] = {"step": k, "layer": n, "classification_file": f is not None}
        first: set[str] = set()
        if f is not None:
            first = f - seen
            seen |= f
            entry.update(
                file_keys=len(f),
                first_in_this_file=len(first),
                not_cases_of_this_run=sorted(x for x in f if 0 in keysets and x not in keysets[0]),
            )
        if k in delta:
            d = set(delta[k])
            entry.update(
                delta_against=names[against[k]],
                delta=sorted(d),
                cumulative=len(cumulative[k]),
                generated_delta=gdelta[k],
                generated_cumulative=len(gcumulative[k]),
                cram_delta=cdelta[k],
                cram_cumulative=len(ccumulative[k]),
            )
            if f is not None:
                c = set(cumulative[k])
                entry.update(
                    delta_equals_first=d == first,
                    delta_not_first_here=[{"key": x, "credited_in": credited_in.get(x, [])} for x in sorted(d - first)],
                    first_here_not_in_delta=[
                        {"key": x, "changed_at": [names[j] for j in changed_at.get(x, [])]} for x in sorted(first - d)
                    ],
                    file_equals_cumulative=f == c,
                    file_only=sorted(f - c),
                    cumulative_only=len(c - f),
                )
        else:
            entry["not_run"] = next((r["status"] for r in ran if r["step"] == k), "not reached")
        layers.append(entry)
    last = ran_steps[-1] if len(ran_steps) > 1 else None
    final = {
        x: {
            "changed_at": [names[j] for j in changed_at.get(x, [])],
            "credited_in": credited_in.get(x, []),
            "credited_issues": credited_issues(x),
        }
        for x in (cumulative[last] if last else [])
    }
    gfinal: dict[str, dict[str, Any]] = {}
    if last is not None:
        for x in gcumulative[last]:
            case = case_of_generated(x)
            is_case = 0 in keysets and case in keysets[0]
            gfinal[x] = {
                "changed_at": [names[j] for j in gchanged_at.get(x, [])],
                "state": "absent" if gen[last].get(x) == "absent" else "changed",
                "case": case if is_case else None,
                "case_logs_changed": case in final if is_case else None,
                "credited_in": credited_in.get(case, []) if is_case else [],
                "credited_issues": credited_issues(case) if is_case else {},
            }
    cfinal = {
        x: {
            "changed_at": [names[j] for j in cchanged_at.get(x, [])],
            "credited_in": credited_in.get(x, []),
            "credited_issues": credited_issues(x),
        }
        for x in (ccumulative[last] if last else [])
    }
    promoted = {}
    for k in range(len(names)):
        p = work_out / f"promoted{k}.txt"
        if p.exists():
            promoted[names[k]] = written_by_the_build(p.read_text(encoding="utf-8"))
    run_meta = (
        json.loads((work_out / "run.json").read_text(encoding="utf-8")) if (work_out / "run.json").exists() else {}
    )
    plugins = {
        r["step"]: set((work_out / f"plugins{r['step']}.txt").read_text(encoding="utf-8").split())
        for r in ran
        if (work_out / f"plugins{r['step']}.txt").exists()
    }

    def plugin_fields(k: int) -> dict[str, Any]:
        if k not in plugins:
            return {}
        fields: dict[str, Any] = {"installed_plugins": len(plugins[k])}
        if k and 0 in plugins:
            fields.update(plugins_lost=sorted(plugins[0] - plugins[k]), plugins_added=sorted(plugins[k] - plugins[0]))
        return fields

    return {
        "schema": 1,
        "taken_on": run_meta.get("taken_on"),
        "rules": COMPARE_RULES,
        "image": steps_json["image"],
        "target": steps_json["target"],
        "target_commit": steps_json["target_commit"],
        "upstream_base": base,
        "source_commit": steps_json["source_commit"],
        "suites": steps_json["suites"],
        "excluded_suites": steps_json["excluded_suites"],
        "excluded_paths": steps_json["excluded_paths"],
        "steps": [
            {
                **{k: v for k, v in s.items() if k != "tree"},
                **next(
                    (
                        {kk: vv for kk, vv in r.items() if kk not in ("step", "name")}
                        for r in ran
                        if r["step"] == s["step"]
                    ),
                    {"status": "not reached"},
                ),
                **plugin_fields(s["step"]),
                **reconciled.get(s["step"], {}),
            }
            for s in [{"step": 0, "name": steps_json["base_name"]}] + steps_json["steps"]
        ],
        "files_written_by_the_build": promoted,
        "step0_control": control,
        "case_set_changes": case_sets,
        "layers": layers,
        "unified_patch_keys": sorted(files["unified_patch"] or ()),
        "unified_patch_issues": issues_in["unified_patch"] or {},
        "file_issues": {n: issues_in[n] for n in patch_layers if issues_in[n] is not None},
        "final": {
            "step": names[last] if last else None,
            "keys": len(final),
            "credited_in_no_file": sorted(x for x, v in final.items() if not v["credited_in"]),
            "by_key": final,
            "generated": {
                "keys": len(gfinal),
                "no_case": sorted(x for x, v in gfinal.items() if v["case"] is None),
                "case_logs_unchanged": sorted(x for x, v in gfinal.items() if v["case_logs_changed"] is False),
                "credited_in_no_file": sorted(x for x, v in gfinal.items() if v["case"] and not v["credited_in"]),
                "by_key": gfinal,
            },
            "cram": {
                "keys": len(cfinal),
                "credited_in_no_file": sorted(x for x, v in cfinal.items() if not v["credited_in"]),
                "by_key": cfinal,
            },
        },
    }


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=("stage", "run", "compare"))
    ap.add_argument("--fork", type=Path, default=ROOT.parent / "frama-c-verified")
    ap.add_argument("--target", default="verified-main")
    ap.add_argument("--image", default="framac-dropin-src:local")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--record", action="store_true")
    a = ap.parse_args(argv)
    if a.command == "stage":
        stage(a.fork.resolve(), a.target, a.image, a.out.resolve())
        return 0
    if a.command == "run":
        return run(a.out.resolve(), a.image)
    result = compare(a.out.resolve(), a.fork.resolve())
    (a.out / "out" / "compare.json").write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8", newline="\n")
    c = result["step0_control"]
    print(
        f"step 0: {c['logs']} logs, {len(c['differ'])} differ from the oracles, "
        f"{len(c['oracles_without_log'])} oracles with no log"
    )
    for e in result["layers"]:
        if "delta" in e:
            verdict = (
                "delta == first"
                if e.get("delta_equals_first")
                else f"{len(e.get('delta_not_first_here', []))} changed but first credited elsewhere, "
                f"{len(e.get('first_here_not_in_delta', []))} credited first here but not changed here"
            )
            print(
                f"{e['step']:2d} {e['layer']:24s} changed {len(e['delta']):4d}  {verdict if e['classification_file'] else 'no file'}"
            )
        else:
            print(f"{e['step']:2d} {e['layer']:24s} {e['not_run']}")
    print(
        f"final: {result['final']['keys']} cases differ from the upstream base, "
        f"{len(result['final']['credited_in_no_file'])} credited in no layer file"
    )
    if a.record:
        RECORD.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8", newline="\n")
        print(f"wrote {RECORD.relative_to(ROOT).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
