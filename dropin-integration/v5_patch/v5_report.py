#!/usr/bin/env python3
"""Composition checker, replay driver, and report builder for the Unified
Drop-In v5 verified subsystem layer (Eacsl_core, EacslExt_core,
SpecializedPlugins_core).

Runs offline inside framac-dropin-src:local:

    v5_report.py check-composition <repo root> <out.json>
    v5_report.py replay <repo root> <out.json>
    v5_report.py report <repo root> <run dir> <report.json>
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

SUBSYSTEMS: tuple[tuple[str, str], ...] = (
    ("eacsl", "check_eacsl.py"),
    ("eacsl_ext", "check_eacsl_ext.py"),
    ("specialized_aorai_inst_imp", "check_specialized_aorai_inst_imp.py"),
    ("specialized_analysis", "check_specialized_analysis.py"),
)

EXPECTED_V5_ISSUES: tuple[int, ...] = (
    *range(182, 192),
    *range(254, 282),
    *range(342, 378),
)

V5_SUBPATCHES: tuple[str, ...] = (
    "lib_reexport",
    "eacsl_ocaml",
    "eacsl_runtime",
    "specialized_aorai_inst_imp",
    "specialized_analysis",
)

EXPECTED_V4_SUBSYSTEMS: dict[str, tuple[int, int, int]] = {
    "parser": (51, 26, 25),
    "kernelspec": (20, 11, 9),
    "wpbackend": (33, 19, 14),
    "fps": (40, 20, 20),
}


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


def cmd_check_composition(root: Path, out_path: Path) -> int:
    dropin = root / "dropin-integration"
    v5_patches_dir = dropin / "v5_patch" / "patches"

    v5_files_by_sub: dict[str, set[str]] = {sub: _patch_files(v5_patches_dir / f"{sub}.patch") for sub in V5_SUBPATCHES}

    # 1. Pairwise file disjointness among v5 sub-patches
    v5_internal_overlaps: list[dict[str, Any]] = []
    subs = list(V5_SUBPATCHES)
    for i, s1 in enumerate(subs):
        for s2 in subs[i + 1 :]:
            ov = sorted(v5_files_by_sub[s1] & v5_files_by_sub[s2])
            if ov:
                v5_internal_overlaps.append({"a": s1, "b": s2, "files": ov})

    # 2. Disjointness against earlier layers (only src/lib/dune may be layered sequentially)
    earlier_layers: dict[str, set[str]] = {
        "kernel_patch": _patch_files(dropin / "kernel_patch" / "verified-kernel.patch"),
        "engine_patch": _patch_files(dropin / "engine_patch" / "verified-engine.patch"),
        "non_eva_patch": _patch_files(dropin / "non_eva_patch" / "verified-non-eva.patch"),
        "v4_patch": set().union(*(_patch_files(p) for p in sorted((dropin / "v4_patch" / "patches").glob("*.patch")))),
    }
    v5_all = set().union(*v5_files_by_sub.values())
    allowed_layered = {"src/lib/dune"}
    cross_layer_overlaps: list[dict[str, Any]] = []
    for layer, files in earlier_layers.items():
        ov = sorted((v5_all & files) - allowed_layered)
        if ov:
            cross_layer_overlaps.append({"layer": layer, "files": ov})

    # 3. Distinct OCaml library public_names across all 5 layers
    libs_by_layer: dict[str, set[str]] = {
        "kernel_patch": _public_names(dropin / "kernel_patch" / "verified_cores.dune"),
        "non_eva_patch": _public_names(dropin / "non_eva_patch" / "verified_non_eva_cores.dune"),
        "v4_patch": _public_names(dropin / "v4_patch" / "verified_v4_cores.dune"),
        "v5_patch": _public_names(dropin / "v5_patch" / "verified_v5_cores.dune"),
    }
    lib_collisions: list[dict[str, Any]] = []
    layer_names = list(libs_by_layer)
    for i, l1 in enumerate(layer_names):
        for l2 in layer_names[i + 1 :]:
            ov = sorted(libs_by_layer[l1] & libs_by_layer[l2])
            if ov:
                lib_collisions.append({"a": l1, "b": l2, "libraries": ov})

    ok = not v5_internal_overlaps and not cross_layer_overlaps and not lib_collisions
    payload = {
        "passed": ok,
        "v5_subpatch_file_counts": {k: len(v) for k, v in v5_files_by_sub.items()},
        "v5_total_patched_files": len(v5_all),
        "allowed_sequential_files": sorted(allowed_layered),
        "v5_internal_overlaps": v5_internal_overlaps,
        "cross_layer_overlaps": cross_layer_overlaps,
        "libraries_by_layer": {k: sorted(v) for k, v in libs_by_layer.items()},
        "library_collisions": lib_collisions,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(payload, indent=2))
    return 0 if ok else 1


def cmd_replay(root: Path, out_path: Path) -> int:
    repro_root = root / "dropin-integration" / "v5_patch" / "reproducers"
    all_cases: list[dict[str, Any]] = []
    subsystem_meta: dict[str, dict[str, Any]] = {}

    with tempfile.TemporaryDirectory(prefix="v5_replay_") as tmp_s:
        tmp = Path(tmp_s)
        for sub, script_name in SUBSYSTEMS:
            sub_dir = repro_root / sub
            script = sub_dir / script_name
            sub_out = tmp / f"{sub}.json"
            proc = subprocess.run(
                [sys.executable, str(script), str(sub_dir), str(sub_out)],
                capture_output=True,
                text=True,
                timeout=900,
                check=False,
            )
            if proc.returncode != 0 or not sub_out.exists():
                sys.stderr.write(f"[v5_replay] {sub} failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}\n")
                return 2
            data = json.loads(sub_out.read_text(encoding="utf-8"))
            sub_cases: list[dict[str, Any]] = data["cases"]
            all_cases.extend(sub_cases)
            defects = [c for c in sub_cases if c["role"] == "defect"]
            controls = [c for c in sub_cases if c["role"] == "control"]
            subsystem_meta[sub] = {
                "cases": len(sub_cases),
                "defects": len(defects),
                "defects_sound": sum(1 for c in defects if c["sound"]),
                "controls": len(controls),
                "controls_sound": sum(1 for c in controls if c["sound"]),
                "crashes": sum(1 for c in sub_cases if c["crash"]),
                "timeouts": sum(1 for c in sub_cases if c["timeout"]),
            }
            print(
                f"[v5_replay] {sub}: defects_sound={subsystem_meta[sub]['defects_sound']}/{len(defects)} "
                f"controls_sound={subsystem_meta[sub]['controls_sound']}/{len(controls)} "
                f"crashes={subsystem_meta[sub]['crashes']} timeouts={subsystem_meta[sub]['timeouts']}"
            )

    payload = {
        "subsystems": subsystem_meta,
        "cases": all_cases,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0


def _read_tgz(path: Path) -> dict[str, bytes]:
    files: dict[str, bytes] = {}
    if not path.exists():
        return files
    with tarfile.open(path, "r:gz") as tf:
        for m in tf.getmembers():
            if m.isfile() and (m.name.endswith(".res.log") or m.name.endswith(".err.log")):
                fh = tf.extractfile(m)
                if fh is not None:
                    files[m.name] = fh.read()
    return files


def _test_key(name: str) -> tuple[str, str]:
    parts = name.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite = "/".join(parts[2:i])
    case = parts[-1].rsplit(".", 2)[0]
    if parts[i] != "result":
        case = f"{parts[i]}/{case}"
    return suite, case


def summarize_v5_replay(
    nat_cases_list: list[dict[str, Any]],
    pat_cases_list: list[dict[str, Any]],
) -> dict[str, Any]:
    nat_map = {c["id"]: c for c in nat_cases_list}
    rows: list[dict[str, Any]] = []
    defect_unsound: list[str] = []
    defect_crashes: list[str] = []
    defect_timeouts: list[str] = []
    control_regressions: list[str] = []

    issues_native_reproduced: dict[int, bool] = {}
    issues_patched_sound: dict[int, bool] = {}
    by_sub: dict[str, dict[str, int]] = {}

    for cu in pat_cases_list:
        cn = nat_map[cu["id"]]
        sub = str(cu["subsystem"])
        s = by_sub.setdefault(
            sub,
            {
                "cases": 0,
                "defects": 0,
                "defects_native_unsound": 0,
                "defects_patched_sound": 0,
                "controls": 0,
                "controls_native_sound": 0,
                "controls_patched_sound": 0,
                "crashes_patched": 0,
                "timeouts_patched": 0,
            },
        )
        s["cases"] += 1
        if cu["crash"]:
            s["crashes_patched"] += 1
        if cu["timeout"]:
            s["timeouts_patched"] += 1

        fixed = (
            (cu["role"] == "defect")
            and (not cn["sound"])
            and bool(cu["sound"])
            and (not cu["crash"])
            and (not cu["timeout"])
        )
        rows.append(
            {
                "id": cu["id"],
                "subsystem": sub,
                "issue": cu["issue"],
                "role": cu["role"],
                "native": cn,
                "patched": cu,
                "fixed": fixed,
            }
        )
        if cu["role"] == "defect":
            s["defects"] += 1
            if not cn["sound"]:
                s["defects_native_unsound"] += 1
            if cu["sound"] and not cu["crash"] and not cu["timeout"]:
                s["defects_patched_sound"] += 1
            else:
                defect_unsound.append(cu["id"])
            if cu["crash"]:
                defect_crashes.append(cu["id"])
            if cu["timeout"]:
                defect_timeouts.append(cu["id"])
            if cu["issue"] is not None:
                iss = int(cu["issue"])
                # An issue is reproduced natively if at least one of its defect witnesses is unsound natively.
                issues_native_reproduced[iss] = issues_native_reproduced.get(iss, False) or (not cn["sound"])
                issues_patched_sound[iss] = (
                    issues_patched_sound.get(iss, True)
                    and bool(cu["sound"])
                    and (not cu["crash"])
                    and (not cu["timeout"])
                )
        elif cu["role"] == "control":
            s["controls"] += 1
            if cn["sound"]:
                s["controls_native_sound"] += 1
            if cu["sound"] and not cu["crash"] and not cu["timeout"]:
                s["controls_patched_sound"] += 1
            else:
                control_regressions.append(cu["id"])

    issues_total = sorted(set(issues_native_reproduced) | set(issues_patched_sound))
    issues_fixed = sorted(
        iss for iss in issues_total if issues_native_reproduced.get(iss, False) and issues_patched_sound.get(iss, False)
    )
    return {
        "cases": rows,
        "by_subsystem": by_sub,
        "defect_unsound": defect_unsound,
        "defect_crashes": defect_crashes,
        "defect_timeouts": defect_timeouts,
        "control_regressions": control_regressions,
        "issues_total": issues_total,
        "issues_fixed": issues_fixed,
    }


def summarize_v4_compat(v4_replay_path: Path) -> dict[str, Any]:
    data = json.loads(v4_replay_path.read_text(encoding="utf-8"))
    subs: dict[str, dict[str, int]] = data["subsystems"]
    all_ok = True
    for sub, (total, defs, ctrls) in EXPECTED_V4_SUBSYSTEMS.items():
        s = subs.get(sub)
        if s is None:
            all_ok = False
            continue
        if not (
            s["cases"] == total
            and s["defects"] == defs
            and s["defects_sound"] == defs
            and s["controls"] == ctrls
            and s["controls_sound"] == ctrls
            and s["crashes"] == 0
            and s["timeouts"] == 0
        ):
            all_ok = False
    return {
        "passed": all_ok,
        "subsystems": subs,
    }


def cmd_report(root: Path, run_dir: Path, out_path: Path) -> int:
    nat, pat = run_dir / "native", run_dir / "patched"
    nat_replay = json.loads((nat / "v5_replay.json").read_text(encoding="utf-8"))
    pat_replay = json.loads((pat / "v5_replay.json").read_text(encoding="utf-8"))
    v5_sum = summarize_v5_replay(nat_replay["cases"], pat_replay["cases"])
    v4_compat = summarize_v4_compat(pat / "v4_compat_replay.json")
    comp_check = json.loads((run_dir / "composition_check.json").read_text(encoding="utf-8"))

    v5_cls_p = root / "dropin-integration" / "v5_patch" / "ptests_classification.json"
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution  # the allowlist of this layer's stack, generated from the ablation records (tools/ledger/attribution.py)

    classification: dict[str, dict[str, str]] = attribution.allowlist(root, "v5_patch")

    fn = _read_tgz(nat / "native-results.tgz")
    fp = _read_tgz(pat / "patched-results.tgz")
    tests: dict[str, dict[str, set[str]]] = {}
    for name in set(fn) | set(fp):
        suite, case = _test_key(name)
        t = tests.setdefault(suite, {"all": set(), "diff": set()})
        t["all"].add(case)
        if fn.get(name) != fp.get(name):
            t["diff"].add(case)

    suites_out: dict[str, Any] = {}
    unexpected: list[str] = []
    categories: dict[str, list[dict[str, str]]] = {"soundness_fix": [], "precision": []}
    for suite, t in sorted(tests.items()):
        differing = sorted(t["diff"])
        suites_out[suite] = {
            "test_cases": len(t["all"]),
            "identical_to_native": len(t["all"]) - len(differing),
            "differing": differing,
        }
        for case in differing:
            full_name = f"{suite}/{case}"
            c = classification.get(full_name)
            if c and c.get("category") in categories:
                categories[c["category"]].append({"test": full_name, "reason": c["reason"]})
            else:
                unexpected.append(full_name)

    build_seconds_p = run_dir / "build_seconds.txt"
    build_seconds = float(build_seconds_p.read_text(encoding="utf-8").strip()) if build_seconds_p.exists() else None

    report = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text(encoding="utf-8").strip(),
            "patched_version": (pat / "version.txt").read_text(encoding="utf-8").strip(),
            "commit": (nat / "commit.txt").read_text(encoding="utf-8").strip(),
            "unified_cores_total": 28,
            "build_seconds": build_seconds,
        },
        "composition": comp_check,
        "v5_reproducers": v5_sum,
        "v4_compatibility": v4_compat,
        "upstream_ptests": {
            "suites": suites_out,
            "categories": categories,
            "unexpected_regressions": unexpected,
        },
        "summary": {
            "unified_cores_total": 28,
            "v5_cases": len(v5_sum["cases"]),
            "v5_issues_total": len(v5_sum["issues_total"]),
            "v5_issues_fixed_count": len(v5_sum["issues_fixed"]),
            "v5_issues_fixed": v5_sum["issues_fixed"],
            "v5_defect_unsound_patched": len(v5_sum["defect_unsound"]),
            "v5_defect_crashes_patched": len(v5_sum["defect_crashes"]),
            "v5_defect_timeouts_patched": len(v5_sum["defect_timeouts"]),
            "v5_control_regressions": len(v5_sum["control_regressions"]),
            "v5_by_subsystem": v5_sum["by_subsystem"],
            "v4_compatibility_passed": v4_compat["passed"],
            "upstream_suites": len(suites_out),
            "upstream_tests": sum(s["test_cases"] for s in suites_out.values()),
            "upstream_tests_identical": sum(s["identical_to_native"] for s in suites_out.values()),
            "upstream_tests_soundness_fix": len(categories["soundness_fix"]),
            "upstream_tests_precision": len(categories["precision"]),
            "unexpected_regressions": len(unexpected),
        },
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report["summary"], indent=2))
    if unexpected:
        sys.stderr.write("[v5_report] UNEXPECTED PTESTS DIFFS:\n" + "\n".join(unexpected) + "\n")
    if v5_sum["defect_unsound"]:
        sys.stderr.write("[v5_report] UNSOUND DEFECTS:\n" + "\n".join(v5_sum["defect_unsound"]) + "\n")
    if v5_sum["control_regressions"]:
        sys.stderr.write("[v5_report] CONTROL REGRESSIONS:\n" + "\n".join(v5_sum["control_regressions"]) + "\n")
    ok = (
        bool(comp_check.get("passed"))
        and v5_sum["issues_fixed"] == list(EXPECTED_V5_ISSUES)
        and not v5_sum["defect_unsound"]
        and not v5_sum["defect_crashes"]
        and not v5_sum["defect_timeouts"]
        and not v5_sum["control_regressions"]
        and bool(v4_compat["passed"])
        and not unexpected
    )
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "check-composition" and len(argv) == 4:
        return cmd_check_composition(Path(argv[2]), Path(argv[3]))
    if cmd == "replay" and len(argv) == 4:
        return cmd_replay(Path(argv[2]), Path(argv[3]))
    if cmd == "report" and len(argv) == 5:
        return cmd_report(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
