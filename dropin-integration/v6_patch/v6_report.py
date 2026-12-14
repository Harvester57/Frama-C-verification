#!/usr/bin/env python3
"""Composition checker, replay driver, libc sanity driver, and report builder
for the Unified Drop-In v6 verified subsystem layer (KernelStdlibAux_core,
Stage 48, 29-core unified Frama-C).

Runs offline inside framac-dropin-src:local:

    v6_report.py check-composition <repo root> <out.json>
    v6_report.py replay <repo root> <out.json>
    v6_report.py libc-sanity <repo root> <out.json>
    v6_report.py report <repo root> <run dir> <report.json>
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path
from typing import Any

EXPECTED_V6_ISSUES: tuple[int, ...] = tuple(range(378, 416))

V6_SUBPATCHES: tuple[str, ...] = (
    "lib_reexport",
    "variadic",
    "analysis",
    "printing",
    "libc",
)

FORBIDDEN_PREFIXES: tuple[str, ...] = (
    "src/lib/utils/hptmap",
    "src/lib/utils/hptset",
    "plugins/eva/src/",
)


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


def cmd_check_composition(root: Path, out_path: Path) -> int:
    dropin = root / "dropin-integration"
    v6_patches_dir = dropin / "v6_patch" / "patches"

    v6_files_by_sub: dict[str, set[str]] = {sub: _patch_files(v6_patches_dir / f"{sub}.patch") for sub in V6_SUBPATCHES}

    # 1. Pairwise file disjointness among v6 sub-patches
    v6_internal_overlaps: list[dict[str, Any]] = []
    subs = list(V6_SUBPATCHES)
    for i, s1 in enumerate(subs):
        for s2 in subs[i + 1 :]:
            ov = sorted(v6_files_by_sub[s1] & v6_files_by_sub[s2])
            if ov:
                v6_internal_overlaps.append({"a": s1, "b": s2, "files": ov})

    # 2. Disjointness against earlier 5 layers (only src/lib/dune may be layered sequentially)
    earlier_layers: dict[str, set[str]] = {
        "kernel_patch": _patch_files(dropin / "kernel_patch" / "verified-kernel.patch"),
        "engine_patch": _patch_files(dropin / "engine_patch" / "verified-engine.patch"),
        "non_eva_patch": _patch_files(dropin / "non_eva_patch" / "verified-non-eva.patch"),
        "v4_patch": set().union(*(_patch_files(p) for p in sorted((dropin / "v4_patch" / "patches").glob("*.patch")))),
        "v5_patch": set().union(*(_patch_files(p) for p in sorted((dropin / "v5_patch" / "patches").glob("*.patch")))),
    }
    v6_all = set().union(*v6_files_by_sub.values())
    allowed_layered = {"src/lib/dune"}
    cross_layer_overlaps: list[dict[str, Any]] = []
    for layer, files in earlier_layers.items():
        ov = sorted((v6_all & files) - allowed_layered)
        if ov:
            cross_layer_overlaps.append({"layer": layer, "files": ov})

    # 3. Forbidden surface check (strict disjointness from other parallel workers)
    forbidden_hits = sorted(f for f in v6_all if any(f.startswith(pref) for pref in FORBIDDEN_PREFIXES))

    # 4. Distinct OCaml library public_names across all 5 verified core dune files
    libs_by_layer: dict[str, set[str]] = {
        "kernel_patch": _public_names(dropin / "kernel_patch" / "verified_cores.dune"),
        "non_eva_patch": _public_names(dropin / "non_eva_patch" / "verified_non_eva_cores.dune"),
        "v4_patch": _public_names(dropin / "v4_patch" / "verified_v4_cores.dune"),
        "v5_patch": _public_names(dropin / "v5_patch" / "verified_v5_cores.dune"),
        "v6_patch": _public_names(dropin / "v6_patch" / "verified_v6_cores.dune"),
    }
    lib_collisions: list[dict[str, Any]] = []
    layer_names = list(libs_by_layer)
    for i, l1 in enumerate(layer_names):
        for l2 in layer_names[i + 1 :]:
            ov = sorted(libs_by_layer[l1] & libs_by_layer[l2])
            if ov:
                lib_collisions.append({"a": l1, "b": l2, "libraries": ov})

    ok = not v6_internal_overlaps and not cross_layer_overlaps and not forbidden_hits and not lib_collisions
    payload = {
        "passed": ok,
        "v6_subpatch_file_counts": {k: len(v) for k, v in v6_files_by_sub.items()},
        "v6_total_patched_files": len(v6_all),
        "allowed_sequential_files": sorted(allowed_layered),
        "v6_internal_overlaps": v6_internal_overlaps,
        "cross_layer_overlaps": cross_layer_overlaps,
        "forbidden_surface_hits": forbidden_hits,
        "libraries_by_layer": {k: sorted(v) for k, v in libs_by_layer.items()},
        "library_collisions": lib_collisions,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(payload, indent=2))
    return 0 if ok else 1


def cmd_replay(root: Path, out_path: Path) -> int:
    script = root / "dropin-integration" / "v6_patch" / "reproducers" / "check_v6_ksa.py"
    proc = subprocess.run(
        [sys.executable, str(script), str(root), str(out_path)],
        capture_output=True,
        text=True,
        timeout=900,
        check=False,
    )
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.returncode != 0 or not out_path.exists():
        sys.stderr.write(f"[v6_replay] check_v6_ksa.py failed (rc={proc.returncode}):\n{proc.stderr}\n")
        return 2
    return 0


def cmd_libc_sanity(root: Path, out_path: Path) -> int:
    script = root / "dropin-integration" / "v6_patch" / "reproducers" / "check_libc_sanity.py"
    proc = subprocess.run(
        [sys.executable, str(script), str(out_path)],
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    return 0 if (proc.returncode == 0 and out_path.exists()) else 1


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


def summarize_v6_replay(
    nat_cases_list: list[dict[str, Any]],
    pat_cases_list: list[dict[str, Any]],
    pat_roundtrips: list[dict[str, Any]],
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
                "defect_id": cu["defect_id"],
                "subsystem": sub,
                "issue": cu["issue"],
                "role": cu["role"],
                "native_sound": bool(cn["sound"]),
                "patched_sound": bool(cu["sound"]),
                "patched_crash": bool(cu["crash"]),
                "patched_timeout": bool(cu["timeout"]),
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
    rt_passed = sum(1 for rt in pat_roundtrips if rt.get("print_rc") == 0 and rt.get("reparse_ok") and rt.get("gcc_ok"))
    return {
        "cases": rows,
        "by_subsystem": by_sub,
        "defect_unsound": defect_unsound,
        "defect_crashes": defect_crashes,
        "defect_timeouts": defect_timeouts,
        "control_regressions": control_regressions,
        "issues_total": issues_total,
        "issues_fixed": issues_fixed,
        "printer_roundtrips": pat_roundtrips,
        "printer_roundtrips_total": len(pat_roundtrips),
        "printer_roundtrips_passed": rt_passed,
    }


def cmd_report(root: Path, run_dir: Path, out_path: Path) -> int:
    nat, pat = run_dir / "native", run_dir / "patched"
    nat_replay = json.loads((nat / "v6_replay.json").read_text(encoding="utf-8"))
    pat_replay = json.loads((pat / "v6_replay.json").read_text(encoding="utf-8"))
    v6_sum = summarize_v6_replay(
        nat_replay["cases"],
        pat_replay["cases"],
        pat_replay.get("printer_roundtrips", []),
    )
    scanf_n_reg = pat_replay.get("scanf_percent_n_regression", {"passed": False})
    libc_sanity = json.loads((pat / "libc_sanity.json").read_text(encoding="utf-8"))
    comp_check = json.loads((run_dir / "composition_check.json").read_text(encoding="utf-8"))

    v6_cls_p = root / "dropin-integration" / "v6_patch" / "ptests_classification.json"
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution  # the allowlist of this layer's stack, generated from the ablation records (tools/ledger/attribution.py)

    classification: dict[str, dict[str, str]] = attribution.allowlist(root, "v6_patch")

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
            "unified_cores_total": 29,
            "build_seconds": build_seconds,
        },
        "composition": comp_check,
        "v6_reproducers": v6_sum,
        "scanf_percent_n_regression": scanf_n_reg,
        "libc_sanity": libc_sanity,
        "upstream_ptests": {
            "suites": suites_out,
            "categories": categories,
            "unexpected_regressions": unexpected,
        },
        "summary": {
            "unified_cores_total": 29,
            "v6_cases": len(v6_sum["cases"]),
            "v6_issues_total": len(v6_sum["issues_total"]),
            "v6_issues_fixed_count": len(v6_sum["issues_fixed"]),
            "v6_issues_fixed": v6_sum["issues_fixed"],
            "v6_defect_unsound_patched": len(v6_sum["defect_unsound"]),
            "v6_defect_crashes_patched": len(v6_sum["defect_crashes"]),
            "v6_defect_timeouts_patched": len(v6_sum["defect_timeouts"]),
            "v6_control_regressions": len(v6_sum["control_regressions"]),
            "v6_by_subsystem": v6_sum["by_subsystem"],
            "printer_roundtrips_total": v6_sum["printer_roundtrips_total"],
            "printer_roundtrips_passed": v6_sum["printer_roundtrips_passed"],
            "scanf_percent_n_regression_passed": bool(scanf_n_reg.get("passed")),
            "libc_sanity_passed": bool(libc_sanity.get("passed")),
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
        sys.stderr.write("[v6_report] UNEXPECTED PTESTS DIFFS:\n" + "\n".join(unexpected) + "\n")
    if v6_sum["defect_unsound"]:
        sys.stderr.write("[v6_report] UNSOUND DEFECTS:\n" + "\n".join(v6_sum["defect_unsound"]) + "\n")
    if v6_sum["control_regressions"]:
        sys.stderr.write("[v6_report] CONTROL REGRESSIONS:\n" + "\n".join(v6_sum["control_regressions"]) + "\n")
    ok = (
        bool(comp_check.get("passed"))
        and v6_sum["issues_fixed"] == list(EXPECTED_V6_ISSUES)
        and not v6_sum["defect_unsound"]
        and not v6_sum["defect_crashes"]
        and not v6_sum["defect_timeouts"]
        and not v6_sum["control_regressions"]
        and v6_sum["printer_roundtrips_total"] == 6
        and v6_sum["printer_roundtrips_passed"] == 6
        and bool(scanf_n_reg.get("passed"))
        and bool(libc_sanity.get("passed"))
        and not unexpected
    )
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "check-composition" and len(argv) == 4:
        return cmd_check_composition(Path(argv[2]), Path(argv[3]))
    if cmd == "replay" and len(argv) == 4:
        return cmd_replay(Path(argv[2]), Path(argv[3]))
    if cmd == "libc-sanity" and len(argv) == 4:
        return cmd_libc_sanity(Path(argv[2]), Path(argv[3]))
    if cmd == "report" and len(argv) == 5:
        return cmd_report(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
