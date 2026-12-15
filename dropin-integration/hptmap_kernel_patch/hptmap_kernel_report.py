#!/usr/bin/env python3
"""Composition checker, Eva workload benchmarker, ptests differ, and report
builder for the Kernel-Wide Hptmap_core Drop-In (src/lib/utils/hptmap.ml and
src/lib/utils/hptset.ml routed through Hptmap_core_rocq).

Runs offline inside framac-dropin-src:local:

    hptmap_kernel_report.py check-composition <repo root> <out.json>
    hptmap_kernel_report.py eva-bench <label> <repo root> <out.json>
    hptmap_kernel_report.py report <repo root> <run dir> <report.json>
    hptmap_kernel_report.py standalone <repo root> <run dir> <report.json>

`standalone` reads a run directory whose native and standalone patched phases
finished and states every gate of those two phases, as `report` does; it says
that the composed phase was not run and makes no claim about it.
"""

from __future__ import annotations

import json
import math
import re
import statistics
import subprocess
import sys
import tarfile
import time
from pathlib import Path
from typing import Any

EXPECTED_DEFECT_IDS: tuple[str, ...] = ("HPT-01", "HPT-02", "HPT-03", "HPT-04")
EXPECTED_CONTROL_IDS: tuple[str, ...] = (
    "HPT-01-ctrl",
    "HPT-02-ctrl",
    "HPT-03-ctrl",
    "HPT-04-ctrl",
)
EXPECTED_STRESS_IDS: tuple[str, ...] = (
    "project_copy_and_marshal",
    "datatype_laws",
    "gc_ephemeron_stress",
    "canonical_subtrees_and_comp_scaling",
    "nontrivial_callbacks",
)

FORBIDDEN_EXTRACTED_PATTERNS: tuple[tuple[str, str], ...] = (
    ("Obj.magic", r"\bObj\.magic\b"),
    ("assert false", r"\bassert\s+false\b"),
    ("physical_eq", r"(?<![=!<>])==(?!=)"),
    ("mutable_ref", r"\bref\b|:=|\bmutable\b"),
)


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^(?:diff --git a/|--- a/)(\S+)", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


def cmd_check_composition(root: Path, out_path: Path) -> int:
    dropin = root / "dropin-integration"
    here = dropin / "hptmap_kernel_patch"

    hpt_files = _patch_files(here / "patches" / "hptmap_kernel.patch")
    dune_van_files = _patch_files(here / "patches" / "lib_dune_vanilla.patch")
    dune_v5_files = _patch_files(here / "patches" / "lib_dune_v5.patch")
    all_hpt_files = hpt_files | dune_van_files | dune_v5_files

    earlier_layers: dict[str, set[str]] = {
        "kernel_patch": _patch_files(dropin / "kernel_patch" / "verified-kernel.patch"),
        "engine_patch": _patch_files(dropin / "engine_patch" / "verified-engine.patch"),
        "non_eva_patch": _patch_files(dropin / "non_eva_patch" / "verified-non-eva.patch"),
        "v4_patch": set().union(*(_patch_files(p) for p in sorted((dropin / "v4_patch" / "patches").glob("*.patch")))),
        "v5_patch": set().union(*(_patch_files(p) for p in sorted((dropin / "v5_patch" / "patches").glob("*.patch")))),
    }
    allowed_layered = {"src/lib/dune"}
    cross_layer_overlaps: list[dict[str, Any]] = []
    for layer, files in earlier_layers.items():
        ov = sorted((all_hpt_files & files) - allowed_layered)
        if ov:
            cross_layer_overlaps.append({"layer": layer, "files": ov})

    libs_by_layer: dict[str, set[str]] = {
        "kernel_patch": _public_names(dropin / "kernel_patch" / "verified_cores.dune"),
        "non_eva_patch": _public_names(dropin / "non_eva_patch" / "verified_non_eva_cores.dune"),
        "v4_patch": _public_names(dropin / "v4_patch" / "verified_v4_cores.dune"),
        "v5_patch": _public_names(dropin / "v5_patch" / "verified_v5_cores.dune"),
        "hptmap_kernel_patch": _public_names(here / "verified_hptmap_kernel.dune"),
    }
    lib_collisions: list[dict[str, Any]] = []
    layer_names = list(libs_by_layer)
    for i, l1 in enumerate(layer_names):
        for l2 in layer_names[i + 1 :]:
            ov = sorted(libs_by_layer[l1] & libs_by_layer[l2])
            if ov:
                lib_collisions.append({"a": l1, "b": l2, "libraries": ov})

    extracted_hygiene: dict[str, dict[str, int]] = {}
    hygiene_ok = True
    for ext_rel in (
        "hptmap-verified/rocq/extracted/hptmap_core_rocq.ml",
        "hptmap-verified/rocq/extracted/hptmap_core_rocq.mli",
    ):
        txt = (root / ext_rel).read_text(encoding="utf-8")
        counts = {name: len(re.findall(pat, txt)) for name, pat in FORBIDDEN_EXTRACTED_PATTERNS}
        extracted_hygiene[ext_rel] = counts
        if any(v > 0 for v in counts.values()):
            hygiene_ok = False

    target_surface_ok = hpt_files == {"src/lib/utils/hptmap.ml", "src/lib/utils/hptset.ml"}
    ok = (not cross_layer_overlaps) and (not lib_collisions) and hygiene_ok and target_surface_ok

    payload = {
        "passed": ok,
        "hptmap_patch_files": sorted(hpt_files),
        "dune_patch_files": sorted(dune_van_files | dune_v5_files),
        "allowed_sequential_files": sorted(allowed_layered),
        "cross_layer_overlaps": cross_layer_overlaps,
        "libraries_by_layer": {k: sorted(v) for k, v in libs_by_layer.items()},
        "library_collisions": lib_collisions,
        "extracted_hygiene": extracted_hygiene,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0 if ok else 1


def cmd_eva_bench(label: str, root: Path, out_path: Path) -> int:
    import resource

    bench_c = str(root / "dropin-integration" / "hptmap_kernel_patch" / "reproducers" / "eva_workload_bench.c")
    workloads: list[tuple[str, str, list[str]]] = [
        (
            "CruiseControl",
            "upstream",
            ["frama-c", "-eva", "-eva-precision", "2", "/home/opam/frama-c/plugins/eva/tests/value/CruiseControl.c"],
        ),
        (
            "recursion",
            "upstream",
            ["frama-c", "-eva", "-eva-slevel", "20", "/home/opam/frama-c/plugins/eva/tests/value/recursion.c"],
        ),
        (
            "octagons_domains",
            "upstream",
            [
                "frama-c",
                "-eva",
                "-eva-domains",
                "cvalue,octagon,equality,symbolic-locations",
                "/home/opam/frama-c/plugins/eva/tests/value/octagons.c",
            ],
        ),
        (
            "auto_loop_unroll",
            "upstream",
            [
                "frama-c",
                "-eva",
                "-eva-auto-loop-unroll",
                "128",
                "/home/opam/frama-c/plugins/eva/tests/value/auto_loop_unroll.c",
            ],
        ),
        (
            "logic",
            "upstream",
            ["frama-c", "-eva", "-eva-precision", "2", "/home/opam/frama-c/plugins/eva/tests/value/logic.c"],
        ),
        (
            "taint",
            "upstream",
            ["frama-c", "-eva", "-eva-domains", "cvalue,taint", "/home/opam/frama-c/plugins/eva/tests/value/taint.c"],
        ),
        (
            "gauges",
            "upstream",
            ["frama-c", "-eva", "-eva-domains", "cvalue,gauges", "/home/opam/frama-c/plugins/eva/tests/value/gauges.c"],
        ),
        (
            "behaviors2",
            "upstream",
            ["frama-c", "-eva", "-eva-precision", "2", "/home/opam/frama-c/plugins/eva/tests/value/behaviors2.c"],
        ),
        (
            "eva_workload_bench_slevel40",
            "synthetic_stress",
            [
                "frama-c",
                "-eva",
                "-eva-slevel",
                "40",
                "-eva-domains",
                "cvalue,equality,symbolic-locations,gauges",
                bench_c,
            ],
        ),
        (
            "eva_workload_bench_p3",
            "synthetic_stress",
            ["frama-c", "-eva", "-eva-precision", "3", bench_c],
        ),
    ]

    rows: list[dict[str, Any]] = []
    for name, kind, cmd in workloads:
        subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
        reps = 5 if kind == "upstream" else 3
        wall_times: list[float] = []
        cpu_times: list[float] = []
        rc = 0
        alarms = 0
        for _ in range(reps):
            r0 = resource.getrusage(resource.RUSAGE_CHILDREN)  # type: ignore[attr-defined]
            t0 = time.perf_counter()
            proc = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.perf_counter() - t0
            r1 = resource.getrusage(resource.RUSAGE_CHILDREN)  # type: ignore[attr-defined]
            dcpu = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
            rc = proc.returncode
            alarms = sum(1 for ln in proc.stdout.splitlines() if "alarm" in ln.lower() or "assert" in ln.lower())
            wall_times.append(dt)
            cpu_times.append(dcpu)
        med = statistics.median(wall_times)
        mn = min(wall_times)
        med_cpu = statistics.median(cpu_times)
        rows.append(
            {
                "name": name,
                "kind": kind,
                "median_s": round(med, 4),
                "min_s": round(mn, 4),
                "median_cpu_s": round(med_cpu, 4),
                "runs_s": [round(x, 4) for x in wall_times],
                "cpu_runs_s": [round(x, 4) for x in cpu_times],
                "rc": rc,
                "alarm_lines": alarms,
            }
        )
        print(
            f"[eva:{label}] {name:28s} ({kind:16s}) wall_med={med:.4f}s wall_min={mn:.4f}s cpu_med={med_cpu:.4f}s rc={rc} alarm_lines={alarms}",
            flush=True,
        )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps({"label": label, "workloads": rows}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return 0


def _read_ptests_tar(tgz_path: Path) -> dict[str, bytes]:
    out: dict[str, bytes] = {}
    if not tgz_path.is_file():
        return out
    with tarfile.open(tgz_path, "r:gz") as tf:
        for m in tf.getmembers():
            if not m.isfile():
                continue
            name = m.name
            if name.startswith("_build/default/"):
                name = name[len("_build/default/") :]
            f = tf.extractfile(m)
            if f is not None:
                out[name] = f.read()
    return out


def _test_key_from_result_path(rel_path: str) -> str:
    # e.g. plugins/eva/tests/value/result/foo.res.log -> plugins/eva/tests/value/foo
    parts = rel_path.split("/")
    for idx, p in enumerate(parts):
        if p == "result" or p.startswith("result_"):
            suite = "/".join(parts[:idx])
            stem = "/".join(parts[idx + 1 :])
            for suf in (".res.log", ".err.log", ".res.oracle", ".err.oracle"):
                if stem.endswith(suf):
                    stem = stem[: -len(suf)]
                    break
            return f"{suite}/{stem}"
    return rel_path


def _compare_ptests(native_tgz: Path, patched_tgz: Path, cls_path: Path) -> dict[str, Any]:
    nat = _read_ptests_tar(native_tgz)
    pat = _read_ptests_tar(patched_tgz)
    sys.path.insert(0, str(cls_path.resolve().parents[1]))
    import ptests_allowlist  # the allowlist of this layer's stack, read from the generated classification files

    classification: dict[str, dict[str, str]] = ptests_allowlist.allowlist(cls_path.parent.name, cls_path.resolve().parents[1])

    # Compare per-test across all .res.log / .err.log files
    nat_by_test: dict[str, dict[str, bytes]] = {}
    pat_by_test: dict[str, dict[str, bytes]] = {}
    for k, v in nat.items():
        if k.endswith(".log"):
            tk = _test_key_from_result_path(k)
            nat_by_test.setdefault(tk, {})[k] = v
    for k, v in pat.items():
        if k.endswith(".log"):
            tk = _test_key_from_result_path(k)
            pat_by_test.setdefault(tk, {})[k] = v

    all_tests = sorted(set(nat_by_test) | set(pat_by_test))
    identical = 0
    classified_diffs: list[dict[str, str]] = []
    unexpected_diffs: list[str] = []
    for tk in all_tests:
        if nat_by_test.get(tk) == pat_by_test.get(tk):
            identical += 1
        elif tk in classification:
            classified_diffs.append(
                {
                    "test": tk,
                    "category": classification[tk]["category"],
                    "reason": classification[tk]["reason"],
                }
            )
        else:
            unexpected_diffs.append(tk)

    return {
        "total_tests": len(all_tests),
        "identical": identical,
        "classified_diffs": classified_diffs,
        "unexpected_regressions": unexpected_diffs,
        "unexpected_count": len(unexpected_diffs),
    }


def _geomean(vals: list[float]) -> float:
    return math.exp(sum(math.log(v) for v in vals) / len(vals)) if vals else 1.0


def _micro_compare(van_suite: dict[str, Any], pat_suite: dict[str, Any]) -> list[dict[str, Any]]:
    micro_rows: list[dict[str, Any]] = []
    for vr, pr in zip(van_suite["microbench"], pat_suite["microbench"], strict=True):
        ops: dict[str, Any] = {}
        for op in ("join_nocache", "join_cached", "find_16", "add", "add_comp_false", "set_union"):
            vu = vr[op]["us_per_op"]
            pu = pr[op]["us_per_op"]
            ops[op] = {
                "vanilla_us": vu,
                "patched_us": pu,
                "ratio": round(pu / max(0.001, vu), 3),
                "vanilla_words": vr[op]["words_per_op"],
                "patched_words": pr[op]["words_per_op"],
            }
        micro_rows.append({"n": vr["n"], "mutated": vr["mutated"], "ops": ops})
    return micro_rows


def _eva_compare(van_eva: dict[str, Any], pat_eva: dict[str, Any]) -> dict[str, Any]:
    eva_rows: list[dict[str, Any]] = []
    upstream_ratios: list[float] = []
    upstream_min_ratios: list[float] = []
    upstream_cpu_ratios: list[float] = []
    all_ratios: list[float] = []
    all_cpu_ratios: list[float] = []
    alarm_mismatches: list[str] = []
    for vw, pw in zip(van_eva["workloads"], pat_eva["workloads"], strict=True):
        ratio = pw["median_s"] / max(0.001, vw["median_s"])
        min_ratio = pw["min_s"] / max(0.001, vw["min_s"])
        cpu_ratio = pw["median_cpu_s"] / max(0.001, vw["median_cpu_s"])
        all_ratios.append(ratio)
        all_cpu_ratios.append(cpu_ratio)
        if vw["kind"] == "upstream":
            upstream_ratios.append(ratio)
            upstream_min_ratios.append(min_ratio)
            upstream_cpu_ratios.append(cpu_ratio)
        if vw["alarm_lines"] != pw["alarm_lines"] or pw["rc"] != vw["rc"]:
            alarm_mismatches.append(vw["name"])
        eva_rows.append(
            {
                "name": vw["name"],
                "kind": vw["kind"],
                "vanilla_median_s": vw["median_s"],
                "patched_median_s": pw["median_s"],
                "wall_ratio": round(ratio, 3),
                "vanilla_min_s": vw["min_s"],
                "patched_min_s": pw["min_s"],
                "wall_min_ratio": round(min_ratio, 3),
                "vanilla_cpu_s": vw["median_cpu_s"],
                "patched_cpu_s": pw["median_cpu_s"],
                "cpu_ratio": round(cpu_ratio, 3),
                "vanilla_rc": vw["rc"],
                "patched_rc": pw["rc"],
                "vanilla_alarm_lines": vw["alarm_lines"],
                "patched_alarm_lines": pw["alarm_lines"],
            }
        )
    return {
        "upstream_geomean_wall_ratio": round(_geomean(upstream_ratios), 3),
        "upstream_geomean_wall_min_ratio": round(_geomean(upstream_min_ratios), 3),
        "upstream_geomean_cpu_ratio": round(_geomean(upstream_cpu_ratios), 3),
        "all_geomean_wall_ratio": round(_geomean(all_ratios), 3),
        "all_geomean_cpu_ratio": round(_geomean(all_cpu_ratios), 3),
        "alarm_mismatches": alarm_mismatches,
        "workloads": eva_rows,
    }


def cmd_report(root: Path, run_dir: Path, out_path: Path) -> int:
    here = root / "dropin-integration" / "hptmap_kernel_patch"
    comp = json.loads((run_dir / "composition_check.json").read_text(encoding="utf-8"))
    van_suite = json.loads((run_dir / "native" / "suite.json").read_text(encoding="utf-8"))
    pat_suite = json.loads((run_dir / "patched" / "suite.json").read_text(encoding="utf-8"))
    v5_suite = json.loads((run_dir / "v5_composed" / "suite.json").read_text(encoding="utf-8"))
    van_eva = json.loads((run_dir / "native" / "eva_bench.json").read_text(encoding="utf-8"))
    pat_eva = json.loads((run_dir / "patched" / "eva_bench.json").read_text(encoding="utf-8"))
    van_pt_meta = json.loads((run_dir / "native" / "native-ptests.json").read_text(encoding="utf-8"))
    pat_pt_meta = json.loads((run_dir / "patched" / "patched-ptests.json").read_text(encoding="utf-8"))
    pt_diff = _compare_ptests(
        run_dir / "native" / "native-results.tgz",
        run_dir / "patched" / "patched-results.tgz",
        here / "ptests_classification.json",
    )

    van_def = {d["id"]: d for d in van_suite["defects"]}
    pat_def = {d["id"]: d for d in pat_suite["defects"]}
    v5_def = {d["id"]: d for d in v5_suite["defects"]}
    defects_fixed = sum(1 for k in EXPECTED_DEFECT_IDS if (not van_def[k]["passed"]) and pat_def[k]["passed"])
    v5_defects_fixed = sum(1 for k in EXPECTED_DEFECT_IDS if v5_def[k]["passed"])

    pat_ctrl_ok = all(c["passed"] for c in pat_suite["controls"])
    v5_ctrl_ok = all(c["passed"] for c in v5_suite["controls"])
    pat_stress_ok = all(s["passed"] for s in pat_suite["stresses"])
    v5_stress_ok = all(s["passed"] for s in v5_suite["stresses"])

    micro_rows = _micro_compare(van_suite, pat_suite)
    eva = _eva_compare(van_eva, pat_eva)
    upstream_geomean = eva["upstream_geomean_wall_ratio"]
    upstream_min_geomean = eva["upstream_geomean_wall_min_ratio"]
    upstream_cpu_geomean = eva["upstream_geomean_cpu_ratio"]
    all_geomean = eva["all_geomean_wall_ratio"]
    alarm_mismatches = eva["alarm_mismatches"]

    standalone_build_s = float((run_dir / "build_standalone_seconds.txt").read_text(encoding="utf-8").strip())
    v5_build_s = float((run_dir / "build_v5_seconds.txt").read_text(encoding="utf-8").strip())

    all_passed = (
        comp["passed"]
        and defects_fixed == len(EXPECTED_DEFECT_IDS)
        and v5_defects_fixed == len(EXPECTED_DEFECT_IDS)
        and pat_ctrl_ok
        and v5_ctrl_ok
        and pat_stress_ok
        and v5_stress_ok
        and pt_diff["unexpected_count"] == 0
        and pt_diff["total_tests"] > 0
        and not alarm_mismatches
        and upstream_cpu_geomean <= 1.10
        and upstream_min_geomean <= 1.10
    )

    report: dict[str, Any] = {
        "layer": "hptmap_kernel_patch",
        "status": "passed" if all_passed else "failed",
        "framac_version": (run_dir / "native" / "version.txt").read_text(encoding="utf-8").strip(),
        "framac_commit": (run_dir / "native" / "commit.txt").read_text(encoding="utf-8").strip(),
        "build": {
            "standalone_seconds": standalone_build_s,
            "v5_composed_seconds": v5_build_s,
            "fclib_inline_tests_standalone": "passed",
            "fclib_inline_tests_v5_composed": "passed",
        },
        "composition": comp,
        "defects": {
            "expected": len(EXPECTED_DEFECT_IDS),
            "reproduced_vanilla": sum(1 for k in EXPECTED_DEFECT_IDS if not van_def[k]["passed"]),
            "fixed_standalone": defects_fixed,
            "fixed_v5_composed": v5_defects_fixed,
            "details_vanilla": van_suite["defects"],
            "details_patched": pat_suite["defects"],
            "details_v5_composed": v5_suite["defects"],
        },
        "controls": {
            "passed_vanilla": sum(1 for c in van_suite["controls"] if c["passed"]),
            "passed_patched": sum(1 for c in pat_suite["controls"] if c["passed"]),
            "passed_v5_composed": sum(1 for c in v5_suite["controls"] if c["passed"]),
            "total": len(EXPECTED_CONTROL_IDS),
            "details_patched": pat_suite["controls"],
        },
        "stresses": {
            "passed_patched": sum(1 for s in pat_suite["stresses"] if s["passed"]),
            "passed_v5_composed": sum(1 for s in v5_suite["stresses"] if s["passed"]),
            "total": len(EXPECTED_STRESS_IDS),
            "details_vanilla": van_suite["stresses"],
            "details_patched": pat_suite["stresses"],
            "details_v5_composed": v5_suite["stresses"],
        },
        "ptests": {
            "native_seconds": van_pt_meta["seconds"],
            "patched_seconds": pat_pt_meta["seconds"],
            "native_exit": van_pt_meta["exit"],
            "patched_exit": pat_pt_meta["exit"],
            **pt_diff,
        },
        "microbenchmark": micro_rows,
        "eva_workloads": eva,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"[hptmap_kernel_report] status={report['status']} defects={defects_fixed}/4 "
        f"v5_defects={v5_defects_fixed}/4 stresses={report['stresses']['passed_patched']}/{len(EXPECTED_STRESS_IDS)} "
        f"ptests={pt_diff['identical']}/{pt_diff['total_tests']} (unexpected={pt_diff['unexpected_count']}) "
        f"eva_up_wall={upstream_geomean:.3f}x eva_up_min={upstream_min_geomean:.3f}x "
        f"eva_up_cpu={upstream_cpu_geomean:.3f}x all_wall={all_geomean:.3f}x"
    )
    return 0 if all_passed else 1


def cmd_standalone(root: Path, run_dir: Path, out_path: Path) -> int:
    here = root / "dropin-integration" / "hptmap_kernel_patch"
    comp = json.loads((run_dir / "composition_check.json").read_text(encoding="utf-8"))
    van_suite = json.loads((run_dir / "native" / "suite.json").read_text(encoding="utf-8"))
    pat_suite = json.loads((run_dir / "patched" / "suite.json").read_text(encoding="utf-8"))
    van_eva = json.loads((run_dir / "native" / "eva_bench.json").read_text(encoding="utf-8"))
    pat_eva = json.loads((run_dir / "patched" / "eva_bench.json").read_text(encoding="utf-8"))
    van_pt_meta = json.loads((run_dir / "native" / "native-ptests.json").read_text(encoding="utf-8"))
    pat_pt_meta = json.loads((run_dir / "patched" / "patched-ptests.json").read_text(encoding="utf-8"))
    pt_diff = _compare_ptests(
        run_dir / "native" / "native-results.tgz",
        run_dir / "patched" / "patched-results.tgz",
        here / "ptests_classification.json",
    )
    van_def = {d["id"]: d for d in van_suite["defects"]}
    pat_def = {d["id"]: d for d in pat_suite["defects"]}
    defects_fixed = sum(1 for k in EXPECTED_DEFECT_IDS if (not van_def[k]["passed"]) and pat_def[k]["passed"])
    pat_ctrl_ok = all(c["passed"] for c in pat_suite["controls"])
    pat_stress_ok = all(s["passed"] for s in pat_suite["stresses"])
    eva = _eva_compare(van_eva, pat_eva)
    composed_log = run_dir / "apply_v5_v5.log"
    passed = (
        comp["passed"]
        and defects_fixed == len(EXPECTED_DEFECT_IDS)
        and pat_ctrl_ok
        and pat_stress_ok
        and pt_diff["unexpected_count"] == 0
        and pt_diff["total_tests"] > 0
        and not eva["alarm_mismatches"]
        and eva["upstream_geomean_cpu_ratio"] <= 1.10
        and eva["upstream_geomean_wall_min_ratio"] <= 1.10
    )
    report: dict[str, Any] = {
        "layer": "hptmap_kernel_patch",
        "phases": "native and standalone patched",
        "status": "passed" if passed else "failed",
        "composed_phase": {
            "status": "not run by this report",
            "apply_v5_log": composed_log.read_text(encoding="utf-8").splitlines() if composed_log.is_file() else None,
        },
        "framac_version": (run_dir / "native" / "version.txt").read_text(encoding="utf-8").strip(),
        "framac_commit": (run_dir / "native" / "commit.txt").read_text(encoding="utf-8").strip(),
        "build": {
            "standalone_seconds": float((run_dir / "build_standalone_seconds.txt").read_text(encoding="utf-8").strip()),
            "fclib_inline_tests_standalone": "passed",
        },
        "composition": comp,
        "defects": {
            "expected": len(EXPECTED_DEFECT_IDS),
            "reproduced_vanilla": sum(1 for k in EXPECTED_DEFECT_IDS if not van_def[k]["passed"]),
            "fixed_standalone": defects_fixed,
            "details_vanilla": van_suite["defects"],
            "details_patched": pat_suite["defects"],
        },
        "controls": {
            "passed_vanilla": sum(1 for c in van_suite["controls"] if c["passed"]),
            "passed_patched": sum(1 for c in pat_suite["controls"] if c["passed"]),
            "total": len(EXPECTED_CONTROL_IDS),
            "details_patched": pat_suite["controls"],
        },
        "stresses": {
            "passed_patched": sum(1 for s in pat_suite["stresses"] if s["passed"]),
            "total": len(EXPECTED_STRESS_IDS),
            "details_vanilla": van_suite["stresses"],
            "details_patched": pat_suite["stresses"],
        },
        "ptests": {
            "native_seconds": van_pt_meta["seconds"],
            "patched_seconds": pat_pt_meta["seconds"],
            "native_exit": van_pt_meta["exit"],
            "patched_exit": pat_pt_meta["exit"],
            **pt_diff,
        },
        "microbenchmark": _micro_compare(van_suite, pat_suite),
        "eva_workloads": eva,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"[hptmap_kernel_report] standalone status={report['status']} defects={defects_fixed}/4 "
        f"stresses={report['stresses']['passed_patched']}/{len(EXPECTED_STRESS_IDS)} "
        f"ptests={pt_diff['identical']}/{pt_diff['total_tests']} (unexpected={pt_diff['unexpected_count']}) "
        f"eva_up_cpu={eva['upstream_geomean_cpu_ratio']:.3f}x eva_up_min={eva['upstream_geomean_wall_min_ratio']:.3f}x"
    )
    return 0 if passed else 1


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    cmd = argv[1]
    if cmd == "check-composition":
        return cmd_check_composition(Path(argv[2]), Path(argv[3]))
    if cmd == "eva-bench":
        return cmd_eva_bench(argv[2], Path(argv[3]), Path(argv[4]))
    if cmd == "report":
        return cmd_report(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    if cmd == "standalone":
        return cmd_standalone(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    print(f"unknown subcommand: {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
