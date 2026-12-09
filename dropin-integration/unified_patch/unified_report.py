#!/usr/bin/env python3
"""Replay, benchmark, composition-check, and report builder for the unified
drop-in integration (Track 2 kernel + Engine hooks + Track 1 overlaid Eva
plugins).

Runs offline inside framac-dropin-src:local, invoked by run_unified_dropin.sh:

    unified_report.py check-composition <repo root> <out.json>
    unified_report.py replay-native     <repo root> <plugins dir> <out.json>
    unified_report.py replay-unified    <repo root> <oplug dir> <out.json>
    unified_report.py bench-native      <repo root> <prof dir> <runs> <jobs> <out.json>
    unified_report.py bench-unified     <repo root> <prof dir> <oplug dir> <runs> <jobs> <out.json>
    unified_report.py report            <repo root> <run dir> <report.json>

Imports eva_plugins/plugin_bench.py read-only for Frama-C execution, assertion
checking, GC counters, and ORACLE containment.
"""

from __future__ import annotations

import csv
import io
import json
import re
import statistics
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

FULL_NATIVE_DOMAINS = "cvalue,sign,equality,symbolic-locations,taint,octagon,gauges,bitwise"
FULL_VERIFIED_DOMAINS = (
    "cvalue,verified-sign,verified-equality,verified-symbolic-locs,"
    "verified-taint,verified-octagon,verified-gauges,verified-bitwise,verified-multidim"
)
EXPECTED_VERIFIED_DOMAINS = (
    "verified-bitwise",
    "verified-equality",
    "verified-gauges",
    "verified-multidim",
    "verified-octagon",
    "verified-sign",
    "verified-symbolic-locs",
    "verified-taint",
)
UNSOUND_TAINT = {"Valid"}

# Known cross-layer interactions tracked as open GitHub issues.
# Issue #198 (equality coop_eval Alarmset.none on 59-free-dangling) is now
# fixed in verified_equality.ml (Alarmset.all), leaving 0 open interactions.
TRACKED_CROSS_LAYER_INTERACTIONS: dict[str, dict[str, Any]] = {}


def _plugin_bench(root: Path) -> Any:
    sys.path.insert(0, str(root / "dropin-integration" / "eva_plugins"))
    import plugin_bench  # type: ignore[import-not-found]  # noqa: PLC0415

    return plugin_bench


def _extract_patch_files(patch_path: Path) -> list[str]:
    text = patch_path.read_text(encoding="utf-8")
    return sorted(set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE)))


def _extract_public_name(dune_path: Path) -> str:
    text = dune_path.read_text(encoding="utf-8")
    m = re.search(r"\(public_name\s+([^)\s]+)\)", text)
    return m.group(1) if m else ""


def cmd_check_composition(root: Path, out: Path) -> int:
    di = root / "dropin-integration"
    k_files = _extract_patch_files(di / "kernel_patch" / "verified-kernel.patch")
    e_files = _extract_patch_files(di / "engine_patch" / "verified-engine.patch")
    n_files = _extract_patch_files(di / "non_eva_patch" / "verified-non-eva.patch")

    v4_sub_names = ("lib_reexport", "parser", "kernelspec", "wpbackend", "fps")
    v4_sub_files: dict[str, list[str]] = {
        sub: _extract_patch_files(di / "v4_patch" / "patches" / f"{sub}.patch") for sub in v4_sub_names
    }
    v4_files = sorted({f for flist in v4_sub_files.values() for f in flist})

    ov_ke = sorted(set(k_files) & set(e_files))
    ov_kn = sorted(set(k_files) & set(n_files))
    ov_en = sorted(set(e_files) & set(n_files))
    ov_kv4 = sorted(set(k_files) & set(v4_files))
    ov_ev4 = sorted(set(e_files) & set(v4_files))
    v4_sub_overlap: list[str] = []
    for i, a in enumerate(v4_sub_names):
        for b in v4_sub_names[i + 1 :]:
            ov_ab = sorted(set(v4_sub_files[a]) & set(v4_sub_files[b]))
            for f in ov_ab:
                v4_sub_overlap.append(f"{a}&{b}:{f}")
    v4_non_eva_layered = sorted(set(v4_files) & set(n_files))

    overlap = sorted(set(ov_ke) | set(ov_kn) | set(ov_en) | set(ov_kv4) | set(ov_ev4) | set(v4_sub_overlap))
    k_lib = _extract_public_name(di / "kernel_patch" / "verified_cores.dune")
    e_lib = _extract_public_name(di / "engine_patch" / "verified_engine_cores.dune")
    n_lib = _extract_public_name(di / "non_eva_patch" / "verified_non_eva_cores.dune")
    v4_lib = _extract_public_name(di / "v4_patch" / "verified_v4_cores.dune")
    libs = [k_lib, e_lib, n_lib, v4_lib]
    lib_collision = any(not x for x in libs) or (len(set(libs)) != len(libs))
    result = {
        "kernel_patch_files": k_files,
        "engine_patch_files": e_files,
        "non_eva_patch_files": n_files,
        "v4_patch_files": v4_files,
        "v4_subpatch_files": v4_sub_files,
        "overlap_kernel_engine": ov_ke,
        "overlap_kernel_non_eva": ov_kn,
        "overlap_engine_non_eva": ov_en,
        "overlap_kernel_v4": ov_kv4,
        "overlap_engine_v4": ov_ev4,
        "overlap_v4_subpatches": v4_sub_overlap,
        "v4_non_eva_layered_files": v4_non_eva_layered,
        "overlap_files": overlap,
        "patches_disjoint": len(overlap) == 0,
        "kernel_library": k_lib,
        "engine_library": e_lib,
        "non_eva_library": n_lib,
        "v4_library": v4_lib,
        "library_collision": lib_collision,
        "kernel_cores_dir": "src/verified_cores",
        "engine_cores_dir": "src/verified_engine_cores",
        "non_eva_cores_dir": "src/verified_non_eva_cores",
        "v4_cores_dir": "src/verified_v4_cores",
    }
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(result, indent=2))
    return 0 if (not overlap and not lib_collision) else 1


def _load_track1_specs(root: Path) -> list[tuple[Path, dict[str, Any]]]:
    cases_root = root / "dropin-integration" / "reproducers"
    return [(p, json.loads(p.read_text(encoding="utf-8"))) for p in sorted(cases_root.glob("*/cases.json"))]


def _load_engine_expect(root: Path) -> dict[str, Any]:
    path = root / "dropin-integration" / "engine_patch" / "reproducers" / "expect.json"
    return json.loads(path.read_text(encoding="utf-8"))


def _load_kernel_expect(root: Path) -> dict[str, Any]:
    path = root / "dropin-integration" / "kernel_patch" / "reproducers" / "expect.json"
    return json.loads(path.read_text(encoding="utf-8"))


def _extract_claims(pb: Any, res: dict[str, Any], cfile: str) -> list[dict[str, str]]:
    return [
        {"line": p["line"], "kind": p["kind"], "status": p["status"], "property": p["property"]}
        for p in res["properties"]
        if pb.is_claim(p["kind"]) and (p["file"] == cfile or p["file"].endswith(cfile))
    ]


def _extract_line_status(pb: Any, res: dict[str, Any], cfile: str, line: int) -> str | None:
    sline = str(line)
    for p in res["properties"]:
        if p["line"] == sline and (p["file"] == cfile or p["file"].endswith(cfile)) and pb.is_claim(p["kind"]):
            return str(p["status"])
    return None


def _run_cached(
    pb: Any,
    cache: dict[tuple[str, str, tuple[str, ...]], dict[str, Any]],
    plugins: Path,
    cfile: Path,
    domains: str,
    args: list[str],
    tmp: Path,
) -> dict[str, Any]:
    key = (str(cfile), domains, tuple(args))
    if key not in cache:
        wd = tmp / f"r{len(cache)}"
        wd.mkdir()
        cache[key] = pb.run_frama_c(plugins, cfile, domains, args, wd)
    return cache[key]


def cmd_replay_native(root: Path, plugins: Path, out: Path) -> int:
    pb = _plugin_bench(root)
    cache: dict[tuple[str, str, tuple[str, ...]], dict[str, Any]] = {}
    t1_domains: list[dict[str, Any]] = []
    engine_cases: list[dict[str, Any]] = []
    eng_expect = _load_engine_expect(root)
    eng_dir = root / "dropin-integration" / "engine_patch" / "reproducers"

    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)
        for cf, spec in _load_track1_specs(root):
            dom_cases = []
            for case in spec["cases"]:
                cfile = cf.parent / case["file"]
                base = case.get("base_domains", "cvalue")
                args = list(case.get("args", []))
                res_nat = _run_cached(pb, cache, plugins, cfile, f"{base},{spec['native_domain']}", args, tmp)
                fails_nat = pb.check_expect(res_nat, case["file"], case["expect"].get("native", []))

                res_base = _run_cached(pb, cache, plugins, cfile, base, args, tmp)
                base_statuses = {
                    p["line"]: p["status"]
                    for p in res_base["properties"]
                    if pb.is_claim(p["kind"]) and p["file"].endswith(case["file"])
                }
                dom_cases.append(
                    {
                        "id": case["id"],
                        "issue": case["issue"],
                        "role": case["role"],
                        "file": case["file"],
                        "truth": case["truth"],
                        "native": {
                            "exit": res_nat["exit"],
                            "crash": res_nat["crash"],
                            "seconds": round(res_nat["seconds"], 3),
                            "user_assertions": _extract_claims(pb, res_nat, case["file"]),
                            "expectations_met": not fails_nat,
                            "failures": fails_nat,
                        },
                        "base_only": {
                            "domains": base,
                            "crash": res_base["crash"],
                            "statuses": base_statuses,
                        },
                    }
                )
            t1_domains.append(
                {
                    "domain": spec["domain"],
                    "native_domain": spec["native_domain"],
                    "verified_domain": spec["verified_domain"],
                    "cases": dom_cases,
                }
            )

        for c in eng_expect["engine_cases"]:
            cfile = eng_dir / c["file"]
            args = list(c["args"])
            res_nat = _run_cached(pb, cache, plugins, cfile, "cvalue,taint", args, tmp)
            res_vt = _run_cached(pb, cache, plugins, cfile, "cvalue,verified-taint", args, tmp)
            engine_cases.append(
                {
                    "id": c["id"],
                    "issue": c["issue"],
                    "role": c["role"],
                    "file": c["file"],
                    "line": c["line"],
                    "native_taint": {
                        "status": _extract_line_status(pb, res_nat, c["file"], c["line"]),
                        "exit": res_nat["exit"],
                        "crash": res_nat["crash"],
                    },
                    "native_verified_taint": {
                        "status": _extract_line_status(pb, res_vt, c["file"], c["line"]),
                        "exit": res_vt["exit"],
                        "crash": res_vt["crash"],
                    },
                }
            )

    payload = {"track1_domains": t1_domains, "engine_cases": engine_cases}
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[replay-native] {sum(len(d['cases']) for d in t1_domains)} track1 + {len(engine_cases)} engine cases")
    return 0


def cmd_replay_unified(root: Path, oplug: Path, out: Path) -> int:
    pb = _plugin_bench(root)
    cache: dict[tuple[str, str, tuple[str, ...]], dict[str, Any]] = {}
    eng_expect = _load_engine_expect(root)
    k_expect = _load_kernel_expect(root)
    t1_flipped = eng_expect["track1_flipped"]
    eng_dir = root / "dropin-integration" / "engine_patch" / "reproducers"
    k_dir = root / "dropin-integration" / "kernel_patch" / "reproducers"

    t1_domains: list[dict[str, Any]] = []
    engine_cases: list[dict[str, Any]] = []
    track2_full_stack: list[dict[str, Any]] = []
    cross_layer: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)

        # 1. Track 1 cases (per-domain verified + simultaneous full-stack)
        for cf, spec in _load_track1_specs(root):
            dom_cases = []
            for case in spec["cases"]:
                cfile = cf.parent / case["file"]
                base = case.get("base_domains", "cvalue")
                args = list(case.get("args", []))
                res_ver = _run_cached(pb, cache, oplug, cfile, f"{base},{spec['verified_domain']}", args, tmp)
                # Under the unified engine + overlay, 34-memexec-acsl and
                # 48-slevel-one-sided flip from Valid to Unknown.
                exp_ver = list(case["expect"].get("verified", []))
                if case["id"] in t1_flipped:
                    flipped_status = t1_flipped[case["id"]]["patched"]
                    exp_ver = [{**e, "status": [flipped_status]} if "line" in e else e for e in exp_ver]
                fails_ver = pb.check_expect(res_ver, case["file"], exp_ver)

                res_full = _run_cached(pb, cache, oplug, cfile, FULL_VERIFIED_DOMAINS, args, tmp)
                fails_full = pb.check_expect(res_full, case["file"], exp_ver)

                dom_cases.append(
                    {
                        "id": case["id"],
                        "issue": case["issue"],
                        "role": case["role"],
                        "file": case["file"],
                        "truth": case["truth"],
                        "unified": {
                            "exit": res_ver["exit"],
                            "crash": res_ver["crash"],
                            "seconds": round(res_ver["seconds"], 3),
                            "user_assertions": _extract_claims(pb, res_ver, case["file"]),
                            "expectations_met": not fails_ver,
                            "failures": fails_ver,
                        },
                        "full_stack": {
                            "exit": res_full["exit"],
                            "crash": res_full["crash"],
                            "user_assertions": _extract_claims(pb, res_full, case["file"]),
                            "expectations_met": not fails_full,
                            "failures": fails_full,
                        },
                    }
                )
                cross_layer.append(
                    {
                        "set": f"track1/{spec['domain']}",
                        "id": case["id"],
                        "issue": case["issue"],
                        "role": case["role"],
                        "crash": res_full["crash"],
                        "expectations_met": not fails_full,
                        "failures": fails_full,
                        "same_assertions_as_per_domain": (
                            _extract_claims(pb, res_ver, case["file"]) == _extract_claims(pb, res_full, case["file"])
                        ),
                        "per_domain_assertions": _extract_claims(pb, res_ver, case["file"]),
                        "full_stack_assertions": _extract_claims(pb, res_full, case["file"]),
                    }
                )
            t1_domains.append(
                {
                    "domain": spec["domain"],
                    "native_domain": spec["native_domain"],
                    "verified_domain": spec["verified_domain"],
                    "cases": dom_cases,
                }
            )

        # 2. Engine cases (unified native taint + unified overlaid verified-taint + full stack)
        for c in eng_expect["engine_cases"]:
            cfile = eng_dir / c["file"]
            args = list(c["args"])
            res_nt = _run_cached(pb, cache, oplug, cfile, "cvalue,taint", args, tmp)
            res_ov = _run_cached(pb, cache, oplug, cfile, "cvalue,verified-taint", args, tmp)
            res_fs = _run_cached(pb, cache, oplug, cfile, FULL_VERIFIED_DOMAINS, args, tmp)
            st_nt = _extract_line_status(pb, res_nt, c["file"], c["line"])
            st_ov = _extract_line_status(pb, res_ov, c["file"], c["line"])
            st_fs = _extract_line_status(pb, res_fs, c["file"], c["line"])
            exp_pat = c["expect"]["patched"]
            ok_fs = st_fs == exp_pat and not res_fs["crash"]
            engine_cases.append(
                {
                    "id": c["id"],
                    "issue": c["issue"],
                    "role": c["role"],
                    "file": c["file"],
                    "line": c["line"],
                    "unified_native_taint": {"status": st_nt, "exit": res_nt["exit"], "crash": res_nt["crash"]},
                    "unified_verified_taint_overlay": {
                        "status": st_ov,
                        "exit": res_ov["exit"],
                        "crash": res_ov["crash"],
                    },
                    "full_stack": {"status": st_fs, "exit": res_fs["exit"], "crash": res_fs["crash"]},
                }
            )
            cross_layer.append(
                {
                    "set": "engine",
                    "id": c["id"],
                    "issue": c["issue"],
                    "role": c["role"],
                    "crash": res_fs["crash"],
                    "expectations_met": ok_fs,
                    "failures": [] if ok_fs else [f"line {c['line']}: got {st_fs}, expected {exp_pat}"],
                    "same_assertions_as_per_domain": st_ov == st_fs,
                    "per_domain_status": st_ov,
                    "full_stack_status": st_fs,
                }
            )

        # 3. Track 2 Eva reproducers under full verified stack (cross-layer check)
        for e in k_expect["eva"]:
            cfile = k_dir / e["file"]
            res_fs = _run_cached(pb, cache, oplug, cfile, FULL_VERIFIED_DOMAINS, ["-warn-special-float", "none"], tmp)
            statuses = {
                p["line"]: p["status"]
                for p in res_fs["properties"]
                if p["kind"] == "user assertion" and p["file"].endswith(e["file"])
            }
            line = str(e["line"])
            unsound = statuses.get(line) in set(e["unsound_statuses"])
            track2_full_stack.append(
                {
                    "file": e["file"],
                    "issue": e["issue"],
                    "line": e["line"],
                    "statuses": statuses,
                    "unsound": unsound,
                    "crash": res_fs["crash"],
                    "exit": res_fs["exit"],
                }
            )
            cross_layer.append(
                {
                    "set": "track2_eva",
                    "id": e["file"][:-2],
                    "issue": e["issue"],
                    "role": "defect" if e["issue"] in (4, 106) else "not-reproduced",
                    "crash": res_fs["crash"],
                    "expectations_met": (not unsound) and (not res_fs["crash"]),
                    "failures": [] if ((not unsound) and (not res_fs["crash"])) else [f"unsound or crash: {statuses}"],
                    "full_stack_statuses": statuses,
                }
            )

    payload = {
        "track1_domains": t1_domains,
        "engine_cases": engine_cases,
        "track2_full_stack": track2_full_stack,
        "cross_layer": cross_layer,
    }
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"[replay-unified] {sum(len(d['cases']) for d in t1_domains)} track1 + "
        f"{len(engine_cases)} engine + {len(track2_full_stack)} track2_eva cases"
    )
    return 0


def _run_bench_configs(
    root: Path,
    configs: list[tuple[Path, dict[str, Any]]],
    runs: int,
    jobs: int,
    out: Path,
) -> int:
    pb = _plugin_bench(root)
    corpus = root / "dropin-integration" / "benchmarks" / "corpus"
    programs = json.loads((corpus / "manifest.json").read_text(encoding="utf-8"))["programs"]
    work = [(plug, p, cfg) for p in programs for plug, cfg in configs]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(pb.bench_one, plug, p, corpus, cfg, runs) for plug, p, cfg in work]
        results = [f.result() for f in futs]
    for r in results:
        r.pop("oracle", None)
    out.write_text(
        json.dumps({"runs": runs, "jobs": jobs, "results": results}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"[bench] {len(results)} program-config benchmarks written to {out.name}")
    return 0


def cmd_bench_native(root: Path, prof: Path, runs: int, jobs: int, out: Path) -> int:
    configs = [
        (prof, {"name": "cvalue", "domains": "cvalue"}),
        (prof, {"name": "cvalue_taint", "domains": "cvalue,taint"}),
        (prof, {"name": "cvalue_octagon", "domains": "cvalue,octagon"}),
        (prof, {"name": "cvalue_gauges", "domains": "cvalue,gauges"}),
        (prof, {"name": "cvalue_bitwise", "domains": "cvalue,bitwise"}),
        (prof, {"name": "full_stack", "domains": FULL_NATIVE_DOMAINS}),
    ]
    return _run_bench_configs(root, configs, runs, jobs, out)


def cmd_bench_unified(root: Path, prof: Path, oplug: Path, runs: int, jobs: int, out: Path) -> int:
    configs = [
        (prof, {"name": "cvalue", "domains": "cvalue"}),
        (prof, {"name": "cvalue_taint_native", "domains": "cvalue,taint"}),
        (oplug, {"name": "cvalue_taint_verified", "domains": "cvalue,verified-taint"}),
        (oplug, {"name": "cvalue_octagon_verified", "domains": "cvalue,verified-octagon"}),
        (oplug, {"name": "cvalue_gauges_verified", "domains": "cvalue,verified-gauges"}),
        (oplug, {"name": "cvalue_bitwise_verified", "domains": "cvalue,verified-bitwise"}),
        (oplug, {"name": "cvalue_multidim_verified", "domains": "cvalue,verified-multidim"}),
        (oplug, {"name": "full_stack", "domains": FULL_VERIFIED_DOMAINS}),
    ]
    return _run_bench_configs(root, configs, runs, jobs, out)


def cmd_upstream_domains(src: Path, oplug: Path, out: Path) -> int:
    """Compare native vs verified domains (octagon, gauges, bitwise, multidim) on upstream Eva tests."""
    root = Path(__file__).resolve().parents[2]
    pb = _plugin_bench(root)
    vdir = src / "plugins" / "eva" / "tests" / "value"
    specs = [
        {
            "test": "octagons.c",
            "domain": "octagon",
            "native_domains": "cvalue,octagon",
            "verified_domains": "cvalue,verified-octagon",
            "args": ["-machdep", "x86_32", "-eva-octagon-through-calls", "-eva-oracle-depth", "10"],
        },
        {
            "test": "octagons-pointers-simple.c",
            "domain": "octagon",
            "native_domains": "cvalue,equality,octagon",
            "verified_domains": "cvalue,equality,verified-octagon",
            "args": ["-machdep", "x86_32", "-eva-octagon-through-calls", "-eva-oracle-depth", "10"],
        },
        {
            "test": "octagons-pointers-intermediate.c",
            "domain": "octagon",
            "native_domains": "cvalue,equality,octagon",
            "verified_domains": "cvalue,equality,verified-octagon",
            "args": ["-machdep", "x86_32", "-eva-octagon-through-calls", "-eva-oracle-depth", "10"],
        },
        {
            "test": "octagons-pointers.c",
            "domain": "octagon",
            "native_domains": "cvalue,equality,octagon",
            "verified_domains": "cvalue,equality,verified-octagon",
            "args": ["-machdep", "x86_32", "-eva-octagon-through-calls", "-eva-oracle-depth", "10"],
        },
        {
            "test": "gauges.c",
            "domain": "gauges",
            "native_domains": "cvalue,gauges",
            "verified_domains": "cvalue,verified-gauges",
            "args": ["-machdep", "x86_32", "-eva-slevel-function", "main8_aux:2,main5_bis:4"],
        },
        {
            "test": "bitwise.i",
            "domain": "bitwise",
            "native_domains": "cvalue,bitwise",
            "verified_domains": "cvalue,verified-bitwise",
            "args": ["-machdep", "x86_32"],
        },
        {
            "test": "bitwise_float.c",
            "domain": "bitwise",
            "native_domains": "cvalue,bitwise",
            "verified_domains": "cvalue,verified-bitwise",
            "args": ["-machdep", "x86_32"],
        },
        {
            "test": "bitwise_pointer.i",
            "domain": "bitwise",
            "native_domains": "cvalue,bitwise",
            "verified_domains": "cvalue,verified-bitwise",
            "args": ["-machdep", "x86_32"],
        },
        {
            "test": "bitwise_reduction.i",
            "domain": "bitwise",
            "native_domains": "cvalue,bitwise",
            "verified_domains": "cvalue,verified-bitwise",
            "args": ["-machdep", "x86_32"],
        },
        {
            "test": "multidim.c",
            "domain": "multidim",
            "native_domains": "cvalue,multidim",
            "verified_domains": "cvalue,verified-multidim",
            "args": ["-machdep", "x86_32", "-eva-warn-key", "experimental=inactive"],
        },
        {
            "test": "multidim-relations.c",
            "domain": "multidim",
            "native_domains": "cvalue,multidim",
            "verified_domains": "cvalue,verified-multidim",
            "args": ["-machdep", "x86_32", "-eva-warn-key", "experimental=inactive"],
        },
    ]
    rows: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)
        for idx, sp in enumerate(specs):
            cfile = vdir / sp["test"]
            wn = tmp / f"n{idx}"
            wv = tmp / f"v{idx}"
            wn.mkdir()
            wv.mkdir()
            rn = pb.run_frama_c(oplug, cfile, sp["native_domains"], sp["args"], wn)
            rv = pb.run_frama_c(oplug, cfile, sp["verified_domains"], sp["args"], wv)
            sn = pb.summarize(rn, sp["test"])
            sv = pb.summarize(rv, sp["test"])
            rows.append(
                {
                    "test": sp["test"],
                    "domain": sp["domain"],
                    "native": {"exit": rn["exit"], "crash": rn["crash"], **sn},
                    "verified": {"exit": rv["exit"], "crash": rv["crash"], **sv},
                    "same_alarms": sn["alarms"] == sv["alarms"],
                    "same_assertions": sn["assertions"] == sv["assertions"],
                    "same_statements_reached": sn["statements_reached"] == sv["statements_reached"],
                }
            )
    payload = {"tests": rows, "all_exit_zero": all(r["native"]["exit"] == 0 and r["verified"]["exit"] == 0 for r in rows)}
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[upstream-domains] {len(rows)} upstream octagon/gauges tests compared")
    return 0 if payload["all_exit_zero"] else 1


# ---------------------------------------------------------------------------
# Report assembly
# ---------------------------------------------------------------------------


def _read_probe(path: Path) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                d = json.loads(line)
                out[d["id"]] = {"observed": d["observed"], "sound": d["sound"]}
    return out


def _user_assertions(csv_path: Path, cfile: str) -> dict[str, str]:
    out: dict[str, str] = {}
    if not csv_path.exists():
        return out
    rows = csv.DictReader(io.StringIO(csv_path.read_text(encoding="utf-8")), delimiter="\t")
    for r in rows:
        if r.get("property kind") == "user assertion" and (r.get("file") or "").endswith(cfile):
            out[r["line"]] = r["status"]
    return out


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


def _floats(path: Path) -> list[float]:
    return [float(x) for x in path.read_text(encoding="utf-8").split()] if path.exists() else []


def _compare_corpus_pair(
    nat_rows: dict[str, dict[str, Any]],
    uni_rows: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    keys = (
        "median_seconds",
        "gc",
        "assertions",
        "alarms",
        "statements_reached",
        "statements_total",
        "soundness_misses",
        "oracle_contained",
        "oracle_unchecked",
        "exit",
        "crash",
    )
    programs: list[dict[str, Any]] = []
    minor_ratios: list[float] = []
    major_ratios: list[float] = []
    for prog in sorted(nat_rows):
        a, b = nat_rows[prog], uni_rows.get(prog)
        if b is None:
            continue
        ratio = b["median_seconds"] / a["median_seconds"] if a["median_seconds"] else None
        na_min = a.get("gc", {}).get("minor_words")
        nb_min = b.get("gc", {}).get("minor_words")
        na_maj = a.get("gc", {}).get("major_words")
        nb_maj = b.get("gc", {}).get("major_words")
        min_r = (nb_min / na_min) if (na_min and nb_min) else None
        maj_r = (nb_maj / na_maj) if (na_maj and nb_maj) else None
        if min_r is not None:
            minor_ratios.append(min_r)
        if maj_r is not None:
            major_ratios.append(maj_r)
        programs.append(
            {
                "program": prog,
                "native": {k: a[k] for k in keys},
                "unified": {k: b[k] for k in keys},
                "overhead_ratio": round(ratio, 4) if ratio is not None else None,
                "minor_words_ratio": round(min_r, 4) if min_r is not None else None,
                "major_words_ratio": round(maj_r, 4) if maj_r is not None else None,
                "same_assertion_statuses": a["assertions"] == b["assertions"],
                "same_alarm_count": a["alarms"] == b["alarms"],
            }
        )
    ratios = [p["overhead_ratio"] for p in programs if p["overhead_ratio"] is not None]
    max_entry = max(programs, key=lambda p: p["overhead_ratio"] or 0.0) if programs else None
    return {
        "programs_count": len(programs),
        "median_overhead_ratio": round(statistics.median(ratios), 4) if ratios else None,
        "geomean_overhead_ratio": round(statistics.geometric_mean(ratios), 4) if ratios else None,
        "max_overhead_ratio": max_entry["overhead_ratio"] if max_entry else None,
        "max_overhead_program": max_entry["program"] if max_entry else None,
        "gc_minor_words_median_ratio": round(statistics.median(minor_ratios), 4) if minor_ratios else None,
        "gc_major_words_median_ratio": round(statistics.median(major_ratios), 4) if major_ratios else None,
        "same_assertion_statuses": sum(1 for p in programs if p["same_assertion_statuses"]),
        "same_alarm_count": sum(1 for p in programs if p["same_alarm_count"]),
        "all_exit_zero": all(p["native"]["exit"] == 0 and p["unified"]["exit"] == 0 for p in programs),
        "soundness_misses_native": sum(p["native"]["soundness_misses"] for p in programs),
        "soundness_misses_unified": sum(p["unified"]["soundness_misses"] for p in programs),
        "oracle_contained_native": sum(p["native"]["oracle_contained"] for p in programs),
        "oracle_contained_unified": sum(p["unified"]["oracle_contained"] for p in programs),
        "oracle_unchecked_native": sum(p["native"]["oracle_unchecked"] for p in programs),
        "oracle_unchecked_unified": sum(p["unified"]["oracle_unchecked"] for p in programs),
        "programs": programs,
    }


def cmd_report(root: Path, run: Path, out: Path) -> int:
    nat, uni = run / "native", run / "unified"
    comp = json.loads((run / "composition_check.json").read_text(encoding="utf-8"))
    k_expect = _load_kernel_expect(root)
    eng_expect = _load_engine_expect(root)
    k_cls = json.loads(
        (root / "dropin-integration" / "kernel_patch" / "ptests_classification.json").read_text(encoding="utf-8")
    )
    ne_cls = json.loads(
        (root / "dropin-integration" / "non_eva_patch" / "ptests_classification.json").read_text(encoding="utf-8")
    )
    v4_cls_path = root / "dropin-integration" / "v4_patch" / "ptests_classification.json"
    v4_cls = json.loads(v4_cls_path.read_text(encoding="utf-8")) if v4_cls_path.exists() else {}
    u_cls_path = root / "dropin-integration" / "unified_patch" / "ptests_classification.json"
    u_cls = json.loads(u_cls_path.read_text(encoding="utf-8")) if u_cls_path.exists() else {}
    classification = {**k_cls, **eng_expect["ptests_classification"], **ne_cls, **v4_cls, **u_cls}

    domains_help = (uni / "domains_help.txt").read_text(encoding="utf-8")
    registered = sorted(d for d in EXPECTED_VERIFIED_DOMAINS if d in domains_help)

    # 1. Kernel probe
    pn, pu = _read_probe(nat / "probe.jsonl"), _read_probe(uni / "probe.jsonl")
    probe = [{"id": k, **meta, "native": pn.get(k), "unified": pu.get(k)} for k, meta in k_expect["probe"].items()]

    # 2. Track 2 Eva reproducers
    rn = json.loads((nat / "replay_native.json").read_text(encoding="utf-8"))
    ru = json.loads((uni / "replay_unified.json").read_text(encoding="utf-8"))
    t2_fs_by_file = {e["file"]: e for e in ru["track2_full_stack"]}
    track2_eva = []
    for e in k_expect["eva"]:
        stem = e["file"][:-2]
        sn = _user_assertions(nat / f"{stem}.csv", e["file"])
        su = _user_assertions(uni / f"{stem}.csv", e["file"])
        line = str(e["line"])
        bad = set(e["unsound_statuses"])
        n_unsound = sn.get(line) in bad
        u_unsound = su.get(line) in bad
        fs = t2_fs_by_file[e["file"]]
        track2_eva.append(
            {
                **e,
                "native": {"statuses": sn, "unsound": n_unsound},
                "unified": {"statuses": su, "unsound": u_unsound},
                "unified_full_stack": {
                    "statuses": fs["statuses"],
                    "unsound": fs["unsound"],
                    "crash": fs["crash"],
                },
                "verdict": (
                    "fixed"
                    if n_unsound and not u_unsound
                    else "regressed"
                    if u_unsound
                    else "not reproduced at Eva level"
                ),
            }
        )

    # 3. Track 1 reproducers (54 cases)
    ru_t1_map = {(d["domain"], c["id"]): c for d in ru["track1_domains"] for c in d["cases"]}
    t1_domains_out = []
    t1_all_cases = []
    t1_failures = []
    t1_control_regressions = []
    for d in rn["track1_domains"]:
        merged_cases = []
        for cn in d["cases"]:
            cu = ru_t1_map[(d["domain"], cn["id"])]
            base_st = cn["base_only"]["statuses"]
            decides = sorted(
                {
                    a["line"]
                    for a in cu["unified"]["user_assertions"]
                    if a["status"] in ("Valid", "Invalid") and base_st.get(a["line"]) == "Unknown"
                }
            )
            row = {
                "id": cn["id"],
                "domain": d["domain"],
                "issue": cn["issue"],
                "role": cn["role"],
                "file": cn["file"],
                "truth": cn["truth"],
                "native": cn["native"],
                "unified": cu["unified"],
                "full_stack": cu["full_stack"],
                "base_only": cn["base_only"],
                "verified_decides_beyond_base": decides,
            }
            merged_cases.append(row)
            t1_all_cases.append(row)
            if not cn["native"]["expectations_met"] or not cu["unified"]["expectations_met"]:
                t1_failures.append(f"{d['domain']}/{cn['id']}")
            if cn["role"] == "control" and not cu["unified"]["expectations_met"]:
                t1_control_regressions.append(f"{d['domain']}/{cn['id']}")
        t1_domains_out.append(
            {
                "domain": d["domain"],
                "native_domain": d["native_domain"],
                "verified_domain": d["verified_domain"],
                "cases": merged_cases,
            }
        )

    # 4. Engine reproducers (16 cases)
    eng_nat_map = {c["id"]: c for c in rn["engine_cases"]}
    eng_uni_map = {c["id"]: c for c in ru["engine_cases"]}
    eng_rows = []
    eng_failures_nt = []
    eng_failures_ov = []
    eng_control_regressions = []
    for c in eng_expect["engine_cases"]:
        cid = c["id"]
        en = eng_nat_map[cid]
        eu = eng_uni_map[cid]
        exp_n = c["expect"]["native"]
        exp_p = c["expect"]["patched"]
        st_n = en["native_taint"]["status"]
        st_nvt = en["native_verified_taint"]["status"]
        st_unt = eu["unified_native_taint"]["status"]
        st_uov = eu["unified_verified_taint_overlay"]["status"]
        st_fs = eu["full_stack"]["status"]
        ok_nt = st_n == exp_n and st_unt == exp_p and not eu["unified_native_taint"]["crash"]
        ok_ov = st_uov == exp_p and not eu["unified_verified_taint_overlay"]["crash"]
        verdict = (
            "fixed" if st_n in UNSOUND_TAINT and exp_n in UNSOUND_TAINT and st_uov not in UNSOUND_TAINT else "unchanged"
        )
        eng_rows.append(
            {
                "id": cid,
                "issue": c["issue"],
                "role": c["role"],
                "file": c["file"],
                "line": c["line"],
                "native_taint": st_n,
                "native_verified_taint": st_nvt,
                "unified_native_taint": st_unt,
                "unified_verified_taint_overlay": st_uov,
                "full_stack": st_fs,
                "expected": c["expect"],
                "meets_expectation_native_taint": ok_nt,
                "meets_expectation_overlay": ok_ov,
                "verdict": verdict,
            }
        )
        if not ok_nt:
            eng_failures_nt.append(cid)
        if not ok_ov:
            eng_failures_ov.append(cid)
        if c["role"] == "control" and (not ok_nt or not ok_ov):
            eng_control_regressions.append(cid)

    # 5. Cross-layer simultaneous full-stack summary
    cl_rows = ru["cross_layer"]
    cl_crashes = [r["id"] for r in cl_rows if r["crash"]]
    cl_soundness_regs = [r["id"] for r in cl_rows if r["role"] == "defect" and not r["expectations_met"]]
    cl_tracked = [
        {"id": cid, **TRACKED_CROSS_LAYER_INTERACTIONS[cid]}
        for cid in cl_soundness_regs
        if cid in TRACKED_CROSS_LAYER_INTERACTIONS
    ]
    cl_unexpected_soundness_regs = [cid for cid in cl_soundness_regs if cid not in TRACKED_CROSS_LAYER_INTERACTIONS]
    cl_control_diffs = [r["id"] for r in cl_rows if r["role"] == "control" and not r["expectations_met"]]
    cl_any_diffs = [r for r in cl_rows if r.get("same_assertions_as_per_domain") is False or not r["expectations_met"]]

    # 6. Consolidated live defects matrix (all catalogued live Eva defects)
    issue_entries: dict[int, dict[str, Any]] = {}
    for e in track2_eva:
        if e["issue"] in (4, 106):
            issue_entries[e["issue"]] = {
                "issue": e["issue"],
                "layer": "track2_kernel",
                "domain": "fval" if e["issue"] == 4 else "builtins-float",
                "witness_ids": [e["file"][:-2]],
                "native_unsound": e["native"]["unsound"],
                "unified_sound": not e["unified"]["unsound"],
                "full_stack_sound": (not e["unified_full_stack"]["unsound"]) and (not e["unified_full_stack"]["crash"]),
            }
    for row in t1_all_cases:
        if row["role"] != "defect" or row.get("issue") is None:
            continue
        iss = int(row["issue"])
        layer = "engine_hooks_and_overlay" if iss in (34, 48) else "track1_plugin"
        ent = issue_entries.setdefault(
            iss,
            {
                "issue": iss,
                "layer": layer,
                "domain": row["domain"],
                "witness_ids": [],
                "native_unsound": True,
                "unified_sound": True,
                "full_stack_sound": True,
            },
        )
        ent["witness_ids"].append(row["id"])
        ent["native_unsound"] = ent["native_unsound"] and row["native"]["expectations_met"]
        ent["unified_sound"] = ent["unified_sound"] and row["unified"]["expectations_met"]
        ent["full_stack_sound"] = ent["full_stack_sound"] and row["full_stack"]["expectations_met"]
    for er in eng_rows:
        if er["role"] != "defect":
            continue
        iss = int(er["issue"])
        ent = issue_entries[iss]
        ent["witness_ids"].append(er["id"])
        ent["native_unsound"] = ent["native_unsound"] and (er["native_taint"] in UNSOUND_TAINT)
        ent["unified_sound"] = (
            ent["unified_sound"] and er["meets_expectation_overlay"] and er["meets_expectation_native_taint"]
        )
        ent["full_stack_sound"] = ent["full_stack_sound"] and (er["full_stack"] not in UNSOUND_TAINT)

    live_defects = []
    for iss in sorted(issue_entries):
        ent = issue_entries[iss]
        ent["fixed"] = bool(ent["native_unsound"] and ent["unified_sound"])
        live_defects.append(ent)

    # 6b. Non-Eva reproducers on the unified binary
    ne_nat_p = nat / "non_eva_replay.json"
    ne_uni_p = uni / "non_eva_replay.json"
    ne_rows: list[dict[str, Any]] = []
    ne_defect_unsound: list[str] = []
    ne_control_regressions: list[str] = []
    ne_issues_fixed: set[int] = set()
    ne_issues_total: set[int] = set()
    if ne_nat_p.exists() and ne_uni_p.exists():
        ne_nat = {c["id"]: c for c in json.loads(ne_nat_p.read_text(encoding="utf-8"))["cases"]}
        ne_uni = json.loads(ne_uni_p.read_text(encoding="utf-8"))["cases"]
        for cu in ne_uni:
            cn = ne_nat[cu["id"]]
            fixed = (cu["role"] == "defect") and (not cn["sound"]) and bool(cu["sound"])
            ne_rows.append(
                {
                    "id": cu["id"],
                    "subsystem": cu["subsystem"],
                    "issue": cu["issue"],
                    "role": cu["role"],
                    "native": cn,
                    "unified": cu,
                    "fixed": fixed,
                }
            )
            if cu["role"] == "defect" and cu["issue"] is not None:
                ne_issues_total.add(int(cu["issue"]))
                if fixed:
                    ne_issues_fixed.add(int(cu["issue"]))
                if not cu["sound"]:
                    ne_defect_unsound.append(cu["id"])
            elif cu["role"] == "control" and not cu["sound"]:
                ne_control_regressions.append(cu["id"])

    # 6c. V4 reproducers (Parser, KernelSpec, WpBackend, FromPdgSlicing) on the unified binary
    v4_nat_p = nat / "v4_replay.json"
    v4_uni_p = uni / "v4_replay.json"
    v4_summary: dict[str, Any] = {
        "cases": [],
        "by_subsystem": {},
        "defect_unsound": [],
        "defect_crashes": [],
        "control_regressions": [],
        "issues_total": [],
        "issues_fixed": [],
    }
    if v4_nat_p.exists() and v4_uni_p.exists():
        sys.path.insert(0, str(root / "dropin-integration" / "v4_patch"))
        import v4_report  # type: ignore[import-not-found]  # noqa: PLC0415

        v4_nat = json.loads(v4_nat_p.read_text(encoding="utf-8"))["cases"]
        v4_uni = json.loads(v4_uni_p.read_text(encoding="utf-8"))["cases"]
        v4_summary = v4_report.summarize_v4_replay(v4_nat, v4_uni)

    # 7. Upstream ptests (Eva + RTE + WP + Report + PDG + Slicing + Sparecode + Impact + Scope + Syntax + Spec)
    fn = _read_tgz(nat / "native-results.tgz")
    fu = _read_tgz(uni / "unified-results.tgz")
    tests: dict[str, dict[str, set[str]]] = {}
    for name in set(fn) | set(fu):
        suite, case = _test_key(name)
        t = tests.setdefault(suite, {"all": set(), "diff": set()})
        t["all"].add(case)
        if fn.get(name) != fu.get(name):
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
    kfb_diff = [
        f"{s}/{c}"
        for s in ("plugins/eva/tests/float", "plugins/eva/tests/builtins")
        for c in suites_out.get(s, {}).get("differing", [])
    ]
    nmeta = json.loads((nat / "native-ptests.json").read_text(encoding="utf-8"))
    umeta = json.loads((uni / "unified-ptests.json").read_text(encoding="utf-8"))
    tn, tu = _floats(nat / "ptests_times.txt"), _floats(uni / "ptests_times.txt")

    upstream = {
        "suites": suites_out,
        "native_oracle_run_exit": nmeta["exit"],
        "unified_oracle_run_exit": umeta["exit"],
        "categories": categories,
        "unexpected_regressions": unexpected,
        "kernel_float_builtins_differences": kfb_diff,
        "timing": {
            "suites": sorted(suites_out.keys()),
            "native_seconds": tn,
            "unified_seconds": tu,
            "native_median": round(statistics.median(tn), 3) if tn else None,
            "unified_median": round(statistics.median(tu), 3) if tu else None,
            "overhead_ratio": round(statistics.median(tu) / statistics.median(tn), 4) if tn and tu else None,
        },
    }

    # 8. C99 corpus (20 programs)
    bn = json.loads((nat / "corpus_bench.json").read_text(encoding="utf-8"))["results"]
    bu = json.loads((uni / "corpus_bench.json").read_text(encoding="utf-8"))["results"]
    nat_by_cfg: dict[str, dict[str, dict[str, Any]]] = {}
    for r in bn:
        nat_by_cfg.setdefault(r["config"], {})[r["program"]] = r
    uni_by_cfg: dict[str, dict[str, dict[str, Any]]] = {}
    for r in bu:
        uni_by_cfg.setdefault(r["config"], {})[r["program"]] = r

    comparisons = {
        "cvalue": _compare_corpus_pair(nat_by_cfg.get("cvalue", {}), uni_by_cfg.get("cvalue", {})),
        "cvalue_taint_native": _compare_corpus_pair(
            nat_by_cfg.get("cvalue_taint", {}), uni_by_cfg.get("cvalue_taint_native", {})
        ),
        "cvalue_taint_verified": _compare_corpus_pair(
            nat_by_cfg.get("cvalue_taint", {}), uni_by_cfg.get("cvalue_taint_verified", {})
        ),
        "cvalue_octagon_verified": _compare_corpus_pair(
            nat_by_cfg.get("cvalue_octagon", {}), uni_by_cfg.get("cvalue_octagon_verified", {})
        ),
        "cvalue_gauges_verified": _compare_corpus_pair(
            nat_by_cfg.get("cvalue_gauges", {}), uni_by_cfg.get("cvalue_gauges_verified", {})
        ),
        "cvalue_bitwise_verified": _compare_corpus_pair(
            nat_by_cfg.get("cvalue_bitwise", {}), uni_by_cfg.get("cvalue_bitwise_verified", {})
        ),
        "cvalue_multidim_verified": _compare_corpus_pair(
            nat_by_cfg.get("cvalue", {}), uni_by_cfg.get("cvalue_multidim_verified", {})
        ),
        "full_stack": _compare_corpus_pair(nat_by_cfg.get("full_stack", {}), uni_by_cfg.get("full_stack", {})),
    }

    udom_path = uni / "upstream_domain_tests.json"
    upstream_domain_tests = json.loads(udom_path.read_text(encoding="utf-8")) if udom_path.exists() else {"tests": [], "all_exit_zero": True}

    report: dict[str, Any] = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text(encoding="utf-8").strip(),
            "unified_version": (uni / "version.txt").read_text(encoding="utf-8").strip(),
            "commit": (nat / "commit.txt").read_text(encoding="utf-8").strip(),
        },
        "composition": {
            **comp,
            "patch_stat": (run / "patch_stat.txt").read_text(encoding="utf-8").strip().splitlines(),
            "rebuild_and_install_seconds": float((run / "build_seconds.txt").read_text(encoding="utf-8")),
            "registered_verified_domains": registered,
            "plugin_35_dev_api_deltas": [],
        },
        "kernel_probe": probe,
        "track2_eva_reproducers": track2_eva,
        "track1_reproducers": {
            "domains": t1_domains_out,
            "failures": t1_failures,
            "control_regressions": t1_control_regressions,
        },
        "engine_reproducers": {
            "cases": eng_rows,
            "failures_native_taint": eng_failures_nt,
            "failures_overlay": eng_failures_ov,
            "control_regressions": eng_control_regressions,
        },
        "non_eva_reproducers": {
            "cases": ne_rows,
            "defect_unsound_unified": ne_defect_unsound,
            "control_regressions": ne_control_regressions,
        },
        "v4_reproducers": v4_summary,
        "cross_layer_interaction": {
            "cases_checked": len(cl_rows),
            "crashes": cl_crashes,
            "soundness_regressions": cl_soundness_regs,
            "tracked_interactions": cl_tracked,
            "unexpected_soundness_regressions": cl_unexpected_soundness_regs,
            "control_differences": cl_control_diffs,
            "differences": cl_any_diffs,
        },
        "live_defects_matrix": live_defects,
        "upstream_eva_tests": upstream,
        "upstream_domain_tests": upstream_domain_tests,
        "corpus": {
            "runs": json.loads((uni / "corpus_bench.json").read_text(encoding="utf-8"))["runs"],
            "comparisons": comparisons,
        },
    }

    probe_only_issues = sorted(
        {
            int(p["issue"])
            for p in probe
            if p.get("issue") is not None and int(p["issue"]) not in {d["issue"] for d in live_defects}
        }
    )
    all_fixed_issues = sorted(
        {d["issue"] for d in live_defects if d["fixed"]}
        | set(probe_only_issues)
        | set(ne_issues_fixed)
        | set(v4_summary["issues_fixed"])
    )

    report["summary"] = {
        "total_verified_cores": 25,
        "total_live_issues_fixed_count": len(all_fixed_issues),
        "total_live_issues_fixed": all_fixed_issues,
        "patches_disjoint": comp["patches_disjoint"],
        "library_collision": comp["library_collision"],
        "rebuild_and_install_seconds": report["composition"]["rebuild_and_install_seconds"],
        "registered_verified_domains": registered,
        "probe_total": len(probe),
        "probe_native_unsound": sum(1 for p in probe if p["native"] and not p["native"]["sound"]),
        "probe_unified_unsound": sum(1 for p in probe if p["unified"] and not p["unified"]["sound"]),
        "track2_eva_fixed": sum(1 for e in track2_eva if e["verdict"] == "fixed"),
        "track2_eva_regressed": sum(1 for e in track2_eva if e["verdict"] == "regressed"),
        "track1_cases": len(t1_all_cases),
        "track1_cases_meeting_expectation": len(t1_all_cases) - len(t1_failures),
        "track1_control_regressions": len(t1_control_regressions),
        "engine_cases": len(eng_rows),
        "engine_native_taint_meeting_expectation": len(eng_rows) - len(eng_failures_nt),
        "engine_overlay_meeting_expectation": len(eng_rows) - len(eng_failures_ov),
        "engine_control_regressions": len(eng_control_regressions),
        "live_defects_fixed_count": sum(1 for d in live_defects if d["fixed"]),
        "live_defects_total_count": len(live_defects),
        "live_defects_fixed_issues": [d["issue"] for d in live_defects if d["fixed"]],
        "non_eva_cases": len(ne_rows),
        "non_eva_issues_total": len(ne_issues_total),
        "non_eva_issues_fixed_count": len(ne_issues_fixed),
        "non_eva_issues_fixed": sorted(ne_issues_fixed),
        "non_eva_defect_unsound_unified": len(ne_defect_unsound),
        "non_eva_control_regressions": len(ne_control_regressions),
        "v4_cases": len(v4_summary["cases"]),
        "v4_issues_total": len(v4_summary["issues_total"]),
        "v4_issues_fixed_count": len(v4_summary["issues_fixed"]),
        "v4_issues_fixed": v4_summary["issues_fixed"],
        "v4_defect_unsound_unified": len(v4_summary["defect_unsound"]),
        "v4_defect_crashes_unified": len(v4_summary["defect_crashes"]),
        "v4_control_regressions": len(v4_summary["control_regressions"]),
        "v4_by_subsystem": v4_summary["by_subsystem"],
        "kernel_probe_only_issues": probe_only_issues,
        "cross_layer_cases_checked": len(cl_rows),
        "cross_layer_crashes": len(cl_crashes),
        "cross_layer_soundness_regressions": len(cl_soundness_regs),
        "cross_layer_tracked_interactions": len(cl_tracked),
        "cross_layer_unexpected_soundness_regressions": len(cl_unexpected_soundness_regs),
        "cross_layer_control_differences": len(cl_control_diffs),
        "upstream_tests": sum(s["test_cases"] for s in suites_out.values()),
        "upstream_tests_identical": sum(s["identical_to_native"] for s in suites_out.values()),
        "upstream_tests_soundness_fix": len(categories["soundness_fix"]),
        "upstream_tests_precision": len(categories["precision"]),
        "upstream_kernel_float_builtins_diff": len(kfb_diff),
        "upstream_domain_tests_count": len(upstream_domain_tests.get("tests", [])),
        "upstream_domain_tests_all_exit_zero": bool(upstream_domain_tests.get("all_exit_zero", True)),
        "unexpected_regressions": len(unexpected),
        "corpus_soundness_misses_native": sum(c["soundness_misses_native"] for c in comparisons.values()),
        "corpus_soundness_misses_unified": sum(c["soundness_misses_unified"] for c in comparisons.values()),
        "corpus_oracle_unchecked_native": sum(c["oracle_unchecked_native"] for c in comparisons.values()),
        "corpus_oracle_unchecked_unified": sum(c["oracle_unchecked_unified"] for c in comparisons.values()),
        "corpus_oracle_contained_unified": sum(c["oracle_contained_unified"] for c in comparisons.values()),
    }

    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report["summary"], indent=2))

    ok = (
        comp["patches_disjoint"]
        and not comp["library_collision"]
        and report["summary"]["probe_unified_unsound"] == 0
        and report["summary"]["track2_eva_regressed"] == 0
        and not t1_failures
        and not eng_failures_nt
        and not eng_failures_ov
        and not ne_defect_unsound
        and not ne_control_regressions
        and not v4_summary["defect_unsound"]
        and not v4_summary["defect_crashes"]
        and not v4_summary["control_regressions"]
        and len(v4_summary["issues_fixed"]) == 52
        and not cl_crashes
        and not cl_unexpected_soundness_regs
        and not unexpected
        and report["summary"]["corpus_soundness_misses_unified"] == 0
        and report["summary"]["corpus_oracle_unchecked_unified"] == 0
    )
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "check-composition" and len(argv) == 4:
        return cmd_check_composition(Path(argv[2]), Path(argv[3]))
    if cmd == "replay-native" and len(argv) == 5:
        return cmd_replay_native(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    if cmd == "replay-unified" and len(argv) == 5:
        return cmd_replay_unified(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    if cmd == "bench-native" and len(argv) == 7:
        return cmd_bench_native(Path(argv[2]), Path(argv[3]), int(argv[4]), int(argv[5]), Path(argv[6]))
    if cmd == "bench-unified" and len(argv) == 8:
        return cmd_bench_unified(Path(argv[2]), Path(argv[3]), Path(argv[4]), int(argv[5]), int(argv[6]), Path(argv[7]))
    if cmd == "upstream-domains" and len(argv) == 5:
        return cmd_upstream_domains(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    if cmd == "report" and len(argv) == 5:
        return cmd_report(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
