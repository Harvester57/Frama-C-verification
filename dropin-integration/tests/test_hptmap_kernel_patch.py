"""Host QA tests for the Kernel-Wide Hptmap_core Drop-In (hptmap_kernel_patch)."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
HPT_DIR = DROPIN / "hptmap_kernel_patch"
REPORT = HPT_DIR / "hptmap_kernel_report.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_hptmap_kernel_patch.sh",
    "hptmap_kernel_report.json",
    "hptmap_kernel_report.py",
    "ptests_classification.json",
    "run_hptmap_kernel_dropin.sh",
    "verified_hptmap_kernel.dune",
    "patches/hptmap_kernel.patch",
    "patches/lib_dune_vanilla.patch",
    "patches/lib_dune_v5.patch",
    "reproducers/dune",
    "reproducers/eva_workload_bench.c",
    "reproducers/hptmap_kernel_suite.ml",
)

EXPECTED_DEFECT_IDS = ("HPT-01", "HPT-02", "HPT-03", "HPT-04")
EXPECTED_CONTROL_IDS = ("HPT-01-ctrl", "HPT-02-ctrl", "HPT-03-ctrl", "HPT-04-ctrl")
EXPECTED_STRESS_IDS = (
    "project_copy_and_marshal",
    "datatype_laws",
    "gc_ephemeron_stress",
    "canonical_subtrees_and_comp_scaling",
    "nontrivial_callbacks",
)

REQUIRED_CORE_SYMBOLS = (
    "Hptmap_core_rocq",
    "pt_replace_hc",
    "pt_replace_key_hc",
    "pt_of_list_hc",
    "pt_comp_prefixes",
    "pt_prefix_match",
    "pt_join_hc",
    "pt_generic_join_hc",
    "pt_inter_hc",
    "pt_merge_hc",
    "pt_binary_predicate",
    "pt_compare",
    "pt_add_hc",
    "pt_remove_hc",
    "pt_find",
    "pt_mem",
    "pt_singleton_hc",
)

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^(?:diff --git a/|--- a/)(\S+)", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_hptmap_kernel_footprint_disjointness_and_routing() -> None:
    hpt_files = _patch_files(HPT_DIR / "patches" / "hptmap_kernel.patch")
    dune_van_files = _patch_files(HPT_DIR / "patches" / "lib_dune_vanilla.patch")
    dune_v5_files = _patch_files(HPT_DIR / "patches" / "lib_dune_v5.patch")

    # Strict upstream boundary checks
    assert hpt_files == {"src/lib/utils/hptmap.ml", "src/lib/utils/hptset.ml"}
    assert dune_van_files == {"src/lib/dune"}
    assert dune_v5_files == {"src/lib/dune"}

    all_hpt_files = hpt_files | dune_van_files | dune_v5_files
    for path in all_hpt_files:
        assert not path.startswith(("src/kernel/", "share/libc/", "plugins/eva/src/")), path

    # Zero overlap with all earlier drop-in layers outside sequentially layered src/lib/dune
    earlier = (
        _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
        | _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
        | _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
        | set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
        | set().union(*(_patch_files(p) for p in sorted((DROPIN / "v5_patch" / "patches").glob("*.patch"))))
    )
    assert (all_hpt_files & earlier) == {"src/lib/dune"}

    # Distinct OCaml public library names across all layers
    libs = [
        _public_names(DROPIN / "kernel_patch" / "verified_cores.dune"),
        _public_names(DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune"),
        _public_names(DROPIN / "v4_patch" / "verified_v4_cores.dune"),
        _public_names(DROPIN / "v5_patch" / "verified_v5_cores.dune"),
        _public_names(HPT_DIR / "verified_hptmap_kernel.dune"),
    ]
    all_libs = [name for group in libs for name in group]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_hptmap_kernel" in all_libs

    # Genuine Rocq core routing, typed has_compositional_bool, reduced Obj.repr cap,
    # and zero Obj.magic / assert false / ephemeral wrappers in patch
    patch_text = (HPT_DIR / "patches" / "hptmap_kernel.patch").read_text(encoding="utf-8")
    added = "\n".join(
        line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
    )
    assert "Obj.magic" not in added
    assert "assert false" not in added
    assert "wrap_ephemeral_sub" not in added
    assert "Obj.repr Compositional_bool" not in added
    assert "Obj.repr decide_fast_intersection" not in added
    assert len(re.findall(r"\bObj\.repr\b", added)) <= 4
    assert "has_compositional_bool" in added
    assert "Make_internal" in added
    assert "Comp_enabled" in added
    assert "Comp_disabled" in added
    assert "H.decide_fast_inclusion ( == )" in added
    assert "H.decide_fast_intersection ( == )" in added
    for sym in REQUIRED_CORE_SYMBOLS:
        assert sym in added, f"missing expected verified core symbol {sym}"
    assert "M.mem x s" in added
    assert "M.singleton x ()" in added


@pytest.mark.unit
def test_hptmap_extracted_core_and_shim_integrity() -> None:
    for rel in (
        "hptmap-verified/rocq/extracted/hptmap_core_rocq.ml",
        "hptmap-verified/rocq/extracted/hptmap_core_rocq.mli",
    ):
        path = REPO / rel
        assert path.is_file(), path
        text = path.read_text(encoding="utf-8")
        assert not re.search(r"\bObj\.magic\b", text), path
        assert not re.search(r"\bassert\s+false\b", text), path
        assert not re.search(r"(?<![=!<>])==(?!=)", text), path
        assert not re.search(r"\bref\b|:=|\bmutable\b", text), path

    # Byte-identical zarith_shim.ml between hptmap-verified and fval-verified
    shims = (
        REPO / "fval-verified" / "rocq" / "zarith_shim.ml",
        REPO / "hptmap-verified" / "rocq" / "zarith_shim.ml",
    )
    digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in shims}
    assert len(digests) == 1, f"zarith_shim.ml mismatch: {digests}"


@pytest.mark.unit
def test_hptmap_kernel_report_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["layer"] == "hptmap_kernel_patch"
    assert rep["status"] == "passed"
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["cross_layer_overlaps"] == []
    assert rep["composition"]["library_collisions"] == []

    # Defects & controls (standalone + Unified v5 composed)
    defects = rep["defects"]
    assert defects["expected"] == 4
    assert defects["reproduced_vanilla"] == 4
    assert defects["fixed_standalone"] == 4
    assert defects["fixed_v5_composed"] == 4
    assert tuple(d["id"] for d in defects["details_patched"]) == EXPECTED_DEFECT_IDS
    assert all(d["passed"] is True for d in defects["details_patched"])
    assert all(d["passed"] is True for d in defects["details_v5_composed"])

    controls = rep["controls"]
    assert controls["total"] == 4
    assert controls["passed_vanilla"] == 4
    assert controls["passed_patched"] == 4
    assert controls["passed_v5_composed"] == 4
    assert tuple(c["id"] for c in controls["details_patched"]) == EXPECTED_CONTROL_IDS

    # Stress suites (standalone + Unified v5 composed)
    stresses = rep["stresses"]
    assert stresses["total"] == 5
    assert stresses["passed_patched"] == 5
    assert stresses["passed_v5_composed"] == 5
    assert tuple(s["id"] for s in stresses["details_patched"]) == EXPECTED_STRESS_IDS
    assert all(s["passed"] is True for s in stresses["details_patched"])
    assert all(s["passed"] is True for s in stresses["details_v5_composed"])

    # Upstream ptests: zero unexpected regressions
    pt = rep["ptests"]
    assert pt["total_tests"] >= 1800
    assert pt["unexpected_count"] == 0
    assert pt["patched_exit"] == 0
    assert pt["identical"] + len(pt["classified_diffs"]) == pt["total_tests"]

    # Microbenchmark coverage (including Make_with_compositional_bool all-false add)
    micro = rep["microbenchmark"]
    assert [row["n"] for row in micro] == [64, 256, 1024, 4096]
    for row in micro:
        assert "add_comp_false" in row["ops"]

    # Real Eva workloads overhead <= 1.10x and zero alarm mismatches
    eva = rep["eva_workloads"]
    assert eva["alarm_mismatches"] == []
    assert eva["upstream_geomean_cpu_ratio"] <= 1.10
    assert eva["upstream_geomean_wall_min_ratio"] <= 1.10
    assert len(eva["workloads"]) == 10
    for w in eva["workloads"]:
        assert w["vanilla_rc"] == 0, w["name"]
        assert w["patched_rc"] == 0, w["name"]
        assert w["vanilla_alarm_lines"] == w["patched_alarm_lines"], w["name"]

    # README numerical consistency
    readme = (HPT_DIR / "README.md").read_text(encoding="utf-8")
    assert "4/4" in readme
    for issue in ("#416", "#417", "#418", "#419"):
        assert issue in readme, f"missing {issue} in README.md"
    assert str(pt["total_tests"]) in readme
    assert f"{eva['upstream_geomean_cpu_ratio']:.3f}x" in readme


@pytest.mark.unit
def test_hptmap_kernel_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [*(HPT_DIR / rel for rel in CORE_FILES), Path(__file__)]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    for md in (HPT_DIR / "README.md", HPT_DIR / "TCB_AUDIT.md"):
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
