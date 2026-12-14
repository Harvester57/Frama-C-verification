"""Host QA tests for Drop-In Layer 16 (kernel_v11_patch):
Track 2 complete verified-core wiring across all 10 files under
src/kernel/services/abstract_interp/ on top of the 15-layer 50-core stack.
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
KERNEL_V11 = DROPIN / "kernel_v11_patch"
REPORT_PATH = KERNEL_V11 / "kernel_v11_report.json"
CLASSIFICATION_PATH = KERNEL_V11 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_kernel_v11_patch.sh",
    "kernel_v11_report.json",
    "kernel_v11_report.py",
    "ptests_classification.json",
    "run_kernel_v11_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "int_interval_v11": {"src/kernel/services/abstract_interp/int_interval.ml"},
    "int_val_ival_v11": {
        "src/kernel/services/abstract_interp/int_val.ml",
        "src/kernel/services/abstract_interp/ival.ml",
    },
    "fval_v11": {
        "src/kernel/services/abstract_interp/float_interval.ml",
        "src/kernel/services/abstract_interp/fval.ml",
    },
    "cvalue_offsetmap_v11": {
        "src/kernel/services/abstract_interp/offsetmap.ml",
        "src/kernel/services/abstract_interp/cvalue.ml",
    },
    "model_lmap_v11": {
        "src/kernel/services/abstract_interp/locations.ml",
        "src/kernel/services/abstract_interp/lmap.ml",
        "src/kernel/services/abstract_interp/lmap_bitwise.ml",
    },
}

EXPECTED_ALLOWLIST: set[str] = set().union(*EXPECTED_SUBPATCHES.values())

EXPECTED_REPRO_FILES = (
    "probe_kernel_v11.ml",
    "defect_440_double_rounding.c",
    "control_440_exact_int_to_float.c",
    "defect_443_oob_paste.c",
    "control_443_inbounds_paste.c",
    "precision_trap8_and_residual7.c",
)

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _load_report_module() -> Any:
    mod_path = KERNEL_V11 / "kernel_v11_report.py"
    spec = importlib.util.spec_from_file_location("kernel_v11_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["kernel_v11_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_kernel_v11_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (KERNEL_V11 / fname).is_file(), f"missing core file: {fname}"
    for rname in EXPECTED_REPRO_FILES:
        assert (KERNEL_V11 / "reproducers" / rname).is_file(), f"missing reproducer: {rname}"

    apply_sh = (KERNEL_V11 / "apply_kernel_v11_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_kernel_v11_patch.sh missing {sub}"

    run_sh = (KERNEL_V11 / "run_kernel_v11_dropin.sh").read_text(encoding="utf-8")
    for required_layer in (
        "apply_kernel_patch.sh",
        "apply_engine_patch.sh",
        "apply_non_eva_patch.sh",
        "apply_v4_patch.sh",
        "apply_v5_patch.sh",
        "apply_hptmap_kernel_patch.sh",
        "apply_v6_patch.sh",
        "apply_eva_ext_patch.sh",
        "apply_eva_core_v7_patch.sh",
        "apply_wp_full_v8_patch.sh",
        "apply_cil_acsl_full_v8_patch.sh",
        "apply_wp_gap_v9_patch.sh",
        "apply_eva_gap_v9_patch.sh",
        "apply_eva_tail_v10_patch.sh",
        "apply_glue_v10_patch.sh",
        "apply_kernel_v11_patch.sh",
    ):
        assert required_layer in run_sh, f"run_kernel_v11_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_kernel_v11_subpatches_disjoint_and_allowlisted() -> None:
    patches_dir = KERNEL_V11 / "patches"
    found_patches = sorted(p.stem for p in patches_dir.glob("*.patch"))
    assert found_patches == sorted(EXPECTED_SUBPATCHES.keys())

    seen: dict[str, str] = {}
    for sub, expected_files in EXPECTED_SUBPATCHES.items():
        p = patches_dir / f"{sub}.patch"
        targets = _patch_targets(p)
        assert targets == expected_files, f"{sub}.patch targets {targets} != {expected_files}"
        for target in targets:
            assert target not in seen, f"overlap on {target} between {seen[target]} and {sub}"
            seen[target] = sub

    assert set(seen.keys()) == EXPECTED_ALLOWLIST
    assert len(seen) == 10


@pytest.mark.unit
def test_kernel_v11_composition_no_vendored_no_dummy_glue() -> None:
    mod = _load_report_module()
    audit = mod.check_composition(REPO)
    assert audit["ok"] is True, f"composition audit failed: {audit['errors']}"
    assert audit["target_file_count"] == 10
    assert audit["vendored_count"] == 0
    assert audit["dummy_glue_count"] == 0
    assert len(audit["core_audit"]) == 5
    for core_name, stats in audit["core_audit"].items():
        assert stats["obj_magic"] == 0, f"{core_name} has Obj.magic"
        assert stats["assert_false"] == 0, f"{core_name} has assert false"
        assert stats["phys_eq"] == 0, f"{core_name} has =="
        assert stats["mutable_ref"] == 0, f"{core_name} has mutable ref"


@pytest.mark.unit
def test_kernel_v11_report_and_classification_complete() -> None:
    report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    classification = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))

    assert report["layer"] == "kernel_v11_patch"
    assert report["layer_index"] == 16
    assert report["composition_audit"]["ok"] is True
    assert report["composition_audit"]["vendored_extracted_files"] == 0
    assert report["composition_audit"]["dummy_glue_count"] == 0

    rows = report["replacement_counts"]
    assert len(rows) == 10
    assert {r["file"] for r in rows} == EXPECTED_ALLOWLIST
    assert sum(r["verified_ops_before_l15"] for r in rows) == report["totals"]["verified_ops_before_l15"]
    assert sum(r["verified_ops_after_l16"] for r in rows) == report["totals"]["verified_ops_after_l16"]
    assert sum(r["net_new_ops"] for r in rows) == report["totals"]["net_new_verified_ops"]
    assert report["totals"]["net_new_verified_ops"] > 200
    for r in rows:
        assert r["verified_ops_after_l16"] > r["verified_ops_before_l15"]
        assert r["remaining_scope_boundary"].strip()

    val = report["validation"]
    assert val["build_and_install_ok"] is True
    assert val["probes"]["all_passed"] is True
    assert val["probes"]["l16_failed"] == 0
    assert val["probes"]["l16_passed"] >= 30
    assert val["probes"]["l15_failed"] >= 4

    pt = val["ptests"]
    assert pt["new_crashes"] == 0
    assert pt["unexpected_regressions"] == 0
    assert pt["l15_logs"] == pt["l16_logs"]
    assert pt["l16_logs"] >= 3000
    # The layer's own run and the Tier 1 step of kernel_v11_patch count the same result logs changed.
    assert pt["total_diffs"] == sum("log" in e["outputs"] for e in classification["classifications"].values())

    perf = val["performance_benchmark"]
    assert perf["within_budget"] is True
    assert perf["wall_median_ratio"] <= 1.05


@pytest.mark.unit
def test_kernel_v11_lf_line_endings_no_emojis_and_relative_links() -> None:
    checked_files = list(KERNEL_V11.rglob("*")) + [Path(__file__)]
    for path in checked_files:
        if not path.is_file() or "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line endings in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji detected in {path}"

    md_link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_name in ("README.md", "TCB_AUDIT.md"):
        md_text = (KERNEL_V11 / md_name).read_text(encoding="utf-8")
        links = md_link_re.findall(md_text)
        assert links, f"no markdown links found in {md_name}"
        for target in links:
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-explicit relative link in {md_name}: {target}"
            resolved = (KERNEL_V11 / target.split("#", 1)[0]).resolve()
            assert resolved.exists(), f"broken relative link in {md_name}: {target}"
