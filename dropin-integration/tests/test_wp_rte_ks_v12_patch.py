"""Host QA tests for Drop-In Layer 17 (wp_rte_ks_v12_patch):
WP, RTE, and KernelSpec Class B -> Class A1 promotions across 23 pairwise-disjoint
fork files on top of the 16-layer stack.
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
LAYER17 = DROPIN / "wp_rte_ks_v12_patch"
REPORT_PATH = LAYER17 / "wp_rte_ks_v12_report.json"
CLASSIFICATION_PATH = LAYER17 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_wp_rte_ks_v12_patch.sh",
    "wp_rte_ks_v12_report.json",
    "wp_rte_ks_v12_report.py",
    "ptests_classification.json",
    "run_wp_rte_ks_v12_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "kernelspec_v12": {
        "plugins/reduc/src/value2acsl.ml",
        "plugins/report/src/classify.ml",
        "src/kernel/internals/typing/ghost_cfg.ml",
        "src/kernel/services/ast_data/property_status.ml",
        "src/kernel/services/ast_data/statuses_by_call.ml",
    },
    "rte_v12": {
        "plugins/rte/src/rte.ml",
        "plugins/rte/src/visit.ml",
        "src/kernel/services/ast_data/alarms.ml",
    },
    "wp_backend_vc_v12": {
        "plugins/wp/src/Cfloat.ml",
        "plugins/wp/src/ExportWhy3.ml",
        "plugins/wp/src/LogicUsage.ml",
        "plugins/wp/src/ProverScript.ml",
        "plugins/wp/src/TacCompute.ml",
        "plugins/wp/src/TacHavoc.ml",
        "plugins/wp/src/TacSplit.ml",
        "plugins/wp/src/cfgCalculus.ml",
        "plugins/wp/src/cfgInfos.ml",
    },
    "wp_region_alias_v12": {
        "plugins/alias/src/abstract_state.ml",
        "plugins/region/src/memory.ml",
        "plugins/region/src/ranges.ml",
        "plugins/wp/src/MemVal.ml",
    },
    "wp_gap_v12": {
        "plugins/wp/src/LogicSemantics.ml",
        "plugins/wp/src/TacBitrange.ml",
    },
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _load_report_module() -> Any:
    mod_path = LAYER17 / "wp_rte_ks_v12_report.py"
    spec = importlib.util.spec_from_file_location("wp_rte_ks_v12_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["wp_rte_ks_v12_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_wp_rte_ks_v12_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (LAYER17 / fname).is_file(), f"missing core file: {fname}"

    apply_sh = (LAYER17 / "apply_wp_rte_ks_v12_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_wp_rte_ks_v12_patch.sh missing {sub}"

    run_sh = (LAYER17 / "run_wp_rte_ks_v12_dropin.sh").read_text(encoding="utf-8")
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
        "apply_wp_rte_ks_v12_patch.sh",
    ):
        assert required_layer in run_sh, f"run_wp_rte_ks_v12_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_wp_rte_ks_v12_subpatches_disjoint_and_clean() -> None:
    seen: dict[str, str] = {}
    for sub, expected in EXPECTED_SUBPATCHES.items():
        p = LAYER17 / "patches" / f"{sub}.patch"
        assert p.is_file(), f"missing patch: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {p.name}"
        targets = _patch_targets(p)
        assert targets == expected, f"{p.name}: {targets} != {expected}"
        for t in targets:
            assert t not in seen, f"overlap on {t} between {seen[t]} and {sub}"
            seen[t] = sub
    assert len(seen) == 23


@pytest.mark.unit
def test_wp_rte_ks_v12_composition_audit() -> None:
    mod = _load_report_module()
    res = mod.check_composition(REPO)
    assert res["passed"] is True, f"composition failed: {res['errors']}"
    assert res["subpatch_count"] == 5
    assert res["target_file_count"] == 23
    assert res["vendored_files"] == []
    assert res["banned_added_hits"] == []


@pytest.mark.unit
def test_wp_rte_ks_v12_report_schema_and_hygiene() -> None:
    report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    assert report["layer"] == 17
    assert report["name"] == "wp_rte_ks_v12_patch"
    assert report["status"] == "PASS"
    assert report["target_file_count"] == 23
    assert report["fork_assessment"]["ptests_unexpected_diffs"] == 0
    assert report["liveness_results"]["wiring_audit_fixtures_passed"] is True
    assert report["liveness_results"]["blocking_flags_on_promoted_ops"] == 0
    assert report["liveness_results"]["ratchet_regressions"] == 0
    assert report["liveness_results"]["seven_stage_subtotal"] == {"A1": 57, "B": 9, "C": 172, "D": 0}
    assert report["liveness_results"]["repo_class_a"] == 472

    cls = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))
    assert isinstance(cls, dict)

    for p in LAYER17.rglob("*"):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending in {p}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {p}"
