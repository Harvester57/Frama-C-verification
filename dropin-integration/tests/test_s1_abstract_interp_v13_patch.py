"""Host QA tests for Drop-In Layer 18 (s1_abstract_interp_v13_patch):
S1 abstract-interpretation and companion builtins-float Class B -> Class A1
promotions across 13 pairwise-disjoint fork files on top of the 17-layer stack.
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
LAYER18 = DROPIN / "s1_abstract_interp_v13_patch"
REPORT_PATH = LAYER18 / "s1_abstract_interp_v13_report.json"
CLASSIFICATION_PATH = LAYER18 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_s1_abstract_interp_v13_patch.sh",
    "s1_abstract_interp_v13_report.py",
    "ptests_classification.json",
    "run_s1_abstract_interp_v13_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "fval_v13": {
        "plugins/eva/src/domains/cvalue/builtins_watchpoint.ml",
        "src/kernel/services/abstract_interp/float_interval.ml",
        "src/kernel/services/abstract_interp/fval.ml",
    },
    "ival_cvalue_v13": {
        "plugins/eva/src/values/cvalue_backward.ml",
        "plugins/eva/src/values/cvalue_forward.ml",
        "src/kernel/services/abstract_interp/cvalue.ml",
        "src/kernel/services/abstract_interp/int_interval.ml",
        "src/kernel/services/abstract_interp/int_val.ml",
        "src/kernel/services/abstract_interp/ival.ml",
    },
    "offsetmap_v13": {
        "src/kernel/services/abstract_interp/offsetmap.ml",
    },
    "model_lmap_v13": {
        "src/kernel/services/abstract_interp/lmap.ml",
        "src/kernel/services/abstract_interp/lmap_bitwise.ml",
    },
    "hptmap_v13": {
        "src/lib/utils/hptmap.ml",
    },
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")
FLAGGED_WORDING_RE = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)\)")


def _load_report_module() -> Any:
    mod_path = LAYER18 / "s1_abstract_interp_v13_report.py"
    spec = importlib.util.spec_from_file_location("s1_abstract_interp_v13_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["s1_abstract_interp_v13_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_s1_abstract_interp_v13_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (LAYER18 / fname).is_file(), f"missing core file: {fname}"

    apply_sh = (LAYER18 / "apply_s1_abstract_interp_v13_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_s1_abstract_interp_v13_patch.sh missing {sub}"

    run_sh = (LAYER18 / "run_s1_abstract_interp_v13_dropin.sh").read_text(encoding="utf-8")
    assert "--network=none" in run_sh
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
        "apply_s1_abstract_interp_v13_patch.sh",
    ):
        assert required_layer in run_sh, f"run_s1_abstract_interp_v13_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_s1_abstract_interp_v13_hptmap_subpatch() -> None:
    mod = _load_report_module()
    targets, banned, errors = mod.check_subpatch(LAYER18, "hptmap_v13")
    assert errors == [], f"hptmap_v13 errors: {errors}"
    assert banned == [], f"hptmap_v13 banned hits: {banned}"
    assert targets == ["src/lib/utils/hptmap.ml"]

    text = (LAYER18 / "patches" / "hptmap_v13.patch").read_text(encoding="utf-8")
    assert "+  let leaf_matches_prefix kz (pr : prefix) =" in text
    assert "+    H.pt_prefix_match kz pr.pref" in text
    assert "+        if leaf_matches_prefix kz pr then prettykv fmt (ld.lk, ld.lv)" in text


@pytest.mark.unit
def test_s1_abstract_interp_v13_subpatches_disjoint_and_clean() -> None:
    seen: dict[str, str] = {}
    for sub, expected in EXPECTED_SUBPATCHES.items():
        p = LAYER18 / "patches" / f"{sub}.patch"
        assert p.is_file(), f"missing patch: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {p.name}"
        targets = _patch_targets(p)
        assert targets == expected, f"{p.name}: {targets} != {expected}"
        for t in targets:
            assert t not in seen, f"overlap on {t} between {seen[t]} and {sub}"
            seen[t] = sub
    assert len(seen) == 13


@pytest.mark.unit
def test_s1_abstract_interp_v13_composition_audit() -> None:
    mod = _load_report_module()
    res = mod.check_composition(REPO)
    assert res["passed"] is True, f"composition failed: {res['errors']}"
    assert res["subpatch_count"] == 5
    assert res["target_file_count"] == 13
    assert res["vendored_files"] == []
    assert res["banned_added_hits"] == []
    assert len(res["core_hygiene"]) == 7


@pytest.mark.unit
def test_s1_abstract_interp_v13_report_builder_and_hygiene() -> None:
    mod = _load_report_module()
    payload = mod.build_report(REPO)
    assert payload["layer"] == 18
    assert payload["name"] == "s1_abstract_interp_v13_patch"
    assert payload["target_file_count"] == 13
    assert payload["stages"] == [
        "fval-verified",
        "ival-verified",
        "cvalue-verified",
        "offsetmap-verified",
        "model-verified",
        "hptmap-verified",
    ]
    assert payload["companion_stages"] == ["builtins-float-verified"]
    p0 = payload["phase0_perf_and_parity"]["shortcut_removal_perf_and_parity"]
    assert p0["passed"] is True
    assert p0["new_diffs"] == 0
    assert p0["wall_ratio"] <= p0["threshold_ratio"]

    if REPORT_PATH.is_file():
        report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        assert report["layer"] == 18
        assert report["name"] == "s1_abstract_interp_v13_patch"
        assert report["status"] == "PASS"
        assert report["target_file_count"] == 13
        assert report["fork_assessment"]["ptests_unexpected_diffs"] == 0
        assert report["liveness_results"]["wiring_audit_fixtures_passed"] is True
        assert report["liveness_results"]["blocking_flags_on_promoted_ops"] == 0
        assert report["liveness_results"]["ratchet_regressions"] == 0

    cls = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))
    assert isinstance(cls, dict)
    assert cls["layer"] == "s1_abstract_interp_v13_patch"
    assert cls["tier1"]["stack_ends_at"] == "kernel_v11_patch"
    assert cls["tier1"]["step"] is None

    for p in LAYER18.rglob("*"):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending in {p}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {p}"
        if p.suffix == ".md":
            assert not FLAGGED_WORDING_RE.search(text), f"flagged wording in {p.name}"
            for target in MD_LINK_RE.findall(text):
                if re.match(r"^[a-z]+://", target) or target.startswith("#"):
                    continue
                assert target.startswith("./") or target.startswith("../"), f"{p.name}: non-explicit link {target}"
