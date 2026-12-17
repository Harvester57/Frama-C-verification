"""Host QA tests for Drop-In Layer 21 (s4_eva_ext_gap_v16_patch):
S4 Eva extension and gap Class B -> Class A1/A2 refactoring across 4
pairwise-disjoint fork sub-patches covering 28 fork files and 12 verified
stages on top of the Layer 1..19 stack.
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
LAYER21 = DROPIN / "s4_eva_ext_gap_v16_patch"
REPORT_PATH = LAYER21 / "s4_eva_ext_gap_v16_report.json"
CLASSIFICATION_PATH = LAYER21 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_s4_eva_ext_gap_v16_patch.sh",
    "s4_eva_ext_gap_v16_report.py",
    "ptests_classification.json",
    "run_s4_eva_ext_gap_v16_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "eva_gap_engine_v16": {
        "plugins/eva/src/engine/iterator.ml",
        "plugins/eva/src/engine/recursion.ml",
        "plugins/eva/src/engine/transfer_logic.ml",
        "plugins/eva/src/engine/transfer_stmt.ml",
        "plugins/eva/src/legacy/eval_terms.ml",
        "plugins/eva/src/partitioning/partitioning_parameters.ml",
        "plugins/eva/src/partitioning/trace_partitioning.ml",
        "plugins/eva/src/utils/widen_hints_ext.ml",
        "plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml",
        "src/kernel/services/abstract_interp/addresses.ml",
        "src/lib/arithmetic/rational.ml",
    },
    "eva_gap_domains_v16": {
        "plugins/eva/src/domains/cvalue/builtins_malloc.ml",
        "plugins/eva/src/domains/cvalue/builtins_memory.ml",
        "plugins/eva/src/domains/cvalue/builtins_split.ml",
        "plugins/eva/src/domains/domain_mode.ml",
        "plugins/eva/src/domains/inout_domain.ml",
        "plugins/eva/src/domains/mthread/mt_domain.ml",
        "plugins/eva/src/domains/mthread/mt_register.ml",
        "plugins/eva/src/domains/traces_domain.ml",
        "plugins/eva/src/mthread/mt_analysis_hooks.ml",
    },
    "eva_ext_logic_init_v16": {
        "plugins/eva/src/utils/eva_ext_builtins_init.ml",
        "plugins/eva/src/utils/eva_ext_logic_eval.ml",
    },
    "eva_ext_v7_v16": {
        "plugins/eva/src/utils/eva_ext_mthread.ml",
        "plugins/eva/src/utils/eva_ext_numerors.ml",
        "plugins/eva/src/utils/eva_ext_traces.ml",
        "plugins/eva/src/utils/eva_v7_domain_product.ml",
        "plugins/eva/src/utils/eva_v7_eval_subdiv_memexec.ml",
        "plugins/eva/src/utils/eva_v7_glue_engine.ml",
    },
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")
FLAGGED_WORDING_RE = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)\)")


def _load_report_module() -> Any:
    mod_path = LAYER21 / "s4_eva_ext_gap_v16_report.py"
    spec = importlib.util.spec_from_file_location("s4_eva_ext_gap_v16_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["s4_eva_ext_gap_v16_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_s4_eva_ext_gap_v16_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (LAYER21 / fname).is_file(), f"missing core file: {fname}"

    apply_sh = (LAYER21 / "apply_s4_eva_ext_gap_v16_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_s4_eva_ext_gap_v16_patch.sh missing {sub}"

    run_sh = (LAYER21 / "run_s4_eva_ext_gap_v16_dropin.sh").read_text(encoding="utf-8")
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
        "apply_s2_eva_domains_v14_patch.sh",
        "apply_s4_eva_ext_gap_v16_patch.sh",
    ):
        assert required_layer in run_sh, f"run_s4_eva_ext_gap_v16_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_s4_eva_ext_gap_v16_subpatches_disjoint_and_clean() -> None:
    seen: dict[str, str] = {}
    for sub, expected in EXPECTED_SUBPATCHES.items():
        p = LAYER21 / "patches" / f"{sub}.patch"
        assert p.is_file(), f"missing patch: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {p.name}"
        targets = _patch_targets(p)
        assert targets == expected, f"{p.name}: {targets} != {expected}"
        for t in targets:
            assert t not in seen, f"overlap on {t} between {seen[t]} and {sub}"
            seen[t] = sub
    assert len(seen) == 28


@pytest.mark.unit
def test_s4_eva_ext_gap_v16_composition_audit() -> None:
    mod = _load_report_module()
    res = mod.check_composition(REPO)
    assert res["passed"] is True, f"composition failed: {res['errors']}"
    assert res["subpatch_count"] == 4
    assert res["target_file_count"] == 28
    assert res["vendored_files"] == []
    assert res["banned_added_hits"] == []
    assert len(res["core_hygiene"]) == 12


@pytest.mark.unit
def test_s4_eva_ext_gap_v16_report_builder_and_hygiene() -> None:
    mod = _load_report_module()
    payload = mod.build_report(REPO)
    assert payload["layer"] == 21
    assert payload["name"] == "s4_eva_ext_gap_v16_patch"
    assert payload["target_file_count"] == 28
    assert payload["stages"] == [
        "eva-gap-verified",
        "builtins-float-verified",
        "logic-eval-verified",
        "logic-eval-ext-verified",
        "init-scoping-verified",
        "builtins-mem-verified",
        "numerors-verified",
        "mthread-verified",
        "traces-verified",
        "eva-glue-verified",
        "domain-product-verified",
        "memexec-verified",
    ]

    if REPORT_PATH.is_file():
        report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        assert report["layer"] == 21
        assert report["name"] == "s4_eva_ext_gap_v16_patch"
        assert report["status"] == "PASS"
        assert report["target_file_count"] == 28
        assert report["fork_assessment"]["ptests_unexpected_diffs"] == 0
        assert report["liveness_results"]["wiring_audit_fixtures_passed"] is True
        assert report["liveness_results"]["blocking_flags_on_promoted_ops"] == 0
        assert report["liveness_results"]["ratchet_regressions"] == 0

    cls = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))
    assert isinstance(cls, dict)
    assert cls["layer"] == "s4_eva_ext_gap_v16_patch"
    assert cls["tier1"]["stack_ends_at"] == "kernel_v11_patch"
    assert cls["tier1"]["step"] is None

    tcb = (LAYER21 / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "Eva_gap_core_rocq" in tcb
    assert "Builtins_float_core_rocq" in tcb
    assert "Logic_eval_core_rocq" in tcb
    assert "Numerors_core_rocq" in tcb

    for p in LAYER21.rglob("*"):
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
