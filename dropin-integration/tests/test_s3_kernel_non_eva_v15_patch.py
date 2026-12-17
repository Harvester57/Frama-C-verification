"""Host QA tests for Drop-In Layer 20 (s3_kernel_non_eva_v15_patch):
S3 kernel and non-Eva Class B -> Class A1 refactoring across 5
pairwise-disjoint fork sub-patches covering 54 fork files, 13 stages,
and 13 read-only extracted cores on top of the 19-layer stack.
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
LAYER20 = DROPIN / "s3_kernel_non_eva_v15_patch"
REPORT_PATH = LAYER20 / "s3_kernel_non_eva_v15_report.json"
CLASSIFICATION_PATH = LAYER20 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_s3_kernel_non_eva_v15_patch.sh",
    "s3_kernel_non_eva_v15_report.py",
    "run_s3_kernel_non_eva_v15_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "parser_v15": {
        "src/kernel/internals/parsing/clexer.mll",
        "src/kernel/internals/parsing/cparser.mly",
        "src/kernel/internals/parsing/logic_lexer.mll",
        "src/kernel/internals/parsing/logic_parser.mly",
        "src/kernel/internals/parsing/logic_preprocess.mll",
        "src/kernel/internals/parsing/parse_env.ml",
    },
    "kernel_aux_v15": {
        "src/kernel/services/analysis/bit_utils.ml",
        "src/kernel/services/analysis/exn_flow.ml",
        "src/kernel/services/analysis/logic_deps.ml",
        "src/kernel/services/analysis/undefined_sequence.ml",
        "src/kernel/services/ast_printing/cil_printer.ml",
        "src/kernel/services/ast_transformations/variadic/format_parser.ml",
        "src/kernel/services/ast_transformations/variadic/format_typer.ml",
        "src/kernel/services/ast_transformations/variadic/generic.ml",
        "src/kernel/services/ast_transformations/variadic/standard.ml",
        "src/kernel/services/ast_transformations/variadic/translate.ml",
    },
    "cil_acsl_v15": {
        "src/kernel/internals/typing/cabs2cil.ml",
        "src/kernel/internals/typing/unfold_loops.ml",
        "src/kernel/services/ast_queries/cil.ml",
        "src/kernel/services/ast_queries/logic_typing.ml",
        "src/kernel/services/ast_queries/logic_utils.ml",
        "src/kernel/services/ast_transformations/contract_special_float.ml",
        "src/lib/floating_point/typed_float.ml",
    },
    "slicing_specialized_v15": {
        "plugins/aorai/src/aorai_utils.ml",
        "plugins/aorai/src/data_for_aorai.ml",
        "plugins/constant_propagation/src/api.ml",
        "plugins/from/src/from_compute.ml",
        "plugins/impact/src/compute_impact.ml",
        "plugins/impact/src/pdg_aux.ml",
        "plugins/instantiate/src/stdlib/basic_alloc.ml",
        "plugins/instantiate/src/string/memcmp.ml",
        "plugins/instantiate/src/string/memset.ml",
        "plugins/instantiate/src/transform.ml",
        "plugins/loop_analysis/src/region_analysis.ml",
        "plugins/nonterm/src/nonterm_run.ml",
        "plugins/pdg/src/build.ml",
        "plugins/pdg/src/ctrlDpds.ml",
        "plugins/pdg/src/sets.ml",
        "plugins/scope/src/datascope.ml",
        "plugins/scope/src/zones.ml",
        "plugins/slicing/src/fct_slice.ml",
        "plugins/slicing/src/slicingCmds.ml",
    },
    "eacsl_wp_v15": {
        "plugins/alias/src/abstract_state.ml",
        "plugins/e-acsl/src/analyses/memory_tracking.ml",
        "plugins/e-acsl/src/code_generator/translate_terms.ml",
        "plugins/e-acsl/src/interlang/interlang_trans.ml",
        "plugins/region/src/annot.ml",
        "plugins/wp/src/Cvalues.ml",
        "plugins/wp/src/LogicCompiler.ml",
        "plugins/wp/src/MemZeroAlias.ml",
        "plugins/wp/src/MemoryContext.ml",
        "plugins/wp/src/ProofSession.ml",
        "plugins/wp/src/TacCongruence.ml",
        "plugins/wp/src/TacSplit.ml",
    },
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")
FLAGGED_WORDING_RE = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)\)")


def _load_report_module() -> Any:
    mod_path = LAYER20 / "s3_kernel_non_eva_v15_report.py"
    spec = importlib.util.spec_from_file_location("s3_kernel_non_eva_v15_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["s3_kernel_non_eva_v15_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_s3_kernel_non_eva_v15_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (LAYER20 / fname).is_file(), f"missing core file: {fname}"

    apply_sh = (LAYER20 / "apply_s3_kernel_non_eva_v15_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_s3_kernel_non_eva_v15_patch.sh missing {sub}"

    run_sh = (LAYER20 / "run_s3_kernel_non_eva_v15_dropin.sh").read_text(encoding="utf-8")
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
        "apply_s3_kernel_non_eva_v15_patch.sh",
    ):
        assert required_layer in run_sh, f"run_s3_kernel_non_eva_v15_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_s3_kernel_non_eva_v15_subpatches_disjoint_and_clean() -> None:
    seen: dict[str, str] = {}
    for sub, expected in EXPECTED_SUBPATCHES.items():
        p = LAYER20 / "patches" / f"{sub}.patch"
        assert p.is_file(), f"missing patch: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {p.name}"
        targets = _patch_targets(p)
        assert targets == expected, f"{p.name}: {targets} != {expected}"
        for t in targets:
            assert t not in seen, f"overlap on {t} between {seen[t]} and {sub}"
            seen[t] = sub
    assert len(seen) == 54


@pytest.mark.unit
def test_s3_kernel_non_eva_v15_composition_audit() -> None:
    mod = _load_report_module()
    res = mod.check_composition(REPO)
    assert res["passed"] is True, f"composition failed: {res['errors']}"
    assert res["subpatch_count"] == 5
    assert res["target_file_count"] == 54
    assert res["vendored_files"] == []
    assert res["banned_added_hits"] == []
    assert len(res["core_hygiene"]) == 13


@pytest.mark.unit
def test_s3_kernel_non_eva_v15_report_builder_and_hygiene() -> None:
    mod = _load_report_module()
    payload = mod.build_report(REPO)
    assert payload["layer"] == 20
    assert payload["name"] == "s3_kernel_non_eva_v15_patch"
    assert payload["target_file_count"] == 54
    assert payload["stages"] == [
        "parser-verified",
        "kernel-stdlib-aux-verified",
        "cil-verified",
        "cil-transform-verified",
        "acsl-typing-verified",
        "from-pdg-slicing-verified",
        "specialized-plugins-verified",
        "eacsl-verified",
        "eacsl-ext-verified",
        "wp-backend-verified",
        "wp-gap-verified",
        "wp-region-why3-verified",
        "wp-vc-verified",
    ]

    if REPORT_PATH.is_file():
        report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        assert report["layer"] == 20
        assert report["name"] == "s3_kernel_non_eva_v15_patch"
        assert report["status"] == "PASS"
        assert report["target_file_count"] == 54
        assert report["fork_assessment"]["ptests_unexpected_diffs"] == 0
        assert report["liveness_results"]["wiring_audit_fixtures_passed"] is True
        assert report["liveness_results"]["blocking_flags_on_promoted_ops"] == 0
        assert report["liveness_results"]["ratchet_regressions"] == 0

    if CLASSIFICATION_PATH.is_file():
        cls = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))
        assert isinstance(cls, dict)
        assert cls["layer"] == "s3_kernel_non_eva_v15_patch"
        assert cls["tier1"]["stack_ends_at"] == "kernel_v11_patch"
        assert cls["tier1"]["step"] is None

    for p in LAYER20.rglob("*"):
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
