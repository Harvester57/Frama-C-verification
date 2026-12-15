"""Host unit tests and offline Docker integration tests for bitwise-offsm-verified/."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_BITWISE_OFFSM_VERIFIED.md"

BITWISE_V_FILES: tuple[str, ...] = (
    "BitwiseTypes.v",
    "OffsmValue.v",
    "OffsmDomain.v",
    "BitwiseCexp.v",
    "BitwiseOffsmApi.v",
    "BitwiseCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

# The two extraction files: Extract.v (axiom audit, and the module Frama-C links) and ExtractDiff.v (the
# module the differential harness links). Neither states a theorem.
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")

SIBLING_DOMAINS: tuple[str, ...] = (
    "hptmap-verified",
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

REQUIRED_BITWISE_OPS: tuple[str, ...] = (
    # Offsm_value: 33 operations
    "api_ov_default",
    "api_ov_inject",
    "api_ov_basic_copy",
    "api_ov_basic_paste",
    "api_ov_basic_find",
    "api_ov_basic_add",
    "api_ov_read_bit",
    "api_ov_explode",
    "api_ov_bitwise_or",
    "api_ov_bitwise_and",
    "api_ov_bitwise_xor",
    "api_ov_bnot",
    "api_ov_shift",
    "api_ov_cast",
    "api_ov_top",
    "api_ov_is_included",
    "api_ov_join",
    "api_ov_widen",
    "api_ov_narrow",
    "api_ov_forward_unop",
    "api_ov_forward_binop",
    "api_ov_forward_cast",
    "api_ov_backward_unop",
    "api_ov_backward_binop",
    "api_ov_backward_cast",
    "api_ov_to_offsm",
    "api_ov_strengthen_v",
    "api_ov_reduced_unop",
    "api_ov_reduced_binop",
    "api_ov_reduced_cast",
    "api_ov_float32_bits_to_offsm",
    "api_ov_float64_bits_to_offsm",
    "api_ov_bool_cast_fixed",
    # Offsm_domain: 22 operations
    "api_bw_bottom",
    "api_bw_top",
    "api_bw_empty",
    "api_bw_join",
    "api_bw_widen",
    "api_bw_is_included",
    "api_bw_narrow",
    "api_bw_kill_bases",
    "api_bw_paste_offsetmap",
    "api_bw_kill",
    "api_bw_store",
    "api_bw_assign",
    "api_bw_find_loc",
    "api_bw_extract_lval",
    "api_bw_extract_expr",
    "api_bw_assume",
    "api_bw_filter_base",
    "api_bw_remove_variables",
    "api_bw_enter_scope",
    "api_bw_leave_scope",
    "api_bw_start_call",
    "api_bw_finalize_call",
    # Upstream bug models: 8 operations
    "api_ov_merge_split_rem_upstream",
    "api_ov_read_bit_upstream",
    "api_ov_signed_default_upstream",
    "api_ov_bnot_float_upstream",
    "api_ov_merge_mismatch_upstream",
    "api_ov_reduced_shift_upstream",
    "api_bw_store_top_size_upstream",
    "api_bw_store_size0_garbled_upstream",
    # Frama-C-facing compositions: 2 operations (equal-value shortcuts of value join and narrowing)
    "api_ov_join_fast",
    "api_ov_narrow_fast",
)

# The roots of rocq/Extract.v: the values of the extracted module that a Frama-C file names (the verified-bitwise
# adapter, dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml, and Eva's offsm_domain.ml and
# offsm_value.ml, which the fork routes through this module), extracted to bitwise_offsm_rocq.ml under the last
# component of their name. rocq/ExtractDiff.v extracts bitwise_offsm_diff_rocq.ml under the same directives from
# DIFF_ROOTS_BEFORE_SPLIT (the roots of Extract.v before the split, in their order) and the roots of Extract.v
# that those reach only as dependencies (DIFF_ADDED_ROOTS), so every root of Extract.v is one of its roots.
FRAMA_C_FACING_ROOTS: tuple[str, ...] = (
    "HptTree.pt_find",
    "HptTree.pt_empty",
    "HptTree.pt_add",
    "HptTreeOps.pt_to_list",
    "HptSet.ps_empty",
    "HptSet.ps_add",
    "VOrUninit.mk_v_int",
    "VOrUninit.vou_top",
    "VOrUninit.vou_is_isotropic",
    "OffsetmapSpec.mk_norm_slice",
    "OffsetmapSpec.slice_restrict",
    "OffsetmapSpec.om_size",
    "OffsetmapSpec.om_create_isotropic",
    "IvalSpec.top",
    "IvalUnified.flt32_to_bits",
    "IvalUnified.flt32_of_bits",
    "IvalUnified.flt64_to_bits",
    "IvalUnified.flt64_of_bits",
    "OffsmValue.ov_map2",
    "OffsmValue.ov_sign_bit",
    "OffsmValue.ov_signed_default",
    "OffsmDomain.bw_join_hc",
    "OffsmDomain.bw_widen_hc",
    "OffsmDomain.bw_is_included_hc",
    "OffsmDomain.bw_kill_hc",
    "OffsmDomain.bw_filter_shape_hc",
    "OffsmDomain.bw_enter_scope_hc",
    "OffsmDomain.bw_leave_scope_hc",
    "BitwiseCexp.bw_cexp_inject_int",
    "BitwiseCexp.bw_cexp_forward_cast",
    "BitwiseCexp.bw_cexp_reduced_unop_plan",
    "BitwiseCexp.bw_cexp_reduced_binop_prep",
    "BitwiseCexp.bw_cexp_reduced_binop_finish",
    "BitwiseCexp.bw_cexp_rewrap_integer",
    "BitwiseCexp.bw_cexp_reduced_cast_finish",
    "BitwiseCexp.bw_cexp_store_loc_hc",
    "BitwiseCexp.bw_cexp_is_empty_or_top",
    "BitwiseCexp.bw_cexp_extract_lval_fold",
    "BitwiseCexp.bw_cexp_overwrite_hc",
    "BitwiseCexp.bw_cmp_offsm",
    "BitwiseCexp.bw_cmp_offsm_or_top",
    "BitwiseCexp.bw_hash_offsm",
    "BitwiseCexp.bw_hash_offsm_or_top",
    "BitwiseOffsmApi.api_ov_inject",
    "BitwiseOffsmApi.api_ov_read_bit",
    "BitwiseOffsmApi.api_ov_top",
    "BitwiseOffsmApi.api_ov_is_included",
    "BitwiseOffsmApi.api_ov_forward_unop",
    "BitwiseOffsmApi.api_ov_forward_binop",
    "BitwiseOffsmApi.api_bw_bottom",
    "BitwiseOffsmApi.api_bw_top",
    "BitwiseOffsmApi.api_bw_empty",
    "BitwiseOffsmApi.api_bw_store",
    "BitwiseOffsmApi.api_ov_join_fast",
    "BitwiseOffsmApi.api_ov_narrow_fast",
)

# The roots of Extract.v before the split that are not BitwiseOffsmApi operations, in their order: the parametric
# hash-consed domain operations, the Patricia-tree helpers and the BitwiseCexp helpers.
NON_API_ROOTS_BEFORE_SPLIT: tuple[str, ...] = (
    "OffsmDomain.bw_join_hc",
    "OffsmDomain.bw_widen_hc",
    "OffsmDomain.bw_is_included_hc",
    "OffsmDomain.bw_narrow_hc",
    "OffsmDomain.bw_kill_bases_hc",
    "OffsmDomain.bw_paste_offsetmap_hc",
    "OffsmDomain.bw_kill_hc",
    "OffsmDomain.bw_store_hc",
    "OffsmDomain.bw_assign_hc",
    "OffsmDomain.bw_assume_hc",
    "OffsmDomain.bw_filter_base_hc",
    "OffsmDomain.bw_filter_shape_hc",
    "OffsmDomain.bw_overwrite_hc",
    "OffsmDomain.bw_remove_variables_hc",
    "OffsmDomain.bw_enter_scope_hc",
    "OffsmDomain.bw_leave_scope_hc",
    "OffsmDomain.bw_start_call_hc",
    "OffsmDomain.bw_finalize_call_hc",
    "HptTree.pt_empty",
    "HptTree.pt_find",
    "HptTreeOps.pt_to_list",
    "HptSet.ps_empty",
    "HptSet.ps_add",
    "HptSet.ps_of_list",
    "BitwiseCexp.bw_cexp_is_single_slice",
    "BitwiseCexp.bw_cexp_norm_val",
    "BitwiseCexp.bw_cexp_inject_int",
    "BitwiseCexp.bw_cexp_forward_cast",
    "BitwiseCexp.bw_cexp_to_offsm",
    "BitwiseCexp.bw_cexp_reduced_unop_plan",
    "BitwiseCexp.bw_cexp_reduced_binop_prep",
    "BitwiseCexp.bw_cexp_reduced_binop_finish",
    "BitwiseCexp.bw_cexp_rewrap_integer",
    "BitwiseCexp.bw_cexp_reduced_cast_finish",
    "BitwiseCexp.bw_cexp_store_loc_hc",
    "BitwiseCexp.bw_cexp_extract_lval_fold",
    "BitwiseCexp.bw_cexp_overwrite_hc",
    "BitwiseCexp.bw_cmp_offsm",
    "BitwiseCexp.bw_cmp_offsm_or_top",
    "BitwiseCexp.bw_hash_offsm",
    "BitwiseCexp.bw_hash_offsm_or_top",
)

# The roots of ExtractDiff.v after those of Extract.v before the split: Frama-C-facing values that the roots above
# reach only as dependencies.
DIFF_ADDED_ROOTS: tuple[str, ...] = (
    "HptTree.pt_add",
    "VOrUninit.mk_v_int",
    "VOrUninit.vou_top",
    "VOrUninit.vou_is_isotropic",
    "OffsetmapSpec.mk_norm_slice",
    "OffsetmapSpec.slice_restrict",
    "OffsetmapSpec.om_size",
    "OffsetmapSpec.om_create_isotropic",
    "IvalSpec.top",
    "IvalUnified.flt32_to_bits",
    "IvalUnified.flt32_of_bits",
    "IvalUnified.flt64_to_bits",
    "IvalUnified.flt64_of_bits",
    "OffsmValue.ov_map2",
    "OffsmValue.ov_sign_bit",
    "OffsmValue.ov_signed_default",
    "BitwiseCexp.bw_cexp_is_empty_or_top",
)

EXTRACTED_MODULES: tuple[str, ...] = ("bitwise_offsm_rocq", "bitwise_offsm_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

EXPECTED_LIVE_ISSUES: dict[str, int] = {
    "offsm_merge_list_negative_rem": 35,
    "offsm_read_bit_uninit_to_zero": 36,
    "offsm_cast_signed_uninit_botvalue": 37,
    "offsm_bnot_float_crash": 38,
    "offsm_merge_list_size_mismatch_crash": 39,
    "offsm_domain_store_top_size_crash": 40,
    "offsm_shift_cast_no_strengthen": 41,
    "offsm_domain_store_size0_garbled_dst": 17,
}

REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "OffsmValue.ov_float32_bits_to_offsm_sound",
        "OffsmValue.ov_float64_bits_to_offsm_sound",
        "OffsmValue.ov_strengthen_v_sound_int",
        "BitwiseCexp.bw_cexp_binop_finish_shiftlt_keeps_native",
        "BitwiseCexp.bw_cexp_reduced_cast_top_keeps_native",
        "BitwiseCexp.bw_cexp_reduced_unop_plan_float_uses_core",
        "BitwiseCexp.bw_cexp_reduced_unop_plan_int_narrows",
        "BitwiseCexp.bw_cexp_rewrap_integer_mismatch_none",
        "BitwiseCexp.bw_cexp_rewrap_integer_sound_int",
        "BitwiseOffsmApi.api_ov_strengthen_v_sound_int",
        "NegativeWitnesses.fixed_shift_strengthen_satisfies_spec",
        "BitwiseCompCertBridge.bridge_sem_cast_i8_i32_unsigned",
        "BitwiseCompCertBridge.bridge_float32_qnan_bits_sound",
    }
)

REALS_COMPCERT_THEOREMS: frozenset[str] = frozenset(
    {
        "BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound",
    }
)

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

UPSTREAM_COMPCERT_PARAMS: tuple[str, ...] = (
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
)

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
BITWISE_ROCQ_IMAGE = os.environ.get("BITWISE_ROCQ_IMAGE", "bitwise-offsm-rocq:local")
ROCQ_VERIFY_TIMEOUT = 600
DIFF_RUN_TIMEOUT = 300

STAGING_IGNORE = shutil.ignore_patterns(
    "_build",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    "*.lia.cache",
    "*.nia.cache",
    "*.nra.cache",
)


def _strip_comments(src: str) -> str:
    """Remove (* ... *) nested comments from Rocq or OCaml code."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if i + 1 < n and src[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "*)":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _rocq_source(name: str) -> str:
    return _strip_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _extraction_roots(name: str) -> list[str]:
    """The roots of the Extraction command that ends a .v file (qualified names included)."""
    text = _rocq_source(name)
    commands = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    assert len(commands) == 1, f"{name}: exactly one Extraction command expected"
    body = text[text.index(commands[0]) + len(commands[0]) :].strip()
    assert body.endswith("."), f"{name}: the Extraction command must end the file"
    roots = body[:-1].split()
    assert all(re.fullmatch(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)*", r) for r in roots), roots
    return roots


def _extraction_directives(name: str) -> list[str]:
    sentences = [" ".join(x.split()) for x in re.split(r"\.\s*\n", _rocq_source(name))]
    return [x for x in sentences if x.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]


def _mli_values(module: str) -> list[str]:
    mli = (ROCQ_DIR / "extracted" / f"{module}.mli").read_text(encoding="utf-8")
    return re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", mli, re.M)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _witness_pairs() -> list[tuple[str, str]]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    return re.findall(r"WITNESS\s+(bug_[A-Za-z0-9_]+)\s+diff=([^\s*]+)", raw)


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate mandatory invariants of bitwise-offsm-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["tool"] == "rocq"
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["extraction_identical_to_committed"] is True
    # The exported operations are the roots of ExtractDiff.v (tools/ledger counts the distinct roots of every
    # Extraction command, and every root of Extract.v is one of them): api_exported_ops, the api_* operations, the
    # roots of Extract.v before the split that are not api_* operations, and the roots added by the split.
    diff_roots = 1 + len(REQUIRED_BITWISE_OPS) + len(NON_API_ROOTS_BEFORE_SPLIT) + len(DIFF_ADDED_ROOTS)
    assert rdata["exported_operations_count"] == rdata["diff_harness_operations"] == diff_roots == 124
    assert rdata["frama_c_facing_operations"] == len(FRAMA_C_FACING_ROOTS) == 55
    assert rdata["api_exported_ops"] == len(REQUIRED_BITWISE_OPS) == 65
    assert rdata["extraction_directives_identical"] is True
    assert rdata["extraction_directive_count"] == len(_extraction_directives("Extract.v")) > 0
    blocks = rdata["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert rdata["unexpected_axioms"] == []
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == list(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == list(UPSTREAM_COMPCERT_PARAMS)
    assert frozenset(rdata["allowed_reals_theorems"]) == REALS_ONLY_THEOREMS
    assert frozenset(rdata["allowed_reals_compcert_theorems"]) == REALS_COMPCERT_THEOREMS

    expected_theorems = sum(len(_theorem_names(f)) for f in BITWISE_V_FILES)
    assert rdata["theorem_count"] == expected_theorems
    assert rdata["assumptions_checked"] == expected_theorems
    assert (
        rdata["closed_under_global_context_count"]
        + rdata["stdlib_reals_only_count"]
        + rdata["stdlib_reals_and_compcert_count"]
        == expected_theorems
    )
    assert rdata["stdlib_reals_only_count"] == len(REALS_ONLY_THEOREMS)
    assert rdata["stdlib_reals_and_compcert_count"] == len(REALS_COMPCERT_THEOREMS)

    witness_ids = [bid for bid, _ in _witness_pairs()]
    assert set(rdata["negative_witnesses"]) == set(witness_ids)
    assert all(status == "refuted" for status in rdata["negative_witnesses"].values())

    bridge = rdata["compcert_bridge"]
    assert bridge["zero_custom_axioms"] is True
    assert set(bridge["endiannesses_covered"]) == {"big_endian", "little_endian"}
    assert "Mem.store" in bridge["operations_covered"]

    assert rdata["composition"]["sibling_theories"] == [
        "HptmapVerified",
        "IvalVerified",
        "FvalVerified",
        "OffsetmapVerified",
        "CvalueVerified",
        "ModelVerified",
    ]
    assert sorted(rdata["extracted_files"]) == sorted(
        [*(f"extracted/{name}" for name in EXTRACTED_FILES), "zarith_shim.ml"]
    )
    assert sorted(rdata["ocaml_loc"]) == sorted([*(f"extracted/{name}" for name in EXTRACTED_FILES), "zarith_shim.ml"])
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == len((ROCQ_DIR / rel).read_text(encoding="utf-8").splitlines()), f"OCaml LoC drift in {rel}"
    for name in BITWISE_V_FILES:
        loc = len((ROCQ_DIR / name).read_text(encoding="utf-8").splitlines())
        assert rdata["rocq_loc_by_file"][name] == loc, f"Rocq LoC drift in {name}"
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate mandatory invariants of bitwise-offsm-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"] == "35.0~~dev"
    assert data["unparsed_values"] == 0

    part_a = data["part_a_c99_oracle"]
    assert part_a["four_way_identical"] is True
    assert part_a["asan_ubsan_clean"] is True
    assert part_a["records"] > 0
    assert part_a["rocq_replay_checks"] > 0
    assert part_a["rocq_replay_failures"] == 0

    part_b = data["part_b_live_bitwise_vs_control"]
    assert {r["machdep"] for r in part_b} == {"x86_64", "ppc_32"}
    assert {r["domain"] for r in part_b} == {"bitwise", "cvalue_control"}
    assert all(r["checks"] > 0 and r["misses"] == 0 for r in part_b)

    part_c = data["part_c_snippets"]
    assert part_c["snippet_count"] >= 150
    assert {r["machdep"] for r in part_c["runs"]} == {"x86_64", "ppc_32"}
    assert all(r["checks"] > 0 and r["misses"] == 0 for r in part_c["runs"])

    part_d = data["part_d_direct_ocaml_and_live_defects"]
    assert part_d["direct_sweep_checks"] > 0
    assert part_d["direct_sweep_crashes"] == 0
    live = {d["diff_report_id"]: d for d in part_d["live_defects"]}
    assert set(live) == set(EXPECTED_LIVE_ISSUES)
    for did, issue_num in EXPECTED_LIVE_ISSUES.items():
        assert live[did]["github_issue"] == issue_num
        assert live[did]["reproduced"] is True

    part_e = data["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    assert part_e["exported_ops_count"] == len(REQUIRED_BITWISE_OPS)
    assert part_e["ops_exercised"] == len(REQUIRED_BITWISE_OPS)
    assert part_e["api_ops_missing"] == []
    assert part_e["api_ops_unexpected"] == []
    assert part_e["randomized_soundness_checks"] >= 150
    assert part_e["randomized_soundness_failures"] == 0

    diff_ids = {diff_id for _, diff_id in _witness_pairs()}
    w_checks = {w["diff_report_id"]: w["passed"] for w in part_e["witness_checks"]}
    assert set(w_checks) == diff_ids
    assert all(w_checks.values())


@pytest.mark.unit
def test_stage_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in BITWISE_V_FILES),
        "rocq/zarith_shim.ml",
        *(f"rocq/extracted/{name}" for name in EXTRACTED_FILES),
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_bitwise_offsm_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_bitwise_offsm_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_BITWISE_OFFSM_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(BITWISE_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == sorted(EXTRACTED_FILES), f"Unexpected files in extracted/: {extracted}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name BitwiseOffsmVerified)" in dune_src
    assert "HptmapVerified IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified" in dune_src


@pytest.mark.unit
def test_no_solver_cache_files_anywhere() -> None:
    cache_files = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
    ]
    assert not cache_files, f"Solver cache files found under bitwise-offsm-verified/: {cache_files}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge_src = _rocq_source("BitwiseCompCertBridge.v")
    assert "From compcert.common Require Import" in bridge_src
    assert "Memory" in bridge_src
    assert "From compcert.cfrontend Require Import" in bridge_src


@pytest.mark.unit
def test_shim_and_dockerfile_layer_parity() -> None:
    fval_shim = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    ours_shim = ROCQ_DIR / "zarith_shim.ml"
    assert fval_shim.is_file() and ours_shim.is_file()
    assert ours_shim.read_bytes() == fval_shim.read_bytes()

    ours_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    model_df = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in ours_df and b"LABEL" in model_df
    assert ours_df.split(b"LABEL", 1)[0] == model_df.split(b"LABEL", 1)[0]


@pytest.mark.unit
def test_lf_zero_emojis_and_ascii_docs_and_rocq() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    checked_names = {"dune", "dune-project"}
    paths = [
        p
        for p in sorted(PROTO_ROOT.rglob("*"))
        if p.is_file()
        and "__pycache__" not in p.parts
        and (p.suffix in checked_suffixes or p.name in checked_names or p.name.startswith("Dockerfile"))
    ]
    paths.append(PLAN_DOC)
    crlf_files = [p.relative_to(REPO_ROOT).as_posix() for p in paths if b"\r" in p.read_bytes()]
    emoji_files = [p.relative_to(REPO_ROOT).as_posix() for p in paths if EMOJI_RE.search(p.read_text(encoding="utf-8"))]
    assert not crlf_files, f"Files with CR/CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"

    for path in [ROCQ_DIR / name for name in BITWISE_V_FILES] + list(MARKDOWN_DOCS):
        raw = path.read_bytes()
        assert b"\t" not in raw, f"TAB found in {path.name}"
        assert not any(c > 127 for c in raw), f"Non-ASCII byte in {path.name}"


@pytest.mark.unit
def test_markdown_links_use_explicit_relative_prefixes() -> None:
    link_pat = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    bad: list[str] = []
    for doc in MARKDOWN_DOCS:
        text = doc.read_text(encoding="utf-8")
        for target in link_pat.findall(text):
            if target.startswith(("http://", "https://", "#", "./", "../")):
                continue
            bad.append(f"{doc.name}: {target}")
    assert not bad, f"Markdown links without ./ or ../ prefix: {bad}"


@pytest.mark.unit
def test_rocq_sources_no_admitted_or_axioms_and_full_print_assumptions() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for name in BITWISE_V_FILES:
        src = _rocq_source(name)
        assert not forbidden.search(src), f"Forbidden Rocq declaration in {name}"
        assert "Obj.magic" not in src
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    theorems = {f"{name[:-2]}.{thm}" for name in BITWISE_V_FILES for thm in _theorem_names(name)}
    assert len(directives) == len(set(directives))
    assert set(directives) == theorems
    for name in EXTRACTION_V_FILES:
        assert not _theorem_names(name) and not _lemma_names(name), f"{name} must not state theorems"
    assert "Print Assumptions" not in _rocq_source("ExtractDiff.v"), "the axiom audit belongs to Extract.v"


@pytest.mark.unit
@pytest.mark.parametrize("module", EXTRACTED_MODULES)
def test_extracted_ocaml_hygiene(module: str) -> None:
    ml_path = ROCQ_DIR / "extracted" / f"{module}.ml"
    mli_path = ROCQ_DIR / "extracted" / f"{module}.mli"
    ml = ml_path.read_text(encoding="utf-8")
    mli = mli_path.read_text(encoding="utf-8")
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert sorted(rdata["extracted_sha256"]) == sorted(f"extracted/{name}" for name in EXTRACTED_FILES)
    assert rdata["extracted_sha256"][f"extracted/{module}.ml"] == _sha256(ml_path), (
        "the committed extraction is not the one verify.sh audited"
    )
    assert rdata["extracted_sha256"][f"extracted/{module}.mli"] == _sha256(mli_path), (
        "the committed extraction is not the one verify.sh audited"
    )


@pytest.mark.unit
def test_extracted_ocaml_purity_and_reports() -> None:
    # The harness module declares every api_* operation of BitwiseOffsmApi.v; the module Frama-C links declares
    # the api_* operations among the Frama-C-facing values.
    diff_ops = sorted(v for v in _mli_values("bitwise_offsm_diff_rocq") if v.startswith("api_"))
    assert diff_ops == sorted([*REQUIRED_BITWISE_OPS, "api_exported_ops"])
    core_ops = sorted(v for v in _mli_values("bitwise_offsm_rocq") if v.startswith("api_"))
    assert core_ops == sorted(r.rsplit(".", 1)[-1] for r in FRAMA_C_FACING_ROOTS if ".api_" in r)

    api_src = _rocq_source("BitwiseOffsmApi.v")
    defined = re.findall(r"^\s*Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    assert sorted(defined) == diff_ops
    assert re.search(rf"^Definition api_exported_ops : Z := {len(REQUIRED_BITWISE_OPS)}\.$", api_src, re.M)

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module B = Bitwise_offsm_diff_rocq" in probe_src
    for op in REQUIRED_BITWISE_OPS:
        assert f'mark "{op}"' in probe_src, f"diff_probe.ml does not exercise {op}"
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert "bitwise_offsm_diff_rocq.cmx diff_probe.cmx" in run_diff

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rdata)

    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    _assert_diff_report_valid(ddata)


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v")
    diff = _extraction_roots("ExtractDiff.v")
    assert core == list(FRAMA_C_FACING_ROOTS)
    assert len(core) == len(set(core)) == 55
    api = [f"BitwiseOffsmApi.{op}" for op in REQUIRED_BITWISE_OPS]
    assert diff == [
        "BitwiseOffsmApi.api_exported_ops",
        *api[:55],
        *NON_API_ROOTS_BEFORE_SPLIT,
        *api[55:],
        *DIFF_ADDED_ROOTS,
    ]
    assert len(diff) == len(set(diff)) == 124
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too), and the
    # roots added by the split are exactly the roots of Extract.v that were not roots before it.
    assert set(core) <= set(diff)
    assert set(DIFF_ADDED_ROOTS) == set(core) - set(diff[: len(diff) - len(DIFF_ADDED_ROOTS)])

    # Each root is extracted under the last component of its name, and each module declares its roots.
    core_vals = set(_mli_values("bitwise_offsm_rocq"))
    diff_vals = set(_mli_values("bitwise_offsm_diff_rocq"))
    assert not {r.rsplit(".", 1)[-1] for r in core} - core_vals
    assert not {r.rsplit(".", 1)[-1] for r in diff} - diff_vals
    assert core_vals <= diff_vals
    # IvalSpec.top is the interval top of IvalVerified, extracted as top (in the harness module FvalSpec.top is top0).
    core_mli = (ROCQ_DIR / "extracted" / "bitwise_offsm_rocq.mli").read_text(encoding="utf-8")
    assert re.search(r"^val top : itv$", core_mli, re.M)

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too).
    assert _extraction_directives("Extract.v")
    assert _extraction_directives("Extract.v") == _extraction_directives("ExtractDiff.v")


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker verification tests")
def test_docker_offline_rocq_verify(tmp_path: Path) -> None:
    """Re-run clean offline Rocq verification using docker create/cp/start/cp/rm."""
    stage = tmp_path / "stage"
    shutil.copytree(PROTO_ROOT, stage / PROTO_ROOT.name, ignore=STAGING_IGNORE)
    for sib in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / sib / "rocq", stage / sib / "rocq", ignore=STAGING_IGNORE)

    cid = subprocess.check_output(
        [
            "docker",
            "create",
            "--network=none",
            BITWISE_ROCQ_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/stage /tmp/work && chmod -R u+w /tmp/work && cd /tmp/work/bitwise-offsm-verified/rocq && bash verify.sh",
        ],
        text=True,
    ).strip()
    try:
        subprocess.check_call(["docker", "cp", str(stage), f"{cid}:/tmp/stage"])
        subprocess.check_call(["docker", "start", "-a", cid], timeout=ROCQ_VERIFY_TIMEOUT)
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False)


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker differential tests")
def test_docker_offline_diff_suite(tmp_path: Path) -> None:
    """Re-run offline differential suite in framac-analysis:latest."""
    stage = tmp_path / "stage"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    cid = subprocess.check_output(
        [
            "docker",
            "create",
            "--network=none",
            FRAMAC_IMAGE,
            "cp -r /tmp/stage /tmp/work && chmod -R u+w /tmp/work && cd /tmp/work/diff && bash run_diff.sh",
        ],
        text=True,
    ).strip()
    try:
        subprocess.check_call(["docker", "cp", str(stage), f"{cid}:/tmp/stage"])
        subprocess.check_call(["docker", "start", "-a", cid], timeout=DIFF_RUN_TIMEOUT)
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False)
