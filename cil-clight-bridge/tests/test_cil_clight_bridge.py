"""Host QA test suite for cil-clight-bridge and fc-certc v4 (Tier A + Tier B).

Validates:
- rocq_report.json (0 Admitted, 0 unexpected axioms, 0 unsafe OCaml constructs,
  fresh extraction reproducibility, zarith_shim parity with fval-verified,
  >= 400 audited theorems, >= 846 lemmas, >= 1,246 statements, >= 34 negative
  witnesses, >= 50 exported ops, Tier A + Tier B C99 soundness, Wave 2.5/2.6
  and Tier B expression & statement normalizers, F3 CIAlloc concrete semantics
  and positive witness)
- certc_corpus_rate.json (offline end-to-end fc-certc certification rate across
  unfiltered 626 upstream ptests + preprocess-clean denominator, 19 unfiltered
  realworld-benchmark Eva-harness targets, companion compcert_suite >= 9/13,
  and per-TU compcert_eligible_tus across all 147 TUs)
- certc_report.json (50-core verified stack, 5/5 flagship showcase + 3/3
  real-world open-source C modules + 2/2 Multi-TU projects + 12/12
  3-architecture cross-compilation matrix with ELF header verification and
  QEMU/cross-GCC bit-exact parity + >= 46 adversarial rejections at exact gate
  with 0 binaries emitted + positive tmp_user and Tier B checks; 84/84
  CertifiedEvaRelChecker coverage with rocq_lowered=True across all three suites)
- Static hygiene and regression guards over hardened OCaml glue
  (export_cil_sexp.ml, parse_clight.ml, cil_clight_validator.ml) and fc_certc.py
- Pinned SHA-256 provenance of all real-world sources in showcase/realworld/SOURCES.json
- All generated JSON and self-contained offline HTML Assurance Certificates
  (single-TU, Multi-TU, aarch64-linux, riscv64-linux)
- README.md, TCB_AUDIT.md, and FORK_SYNC_NOTES.md numerical consistency,
  honest TCB boundary accounting, and explicit ./ or ../ relative Markdown links
- Repository hygiene: LF line endings, zero emojis, zero solver caches or stray
  build outputs.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
from typing import Any

import pytest

BRIDGE_ROOT = pathlib.Path(__file__).resolve().parent.parent
ROCQ_DIR = BRIDGE_ROOT / "rocq"
REPORTS_DIR = BRIDGE_ROOT / "reports"
CERTS_DIR = REPORTS_DIR / "certs"
SHOWCASE_DIR = BRIDGE_ROOT / "showcase"
REALWORLD_DIR = SHOWCASE_DIR / "realworld"
FC_CERTC_DIR = BRIDGE_ROOT / "fc_certc"
README_PATH = BRIDGE_ROOT / "README.md"
TCB_AUDIT_PATH = BRIDGE_ROOT / "TCB_AUDIT.md"
FORK_SYNC_PATH = FC_CERTC_DIR / "FORK_SYNC_NOTES.md"

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf\U00002300-\U000023ff]")

MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _load_json(path: pathlib.Path) -> dict[str, Any]:
    assert path.is_file(), f"Missing required JSON artifact: {path}"
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def test_rocq_report_integrity() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
    assert report["module"] == "CilClightBridge_core"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["admitted_count"] == 0
    assert report["zero_custom_axioms"] is True
    assert report["zero_compcert_parameters_core"] is True
    assert report["zero_obj_magic"] is True
    assert report["zero_assert_false"] is True
    assert report["zero_physical_equality"] is True
    assert report["zero_mutable_refs"] is True
    assert report["zero_rdefinitions_extracted"] is True
    assert report["zero_classical_extracted"] is True
    assert report["shim_identical_to_fval"] is True
    assert report["extraction_identical_to_committed"] is True
    assert report["ocaml_compile_ok"] is True
    assert report["signature_check_ok"] is True
    assert report["smoke_test_ok"] is True
    assert report["unexpected_axioms"] == []

    theorems = int(report["theorem_count"])
    lemmas = int(report["lemma_count"])
    total = int(report["total_proved_statements"])
    checked = int(report["assumptions_checked"])
    closed_n = int(report["closed_under_global_context_count"])
    reals_n = int(report["stdlib_reals_only_count"])
    compcert_n = int(report["stdlib_reals_and_compcert_count"])

    assert theorems >= 400
    assert lemmas >= 846
    assert total == theorems + lemmas
    assert total >= 1246
    assert checked == theorems
    assert closed_n + reals_n + compcert_n == theorems
    assert int(report["negative_witness_count"]) >= 34
    assert int(report["exported_operations_count"]) >= 50
    assert "ValidatorTierASoundness.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["ValidatorTierASoundness.v"]) >= 21
    assert "ValidatorTierBSoundness.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["ValidatorTierBSoundness.v"]) >= 23
    assert "CilClightTierBNorm.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CilClightTierBNorm.v"]) >= 6
    assert "CilClightNestedSc.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CilClightNestedSc.v"]) >= 1
    assert "CilClightPreInc.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CilClightPreInc.v"]) >= 5
    assert "CilClightExprNorm.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CilClightExprNorm.v"]) >= 12
    assert "CilClightStmtNorm.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CilClightStmtNorm.v"]) >= 14
    assert "CertifiedEvaAllocSound.v" in report["theorems_by_file"]
    assert "CertifiedEvaAllocWitness.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaAllocWitness.v"]) >= 2
    assert "MultiTuIdExtern.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["MultiTuIdExtern.v"]) >= 11
    assert "MultiTuLink.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["MultiTuLink.v"]) >= 9
    assert "CertifiedEvaFloat.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaFloat.v"]) >= 22
    assert "CertifiedEvaFloatCast.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaFloatCast.v"]) >= 2
    assert "CertifiedEvaShiftSound.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaShiftSound.v"]) >= 3
    assert "CertifiedEvaFlowChecker.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaFlowChecker.v"]) >= 3
    assert "CertifiedEvaRelCheckerSound.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaRelCheckerSound.v"]) >= 3
    assert "CertifiedEvaListSound.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaListSound.v"]) >= 4
    assert "CertifiedEvaLower.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaLower.v"]) >= 25
    assert "CertifiedEvaLowerExprSound.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaLowerExprSound.v"]) >= 6
    assert "CertifiedEvaLowerWitnesses.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaLowerWitnesses.v"]) >= 15
    assert "CertifiedEvaLowerStmtSound.v" in report["theorems_by_file"]
    assert int(report["theorems_by_file"]["CertifiedEvaLowerStmtSound.v"]) >= 5
    assert int(report["theorems_by_file"]["MachdepLockstep.v"]) >= 25


def test_extracted_ocaml_hygiene() -> None:
    ml_path = ROCQ_DIR / "extracted" / "cil_clight_bridge_core_rocq.ml"
    mli_path = ROCQ_DIR / "extracted" / "cil_clight_bridge_core_rocq.mli"
    shim_path = ROCQ_DIR / "zarith_shim.ml"
    assert ml_path.is_file() and mli_path.is_file() and shim_path.is_file()

    ml_text = ml_path.read_text(encoding="utf-8")
    mli_text = mli_path.read_text(encoding="utf-8")
    for forbidden in ("Obj.magic", "assert false", "==", "Rdefinitions", "Classical"):
        assert forbidden not in ml_text, f"Forbidden construct {forbidden!r} in extracted ML"
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml_text)

    for required_api in (
        "val api_aarch64_compcert_cfg :",
        "val api_riscv64_compcert_cfg :",
        "val api_validate_multi_tu :",
        "val api_check_id_bijection :",
        "val api_validate_extern_spec_table :",
        "val api_validate_multi_tu_checked :",
        "val api_check_cfg_fixpoint_flow :",
        "val api_check_cfg_module_flow :",
        "val api_check_cfg_fixpoint_rel :",
        "val api_check_cfg_module_rel :",
        "val api_collect_addr_taken_stmt :",
        "val api_lower_clight_function :",
        "val api_validate_strlit :",
        "val api_validate_strlit_list :",
        "val api_validate_strlit_global :",
        "val api_validate_extern_array_decl :",
        "val api_validate_union_global :",
        "val api_stage48_audited_libc_catalogue :",
        "val api_lookup_audited_libc_template :",
        "val api_validate_extern_spec_table_audited :",
        "val api_validate_indirect_call_sig :",
        "val api_validate_struct_pass_param :",
        "val api_validate_struct_return_lowering :",
        "val api_validate_wstrlit_global :",
    ):
        assert required_api in mli_text, f"Missing extracted API {required_api!r}"

    fval_shim = BRIDGE_ROOT.parent / "fval-verified" / "rocq" / "zarith_shim.ml"
    if fval_shim.is_file():
        assert shim_path.read_bytes() == fval_shim.read_bytes()

    # Confirm unverified OCaml AST normalizers remain eliminated from cil_clight_validator.ml
    validator_ml = (FC_CERTC_DIR / "cil_clight_validator.ml").read_text(encoding="utf-8")
    for deleted_fn in (
        "let rec reassoc_cil",
        "let rec reassoc_clight",
        "let rec strip_trailing_void_return",
        "let rec inline_retres_cil",
        "let rec flip_neg_break_clight",
        "let rec normalize_loops_clight",
    ):
        assert deleted_fn not in validator_ml, f"Unverified OCaml normalizer {deleted_fn!r} still present"


def test_realworld_sources_provenance() -> None:
    sources = _load_json(REALWORLD_DIR / "SOURCES.json")
    modules = sources["modules"]
    assert isinstance(modules, dict)
    for mod_id in ("06_tweetnacl_core", "07_musl_string", "08_oscs_powerwindow"):
        assert mod_id in modules
        files = modules[mod_id]["files"]
        assert isinstance(files, list) and len(files) >= 3
        for entry in files:
            fpath = REALWORLD_DIR / str(entry["path"])
            assert fpath.is_file(), f"Missing pinned real-world file: {fpath}"
            actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
            assert actual_sha == str(entry["sha256"]), f"SHA-256 drift in {entry['path']}"


def _check_certified_module(mod: dict[str, Any]) -> None:
    assert mod["passed"] is True
    assert mod["certified"] is True
    assert mod["bridge_status"] == "ok"
    assert mod["ccomp_exit_code"] == 0
    assert mod["oracle_4way_parity_ok"] is True
    assert mod["elf_arch_verified"] is True
    assert mod["alarms_valid"] == mod["alarms_total"]
    assert mod["acsl_valid"] == mod["acsl_total"]
    assert int(mod["certified_eva_functions"]) >= 1
    ce_results = mod.get("certified_eva_results", [])
    assert isinstance(ce_results, list) and len(ce_results) == int(mod["functions_validated"])
    for entry in ce_results:
        assert isinstance(entry, dict)
        assert entry.get("status") == "certified"
        assert entry.get("rocq_lowered") is True
    assert isinstance(mod["binary_sha256"], str) and len(mod["binary_sha256"]) == 64

    oracles = mod["oracles"]
    assert isinstance(oracles, dict)
    for oname in ("gcc_O0", "gcc_O2", "gcc_asan_ubsan", "clang_O2"):
        assert oname in oracles
        assert oracles[oname]["parity_ok"] is True
        assert oracles[oname]["digest"] == mod["ccomp_digest"]


def test_certc_report_showcase_realworld_multitu_cross_and_adversarial() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    assert report["status"] == "passed"
    assert report["schema_version"] == "2.0"
    assert report["framac_stack"] == "50-Core Verified Frama-C Stack"
    assert int(report["verified_cores"]) == 50
    assert report["showcase_total"] == 5
    assert report["showcase_passed"] == 5
    assert report["oracle_4way_parity_all_ok"] is True

    modules = report["showcase_modules"]
    assert isinstance(modules, list) and len(modules) == 5
    for mod in modules:
        assert isinstance(mod, dict)
        _check_certified_module(mod)

    cert_eva = report["certified_eva_summary"]
    assert isinstance(cert_eva, dict)
    assert int(cert_eva["certified_eva_functions"]) == 30
    assert int(cert_eva["total_functions_validated"]) == 30

    rw_cert_eva = report["realworld_certified_eva_summary"]
    assert isinstance(rw_cert_eva, dict)
    assert int(rw_cert_eva["certified_eva_functions"]) == 29
    assert int(rw_cert_eva["total_functions_validated"]) == 29

    mt_cert_eva = report["multitu_certified_eva_summary"]
    assert isinstance(mt_cert_eva, dict)
    assert int(mt_cert_eva["certified_eva_functions"]) == 25
    assert int(mt_cert_eva["total_functions_validated"]) == 25

    # Real-world open-source C modules (TweetNaCl, musl string, OSCS)
    assert report["realworld_provenance_verified"] is True
    assert report["realworld_total"] == 3
    assert report["realworld_passed"] == 3
    assert report["realworld_oracle_4way_parity_all_ok"] is True
    rw_modules = report["realworld_modules"]
    assert isinstance(rw_modules, list) and len(rw_modules) == 3
    rw_ids = {str(m["id"]) for m in rw_modules}
    assert rw_ids == {"06_tweetnacl_core", "07_musl_string", "08_oscs_powerwindow"}
    for mod in rw_modules:
        assert isinstance(mod, dict)
        _check_certified_module(mod)

    # Multi-TU / Multi-File C99 projects
    assert report["multitu_total"] == 2
    assert report["multitu_passed"] == 2
    assert report["multitu_oracle_4way_parity_all_ok"] is True
    mt_modules = report["multitu_modules"]
    assert isinstance(mt_modules, list) and len(mt_modules) == 2
    mt_ids = {str(m["id"]) for m in mt_modules}
    assert mt_ids == {"09_multitu_freertos_queue", "10_multitu_crypto_pipeline"}
    for mod in mt_modules:
        assert isinstance(mod, dict)
        _check_certified_module(mod)
        assert int(mod["tu_count"]) >= 2
        assert mod["multi_tu_link_validation"] == "ok"

    # 3-Architecture Embedded Certification Matrix (4 modules x 3 targets = 12)
    assert report["cross_arch_targets"] == ["x86_64-linux", "aarch64-linux", "riscv64-linux"]
    assert report["cross_arch_matrix_total"] == 12
    assert report["cross_arch_matrix_passed"] == 12
    assert report["cross_arch_parity_all_ok"] is True
    matrix = report["cross_arch_matrix"]
    assert isinstance(matrix, list) and len(matrix) == 12
    digests_by_mod: dict[str, set[str]] = {}
    targets_by_mod: dict[str, set[str]] = {}
    for row in matrix:
        assert isinstance(row, dict)
        assert row["passed"] is True
        assert row["certified"] is True
        assert row["elf_arch_verified"] is True
        assert row["x86_64_parity_ok"] is True
        assert row["cross_gcc_parity_ok"] is True
        mid = str(row["module_id"])
        tgt = str(row["target"])
        digests_by_mod.setdefault(mid, set()).add(str(row["ccomp_digest"]))
        targets_by_mod.setdefault(mid, set()).add(tgt)
        if tgt == "x86_64-linux":
            assert row["elf_machine_expected"] == "EM_X86_64"
        elif tgt == "aarch64-linux":
            assert row["elf_machine_expected"] == "EM_AARCH64"
            assert row["machdep"] == "aarch64"
            assert row["compiler"] == "ccomp-aarch64"
            assert row["qemu_emulator"] == "qemu-aarch64"
        elif tgt == "riscv64-linux":
            assert row["elf_machine_expected"] == "EM_RISCV"
            assert row["machdep"] == "riscv64"
            assert row["compiler"] == "ccomp-riscv64"
            assert row["qemu_emulator"] == "qemu-riscv64"
    assert len(digests_by_mod) == 4
    for mid, digs in digests_by_mod.items():
        assert len(digs) == 1, f"Cross-arch digest drift on {mid}: {digs}"
        assert targets_by_mod[mid] == {"x86_64-linux", "aarch64-linux", "riscv64-linux"}

    # Adversarial suite (>= 48 cases: 12 UB + >= 28 bridge + 6 Multi-TU + 2 cross-arch)
    assert int(report["adversarial_total"]) >= 48
    assert int(report["adversarial_passed"]) == int(report["adversarial_total"])
    assert int(report["adversarial_ub_gate_passed"]) == 12
    assert int(report["adversarial_bridge_gate_passed"]) >= 28
    assert int(report["adversarial_multitu_gate_passed"]) == 6
    assert int(report["adversarial_cross_arch_gate_passed"]) == 2

    cases = report["adversarial_cases"]
    assert isinstance(cases, list)
    case_map = {str(c["id"]): c for c in cases}
    for req_ub in (
        "ub_07_rel_buffer_oob",
        "ub_08_null_ptr_deref",
        "ub_09_non_nul_cstr",
        "ub_10_dlist_null_deref",
        "ub_07_wp_unsound_postcondition",
        "ub_08_wp_tampered_mlw_axiom",
    ):
        assert req_ub in case_map, f"Missing adversarial UB case {req_ub}"
        assert case_map[req_ub]["actual_gate"] == "ub_and_spec_gate"
        assert case_map[req_ub]["no_binary_produced"] is True
    assert case_map["ub_08_wp_tampered_mlw_axiom"].get("mlw_preflight_passed") is False
    for req_id, req_diag in (
        ("bridge_08_extra_compcert_global", "GlobalInitMismatch"),
        ("bridge_09_extra_compcert_func", "ControlFlowMismatch"),
        ("bridge_10_extra_compcert_struct", "MachdepMismatch"),
        ("bridge_11_malformed_clight", "ParseClightError"),
        ("multitu_01_extern_signedness", "CrossTuInterfaceMismatch"),
        ("multitu_02_struct_layout", "CrossTuCompositeMismatch"),
        ("multitu_03_dup_strong_symbol", "DuplicateStrongSymbol"),
        ("multitu_04_unresolved_extern", "UnresolvedExtern"),
        ("multitu_05_extern_contract_mismatch", "CrossTuInterfaceMismatch"),
        ("multitu_06_forged_id_bijection", "CrossTuInterfaceMismatch"),
        ("cross_01_aarch64_wrong_machdep", "MachdepMismatch"),
        ("cross_02_riscv64_wrong_machdep", "MachdepMismatch"),
    ):
        assert req_id in case_map, f"Missing adversarial case {req_id}"
        assert case_map[req_id]["actual_diagnostic"] == req_diag
        assert case_map[req_id]["no_binary_produced"] is True

    for req_id, req_diag, req_sub in (
        ("bridge_12_int128", "ExportCilError", "export_cil:"),
        ("bridge_13_long_double", "ExportCilError", "FLongDouble"),
        ("bridge_14_strlit_clight", "ParseClightError", "parse_clight:"),
        ("bridge_15_undeclared_temp_clight", "ParseClightError", "$99"),
        ("bridge_16_unknown_cil_json_kind", "ValidateGlueError", "validate_glue:"),
        ("bridge_17_const_cast_truncation", "ImplicitCastMismatch", None),
        ("bridge_18_strlit_payload_mismatch", "GlobalInitMismatch", None),
        ("bridge_19_addrof_offset_mismatch", "GlobalInitMismatch", None),
        ("bridge_20_union_init_mismatch", "GlobalInitMismatch", None),
        ("bridge_21_incomplete_array_def", "TypeOrSignednessMismatch", None),
        ("bridge_22_abi_attr_weak", "ExportCilError", "export_cil:"),
        ("bridge_23_fnptr_param_mismatch", "TypeOrSignednessMismatch", None),
        ("bridge_24_fnptr_return_mismatch", "TypeOrSignednessMismatch", None),
        ("bridge_25_struct_byval_field_swap", "MachdepMismatch", None),
        ("bridge_26_struct_byval_volatile_drop", "VolatileMismatch", None),
        ("bridge_27_implicit_narrowing_cast", "ImplicitCastMismatch", None),
        ("bridge_28_fnptr_abi_or_machdep_mismatch", "TypeOrSignednessMismatch", None),
        ("bridge_29_undeclared_goto_label", "ControlFlowMismatch", None),
    ):
        assert req_id in case_map, f"Missing hardened adversarial case {req_id}"
        assert case_map[req_id]["actual_diagnostic"] == req_diag
        assert case_map[req_id]["no_binary_produced"] is True
        if req_sub is not None:
            assert req_sub in str(case_map[req_id].get("error_detail", ""))

    tmp_pos = report.get("tmp_user_positive_check")
    assert isinstance(tmp_pos, dict), "Missing tmp_user_positive_check in certc_report.json"
    assert tmp_pos["passed"] is True
    assert tmp_pos["certified"] is True
    assert tmp_pos["locals_temp_flags"]["tmp_user"] is False
    assert tmp_pos["locals_temp_flags"]["tmp"] is False
    assert tmp_pos["body_var_kinds"]["tmp_user"] == ["var"]
    assert tmp_pos["body_var_kinds"]["tmp"] == ["var"]
    assert tmp_pos["run_exit_code"] == 0

    tier_b_pos = report.get("tier_b_positive_check")
    assert isinstance(tier_b_pos, dict), "Missing tier_b_positive_check in certc_report.json"
    assert tier_b_pos["passed"] is True
    assert tier_b_pos["certified"] is True
    assert tier_b_pos["struct_passing_enabled"] is True
    assert tier_b_pos["bridge_status"] == "ok"
    assert tier_b_pos["run_exit_code"] == 0

    emb_nul_pos = report.get("embedded_nul_strlit_positive_check")
    assert isinstance(emb_nul_pos, dict), "Missing embedded_nul_strlit_positive_check in certc_report.json"
    assert emb_nul_pos["passed"] is True
    assert emb_nul_pos["certified"] is True
    assert emb_nul_pos["bridge_status"] == "ok"
    assert emb_nul_pos["braced_skip_validation_ok"] is True
    assert emb_nul_pos["tampered_strlit_skip_rejected_global_init_mismatch"] is True
    assert emb_nul_pos["tampered_ranges2_skip_rejected_global_init_mismatch"] is True
    assert emb_nul_pos["run_exit_code"] == 0

    for case in cases:
        assert isinstance(case, dict)
        assert case["passed"] is True
        assert case["no_binary_produced"] is True
        assert case["actual_gate"] == case["expected_gate"]
        if case["expected_diagnostic"] is not None:
            assert case["actual_diagnostic"] == case["expected_diagnostic"]


def _check_certificate_pair(
    cert_json_path: pathlib.Path,
    cert_html_path: pathlib.Path,
    *,
    expected_target: str,
    expected_machdep: str,
    expected_sha: str,
    expected_tu_count: int,
) -> None:
    assert cert_json_path.is_file(), f"Missing cert JSON: {cert_json_path}"
    assert cert_html_path.is_file(), f"Missing cert HTML: {cert_html_path}"

    cert = _load_json(cert_json_path)
    assert cert["schema_version"] == "2.0"
    assert cert["status"] == "certified"
    assert cert["failed_gate"] is None
    assert cert["target"] == expected_target
    assert cert["machdep"] == expected_machdep

    src = cert["source"]
    assert isinstance(src, dict)
    assert int(src["tu_count"]) == expected_tu_count
    assert len(src["translation_units"]) == expected_tu_count
    assert isinstance(src["sha256"], str) and len(src["sha256"]) == 64
    assert isinstance(src["preprocessed_sha256"], str) and len(src["preprocessed_sha256"]) == 64

    fc = cert["framac_verification"]
    assert isinstance(fc, dict)
    assert fc["dropin_version"] == "50-Core Verified Frama-C Stack"
    assert int(fc["verified_cores"]) == 50
    assert fc["ub_and_spec_gate"]["gate_passed"] is True
    if fc.get("wp_enabled"):
        wp_pc = fc.get("wp_proofcheck")
        assert isinstance(wp_pc, dict), "Missing wp_proofcheck on --wp certificate"
        assert wp_pc["ok"] is True
        assert wp_pc["mlw_preflight_passed"] is True
        assert int(wp_pc["uncertified_vcs"]) == 0
        assert int(wp_pc["admitted_count"]) == 0
        assert int(wp_pc["unexpected_axioms_count"]) == 0
        assert int(wp_pc["tier1_rocq_certified"]) + int(wp_pc["tier2_ethos_certified"]) == int(wp_pc["vcs_emitted"])

    rocq = cert["rocq_bridge_core"]
    assert isinstance(rocq, dict)
    assert rocq["module"] == "CilClightBridge_core"
    assert rocq["admitted_count"] == 0
    assert rocq["zero_custom_axioms"] is True

    br = cert["bridge_validation"]
    assert isinstance(br, dict)
    assert br["status"] == "ok"
    assert br["machdep_check"] == "ok"
    assert br["composite_env_check"] == "ok"
    assert br["program_validation"] == "ok"
    if expected_tu_count > 1:
        assert br["mode"] == "multi_tu"
        assert br["multi_tu_link_validation"] == "ok"

    cc = cert["compcert_compilation"]
    assert isinstance(cc, dict)
    assert cc["compiled"] is True
    assert cc["elf_arch_verified"] is True
    assert cc["binary_sha256"] == expected_sha
    if expected_target != "x86_64-linux":
        qemu = cc["qemu_execution"]
        assert isinstance(qemu, dict) and qemu["executed"] is True and qemu["exit_code"] == 0

    html_text = cert_html_path.read_text(encoding="utf-8")
    assert "<!DOCTYPE html>" in html_text
    assert "fc-certc v2 Full-Stack C99 Assurance Certificate" in html_text
    assert str(src["sha256"]) in html_text
    assert str(cc["binary_sha256"]) in html_text
    assert "http://" not in html_text and "https://" not in html_text


def test_assurance_certificates_schema_and_html() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    all_x86 = list(report["showcase_modules"]) + list(report["realworld_modules"]) + list(report["multitu_modules"])
    assert len(all_x86) == 10
    for mod in all_x86:
        assert isinstance(mod, dict)
        _check_certificate_pair(
            REPORTS_DIR / str(mod["cert_json"]),
            REPORTS_DIR / str(mod["cert_html"]),
            expected_target="x86_64-linux",
            expected_machdep="gcc_x86_64",
            expected_sha=str(mod["binary_sha256"]),
            expected_tu_count=int(mod["tu_count"]),
        )

    # Cross-architecture (aarch64-linux & riscv64-linux) Assurance Certificates
    cross_rows = [r for r in report["cross_arch_matrix"] if r["target"] != "x86_64-linux"]
    assert len(cross_rows) == 8
    for row in cross_rows:
        assert isinstance(row, dict)
        _check_certificate_pair(
            REPORTS_DIR / str(row["cert_json"]),
            REPORTS_DIR / str(row["cert_html"]),
            expected_target=str(row["target"]),
            expected_machdep=str(row["machdep"]),
            expected_sha=str(row["binary_sha256"]),
            expected_tu_count=int(row["tu_count"]),
        )


def test_docs_consistency_and_markdown_links() -> None:
    rocq = _load_json(ROCQ_DIR / "rocq_report.json")
    certc = _load_json(REPORTS_DIR / "certc_report.json")

    readme = README_PATH.read_text(encoding="utf-8")
    tcb = TCB_AUDIT_PATH.read_text(encoding="utf-8")
    assert FORK_SYNC_PATH.is_file()

    # Verify numerical consistency between reports and README
    assert f"**{rocq['theorem_count']}**" in readme
    assert f"**{rocq['lemma_count']}**" in readme
    assert f"{rocq['total_proved_statements']} proved statements" in readme
    assert f"`{rocq['closed_under_global_context_count']}` Closed" in readme
    assert (
        f"`{certc['certified_eva_summary']['certified_eva_functions']}/{certc['certified_eva_summary']['total_functions_validated']}`"
        in readme
    )
    assert f"({certc['adversarial_passed']}/{certc['adversarial_total']} Rejected" in readme
    assert f"({certc['showcase_passed']}/{certc['showcase_total']} Certified" in readme
    assert f"({certc['realworld_passed']}/{certc['realworld_total']} Certified" in readme
    assert f"({certc['multitu_passed']}/{certc['multitu_total']} Certified" in readme
    assert f"({certc['cross_arch_matrix_passed']}/{certc['cross_arch_matrix_total']} Certified" in readme

    # Explicit ./ or ../ relative Markdown links and target existence
    for md_path in (README_PATH, TCB_AUDIT_PATH, FORK_SYNC_PATH):
        text = md_path.read_text(encoding="utf-8")
        links = MD_LINK_RE.findall(text)
        assert links, f"Expected Markdown links in {md_path}"
        for target in links:
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), (
                f"Markdown link {target!r} in {md_path.name} must start with './' or '../'"
            )
            rel_file = target.split("#", 1)[0]
            resolved = (md_path.parent / rel_file).resolve()
            assert resolved.exists(), f"Broken relative link {target!r} in {md_path.name} -> {resolved}"

    # Ensure honest TCB sections are present and dishonest claims stay absent
    assert "zero soundness decisions" not in readme.lower()
    assert "zero soundness decisions" not in tcb.lower()
    for required_topic in (
        "export_cil_sexp.ml",
        "parse_clight.ml",
        "ocamlopt",
        "Alt-Ergo",
        "ccomp",
        "ccomp-aarch64",
        "ccomp-riscv64",
        "MultiTuIdExtern.v",
        "MultiTuLink.v",
        "CertifiedEvaFlowChecker.v",
        "CertifiedEvaRelChecker.v",
        "CertifiedEvaFloatCast.v",
        "CertifiedEvaListPool.v",
        "48-Core",
        "qemu-aarch64",
        "lower_stmt",
        "addr_taken_vars",
        "init_st",
        "no_hoisted_set",
        "ValidateGlueError",
        "ExportCilError",
        "int_in_range_of_cl_type",
        "z_in_btype_range",
        "alloc_cl_fresh_temp",
    ):
        assert required_topic in tcb


def _load_py_module(name: str, path: pathlib.Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_glue_hardening_static_hygiene() -> None:
    exporter_ml = (FC_CERTC_DIR / "export_cil_sexp.ml").read_text(encoding="utf-8")
    parser_ml = (FC_CERTC_DIR / "parse_clight.ml").read_text(encoding="utf-8")
    validator_ml = (FC_CERTC_DIR / "cil_clight_validator.ml").read_text(encoding="utf-8")
    driver_py = (FC_CERTC_DIR / "fc_certc.py").read_text(encoding="utf-8")

    # 1. export_cil_sexp.ml: no silent IInt128/IUInt128/FLongDouble coercions; strict is_cil_temp
    for forbidden_export in (
        'IInt128 -> ("i64"',
        'IUInt128 -> ("i64"',
        "FDouble | FFloat64 | FLongDouble",
    ):
        assert forbidden_export not in exporter_ml, (
            f"Silent coercion regression in export_cil_sexp.ml: {forbidden_export!r}"
        )
    for required_export in (
        'IInt128 -> failwith "export_cil:',
        'IUInt128 -> failwith "export_cil:',
        'FLongDouble -> failwith "export_cil:',
        "export_cil: unsupported variadic",
        "export_cil: unsupported type TBuiltin_va_list",
        "export_cil: unsupported top-level inline assembly",
    ):
        assert required_export in exporter_ml, f"Missing fail-closed guard in export_cil_sexp.ml: {required_export!r}"

    m_temp = re.search(r"let is_cil_temp[^\n]*\n(.*?)\n\n", exporter_ml, re.DOTALL)
    assert m_temp is not None, "Missing is_cil_temp definition in export_cil_sexp.ml"
    is_cil_temp_body = m_temp.group(1)
    assert '"tmp"' not in is_cil_temp_body and '"tmp_"' not in is_cil_temp_body, (
        f"is_cil_temp must not match user local prefix tmp/tmp_: {is_cil_temp_body!r}"
    )
    assert "vi.vtemp" in is_cil_temp_body and "vi.vdescr" in is_cil_temp_body

    # 2. parse_clight.ml: range-guarded constant casts, fail-closed string literals & undeclared temps
    assert "let int_in_range_of_cl_type" in parser_ml
    assert "int_in_range_of_cl_type z src_ty && int_in_range_of_cl_type z ty" in parser_ml
    assert "| TStrLit _ -> EConstInt" not in parser_ml
    assert "parse_clight: unsupported string literal" in parser_ml
    assert "parse_clight: undeclared temporary" in parser_ml
    assert "let is_hoisted_str =" in parser_ml
    assert "let normalize_byte_array_inits" in parser_ml

    # 3. cil_clight_validator.ml: no silent JSON wildcards, no 900001 temp fabrication,
    #    range-guarded constant retagging, and structured ValidateGlueError emission
    assert "900001" not in validator_ml, "Hardcoded 900001 call-return temp ID regression"
    assert "let z_in_btype_range" in validator_ml
    assert "let alloc_cl_fresh_temp" in validator_ml
    for deleted_wildcard in (
        "| _ -> BTvoid",
        "| _ -> IDSpace (z 0)",
        "| _ -> BAbsfloat",
        "| _ -> CEConstInt (z 0, ty)",
        "| _ -> CLVar (z 0, ty)",
        "| _ -> CSSkip",
    ):
        assert deleted_wildcard not in validator_ml, (
            f"Deleted silent wildcard reappeared in cil_clight_validator.ml: {deleted_wildcard!r}"
        )
    for required_val in (
        '"ValidateGlueError"',
        '"glue_error"',
        'String.starts_with ~prefix:"validate_glue:"',
        "validate_glue: unknown CIL statement kind:",
        "validate_glue: unknown CIL expression kind:",
        "validate_glue: unknown btype kind:",
    ):
        assert required_val in validator_ml, (
            f"Missing ValidateGlueError guard in cil_clight_validator.ml: {required_val!r}"
        )

    # 4. fc_certc.py: handles ValidateGlueError, ExportCilError, and Tier B -fstruct-passing
    for required_driver in (
        "ValidateGlueError",
        "glue_error",
        "validate_glue:",
        "ExportCilError",
        "export_error",
        "export_cil:",
        "-fstruct-passing",
        "struct_passing_enabled",
        "ValidatorTierBSoundness",
    ):
        assert required_driver in driver_py, f"Missing glue/Tier B handling in fc_certc.py: {required_driver!r}"

    # 5. All hardened, Tier A & Tier B adversarial fixtures + positive checks exist and are registered in run_showcase.py
    adv_dir = SHOWCASE_DIR / "adversarial"
    for rel_fixture in (
        "bridge_12_int128.c",
        "bridge_13_long_double.c",
        "bridge_14_strlit_clight/valid.c",
        "bridge_14_strlit_clight/strlit.light.c",
        "bridge_15_undeclared_temp_clight/valid.c",
        "bridge_15_undeclared_temp_clight/undeclared_temp.light.c",
        "bridge_16_unknown_cil_json_kind/malformed_cil.json",
        "bridge_16_unknown_cil_json_kind/valid.light.c",
        "bridge_17_const_cast_truncation/valid.c",
        "bridge_17_const_cast_truncation/const_cast_truncation.light.c",
        "bridge_18_strlit_payload_mismatch/valid.c",
        "bridge_18_strlit_payload_mismatch/strlit_mismatch.light.c",
        "bridge_19_addrof_offset_mismatch/valid.c",
        "bridge_19_addrof_offset_mismatch/addrof_mismatch.light.c",
        "bridge_20_union_init_mismatch/valid.c",
        "bridge_20_union_init_mismatch/union_mismatch.light.c",
        "bridge_21_incomplete_array_def/valid.c",
        "bridge_21_incomplete_array_def/incomplete_array_def.light.c",
        "bridge_22_abi_attr_weak.c",
        "bridge_23_fnptr_param_mismatch.c",
        "bridge_24_fnptr_return_mismatch.c",
        "bridge_25_struct_byval_field_swap.c",
        "bridge_26_struct_byval_volatile_drop.c",
        "bridge_27_implicit_narrowing_cast.c",
        "bridge_28_fnptr_abi_or_machdep_mismatch.c",
        "bridge_29_undeclared_goto_label/valid.c",
        "bridge_29_undeclared_goto_label/undeclared_goto.light.c",
        "positive_tmp_user.c",
        "positive_tier_b_fnptr_struct.c",
        "positive_embedded_nul_strlit.c",
    ):
        assert (adv_dir / rel_fixture).is_file(), f"Missing regression fixture: {rel_fixture}"

    showcase_mod = _load_py_module("run_showcase_mod", SHOWCASE_DIR / "run_showcase.py")
    adv_cases: list[dict[str, Any]] = showcase_mod.ADVERSARIAL_CASES
    assert len(adv_cases) >= 46
    reg_ids = {str(c["id"]) for c in adv_cases}
    for req_id in (
        "bridge_12_int128",
        "bridge_13_long_double",
        "bridge_14_strlit_clight",
        "bridge_15_undeclared_temp_clight",
        "bridge_16_unknown_cil_json_kind",
        "bridge_17_const_cast_truncation",
        "bridge_18_strlit_payload_mismatch",
        "bridge_19_addrof_offset_mismatch",
        "bridge_20_union_init_mismatch",
        "bridge_21_incomplete_array_def",
        "bridge_22_abi_attr_weak",
        "bridge_23_fnptr_param_mismatch",
        "bridge_24_fnptr_return_mismatch",
        "bridge_25_struct_byval_field_swap",
        "bridge_26_struct_byval_volatile_drop",
        "bridge_27_implicit_narrowing_cast",
        "bridge_28_fnptr_abi_or_machdep_mismatch",
        "bridge_29_undeclared_goto_label",
    ):
        assert req_id in reg_ids, f"Adversarial case {req_id!r} not registered in run_showcase.py"


def test_tier_c_adversarial_fixtures_and_registration() -> None:
    adv_dir = SHOWCASE_DIR / "adversarial"
    tier_c_fixtures = (
        "bridge_30_float_1ulp_tamper/valid.c",
        "bridge_30_float_1ulp_tamper/float_1ulp_tamper.light.c",
        "bridge_31_vol_struct_field_drop/valid.c",
        "bridge_31_vol_struct_field_drop/vol_struct_field_drop.light.c",
        "bridge_32_referenced_extra_static_fn/valid.c",
        "bridge_32_referenced_extra_static_fn/referenced_extra_static_fn.light.c",
        "bridge_33_clight_temp_inline_aliased_write/valid.c",
        "bridge_33_clight_temp_inline_aliased_write/temp_inline_aliased_write.light.c",
        "bridge_34_vol_lval_strip_nonbool_ne0/valid.c",
        "bridge_34_vol_lval_strip_nonbool_ne0/nonbool_ne0_strip.light.c",
        "bridge_35_dead_if_with_deref_or_div/valid.c",
        "bridge_35_dead_if_with_deref_or_div/dead_if_deref.light.c",
        "bridge_36_nonconst_void_cast_stmt/valid.c",
        "bridge_36_nonconst_void_cast_stmt/nonconst_void_cast.light.c",
        "bridge_37_dual_volatile_unseq.c",
        "bridge_38_variadic_fail_closed.c",
        "bridge_39_dead_after_break_loop/valid.c",
        "bridge_39_dead_after_break_loop/dead_after_break_loop.light.c",
    )
    for rel_fixture in tier_c_fixtures:
        fpath = adv_dir / rel_fixture
        assert fpath.is_file(), f"Missing Tier C adversarial fixture: {rel_fixture}"
        raw = fpath.read_bytes()
        assert len(raw) > 0, f"Empty Tier C adversarial fixture: {rel_fixture}"
        assert b"\r\n" not in raw, f"CRLF line ending in Tier C adversarial fixture: {rel_fixture}"

    run_sh = SHOWCASE_DIR / "run_showcase.sh"
    assert run_sh.is_file()
    assert "run_showcase.py" in run_sh.read_text(encoding="utf-8")

    showcase_mod = _load_py_module("run_showcase_tier_c_mod", SHOWCASE_DIR / "run_showcase.py")
    adv_cases: list[dict[str, Any]] = showcase_mod.ADVERSARIAL_CASES
    assert len(adv_cases) == 66
    case_map = {str(c["id"]): c for c in adv_cases}
    expected_tier_c: dict[str, str] = {
        "bridge_30_float_1ulp_tamper": "GlobalInitMismatch",
        "bridge_31_vol_struct_field_drop": "VolatileMismatch",
        "bridge_32_referenced_extra_static_fn": "ControlFlowMismatch",
        "bridge_33_clight_temp_inline_aliased_write": "ControlFlowMismatch",
        "bridge_34_vol_lval_strip_nonbool_ne0": "TypeOrSignednessMismatch",
        "bridge_35_dead_if_with_deref_or_div": "ControlFlowMismatch",
        "bridge_36_nonconst_void_cast_stmt": "ParseClightError",
        "bridge_37_dual_volatile_unseq": "EvalOrderSideEffectHazard",
        "bridge_38_variadic_fail_closed": "ExportCilError",
        "bridge_39_dead_after_break_loop": "ControlFlowMismatch",
    }
    for cid, exp_diag in expected_tier_c.items():
        assert cid in case_map, f"Tier C adversarial case {cid!r} not registered in run_showcase.py"
        entry = case_map[cid]
        assert entry["category"] == "bridge_gate"
        assert entry["expected_gate"] == "bridge_gate"
        assert entry["expected_diagnostic"] == exp_diag
        for src in entry["sources"]:
            assert (SHOWCASE_DIR / str(src)).is_file(), f"Missing source {src!r} for {cid}"
        if "clight_fixture" in entry:
            assert (SHOWCASE_DIR / str(entry["clight_fixture"])).is_file(), (
                f"Missing clight_fixture {entry['clight_fixture']!r} for {cid}"
            )


def test_tier_d_adversarial_fixtures_and_registration() -> None:
    adv_dir = SHOWCASE_DIR / "adversarial"
    expected_tier_d: dict[str, str] = {
        "bridge_bitfield_width_mismatch": "BitfieldUnsupported",
        "bridge_bitfield_signedness_mismatch": "BitfieldUnsupported",
        "bridge_vararg_def_rejected": "ExportCilError",
        "bridge_vararg_unwhitelisted_extern": "UnresolvedExtern",
        "bridge_vararg_fixed_arg_mismatch": "CrossTuInterfaceMismatch",
        "bridge_45_union_preinc_alias": "EvalOrderSideEffectHazard",
        "bridge_46_chained_const_alias": "EvalOrderSideEffectHazard",
    }
    for cid in expected_tier_d:
        fpath = adv_dir / f"{cid}.c"
        assert fpath.is_file(), f"Missing Tier D adversarial fixture: {cid}.c"
        raw = fpath.read_bytes()
        assert len(raw) > 0, f"Empty Tier D adversarial fixture: {cid}.c"
        assert b"\r\n" not in raw, f"CRLF line ending in Tier D adversarial fixture: {cid}.c"

    showcase_mod = _load_py_module("run_showcase_tier_d_mod", SHOWCASE_DIR / "run_showcase.py")
    case_map = {str(c["id"]): c for c in showcase_mod.ADVERSARIAL_CASES}
    for cid, exp_diag in expected_tier_d.items():
        assert cid in case_map, f"Tier D adversarial case {cid!r} not registered in run_showcase.py"
        entry = case_map[cid]
        assert entry["category"] == "bridge_gate"
        assert entry["expected_gate"] == "bridge_gate"
        assert entry["expected_diagnostic"] == exp_diag
        for src in entry["sources"]:
            assert (SHOWCASE_DIR / str(src)).is_file(), f"Missing source {src!r} for {cid}"


def test_fc_certc_glue_error_classification(tmp_path: pathlib.Path) -> None:
    fc_mod = _load_py_module("fc_certc_mod", FC_CERTC_DIR / "fc_certc.py")

    # ExportCilError extraction from Frama-C stderr/stdout
    err = fc_mod.extract_export_cil_error(
        '[kernel] Unexpected error (Failure("export_cil: unsupported integer kind IInt128")).\n',
        "",
    )
    assert err == "export_cil: unsupported integer kind IInt128"
    assert fc_mod.extract_export_cil_error("[kernel] syntax error\n", "") is None

    # ValidateGlueError from structured verdict JSON
    verdict_json = tmp_path / "verdict.json"
    verdict_json.write_text(
        json.dumps(
            {
                "status": "error",
                "mode": "single_tu",
                "target": "x86_64-linux",
                "machdep_check": "error",
                "composite_env_check": "error",
                "program_validation": "error",
                "error_kind": "ValidateGlueError",
                "glue_error": "validate_glue: unknown CIL statement kind: bogus_stmt_kind",
            }
        ),
        encoding="utf-8",
    )
    dummy_res = subprocess.CompletedProcess(args=["validator"], returncode=1, stdout="", stderr="")
    parsed = fc_mod.parse_validator_verdict(verdict_json, dummy_res, mode="single_tu")
    assert parsed["error_kind"] == "ValidateGlueError"
    assert parsed["glue_error"] == "validate_glue: unknown CIL statement kind: bogus_stmt_kind"

    # ValidateGlueError and ParseClightError from stderr fallback (no verdict JSON file)
    missing = tmp_path / "missing_verdict.json"
    glue_res = subprocess.CompletedProcess(
        args=["validator"],
        returncode=1,
        stdout="",
        stderr='Fatal error: exception Failure("validate_glue: unknown btype kind: foo")',
    )
    parsed_glue = fc_mod.parse_validator_verdict(missing, glue_res, mode="single_tu")
    assert parsed_glue["error_kind"] == "ValidateGlueError"
    assert "validate_glue: unknown btype kind: foo" in parsed_glue["glue_error"]

    parse_res = subprocess.CompletedProcess(
        args=["validator"],
        returncode=1,
        stdout="",
        stderr="Fatal error: exception Failure(\"parse_clight: undeclared temporary '$99'\")",
    )
    parsed_cl = fc_mod.parse_validator_verdict(missing, parse_res, mode="multi_tu")
    assert parsed_cl["error_kind"] == "ParseClightError"
    assert "parse_clight: undeclared temporary '$99'" in parsed_cl["parser_error"]


def test_f3_cialloc_fix_and_positive_witness() -> None:
    checker_v = (ROCQ_DIR / "CertifiedEvaChecker.v").read_text(encoding="utf-8")
    alloc_sound_v = (ROCQ_DIR / "CertifiedEvaAllocSound.v").read_text(encoding="utf-8")
    witness_v = (ROCQ_DIR / "CertifiedEvaAllocWitness.v").read_text(encoding="utf-8")
    extract_v = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    rocq = _load_json(ROCQ_DIR / "rocq_report.json")
    tcb = TCB_AUDIT_PATH.read_text(encoding="utf-8")

    # Concrete CStep_alloc transition in cfg_step + base_id freshness guard
    assert "| CStep_alloc :" in checker_v
    assert "Mem.alloc m 0 byte_size" in checker_v
    assert "ae_base_fresh" in checker_v
    assert "Definition mb_alloc_update" in alloc_sound_v
    assert "Definition mem_ptrs_valid" in alloc_sound_v

    # Concrete non-vacuous positive witness through CIAlloc
    assert "Theorem positive_witness_cialloc_checker_accepts" in witness_v
    assert "Theorem positive_witness_cialloc_body_reachable_and_safe" in witness_v
    assert "Print Assumptions CertifiedEvaAllocWitness.positive_witness_cialloc_checker_accepts." in extract_v
    assert "Print Assumptions CertifiedEvaAllocWitness.positive_witness_cialloc_body_reachable_and_safe." in extract_v
    assert (
        "CertifiedEvaAllocWitness.positive_witness_cialloc_checker_accepts"
        in rocq["closed_under_global_context_theorems"]
    )
    assert (
        "CertifiedEvaAllocWitness.positive_witness_cialloc_body_reachable_and_safe"
        in rocq["stdlib_reals_and_compcert_theorems"]
    )

    # Intraprocedural CICall boundary explicitly documented
    assert "CStep_alloc" in tcb
    assert "CStep_call" in tcb
    assert "CertifiedEvaAllocWitness.v" in tcb


def test_certc_corpus_rate_report() -> None:
    script_path = BRIDGE_ROOT / "scripts" / "measure_corpus_rate.py"
    assert script_path.is_file(), f"Missing measurement script: {script_path}"

    report = _load_json(REPORTS_DIR / "certc_corpus_rate.json")
    assert report["schema_version"] == "1.0"
    assert report["arch"] == "x86_64"
    assert report["target"] == "x86_64-linux"
    assert str(report["image"]) == "framac-certc:local"
    assert str(report["image_digest"]).startswith("sha256:")
    assert len(str(report["image_digest"]).split(":", 1)[1]) == 64
    assert str(report["realworld_corpus_image_digest"]).startswith("sha256:")
    assert len(str(report["realworld_corpus_image_digest"]).split(":", 1)[1]) == 64

    ptests = report["ptests"]
    rw = report["realworld_benchmark"]
    assert isinstance(ptests, dict) and isinstance(rw, dict)

    def _check_bucket(obj: dict[str, Any]) -> None:
        total = int(obj["total_files"])
        cert = int(obj["certified"])
        rej = int(obj["rejected"])
        errs = int(obj["errors"])
        touts = int(obj["timeouts"])
        eva = int(obj["certified_eva_certified"])
        assert total > 0
        assert cert + rej + errs + touts == total
        assert 0 <= eva <= cert
        expected_pct = round(100.0 * cert / total, 1)
        assert float(obj["certification_rate_pct"]) == expected_pct
        reasons = obj["rejection_reasons"]
        assert isinstance(reasons, dict)
        assert sum(int(v) for v in reasons.values()) == rej + errs + touts

    _check_bucket(report)
    _check_bucket(ptests)
    _check_bucket(rw)

    # Top-level totals must equal ptests + realworld_benchmark (no denominator gaming)
    for key in ("total_files", "certified", "rejected", "errors", "timeouts", "certified_eva_certified"):
        assert int(report[key]) == int(ptests[key]) + int(rw[key]), f"Top-level mismatch on {key}"

    assert int(ptests["total_files"]) == 626
    assert int(ptests["certified"]) >= 37
    assert int(ptests["errors"]) == 0
    assert len(ptests["certified_files"]) == int(ptests["certified"])
    assert len(ptests["certified_eva_files"]) == int(ptests["certified_eva_certified"])
    assert sum(int(v["total_files"]) for v in ptests["by_subdirectory"].values()) == int(ptests["total_files"])

    # Transparent preprocess-clean companion denominator for ptests
    pp_errs = int(ptests["rejection_reasons"].get("framac_preprocess_or_include_error", 0))
    pp_clean_total = int(ptests["preprocess_clean_total"])
    assert pp_clean_total == int(ptests["total_files"]) - pp_errs
    assert pp_clean_total > 0
    assert float(ptests["preprocess_clean_rate_pct"]) == round(100.0 * int(ptests["certified"]) / pp_clean_total, 1)

    assert len(rw["certified_files"]) == int(rw["certified"])
    assert len(rw["targets"]) == int(rw["total_files"])
    assert int(rw["total_files"]) == 19
    assert int(rw["errors"]) == 0

    # Companion compcert_suite (deterministic C99 harnesses + verbatim upstream library TUs)
    cs = rw["compcert_suite"]
    assert isinstance(cs, dict)
    cs_total = int(cs["suite_targets_total"])
    cs_cert = int(cs["certified"])
    cs_rej = int(cs["rejected"])
    cs_errs = int(cs["errors"])
    cs_touts = int(cs["timeouts"])
    assert int(cs["denominator_total_realworld_targets"]) == 19
    assert cs_total > 0
    assert cs_errs == 0
    assert cs_cert >= 9
    assert cs_cert + cs_rej + cs_errs + cs_touts == cs_total
    assert len(cs["certified_targets"]) == cs_cert
    for req_target in (
        "musl_string",
        "musl_math",
        "oscs_papabench",
        "mbedtls_core",
        "freertos_kernel",
        "oscs_microstrain",
    ):
        assert req_target in cs["certified_targets"], f"Expected {req_target} certified in compcert_suite"
    assert len(cs["targets"]) == cs_total
    assert float(cs["certification_rate_pct_of_suite"]) == round(100.0 * cs_cert / cs_total, 1)
    assert float(cs["certification_rate_pct_of_realworld_19"]) == round(100.0 * cs_cert / 19, 1)
    assert sum(int(v) for v in cs["rejection_reasons"].values()) == cs_rej + cs_errs + cs_touts

    # Companion compcert_eligible_tus (per-TU --compile-only bridge certification across all 147 TUs)
    ct = rw["compcert_eligible_tus"]
    assert isinstance(ct, dict)
    ct_total = int(ct["total_tus"])
    ct_elig = int(ct["compcert_eligible_total"])
    ct_lib_total = int(ct["upstream_library_total"])
    ct_lib_elig = int(ct["upstream_library_compcert_eligible"])
    ct_cert_all = int(ct["certified_all_tus"])
    ct_cert_lib = int(ct["certified_upstream_library_tus"])
    ct_rej = int(ct["rejected"])
    ct_errs = int(ct["errors"])
    ct_touts = int(ct["timeouts"])
    assert ct_total == 147
    assert ct_errs == 0
    assert ct_cert_all + ct_rej + ct_errs + ct_touts == ct_total
    assert 0 <= ct_cert_lib <= ct_cert_all <= ct_elig <= ct_total
    assert 0 <= ct_lib_elig <= ct_lib_total <= ct_total
    assert len(ct["certified_tus"]) == ct_cert_all
    assert float(ct["certified_rate_pct_of_all_tus"]) == round(100.0 * ct_cert_all / ct_total, 1)
    assert float(ct["certified_rate_pct_of_compcert_eligible"]) == round(100.0 * ct_cert_all / ct_elig, 1)
    assert float(ct["certified_rate_pct_of_upstream_library_eligible"]) == round(100.0 * ct_cert_lib / ct_lib_elig, 1)
    assert sum(int(v) for v in ct["rejection_reasons"].values()) == ct_rej + ct_errs + ct_touts

    # README parity with certc_corpus_rate.json
    readme = README_PATH.read_text(encoding="utf-8")
    assert "certc_corpus_rate.json" in readme
    assert "measure_corpus_rate.py" in readme
    assert f"| {ptests['total_files']} | {ptests['certified']} | {ptests['rejected']} |" in readme
    assert f"| {ptests['certification_rate_pct']}% |" in readme
    assert f"{ptests['preprocess_clean_rate_pct']}%" in readme
    assert f"| {rw['total_files']} | {rw['certified']} | {rw['rejected']} |" in readme
    assert f"| {rw['certification_rate_pct']}% |" in readme
    assert f"| **{report['total_files']}** | **{report['certified']}** | **{report['rejected']}** |" in readme
    assert f"`{cs_cert}/{cs_total}`" in readme
    assert f"`{ct_cert_all}/{ct_elig}`" in readme
    assert f"`{ct_cert_lib}/{ct_lib_elig}`" in readme


def test_wp_adversarial_fixtures_and_registration() -> None:
    adv_dir = SHOWCASE_DIR / "adversarial"
    for fname in ("ub_07_wp_unsound_postcondition.c", "ub_08_wp_tampered_mlw_axiom.c"):
        fpath = adv_dir / fname
        assert fpath.is_file(), f"Missing WP adversarial fixture: {fname}"
        raw = fpath.read_bytes()
        assert len(raw) > 0
        assert b"\r\n" not in raw

    showcase_mod = _load_py_module("run_showcase_wp_mod", SHOWCASE_DIR / "run_showcase.py")
    case_map = {str(c["id"]): c for c in showcase_mod.ADVERSARIAL_CASES}
    for cid in ("ub_07_wp_unsound_postcondition", "ub_08_wp_tampered_mlw_axiom"):
        assert cid in case_map
        entry = case_map[cid]
        assert entry["category"] == "ub_gate"
        assert entry["expected_gate"] == "ub_and_spec_gate"
        assert entry["wp"] is True
    assert case_map["ub_08_wp_tampered_mlw_axiom"]["mode"] == "tampered_mlw_dir"


def test_locate_wp_proofcheck_root(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch) -> None:
    fc_mod = _load_py_module("fc_certc_locate_mod", FC_CERTC_DIR / "fc_certc.py")
    fake_script_dir = tmp_path / "repo" / "cil-clight-bridge" / "fc_certc"
    fake_script_dir.mkdir(parents=True)

    valid_root = tmp_path / "custom_wp"
    (valid_root / "mlw_sync" / "canonical_mlw").mkdir(parents=True)
    (valid_root / "mlw_sync" / "mlw_manifest.json").write_text("{}", encoding="utf-8")
    (valid_root / "rocq").mkdir(parents=True)

    invalid_root = tmp_path / "bad_wp"
    invalid_root.mkdir(parents=True)

    # Explicit CLI arg succeeds when valid and fails closed when invalid
    assert fc_mod.locate_wp_proofcheck_root(valid_root, fake_script_dir) == valid_root.resolve()
    assert fc_mod.locate_wp_proofcheck_root(invalid_root, fake_script_dir) is None

    # Environment variable lookup when CLI arg is None
    monkeypatch.setenv("WP_WHY3_PROOFCHECK_ROOT", str(valid_root))
    assert fc_mod.locate_wp_proofcheck_root(None, fake_script_dir) == valid_root.resolve()

    # Sibling wp-why3-proofcheck fallback inside real checkout
    monkeypatch.delenv("WP_WHY3_PROOFCHECK_ROOT", raising=False)
    real_root = fc_mod.locate_wp_proofcheck_root(None, FC_CERTC_DIR)
    assert real_root is not None
    assert (real_root / "mlw_sync" / "canonical_mlw").is_dir()


def test_evaluate_ub_and_spec_gate_wp_proofcheck_fail_closed() -> None:
    fc_mod = _load_py_module("fc_certc_gate_mod", FC_CERTC_DIR / "fc_certc.py")
    valid_props = [{"kind": "acsl_postcondition", "status": "valid", "user_loc": True}]

    # Missing wp_proofcheck_result fails closed when wp_enabled=True
    ok, summary = fc_mod.evaluate_ub_and_spec_gate(valid_props, wp_enabled=True, wp_proofcheck_result=None)
    assert ok is False
    assert summary["gate_passed"] is False
    assert summary["wp_proofcheck_ok"] is False

    # Failed MLW preflight fails closed
    ok, summary = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={"ok": False, "mlw_preflight_passed": False, "uncertified_vcs": 0},
    )
    assert ok is False
    assert summary["gate_passed"] is False

    # Uncertified VC fails closed (even if ok were erroneously True)
    ok, summary = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={"ok": False, "mlw_preflight_passed": True, "uncertified_vcs": 1},
    )
    assert ok is False
    ok_sneaky, _ = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={"ok": True, "mlw_preflight_passed": True, "uncertified_vcs": 1},
    )
    assert ok_sneaky is False

    # Ethos rejection fails closed
    ok, summary = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={
            "ok": False,
            "mlw_preflight_passed": True,
            "uncertified_vcs": 1,
            "ethos_checked": 1,
            "ethos_passed": 0,
            "ethos_rejected": 1,
        },
    )
    assert ok is False
    assert summary["gate_passed"] is False

    # Admitted / unexpected axioms / trust steps fail closed even if ok flag were forced True
    for bad_field in ("admitted_count", "unexpected_axioms_count", "trust_step_count"):
        ok_ax, _ = fc_mod.evaluate_ub_and_spec_gate(
            valid_props,
            wp_enabled=True,
            wp_proofcheck_result={"ok": True, "mlw_preflight_passed": True, bad_field: 1},
        )
        assert ok_ax is False

    # Disallowed unsound_diagnostics fail closed even if ok=True; Missing RTE guards alone is allowed
    ok_rte_only, _ = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={
            "ok": True,
            "mlw_preflight_passed": True,
            "uncertified_vcs": 0,
            "ethos_rejected": 0,
            "trust_step_count": 0,
            "admitted_count": 0,
            "unexpected_axioms_count": 0,
            "unsound_diagnostics": ["[wp] Warning: Missing RTE guards"],
        },
    )
    assert ok_rte_only is True

    ok_unsound, _ = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={
            "ok": True,
            "mlw_preflight_passed": True,
            "uncertified_vcs": 0,
            "ethos_rejected": 0,
            "trust_step_count": 0,
            "admitted_count": 0,
            "unexpected_axioms_count": 0,
            "unsound_diagnostics": [
                "[wp] Warning: Missing RTE guards",
                "[wp] Warning: Memory model hypotheses for function 'foo'",
            ],
        },
    )
    assert ok_unsound is False

    # Valid proofcheck passes when all properties are valid
    ok_pass, summary_pass = fc_mod.evaluate_ub_and_spec_gate(
        valid_props,
        wp_enabled=True,
        wp_proofcheck_result={
            "ok": True,
            "mlw_preflight_passed": True,
            "uncertified_vcs": 0,
            "ethos_rejected": 0,
            "admitted_count": 0,
            "unexpected_axioms_count": 0,
        },
    )
    assert ok_pass is True
    assert summary_pass["gate_passed"] is True
    assert summary_pass["wp_proofcheck_ok"] is True

    # Non-WP mode still ignores wp_proofcheck_result=None
    ok_non_wp, _ = fc_mod.evaluate_ub_and_spec_gate(valid_props, wp_enabled=False, wp_proofcheck_result=None)
    assert ok_non_wp is True


def _make_stub_wp_args(
    tmp_path: pathlib.Path,
    *,
    wp_proofcheck_root: pathlib.Path | None = None,
    wp_mlw_dir: pathlib.Path | None = None,
    framac_extra: list[str] | None = None,
) -> argparse.Namespace:
    return argparse.Namespace(
        framac_extra=list(framac_extra) if framac_extra is not None else [],
        slevel=64,
        eva_domains=None,
        use_heuristics=False,
        main_fn=None,
        wp=True,
        wp_proofcheck_root=wp_proofcheck_root,
        wp_mlw_dir=wp_mlw_dir,
        wp_timeout=15,
        timeout=60,
        cert=tmp_path / "cert.json",
        html=None,
    )


def test_run_framac_ub_gate_wp_extra_flag_override_fail_closed(tmp_path: pathlib.Path) -> None:
    fc_mod = _load_py_module("fc_certc_wp_flags_mod", FC_CERTC_DIR / "fc_certc.py")
    wp_root = BRIDGE_ROOT.parent / "wp-why3-proofcheck"
    for bad_extra in (
        ["-no-wp"],
        ["-wp-share", "/tmp/evil"],
        ["-wp-share=/tmp/evil"],
        ["-wp-qed"],
        ["-wp-out", "/tmp/out"],
        ["-wp-prover=none"],
        ["-wp-cache=update"],
    ):
        args = _make_stub_wp_args(tmp_path, wp_proofcheck_root=wp_root, framac_extra=bad_extra)
        cert: dict[str, Any] = {
            "status": "rejected",
            "failed_gate": None,
            "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
        }
        res, rc = fc_mod.run_framac_ub_gate(
            framac_bin="nonexistent-frama-c",
            machdep="gcc_x86_64",
            input_paths=[tmp_path / "dummy.c"],
            exporter_cmxs=tmp_path / "export.cmxs",
            cil_json_path=tmp_path / "cil.json",
            args=args,
            cwd=tmp_path,
            cert=cert,
            label="test",
        )
        assert res is None
        assert rc == 11
        wp_pc = cert["framac_verification"]["wp_proofcheck"]
        assert wp_pc["ok"] is False
        assert any("forbidden_wp_framac_extra" in e for e in wp_pc["errors"])


def test_run_wp_vc_proofcheck_requires_ethos_checked_and_zero_trust(tmp_path: pathlib.Path) -> None:
    fc_mod = _load_py_module("fc_certc_vc_agg_mod", FC_CERTC_DIR / "fc_certc.py")
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    smt_file = wp_out / "vc_CVC5.smt2"
    smt_file.write_text("(check-sat)\n", encoding="utf-8")

    def _fail_t1(*_a: Any, **_kw: Any) -> dict[str, Any]:
        return {"ok": False, "stage": "translation", "error": "unsupported"}

    # Case 1: vc_ethos_checked=False even when t2.ok=True MUST fail closed
    def _t2_unchecked(
        *_a: Any,
        require_ethos: bool = True,
        allow_incomplete: bool = False,
        allow_z3_fallback: bool = False,
    ) -> dict[str, Any]:
        _ = (require_ethos, allow_incomplete, allow_z3_fallback)
        return {
            "ok": True,
            "cvc5_alf": {
                "ok": True,
                "ethos_checked": False,
                "ethos_passed": False,
                "ethos_rejected": False,
                "trust_steps": 0,
            },
        }

    agg_unchk = fc_mod._run_wp_vc_proofcheck(
        smt_files=[smt_file],
        wp_out_dir=wp_out,
        vc_work_dir=tmp_path,
        int_mem_vo=tmp_path,
        float_math_vo=tmp_path,
        wp_timeout=10,
        api={"certify_tier1_rocq": _fail_t1, "certify_tier2_smt": _t2_unchecked},
    )
    assert agg_unchk["tier2_ethos_certified"] == 0
    assert agg_unchk["uncertified_vcs"] == 1

    # Case 2: trust_step_count > 0 even when ethos_passed=True MUST fail closed
    def _t2_trust(
        *_a: Any,
        require_ethos: bool = True,
        allow_incomplete: bool = False,
        allow_z3_fallback: bool = False,
    ) -> dict[str, Any]:
        _ = (require_ethos, allow_incomplete, allow_z3_fallback)
        return {
            "ok": True,
            "cvc5_alf": {
                "ok": True,
                "ethos_checked": True,
                "ethos_passed": True,
                "ethos_rejected": False,
                "trust_steps": 2,
            },
        }

    agg_trust = fc_mod._run_wp_vc_proofcheck(
        smt_files=[smt_file],
        wp_out_dir=wp_out,
        vc_work_dir=tmp_path,
        int_mem_vo=tmp_path,
        float_math_vo=tmp_path,
        wp_timeout=10,
        api={"certify_tier1_rocq": _fail_t1, "certify_tier2_smt": _t2_trust},
    )
    assert agg_trust["tier2_ethos_certified"] == 0
    assert agg_trust["uncertified_vcs"] == 1
    assert agg_trust["trust_step_count"] == 2


def test_run_framac_ub_gate_wp_unavailable_fail_closed(tmp_path: pathlib.Path) -> None:
    fc_mod = _load_py_module("fc_certc_unavail_mod", FC_CERTC_DIR / "fc_certc.py")
    bad_root = tmp_path / "missing_wp_root"
    bad_root.mkdir()
    args = _make_stub_wp_args(tmp_path, wp_proofcheck_root=bad_root)
    cert: dict[str, Any] = {
        "status": "rejected",
        "failed_gate": None,
        "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
    }

    res, rc = fc_mod.run_framac_ub_gate(
        framac_bin="nonexistent-frama-c",
        machdep="gcc_x86_64",
        input_paths=[tmp_path / "dummy.c"],
        exporter_cmxs=tmp_path / "export.cmxs",
        cil_json_path=tmp_path / "cil.json",
        args=args,
        cwd=tmp_path,
        cert=cert,
        label="test",
    )
    assert res is None
    assert rc == 11
    assert cert["failed_gate"] == "ub_and_spec_gate"
    wp_pc = cert["framac_verification"]["wp_proofcheck"]
    assert wp_pc["ok"] is False
    assert wp_pc["errors"] == ["wp_proofcheck_unavailable"]
    assert cert["framac_verification"]["ub_and_spec_gate"]["gate_passed"] is False


def test_run_framac_ub_gate_wp_tampered_mlw_fail_closed(tmp_path: pathlib.Path) -> None:
    fc_mod = _load_py_module("fc_certc_tamper_mod", FC_CERTC_DIR / "fc_certc.py")
    wp_root = BRIDGE_ROOT.parent / "wp-why3-proofcheck"
    assert (wp_root / "mlw_sync" / "canonical_mlw").is_dir()

    tampered_mlw = tmp_path / "tampered_mlw"
    shutil.copytree(wp_root / "mlw_sync" / "canonical_mlw", tampered_mlw)
    cint_path = tampered_mlw / "cint.mlw"
    cint_orig = cint_path.read_text(encoding="utf-8")
    cint_tampered = cint_orig.replace("end\n", "  axiom injected_unsound : false\nend\n", 1)
    assert cint_tampered != cint_orig
    cint_path.write_text(cint_tampered, encoding="utf-8", newline="\n")

    args = _make_stub_wp_args(tmp_path, wp_proofcheck_root=wp_root, wp_mlw_dir=tampered_mlw)
    cert: dict[str, Any] = {
        "status": "rejected",
        "failed_gate": None,
        "framac_verification": {"wp_enabled": True, "ub_and_spec_gate": {"gate_passed": False}},
    }

    res, rc = fc_mod.run_framac_ub_gate(
        framac_bin="nonexistent-frama-c",
        machdep="gcc_x86_64",
        input_paths=[tmp_path / "dummy.c"],
        exporter_cmxs=tmp_path / "export.cmxs",
        cil_json_path=tmp_path / "cil.json",
        args=args,
        cwd=tmp_path,
        cert=cert,
        label="test",
    )
    assert res is None
    assert rc == 11
    assert cert["failed_gate"] == "ub_and_spec_gate"
    wp_pc = cert["framac_verification"]["wp_proofcheck"]
    assert wp_pc["ok"] is False
    assert wp_pc["mlw_preflight_passed"] is False
    assert cert["framac_verification"]["ub_and_spec_gate"]["gate_passed"] is False


def test_render_html_certificate_wp_proofcheck() -> None:
    fc_mod = _load_py_module("fc_certc_html_mod", FC_CERTC_DIR / "fc_certc.py")
    cert = {
        "schema_version": "2.0",
        "fc_certc_version": "3.0",
        "status": "certified",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "source": {"path": "ring_buffer.c", "sha256": "a" * 64, "preprocessed_sha256": "b" * 64, "tu_count": 1},
        "framac_verification": {
            "tool": "frama-c-verified",
            "version": "35.0~~dev",
            "wp_enabled": True,
            "ub_and_spec_gate": {
                "gate_passed": True,
                "alarms_valid": 0,
                "alarms_total": 0,
                "acsl_valid": 1,
                "acsl_total": 1,
            },
            "wp_proofcheck": {
                "enabled": True,
                "ok": True,
                "mlw_preflight_passed": True,
                "wp_goals_total": 5,
                "wp_trivial_qed_goals": 2,
                "non_trivial_expected": 3,
                "vcs_emitted": 3,
                "tier1_rocq_certified": 2,
                "tier2_ethos_certified": 1,
                "uncertified_vcs": 0,
                "ethos_checked": 1,
                "ethos_passed": 1,
                "ethos_rejected": 0,
                "trust_step_count": 0,
                "admitted_count": 0,
                "unexpected_axioms_count": 0,
                "errors": [],
            },
        },
        "rocq_bridge_core": {"module": "CilClightBridge_core", "key_theorems": []},
        "bridge_validation": {"status": "ok", "functions": [], "certified_eva_results": []},
        "compcert_compilation": {"compiled": True, "binary_sha256": "c" * 64, "flags": ["-O2"]},
    }
    html_out = fc_mod.render_html_certificate(cert)
    assert "fc-certc v2 Full-Stack C99 Assurance Certificate" in html_out
    assert "WP Proofcheck (mlw_sync + Rocq 9.2 + Ethos CPC)" in html_out
    assert "http://" not in html_out and "https://" not in html_out


def test_repo_hygiene_lf_no_emoji_no_caches() -> None:
    for path in BRIDGE_ROOT.rglob("*"):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        assert not path.name.endswith(
            (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".glob", ".aux", ".cmx", ".cmi", ".cmxs", ".exe")
        ), f"Build or cache artifact found in tree: {path}"
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending found in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"Emoji character found in {path}"
