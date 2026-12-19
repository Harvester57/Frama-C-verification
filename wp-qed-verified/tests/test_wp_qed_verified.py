"""Host QA suite and optional offline Docker integration replay for wp-qed-verified/."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import uuid
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_WP_QED_VERIFIED.md"
EXTRACTED_MODULES: tuple[str, ...] = ("wp_qed_core_rocq", "wp_qed_diff_rocq")
EXTRACTED_ML = ROCQ_DIR / "extracted" / "wp_qed_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "wp_qed_core_rocq.mli"
DIFF_ML = ROCQ_DIR / "extracted" / "wp_qed_diff_rocq.ml"
DIFF_MLI = ROCQ_DIR / "extracted" / "wp_qed_diff_rocq.mli"

V_FILES: tuple[str, ...] = (
    "QedCore.v",
    "WpArith.v",
    "WpBitwise.v",
    "WpFloat.v",
    "WpMemory.v",
    "WpQedApi.v",
    "WpQedCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")
FRAMA_C_HELPER_ROOTS: tuple[str, ...] = (
    "WpBitwise.sign_gt_zero",
    "WpBitwise.sign_lt_zero",
    "WpMemory.ptr_modulus",
)
FRAMA_C_API_ROOTS: tuple[str, ...] = (
    "api_qed_consequence",
    "api_qed_eq_acst_aset",
    "api_qed_subst_arr",
    "api_cmath_pow_simp",
    "api_cmath_pow_simp_q",
    "api_smp_cmp_with_lsl",
    "api_smp_bitk_lsr",
    "api_smp_bitk_lsl",
    "api_smp_bitk_power2",
    "api_smp_eq_with_lsl_cst",
    "api_smp_shift_lsl",
    "api_smp_shift_lsr",
    "api_smp_cmp_with_lsl_dispatch",
    "api_smp_bitk_dispatch",
    "api_f32_is_neg_zero",
    "api_f32_round_of_real",
    "api_f32_to_bool",
    "api_valid_obj",
    "api_addr_of_int_trunc",
    "api_int_of_addr_trunc",
    "api_chunk_rank",
    "api_layout_fits_typed",
    "api_memvar_range_check_2d",
    "api_memvar_loc_lt",
    "api_memvar_loc_compare",
    "api_memvar_cref_init",
    "api_memvar_valid_base",
    "api_typed_cast_sound",
)
BRIDGE_FILE = "WpQedCompCertBridge.v"
SHIM_FILES: tuple[str, ...] = (
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
)
REQUIRED_FILES: tuple[str, ...] = (
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/float_shim.ml",
    "rocq/float_shim_stubs.c",
    "rocq/extracted/wp_qed_core_rocq.ml",
    "rocq/extracted/wp_qed_core_rocq.mli",
    "rocq/extracted/wp_qed_diff_rocq.ml",
    "rocq/extracted/wp_qed_diff_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_snippets.py",
    "diff/diff_probe_upstream.ml",
    "diff/diff_probe_extracted.ml",
    "diff/c99_wp_qed_oracle.c",
    "diff/diff_report.json",
    "tests/test_wp_qed_verified.py",
)

# All 26 live-reproduced defects tracked as GitHub issues (#154..#179).
LIVE_DEFECT_ISSUES: dict[str, int] = {
    "bug_qed_acst_aset_eq": 154,
    "bug_qed_consequence_or_imply": 155,
    "bug_qed_acst_subst_alpha": 156,
    "bug_cmath_pow_nonpos": 157,
    "bug_cint_lsl_cmp_nonzero": 158,
    "bug_cint_bittest_neg_k": 159,
    "bug_cint_lsl_cst_unconstrained_shift": 160,
    "bug_cint_shift_overflow_crash": 161,
    "bug_cfloat_neg_zero_fold": 162,
    "bug_cfloat_round_of_real_uncond": 163,
    "bug_cfloat_mlw_conv_overflow_inconsistent": 164,
    "bug_cfloat_mlw_sign_nan_false": 165,
    "bug_cfloat_mlw_round_rtz_overflow": 166,
    "bug_cfloat_bool_if_why3_error": 167,
    "bug_memloader_2d_index_reversal": 168,
    "bug_memloader_oob_vs_framed": 169,
    "bug_memtyped_chunk_rank_u128_f32": 170,
    "bug_memaddr_range_drop_offset": 171,
    "bug_memvar_2d_range_check": 172,
    "bug_memvar_loc_compare_lt": 173,
    "bug_memvar_cref_always_initialized": 174,
    "bug_memtyped_obj_drops_len": 175,
    "bug_memvar_const_local_valid": 176,
    "bug_memtyped_layout_fits_padding_ptr": 177,
    "bug_memtyped_cast_type_pun": 178,
    "bug_memaddr_int_of_addr_trunc": 179,
}

# 8 additional model-level refutation pairs proved in NegativeWitnesses.v
# (audited in source, not triggered at Frama-C 34.0~beta CLI).
MODEL_ONLY_WITNESS_STEMS: tuple[str, ...] = (
    "cint_bool_downcast",
    "tac_bitrange_land_leq",
    "cfloat_double_rounding",
    "membytes_float_codec_false",
    "memvar_included_none_empty",
    "memvar_loc_compare_nullable",
    "refusage_byaddr_escape",
    "cstring_signed_char_false",
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ROCQ_IMAGE = os.environ.get("WP_QED_ROCQ_IMAGE", "wp-qed-rocq:local")


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorems(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemmas(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _rocq_report() -> dict[str, Any]:
    return _load_json(ROCQ_DIR / "rocq_report.json")


def _diff_report() -> dict[str, Any]:
    return _load_json(DIFF_DIR / "diff_report.json")


def test_required_files_and_plan_exist() -> None:
    for rel in REQUIRED_FILES:
        assert (PROTO_ROOT / rel).is_file(), f"missing {rel}"
    for v in V_FILES:
        assert (ROCQ_DIR / v).is_file(), f"missing rocq/{v}"
    on_disk_v = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk_v == sorted(V_FILES), f"unexpected .v files: {on_disk_v}"
    assert PLAN_DOC.is_file(), f"missing {PLAN_DOC}"


def test_rocq_source_hygiene_and_no_caches() -> None:
    for v in V_FILES:
        raw = (ROCQ_DIR / v).read_bytes()
        assert b"\r" not in raw, f"CR line ending in {v}"
        assert b"\t" not in raw, f"TAB character in {v}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {v}"
        lines = raw.decode("utf-8").splitlines()
        assert len(lines) <= 1500, f"{v} exceeds 1,500 LoC ({len(lines)})"
        text = _strip_rocq_comments("\n".join(lines))
        forbidden = re.findall(
            r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
            r"Hypothesis|Hypotheses|Context|Abort)\b",
            text,
        )
        assert not forbidden, f"forbidden declarations in {v}: {forbidden}"

    caches = (
        list(PROTO_ROOT.rglob("*.lia.cache"))
        + list(PROTO_ROOT.rglob("*.nia.cache"))
        + list(PROTO_ROOT.rglob("*.nra.cache"))
    )
    assert not caches, f"solver caches found: {caches}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        mine = (ROCQ_DIR / shim).read_bytes()
        ref = (fval_rocq / shim).read_bytes()
        assert mine == ref, f"{shim} must be byte-identical to fval-verified/rocq/{shim}"

    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "LABEL " in df_mine and "LABEL " in df_ref
    assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], (
        "Dockerfile.rocq RUN layers before LABEL must match model-verified/docker/Dockerfile.rocq"
    )


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name WpQedVerified)" in dune_text
    assert "Stdlib" in dune_text
    assert "Flocq" in dune_text
    assert "compcert" in dune_text


def test_extracted_ocaml_hygiene_and_exports() -> None:
    for mod in EXTRACTED_MODULES:
        ml_bytes = (ROCQ_DIR / "extracted" / f"{mod}.ml").read_bytes()
        mli_bytes = (ROCQ_DIR / "extracted" / f"{mod}.mli").read_bytes()
        assert b"\r" not in ml_bytes, f"CR in extracted {mod}.ml"
        assert b"\r" not in mli_bytes, f"CR in extracted {mod}.mli"
        assert all(b < 128 for b in ml_bytes), f"non-ASCII in extracted {mod}.ml"
        assert all(b < 128 for b in mli_bytes), f"non-ASCII in extracted {mod}.mli"

        ml = ml_bytes.decode("utf-8")
        mli = mli_bytes.decode("utf-8")
        for text, label in ((ml, f"{mod}.ml"), (mli, f"{mod}.mli")):
            assert "Obj.magic" not in text, f"Obj.magic found in extracted {label}"
            assert "Rdefinitions" not in text, f"Rdefinitions found in extracted {label}"
            assert "Classical" not in text, f"Classical found in extracted {label}"
        assert "assert false" not in ml, f"assert false found in extracted {mod}.ml"
        assert "==" not in ml, f"physical equality (==) found in extracted {mod}.ml"
        assert not re.search(r"\bref\b|:=|\bmutable\b", ml), f"mutable state found in extracted {mod}.ml"

    # Full 152 api_* surface in ExtractDiff.v / wp_qed_diff_rocq.mli
    diff_mli = DIFF_MLI.read_text(encoding="utf-8")
    api_defs = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", _rocq_source("WpQedApi.v"), re.M)
    diff_mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", diff_mli, re.M)
    assert set(api_defs) == set(diff_mli_vals)
    assert len(diff_mli_vals) == 152
    upstream_ops = [op for op in diff_mli_vals if op.endswith("_upstream")]
    verified_ops = [op for op in diff_mli_vals if not op.endswith("_upstream")]
    assert len(verified_ops) == 115
    assert len(upstream_ops) == 37

    # Frama-C-facing surface in Extract.v / wp_qed_core_rocq.mli (28 api_* + 3 helpers, 0 _upstream)
    core_mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    core_api_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", core_mli, re.M)
    assert set(core_api_vals) == set(FRAMA_C_API_ROOTS)
    assert not any(op.endswith("_upstream") for op in core_api_vals)
    for helper in FRAMA_C_HELPER_ROOTS:
        hname = helper.split(".")[-1]
        assert re.search(rf"^val\s+{re.escape(hname)}\s*:", core_mli, re.M), f"missing {hname} in core mli"
        assert re.search(rf"^val\s+{re.escape(hname)}\s*:", diff_mli, re.M), f"missing {hname} in diff mli"


def test_rocq_report_gates_counts_and_hashes() -> None:
    rep = _rocq_report()
    assert rep["track"] == "B"
    assert rep["tool"] == "rocq"
    assert rep["status"] == "passed"
    assert rep["gates_passed"] == 6
    assert len(rep["gates"]) == 6
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["zero_compcert_parameters_core"] is True
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["zero_rdefinitions_extracted"] is True
    assert rep["zero_classical_extracted"] is True
    assert rep["shim_identical_to_fval"] is True
    assert rep["extraction_identical_to_committed"] is True
    assert rep["ocaml_compile_ok"] is True
    assert rep["signature_check_ok"] is True
    assert rep["smoke_test_ok"] is True

    # Statement counts must match actual Rocq sources and audited report.
    total_thms = sum(len(_theorems(v)) for v in V_FILES if v not in EXTRACTION_V_FILES)
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v not in EXTRACTION_V_FILES)
    assert total_thms == 357
    assert total_lems == 104
    assert rep["theorem_count"] == 357
    assert rep["lemma_count"] == 104
    assert rep["total_proved_statements"] == 461
    assert rep["assumptions_checked"] == 357
    assert rep["unexpected_axioms"] == []
    assert (
        rep["closed_under_global_context_count"]
        + rep["stdlib_reals_only_count"]
        + rep["stdlib_reals_and_compcert_count"]
        == 357
    )

    # Exported op counts and Extract.v / ExtractDiff.v split parity.
    assert rep["exported_operations_count"] == 152
    assert rep["verified_operations_count"] == 115
    assert rep["upstream_operations_count"] == 37
    assert rep["frama_c_facing_operations"] == len(FRAMA_C_HELPER_ROOTS) + len(FRAMA_C_API_ROOTS) == 31
    assert rep["diff_harness_operations"] == len(FRAMA_C_HELPER_ROOTS) + 152 == 155
    assert rep["extraction_directives_identical"] is True
    assert rep["extraction_directive_count"] == 112

    # SHA-256 parity with committed extracted files and shims.
    assert rep["extracted_sha256"]["extracted/wp_qed_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/wp_qed_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    assert rep["extracted_sha256"]["extracted/wp_qed_diff_rocq.ml"] == _sha256(DIFF_ML)
    assert rep["extracted_sha256"]["extracted/wp_qed_diff_rocq.mli"] == _sha256(DIFF_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)

    # CompCert bridge and negative witness counts.
    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE))
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True
    assert rep["negative_witness_count"] == len(LIVE_DEFECT_ISSUES) + len(MODEL_ONLY_WITNESS_STEMS)


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["domain"] == "wp-qed-verified"
    assert diff["status"] == "passed"
    assert diff["passed"] is True

    # Part A: 4-way C99 oracle + ASan/UBSan.
    part_a = diff["part_a_c99_oracle"]
    assert part_a["passed"] is True
    assert part_a["four_way_byte_identical"] is True
    assert part_a["asan_ubsan_clean"] is True
    assert part_a["facts_count"] == 18
    assert all(part_a["facts"].values())
    assert part_a["parameterized_records"] == 501
    assert part_a["oracle_lines"] == 519

    # Part B: 24/24 live CLI defects + 24/24 sound controls.
    part_b = diff["part_b_live_defects"]
    assert part_b["passed"] is True
    assert part_b["defects_tested"] == 24
    assert part_b["defects_reproduced"] == 24
    assert part_b["controls_tested"] == 24
    assert part_b["controls_passed"] == 24
    for entry in part_b["live_defects"]:
        assert entry["reproduced"] is True, f"Part B defect not reproduced: {entry['id']}"
        assert entry["control"]["passed"] is True, f"Part B control failed: {entry['id']}"
        assert (DIFF_DIR / "live" / entry["reproducer"]["file"]).is_file()
        assert (DIFF_DIR / "live" / entry["control"]["file"]).is_file()

    # Part C: 44/44 seeded C99 + ACSL programs.
    part_c = diff["part_c_seeded_snippets"]
    assert part_c["passed"] is True
    assert part_c["total_programs"] == 44
    assert part_c["native_passed"] == 44
    assert part_c["wp_proved_all"] == 44
    assert part_c["crashes"] == 0
    assert part_c["failed_programs"] == []

    # Part D: 10/10 live OCaml API defects + 1,290/1,290 random checks.
    part_d = diff["part_d_upstream_ocaml_api"]
    assert part_d["passed"] is True
    assert part_d["api_defects_tested"] == 10
    assert part_d["api_defects_reproduced"] == 10
    for api_entry in part_d["api_defects"]:
        assert api_entry["reproduced"] is True, f"Part D defect not reproduced: {api_entry['id']}"
    assert part_d["direct_comparisons"] == 1290
    assert part_d["direct_mismatches"] == []

    # Part E: 152/152 exported ops, 13,876 checks, 8/8 mutants caught.
    part_e = diff["part_e_extracted_replay"]
    assert part_e["passed"] is True
    assert part_e["verified_ops_covered"] == 115
    assert part_e["upstream_ops_covered"] == 37
    assert part_e["total_ops_covered"] == 152
    assert part_e["total_checks"] == 13876
    assert part_e["oracle_failures"] == 0
    assert part_e["mutants_total"] == 8
    assert part_e["mutants_caught"] == 8
    assert part_e["failures"] == []


def test_markdown_hygiene_and_link_resolution() -> None:
    md_files = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)
    for md in md_files:
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {md}"
        txt = raw.decode("utf-8")
        assert not EMOJI_RE.search(txt), f"emoji found in {md}"
        for target in re.findall(r"\]\(([^)]+)\)", txt):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"
            rel_path = target.split("#", 1)[0]
            resolved = (md.parent / rel_path).resolve()
            assert resolved.exists(), f"broken markdown link {target!r} in {md} -> {resolved}"

    # Verify all 26 live GitHub issues are documented in README.md.
    readme_txt = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    for defect_id, issue_num in LIVE_DEFECT_ISSUES.items():
        assert f"issues/{issue_num}" in readme_txt, f"missing issue #{issue_num} in README.md"
        assert defect_id in readme_txt, f"missing {defect_id} in README.md"


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None

    # 1. Offline Rocq 6-gate verify.sh (stage fval-verified/rocq for shim parity).
    stage_rocq = tmp_path / "rocq_stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage_rocq / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage_rocq / "wp-qed-verified" / "rocq")
    shutil.copytree(DIFF_DIR, stage_rocq / "wp-qed-verified" / "diff")
    cid = f"wpqed-test-rocq-{uuid.uuid4().hex[:8]}"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                cid,
                ROCQ_IMAGE,
                "bash",
                "-c",
                "cp -r /tmp/src /tmp/work && cd /tmp/work/wp-qed-verified/rocq && bash ./verify.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{stage_rocq}/.", f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
        assert res.returncode == 0, res.stderr[-1000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)

    # 2. Offline 5-part differential suite inside framac-analysis:latest.
    stage_diff = tmp_path / "diff_stage" / "wp-qed-verified"
    shutil.copytree(DIFF_DIR, stage_diff / "diff")
    shutil.copytree(ROCQ_DIR, stage_diff / "rocq")
    cid2 = f"wpqed-test-diff-{uuid.uuid4().hex[:8]}"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                cid2,
                FRAMAC_IMAGE,
                "bash",
                "-c",
                "cp -r /tmp/src /tmp/work && cd /tmp/work/wp-qed-verified/diff && bash ./run_diff.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{tmp_path / 'diff_stage'}/.", f"{cid2}:/tmp/src"], check=True)
        res2 = subprocess.run(["docker", "start", "-a", cid2], check=False, capture_output=True, text=True)
        assert res2.returncode == 0, res2.stderr[-1000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid2], check=False, capture_output=True)
