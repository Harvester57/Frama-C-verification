"""Host unit tests and Docker integration tests for model-verified/."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_MODEL_VERIFIED.md"

MODEL_V_FILES: tuple[str, ...] = (
    "ModelTypes.v",
    "MemoryZone.v",
    "LocationsSpec.v",
    "LocationsExt.v",
    "LmapBitwise.v",
    "LmapModel.v",
    "LmapParam.v",
    "LmapBitwiseExt.v",
    "ModelApi.v",
    "ModelCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

SIBLING_DOMAINS: tuple[str, ...] = ("ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified")

REQUIRED_MODEL_OPS: tuple[str, ...] = (
    # 23 Memory_zone / Locations.Zone ops
    "api_bs_union",
    "api_bs_inter",
    "api_bs_included",
    "api_bs_intersects",
    "api_z_bottom",
    "api_z_top",
    "api_z_is_bottom",
    "api_z_is_top",
    "api_z_inject",
    "api_z_add",
    "api_z_find",
    "api_z_mem_base",
    "api_z_get_bases",
    "api_z_of_bases",
    "api_z_is_included",
    "api_z_join",
    "api_z_narrow",
    "api_z_diff",
    "api_z_intersects",
    "api_valid_itvs",
    "api_z_valid_intersects",
    "api_z_filter_base",
    "api_z_link",
    # 29 Addresses.Bits / Locations ops
    "api_ab_bottom",
    "api_ab_top",
    "api_ab_inject",
    "api_ab_add",
    "api_ab_filter_base",
    "api_ab_cardinal_zero_or_one",
    "api_ab_map_ival",
    "api_ab_of_bytes",
    "api_ab_to_bytes",
    "api_ab_to_bytes_under",
    "api_ab_intersects",
    "api_offset_for_validity",
    "api_valid_offset",
    "api_offset_is_in_validity",
    "api_is_valid_offset",
    "api_loc_bottom",
    "api_loc_top",
    "api_loc_make",
    "api_loc_addr_bytes",
    "api_loc_is_valid",
    "api_loc_valid_part",
    "api_loc_cardinal_zero_or_one",
    "api_loc_valid_cardinal_zero_or_one",
    "api_loc_filter_base",
    "api_loc_overlaps",
    "api_loc_enumerate_bits",
    "api_loc_enumerate_bits_under",
    "api_loc_enumerate_valid_bits",
    "api_loc_enumerate_valid_bits_under",
    # 35 Lmap_bitwise ops (polymorphic in the lattice, plus the boolean instance)
    "api_bo_create",
    "api_bo_get",
    "api_bo_map",
    "api_bo_add",
    "api_bo_find_itv",
    "api_bo_join_all",
    "api_bo_find_iset",
    "api_bo_add_iset",
    "api_bo_join",
    "api_bo_is_included",
    "api_bo_is_default",
    "api_bo_canon",
    "api_lmb_bottom",
    "api_lmb_top",
    "api_lmb_empty",
    "api_lmb_is_bottom",
    "api_lmb_is_empty",
    "api_lmb_default_bo",
    "api_lmb_find_bo",
    "api_lmb_get",
    "api_zone_memb",
    "api_lmb_add_binding",
    "api_lmb_find",
    "api_lmb_join",
    "api_lmb_is_included",
    "api_lmb_add_base",
    "api_lmb_remove_base",
    "api_lmb_filter_base",
    "api_lmb_map",
    "api_loc_memb",
    "api_loc_zone",
    "api_loc_is_single",
    "api_lmb_loc_exact",
    "api_lmb_add_binding_loc",
    "api_bool_lat_ops",
    # 29 Lmap / Cvalue.Model ops
    "api_model_plevel",
    "api_vou_make_initialized",
    "api_m_bottom",
    "api_m_top",
    "api_m_empty",
    "api_m_is_reachable",
    "api_m_is_top",
    "api_m_is_empty",
    "api_m_find_base",
    "api_m_find_base_or_default",
    "api_m_join",
    "api_m_widen",
    "api_m_is_included",
    "api_m_narrow",
    "api_m_merge",
    "api_m_add_base",
    "api_m_add_base_value",
    "api_m_remove_base",
    "api_m_filter_base",
    "api_m_remove_variables",
    "api_m_replace_base",
    "api_m_find_indeterminate",
    "api_m_find",
    "api_m_add_indeterminate_binding",
    "api_m_add_binding",
    "api_m_reduce_indeterminate_binding",
    "api_m_reduce_previous_binding",
    "api_m_copy_offsetmap",
    "api_m_paste_offsetmap",
)

WAVE2_MODEL_OPS: tuple[str, ...] = (
    # 12 LocationsExt ops (IExtSet + dynamic plevel)
    "api_addr_to_ext",
    "api_loc_to_ext",
    "api_loc_is_valid_ext",
    "api_loc_valid_part_ext",
    "api_loc_cardinal_zero_or_one_ext",
    "api_loc_valid_cardinal_zero_or_one_ext",
    "api_loc_filter_base_ext",
    "api_loc_overlaps_ext",
    "api_loc_enumerate_bits_ext",
    "api_loc_enumerate_bits_under_ext",
    "api_loc_enumerate_valid_bits_ext",
    "api_loc_enumerate_valid_bits_under_ext",
    # 22 Parametric Lmap.Make_LOffset O(log N) combinators
    "api_lm_is_top",
    "api_lm_is_bottom",
    "api_lm_is_reachable",
    "api_lm_is_empty_map",
    "api_lm_join_top_bot",
    "api_lm_is_included_top_bot",
    "api_lm_narrow_top_bot",
    "api_lm_widen_top_bot",
    "api_lm_merge_top_bot",
    "api_lm_find_base_or_default",
    "api_lm_decide_join_base",
    "api_lm_decide_is_included_base",
    "api_lm_decide_narrow_base",
    "api_lm_decide_widen_base",
    "api_lm_add_base_step",
    "api_lm_remove_base_step",
    "api_lm_filter_base_step",
    "api_lm_find_step",
    "api_lm_copy_offsetmap_step",
    "api_lm_add_binding_step",
    "api_lm_paste_offsetmap_step",
    "api_lm_finalize_binding",
    # 16 Lmap_bitwise O(log N) combinators & Make_bitwise ops
    "api_bo_add_binding_ival",
    "api_bo_is_single_interval",
    "api_bo_single_interval_value",
    "api_bo_is_same_value",
    "api_lmb_join_base_step",
    "api_lmb_is_included_base_step",
    "api_lmb_add_binding_base_step",
    "api_lmb_find_base_step",
    "api_lmb_top_bot_is_bottom",
    "api_lmb_top_bot_is_empty",
    "api_lmb_top_bot_join",
    "api_lmb_top_bot_is_included",
    "api_lmb_top_bot_add_base",
    "api_lmb_top_bot_remove_base",
    "api_lmb_top_bot_filter_base",
    "api_lmb_top_bot_map",
)

ALL_MODEL_OPS: tuple[str, ...] = REQUIRED_MODEL_OPS + WAVE2_MODEL_OPS

CONFIRMED_BUG_IDS: tuple[str, ...] = (
    "bug_memory_zone_of_bases_extra_bit",
    "bug_lmap_add_binding_exact_multibase",
    "bug_locations_overlaps_partial_prefix",
    "bug_lmap_bitwise_bottom_top_zone",
    "bug_lmap_paste_all_invalid_unchanged",
    "bug_lmap_merge_into_top",
    "bug_lmap_paste_size0_garbled_dst",
    "bug_lmap_bitwise_is_included_fast_path",
    "bug_lmap_bitwise_add_binding_loc_exact_imprecise",
    "bug_base_offset_for_validity_bitfield_false",
    "bug_lmap_write_empty_base",
)

WAVE2_WITNESS_IDS: dict[str, str] = {
    "bug_lmap_paste_offsetmap_oob_non_bottom": "bug_lmap_paste_all_invalid_unchanged",
}

ALL_WITNESS_IDS: tuple[str, ...] = CONFIRMED_BUG_IDS + tuple(WAVE2_WITNESS_IDS)

GATING_CATEGORIES: frozenset[str] = frozenset({"soundness", "crash", "precision_defect"})

REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "ModelCompCertBridge.compcert_load_int32_m_find_sound",
        "ModelCompCertBridge.compcert_load_int64_m_find_sound",
        "ModelCompCertBridge.compcert_load_int8unsigned_m_find_sound",
        "ModelCompCertBridge.compcert_load_int8signed_m_find_sound",
        "ModelCompCertBridge.compcert_load_int16unsigned_m_find_sound",
        "ModelCompCertBridge.compcert_load_int16signed_m_find_sound",
        "ModelCompCertBridge.compcert_load_bool_m_find_sound",
    }
)

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

COMPCERT_OPS: tuple[str, ...] = (
    "Mem.alloc",
    "Mem.free",
    "Mem.load",
    "Mem.loadbytes",
    "Mem.perm",
    "Mem.range_perm",
    "Mem.store",
    "Mem.storebytes",
    "Mem.valid_access",
)

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
MODEL_ROCQ_IMAGE = "model-rocq:local"
# Measured with `pytest -n 2`: verify.sh job 50.2 s, run_diff.sh job 14.0 s. Generous margins for
# slower or loaded machines (the dune build alone is build_time_seconds in rocq_report.json).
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


def _strip_ocaml_comments(src: str) -> str:
    """Remove (* ... *) nested comments from OCaml or Rocq source."""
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
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _strip_rocq_comments(src: str) -> str:
    """Remove (* ... *) nested comments from Rocq (.v) source."""
    return _strip_ocaml_comments(src)


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _mli_api_ops() -> list[str]:
    mli = (ROCQ_DIR / "extracted" / "model_diff_rocq.mli").read_text(encoding="utf-8")
    return [op for op in re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", mli, re.M) if op != "api_exported_ops"]


def _decode_extracted_positive(expr: str) -> int:
    """Evaluate a Zarith_shim binary-positive literal (z_2p / z_2p1 / z_one nesting)."""
    tokens = re.findall(r"Zarith_shim\.(z_2p1|z_2p|z_one|z_zero)\b", expr)
    assert tokens, f"No Zarith_shim literal found in {expr!r}"
    assert tokens[-1] in ("z_one", "z_zero"), f"Literal must end with z_one/z_zero: {tokens}"
    value = 1 if tokens[-1] == "z_one" else 0
    for tok in reversed(tokens[:-1]):
        value = 2 * value + (1 if tok == "z_2p1" else 0)
    return value


def _extracted_api_exported_ops() -> int:
    ml = (ROCQ_DIR / "extracted" / "model_diff_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let api_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "model_diff_rocq.ml does not define api_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _run_offline_docker_job(
    image: str,
    command: list[str],
    copy_src: Path,
    container_src: str,
    container_out: str,
    host_out: Path,
    *,
    entrypoint: str | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    create_cmd = ["docker", "create", "--network=none"]
    if entrypoint is not None:
        create_cmd.extend(["--entrypoint", entrypoint])
    if env:
        for key, val in env.items():
            create_cmd.extend(["-e", f"{key}={val}"])
    create_cmd.append(image)
    create_cmd.extend(command)

    created = subprocess.run(create_cmd, capture_output=True, text=True, encoding="utf-8", check=True, timeout=60)
    cid = created.stdout.strip()
    try:
        subprocess.run(
            ["docker", "cp", str(copy_src), f"{cid}:{container_src}"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=120,
        )
        proc = subprocess.run(
            ["docker", "start", "-a", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
        if proc.returncode == 0:
            subprocess.run(
                ["docker", "cp", f"{cid}:{container_out}", str(host_out)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
                timeout=60,
            )
        return proc
    finally:
        subprocess.run(
            ["docker", "rm", "-f", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=60,
        )


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of model-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["exported_operations_count"] == len(ALL_MODEL_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(MODEL_V_FILES)
    assert sorted(lemmas_by_file) == sorted(MODEL_V_FILES)

    theorem_count = rdata["theorem_count"]
    lemma_count = rdata["lemma_count"]
    total = rdata["total_proved_statements"]
    checked = rdata["assumptions_checked"]
    closed = rdata["closed_under_global_context_count"]
    reals = rdata["stdlib_reals_only_count"]
    for value in (theorem_count, lemma_count, total, checked, closed, reals):
        assert isinstance(value, int)
    assert theorem_count == sum(theorems_by_file.values())
    assert lemma_count == sum(lemmas_by_file.values())
    assert total == theorem_count + lemma_count
    assert checked == theorem_count, "every Theorem must be under Print Assumptions"
    assert closed + reals == checked
    assert reals == len(REALS_ONLY_THEOREMS)

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, dict)
    assert sorted(witnesses) == sorted(ALL_WITNESS_IDS)
    for name, status in witnesses.items():
        assert status == "refuted", f"Negative witness {name} was not refuted (status={status!r})"

    details = rdata["negative_witness_details"]
    assert isinstance(details, dict) and sorted(details) == sorted(witnesses)
    for name, entry in details.items():
        expected_diff_id = WAVE2_WITNESS_IDS.get(name, name)
        assert entry["diff_report_id"] == expected_diff_id
        assert entry["refutations"], f"{name}: no refutation theorem"
        assert entry["fixed_theorems"], f"{name}: no fixed-spec theorem"

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_memory_multiblock"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert sorted(cc_bridge["operations_covered"]) == sorted(COMPCERT_OPS)
    assert sorted(cc_bridge["endiannesses_covered"]) == ["big_endian", "little_endian"]
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["ModelCompCertBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["ModelCompCertBridge.v"]
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == ["IvalVerified", "FvalVerified", "OffsetmapVerified", "CvalueVerified"]
    assert sorted(rdata["extracted_files"]) == [
        "extracted/model_core_rocq.ml",
        "extracted/model_core_rocq.mli",
        "extracted/model_diff_rocq.ml",
        "extracted/model_diff_rocq.mli",
        "zarith_shim.ml",
    ]


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of model-verified/diff/diff_report.json."""
    assert data["passed"] is True
    assert isinstance(data["frama_c_version"], str) and data["frama_c_version"]
    assert data["ops_tested"] == len(ALL_MODEL_OPS)
    assert data["api_exported_ops"] == len(ALL_MODEL_OPS)
    assert data["api_ops_missing"] == []
    assert data["api_ops_unexpected"] == []

    model_core = data["model_core"]
    assert isinstance(model_core, dict)
    assert model_core["total"] == data["total_cases"]
    assert model_core["wf_failures"] == 0
    assert model_core["soundness_failures"] == 0
    assert model_core["crashes"] == 0
    assert model_core["design_assumption_divergences"] == 0

    per_op = data["per_op"]
    assert isinstance(per_op, list)
    assert sorted(entry["op"] for entry in per_op) == sorted(ALL_MODEL_OPS)
    assert sum(entry["cases"] for entry in per_op) == data["total_cases"]

    c99 = data["c99_oracle"]
    assert isinstance(c99, dict)
    assert c99["enabled"] is True
    assert c99["records"] >= 10000
    assert c99["model_core_failures"] == 0
    by_tag = c99["by_tag"]
    assert sum(tag["records"] for tag in by_tag.values()) == c99["records"]
    assert all(tag["model_core_failures"] == 0 for tag in by_tag.values())

    known_bugs = data["known_bugs"]
    assert isinstance(known_bugs, list)
    for entry in known_bugs:
        assert entry["probe_error"] is False, f"{entry['bug_id']}: reproducer raised"
        if entry["category"] in GATING_CATEGORIES:
            assert entry["reproduced_and_fixed"] is True, f"{entry['bug_id']} not reproduced and fixed"
            assert entry["model_core_sound"] is True, f"{entry['bug_id']}: Model_core not sound"
    gating_ids = {entry["bug_id"] for entry in known_bugs if entry["category"] in GATING_CATEGORIES}
    assert gating_ids == set(CONFIRMED_BUG_IDS)

    framac = data["framac"]
    attribution = data["framac_failure_attribution"]
    assert isinstance(framac, dict) and isinstance(attribution, dict)
    assert data["framac_unexplained_samples"] == []
    bug_failures = sum(v for k, v in attribution.items() if k != "design_assumption")
    assert bug_failures == framac["soundness_failures"] + framac["crashes"]
    assert attribution.get("design_assumption", 0) == framac["design_assumption_divergences"]


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in MODEL_V_FILES),
        "rocq/zarith_shim.ml",
        "rocq/extracted/model_core_rocq.ml",
        "rocq/extracted/model_core_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_model_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_model_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_MODEL_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(MODEL_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name ModelVerified)" in dune_src
    assert "IvalVerified FvalVerified OffsetmapVerified CvalueVerified" in dune_src


@pytest.mark.unit
def test_no_solver_cache_files_anywhere() -> None:
    cache_files = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
    ]
    assert not cache_files, f"Unexpected Rocq solver cache files under model-verified/: {cache_files}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge_src = _rocq_source("ModelCompCertBridge.v")
    assert re.search(r"From compcert\.common Require Import[^.]*\bMemory\b", bridge_src)
    assert "From compcert.lib Require Import" in bridge_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    ref = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    ours = ROCQ_DIR / "zarith_shim.ml"
    assert ref.is_file() and ours.is_file()
    assert ours.read_bytes() == ref.read_bytes(), (
        "Shim drift: model-verified/rocq/zarith_shim.ml is not byte-identical to fval-verified/rocq/zarith_shim.ml"
    )
    other_shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert other_shims == ["zarith_shim.ml"], f"Model_core must only ship the Zarith shim: {other_shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_cvalue() -> None:
    model_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    cval_df = (REPO_ROOT / "cvalue-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in model_df and b"LABEL" in cval_df
    assert model_df.split(b"LABEL", 1)[0] == cval_df.split(b"LABEL", 1)[0], (
        "model-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "cvalue-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )


@pytest.mark.unit
def test_source_and_script_files_use_lf_and_zero_emojis() -> None:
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
    assert any(p.name == "Dockerfile.rocq" for p in paths)
    assert any(p.name == "dune" for p in paths)
    crlf_files: list[str] = []
    emoji_files: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
    assert not crlf_files, f"Files with CR/CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"


@pytest.mark.unit
def test_rocq_sources_and_docs_are_ascii_without_tabs() -> None:
    paths = [ROCQ_DIR / name for name in MODEL_V_FILES] + list(MARKDOWN_DOCS)
    bad: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        if b"\t" in raw:
            bad.append(f"{path.name}: TAB")
        if any(c > 127 for c in raw):
            bad.append(f"{path.name}: non-ASCII")
    assert not bad, f"Encoding hygiene violations: {bad}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    violations: list[str] = []
    for name in MODEL_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in MODEL_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in MODEL_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert REALS_ONLY_THEOREMS <= theorems


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    for stem in ("model_core_rocq", "model_diff_rocq"):
        extracted_ml = ROCQ_DIR / "extracted" / f"{stem}.ml"
        extracted_mli = ROCQ_DIR / "extracted" / f"{stem}.mli"
        for path in (extracted_ml, extracted_mli):
            code = _strip_ocaml_comments(path.read_text(encoding="utf-8"))
            assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
            assert "assert false" not in code, f"{path.name} must not contain assert false"
            assert "==" not in code, f"{path.name} must not use physical equality (==)"
            assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
            assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
            assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
            assert "Float_shim" not in code, f"{path.name} must be float-free (Zarith shim only)"
        ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
        unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes)\.", ml_code)))
        assert not unsafe, f"{extracted_ml.name} references runtime modules outside the pure core: {unsafe}"
        assert "Zarith_shim." in ml_code


@pytest.mark.unit
def test_api_surface_is_swept_and_counted_consistently() -> None:
    assert len(REQUIRED_MODEL_OPS) == 116
    assert len(WAVE2_MODEL_OPS) == 50
    assert len(ALL_MODEL_OPS) == 166
    assert len(set(ALL_MODEL_OPS)) == len(ALL_MODEL_OPS)
    mli_ops = _mli_api_ops()
    assert sorted(mli_ops) == sorted(ALL_MODEL_OPS)

    exported = _extracted_api_exported_ops()
    assert exported == len(mli_ops)

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    unswept = [op for op in ALL_MODEL_OPS if f'"{op}"' not in probe_src]
    assert not unswept, f"diff_probe.ml does not sweep: {unswept}"

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rdata["exported_operations_count"] == exported
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert ddata["api_exported_ops"] == len(ALL_MODEL_OPS)
    assert ddata["ops_tested"] == len(ALL_MODEL_OPS)

    api_src = _rocq_source("ModelApi.v")
    m = re.search(r"Definition api_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rdata)

    for name in MODEL_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    for name, entry in rdata["negative_witness_details"].items():
        for thm in entry["refutations"] + entry["fixed_theorems"]:
            assert thm in nw_theorems, f"{name}: {thm} is not a Theorem of NegativeWitnesses.v"
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert witness_lines, "NegativeWitnesses.v header lists no WITNESS line"
    assert sorted(witness_lines) == sorted(rdata["negative_witnesses"])
    assert all(v == WAVE2_WITNESS_IDS.get(k, k) for k, v in witness_lines.items())


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["total_cases"] >= 20000
    assert data["c99_oracle"]["checks"] >= 200000
    # the committed report comes from the replay the ledger records
    replay = json.loads((REPO_ROOT / "ledger" / "replay.json").read_text(encoding="utf-8"))
    recorded = replay["differential"]["model-verified"]
    assert recorded["status"] == "passed"
    assert recorded["frama_c"].split()[0] == data["frama_c_version"]


@pytest.mark.unit
def test_bug_ids_match_negative_witnesses() -> None:
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"] if entry["bug_id"].startswith("bug_")}
    assert bug_ids == set(CONFIRMED_BUG_IDS)
    assert set(rdata["negative_witnesses"]) == set(ALL_WITNESS_IDS)
    for name, entry in rdata["negative_witness_details"].items():
        assert entry["diff_report_id"] in bug_ids, f"{name} references unknown diff_report_id"
    for entry in ddata["known_bugs"]:
        prefix = entry["bug_id"].split("_", 1)[0]
        expected = {"bug": GATING_CATEGORIES, "design": {"design_assumption"}, "precond": {"precondition"}}
        assert prefix in expected, f"Unexpected known_bugs id: {entry['bug_id']}"
        assert entry["category"] in expected[prefix], f"{entry['bug_id']} has category {entry['category']}"
    for entry in ddata["rejected_candidates"]:
        assert not entry["bug_id"].startswith("bug_"), f"Rejected candidate uses a bug_ id: {entry['bug_id']}"
        assert entry["reproduced_and_fixed"] is False


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_path in MARKDOWN_DOCS:
        assert md_path.is_file(), f"Missing {md_path}"
        text = md_path.read_text(encoding="utf-8")
        assert not EMOJI_RE.search(text), f"{md_path.name} must not contain emojis"
        targets = link_re.findall(text)
        assert targets, f"{md_path.name} has no links"
        for target in targets:
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_path.name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_path.name} broken relative link: {target} -> {resolved}"


def _stage_model_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "model-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_model_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=MODEL_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/model-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/model-verified/rocq/rocq_report.json",
        host_out=out_file,
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rep)

    checked_in = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "model-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    bug_ids = {entry["bug_id"] for entry in data["known_bugs"] if entry["bug_id"].startswith("bug_")}
    assert bug_ids == set(CONFIRMED_BUG_IDS)
    assert set(rdata["negative_witnesses"]) == set(ALL_WITNESS_IDS)


OP_CHECK_MUTANTS = DIFF_DIR / "op_check_mutants.py"
MUTANT_RUN_TIMEOUT = 3600


@pytest.mark.unit
def test_op_check_mutants_cover_the_fifty_operations(tmp_path: Path) -> None:
    """Every mutant can be written, and the fifty operations the probe gained checks for each have one."""
    res = subprocess.run(
        [sys.executable, str(OP_CHECK_MUTANTS), "generate", str(tmp_path / "out")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stdout + res.stderr
    names = (tmp_path / "out" / "mutants.txt").read_text(encoding="utf-8").split()
    assert len(names) == len(set(names))
    assert {name.split("__")[1] for name in names} == set(WAVE2_MODEL_OPS)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run the offline mutant run")
def test_offline_docker_op_check_mutants(tmp_path: Path) -> None:
    """On the unchanged extraction the fifty operations have no failure; with each mutant, its operation has one."""
    gen = tmp_path / "in"
    subprocess.run([sys.executable, str(OP_CHECK_MUTANTS), "generate", str(gen)], check=True)
    cid = subprocess.check_output(
        [
            "docker",
            "create",
            "--network=none",
            FRAMAC_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/in /tmp/work && bash /tmp/work/run.sh",
        ],
        text=True,
    ).strip()
    try:
        subprocess.run(["docker", "cp", str(gen), f"{cid}:/tmp/in"], check=True)
        res = subprocess.run(
            ["docker", "start", "-a", cid],
            timeout=MUTANT_RUN_TIMEOUT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        assert res.returncode == 0, res.stdout[-2000:] + res.stderr[-2000:]
        subprocess.run(["docker", "cp", f"{cid}:/tmp/work/reports", str(tmp_path)], check=True)
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    verdict = subprocess.run(
        [sys.executable, str(OP_CHECK_MUTANTS), "check", str(tmp_path / "reports")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert verdict.returncode == 0, verdict.stdout
