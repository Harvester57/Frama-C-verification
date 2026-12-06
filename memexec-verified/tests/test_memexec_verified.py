"""Host unit tests and Docker integration tests for memexec-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_MEMEXEC_VERIFIED.md"

MEMEXEC_V_FILES: tuple[str, ...] = (
    "MemExecContract.v",
    "MemExecCache.v",
    "InoutRecursion.v",
    "MemExecApi.v",
    "MemExecCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

CLOSED_ONLY_FILES: tuple[str, ...] = (
    "MemExecContract.v",
    "MemExecCache.v",
    "InoutRecursion.v",
    "MemExecApi.v",
    "NegativeWitnesses.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

REQUIRED_MEMEXEC_OPS: tuple[str, ...] = (
    # 10 Domain contract & MemExecCache ops
    "api_val_validity_empty",
    "api_val_validity_var",
    "api_val_validity_known",
    "api_diff_base_full_zone",
    "api_expand_relations_vm",
    "api_expand_relations_rs",
    "api_expand_relations_prod",
    "api_cache_empty",
    "api_store_call_prod",
    "api_reuse_call_prod",
    # 12 Inout_access & Function_calls ops
    "api_acc_bottom",
    "api_acc_is_bottom",
    "api_acc_is_included",
    "api_acc_join",
    "api_acc_make",
    "api_acc_add_read",
    "api_acc_add_write",
    "api_acc_keep_globals",
    "api_stmt_access",
    "api_use_spec",
    "api_analysis_target",
    "api_merge_status",
    # 9 Recursion lifecycle & verified fixes + 3 upstream bug models (Extract.v order)
    "api_rec_make",
    "api_rec_revert",
    "api_rec_start_mem",
    "api_rec_finalize_mem",
    "api_rec_finalize_oct_fixed",
    "api_rec_finalize_oct_upstream",
    "api_rec_start_taint_fixed",
    "api_rec_finalize_taint_fixed",
    "api_rec_finalize_taint_upstream",
    "api_taint_memexec_store_fixed",
    "api_taint_memexec_store_upstream",
    "api_taint_memexec_reuse",
)

UPSTREAM_VARIANT_OPS: tuple[str, ...] = (
    "api_rec_finalize_oct_upstream",
    "api_rec_finalize_taint_upstream",
    "api_taint_memexec_store_upstream",
)

CONFIRMED_LIVE_DEFECTS: dict[str, int] = {
    "live_oct_rec_finalize": 32,
    "live_taint_rec_unscope": 33,
    "live_taint_memexec_acsl": 34,
}

WITNESS_CATALOGUE: dict[str, tuple[str, str, str | None]] = {
    "octagons_recursive_finalize_modified": ("bug", "octagons.ml:1828-1830", "live_oct_rec_finalize"),
    "taint_recursive_unscope_drops_caller_taint": (
        "bug",
        "taint_domain.ml:476-488,544-548,773-775",
        "live_taint_rec_unscope",
    ),
    "taint_memexec_acsl_taint_dropped": (
        "bug",
        "mem_exec.ml:183,217-232;taint_domain.ml:787-805",
        "live_taint_memexec_acsl",
    ),
    "omitting_relate_closure": ("design", "mem_exec.ml:166-175", None),
    "omitting_output_invalidation_reuse": ("design", "octagons.ml:1892-1927", None),
    "dropping_caller_frame_ptr_writes": ("design", "recursion.ml:91-130", None),
}

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design"})

REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "MemExecCompCertBridge.mem_agree_on_refl",
        "MemExecCompCertBridge.mem_agree_on_sym",
        "MemExecCompCertBridge.mem_agree_on_trans",
        "MemExecCompCertBridge.mem_load_store_other_block",
        "MemExecCompCertBridge.mem_store_preserves_outside",
        "MemExecCompCertBridge.mem_store_agree_on_same",
        "MemExecCompCertBridge.patch_mem_blocks_exists",
        "MemExecCompCertBridge.eval_expr_lvalue_mem_agree",
        "MemExecCompCertBridge.eval_expr_mem_agree",
        "MemExecCompCertBridge.eval_lvalue_mem_agree",
    }
)

COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "MemExecCompCertBridge.eval_funcall_sassign_frame_separated",
        "MemExecCompCertBridge.clight_memexec_eval_funcall_sound",
        "MemExecCompCertBridge.clight_worked_cached_call_sound",
        "MemExecCompCertBridge.clight_worked_program_terminates_sound",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "MemExecContract.sure_write_implies_frame_separated",
        "MemExecContract.product_memexec_contract_preserved",
        "MemExecContract.product_one_step_relate_insufficient",
        "MemExecCache.diff_base_full_zone_keeps_variable",
        "MemExecCache.expand_inputs_sound_closed",
        "MemExecCache.expand_inputs_exceeded_returns_top",
        "MemExecCache.memexec_cache_replay_sound",
        "MemExecCache.store_computed_call_preserves_cache_sound",
        "InoutRecursion.stmt_access_overapprox_sound",
        "InoutRecursion.recursion_frame_push_pop_pointer_alias_sound",
        "InoutRecursion.bounded_rec_unroll_sound",
        "InoutRecursion.recursion_modified_zone_revert_sound",
        "MemExecCompCertBridge.eval_funcall_sassign_frame_separated",
        "MemExecCompCertBridge.clight_memexec_eval_funcall_sound",
        "MemExecCompCertBridge.clight_worked_cached_call_sound",
        "MemExecCompCertBridge.clight_worked_program_terminates_sound",
    }
)

EXPECTED_BRIDGE_COMPCERT_MODULES: tuple[str, ...] = (
    "compcert.lib Require Import Coqlib Maps Integers",
    "compcert.common Require Import AST Values Memdata Memory Globalenvs Events",
    "compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep",
)

ALLOWED_REALS_AXIOMS: frozenset[str] = frozenset(
    {
        "ClassicalDedekindReals.sig_forall_dec",
        "ClassicalDedekindReals.sig_not_dec",
        "Classical_Prop.classic",
        "FunctionalExtensionality.functional_extensionality_dep",
    }
)

ALLOWED_COMPCERT_PARAMS: frozenset[str] = frozenset(
    {
        "Events.external_functions_sem",
        "Events.inline_assembly_sem",
    }
)

EXTRACTED_ZARITH_NAMES: frozenset[str] = frozenset(
    {
        "z",
        "z_2p",
        "z_2p1",
        "z_add",
        "z_eqb",
        "z_leb",
        "z_ltb",
        "z_max",
        "z_min",
        "z_one",
        "z_zero",
    }
)

INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun _ _ -> assert false)",
    "(fun _ x _ -> x)",
    "(fun a -> (a, a))",
    "(fun _ _ p -> p)",
)

ORACLE_RUNS: frozenset[str] = frozenset(
    {
        "oracle_memexec",
        "oracle_nomemexec",
        "oracle_unroll0",
        "oracle_unroll1",
        "oracle_unroll2",
        "oracle_octagon",
        "oracle_oct_calls",
        "oracle_equality",
        "oracle_symloc",
        "oracle_bitwise",
        "oracle_gauges",
        "oracle_taint",
        "oracle_traces",
    }
)

SNIPPET_RUNS: frozenset[str] = frozenset(
    {
        "snip_memexec",
        "snip_nomemexec",
        "snip_oct",
        "snip_eq",
    }
)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001faff\U00002600-\U000027bf\U0000fe00-\U0000fe0f\U0001f1e6-\U0001f1ff]+",
    flags=re.UNICODE,
)

MEMEXEC_ROCQ_IMAGE = os.environ.get("MEMEXEC_ROCQ_IMAGE", "memexec-rocq:local")
FRAMAC_IMAGE = os.environ.get("FRAMAC_DOCKER_IMAGE", "framac-analysis:latest")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
ROCQ_VERIFY_TIMEOUT = int(os.environ.get("MEMEXEC_ROCQ_TIMEOUT", "420"))
DIFF_RUN_TIMEOUT = int(os.environ.get("MEMEXEC_DIFF_TIMEOUT", "420"))
DOCKER_CP_ATTEMPTS = 3

STAGING_IGNORE = shutil.ignore_patterns("__pycache__", "*.pyc", ".pytest_cache", "_build", ".lia.cache", ".nia.cache")


def _strip_coq_comments(text: str) -> str:
    """Remove arbitrarily nested Rocq (* ... *) comments while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _strip_ocaml_comments(text: str) -> str:
    """Remove nested OCaml (* ... *) comments while preserving line count."""
    return _strip_coq_comments(text)


def _rocq_source(name: str) -> str:
    return _strip_coq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _fmt(value: int) -> str:
    """Format integers with thousands separators inside backticks."""
    return f"`{value:,}`"


def _load_rocq_report() -> dict[str, Any]:
    data = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _load_diff_report() -> dict[str, Any]:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _mli_api_values() -> list[str]:
    mli = (ROCQ_DIR / "extracted" / "memexec_core_rocq.mli").read_text(encoding="utf-8")
    return re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", mli, re.M)


def _witness_lines() -> dict[str, tuple[str, str, str | None]]:
    """Parse machine-readable WITNESS headers from NegativeWitnesses.v."""
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    found = re.findall(r"^\s*WITNESS\s+stem=(\S+)\s+class=(\S+)\s+lines=(\S+)\s+diff=(\S+)\s*$", raw, re.M)
    assert len(found) == len(re.findall(r"^\s*WITNESS\b", raw, re.M)), "malformed WITNESS line"
    stems = [stem for stem, _, _, _ in found]
    assert len(set(stems)) == len(stems), f"duplicate WITNESS stems: {stems}"
    return {stem: (cls, lines, None if diff == "none" else diff) for stem, cls, lines, diff in found}


def _docker(args: list[str], *, timeout: int, check: bool) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["docker", *args], capture_output=True, text=True, encoding="utf-8", check=check, timeout=timeout
    )


def _docker_cp(src: str, dst: str, *, timeout: int) -> None:
    """Retry docker cp a bounded number of times."""
    last: subprocess.CompletedProcess[str] | None = None
    for _ in range(DOCKER_CP_ATTEMPTS):
        last = _docker(["cp", src, dst], timeout=timeout, check=False)
        if last.returncode == 0:
            return
    assert last is not None
    raise AssertionError(f"docker cp {src} {dst} failed {DOCKER_CP_ATTEMPTS} times:\n{last.stdout}\n{last.stderr}")


def _run_offline_docker_job(
    image: str,
    command: list[str],
    copy_src: Path,
    container_src: str,
    container_out: str,
    host_out: Path,
    *,
    name_prefix: str,
    entrypoint: str | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp."""
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_args = ["create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_args.extend(["--entrypoint", entrypoint])
    create_args.append(image)
    create_args.extend(command)

    created = _docker(create_args, timeout=60, check=True)
    cid = created.stdout.strip()
    try:
        _docker_cp(str(copy_src), f"{cid}:{container_src}", timeout=300)
        proc = _docker(["start", "-a", cid], timeout=timeout, check=False)
        if proc.returncode == 0:
            _docker_cp(f"{cid}:{container_out}", str(host_out), timeout=60)
        return proc
    finally:
        _docker(["rm", "-f", cid], timeout=60, check=False)


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of memexec-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["tool"] == "rocq"
    assert rdata["status"] == "passed"
    assert rdata["gates"] == list(GATE_NAMES)
    assert rdata["gates_passed"] == 6
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["zero_float_primitives"] is True
    assert rdata["extraction_identical_to_committed"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["memexec_build_warning_count"] <= 1

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert list(theorems_by_file.keys()) == list(MEMEXEC_V_FILES)
    assert list(lemmas_by_file.keys()) == list(MEMEXEC_V_FILES)
    assert rdata["theorem_count"] == sum(theorems_by_file.values()) == 76
    assert rdata["lemma_count"] == sum(lemmas_by_file.values()) == 45
    assert rdata["total_proved_statements"] == rdata["theorem_count"] + rdata["lemma_count"] == 121
    assert rdata["assumptions_checked"] == rdata["theorem_count"]

    closed = set(rdata["closed_under_global_context_theorems"])
    reals = set(rdata["stdlib_reals_only_theorems"])
    compcert = set(rdata["stdlib_reals_and_compcert_theorems"])
    assert len(closed) == rdata["closed_under_global_context_count"] == 62
    assert len(reals) == rdata["stdlib_reals_only_count"] == 10
    assert len(compcert) == rdata["stdlib_reals_and_compcert_count"] == 4
    assert len(closed) + len(reals) + len(compcert) == rdata["theorem_count"]
    assert not (closed & reals) and not (closed & compcert) and not (reals & compcert)
    assert reals == REALS_ONLY_THEOREMS
    assert compcert == COMPCERT_PARAM_THEOREMS
    assert rdata["unexpected_axioms"] == []
    assert set(rdata["allowed_stdlib_reals_axioms"]) == ALLOWED_REALS_AXIOMS
    assert set(rdata["upstream_compcert_parameters"]) == ALLOWED_COMPCERT_PARAMS

    for name in CLOSED_ONLY_FILES:
        assert rdata["assumption_file_max_class"][name] == "closed"
        counts = rdata["assumption_class_counts_by_file"][name]
        assert counts == {"closed": theorems_by_file[name], "reals": 0, "reals_compcert": 0}
    assert rdata["assumption_file_max_class"]["MemExecCompCertBridge.v"] == "reals_compcert"
    assert rdata["assumption_class_counts_by_file"]["MemExecCompCertBridge.v"] == {
        "closed": 0,
        "reals": 10,
        "reals_compcert": 4,
    }

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, list)
    assert rdata["negative_witness_count"] == len(witnesses) == len(WITNESS_CATALOGUE)
    assert set(rdata["negative_witness_classes"]) == WITNESS_CLASSES
    ids_by_class: dict[str, list[str]] = {cls: [] for cls in sorted(WITNESS_CLASSES)}
    for entry in witnesses:
        stem = entry["stem"]
        cls, lines, diff_id = WITNESS_CATALOGUE[stem]
        assert entry["classification"] == cls
        assert entry["id"] == f"{cls}_{stem}"
        assert entry["upstream_lines"] == lines
        assert entry["diff_report_id"] == diff_id
        assert entry["refutations"]
        assert entry["fixed_theorems"]
        for thm in entry["refutations"]:
            assert thm.startswith(f"refute_{stem}"), thm
        for thm in entry["fixed_theorems"]:
            assert thm.startswith(f"fixed_{stem}") and thm.endswith("_satisfies_spec"), thm
        if cls == "bug":
            assert entry["live_status"] == "confirmed_live"
        else:
            assert entry["live_status"] == "no_diff_report_entry"
        ids_by_class[cls].append(entry["id"])
    assert rdata["negative_witness_ids_by_class"] == ids_by_class

    diff_summary = rdata["diff_report"]
    assert diff_summary == {"present": True, "status": "passed", "oracle_programs": 42}

    cc_bridge = rdata["compcert_bridge"]
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["MemExecCompCertBridge.v"] == 14
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["MemExecCompCertBridge.v"] == 7
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]
    assert sorted(rdata["extracted_files"]) == [
        "extracted/memexec_core_rocq.ml",
        "extracted/memexec_core_rocq.mli",
        "zarith_shim.ml",
    ]


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate all mandatory invariants of memexec-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["oracle_programs"] == 42
    assert data["oracle_records"] == 346
    assert data["snippet_count"] == 100

    part_b = data["part_b_oracle"]
    by_run = {entry["run"]: entry for entry in part_b}
    assert set(by_run) == ORACLE_RUNS
    for run_name, entry in by_run.items():
        expected_checks = 192 if run_name == "oracle_equality" else 228
        assert entry["checks"] == expected_checks, f"{run_name}: checks={entry['checks']}"
        assert entry["misses"] == 0, f"{run_name}: misses={entry['misses']}"
        assert entry["affected_programs"] == [], f"{run_name}: {entry['affected_programs']}"

    part_c = data["part_c_snippets"]
    c_by_run = {entry["run"]: entry for entry in part_c}
    assert set(c_by_run) == SNIPPET_RUNS
    for run_name, entry in c_by_run.items():
        expected_checks = 184 if run_name == "snip_eq" else 229
        assert entry["checks"] == expected_checks, f"{run_name}: checks={entry['checks']}"
        assert entry["misses"] == 0 and entry["ub_dropped"] == 0 and entry["missed_snippets"] == []

    part_d = data["part_d_extracted_core"]
    assert part_d["status"] == "passed"
    assert part_d["inout_access_checks"] == 500 and part_d["inout_access_failures"] == 0
    assert part_d["function_calls_checks"] == 27 and part_d["function_calls_failures"] == 0
    assert part_d["diff_base_full_zone_checks"] == 300 and part_d["diff_base_full_zone_failures"] == 0
    assert part_d["expand_relations_checks"] == 300 and part_d["expand_relations_failures"] == 0
    assert part_d["cache_replay_checks"] == 1000 and part_d["cache_replay_failures"] == 0
    for flag in (
        "bug1_oct_rec_fixed",
        "bug1_oct_rec_upstream_reproduced",
        "bug2_taint_rec_fixed",
        "bug2_taint_rec_upstream_reproduced",
        "bug3_taint_memexec_fixed",
        "bug3_taint_memexec_upstream_reproduced",
    ):
        assert part_d[flag] is True, f"part_d_extracted_core.{flag} is not True"

    live = data["live_defects"]
    assert {entry["id"]: entry["github_issue"] for entry in live} == CONFIRMED_LIVE_DEFECTS
    for entry in live:
        assert entry["reproduced_live"] is True
        assert entry["control_sound"] is True
        assert entry["memexec_core_sound"] is True


@pytest.mark.unit
def test_dockerfile_matches_engine_layers() -> None:
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    memexec_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    engine_prefix = engine_df.split("LABEL ", 1)[0]
    memexec_prefix = memexec_df.split("LABEL ", 1)[0]
    assert memexec_prefix == engine_prefix, "Dockerfile.rocq differs before LABEL from engine-verified"


@pytest.mark.unit
def test_zarith_shim_matches_fval() -> None:
    fval_shim = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    memexec_shim = ROCQ_DIR / "zarith_shim.ml"
    assert memexec_shim.read_bytes() == fval_shim.read_bytes(), "zarith_shim.ml drifted from fval-verified"
    assert _load_rocq_report()["zarith_shim_sha256"] == _sha256(memexec_shim)


@pytest.mark.unit
def test_dune_minimal_dependencies_and_compcert_bridge() -> None:
    dune_txt = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(theories" in dune_txt
    for theory in (*SIBLING_THEORIES, "Stdlib", "Flocq", "compcert"):
        assert theory in dune_txt, f"missing theory {theory} in rocq/dune"
    assert "EngineVerified" not in dune_txt
    assert "RichEngineVerified" not in dune_txt

    bridge_src = _rocq_source("MemExecCompCertBridge.v")
    for mod in EXPECTED_BRIDGE_COMPCERT_MODULES:
        assert mod in bridge_src, f"MemExecCompCertBridge.v missing direct upstream import: {mod}"
    assert "Module Mem." not in bridge_src and "Module Clight." not in bridge_src


@pytest.mark.unit
def test_no_solver_caches_or_crlf_or_emojis() -> None:
    caches = list(PROTO_ROOT.rglob("*.lia.cache")) + list(PROTO_ROOT.rglob("*.nia.cache"))
    caches += list(PROTO_ROOT.rglob("*.nra.cache"))
    assert not caches, f"solver cache files present: {caches}"

    checked_suffixes = {".v", ".ml", ".mli", ".c", ".h", ".sh", ".py", ".md", ".json", ".txt"}
    checked_names = {"dune", "dune-project"}
    paths = [
        p
        for p in PROTO_ROOT.rglob("*")
        if p.is_file()
        and "__pycache__" not in p.parts
        and (p.suffix in checked_suffixes or p.name in checked_names or p.name.startswith("Dockerfile"))
    ]
    paths.append(PLAN_DOC)

    crlf_files: list[str] = []
    emoji_files: list[str] = []
    non_ascii_files: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
        if any(c > 127 for c in raw):
            non_ascii_files.append(rel)
    assert not crlf_files, f"Files with CR/CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"
    assert not non_ascii_files, f"Files with non-ASCII bytes: {non_ascii_files}"


@pytest.mark.unit
def test_rocq_sources_and_docs_are_ascii_without_tabs() -> None:
    paths = [ROCQ_DIR / name for name in MEMEXEC_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in MEMEXEC_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in MEMEXEC_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in MEMEXEC_V_FILES for thm in _theorem_names(name)}
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert not _theorem_names("Extract.v"), "Extract.v must not state theorems"
    assert REALS_ONLY_THEOREMS <= theorems
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert not (REALS_ONLY_THEOREMS & COMPCERT_PARAM_THEOREMS)
    assert HEADLINE_THEOREMS <= theorems, sorted(HEADLINE_THEOREMS - theorems)
    axiom_classes = REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    leaked = sorted(t for t in axiom_classes if not t.startswith("MemExecCompCertBridge."))
    assert not leaked, f"theorems outside the bridge must be closed: {leaked}"
    assert len(theorems) == 76


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_ml = ROCQ_DIR / "extracted" / "memexec_core_rocq.ml"
    extracted_mli = ROCQ_DIR / "extracted" / "memexec_core_rocq.mli"
    for path in (extracted_ml, extracted_mli):
        code = _strip_ocaml_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
        assert "Float_shim" not in code, f"{path.name}: unexpected Float_shim reference"
        assert not re.search(r"\bfloat\b", code), f"{path.name}: unexpected OCaml float primitive"

    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes|Q)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    assert set(re.findall(r"\bZarith_shim\.([A-Za-z0-9_]+)", ml_code)) == EXTRACTED_ZARITH_NAMES
    assert set(re.findall(r"\bStdlib\.[A-Za-z_.]+", ml_code)) == set()

    extract_raw = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    for stub in INEXACT_EXTRACTION_STUBS:
        assert f'"{stub}"' in extract_raw, f"Extract.v no longer declares stub {stub}"
        assert stub not in ml_code, f"inexact extraction stub {stub} reached extracted code"

    rdata = _load_rocq_report()
    assert rdata["extracted_sha256"] == {
        "extracted/memexec_core_rocq.ml": _sha256(extracted_ml),
        "extracted/memexec_core_rocq.mli": _sha256(extracted_mli),
    }, "the committed extraction is not the one verify.sh audited"


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_MEMEXEC_OPS) == 34
    assert len(set(REQUIRED_MEMEXEC_OPS)) == 34
    assert set(UPSTREAM_VARIANT_OPS) <= set(REQUIRED_MEMEXEC_OPS)
    assert sorted(op for op in REQUIRED_MEMEXEC_OPS if op.endswith("_upstream")) == sorted(UPSTREAM_VARIANT_OPS)

    mli_values = _mli_api_values()
    assert sorted(mli_values) == sorted(REQUIRED_MEMEXEC_OPS)

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "memexec_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for memexec_core_rocq.ml"
    listed = re.findall(r"\bMemExecApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert listed == list(REQUIRED_MEMEXEC_OPS)
    assert "MemExecApi.memexec_exported_ops" in extraction.group(1)

    api_src = _rocq_source("MemExecApi.v")
    for op in REQUIRED_MEMEXEC_OPS:
        assert re.search(rf"^\s*Definition\s+{op}\b", api_src, re.M), f"Missing {op} in MemExecApi.v"
    api_theorems = set(_theorem_names("MemExecApi.v"))
    for op in UPSTREAM_VARIANT_OPS:
        assert f"{op}_sound" not in api_theorems, f"{op} must not carry a soundness theorem"

    assert _load_rocq_report()["exported_operations_count"] == len(mli_values) == 34


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)

    for name in MEMEXEC_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"

    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    assert len(nw_theorems) == 13
    nw_src = _rocq_source("NegativeWitnesses.v")
    statements = dict(re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", nw_src, re.M | re.S))
    for thm, statement in statements.items():
        if thm.startswith("refute_"):
            assert "~" in statement or "<>" in statement, f"{thm} is not stated as a negation/disequality"


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_diff_report()
    _assert_diff_report_valid(data)


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    witness_lines = _witness_lines()
    assert witness_lines == WITNESS_CATALOGUE


@pytest.mark.unit
def test_docs_and_reports_are_consistent() -> None:
    rdata = _load_rocq_report()
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")

    rocq_loc_total = sum(rdata["loc_by_file"].values())
    ml_loc = _line_count(ROCQ_DIR / "extracted" / "memexec_core_rocq.ml")
    mli_loc = _line_count(ROCQ_DIR / "extracted" / "memexec_core_rocq.mli")

    for label, value in (
        ("exported_operations_count", rdata["exported_operations_count"]),
        ("theorem_count", rdata["theorem_count"]),
        ("lemma_count", rdata["lemma_count"]),
        ("total_proved_statements", rdata["total_proved_statements"]),
        ("closed_under_global_context_count", rdata["closed_under_global_context_count"]),
        ("stdlib_reals_only_count", rdata["stdlib_reals_only_count"]),
        ("stdlib_reals_and_compcert_count", rdata["stdlib_reals_and_compcert_count"]),
        ("rocq_loc_total", rocq_loc_total),
        ("ml_loc", ml_loc),
        ("mli_loc", mli_loc),
    ):
        assert _fmt(value) in readme, f"README.md missing {label}={value}"
        assert _fmt(value) in tcb, f"TCB_AUDIT.md missing {label}={value}"
        assert _fmt(value) in plan, f"PLAN_MEMEXEC_VERIFIED.md missing {label}={value}"

    for doc_name, text in (("README.md", readme), ("TCB_AUDIT.md", tcb), ("plan", plan)):
        for stem, (cls, _lines, _diff) in WITNESS_CATALOGUE.items():
            assert f"`{cls}_{stem}`" in text, f"{doc_name} does not name {cls}_{stem}"

    assert "no ad-hoc upstream bug report" in readme
    assert not list(PROTO_ROOT.rglob("*upstream*report*")), "no upstream report file may live in memexec-verified/"


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = PLAN_DOC.read_text(encoding="utf-8")
    assert "> **Status: COMPLETED (Shipped in [`../memexec-verified/`](../memexec-verified/README.md))**" in plan
    assert "IN PROGRESS" not in plan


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


def _stage_memexec_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "memexec-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_memexec_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=MEMEXEC_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/memexec-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/memexec-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="memexec-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert "Wrote rocq_report.json (status: passed, 6/6 gates)." in proc.stdout
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rep)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "memexec-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=[
            "export PATH=/home/opam/.opam/5.5/bin:$PATH; cp -r /tmp/src /tmp/work && cd /tmp/work && bash diff/run_diff.sh"
        ],
        copy_src=stage,
        container_src="/tmp/src",
        container_out="/tmp/work/diff/diff_report.json",
        host_out=out_file,
        name_prefix="memexec-verified-diff",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"diff/run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(rep)
