"""Host unit tests and Docker integration tests for engine-verified/."""

from __future__ import annotations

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_ENGINE_VERIFIED.md"

ENGINE_V_FILES: tuple[str, ...] = (
    "EngineTypes.v",
    "AlarmsetSpec.v",
    "EvalExprs.v",
    "TransferStmt.v",
    "EngineApi.v",
    "ClightBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

FRAMAC_FACING_ENGINE_OPS: tuple[str, ...] = (
    "api_as_none",
    "api_as_all",
    "api_as_is_empty",
    "api_as_only_true",
    "api_as_singleton",
    "api_as_set",
    "api_as_union",
    "api_as_inter",
    "api_as_combine",
    "api_as_status_narrow",
    "api_as_find",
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

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

REQUIRED_ENGINE_OPS: tuple[str, ...] = (
    # 9 analysis context, initial states and state constants
    "api_menv",
    "api_actx",
    "api_sanitize",
    "api_cv_range",
    "api_init_temps",
    "api_init_mem",
    "api_init_state",
    "api_state_bottom",
    "api_state_top",
    # 9 statement transfer functions and the fixpoint solver
    "api_transfer_stmt",
    "api_analyze",
    "api_transfer_set",
    "api_transfer_assign",
    "api_transfer_if",
    "api_transfer_seq",
    "api_transfer_loop",
    "api_transfer_return",
    "api_fixpoint_loop",
    # 7 state and outcome lattice
    "api_st_join",
    "api_st_widen",
    "api_st_narrow",
    "api_st_is_included",
    "api_out_join",
    "api_out_bottom",
    "api_out_top",
    # 4 expression evaluation and backward reduction
    "api_eval_expr",
    "api_eval_lvalue",
    "api_eval_cast",
    "api_reduce_by_cond",
    # 16 Alarmset
    "api_as_none",
    "api_as_all",
    "api_as_is_empty",
    "api_as_only_true",
    "api_as_singleton",
    "api_as_set",
    "api_as_union",
    "api_as_inter",
    "api_as_combine",
    "api_as_is_included",
    "api_as_status_join",
    "api_as_status_narrow",
    "api_as_status_narrow_total",
    "api_as_status_is_included",
    "api_as_find",
    "api_alarm_key",
    # 19 outcome, state and alarm queries
    "api_out_normal",
    "api_out_break",
    "api_out_continue",
    "api_out_return",
    "api_out_alarms",
    "api_state_is_bottom",
    "api_state_temp",
    "api_state_alarms",
    "api_state_mem_find",
    "api_obs_cval",
    "api_obs_temp",
    "api_obs_cell",
    "api_alarm_list",
    "api_alarm_is_all_but",
    "api_alarm_key_site",
    "api_alarm_key_kind",
    "api_state_is_top",
    "api_mem_is_bottom",
    "api_mem_is_top",
)

# CvalueVerified.CvalApi values pulled into the extraction closure by EngineApi.api_cv_range; they are
# declared in the extracted interface but are not Engine_core operations (not counted by api_exported_ops).
SIBLING_API_VALUES_IN_CLOSURE: tuple[str, ...] = ("api_iv_inject_range", "api_cv_inject_ival")

CONFIRMED_BUG_IDS: tuple[str, ...] = (
    "bug_stale_status_after_tuning_revert",
    "bug_alarmset_combine_noncanonical",
)

GATING_CATEGORIES: frozenset[str] = frozenset({"soundness", "crash", "precision_defect"})

# Measured with Print Assumptions on the offline build of Extract.v: theorems over Clight.eval_expr,
# CompCert floats or Mem.load depend on the 4 Stdlib.Reals axioms and nothing else.
REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "EvalExprs.b64_to_flt_eq_B2BSN",
        "EvalExprs.b32_to_flt_eq_B2BSN",
        "EvalExprs.b64_to_flt_of_bits",
        "EvalExprs.b32_to_flt_of_bits",
        "EvalExprs.engine_ev_expr_sound",
        "EvalExprs.engine_ev_expr_defined",
        "EvalExprs.engine_ev_lvalue_sound",
        "EvalExprs.engine_ev_cast_sound",
        "EvalExprs.engine_ev_reduce_sound",
        "EvalExprs.engine_eval_ops_sound",
        "EvalExprs.ev_progress_div_int",
        "EvalExprs.ev_progress_div_long",
        "EvalExprs.ev_progress_shift_int",
        "EvalExprs.ev_progress_shift_long",
        "EvalExprs.ev_progress_overflow_int",
        "EvalExprs.ev_progress_overflow_long",
        "EvalExprs.ev_progress_load",
        "EvalExprs.ev_progress_read_int32",
        "TransferStmt.transfer_stmt_wf",
        "TransferStmt.analyze_stmt_wf",
        "TransferStmt.transfer_Sset_sound",
        "TransferStmt.transfer_Sassign_sound",
        "TransferStmt.transfer_Sifthenelse_branch_sound",
        "TransferStmt.transfer_Ssequence_sound",
        "TransferStmt.transfer_Sloop_unfold",
        "EngineApi.mini_stmt_sugar",
        "EngineApi.api_transfer_stmt_wf",
        "EngineApi.api_analyze_wf",
        "EngineApi.api_transfer_set_sound",
        "EngineApi.api_transfer_assign_sound",
        "EngineApi.api_eval_expr_sound",
        "EngineApi.api_eval_expr_defined",
        "EngineApi.api_eval_lvalue_sound",
        "EngineApi.api_eval_cast_sound",
        "EngineApi.api_reduce_by_cond_sound",
        "ClightBridge.eval_expr_clight_sound",
        "ClightBridge.eval_expr_clight_defined",
        "ClightBridge.eval_expr_clight_sound_defined",
        "ClightBridge.eval_lvalue_clight_sound",
        "ClightBridge.sem_cast_clight_sound",
        "ClightBridge.bool_val_clight_reduce_sound",
        "ClightBridge.eval_expr_clight_no_alarm_progress_div",
        "ClightBridge.eval_expr_clight_no_alarm_progress_shift",
        "ClightBridge.eval_expr_clight_no_alarm_progress_read_int32",
        "ClightBridge.transfer_stmt_only_true_alarm_free",
        "ClightBridge.alarm_free_Sset_defined",
        "ClightBridge.alarm_free_Sassign_defined",
        "ClightBridge.exec_assign_clight_no_alarm_progress",
        "ClightBridge.exec_assign_clight_only_true_progress",
        "ClightBridge.alarm_free_supported",
    }
)

# Theorems over ClightBigstep.exec_stmt: the 4 Stdlib.Reals axioms plus the two parameters that CompCert
# 3.18 itself declares in compcert.common.Events (reached through exec_Sbuiltin / exec_Scall).
COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "TransferStmt.transfer_stmt_exec_sound",
        "TransferStmt.analyze_stmt_sound",
        "EngineApi.api_transfer_stmt_sound",
        "EngineApi.api_analyze_sound",
        "ClightBridge.exec_stmt_clight_sound",
        "ClightBridge.exec_stmt_clight_transfer_sound",
        "ClightBridge.exec_stmt_clight_normal_sound",
        "ClightBridge.exec_stmt_clight_break_sound",
        "ClightBridge.exec_stmt_clight_continue_sound",
        "ClightBridge.exec_stmt_clight_return_sound",
        "ClightBridge.exec_stmt_clight_bottom_unreachable",
        "ClightBridge.sloop_iterations_clight_sound",
        "ClightBridge.analyze_stmt_zero_alarm_safe",
        "ClightBridge.analyze_stmt_zero_alarm_safe_none",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "ClightBridge.eval_expr_clight_sound",
        "ClightBridge.eval_lvalue_clight_sound",
        "ClightBridge.exec_stmt_clight_sound",
        "ClightBridge.analyze_stmt_zero_alarm_safe",
        "ClightBridge.exec_assign_clight_no_alarm_progress",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# Direct references of the extracted code to OCaml / Zarith library values outside the shims: the
# realization of nat (Stdlib.succ) and the inherited cvalue-verified bit-level float conversions
# (IvalUnified.flt32_of_bits / flt64_of_bits via Stdlib.Int32 / Stdlib.Int64).  Zero Stdlib.ldexp or Q.*.
ALLOWED_DIRECT_RUNTIME_REFS: frozenset[str] = frozenset(
    {
        "Stdlib.succ",
        "Stdlib.Int32.shift_left",
        "Stdlib.Int32.logor",
        "Stdlib.Int32.float_of_bits",
        "Stdlib.Int64.shift_left",
        "Stdlib.Int64.logor",
        "Stdlib.Int64.float_of_bits",
    }
)

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ENGINE_ROCQ_IMAGE = "engine-rocq:local"
# The verify.sh job rebuilds the five sibling theories and the engine theory from scratch (EvalExprs.v
# alone is 5,102 lines); the run_diff.sh job compiles the 12,896-line extraction, runs six Eva analyses
# and four sanitizer builds. Measured on the development machine: about 85 s for the verify.sh test and
# 73 s for the run_diff.sh test. Generous margins for slower or loaded machines.
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 1800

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


def _mli_api_values() -> list[str]:
    mli = (ROCQ_DIR / "extracted" / "engine_diff_rocq.mli").read_text(encoding="utf-8")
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
    ml = (ROCQ_DIR / "extracted" / "engine_diff_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let api_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "engine_diff_rocq.ml does not define api_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _oracle_program_count() -> int:
    src = (DIFF_DIR / "c99_engine_oracle.c").read_text(encoding="utf-8")
    begins = re.findall(r"^/\* PROG-BEGIN id=(\d+) name=[A-Za-z0-9_]+ \*/$", src, re.M)
    ends = re.findall(r"^/\* PROG-END id=(\d+) \*/$", src, re.M)
    assert begins == ends, "PROG-BEGIN / PROG-END markers of c99_engine_oracle.c do not pair up"
    assert [int(i) for i in begins] == list(range(1, len(begins) + 1)), "program ids must be consecutive from 1"
    return len(begins)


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
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    # A unique name per job keeps parallel workers (pytest -n 2) and repeated runs from colliding.
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_cmd = ["docker", "create", "--network=none", "--name", name]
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
            timeout=300,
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
    """Validate all mandatory invariants of engine-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["status"] == "passed"
    assert rdata["gates_passed"] == len(rdata["gates"]) == 6
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["extraction_identical_to_committed"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["exported_operations_count"] == len(REQUIRED_ENGINE_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(ENGINE_V_FILES)
    assert sorted(lemmas_by_file) == sorted(ENGINE_V_FILES)

    theorem_count = rdata["theorem_count"]
    lemma_count = rdata["lemma_count"]
    total = rdata["total_proved_statements"]
    checked = rdata["assumptions_checked"]
    closed = rdata["closed_under_global_context_count"]
    reals = rdata["stdlib_reals_only_count"]
    reals_compcert = rdata["stdlib_reals_and_compcert_count"]
    for value in (theorem_count, lemma_count, total, checked, closed, reals, reals_compcert):
        assert isinstance(value, int)
    assert theorem_count == sum(theorems_by_file.values())
    assert lemma_count == sum(lemmas_by_file.values())
    assert total == theorem_count + lemma_count
    assert checked == theorem_count, "every Theorem must be under Print Assumptions"
    # Three classes: closed, Stdlib.Reals-only, and Stdlib.Reals plus CompCert's own two Events parameters.
    assert closed + reals + reals_compcert == checked
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)
    closed_names = rdata["closed_under_global_context_theorems"]
    reals_names = rdata["stdlib_reals_only_theorems"]
    reals_compcert_names = rdata["stdlib_reals_and_compcert_theorems"]
    assert len(closed_names) == closed and len(set(closed_names)) == closed
    assert set(reals_names) == REALS_ONLY_THEOREMS and len(reals_names) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & (REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS))
    # Every NegativeWitnesses and AlarmsetSpec theorem is closed.
    for closed_file in ("NegativeWitnesses", "AlarmsetSpec"):
        in_file = [t for t in closed_names if t.startswith(f"{closed_file}.")]
        assert len(in_file) == theorems_by_file[f"{closed_file}.v"], f"{closed_file}.v has non-closed theorems"

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, dict)
    assert sorted(witnesses) == sorted(CONFIRMED_BUG_IDS)
    for name, status in witnesses.items():
        assert status == "refuted", f"Negative witness {name} was not refuted (status={status!r})"

    details = rdata["negative_witness_details"]
    assert isinstance(details, dict) and sorted(details) == sorted(witnesses)
    for name, entry in details.items():
        assert entry["diff_report_id"] == name
        assert entry["refutations"], f"{name}: no refutation theorem"
        assert entry["fixed_theorems"], f"{name}: no fixed-spec theorem"

    preconditions = rdata["precondition_witnesses"]
    assert isinstance(preconditions, dict)
    for name, entry in preconditions.items():
        assert name.startswith("precond_") and entry["diff_report_id"] == name
        assert entry["theorems"], f"{name}: no theorem"

    diff_summary = rdata["diff_report"]
    assert diff_summary["status"] == "passed"
    assert diff_summary["frama_c_version"].startswith(("34.0~beta", "35.0~~dev"))
    assert sorted(diff_summary["known_bug_ids"]) == sorted(CONFIRMED_BUG_IDS)

    cc_bridge = rdata["clight_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["ClightBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["ClightBridge.v"]
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert sorted(rdata["extracted_files"]) == sorted(
        [
            "extracted/engine_core_rocq.ml",
            "extracted/engine_core_rocq.mli",
            "extracted/engine_diff_rocq.ml",
            "extracted/engine_diff_rocq.mli",
            *SHARED_SHIM_FILES,
        ]
    )


def _assert_catalog_entries(
    entries: list[dict[str, Any]], prefix: str, classes: set[str], categories: set[str]
) -> None:
    ids = [entry["bug_id"] for entry in entries]
    assert len(set(ids)) == len(ids), f"Duplicate catalog ids: {ids}"
    for entry in entries:
        bug_id = entry["bug_id"]
        assert bug_id.startswith(prefix), f"{bug_id} must start with {prefix!r}"
        assert entry["class"] in classes, f"{bug_id} has class {entry['class']}"
        assert entry["category"] in categories, f"{bug_id} has category {entry['category']}"
        assert entry["part"] in {"A", "B", "C"}, f"{bug_id} has part {entry['part']}"
        assert entry["engine_core_sound"] is True, f"{bug_id}: Engine_core not sound"
        assert entry["reproduced_live"] is True, f"{bug_id}: not reproduced live"
        assert isinstance(entry["attributed_events"], int) and entry["attributed_events"] >= 0
        for key in ("location", "description", "reproducer", "framac_out", "expected", "engine_core_out"):
            assert isinstance(entry[key], str) and entry[key], f"{bug_id}: empty {key}"


def _precision_total(precision: dict[str, Any]) -> int:
    keys = ("equal", "engine_core_tighter", "framac_tighter", "incomparable", "not_compared")
    return sum(int(precision.get(key, 0)) for key in keys)


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of engine-verified/diff/diff_report.json."""
    assert data["schema_version"] == 1
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"].startswith(("34.0~beta", "35.0~~dev"))
    assert data["ocaml_version"] == "5.5.2"
    assert data["engine_core_failure_samples"] == []
    assert data["framac_unexplained_samples"] == []

    config = data["config"]
    assert int(config["engine_core"]["api_exported_ops"]) == len(REQUIRED_ENGINE_OPS)
    assert config["eva_analyses"] == 2 * len(config["eva_configurations"])
    assert "ubsan+asan" in config["snippet_sanitizers"]

    oracle = data["oracle"]
    part_a = data["part_a_alarmset"]
    part_b = data["part_b_oracle_programs"]
    part_c = data["part_c_snippets"]
    for section in (oracle, part_a, part_b, part_c):
        assert isinstance(section, dict)

    # Part A: Alarmset API against the extracted api_as_* operations.
    a_engine = part_a["engine_core"]
    a_framac = part_a["framac"]
    assert part_a["cases"] > 0
    for key in ("wf_failures", "soundness_failures", "crashes", "law_failures"):
        assert a_engine[key] == 0, f"part A: Engine_core {key} = {a_engine[key]}"
    for key in ("soundness_failures", "crashes", "law_failures"):
        assert a_framac[key] == 0, f"part A: unattributed Frama-C {key} = {a_framac[key]}"
    assert a_framac["exceptions"] == a_framac["exceptions_attributed_to_precond_alarmset_combine_inconsistent"]
    assert (
        a_framac["precision_defects_attributed_to_bug_alarmset_combine_noncanonical"]
        == a_framac["is_empty_false_on_all_true_set"]
    )

    # Part B: the programs of the C99 engine oracle.
    programs = _oracle_program_count()
    b_engine = part_b["engine_core"]
    b_framac = part_b["framac"]
    assert oracle["programs"] == programs
    assert part_b["programs"] == programs
    assert part_b["records"] == oracle["records"]
    assert part_b["skipped_programs"] == []
    assert len(part_b["values"]) == programs
    assert b_engine["analyzed"] == programs and b_engine["skipped"] == 0
    for key in ("soundness_failures", "crashes", "timeouts"):
        assert b_engine[key] == 0, f"part B: Engine_core {key} = {b_engine[key]}"
    for key in ("soundness_failures", "crashes"):
        assert b_framac[key] == 0, f"part B: Frama-C {key} = {b_framac[key]}"
    assert b_engine["checks"] == b_framac["checks"]
    assert sum(b_engine["top_reasons"].values()) == b_engine["observed_variables_top"]
    assert _precision_total(part_b["precision"]) == b_engine["observed_variables"]
    by_group = part_b["precision_by_group"]
    for key in ("equal", "engine_core_tighter", "framac_tighter", "incomparable", "not_compared"):
        assert sum(group[key] for group in by_group.values()) == part_b["precision"][key]

    # Part C: seeded generated snippets.
    c_engine = part_c["engine_core"]
    c_framac = part_c["framac"]
    assert part_c["snippets"] == oracle["snippets"]
    assert part_c["runs"] == oracle["snippet_records"]
    assert sum(part_c["families"].values()) == part_c["snippets"]
    assert c_engine["analyzed"] == part_c["snippets"] and c_engine["skipped"] == {}
    for key in ("soundness_failures", "crashes", "timeouts"):
        assert c_engine[key] == 0, f"part C: Engine_core {key} = {c_engine[key]}"
    for key in (
        "value_failures",
        "reachability_failures",
        "missed_alarms",
        "proved_failing_assertions",
        "soundness_failures",
        "crashes",
    ):
        assert c_framac[key] == 0, f"part C: Frama-C {key} = {c_framac[key]}"
    assert _precision_total(part_c["precision"]) == c_engine["observed_variables"]

    # Catalogs.
    known_bugs = data["known_bugs"]
    _assert_catalog_entries(known_bugs, "bug_", {"known_bug"}, set(GATING_CATEGORIES))
    _assert_catalog_entries(data["design_assumptions"], "design_", {"design"}, {"design"})
    _assert_catalog_entries(data["documented_preconditions"], "precond_", {"precondition"}, {"precondition"})
    _assert_catalog_entries(data["rejected_candidates"], "cand_", {"rejected"}, {"rejected"})
    assert {entry["bug_id"] for entry in known_bugs} == set(CONFIRMED_BUG_IDS)

    attributed = {
        entry["bug_id"]: entry["attributed_events"]
        for key in ("known_bugs", "design_assumptions", "documented_preconditions")
        for entry in data[key]
    }
    assert (
        attributed["bug_alarmset_combine_noncanonical"]
        == a_framac["precision_defects_attributed_to_bug_alarmset_combine_noncanonical"]
    )
    assert attributed["precond_alarmset_combine_inconsistent"] == a_framac["exceptions"]


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in ENGINE_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/engine_core_rocq.ml",
        "rocq/extracted/engine_core_rocq.mli",
        "rocq/extracted/engine_diff_rocq.ml",
        "rocq/extracted/engine_diff_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_engine_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_engine_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_ENGINE_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(ENGINE_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name EngineVerified)" in dune_src
    assert " ".join(SIBLING_THEORIES) in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob")))
        or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under engine-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    for name in ("EngineTypes.v", "ClightBridge.v"):
        src = _rocq_source(name)
        assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", src), name
        assert re.search(r"From compcert\.common Require Import[^.]*\bMemory\b", src), name
        assert "From compcert.lib Require Import" in src, name
    for name in ENGINE_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr)\b", src, re.M)
        assert not redefined, f"{name} redefines Clight notions: {redefined}"


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing engine-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: engine-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Engine_core must only ship the three shared shims: {shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_model() -> None:
    engine_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    model_df = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in engine_df and b"LABEL" in model_df
    assert engine_df.split(b"LABEL", 1)[0] == model_df.split(b"LABEL", 1)[0], (
        "engine-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "model-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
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
    paths = [ROCQ_DIR / name for name in ENGINE_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in ENGINE_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in ENGINE_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in ENGINE_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert REALS_ONLY_THEOREMS <= theorems
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert not (REALS_ONLY_THEOREMS & COMPCERT_PARAM_THEOREMS)
    assert HEADLINE_THEOREMS <= theorems
    # Theorems of the discrete alarm-set layer and the negative witnesses never belong to an axiom class.
    axiom_classes = REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    for closed_file in ("AlarmsetSpec", "NegativeWitnesses"):
        leaked = sorted(t for t in axiom_classes if t.startswith(f"{closed_file}."))
        assert not leaked, f"{closed_file} theorems must be closed: {leaked}"
    # Every theorem whose statement mentions ClightBigstep.exec_stmt is in the CompCert-parameter class.
    for name in ENGINE_V_FILES:
        src = _rocq_source(name)
        for thm, statement in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", src, re.M | re.S):
            if "exec_stmt " in statement:
                assert f"{name[:-2]}.{thm}" in COMPCERT_PARAM_THEOREMS, f"{name}: {thm} is stated over exec_stmt"


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    core_ml = ROCQ_DIR / "extracted" / "engine_core_rocq.ml"
    core_mli = ROCQ_DIR / "extracted" / "engine_core_rocq.mli"
    diff_ml = ROCQ_DIR / "extracted" / "engine_diff_rocq.ml"
    diff_mli = ROCQ_DIR / "extracted" / "engine_diff_rocq.mli"
    for path in (core_ml, core_mli, diff_ml, diff_mli):
        code = _strip_ocaml_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
    for ml_path in (core_ml, diff_ml):
        ml_code = _strip_ocaml_comments(ml_path.read_text(encoding="utf-8"))
        unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes)\.", ml_code)))
        assert not unsafe, f"{ml_path.name} references runtime modules outside the pure core: {unsafe}"
        assert "Zarith_shim." in ml_code
    ml_code = _strip_ocaml_comments(diff_ml.read_text(encoding="utf-8"))
    assert "Float_shim." in ml_code
    direct = set(re.findall(r"\b(?:Stdlib|Q)\.[A-Za-z0-9_.]+", ml_code))
    assert direct == ALLOWED_DIRECT_RUNTIME_REFS, f"Unexpected direct runtime references: {sorted(direct)}"
    # Zero legacy Stdlib.ldexp / Q.* / B2BSN finite-float conversion or float pruning stubs.
    assert "Stdlib.ldexp" not in ml_code, "engine_diff_rocq.ml must not use Stdlib.ldexp"
    assert "Q.to_float" not in ml_code, "engine_diff_rocq.ml must not use Q.to_float"
    assert "Q.of_bigint" not in ml_code, "engine_diff_rocq.ml must not use Q.of_bigint"
    assert "Q.to_int" not in ml_code, "engine_diff_rocq.ml must not use Q.to_int"
    assert "Stdlib.Float.neg" not in ml_code, "engine_diff_rocq.ml must not use Stdlib.Float.neg"
    assert "b2BSN" not in ml_code, "Binary.B2BSN must be unreachable in engine_diff_rocq.ml"
    assert "(fun _ _ _ -> Float_shim.f_nan)" not in ml_code, "B754_finite stub must not appear"
    assert "(fun _ _ _ _ _ -> Float_shim.f_nan)" not in ml_code, "binary_float match stub must not appear"
    assert "bits_of_b64" in ml_code and "bits_of_b32" in ml_code, (
        "Expected Rocq-extracted Flocq Bits.bits_of_b64 / bits_of_b32 in engine_diff_rocq.ml"
    )


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_ENGINE_OPS) == 64
    assert len(set(REQUIRED_ENGINE_OPS)) == len(REQUIRED_ENGINE_OPS)
    mli_values = _mli_api_values()
    assert len(set(mli_values)) == len(mli_values)
    assert sorted(mli_values) == sorted(REQUIRED_ENGINE_OPS + SIBLING_API_VALUES_IN_CLOSURE)

    core_mli = (ROCQ_DIR / "extracted" / "engine_core_rocq.mli").read_text(encoding="utf-8")
    core_api_values = re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", core_mli, re.M)
    assert sorted(core_api_values) == sorted(FRAMAC_FACING_ENGINE_OPS)

    exported = _extracted_api_exported_ops()
    assert exported == len(REQUIRED_ENGINE_OPS)

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "engine_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for engine_core_rocq.ml"
    listed_core = re.findall(r"\bEngineApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert sorted(listed_core) == sorted(FRAMAC_FACING_ENGINE_OPS)

    extract_diff_src = _rocq_source("ExtractDiff.v")
    extraction_diff = re.search(r'Extraction "engine_diff_rocq\.ml"(.*?)\.\s*\Z', extract_diff_src, re.S)
    assert extraction_diff, "ExtractDiff.v has no Extraction command for engine_diff_rocq.ml"
    listed = re.findall(r"\bEngineApi\.(api_[A-Za-z0-9_]+)", extraction_diff.group(1))
    assert sorted(listed) == sorted((*REQUIRED_ENGINE_OPS, "api_exported_ops"))

    api_src = _rocq_source("EngineApi.v")
    m = re.search(r"Definition api_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported
    for op in SIBLING_API_VALUES_IN_CLOSURE:
        assert f"CvalApi.{op}" in api_src, f"{op} is expected to come from CvalueVerified.CvalApi"
        assert not re.search(rf"^\s*Definition\s+{op}\b", api_src, re.M)

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module E = Engine_diff_rocq" in probe_src
    for op in ("api_exported_ops", "api_analyze", "api_init_state", "api_as_combine", "api_as_find"):
        assert f"E.{op}" in probe_src, f"diff_probe.ml does not call E.{op}"

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rdata["exported_operations_count"] == exported
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert int(ddata["config"]["engine_core"]["api_exported_ops"]) == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rdata)

    for name in ENGINE_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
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
    assert all(k == v for k, v in witness_lines.items())


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 150
    assert data["part_a_alarmset"]["cases"] >= 10000
    assert data["oracle"]["records"] >= 10000
    assert data["oracle"]["snippet_records"] >= 10000
    assert data["part_b_oracle_programs"]["engine_core"]["checks"] >= 50000
    assert data["part_c_snippets"]["framac"]["checks"] >= 200000


@pytest.mark.unit
def test_bug_ids_match_negative_witnesses() -> None:
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"]}
    assert bug_ids == set(CONFIRMED_BUG_IDS)
    other_ids = [
        entry["bug_id"]
        for key in ("design_assumptions", "documented_preconditions", "rejected_candidates")
        for entry in ddata[key]
    ]
    assert not [bug_id for bug_id in other_ids if bug_id.startswith("bug_")], "bug_ ids belong to known_bugs only"
    assert len(set(other_ids) | bug_ids) == len(other_ids) + len(bug_ids), "catalog ids must be unique"

    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert set(witness_lines) == bug_ids, "WITNESS lines of NegativeWitnesses.v must be the known_bugs ids"
    assert set(witness_lines.values()) == bug_ids

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert bug_ids == set(rdata["negative_witnesses"])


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


def _stage_engine_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "engine-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_engine_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=ENGINE_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/engine-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/engine-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="engine-verified-rocq",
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
    stage = tmp_path / "engine-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="engine-verified-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)

    checked_in = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    for key in ("seed", "random_cases", "oracle"):
        assert data[key] == checked_in[key], f"Regenerated diff_report.json differs on {key}"
    for key in ("known_bugs", "design_assumptions", "documented_preconditions", "rejected_candidates"):
        assert [e["bug_id"] for e in data[key]] == [e["bug_id"] for e in checked_in[key]], f"catalog drift in {key}"
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert {entry["bug_id"] for entry in data["known_bugs"]} == set(rdata["negative_witnesses"])
