"""Host unit tests and Docker integration tests for equality-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EQUALITY_VERIFIED.md"

EQUALITY_V_FILES: tuple[str, ...] = (
    "EqTypes.v",
    "EqPartition.v",
    "EqDomain.v",
    "EqCexp.v",
    "EqApi.v",
    "EqCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

# The two extraction files: Extract.v (axiom audit, and the module Frama-C links) and ExtractDiff.v (the
# module the differential harness links). Neither states a theorem.
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")

CLOSED_ONLY_FILES: tuple[str, ...] = (
    "EqTypes.v",
    "EqPartition.v",
    "EqDomain.v",
    "EqCexp.v",
    "EqApi.v",
    "NegativeWitnesses.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "hptmap-verified",
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "HptmapVerified",
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml",)

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

REQUIRED_EQUALITY_OPS: tuple[str, ...] = (
    # 37 EqTypes operations (AST, order, hash, hooks, bit-level cval, dep_map)
    "api_ty_int",
    "api_ty_float",
    "api_ty_ptr",
    "api_econst_int",
    "api_econst_float",
    "api_elvar",
    "api_elmem",
    "api_eaddrof",
    "api_eunop",
    "api_ebinop",
    "api_ecast",
    "api_is_lval",
    "api_expr_ty",
    "api_expr_height",
    "api_expr_is_volatile",
    "api_scalar_ty_cmp",
    "api_scalar_ty_eqb",
    "api_sym_expr_cmp",
    "api_sym_expr_eqb",
    "api_sym_expr_hash",
    "api_zone_eqb",
    "api_ieee_neg_zero",
    "api_ieee_is_nan",
    "api_ieee_is_zero",
    "api_cval_c99_eq",
    "api_eq_hc_default",
    "api_mk_eq_hc_hooks",
    "api_dep_empty",
    "api_dep_bindings",
    "api_dep_find",
    "api_dep_add",
    "api_dep_add_hc",
    "api_dep_remove",
    "api_dep_remove_hc",
    "api_dep_join",
    "api_dep_join_hc",
    "api_expr_deps",
    # 41 EqPartition operations (12 eq_class + 29 eq_set / rev_index / *_hc / *_fast)
    "api_eq_pair",
    "api_eq_mem",
    "api_eq_add",
    "api_eq_remove",
    "api_eq_union",
    "api_eq_inter",
    "api_eq_intersects",
    "api_eq_subset",
    "api_eq_equal",
    "api_eq_filter",
    "api_eq_choose",
    "api_eq_cardinal",
    "api_eqs_empty",
    "api_eqs_is_empty",
    "api_eqs_find",
    "api_eqs_contains",
    "api_eqs_mem",
    "api_eqs_classes",
    "api_eqs_unite",
    "api_eqs_unite_hc",
    "api_eqs_union",
    "api_eqs_union_hc",
    "api_eqs_inter",
    "api_eqs_inter_hc",
    "api_eqs_subset",
    "api_eqs_subset_fast",
    "api_eqs_equal",
    "api_eqs_equal_fast",
    "api_eqs_remove_expr",
    "api_eqs_remove_expr_hc",
    "api_eqs_filter_exprs",
    "api_eqs_filter_exprs_hc",
    "api_eqs_kill_zone",
    "api_eqs_kill_zone_hc",
    "api_rev_empty",
    "api_rev_build",
    "api_rev_build_hc",
    "api_eqs_kill_zone_indexed",
    "api_eqs_kill_zone_indexed_hc",
    "api_eqs_cardinal",
    "api_eqs_choose",
    # 41 EqDomain operations (state accessors, lattice, transfer, scope/call, relate, *_hc)
    "api_state_make",
    "api_state_eqs",
    "api_state_deps",
    "api_state_modified",
    "api_state_rev",
    "api_eqd_empty",
    "api_eqd_top",
    "api_eqd_prune_empty_deps",
    "api_eqd_add_dep",
    "api_eqd_add_dep_hc",
    "api_eqd_is_included",
    "api_eqd_is_included_hc",
    "api_eqd_join",
    "api_eqd_join_hc",
    "api_eqd_widen",
    "api_eqd_widen_hc",
    "api_eqd_narrow",
    "api_eqd_narrow_hc",
    "api_eqd_concat",
    "api_eqd_concat_hc",
    "api_eqd_kill_zone",
    "api_eqd_kill_zone_hc",
    "api_eqd_assign",
    "api_eqd_assign_hc",
    "api_eqd_assume_eq",
    "api_eqd_assume_eq_hc",
    "api_eqd_find_equivalents",
    "api_eqd_substitute",
    "api_eqd_enter_scope",
    "api_eqd_enter_scope_hc",
    "api_eqd_leave_scope",
    "api_eqd_leave_scope_hc",
    "api_eqd_start_call",
    "api_eqd_start_call_hc",
    "api_eqd_finalize_call",
    "api_eqd_finalize_call_hc",
    "api_eqd_start_recursive_call",
    "api_eqd_start_recursive_call_hc",
    "api_eqd_finalize_recursive_call",
    "api_eqd_finalize_recursive_call_hc",
    "api_eqd_relate",
    # 6 EqCexp operations (verified C-expression encoder, #21/#117 guards, sentinels)
    "api_eq_sentinel",
    "api_eq_zone_of_vars",
    "api_eq_encode_cexp",
    "api_eq_encode_clval",
    "api_eq_register_deps",
    "api_eq_register_deps_hc",
    # 6 faithful upstream bug models (for differential testing & formal refutation)
    "api_eqd_kill_zone_upstream",
    "api_eqd_leave_scope_upstream",
    "api_eqd_finalize_call_upstream",
    "api_eqd_finalize_recursive_call_upstream",
    "api_eqs_union_upstream",
    "api_eqs_choose_upstream",
    # 7 decisions the verified-equality adapter took natively: join/widen/narrow shortcut on equal states,
    # kill then prune, enter/leave scope on an empty partition, assume on an encoded equality or the identity
    "api_eqd_join_fast_hc",
    "api_eqd_widen_fast_hc",
    "api_eqd_narrow_fast_hc",
    "api_eqd_kill_prune_hc",
    "api_eqd_enter_scope_fast_hc",
    "api_eqd_leave_scope_fast_hc",
    "api_eqd_assume_eq_hc_opt",
)

# The values of the extracted module that a Frama-C file names
# (dropin-integration/eva_plugins/verified_equality/verified_equality.ml), as qualified roots of
# rocq/Extract.v, extracted to equality_core_rocq.ml; the OCaml name of a root is the last component of its
# name. rocq/ExtractDiff.v extracts equality_diff_rocq.ml under the same directives: its 145 roots are the 7
# roots below that are not EqApi operations and the 138 operations of REQUIRED_EQUALITY_OPS that the
# differential harness runs, so every root of Extract.v is one of them.
FRAMA_C_FACING_ROOTS: tuple[str, ...] = (
    "EqTypes.unop_tag",
    "EqTypes.binop_tag",
    "MemoryZone.z_bottom",
    "MemoryZone.z_top",
    "EqApi.api_sym_expr_cmp",
    "EqApi.api_sym_expr_eqb",
    "EqApi.api_zone_eqb",
    "EqApi.api_mk_eq_hc_hooks",
    "EqApi.api_eqs_is_empty",
    "EqApi.api_eqs_find",
    "EqApi.api_eqs_classes",
    "EqApi.api_eqd_empty",
    "EqApi.api_eqd_top",
    "EqApi.api_eqd_prune_empty_deps",
    "EqApi.api_eqd_is_included_hc",
    "EqApi.api_eqd_assign_hc",
    "EqApi.api_eqd_find_equivalents",
    "EqApi.api_eqd_start_call_hc",
    "EqApi.api_eqd_finalize_call_hc",
    "EqApi.api_eqd_start_recursive_call_hc",
    "EqApi.api_eqd_finalize_recursive_call_hc",
    "EqApi.api_eqd_relate",
    "EqApi.api_eq_zone_of_vars",
    "EqApi.api_eq_encode_cexp",
    "EqApi.api_eq_encode_clval",
    "EqApi.api_eq_register_deps_hc",
    "EqApi.api_eqd_join_fast_hc",
    "EqApi.api_eqd_widen_fast_hc",
    "EqApi.api_eqd_narrow_fast_hc",
    "EqApi.api_eqd_kill_prune_hc",
    "EqApi.api_eqd_enter_scope_fast_hc",
    "EqApi.api_eqd_leave_scope_fast_hc",
    "EqApi.api_eqd_assume_eq_hc_opt",
)
FRAMA_C_FACING_VALUES: tuple[str, ...] = tuple(root.rsplit(".", 1)[1] for root in FRAMA_C_FACING_ROOTS)
NON_API_CORE_ROOTS: tuple[str, ...] = (
    "EqTypes.unop_tag",
    "EqTypes.binop_tag",
    "IntIntervals.insert_itv",
    "IntIntervals.itv_of_list",
    "MemoryZone.z_bottom",
    "MemoryZone.z_top",
    "MemoryZone.z_join",
)

EXTRACTED_MODULES: tuple[str, ...] = ("equality_core_rocq", "equality_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

UPSTREAM_VARIANT_OPS: tuple[str, ...] = (
    "api_eqd_kill_zone_upstream",
    "api_eqd_leave_scope_upstream",
    "api_eqd_finalize_call_upstream",
    "api_eqd_finalize_recursive_call_upstream",
    "api_eqs_union_upstream",
    "api_eqs_choose_upstream",
)

CONFIRMED_LIVE_C_DEFECT_IDS: tuple[str, ...] = (
    "live_addr_index_stale",
    "live_addr_field_stale",
    "live_startof_stale",
    "live_rec_unscope_modified_zone",
)

WITNESS_CATALOGUE: dict[str, tuple[str, str, str | None]] = {
    "stale_addrof_kill": ("bug", "equality.ml:248-252,hcexprs.ml:64-67,136-137", "live_addr_index_stale"),
    "recursive_unscope_diff": (
        "bug",
        "equality_domain.ml:261-265,282-288,501-515",
        "live_rec_unscope_modified_zone",
    ),
    "union_partition_corrupt": ("bug", "equality.ml:320-330", "union_breaks_partition_invariant"),
    "choose_empty_dep_only": ("bug", "equality.ml:359-360", "choose_returns_empty_and_crashes_mem"),
    "float_signed_zero_eq": ("precond", "equality_domain.ml:298-302", None),
    "volatile_non_equality": ("precond", "equality_domain.ml:386-400", None),
    "recursive_subst_finalize": ("bug", "equality_domain.ml:480-515", "dropin_181_rec_substitution"),
}

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design", "precond", "cand"})

REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "EqCompCertBridge.cval_to_val_of_val_to_cval_int32",
        "EqCompCertBridge.cval_to_val_of_val_to_cval_int64",
        "EqCompCertBridge.cval_to_val_of_val_to_cval_float",
        "EqCompCertBridge.cval_to_val_of_val_to_cval_single",
        "EqCompCertBridge.cval_to_val_of_val_to_cval_ptr",
        "EqCompCertBridge.val_to_cval_of_cval_to_val_float",
        "EqCompCertBridge.val_to_cval_of_cval_to_val_single",
        "EqCompCertBridge.cval_to_val_roundtrip",
        "EqCompCertBridge.val_to_cval_injective",
        "EqCompCertBridge.tr_clight_const_float_agree",
        "EqCompCertBridge.tr_clight_const_single_agree",
        "EqCompCertBridge.float_sem_cmp_neg_zero_pos_zero_true",
        "EqCompCertBridge.float32_sem_cmp_neg_zero_pos_zero_true",
        "EqCompCertBridge.bridge_sem_cmp_eq_sound",
        "EqCompCertBridge.bridge_eval_oeq_true_sound",
        "EqCompCertBridge.eval_expr_det",
        "EqCompCertBridge.eval_lvalue_det",
        "EqCompCertBridge.mem_load_store_disjoint",
        "EqCompCertBridge.eval_expr_store_iff",
        "EqCompCertBridge.eval_expr_set_temp_iff",
    }
)

COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "EqCompCertBridge.bridge_sassign_sound",
        "EqCompCertBridge.bridge_stmt_sskip",
        "EqCompCertBridge.bridge_stmt_sbreak",
        "EqCompCertBridge.bridge_stmt_scontinue",
        "EqCompCertBridge.bridge_stmt_sset",
        "EqCompCertBridge.bridge_stmt_sassign",
        "EqCompCertBridge.bridge_stmt_ssequence",
        "EqCompCertBridge.bridge_stmt_sifthenelse",
        "EqCompCertBridge.bridge_stmt_sifthenelse_oeq",
        "EqCompCertBridge.bridge_stmt_sloop",
        "EqCompCertBridge.bridge_example1_transitive_eq",
        "EqCompCertBridge.bridge_example2_memory_sassign",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "EqTypes.cval_c99_eq_bit_eq_safe",
        "EqTypes.eval_sym_expr_frame",
        "EqPartition.eqs_unite_wf",
        "EqPartition.eqs_unite_sound",
        "EqPartition.eqs_union_wf",
        "EqPartition.eqs_union_sound",
        "EqPartition.eqs_inter_wf",
        "EqPartition.eqs_inter_sound_l",
        "EqPartition.eqs_inter_sound_r",
        "EqPartition.eqs_kill_zone_sound",
        "EqPartition.eqs_kill_zone_indexed_hc_eq",
        "EqPartition.eqs_kill_zone_indexed_hc_sound",
        "EqDomain.eqd_kill_zone_sound",
        "EqDomain.eqd_assign_sound",
        "EqDomain.eqd_assume_eq_sound",
        "EqDomain.eqd_leave_scope_sound",
        "EqDomain.eqd_finalize_call_sound",
        "EqApi.api_eqd_kill_zone_sound",
        "EqApi.api_eqd_assign_sound",
        "EqApi.api_eqd_assume_eq_sound",
        "EqApi.api_eqd_finalize_call_sound",
        "EqCompCertBridge.bridge_sem_cmp_eq_sound",
        "EqCompCertBridge.bridge_sassign_sound",
        "EqCompCertBridge.bridge_stmt_sifthenelse_oeq",
        "EqCompCertBridge.bridge_example1_transitive_eq",
        "EqCompCertBridge.bridge_example2_memory_sassign",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

EXTRACTED_ZARITH_NAMES: frozenset[str] = frozenset(
    {
        "z",
        "z_2p",
        "z_2p1",
        "z_add",
        "z_compare",
        "z_double",
        "z_eqb",
        "z_land",
        "z_leb",
        "z_log2",
        "z_ltb",
        "z_lxor",
        "z_max",
        "z_min",
        "z_mul",
        "z_n_case",
        "z_one",
        "z_opp",
        "z_pos_case",
        "z_pred_double",
        "z_shiftl",
        "z_shiftr",
        "z_sub",
        "z_zero",
    }
)

INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun _ _ -> assert false)",
    "(fun a -> (a, a))",
    "(fun _ _ p -> p)",
    "(fun _ x _ -> x)",
    "(fun _ -> 0)",
)

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
EQUALITY_ROCQ_IMAGE = "equality-rocq:local"
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 3600
DOCKER_CP_ATTEMPTS = 3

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


def _rocq_source(name: str) -> str:
    return _strip_ocaml_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _fmt(value: int) -> str:
    """A figure as the Markdown documents write it: thousands separators, in backticks."""
    return f"`{value:,}`"


def _load_rocq_report() -> dict[str, Any]:
    data = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _load_diff_report() -> dict[str, Any]:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _mli_api_values(module: str = "equality_diff_rocq") -> list[str]:
    mli = (ROCQ_DIR / "extracted" / f"{module}.mli").read_text(encoding="utf-8")
    return re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", mli, re.M)


def _extraction_roots(name: str) -> list[str]:
    """The roots of the Extraction command that ends a .v file (qualified names included)."""
    text = _rocq_source(name)
    commands = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    assert len(commands) == 1, f"{name}: exactly one Extraction command expected"
    body = text[text.index(commands[0]) + len(commands[0]) :].strip()
    assert body.endswith("."), f"{name}: the Extraction command must end the file"
    return body[:-1].split()


def _witness_lines() -> dict[str, tuple[str, str, str | None]]:
    """The machine-readable WITNESS lines of the header of NegativeWitnesses.v."""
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
    """docker cp with a bounded number of retries (the copy is idempotent)."""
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
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_args = ["create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_args.extend(["--entrypoint", entrypoint])
    if env:
        for key, val in env.items():
            create_args.extend(["-e", f"{key}={val}"])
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
    """Validate all mandatory invariants of equality-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["tool"] == "rocq"
    assert rdata["status"] == "passed"
    assert rdata["gates"] == list(GATE_NAMES)
    assert rdata["gates_passed"] == len(GATE_NAMES) == 6
    assert rdata["ocaml_version"] == "5.5.2"
    assert "9.2" in rdata["rocq_version"]
    assert rdata["admitted_count"] == 0
    for flag in (
        "zero_custom_axioms",
        "zero_axioms_core",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "zero_float_primitives",
        "zarith_shim_identical_to_fval",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rdata[flag] is True, f"rocq_report.json: {flag} is not true"
    assert rdata["unexpected_axioms"] == []
    # The roots of ExtractDiff.v: the 138 EqApi operations and the 7 other roots of Extract.v.
    assert rdata["exported_operations_count"] == len(REQUIRED_EQUALITY_OPS) + len(NON_API_CORE_ROOTS) == 145
    assert rdata["diff_harness_operations"] == len(REQUIRED_EQUALITY_OPS) + len(NON_API_CORE_ROOTS) == 145
    assert rdata["frama_c_facing_operations"] == len(FRAMA_C_FACING_VALUES) == 33
    assert rdata["extraction_directives_identical"] is True
    assert isinstance(rdata["extraction_directive_count"], int) and rdata["extraction_directive_count"] > 0
    blocks = rdata["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)
    assert isinstance(rdata["equality_build_warning_count"], int) and rdata["equality_build_warning_count"] >= 0

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(EQUALITY_V_FILES)
    assert sorted(lemmas_by_file) == sorted(EQUALITY_V_FILES)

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
    assert closed + reals + reals_compcert == checked

    closed_names = rdata["closed_under_global_context_theorems"]
    reals_names = rdata["stdlib_reals_only_theorems"]
    reals_compcert_names = rdata["stdlib_reals_and_compcert_theorems"]
    assert len(closed_names) == closed and len(set(closed_names)) == closed
    assert set(reals_names) == REALS_ONLY_THEOREMS and len(reals_names) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & (REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS))

    max_class = rdata["assumption_file_max_class"]
    by_file = rdata["assumption_class_counts_by_file"]
    for name in CLOSED_ONLY_FILES:
        assert max_class[name] == "closed", f"{name} may hold non-closed theorems"
        if theorems_by_file[name]:
            assert by_file[name] == {"closed": theorems_by_file[name], "reals": 0, "reals_compcert": 0}, name
        in_file = [t for t in closed_names if t.startswith(f"{name[:-2]}.")]
        assert len(in_file) == theorems_by_file[name], f"{name} has non-closed theorems"
    assert max_class["EqCompCertBridge.v"] == "reals_compcert"
    bridge_counts = by_file["EqCompCertBridge.v"]
    assert bridge_counts["reals"] == reals and bridge_counts["reals_compcert"] == reals_compcert
    assert sum(bridge_counts.values()) == theorems_by_file["EqCompCertBridge.v"]
    assert sum(counts["closed"] for counts in by_file.values()) == closed

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, list)
    assert rdata["negative_witness_count"] == len(witnesses) == len(WITNESS_CATALOGUE)
    assert set(rdata["negative_witness_classes"]) == WITNESS_CLASSES
    ids_by_class: dict[str, list[str]] = {cls: [] for cls in sorted(WITNESS_CLASSES)}
    for entry in witnesses:
        stem = entry["stem"]
        cls, lines, diff_id = WITNESS_CATALOGUE[stem]
        assert entry["classification"] == cls, f"{stem}: classification {entry['classification']}"
        assert entry["id"] == f"{cls}_{stem}"
        assert entry["upstream_lines"] == lines
        assert entry["diff_report_id"] == diff_id
        assert entry["refutations"], f"{stem}: no refutation theorem"
        assert entry["fixed_theorems"], f"{stem}: no fixed-spec theorem"
        for thm in entry["refutations"]:
            assert thm.startswith(f"refute_{stem}"), thm
        for thm in entry["fixed_theorems"]:
            assert thm.startswith(f"fixed_{stem}") and thm.endswith("_satisfies_spec"), thm
        for thm in entry["companions"]:
            assert thm.startswith(f"companion_{stem}_"), thm
        if cls == "bug":
            expected_live = "confirmed_live_dropin" if (diff_id or "").startswith("dropin_") else "confirmed_live"
            assert entry["live_status"] == expected_live, f"{stem}: bug entry must be confirmed live"
        else:
            assert entry["live_status"] == "no_diff_report_entry"
        ids_by_class[cls].append(entry["id"])
    assert {cls: sorted(ids) for cls, ids in rdata["negative_witness_ids_by_class"].items()} == {
        cls: sorted(ids) for cls, ids in ids_by_class.items()
    }

    diff_summary = rdata["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed"
    assert diff_summary["oracle_programs"] == 84
    assert rdata["notes"] == []

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["EqCompCertBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["EqCompCertBridge.v"]
    assert cc_bridge["closed_count"] == bridge_counts["closed"]
    assert cc_bridge["stdlib_reals_only_count"] == reals
    assert cc_bridge["stdlib_reals_and_compcert_count"] == reals_compcert
    assert set(cc_bridge["compcert_parameter_theorems"]) == COMPCERT_PARAM_THEOREMS
    assert set(cc_bridge["theorems_naming_exec_stmt_in_statement"]) <= COMPCERT_PARAM_THEOREMS
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]
    assert sorted(rdata["extracted_files"]) == sorted(
        [*(f"extracted/{name}" for name in EXTRACTED_FILES), *SHARED_SHIM_FILES]
    )


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of equality-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["oracle_programs"] == 84

    part_b = data["part_b_oracle"]
    by_run = {entry["run"]: entry for entry in part_b}
    assert set(by_run) == {"oracle_cvalue", "oracle_eq_formals", "oracle_eq_all", "oracle_eq_none"}
    ctrl = by_run["oracle_cvalue"]
    assert ctrl["checks"] == 8009
    assert ctrl["missing_points"] == 0 and ctrl["value_misses"] == 0 and ctrl["affected_programs"] == []
    for eq_run in ("oracle_eq_formals", "oracle_eq_all", "oracle_eq_none"):
        assert by_run[eq_run]["checks"] == 8009
        assert by_run[eq_run]["affected_programs"], f"{eq_run}: expected live soundness defects"

    part_c = data["part_c_snippets"]
    c_by_run = {entry["run"]: entry for entry in part_c}
    assert set(c_by_run) == {"snip_cvalue", "snip_eq_formals", "snip_eq_all", "snip_eq_none"}
    for entry in part_c:
        assert entry["checks"] == 10000
        assert entry["misses"] == 0 and entry["ub_dropped"] == 0 and entry["missed_snippets"] == []

    live = data["live_defects"]
    assert [entry["id"] for entry in live] == list(CONFIRMED_LIVE_C_DEFECT_IDS)
    for entry in live:
        assert entry["reproduced_with_equality"] is True
        assert entry["cvalue_control_sound"] is True

    part_d = data["part_d_direct_ocaml"]
    assert part_d["algebraic_law_checks"] == 2200
    assert part_d["algebraic_law_failures"] == 0
    assert part_d["union_randomized_bug_hits"] > 0
    assert part_d["union_breaks_partition_invariant"] is True
    assert part_d["choose_returns_empty_and_crashes_mem"] is True
    assert part_d["subset_equal_cache_poisoned"] is False

    part_e = data["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    for flag in (
        "bug1_addrof_verified_fixed",
        "bug1_addrof_upstream_reproduced",
        "bug2_rec_unscope_verified_fixed",
        "bug2_rec_unscope_upstream_reproduced",
        "bug3_union_partition_verified_fixed",
        "bug3_union_partition_upstream_reproduced",
        "bug4_choose_empty_verified_fixed",
        "bug4_choose_empty_upstream_reproduced",
        "precondition_guards_ok",
    ):
        assert part_e[flag] is True, f"part_e_extracted_core: {flag} is not true"
    assert part_e["partition_law_checks"] == 4200
    assert part_e["partition_law_failures"] == 0
    assert part_e["concrete_soundness_checks"] == 6000
    assert part_e["concrete_soundness_failures"] == 0


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in EQUALITY_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        *(f"rocq/extracted/{name}" for name in EXTRACTED_FILES),
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_equality_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_equality_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_EQUALITY_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(EQUALITY_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == sorted(EXTRACTED_FILES), f"Unexpected files in extracted/: {extracted}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name EqualityVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    build_suffixes = (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".aux")
    ocaml_suffixes = (".cmi", ".cmx", ".cmo", ".o", ".cmxs")
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith(build_suffixes + ocaml_suffixes)) or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under equality-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge = _rocq_source("EqCompCertBridge.v")
    assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", bridge)
    assert re.search(r"From compcert\.common Require Import[^.]*\bValues\b[^.]*\bMemory\b", bridge)
    assert re.search(r"From compcert\.lib Require Import[^.]*\bIntegers\b[^.]*\bFloats\b", bridge)
    for name in EQUALITY_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(
            r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome|val)\b", src, re.M
        )
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"
        if name not in ("EqCompCertBridge.v", *EXTRACTION_V_FILES):
            assert "compcert" not in src, f"{name} must not depend on CompCert"


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    imported: set[str] = set()
    for name in EQUALITY_V_FILES:
        imported.update(re.findall(r"^From\s+(\w+Verified)\s+Require", _rocq_source(name), re.M))
    assert imported == {
        "EqualityVerified",
        "HptmapVerified",
        "IvalVerified",
        "ModelVerified",
        "OffsetmapVerified",
    }, sorted(imported)
    types_src = _rocq_source("EqTypes.v")
    assert "From ModelVerified Require Import ModelTypes MemoryZone." in types_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing equality-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: equality-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Equality_core ships the Zarith shim only: {shims}"
    assert _load_rocq_report()["zarith_shim_sha256"] == _sha256(ROCQ_DIR / "zarith_shim.ml")


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    eq_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in eq_df and b"LABEL" in engine_df
    assert eq_df.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "equality-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"Equality_core" in eq_df.split(b"LABEL", 1)[1]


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
    paths = [ROCQ_DIR / name for name in EQUALITY_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in EQUALITY_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in EQUALITY_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in EQUALITY_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    for name in EXTRACTION_V_FILES:
        assert not _theorem_names(name) and not _lemma_names(name), f"{name} must not state theorems"
    assert "Print Assumptions" not in _rocq_source("ExtractDiff.v"), "the axiom audit belongs to Extract.v"
    assert REALS_ONLY_THEOREMS <= theorems
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert not (REALS_ONLY_THEOREMS & COMPCERT_PARAM_THEOREMS)
    assert HEADLINE_THEOREMS <= theorems, sorted(HEADLINE_THEOREMS - theorems)
    axiom_classes = REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    leaked = sorted(t for t in axiom_classes if not t.startswith("EqCompCertBridge."))
    assert not leaked, f"theorems outside the bridge must be closed: {leaked}"

    raw = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    header = "\n".join(raw.splitlines()[8:16])
    total = 0
    for name in EQUALITY_V_FILES:
        if name in EXTRACTION_V_FILES:
            continue
        count = len(_theorem_names(name))
        total += count
        assert f"{name[:-2]} ({count})" in header, f"Extract.v header: stale theorem count for {name}"
    assert f"= {total} theorems" in header
    assert total == len(theorems) == 323


@pytest.mark.unit
@pytest.mark.parametrize("module", EXTRACTED_MODULES)
def test_extracted_ocaml_hygiene(module: str) -> None:
    extracted_ml = ROCQ_DIR / "extracted" / f"{module}.ml"
    extracted_mli = ROCQ_DIR / "extracted" / f"{module}.mli"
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
    zarith_names = set(re.findall(r"\bZarith_shim\.([A-Za-z0-9_]+)", ml_code))
    stdlib_names = set(re.findall(r"\bStdlib\.[A-Za-z_.]+", ml_code))
    # The module Frama-C links holds a subset of the definitions of the harness module (verify.sh gate 4).
    if module == "equality_diff_rocq":
        assert zarith_names == EXTRACTED_ZARITH_NAMES
        assert stdlib_names == {"Stdlib.succ"}
    else:
        assert zarith_names <= EXTRACTED_ZARITH_NAMES
        assert stdlib_names <= {"Stdlib.succ"}
    used_modules = set(re.findall(r"\b([A-Z][A-Za-z0-9_]*)\.[a-z_]", ml_code)) - {"Stdlib", "Zarith_shim"}
    # Top-level and nested modules, and the parameters of the Stdlib FMapAVL
    # functors (the dependency maps are FMapAVL.Make(SymExprOT)).
    defined_modules = set(re.findall(r"^\s*module ([A-Z][A-Za-z0-9_]*) =", ml_code, re.M))
    defined_modules |= set(re.findall(r"\bfunctor \(([A-Z][A-Za-z0-9_]*):", ml_code))
    assert used_modules <= defined_modules, f"modules used but not defined here: {used_modules - defined_modules}"

    for stub in INEXACT_EXTRACTION_STUBS:
        assert stub not in ml_code, f"inexact extraction stub {stub} reached the extracted code"

    rdata = _load_rocq_report()
    assert sorted(rdata["extracted_sha256"]) == sorted(f"extracted/{name}" for name in EXTRACTED_FILES)
    assert rdata["extracted_sha256"][f"extracted/{module}.ml"] == _sha256(extracted_ml), (
        "the committed extraction is not the one verify.sh audited"
    )
    assert rdata["extracted_sha256"][f"extracted/{module}.mli"] == _sha256(extracted_mli), (
        "the committed extraction is not the one verify.sh audited"
    )


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_EQUALITY_OPS) == 138
    assert len(set(REQUIRED_EQUALITY_OPS)) == len(REQUIRED_EQUALITY_OPS)
    assert set(UPSTREAM_VARIANT_OPS) <= set(REQUIRED_EQUALITY_OPS)
    assert sorted(op for op in REQUIRED_EQUALITY_OPS if op.endswith("_upstream")) == sorted(UPSTREAM_VARIANT_OPS)

    mli_values = _mli_api_values()
    assert len(set(mli_values)) == len(mli_values)
    assert sorted(mli_values) == sorted(REQUIRED_EQUALITY_OPS)

    extract_src = _rocq_source("ExtractDiff.v")
    extraction = re.search(r'Extraction "equality_diff_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "ExtractDiff.v has no Extraction command for equality_diff_rocq.ml"
    listed = re.findall(r"\bEqApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert listed == list(REQUIRED_EQUALITY_OPS), "Extraction command and REQUIRED_EQUALITY_OPS differ"
    others = [x for x in extraction.group(1).split() if not x.startswith("EqApi.")]
    assert others == list(NON_API_CORE_ROOTS), f"the Extraction command lists other non-API values: {others}"

    api_src = _rocq_source("EqApi.v")
    defined = re.findall(r"^\s*Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    assert defined == list(REQUIRED_EQUALITY_OPS)
    api_theorems = set(_theorem_names("EqApi.v"))
    for op in UPSTREAM_VARIANT_OPS:
        assert f"{op}_sound" not in api_theorems, f"{op} must not carry a soundness theorem"

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module EC = Equality_diff_rocq" in probe_src
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    run_diff_code = "\n".join(line for line in run_diff.splitlines() if not line.lstrip().startswith("#"))
    assert "equality_diff_rocq" in run_diff_code
    assert "equality_core_rocq" not in run_diff_code, "the differential harness links equality_diff_rocq"

    # The exported operations are the roots of ExtractDiff.v: these api_* values and the 7 other roots of
    # Extract.v.
    assert _load_rocq_report()["exported_operations_count"] == len(mli_values) + len(NON_API_CORE_ROOTS)


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v")
    diff = _extraction_roots("ExtractDiff.v")
    assert core == list(FRAMA_C_FACING_ROOTS)
    assert len(core) == len(set(core)) == len(FRAMA_C_FACING_VALUES) == 33
    assert diff == [*NON_API_CORE_ROOTS, *(f"EqApi.{op}" for op in REQUIRED_EQUALITY_OPS)]
    assert len(diff) == len(set(diff)) == 145
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too).
    assert set(core) <= set(diff)

    # Extract.v names exactly the values of the extracted module that the adapter names (C.<x> where
    # C = Equality_core_rocq), and the core interface declares every name the adapter uses: values,
    # types, constructors and record fields.
    adapter = (
        REPO_ROOT / "dropin-integration" / "eva_plugins" / "verified_equality" / "verified_equality.ml"
    ).read_text(encoding="utf-8")
    assert "module C = Equality_core_rocq" in adapter
    used = set(re.findall(r"(?<![A-Za-z0-9_.])C\.([A-Za-z_][A-Za-z0-9_']*)", _strip_ocaml_comments(adapter)))
    core_mli = (ROCQ_DIR / "extracted" / "equality_core_rocq.mli").read_text(encoding="utf-8")
    values = set(re.findall(r"^val ([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
    assert {n for n in used if n in values} == set(FRAMA_C_FACING_VALUES)
    assert set(FRAMA_C_FACING_VALUES) <= values, sorted(set(FRAMA_C_FACING_VALUES) - values)
    types = set(re.findall(r"^(?:type|and)\s+(?:'[a-z]+\s+|\([^)]*\)\s+)?([a-z_][A-Za-z0-9_']*)", core_mli, re.M))
    constructors = set(re.findall(r"(?:\||=)\s*([A-Z][A-Za-z0-9_']*)\b", core_mli))
    fields = set(re.findall(r"(?:\{|;)\s*([a-z_][A-Za-z0-9_']*)\s*:", core_mli))
    undeclared = sorted(n for n in used if not (n in constructors if n[0].isupper() else n in values | types | fields))
    assert not undeclared, f"names the adapter uses that equality_core_rocq.mli does not declare: {undeclared}"

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too).
    def directives(name: str) -> list[str]:
        sentences = [" ".join(x.split()) for x in re.split(r"\.\s*\n", _rocq_source(name))]
        return [x for x in sentences if x.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

    assert directives("Extract.v") and directives("Extract.v") == directives("ExtractDiff.v")


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)

    for name in EQUALITY_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    assert rdata["theorem_count"] == 323
    assert rdata["lemma_count"] == 236
    assert rdata["total_proved_statements"] == 559
    assert rdata["closed_under_global_context_count"] == 291
    assert rdata["stdlib_reals_only_count"] == 20
    assert rdata["stdlib_reals_and_compcert_count"] == 12
    assert rdata["theorems_by_file"]["NegativeWitnesses.v"] == 17

    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    named: set[str] = set()
    for entry in rdata["negative_witnesses"]:
        for thm in entry["refutations"] + entry["fixed_theorems"] + entry["companions"]:
            assert thm in nw_theorems, f"{entry['id']}: {thm} is not a Theorem of NegativeWitnesses.v"
            assert thm not in named, f"{thm} belongs to two entries"
            named.add(thm)
    assert named == nw_theorems, f"theorems outside every entry: {sorted(nw_theorems - named)}"

    nw_src = _rocq_source("NegativeWitnesses.v")
    statements = dict(re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", nw_src, re.M | re.S))
    for thm, statement in statements.items():
        if thm.startswith("refute_"):
            assert statement.lstrip().startswith("~"), f"{thm} is not stated as a negation"
        if thm.startswith("fixed_"):
            assert not statement.lstrip().startswith("~"), f"{thm} is stated as a negation"


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_diff_report()
    _assert_diff_report_valid(data)


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    witness_lines = _witness_lines()
    assert witness_lines == WITNESS_CATALOGUE

    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    report_entries = {entry["stem"]: entry for entry in rdata["negative_witnesses"]}
    assert sorted(report_entries) == sorted(witness_lines)

    live_ids = {entry["id"] for entry in ddata["live_defects"]}
    part_d = ddata["part_d_direct_ocaml"]
    if part_d.get("union_breaks_partition_invariant"):
        live_ids.add("union_breaks_partition_invariant")
    if part_d.get("choose_returns_empty_and_crashes_mem"):
        live_ids.add("choose_returns_empty_and_crashes_mem")

    for stem, (cls, lines, diff_id) in witness_lines.items():
        assert cls in WITNESS_CLASSES
        entry = report_entries[stem]
        assert (entry["classification"], entry["upstream_lines"], entry["diff_report_id"]) == (cls, lines, diff_id)
        if cls == "bug":
            assert diff_id is not None and (diff_id.startswith("dropin_") or diff_id in live_ids), (
                f"{stem}: bug entry not confirmed live"
            )
        else:
            assert diff_id is None


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")

    figures: dict[str, int] = {
        "theorems": rdata["theorem_count"],
        "lemmas": rdata["lemma_count"],
        "proved statements": rdata["total_proved_statements"],
        "closed theorems": rdata["closed_under_global_context_count"],
        "Reals-only theorems": rdata["stdlib_reals_only_count"],
        "CompCert-parameter theorems": rdata["stdlib_reals_and_compcert_count"],
        "Rocq LoC": rdata["rocq_loc_total"],
        "bridge theorems": rdata["compcert_bridge"]["bridge_theorem_count"],
        "extracted core .ml LoC": rdata["ocaml_loc"]["extracted/equality_core_rocq.ml"],
        "extracted core .mli LoC": rdata["ocaml_loc"]["extracted/equality_core_rocq.mli"],
        "extracted diff .ml LoC": rdata["ocaml_loc"]["extracted/equality_diff_rocq.ml"],
        "extracted diff .mli LoC": rdata["ocaml_loc"]["extracted/equality_diff_rocq.mli"],
        "oracle programs": ddata["oracle_programs"],
        "direct OCaml law checks": ddata["part_d_direct_ocaml"]["algebraic_law_checks"],
        "part E partition law checks": ddata["part_e_extracted_core"]["partition_law_checks"],
        "part E concrete soundness checks": ddata["part_e_extracted_core"]["concrete_soundness_checks"],
    }
    for label, value in figures.items():
        assert _fmt(value) in readme, f"README.md does not give the {label} figure {_fmt(value)}"
    for label in (
        "theorems",
        "closed theorems",
        "Rocq LoC",
        "oracle programs",
        "part E partition law checks",
        "part E concrete soundness checks",
    ):
        assert _fmt(figures[label]) in tcb, f"TCB_AUDIT.md does not give the {label} figure"
        assert plan.strip(), "PLAN_EQUALITY_VERIFIED.md missing"
    for name in EQUALITY_V_FILES:
        row = f"| [`./rocq/{name}`](./rocq/{name}) | {rdata['rocq_loc_by_file'][name]:,} | "
        row += f"{rdata['theorems_by_file'][name]} | {rdata['lemmas_by_file'][name]} |"
        assert row in tcb, f"TCB_AUDIT.md: stale table row for {name}"

    for doc_name, text in (("README.md", readme), ("TCB_AUDIT.md", tcb), ("plan", plan)):
        for stem, (cls, _lines, _diff) in WITNESS_CATALOGUE.items():
            assert f"`{cls}_{stem}`" in text, f"{doc_name} does not name {cls}_{stem}"

    assert "no upstream bug report is created in this repository" in readme
    assert not list(PROTO_ROOT.rglob("*upstream*report*")), "no upstream report file may live in equality-verified/"


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = PLAN_DOC.read_text(encoding="utf-8")
    assert "> **Status: COMPLETED (Shipped in [`../equality-verified/`](../equality-verified/README.md))**" in plan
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


def _stage_equality_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "equality-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_equality_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=EQUALITY_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/equality-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/equality-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="equality-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert "VERIFY PASSED: 6/6 gates." in proc.stdout
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rep)

    checked_in = _load_rocq_report()
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "equality-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/src",
        container_out="/tmp/work/diff/diff_report.json",
        host_out=out_file,
        name_prefix="equality-verified-diff",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"diff/run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(rep)
