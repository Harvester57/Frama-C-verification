"""Host unit tests and Docker integration tests for symbolic-locs-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_SYMBOLIC_LOCS_VERIFIED.md"

# Extract.v extracts symbolic_locs_core_rocq (the module Frama-C links); ExtractDiff.v extracts
# symbolic_locs_diff_rocq (the module the differential harness links), under the same directives.
EXTRACTED_MODULES: tuple[str, ...] = ("symbolic_locs_core_rocq", "symbolic_locs_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

SYMLOC_V_FILES: tuple[str, ...] = (
    "SymLocTypes.v",
    "SymLocState.v",
    "SymLocDomain.v",
    "SymLocsCexp.v",
    "SymLocApi.v",
    "SymLocCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

# The two extraction files: Extract.v (axiom audit, and the module Frama-C links) and ExtractDiff.v (the
# module the differential harness links). Neither states a theorem.
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")

BRIDGE_FILE = "SymLocCompCertBridge.v"

# Files whose theorems may use the Stdlib.Reals axioms (through the Flocq-based
# concretization of abstract values) but never a CompCert parameter.
CORE_FILES: tuple[str, ...] = (
    "SymLocTypes.v",
    "SymLocState.v",
    "SymLocDomain.v",
    "SymLocsCexp.v",
    "SymLocApi.v",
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

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

REQUIRED_SYMLOC_OPS: tuple[str, ...] = (
    # Expressions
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
    "api_expr_is_volatile",
    "api_sym_expr_cmp",
    "api_sym_expr_eqb",
    "api_sym_expr_hash",
    "api_key_vars",
    # Concrete semantics
    "api_conc_int",
    "api_conc_ptr",
    "api_conc_float",
    "api_conc_view",
    "api_wrap_int",
    "api_eval_unop",
    "api_eval_binop",
    "api_eval_cast",
    "api_conc_eq",
    "api_mem_make",
    "api_mem_write",
    "api_mem_kill",
    "api_mem_cell",
    "api_raw_eval",
    "api_eval_addr",
    # Abstract values and zones
    "api_aval_int",
    "api_aval_ints",
    "api_aval_ptr",
    "api_aval_join",
    "api_aval_is_included",
    "api_aval_bases",
    "api_zone_bottom",
    "api_zone_base",
    "api_zone_range",
    "api_zone_join",
    "api_zone_intersects",
    "api_zone_bases",
    # State and lattice
    "api_top",
    "api_empty",
    "api_find",
    "api_find_zone",
    "api_keys",
    "api_cardinal",
    "api_deps_of",
    "api_syn_of",
    "api_add_key",
    "api_remove_key",
    "api_kill",
    "api_remove_bases",
    "api_prune",
    "api_join",
    "api_widen",
    "api_narrow",
    "api_is_included",
    # Transfer functions
    "api_entry",
    "api_interesting_exp",
    "api_update",
    "api_assume",
    "api_extract",
    "api_store_value",
    "api_store_indeterminate",
    "api_assign",
    "api_logic_assign",
    "api_enter_scope",
    "api_leave_scope",
    "api_free",
    "api_overwrite",
    "api_start_call",
    "api_finalize_call",
    "api_filter",
    "api_rebuild",
    "api_reuse",
    # Upstream models (differential testing and formal refutation only)
    "api_leave_scope_upstream",
    "api_free_upstream",
    "api_start_call_upstream",
    "api_finalize_call_upstream",
    "api_reuse_upstream",
    "api_widen_upstream",
    # Stage D HptmapVerified + SymLocsCexp (35)
    "api_hc_default",
    "api_add_key_hc",
    "api_remove_key_hc",
    "api_kill_hc",
    "api_remove_bases_hc",
    "api_prune_hc",
    "api_join_hc",
    "api_widen_hc",
    "api_is_included_hc",
    "api_update_hc",
    "api_assume_hc",
    "api_store_value_hc",
    "api_store_indeterminate_hc",
    "api_assign_hc",
    "api_assign_lval_hc",
    "api_logic_assign_hc",
    "api_logic_assign_dispatch_hc",
    "api_enter_scope_hc",
    "api_leave_scope_hc",
    "api_free_hc",
    "api_overwrite_hc",
    "api_start_call_hc",
    "api_finalize_call_hc",
    "api_filter_hc",
    "api_rebuild_hc",
    "api_reuse_hc",
    "api_lower_cexp_tagged",
    "api_lower_cexp",
    "api_lower_clval_tagged",
    "api_lower_clval",
    "api_zone_of_bit_entries",
    "api_state_cmp",
    "api_state_eqb",
    "api_state_hash",
    "api_values_sorted",
    # 5 decisions the verified-symbolic-locs adapter took natively: join/widen shortcut, float kind of a
    # key, extraction of an optional key, the top zone
    "api_join_hc_fast",
    "api_widen_hc_fast",
    "api_expr_fkind",
    "api_extract_opt",
    "api_zone_top",
)

# The five SymLocTypes functions that the adapter's hash-consing tables call (key hash, value, zone and
# bucket equality). They are roots of rocq/Extract.v and, so that every root of Extract.v is one there, of
# rocq/ExtractDiff.v.
CORE_TYPES_FUNCTIONS: tuple[str, ...] = ("sym_expr_hash", "aval_eqb", "zone_eqb", "klist_eqb", "bkt_eqb")

# The values of the extracted module that a Frama-C file names
# (dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml): the roots of
# rocq/Extract.v, extracted to symbolic_locs_core_rocq.ml. rocq/ExtractDiff.v extracts
# symbolic_locs_diff_rocq.ml under the same directives: its 131 roots are the five functions of
# CORE_TYPES_FUNCTIONS and the 126 operations of REQUIRED_SYMLOC_OPS that the differential harness runs.
FRAMA_C_FACING_VALUES: tuple[str, ...] = (
    *CORE_TYPES_FUNCTIONS,
    "api_sym_expr_eqb",
    "api_zone_bottom",
    "api_top",
    "api_empty",
    "api_narrow",
    "api_entry",
    "api_interesting_exp",
    "api_is_included_hc",
    "api_update_hc",
    "api_assume_hc",
    "api_assign_lval_hc",
    "api_logic_assign_dispatch_hc",
    "api_enter_scope_hc",
    "api_leave_scope_hc",
    "api_overwrite_hc",
    "api_start_call_hc",
    "api_finalize_call_hc",
    "api_filter_hc",
    "api_reuse_hc",
    "api_lower_cexp_tagged",
    "api_lower_cexp",
    "api_lower_clval",
    "api_zone_of_bit_entries",
    "api_values_sorted",
    "api_join_hc_fast",
    "api_widen_hc_fast",
    "api_expr_fkind",
    "api_extract_opt",
    "api_zone_top",
)

UPSTREAM_VARIANT_OPS: tuple[str, ...] = (
    "api_leave_scope_upstream",
    "api_free_upstream",
    "api_start_call_upstream",
    "api_finalize_call_upstream",
    "api_reuse_upstream",
    "api_widen_upstream",
)

CONFIRMED_LIVE_DEFECT_IDS: tuple[str, ...] = (
    "live_memexec_stale_reuse",
    "live_memexec_merge_crash",
    "live_free_dangling",
    "live_recursive_finalize_stale",
    "live_recursive_start_stale",
)

MEMEXEC_DEFECT_IDS: frozenset[str] = frozenset({"live_memexec_stale_reuse", "live_memexec_merge_crash"})

WITNESS_CATALOGUE: dict[str, tuple[str, str, str | None]] = {
    "memexec_stale_reuse": ("bug", "symbolic_locs.ml:407-414,583-605", "live_memexec_stale_reuse"),
    "memexec_merge_crash": ("bug", "symbolic_locs.ml:59-63,425-432", "live_memexec_merge_crash"),
    "free_dangling": ("bug", "symbolic_locs.ml:215-220", "live_free_dangling"),
    "recursive_finalize_stale": ("bug", "symbolic_locs.ml:547", "live_recursive_finalize_stale"),
    "recursive_start_stale": ("bug", "symbolic_locs.ml:343-349,538-545", "live_recursive_start_stale"),
    "leave_scope_syntactic": ("precond", "symbolic_locs.ml:343-349,455-457", None),
    "assign_self_reference": ("precond", "symbolic_locs.ml:357-372", None),
    "widen_orphan_zone": ("cand", "symbolic_locs.ml:311-314", None),
}

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design", "precond", "cand"})

GITHUB_ISSUES: tuple[int, ...] = (57, 58, 59, 60, 61)

COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "SymLocCompCertBridge.bridge_stmt_sskip",
        "SymLocCompCertBridge.bridge_stmt_sbreak",
        "SymLocCompCertBridge.bridge_stmt_scontinue",
        "SymLocCompCertBridge.bridge_stmt_sset",
        "SymLocCompCertBridge.bridge_stmt_sset_kill",
        "SymLocCompCertBridge.bridge_sassign_frame",
        "SymLocCompCertBridge.bridge_stmt_sassign",
        "SymLocCompCertBridge.bridge_stmt_ssequence",
        "SymLocCompCertBridge.bridge_stmt_sifthenelse",
        "SymLocCompCertBridge.bridge_stmt_sloop",
        "SymLocCompCertBridge.bridge_example1_stmt_sound",
        "SymLocCompCertBridge.bridge_example1_constant_propagation",
        "SymLocCompCertBridge.bridge_example2_memory_sassign",
        "SymLocCompCertBridge.bridge_example3_loop_invariant",
        "SymLocCompCertBridge.bridge_example3_lookup_after_loop",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "SymLocTypes.sym_expr_cmp_trans",
        "SymLocTypes.raw_eval_frame",
        "SymLocTypes.key_valid_frame_zone",
        "SymLocState.sl_add_key_sound",
        "SymLocState.sl_kill_sound",
        "SymLocState.sl_remove_bases_sound",
        "SymLocState.sl_join_sound_l",
        "SymLocState.sl_join_sound_r",
        "SymLocState.sl_widen_sound_l",
        "SymLocState.sl_widen_sound_r",
        "SymLocState.sl_narrow_sound",
        "SymLocState.sl_is_included_sound",
        "SymLocDomain.sl_update_sound",
        "SymLocDomain.sl_assume_sound",
        "SymLocDomain.sl_extract_sound",
        "SymLocDomain.sl_assign_value_sound",
        "SymLocDomain.sl_assign_invalidate_sound",
        "SymLocDomain.sl_logic_assign_sound",
        "SymLocDomain.sl_leave_scope_sound",
        "SymLocDomain.sl_free_sound",
        "SymLocDomain.sl_start_recursive_call_sound",
        "SymLocDomain.sl_finalize_recursive_call_sound",
        "SymLocDomain.sl_filter_sound",
        "SymLocDomain.sl_reuse_sound",
        "SymLocApi.api_extract_sound",
        "SymLocApi.api_assign_value_sound",
        "SymLocApi.api_reuse_sound",
        "SymLocCompCertBridge.bridge_lookup_sound",
        "SymLocCompCertBridge.bridge_sassign_frame",
        "SymLocCompCertBridge.bridge_stmt_sassign",
        "SymLocCompCertBridge.bridge_stmt_sifthenelse",
        "SymLocCompCertBridge.bridge_stmt_sloop",
        "SymLocCompCertBridge.bridge_example2_memory_sassign",
        "SymLocCompCertBridge.bridge_example3_lookup_after_loop",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# Modules the extracted code may reference without defining them.
EXTERNAL_OCAML_MODULES: frozenset[str] = frozenset({"Stdlib", "Zarith_shim", "Float_shim", "Int32", "Int64"})

# Pruning stubs of Extract.v for standard-library helpers the model never calls:
# none of these bodies may occur in the extracted code.
INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun a -> (a, a))",
    "(fun _ _ p -> p)",
    "(fun _ x _ -> x)",
    "(fun x -> x)",
    "(fun _ -> 0)",
)

# Stub bodies whose text is also that of a legitimate case arm (a branch of a
# comparison or of N's zero case): they may occur only alone on a line, as an
# argument of a case function, never applied to a value.
STUBS_SHARED_WITH_CASE_ARMS: tuple[str, ...] = ("(fun _ -> false)", "(fun _ -> Zarith_shim.z_zero)")

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
SYMLOC_ROCQ_IMAGE = "symbolic-locs-rocq:local"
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


def _mli_api_values(module: str = "symbolic_locs_diff_rocq") -> list[str]:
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
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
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
    """Validate all mandatory invariants of symbolic-locs-verified/rocq/rocq_report.json."""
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
        "zero_compcert_parameters_core",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "shims_identical_to_fval",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rdata[flag] is True, f"rocq_report.json: {flag} is not true"
    assert rdata["unexpected_axioms"] == []
    # The roots of ExtractDiff.v: the 126 SymLocApi operations and the five SymLocTypes functions.
    assert rdata["exported_operations_count"] == len(REQUIRED_SYMLOC_OPS) + len(CORE_TYPES_FUNCTIONS) == 131
    assert rdata["diff_harness_operations"] == len(REQUIRED_SYMLOC_OPS) + len(CORE_TYPES_FUNCTIONS) == 131
    assert rdata["frama_c_facing_operations"] == len(FRAMA_C_FACING_VALUES) == 34
    assert rdata["extraction_directives_identical"] is True
    assert isinstance(rdata["extraction_directive_count"], int) and rdata["extraction_directive_count"] > 0
    blocks = rdata["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)
    warnings = rdata["symbolic_locs_build_warning_count"]
    assert isinstance(warnings, int) and warnings >= 0

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(SYMLOC_V_FILES)
    assert sorted(lemmas_by_file) == sorted(SYMLOC_V_FILES)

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
    assert len(reals_names) == reals and len(set(reals_names)) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & set(reals_names))
    assert not ((set(closed_names) | set(reals_names)) & COMPCERT_PARAM_THEOREMS)

    max_class = rdata["assumption_file_max_class"]
    by_file = rdata["assumption_class_counts_by_file"]
    for name in CORE_FILES:
        assert max_class[name] in ("closed", "reals"), f"{name} may hold CompCert-parameter theorems"
        assert by_file[name]["reals_compcert"] == 0, f"{name} uses a CompCert parameter"
        assert sum(by_file[name].values()) == theorems_by_file[name], name
    assert max_class[BRIDGE_FILE] == "reals_compcert"
    bridge_counts = by_file[BRIDGE_FILE]
    assert bridge_counts["reals_compcert"] == reals_compcert
    assert sum(bridge_counts.values()) == theorems_by_file[BRIDGE_FILE]
    assert sum(counts["closed"] for counts in by_file.values()) == closed
    assert sum(counts["reals"] for counts in by_file.values()) == reals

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
        if cls in ("bug", "precond"):
            assert entry["refutations"], f"{stem}: no refutation theorem"
            assert entry["fixed_theorems"], f"{stem}: no fixed-spec theorem"
        else:
            assert entry["companions"], f"{stem}: a candidate needs a companion theorem"
        for thm in entry["refutations"]:
            assert thm.startswith(f"refute_{stem}"), thm
        for thm in entry["fixed_theorems"]:
            assert thm.startswith(f"fixed_{stem}") and thm.endswith("_satisfies_spec"), thm
        for thm in entry["companions"]:
            assert thm.startswith(f"companion_{stem}_"), thm
        if cls == "bug":
            assert entry["live_status"] == "confirmed_live", f"{stem}: bug entry must be confirmed live"
        else:
            assert entry["live_status"] == "no_diff_report_entry"
        ids_by_class[cls].append(entry["id"])
    assert {cls: sorted(ids) for cls, ids in rdata["negative_witness_ids_by_class"].items()} == {
        cls: sorted(ids) for cls, ids in ids_by_class.items()
    }

    diff_summary = rdata["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed"
    assert diff_summary["oracle_programs"] == 300
    assert diff_summary["confirmed_live_ids"] == sorted(CONFIRMED_LIVE_DEFECT_IDS)
    assert rdata["notes"] == []

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file[BRIDGE_FILE]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file[BRIDGE_FILE]
    assert cc_bridge["closed_count"] == bridge_counts["closed"]
    assert cc_bridge["stdlib_reals_only_count"] == bridge_counts["reals"]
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
    """Validate the mandatory invariants of symbolic-locs-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["domain"] == "symbolic-locations"
    assert "35.0~~dev" in data["frama_c_version"]
    assert data["oracle_lines"] == 26268
    assert data["oracle_programs"] == 300

    part_a = data["part_a_c99_oracle"]
    assert part_a["builds"] == ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0"]
    assert part_a["byte_identical"] is True and part_a["asan_ubsan_clean"] is True

    live = data["live_defects"]
    assert [entry["id"] for entry in live] == list(CONFIRMED_LIVE_DEFECT_IDS)
    for entry in live:
        assert entry["reproduced_with_symbolic_locations"] is True, entry["id"]
        assert entry["cvalue_control_sound"] is True, entry["id"]
        assert entry["concrete_gcc_clang_agree"] is True, entry["id"]
        assert entry["file"] == f"repro_{entry['id'].removeprefix('live_')}.c"
        if entry["id"] in MEMEXEC_DEFECT_IDS:
            assert entry["sound_with_no_memexec"] is True, entry["id"]
        else:
            assert "sound_with_no_memexec" not in entry

    part_c = data["part_c_snippets"]
    assert [entry["run"] for entry in part_c] == ["sl", "slnm", "ctl"]
    for entry in part_c:
        assert entry["snippets"] == 60
        assert entry["timeouts"] == 0
        assert entry["unsound"] == 0 and entry["unsound_snippets"] == [], entry["run"]

    part_d = data["part_d_lattice_laws"]
    assert part_d["status"] == "passed"
    laws = {k: v for k, v in part_d.items() if k not in ("status", "note")}
    assert len(laws) == 10
    assert all(v is True for v in laws.values()), laws

    part_e = data["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    assert part_e["wrap_checks"] == 4800
    assert part_e["binop_checks"] == 14348
    assert part_e["unop_checks"] == 1500
    assert part_e["float_bits_checks"] == 214
    assert part_e["float_fact_checks"] == 6
    assert part_e["scenarios"] == 300
    assert part_e["scenario_steps"] == 5400
    assert part_e["model_vs_c_read_checks"] == 1872
    assert part_e["gamma_checks"] == 3990
    assert part_e["extract_hits"] > 0 and part_e["keys_recorded_by_weak_writes"] > 0
    for counter in (
        "wrap_failures",
        "binop_failures",
        "unop_failures",
        "float_bits_failures",
        "float_fact_failures",
        "model_vs_c_read_failures",
        "extract_soundness_failures",
        "gamma_failures",
    ):
        assert part_e[counter] == 0, f"part_e_extracted_core: {counter} is not 0"
    assert part_e["no_kill_mutant_caught"] is True
    assert part_e["no_kill_mutant_gamma_failures"] > 0
    replays = part_e["witness_replays"]
    assert [entry["id"] for entry in replays] == list(CONFIRMED_LIVE_DEFECT_IDS)
    for entry in replays:
        assert entry["upstream_model_reproduces"] is True, entry["id"]
        assert entry["verified_function_fixed"] is True, entry["id"]


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in SYMLOC_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        *(f"rocq/extracted/{name}" for name in EXTRACTED_FILES),
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_symbolic_locs_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_symbolic_locs_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_SYMBOLIC_LOCS_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(SYMLOC_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == sorted(EXTRACTED_FILES), f"Unexpected files in extracted/: {extracted}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name SymbolicLocsVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src
    assert "EqualityVerified" not in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    build_suffixes = (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".aux")
    ocaml_suffixes = (".cmi", ".cmx", ".cmo", ".o", ".cmxs")
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith(build_suffixes + ocaml_suffixes)) or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under symbolic-locs-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge = _rocq_source(BRIDGE_FILE)
    assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", bridge)
    assert re.search(r"From compcert\.common Require Import[^.]*\bValues\b[^.]*\bMemory\b", bridge)
    assert re.search(r"From compcert\.lib Require Import[^.]*\bIntegers\b[^.]*\bFloats\b", bridge)
    for name in SYMLOC_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(
            r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome|val)\b", src, re.M
        )
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"
        if name not in (BRIDGE_FILE, *EXTRACTION_V_FILES):
            assert "compcert" not in src, f"{name} must not depend on CompCert"


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    imported: set[str] = set()
    for name in SYMLOC_V_FILES:
        imported.update(re.findall(r"^From\s+(\w+Verified)\s+Require", _rocq_source(name), re.M))
    assert "EqualityVerified" not in imported
    assert imported <= {"SymbolicLocsVerified", *SIBLING_THEORIES}, sorted(imported)
    assert {"SymbolicLocsVerified", "CvalueVerified", "ModelVerified", "OffsetmapVerified"} <= imported
    types_src = _rocq_source("SymLocTypes.v")
    assert "From ModelVerified Require Import ModelTypes MemoryZone." in types_src
    assert "From CvalueVerified Require CvalTypes" in types_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing symbolic-locs-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: symbolic-locs-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Unexpected shim set: {shims}"
    assert _load_rocq_report()["shim_sha256"] == {name: _sha256(ROCQ_DIR / name) for name in SHARED_SHIM_FILES}


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    ours = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in ours and b"LABEL" in engine_df
    assert ours.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "symbolic-locs-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"SymbolicLocs_core" in ours.split(b"LABEL", 1)[1]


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
    paths = [ROCQ_DIR / name for name in SYMLOC_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in SYMLOC_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in SYMLOC_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in SYMLOC_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    for name in EXTRACTION_V_FILES:
        assert not _theorem_names(name) and not _lemma_names(name), f"{name} must not state theorems"
    assert "Print Assumptions" not in _rocq_source("ExtractDiff.v"), "the axiom audit belongs to Extract.v"
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert HEADLINE_THEOREMS <= theorems, sorted(HEADLINE_THEOREMS - theorems)
    leaked = sorted(t for t in COMPCERT_PARAM_THEOREMS if not t.startswith("SymLocCompCertBridge."))
    assert not leaked, f"CompCert-parameter theorems outside the bridge: {leaked}"

    raw = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    header = "\n".join(raw.splitlines()[10:20])
    total = 0
    for name in SYMLOC_V_FILES:
        if name in EXTRACTION_V_FILES:
            continue
        count = len(_theorem_names(name))
        total += count
        assert f"{name[:-2]} ({count})" in header, f"Extract.v header: stale theorem count for {name}"
    assert f"= {total} theorems" in header
    assert total == len(theorems) == 227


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
    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes|Q)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    stdlib_names = set(re.findall(r"\bStdlib\.[A-Za-z_.]+", ml_code))
    # The module Frama-C links holds a subset of the definitions of the harness module (verify.sh gate 4).
    if module == "symbolic_locs_diff_rocq":
        assert stdlib_names == {"Stdlib.succ"}
    else:
        assert stdlib_names <= {"Stdlib.succ"}
    used_modules = set(re.findall(r"\b([A-Z][A-Za-z0-9_]*)\.[a-z_]", ml_code)) - EXTERNAL_OCAML_MODULES
    defined_modules = set(re.findall(r"^module ([A-Z][A-Za-z0-9_]*) =", ml_code, re.M))
    assert used_modules <= defined_modules, f"modules used but not defined here: {used_modules - defined_modules}"

    for stub in INEXACT_EXTRACTION_STUBS:
        if stub == "(fun x -> x)":
            # Hptmap_core's non-HC wrappers pass identity intern (fun x -> x) to *_hc ops.
            for lineno, line in enumerate(ml_code.splitlines(), 1):
                if stub in line:
                    assert re.search(r"(_hc|slhc_intern_\w+\s*=)\s*\(fun x -> x\)", line), (
                        f"line {lineno}: unexpected (fun x -> x) outside Hptmap _hc intern: {line.strip()}"
                    )
        else:
            assert stub not in ml_code, f"inexact extraction stub {stub} reached the extracted code"
    for stub in STUBS_SHARED_WITH_CASE_ARMS:
        for lineno, line in enumerate(ml_code.splitlines(), 1):
            if stub in line:
                assert line.strip() == stub, f"line {lineno}: {stub} is applied, not a case arm: {line.strip()}"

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
    assert len(REQUIRED_SYMLOC_OPS) == 126
    assert len(set(REQUIRED_SYMLOC_OPS)) == len(REQUIRED_SYMLOC_OPS)
    assert set(UPSTREAM_VARIANT_OPS) <= set(REQUIRED_SYMLOC_OPS)
    assert sorted(op for op in REQUIRED_SYMLOC_OPS if op.endswith("_upstream")) == sorted(UPSTREAM_VARIANT_OPS)

    mli_values = _mli_api_values()
    assert len(set(mli_values)) == len(mli_values)
    assert sorted(mli_values) == sorted(REQUIRED_SYMLOC_OPS)

    extract_src = _rocq_source("ExtractDiff.v")
    extraction = re.search(r'Extraction "symbolic_locs_diff_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "ExtractDiff.v has no Extraction command for symbolic_locs_diff_rocq.ml"
    listed = re.findall(r"\bSymLocApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert listed == list(REQUIRED_SYMLOC_OPS), "Extraction command and REQUIRED_SYMLOC_OPS differ"
    others = [x for x in extraction.group(1).split() if not x.startswith("SymLocApi.")]
    assert others == [f"SymLocTypes.{name}" for name in CORE_TYPES_FUNCTIONS], (
        f"the Extraction command lists other non-API values: {others}"
    )

    api_src = _rocq_source("SymLocApi.v")
    defined = re.findall(r"^\s*Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    assert defined == list(REQUIRED_SYMLOC_OPS)
    api_theorems = set(_theorem_names("SymLocApi.v"))
    for op in UPSTREAM_VARIANT_OPS:
        assert f"{op}_sound" not in api_theorems, f"{op} must not carry a soundness theorem"

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module EC = Symbolic_locs_diff_rocq" in probe_src
    assert "Symbolic_locs_core_rocq" not in _strip_ocaml_comments(probe_src)
    runner = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    runner_code = "\n".join(line for line in runner.splitlines() if not line.lstrip().startswith("#"))
    assert "extracted/symbolic_locs_diff_rocq.ml" in runner_code
    assert "symbolic_locs_diff_rocq.cmx" in runner_code and "symbolic_locs_core_rocq" not in runner_code

    # The exported operations are the roots of ExtractDiff.v: these api_* values and the five SymLocTypes
    # functions.
    assert _load_rocq_report()["exported_operations_count"] == len(mli_values) + len(CORE_TYPES_FUNCTIONS)


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v")
    diff = _extraction_roots("ExtractDiff.v")
    assert len(core) == len(set(core)) == len(FRAMA_C_FACING_VALUES) == 34
    assert diff == [
        *(f"SymLocTypes.{name}" for name in CORE_TYPES_FUNCTIONS),
        *(f"SymLocApi.{op}" for op in REQUIRED_SYMLOC_OPS),
    ]
    assert len(diff) == len(set(diff)) == 131
    # Extract.v names exactly the Frama-C-facing values: the five SymLocTypes functions and SymLocApi
    # operations, none renamed by extraction.
    assert core == [
        *(f"SymLocTypes.{name}" for name in CORE_TYPES_FUNCTIONS),
        *(f"SymLocApi.{op}" for op in FRAMA_C_FACING_VALUES if op.startswith("api_")),
    ]
    assert [name for name in FRAMA_C_FACING_VALUES if not name.startswith("api_")] == list(CORE_TYPES_FUNCTIONS)
    assert set(FRAMA_C_FACING_VALUES) - set(CORE_TYPES_FUNCTIONS) <= set(REQUIRED_SYMLOC_OPS)
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too).
    assert set(core) <= set(diff)

    for module in EXTRACTED_MODULES:
        mli = (ROCQ_DIR / "extracted" / f"{module}.mli").read_text(encoding="utf-8")
        declared = set(re.findall(r"^val ([a-z_][A-Za-z0-9_']*)\s*:", mli, re.M))
        assert not set(FRAMA_C_FACING_VALUES) - declared, (module, sorted(set(FRAMA_C_FACING_VALUES) - declared))
    core_api = _mli_api_values("symbolic_locs_core_rocq")
    assert sorted(core_api) == sorted(op for op in FRAMA_C_FACING_VALUES if op.startswith("api_"))

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too).
    def directives(name: str) -> list[str]:
        sentences = [" ".join(x.split()) for x in re.split(r"\.\s*\n", _rocq_source(name))]
        return [x for x in sentences if x.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

    assert directives("Extract.v") and directives("Extract.v") == directives("ExtractDiff.v")


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)

    for name in SYMLOC_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    assert rdata["theorem_count"] == 227
    assert rdata["lemma_count"] == 202
    assert rdata["total_proved_statements"] == 429
    assert rdata["closed_under_global_context_count"] == 95
    assert rdata["stdlib_reals_only_count"] == 117
    assert rdata["stdlib_reals_and_compcert_count"] == 15
    assert rdata["theorems_by_file"]["NegativeWitnesses.v"] == 24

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
def test_diff_probe_embeds_every_reproducer() -> None:
    probe = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    for defect_id in CONFIRMED_LIVE_DEFECT_IDS:
        assert f'rid = "{defect_id}"' in probe, f"diff_probe.ml has no reproducer for {defect_id}"
        assert f'rstem = "{defect_id.removeprefix("live_")}"' in probe
    assert probe.count("rid = ") == len(CONFIRMED_LIVE_DEFECT_IDS)
    runner = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert "-std=c99 -Wall -Wextra -Werror" in runner
    assert "-fsanitize=address,undefined" in runner
    assert "for cc in gcc clang" in runner
    assert "for opt in O2 O0" in runner
    assert "--network" not in runner, "the runner itself must not touch the network"
    oracle = (DIFF_DIR / "c99_symbolic_locs_oracle.c").read_text(encoding="utf-8")
    for section in ("wrap_section", "binop_section", "unop_section", "float_section", "scenario_section"):
        assert f"{section}();" in oracle, f"the oracle no longer runs {section}"


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    witness_lines = _witness_lines()
    assert witness_lines == WITNESS_CATALOGUE

    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    report_entries = {entry["stem"]: entry for entry in rdata["negative_witnesses"]}
    assert sorted(report_entries) == sorted(witness_lines)

    live_ids = {entry["id"] for entry in ddata["live_defects"]}
    for stem, (cls, lines, diff_id) in witness_lines.items():
        assert cls in WITNESS_CLASSES
        entry = report_entries[stem]
        assert (entry["classification"], entry["upstream_lines"], entry["diff_report_id"]) == (cls, lines, diff_id)
        if cls == "bug":
            assert diff_id is not None and diff_id in live_ids, f"{stem}: bug entry not confirmed live"
            assert diff_id == f"live_{stem}"
        else:
            assert diff_id is None


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    part_e = ddata["part_e_extracted_core"]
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
        "exported operations": rdata["exported_operations_count"],
        "Frama-C-facing values": rdata["frama_c_facing_operations"],
        "extracted core .ml LoC": rdata["ocaml_loc"]["extracted/symbolic_locs_core_rocq.ml"],
        "extracted core .mli LoC": rdata["ocaml_loc"]["extracted/symbolic_locs_core_rocq.mli"],
        "extracted diff .ml LoC": rdata["ocaml_loc"]["extracted/symbolic_locs_diff_rocq.ml"],
        "extracted diff .mli LoC": rdata["ocaml_loc"]["extracted/symbolic_locs_diff_rocq.mli"],
        "oracle lines": ddata["oracle_lines"],
        "oracle scenarios": ddata["oracle_programs"],
        "snippets": ddata["part_c_snippets"][0]["snippets"],
        "part E width conversions": part_e["wrap_checks"],
        "part E binary operations": part_e["binop_checks"],
        "part E reads": part_e["model_vs_c_read_checks"],
        "part E key checks": part_e["gamma_checks"],
    }
    for label, value in figures.items():
        assert _fmt(value) in readme, f"README.md does not give the {label} figure {_fmt(value)}"
    for label in (
        "theorems",
        "closed theorems",
        "Reals-only theorems",
        "Rocq LoC",
        "oracle lines",
        "part E binary operations",
        "part E key checks",
    ):
        assert _fmt(figures[label]) in tcb, f"TCB_AUDIT.md does not give the {label} figure"
    for name in SYMLOC_V_FILES:
        row = f"| [`./rocq/{name}`](./rocq/{name}) | {rdata['rocq_loc_by_file'][name]:,} | "
        row += f"{rdata['theorems_by_file'][name]} | {rdata['lemmas_by_file'][name]} |"
        assert row in tcb, f"TCB_AUDIT.md: stale table row for {name}"

    for doc_name, text in (("README.md", readme), ("TCB_AUDIT.md", tcb), ("plan", plan)):
        for stem, (cls, _lines, _diff) in WITNESS_CATALOGUE.items():
            assert f"`{cls}_{stem}`" in text, f"{doc_name} does not name {cls}_{stem}"

    for issue in GITHUB_ISSUES:
        url = f"https://github.com/Harvester57/Frama-C-verification/issues/{issue}"
        assert url in readme, f"README.md does not link issue {issue}"
        assert url in plan, f"the plan does not link issue {issue}"

    assert "no upstream bug report is created in this repository" in readme
    assert not list(PROTO_ROOT.rglob("*upstream*report*")), "no upstream report file may live in this stage"


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = PLAN_DOC.read_text(encoding="utf-8")
    assert (
        "> **Status: COMPLETED (Shipped in [`../symbolic-locs-verified/`](../symbolic-locs-verified/README.md))**"
        in plan
    )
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


def _stage_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "symbolic-locs-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=SYMLOC_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/symbolic-locs-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/symbolic-locs-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="symbolic-locs-verified-rocq",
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
    stage = tmp_path / "symbolic-locs-verified"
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
        name_prefix="symbolic-locs-verified-diff",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"diff/run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(rep)
    assert rep == _load_diff_report(), "Regenerated diff_report.json differs from the checked-in report"
