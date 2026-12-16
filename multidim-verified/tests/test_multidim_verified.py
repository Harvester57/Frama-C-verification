"""Host unit tests and Docker integration tests for multidim-verified/."""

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
LIVE_DIR = DIFF_DIR / "live"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_MULTIDIM_VERIFIED.md"

MULTIDIM_V_FILES: tuple[str, ...] = (
    "MultidimTypes.v",
    "AbstractOffset.v",
    "Segmentation.v",
    "AbstractStructure.v",
    "TypedMemory.v",
    "MultidimApi.v",
    "MultidimCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

BRIDGE_FILE = "MultidimCompCertBridge.v"

# Files whose theorems must all print "Closed under the global context".
CLOSED_ONLY_FILES: tuple[str, ...] = (
    "MultidimTypes.v",
    "AbstractOffset.v",
    "Segmentation.v",
    "AbstractStructure.v",
    "TypedMemory.v",
    "MultidimApi.v",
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

# Integer-only domain: the Zarith shim is the only shim.
SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml",)

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

REQUIRED_MULTIDIM_OPS: tuple[str, ...] = (
    # 17 bits, scalar values and types
    "api_bit_join",
    "api_bit_is_included",
    "api_bit_eqb",
    "api_mv_top",
    "api_mv_of_int",
    "api_mv_of_itv",
    "api_mv_of_bit",
    "api_mv_to_bit",
    "api_mv_to_integer",
    "api_mv_is_initialized",
    "api_mv_join",
    "api_mv_widen",
    "api_mv_is_included",
    "api_mv_narrow",
    "api_typ_eqb",
    "api_typ_size",
    "api_are_typ_compatible",
    # 8 abstract offsets
    "api_ao_eqb",
    "api_ao_append",
    "api_ao_add_index",
    "api_ao_is_singleton",
    "api_ao_references",
    "api_ao_of_var_address",
    "api_ao_of_ival",
    "api_path_bit_offset",
    # 10 bounds
    "api_b_cmp",
    "api_b_lt",
    "api_b_le",
    "api_b_eq",
    "api_b_to_integer",
    "api_b_lower_bound",
    "api_b_upper_bound",
    "api_mb_succ",
    "api_mb_pred",
    "api_mb_incr",
    # 7 segmentations and structures of memories
    "api_seg_single",
    "api_seg_raw",
    "api_seg_hull",
    "api_seg_remove_empty",
    "api_seg_aging",
    "api_st_read",
    "api_st_raw",
    # 21 typed memories
    "api_mk_cfg",
    "api_raw",
    "api_of_raw",
    "api_of_value",
    "api_to_value",
    "api_top",
    "api_zero",
    "api_is_top",
    "api_get",
    "api_extract",
    "api_weak_erase",
    "api_erase",
    "api_set",
    "api_overwrite",
    "api_reinforce",
    "api_is_included",
    "api_join",
    "api_widen",
    "api_smash",
    "api_incr_bound",
    "api_segmentation_hint",
)

# The guarded operations that repair three of the live defects, and the reduced models of the glue (a table
# of referers, a small expression type), are defined in NegativeWitnesses.v only. They are not part of the
# extracted interface: api_ao_add_index is the unchecked operation, and the glue has no model in Multidim_core.
WITNESS_ONLY_DEFINITIONS: tuple[str, ...] = (
    "guard_no_wrap",
    "add_index_checked",
    "ao_in_bounds",
    "rstate",
    "ref_inv",
    "assign_refs",
    "assign_replay",
    "copy_upstream",
    "copy_fixed",
    "scope_upstream",
    "scope_fixed",
    "bexp",
    "linearity_upstream",
    "linearity_fixed",
    "accept_upstream",
    "oracle_upstream",
    "oracle_fixed",
)

# Identifiers of the live defects in diff/diff_report.json (known_bugs), in the order of the report.
CONFIRMED_BUG_IDS: tuple[str, ...] = (
    "bug_multidim_union_padding",
    "bug_multidim_copy_loses_referers",
    "bug_multidim_unsigned_wrap_bound",
    "bug_multidim_unsigned_wrap_incr",
    "bug_multidim_scope_drops_referers",
    "bug_multidim_oracle_addrof_crash",
    "bug_multidim_pointer_index_range",
    "bug_multidim_linearity_addrof",
    "bug_multidim_partition_empty_crash",
    "bug_multidim_memexec_stale_bounds",
)

CRASH_BUG_IDS: frozenset[str] = frozenset({"bug_multidim_oracle_addrof_crash", "bug_multidim_partition_empty_crash"})

BUG_CATEGORIES: dict[str, str] = {
    bug_id: ("crash" if bug_id in CRASH_BUG_IDS else "soundness") for bug_id in CONFIRMED_BUG_IDS
}

# The reproducer of each live defect, under diff/live/.
BUG_REPRODUCERS: dict[str, str] = {bug_id: f"{bug_id.removeprefix('bug_multidim_')}.c" for bug_id in CONFIRMED_BUG_IDS}

# The WITNESS lines of NegativeWitnesses.v: stem -> (class, upstream file, lines, diff_report id or None).
WITNESS_CATALOGUE: dict[str, tuple[str, str, str, str | None]] = {
    "raw_union_padding": ("bug", "typed_memory.ml", "228", "bug_multidim_union_padding"),
    "bound_unsigned_wrap": ("bug", "segmentation.ml", "166-184", "bug_multidim_unsigned_wrap_bound"),
    "incr_unsigned_wrap": ("bug", "cell_memory.ml", "234-249", "bug_multidim_unsigned_wrap_incr"),
    "add_index_out_of_range": ("bug", "abstract_offset.ml", "96-115", "bug_multidim_pointer_index_range"),
    "empty_segmentation": ("bug", "segmentation.ml", "515-518", "bug_multidim_partition_empty_crash"),
    "copy_loses_referers": ("bug", "cell_memory.ml", "310-343,626-637", "bug_multidim_copy_loses_referers"),
    "scope_drops_referers": ("bug", "cell_memory.ml", "212-217,741-747", "bug_multidim_scope_drops_referers"),
    "memexec_stale_bounds": ("bug", "cell_memory.ml", "774-780", "bug_multidim_memexec_stale_bounds"),
    "linearity_addrof": ("bug", "segmentation.ml", "137-160", "bug_multidim_linearity_addrof"),
    "oracle_addrof_crash": ("bug", "cell_oracle.ml", "42-45", "bug_multidim_oracle_addrof_crash"),
    "weak_erase_array_bounds": ("design", "typed_memory.ml", "252-253", None),
}

# The five bug entries whose theorems are NOT about Multidim_core: they are stated on reduced models of the
# unmodelled glue that NegativeWitnesses.v defines itself. stem -> (specification predicate of the reduced
# model, reduced operation that the refutation is about).
REDUCED_MODEL_STEMS: dict[str, tuple[str, str]] = {
    "copy_loses_referers": ("ref_inv_spec", "copy_upstream"),
    "scope_drops_referers": ("ref_inv_spec", "scope_upstream"),
    "memexec_stale_bounds": ("assign_spec", "assign_replay"),
    "linearity_addrof": ("linearity_spec", "linearity_upstream"),
    "oracle_addrof_crash": ("oracle_total_spec", "oracle_upstream"),
}

# The live defects whose theorems are stated on the types and operations of Multidim_core
# (inside_modelled_core in the diff report), and their Part D model check.
MODEL_LEVEL_BUG_CHECKS: dict[str, str] = {
    "bug_multidim_union_padding": "model_raw_of_union_keeps_padding",
    "bug_multidim_unsigned_wrap_bound": "model_bound_unsigned_wrap_needs_guard",
    "bug_multidim_unsigned_wrap_incr": "model_incr_unsigned_wrap_needs_guard",
    "bug_multidim_pointer_index_range": "model_add_index_is_unchecked",
    "bug_multidim_partition_empty_crash": "model_hint_with_equal_bounds_then_update",
}

# The two live defects for which the report states that the extracted operations themselves are sound
# (multidim_core_sound: true). For every other one the field is null: the repair is a guard outside the
# extracted interface, or the defect is in the glue that is not modelled.
CORE_SOUND_BUG_IDS: frozenset[str] = frozenset({"bug_multidim_union_padding", "bug_multidim_partition_empty_crash"})

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design", "precond", "cand"})

REJECTED_CANDIDATE_IDS: tuple[str, ...] = (
    "cand_multidim_typ_compatible_reinterpretation",
    "cand_multidim_narrow_unsigned_index_wrap",
    "cand_multidim_bound_variable_written_indirectly",
    "cand_multidim_disjunctive_invariants",
    "cand_multidim_initialized_claims",
    "cand_multidim_segment_limit_below_three",
    "cand_multidim_degenerate_partition_hints",
)

# Directory of the domain in the Frama-C 34.0~beta source tree, as the diff report and the assertion message
# of the live crash give it, and the number of lines of each file there (tag 34.0-beta of pub/frama-c).
UPSTREAM_DIR = "plugins/eva/src/domains/multidim/"
UPSTREAM_FILE_LINES: dict[str, int] = {
    "abstract_memory.ml": 186,
    "abstract_offset.ml": 299,
    "abstract_structure.ml": 346,
    "segmentation.ml": 889,
    "typed_memory.ml": 620,
    "cell_location.ml": 112,
    "cell_memory.ml": 1115,
    "cell_oracle.ml": 46,
    "multidim.ml": 219,
}
# The glue of the domain: not modelled.
UPSTREAM_GLUE_FILES: tuple[str, ...] = ("cell_memory.ml", "cell_location.ml", "cell_oracle.ml", "multidim.ml")

# Measured with Print Assumptions on the offline build of Extract.v: bridge theorems over Memory, Values and
# Ctypes depend on the 4 Stdlib.Reals axioms and nothing else.
REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    f"MultidimCompCertBridge.{name}"
    for name in (
        "bridge_store_path",
        "bridge_load_path",
        "bridge_load_store_path",
        "bridge_store_array_cell",
        "bridge_store_struct_field",
        "bridge_store_array_struct_field",
        "bridge_store_array2_cell",
        "bridge_store_union_member",
        "bridge_load_array_cell",
        "bridge_load_struct_field",
        "bridge_load_array_struct_field",
        "bridge_load_array2_cell",
        "bridge_load_union_member",
        "bridge_union_int_read",
        "bridge_array_cell_in_gamma",
        "bridge_array_cell_scalar",
        "bridge_array_cell_raw",
        "bridge_array_cell_itv",
        "bridge_struct_field_in_gamma",
        "bridge_struct_field_itv",
        "bridge_array_struct_field_in_gamma",
        "bridge_array2_cell_in_gamma",
        "bridge_tagged_struct_update",
        "bridge_init_inv_gamma",
    )
)

# Theorems over ClightBigstep.exec_stmt: the 4 Stdlib.Reals axioms plus the two parameters that CompCert 3.18
# itself declares in compcert.common.Events.
COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    f"MultidimCompCertBridge.{name}"
    for name in (
        "bridge_init_iteration",
        "bridge_init_loop_sound",
        "bridge_init_for_sound",
        "bridge_init_for_exec",
        "bridge_tagged_update_exec",
    )
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "AbstractOffset.ao_add_index_sound",
        "AbstractOffset.ao_of_ival_sound",
        "Segmentation.seg_read_sound",
        "Segmentation.seg_update_sound",
        "Segmentation.seg_unify_sound_l",
        "Segmentation.seg_unify_sound_r",
        "Segmentation.seg_incr_bound_sound",
        "AbstractStructure.dj_read_sound",
        "AbstractStructure.dj_update_sound",
        "TypedMemory.tm_get_sound",
        "TypedMemory.tm_set_sound",
        "TypedMemory.tm_erase_sound",
        "TypedMemory.tm_overwrite_sound",
        "TypedMemory.tm_reinforce_sound",
        "TypedMemory.tm_join_sound_l",
        "TypedMemory.tm_join_sound_r",
        "TypedMemory.tm_widen_sound_l",
        "TypedMemory.tm_widen_sound_r",
        "TypedMemory.tm_is_included_sound",
        "TypedMemory.tm_incr_bound_sound",
        "TypedMemory.tm_segmentation_hint_sound",
        "MultidimCompCertBridge.bridge_load_store_path",
        "MultidimCompCertBridge.bridge_init_for_sound",
        "MultidimCompCertBridge.bridge_init_for_exec",
        "MultidimCompCertBridge.bridge_tagged_update_exec",
        "NegativeWitnesses.refute_raw_union_padding",
        "NegativeWitnesses.refute_bound_unsigned_wrap",
        "NegativeWitnesses.refute_incr_unsigned_wrap",
        "NegativeWitnesses.refute_add_index_out_of_range",
        "NegativeWitnesses.refute_empty_segmentation",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# The Zarith_shim names the extracted code references (the type z and 19 values).
EXTRACTED_ZARITH_NAMES: frozenset[str] = frozenset(
    {
        "z",
        "z_2p",
        "z_2p1",
        "z_abs",
        "z_add",
        "z_compare",
        "z_eqb",
        "z_fdiv",
        "z_fmod",
        "z_gcd",
        "z_geb",
        "z_gtb",
        "z_lcm",
        "z_leb",
        "z_ltb",
        "z_max",
        "z_min",
        "z_mul",
        "z_one",
        "z_opp",
        "z_pos_case",
        "z_pred_double",
        "z_sub",
        "z_zero",
    }
)

# Realization texts of Extract.v that are not exact (pruning stubs for constants outside the extraction
# closure). None of them may occur in the extracted code.
INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun _ _ -> assert false)",
    "(fun _ -> Zarith_shim.z_zero)",
    "(fun _ -> 0)",
    "(fun a -> (a, a))",
    "(fun _ _ p -> p)",
    "(fun _ x _ -> x)",
    "(fun x -> x)",
)

BASE_OPTIONS = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states,-summary"

PART_B_CONFIGURATIONS: tuple[str, ...] = (
    "default",
    "disj",
    "limit3",
    "limit4_disj",
    "limit16",
    "slevel20",
    "slevel20_limit3_disj",
    "slevel100_disj",
    "nounroll",
    "nounroll_limit3_disj",
)

PART_B_CONTROLS: tuple[str, ...] = (
    "control_default",
    "control_eva_slevel_20",
    "control_eva_slevel_100",
    "control_eva_auto_loop_unroll_0",
)

PART_E_CONFIGURATIONS: tuple[str, ...] = (
    "d0_l8",
    "d1_l8",
    "d0_l3",
    "d1_l3",
    "d1_l16",
    "slevel20_d0_l8",
    "slevel20_d1_l3",
    "slevel100_d1_l4",
    "nounroll_d0_l8",
    "nounroll_d1_l3",
)

ORACLE_FAMILIES: tuple[str, ...] = ("seg", "md", "aos", "disj", "pun", "part", "ptr")
ORACLE_OBS_KINDS: frozenset[str] = frozenset({"int", "uint", "long", "ulong"})

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
MULTIDIM_ROCQ_IMAGE = "multidim-rocq:local"
# The verify.sh job rebuilds the five sibling theories and the multidim theory from scratch; the run_diff.sh
# job compiles the extraction and the probe, builds the oracle with four compilers and a sanitizer, and
# starts several dozen Eva analyses. Generous margins for slower or loaded machines.
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 5400
# Process spawning on Windows is occasionally flaky on docker cp, and a copy out of a container can fail
# without an error code: every copy is retried once, and a copy-out is checked on the host.
DOCKER_CP_ATTEMPTS = 2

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


def _theorem_statements(name: str) -> dict[str, str]:
    """Theorem name -> text between the colon-or-binders and the Proof keyword."""
    found = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\b(.*?)^\s*Proof\b", _rocq_source(name), re.M | re.S)
    return dict(found)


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


def _mli_api_values() -> list[str]:
    mli = (ROCQ_DIR / "extracted" / "multidim_core_rocq.mli").read_text(encoding="utf-8")
    return re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", mli, re.M)


def _witness_lines() -> dict[str, tuple[str, str, str, str | None]]:
    """The machine-readable WITNESS lines of the header of NegativeWitnesses.v."""
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    found = re.findall(
        r"^\s*WITNESS\s+stem=(\S+)\s+class=(\S+)\s+file=(\S+)\s+lines=([0-9,-]+)\s+diff=(\S+)\s*$", raw, re.M
    )
    assert len(found) == len(re.findall(r"^\s*WITNESS\b", raw, re.M)), "malformed WITNESS line"
    stems = [stem for stem, _, _, _, _ in found]
    assert len(set(stems)) == len(stems), f"duplicate WITNESS stems: {stems}"
    return {stem: (cls, file, lines, None if diff == "none" else diff) for stem, cls, file, lines, diff in found}


def _witness_bug_stems() -> dict[str, str]:
    """diff_report id -> stem, for the WITNESS lines of class bug; each id is named by exactly one line."""
    by_id: dict[str, str] = {}
    for stem, (cls, _file, _lines, diff_id) in _witness_lines().items():
        if cls == "bug":
            assert diff_id is not None, f"{stem}: a bug entry must name its diff_report entry"
            assert diff_id not in by_id, f"{diff_id} is named by two WITNESS lines: {by_id[diff_id]}, {stem}"
            by_id[diff_id] = stem
    return by_id


def _span_numbers(lines: str) -> list[int]:
    """The line numbers that bound the spans of a lines= field ("310-343,626-637")."""
    return [int(x) for span in lines.split(",") for x in span.split("-")]


def _location_numbers(location: str) -> set[int]:
    return {int(x) for x in re.findall(r"\d+", location)}


class _OracleProgram:
    """One program of c99_multidim_oracle.c, as delimited by its PROG-BEGIN / PROG-END markers."""

    def __init__(self, prog_id: int, name: str, text: str) -> None:
        self.prog_id = prog_id
        self.name = name
        self.text = text
        self.inputs = re.findall(r"^/\* IN (\w+) (-?\d+) (-?\d+) \*/$", text, re.M)
        self.observed = re.findall(r"^/\* OBS (\w+) (\w+) \*/$", text, re.M)
        header = re.search(rf"^static void prog_{prog_id}\(([^)]*)\)\n\{{\n", text, re.M)
        assert header, f"prog_{prog_id}: function header not found"
        self.params = [p.strip() for p in header.group(1).split(",")]
        rest = text[header.end() :]
        assert rest.count("    /* EPILOGUE */\n") == 1, f"prog_{prog_id}: exactly one EPILOGUE comment expected"
        self.body, self.epilogue = rest.split("    /* EPILOGUE */\n", 1)


def _oracle_programs() -> list[_OracleProgram]:
    src = (DIFF_DIR / "c99_multidim_oracle.c").read_text(encoding="utf-8")
    begins = list(re.finditer(r"^/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) \*/$", src, re.M))
    ends = list(re.finditer(r"^/\* PROG-END id=(\d+) \*/$", src, re.M))
    assert len(begins) == len(ends), "PROG-BEGIN / PROG-END markers of c99_multidim_oracle.c do not pair up"
    programs: list[_OracleProgram] = []
    for index, (begin, end) in enumerate(zip(begins, ends, strict=True), 1):
        assert int(begin.group(1)) == int(end.group(1)) == index, "program ids must be consecutive from 1"
        assert begin.end() < end.start(), "PROG-END before its PROG-BEGIN"
        programs.append(_OracleProgram(index, begin.group(2), src[begin.end() + 1 : end.start()]))
    return programs


def _docker(args: list[str], *, timeout: int, check: bool) -> subprocess.CompletedProcess[str]:
    """One docker command, started directly (no shell wrapper on the host)."""
    return subprocess.run(
        ["docker", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=check,
        timeout=timeout,
    )


def _docker_cp_in(src: Path, dst: str, *, timeout: int) -> None:
    """docker cp of the content of a directory into a container directory, retried once.

    The source is given as "<src>/.": the content of src goes into dst whether dst exists or not, so a second
    attempt after a partial copy does not nest the directory.
    """
    assert src.is_dir(), f"not a directory: {src}"
    last: subprocess.CompletedProcess[str] | None = None
    for _ in range(DOCKER_CP_ATTEMPTS):
        last = _docker(["cp", f"{src}/.", dst], timeout=timeout, check=False)
        if last.returncode == 0:
            return
    assert last is not None
    raise AssertionError(f"docker cp {src} {dst} failed {DOCKER_CP_ATTEMPTS} times:\n{last.stdout}\n{last.stderr}")


def _is_json_file(path: Path) -> bool:
    if not path.is_file() or path.stat().st_size == 0:
        return False
    try:
        json.loads(path.read_text(encoding="utf-8"))
    except ValueError:
        return False
    return True


def _docker_cp_out_json(src: str, dst: Path, *, timeout: int) -> None:
    """docker cp of a JSON report out of a container, retried once.

    A copy out of a container can fail on this kind of host without an error code, so the copy counts only
    when the host file exists and parses.
    """
    last: subprocess.CompletedProcess[str] | None = None
    for _ in range(DOCKER_CP_ATTEMPTS):
        dst.unlink(missing_ok=True)
        last = _docker(["cp", src, str(dst)], timeout=timeout, check=False)
        if last.returncode == 0 and _is_json_file(dst):
            return
    assert last is not None
    raise AssertionError(
        f"docker cp {src} {dst} gave no readable JSON file in {DOCKER_CP_ATTEMPTS} attempts "
        f"(last exit code {last.returncode}):\n{last.stdout}\n{last.stderr}"
    )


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
    """Run an offline (--network=none) Docker container: create, cp in, start, cp out, rm. No bind mount."""
    # A unique name per job keeps parallel workers (pytest -n 2) and repeated runs from colliding.
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_args = ["create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_args.extend(["--entrypoint", entrypoint])
    if env:
        for key, val in env.items():
            create_args.extend(["-e", f"{key}={val}"])
    create_args.append(image)
    create_args.extend(command)

    _docker(create_args, timeout=120, check=True)
    try:
        _docker_cp_in(copy_src, f"{name}:{container_src}", timeout=600)
        proc = _docker(["start", "-a", name], timeout=timeout, check=False)
        if proc.returncode == 0:
            _docker_cp_out_json(f"{name}:{container_out}", host_out, timeout=120)
        return proc
    finally:
        # Also reached on a timeout of docker start: the container is removed, never left behind.
        _docker(["rm", "-f", name], timeout=120, check=False)


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of multidim-verified/rocq/rocq_report.json."""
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
    assert rdata["exported_operations_count"] == len(REQUIRED_MULTIDIM_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)
    assert isinstance(rdata["multidim_build_warning_count"], int) and rdata["multidim_build_warning_count"] >= 0

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(MULTIDIM_V_FILES)
    assert sorted(lemmas_by_file) == sorted(MULTIDIM_V_FILES)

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
    closed_names = rdata["closed_under_global_context_theorems"]
    reals_names = rdata["stdlib_reals_only_theorems"]
    reals_compcert_names = rdata["stdlib_reals_and_compcert_theorems"]
    assert len(closed_names) == closed and len(set(closed_names)) == closed
    assert set(reals_names) == REALS_ONLY_THEOREMS and len(reals_names) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & (REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS))

    # Every theorem outside the CompCert bridge is closed; no theorem of the bridge is.
    max_class = rdata["assumption_file_max_class"]
    by_file = rdata["assumption_class_counts_by_file"]
    assert sorted(max_class) == sorted(name for name in MULTIDIM_V_FILES if name != "Extract.v")
    assert sorted(by_file) == sorted(name for name in MULTIDIM_V_FILES if theorems_by_file[name])
    for name in CLOSED_ONLY_FILES:
        assert max_class[name] == "closed", f"{name} may hold non-closed theorems"
        if theorems_by_file[name]:
            assert by_file[name] == {"closed": theorems_by_file[name], "reals": 0, "reals_compcert": 0}, name
        in_file = [t for t in closed_names if t.startswith(f"{name[:-2]}.")]
        assert len(in_file) == theorems_by_file[name], f"{name} has non-closed theorems"
    assert max_class[BRIDGE_FILE] == "reals_compcert"
    bridge_counts = by_file[BRIDGE_FILE]
    assert bridge_counts == {"closed": 0, "reals": reals, "reals_compcert": reals_compcert}
    assert sum(bridge_counts.values()) == theorems_by_file[BRIDGE_FILE]
    assert sum(counts["closed"] for counts in by_file.values()) == closed

    # Negative-witness catalogue: one entry per WITNESS line, identified by <class>_<stem>.
    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, list)
    assert rdata["negative_witness_count"] == len(witnesses) == len(WITNESS_CATALOGUE)
    assert set(rdata["negative_witness_classes"]) == WITNESS_CLASSES
    assert rdata["negative_witnesses_without_refutation"] == []
    ids_by_class: dict[str, list[str]] = {cls: [] for cls in sorted(WITNESS_CLASSES)}
    for entry in witnesses:
        stem = entry["stem"]
        cls, upstream_file, lines, diff_id = WITNESS_CATALOGUE[stem]
        assert entry["classification"] == cls, f"{stem}: classification {entry['classification']}"
        assert entry["id"] == f"{cls}_{stem}"
        assert entry["upstream_lines"] == lines
        assert entry["upstream_file"].endswith(f"/multidim/{upstream_file}")
        assert entry["diff_report_id"] == diff_id
        assert entry["has_refutation"] is True and entry["refutations"], f"{stem}: no refutation theorem"
        assert entry["fixed_theorems"], f"{stem}: no fixed-spec theorem"
        for thm in entry["refutations"]:
            assert thm.startswith(f"refute_{stem}"), thm
        for thm in entry["fixed_theorems"]:
            assert thm.startswith(f"fixed_{stem}") and thm.endswith("_satisfies_spec"), thm
        for thm in entry["companions"]:
            assert thm.startswith(f"companion_{stem}_"), thm
        if cls == "bug":
            assert entry["live_status"] == "confirmed_live", f"{stem}: a bug entry must be confirmed live"
            assert entry["category"] == BUG_CATEGORIES[str(diff_id)]
        else:
            assert diff_id is None
            assert entry["live_status"] == "no_diff_report_entry" and entry["category"] is None
        ids_by_class[cls].append(entry["id"])
    assert {cls: sorted(ids) for cls, ids in rdata["negative_witness_ids_by_class"].items()} == {
        cls: sorted(ids) for cls, ids in ids_by_class.items()
    }

    # No live defect is left without a WITNESS line: the report lists none, and the WITNESS entries of class
    # bug name the ten live defects, each exactly once.
    assert rdata["live_defect_count"] == 0
    assert rdata["live_defect_ids"] == []
    assert rdata["live_defects"] == []
    witness_bug_ids = [diff for cls, _f, _l, diff in WITNESS_CATALOGUE.values() if cls == "bug"]
    assert sorted(str(diff) for diff in witness_bug_ids) == sorted(CONFIRMED_BUG_IDS)
    assert [entry["diff_report_id"] for entry in witnesses if entry["classification"] == "bug"] == witness_bug_ids

    diff_summary = rdata["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed" and diff_summary["passed"] is True
    assert diff_summary["frama_c_version"] == "35.0~~dev"
    assert diff_summary["known_bug_ids"] == sorted(CONFIRMED_BUG_IDS)
    assert diff_summary["known_bugs_reproduced_live"] == sorted(CONFIRMED_BUG_IDS)
    assert diff_summary["rejected_candidate_ids"] == sorted(REJECTED_CANDIDATE_IDS)
    assert diff_summary["documented_precondition_ids"] == []
    core = diff_summary["multidim_core"]
    assert core["available"] is True, "rocq_report.json was produced without the Multidim_core differential section"
    assert core["status"] == "passed" and core["checks"] > 0
    assert core["soundness_failures"] == 0 and core["crashes"] == 0 and core["failure_samples"] == 0
    framac = diff_summary["framac"]
    assert framac["catalogued_defects"] == len(CONFIRMED_BUG_IDS)
    assert framac["catalogued_defects_not_reproduced"] == 0
    assert framac["catalogued_defects_where_multidim_core_fails"] == 0
    assert framac["failures_unexplained"] == 0
    assert framac["failures_attributed_to_known_bugs"] == framac["failures_not_in_control_run"]
    assert framac["failures_also_in_control_run"] == 0 and framac["control_run_failures"] == 0
    assert rdata["notes"] == []

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file[BRIDGE_FILE]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file[BRIDGE_FILE]
    assert cc_bridge["closed_count"] == 0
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
        ["extracted/multidim_core_rocq.ml", "extracted/multidim_core_rocq.mli", *SHARED_SHIM_FILES]
    )


def _assert_run_stat_no_crash(stat: dict[str, Any], where: str) -> None:
    """One Frama-C run of the report: it ended, it was checked, and it shares no failure with its control."""
    assert stat["crash"] is None, f"{where}: crash {stat['crash']}"
    assert stat["checks"] > 0, f"{where}: no check"
    assert stat["failures_also_in_control_run"] == 0, f"{where}: failures shared with the control run"
    for key in ("value_failures", "reachability_failures", "alarms"):
        assert isinstance(stat[key], int) and stat[key] >= 0, f"{where}: {key}"
    assert "-eva" in stat["options"]


def _assert_run_stat_clean(stat: dict[str, Any], where: str) -> None:
    """One Frama-C run of the report without any failure."""
    _assert_run_stat_no_crash(stat, where)
    for key in ("value_failures", "reachability_failures"):
        assert stat[key] == 0, f"{where}: {key} = {stat[key]}"


def _glue_stats(line: str) -> dict[str, int]:
    """The counters of a [mcore-stat] line of Part E."""
    assert line.startswith("[mcore-stat] "), line
    stats = {key: int(val) for key, val in re.findall(r"\b([a-z_]+)=(\d+)", line)}
    for key in (
        "limit",
        "reads",
        "reads_answered",
        "reads_bottom",
        "reads_unknown_location",
        "writes_strong",
        "writes_weak",
        "writes_unknown_offset",
        "writes_refused",
        "writes_unknown_bases",
        "symbolic_bounds",
        "constant_bounds",
        "incr_shift",
        "incr_forget",
        "copies",
        "copies_unknown",
        "reinforce",
        "reinforce_refused",
        "joins",
        "widens",
    ):
        assert key in stats, f"{key} missing in {line!r}"
    return stats


def _assert_known_bug_valid(entry: dict[str, Any], model_checks: dict[str, dict[str, Any]]) -> None:
    """One entry of known_bugs: a defect of the upstream domain reproduced on live Frama-C."""
    bug_id = entry["bug_id"]
    assert entry["class"] == "known_bug" and entry["part"] == "catalogue"
    assert entry["category"] == BUG_CATEGORIES[bug_id]
    assert entry["reproduced_live"] is True, f"{bug_id}: not reproduced live"
    assert entry["status"] == "reproduced_live"
    for key in (
        "hunt_id",
        "location",
        "description",
        "sound_behaviour",
        "reproducer_file",
        "reproducer",
        "command",
        "control_command",
        "observed",
        "multidim_core_command",
        "multidim_core_sound_basis",
    ):
        assert isinstance(entry[key], str) and entry[key], f"{bug_id}: empty {key}"
    assert entry["location"].startswith(UPSTREAM_DIR), f"{bug_id}: location {entry['location']}"
    reproducer = BUG_REPRODUCERS[bug_id]
    assert entry["reproducer_file"] == f"./live/{reproducer}"
    assert entry["command"].endswith(f" {reproducer}") and entry["control_command"].endswith(f" {reproducer}")
    assert " -eva-domains multidim " in entry["command"]
    assert "-eva-domains" not in entry["control_command"]
    # The control run is the same command without the domain.
    assert entry["command"].replace(" -eva-domains multidim ", " ") == entry["control_command"]
    # Every reproducer is defined C: the sanitizer build is clean and prints what the plain builds print.
    assert entry["concrete_sanitizer"] == "clean", f"{bug_id}: sanitizer says {entry['concrete_sanitizer']}"
    reached = set(entry["concrete_reached"])
    dead = set(entry["points_dead_for_multidim_but_reached"])
    assert reached, f"{bug_id}: the concrete run reaches no point"
    assert reached <= set(entry["framac_control_shows"]), f"{bug_id}: the control run misses a reached point"
    assert entry["framac_multidim_alarms"] == 0
    if entry["category"] == "soundness":
        # A point the compiled program reaches is dead for Eva with the multidim domain, without alarm,
        # while the same analysis without the domain shows it.
        assert entry["framac_multidim_exit_code"] == 0
        assert dead and dead <= reached, f"{bug_id}: no reached point is dead for the multidim domain"
        assert not (dead & set(entry["framac_multidim_shows"]))
    else:
        # A crash: the analysis with the domain stops with an error code, the control run ends normally.
        assert entry["framac_multidim_exit_code"] not in (0, None), f"{bug_id}: no error exit code"
        assert entry["framac_multidim_shows"] == [] and not dead
        assert f"exit code {entry['framac_multidim_exit_code']}" in entry["observed"]

    # The extracted Multidim_core, run by Eva through the glue of the probe on the same reproducer.
    assert " -eva-domains multidim-core " in entry["multidim_core_command"]
    assert "-load-module ./diff_probe.cmxs" in entry["multidim_core_command"]
    assert reached <= set(entry["multidim_core_shows"]), f"{bug_id}: multidim-core misses a reached point"
    assert entry["multidim_core_shows_every_concrete_point"] is True
    assert entry["multidim_core_reproducer_run_ok"] is True
    inside = entry["inside_modelled_core"]
    assert inside is (bug_id in MODEL_LEVEL_BUG_CHECKS), f"{bug_id}: inside_modelled_core = {inside}"
    if inside:
        check = entry["multidim_core_model_check"]
        assert check == MODEL_LEVEL_BUG_CHECKS[bug_id]
        assert model_checks[check]["bug_id"] == bug_id and model_checks[check]["passed"] is True
        assert entry["multidim_core_model_check_passed"] is True
    else:
        assert entry["multidim_core_model_check"] is None and entry["multidim_core_model_check_passed"] is None
        assert entry["multidim_core_sound_basis"].startswith("outside the modelled core")
    # Soundness of the extracted operations is stated for two defects only, never denied.
    assert entry["multidim_core_sound"] is (True if bug_id in CORE_SOUND_BUG_IDS else None)


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of multidim-verified/diff/diff_report.json."""
    assert data["schema_version"] == 1
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"] == "35.0~~dev"
    assert data["ocaml_version"] == "5.5.2"
    for key in ("framac_unexplained_samples", "framac_control_failure_samples", "multidim_core_failure_samples"):
        assert data[key] == [], f"{key} is not empty"
    assert data["documented_preconditions"] == []

    config = data["config"]
    # The self-test switches of run_diff.sh must be off in a shipped report.
    assert config["self_test_mutation"] == "0"
    assert config["self_test_core_fault"] == ""
    assert config["unparsed_value_texts_counted_as_top"] == 0
    assert config["base_options"] == BASE_OPTIONS
    assert "gcc and clang" in config["ground_truth_compilers"]
    assert len(config["part_b_configurations"]) == len(PART_B_CONFIGURATIONS)
    assert len(config["part_b_controls"]) == len(PART_B_CONTROLS)
    assert len(config["part_e_configurations"]) == len(PART_E_CONFIGURATIONS)
    for options in config["part_b_configurations"]:
        assert options.startswith(f"{BASE_OPTIONS} -eva-domains multidim"), options
    for options in config["part_b_controls"]:
        assert options.startswith(BASE_OPTIONS) and "-eva-domains" not in options
    for options in config["part_e_configurations"]:
        assert " -eva-domains multidim-core" in options and "-load-module ./diff_probe.cmxs" in options
    # The option of 34.0~beta is -eva-multidim-segment-limit, and it refuses values below 3.
    all_options = " ".join(config["part_b_configurations"])
    assert "-eva-multidim-slice-limit" not in json.dumps(data)
    limits = [int(x) for x in re.findall(r"-eva-multidim-segment-limit (\d+)", all_options)]
    assert limits and min(limits) >= 3
    assert "-eva-multidim-disjunctive-invariants" in all_options

    # Part A: four-way C99 oracle, and one sanitizer run.
    programs = len(_oracle_programs())
    part_a = data["part_a_oracle"]
    assert part_a["four_way_agreement"] is True
    assert part_a["programs"] == programs
    assert part_a["records"] >= 15000, "the oracle contract asks for at least 15,000 records"
    assert "-fsanitize=address,undefined" in part_a["sanitizers"] and ": clean" in part_a["sanitizers"]

    # Part B: live Frama-C multidim domain on the oracle programs, with control runs without the domain.
    part_b = data["part_b_live_multidim"]
    assert part_b["programs"] == programs
    assert part_b["records"] == part_a["records"]
    assert part_b["program_points"] > 0
    controls = {c["name"]: c for c in part_b["controls"]}
    assert list(controls) == list(PART_B_CONTROLS)
    for name, control in controls.items():
        assert "-eva-domains" not in control["options"] and control["options"] in config["part_b_controls"]
        _assert_run_stat_clean(control, f"part B {name}")
    checks_per_run = controls["control_default"]["checks"]
    assert [c["name"] for c in part_b["configurations"]] == list(PART_B_CONFIGURATIONS)
    live_failures = 0
    for stat in part_b["configurations"]:
        # A run of the upstream domain may fail: its failures are counted and attributed below.
        _assert_run_stat_no_crash(stat, f"part B {stat['name']}")
        assert stat["options"] in config["part_b_configurations"]
        control = controls[stat["control"]]
        assert stat["checks"] == control["checks"] == checks_per_run
        # The control run keeps every option of the run but those of the multidim domain.
        own_options = [word for word in stat["options"].split() if "multidim" not in word]
        assert set(control["options"].split()) <= set(own_options), f"part B {stat['name']}: control options"
        live_failures += stat["value_failures"] + stat["reachability_failures"]
    adds = part_b["what_multidim_adds"]
    assert adds["only_in_multidim_run"] == 0 and adds["cvalue_tighter"] >= 0 and adds["incomparable"] >= 0

    # Every discrepancy of the upstream domain is attributed to a catalogued defect; none is unexplained.
    known_ids = [entry["bug_id"] for entry in data["known_bugs"]]
    failing = part_b["programs_with_failures_not_in_control_run"]
    assert part_b["failures_unexplained"] == 0
    assert part_b["failures_attributed_to_known_bugs"] == live_failures == sum(p["failures"] for p in failing)
    names = {prog.prog_id: prog.name for prog in _oracle_programs()}
    for prog in failing:
        assert names[prog["program"]] == prog["name"] and prog["name"].startswith(f"{prog['family']}_")
        assert prog["attributed_to"] in known_ids, f"{prog['name']}: attributed to {prog['attributed_to']}"
        assert prog["failures"] > 0 and prog["sample"]
        assert set(prog["configurations"]) <= set(PART_B_CONFIGURATIONS)
        # The attribution rests on counterfactual runs made by hand; the report must say so.
        assert "manual counterfactual runs" in prog["evidence"]
        assert "not replayed by run_diff.sh" in prog["evidence"]
    for sample in data["framac_attributed_samples"]:
        assert sample["part"] == "B" and sample["also_in_control_run"] is False
        assert sample["configuration"] in PART_B_CONFIGURATIONS

    # Part D: direct calls of the extracted operations, with an executable transcription of gamma.
    part_d = data["part_d_direct_calls"]
    assert part_d["status"] == "passed"
    assert part_d["cases"] == data["random_cases"] == part_d["counters"]["cases"]
    assert part_d["soundness_failures"] == 0 and part_d["model_check_failures"] == 0
    assert part_d["failure_samples"] == []
    counters = part_d["counters"]
    assert all(isinstance(value, int) and value >= 0 for value in counters.values())
    assert counters["inclusion_not_reflexive"] == 0
    assert counters["get_after_strong_set"] == counters["strong_writes"] > 0
    assert counters["join_operands"] == counters["joins"] + counters["widens"]
    model_checks = {check["name"]: check for check in part_d["model_checks"]}
    assert sorted(model_checks) == sorted(MODEL_LEVEL_BUG_CHECKS.values())
    for check in model_checks.values():
        assert check["passed"] is True, f"{check['name']} failed"
        assert check["statement"] and check["observed"]

    # Part E: the extracted Multidim_core run by Eva as the domain multidim-core through the glue of the probe.
    part_e = data["part_e_multidim_core"]
    assert part_e["available"] is True and part_e["status"] == "passed"
    assert part_e["eva_domain"] == "multidim-core"
    assert part_e["soundness_failures"] == 0 and part_e["crashes"] == 0
    assert [c["name"] for c in part_e["configurations"]] == list(PART_E_CONFIGURATIONS)
    for stat in part_e["configurations"]:
        _assert_run_stat_clean(stat, f"part E {stat['name']}")
        assert stat["options"] in config["part_e_configurations"]
        assert stat["checks"] == controls[stat["control"]]["checks"]
        stats = _glue_stats(stat["glue_counters"])
        assert f"MCORE_LIMIT={stats['limit']} " in stat["options"]
        assert stats["reads_answered"] <= stats["reads"] and stats["joins"] > 0
    assert part_e["checks"] == sum(c["checks"] for c in part_e["configurations"])
    against_cvalue = part_e["oracle_programs_against_cvalue"]
    assert against_cvalue["cvalue_tighter"] == 0 and against_cvalue["only_in_multidim_core_run"] == 0
    assert against_cvalue["incomparable"] == 0
    assert against_cvalue["multidim_core_tighter"] + against_cvalue["equal"] == part_b["program_points"]
    against_upstream = part_e["oracle_programs_against_upstream_multidim"]
    assert sum(against_upstream.values()) == part_b["program_points"]
    # The points that only the multidim-core run shows are those the upstream run of the same options loses.
    assert against_upstream["only_in_multidim_core_run"] == part_b["program_points"] - (
        adds["multidim_tighter"] + adds["equal"] + adds["cvalue_tighter"] + adds["incomparable"]
    )

    framac = data["framac"]
    assert framac["failures_not_in_control_run"] == live_failures
    assert framac["failures_attributed_to_known_bugs"] == live_failures
    assert framac["failures_unexplained"] == 0
    assert framac["oracle_programs_with_failures"] == len(failing)
    assert framac["failures_also_in_control_run"] == 0 and framac["control_run_failures"] == 0
    assert framac["crashes"] == 0
    assert framac["catalogued_defects"] == len(data["known_bugs"]) == len(CONFIRMED_BUG_IDS)
    assert framac["catalogued_defects_not_reproduced"] == 0
    assert framac["catalogued_defects_where_multidim_core_fails"] == 0

    # Catalogue: live defects and rejected candidates only. Model-level findings (design_ / precond_) are
    # in NegativeWitnesses.v and rocq_report.json, never here.
    assert known_ids == list(CONFIRMED_BUG_IDS)
    for entry in data["known_bugs"]:
        _assert_known_bug_valid(entry, model_checks)
    hunt_ids = [entry["hunt_id"] for entry in data["known_bugs"]]
    assert hunt_ids == [f"F{index:02d}" for index in range(1, len(CONFIRMED_BUG_IDS) + 1)]

    rejected = data["rejected_candidates"]
    assert [entry["bug_id"] for entry in rejected] == list(REJECTED_CANDIDATE_IDS)
    for entry in rejected:
        assert entry["class"] == "rejected" and entry["category"] == "rejected"
        for key in ("location", "description", "evidence"):
            assert isinstance(entry[key], str) and entry[key], f"{entry['bug_id']}: empty {key}"
        assert "manual container runs not replayed by this script" in entry["evidence"]
    other_keys = [key for key in data if key.startswith("design")]
    assert not other_keys, f"unexpected catalogue sections: {other_keys}"


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in MULTIDIM_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/multidim_core_rocq.ml",
        "rocq/extracted/multidim_core_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_multidim_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        *(f"diff/live/{name}" for name in BUG_REPRODUCERS.values()),
        "tests/test_multidim_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_MULTIDIM_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(MULTIDIM_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == ["multidim_core_rocq.ml", "multidim_core_rocq.mli"], f"Unexpected extracted/: {extracted}"
    live = sorted(p.name for p in LIVE_DIR.iterdir())
    expected_live = sorted([*BUG_REPRODUCERS.values(), "exec_union_padding.c", "manifest.json"])
    assert live == expected_live, f"Unexpected files in diff/live/: {live}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name MultidimVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src
    for domain in SIBLING_DOMAINS:
        assert (REPO_ROOT / domain / "rocq" / "dune").is_file(), f"sibling theory {domain} is missing"


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    build_suffixes = (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".aux")
    ocaml_suffixes = (".cmi", ".cmx", ".cmo", ".o", ".cmxs")
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith(build_suffixes + ocaml_suffixes)) or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under multidim-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge = _rocq_source(BRIDGE_FILE)
    imports = " ".join(re.findall(r"^From compcert Require Import([^.]*)\.", bridge, re.M)).split()
    for module in ("Integers", "Values", "Memory", "Memdata", "Globalenvs", "Events", "Ctypes", "Cop", "Clight"):
        assert module in imports, f"the bridge does not import compcert's {module}"
    assert "ClightBigstep" in imports
    for name in MULTIDIM_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(
            r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome|val|memval|type|composite)\b",
            src,
            re.M,
        )
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"
        # CompCert enters through the bridge only: the domain itself is stated on plain integers and trees.
        if name not in (BRIDGE_FILE, "Extract.v"):
            assert "compcert" not in src, f"{name} must not depend on CompCert"


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    imported: set[str] = set()
    for name in MULTIDIM_V_FILES:
        imported.update(re.findall(r"^From\s+(\w+Verified)\s+Require", _rocq_source(name), re.M))
    # The dune stanza lists five sibling theories; the proofs use IvalVerified and CvalueVerified directly.
    assert imported == {"MultidimVerified", "IvalVerified", "CvalueVerified"}, sorted(imported)
    types_src = _rocq_source("MultidimTypes.v")
    assert "From IvalVerified Require IvalSpec IvalLattice." in types_src
    assert "From CvalueVerified Require CvalTypes." in types_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing multidim-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: multidim-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Multidim_core is integer-only and ships the Zarith shim only: {shims}"
    assert _load_rocq_report()["zarith_shim_sha256"] == _sha256(ROCQ_DIR / "zarith_shim.ml")


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_gauges() -> None:
    multidim_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    gauges_df = (REPO_ROOT / "gauges-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in multidim_df and b"LABEL" in gauges_df
    assert multidim_df.split(b"LABEL", 1)[0] == gauges_df.split(b"LABEL", 1)[0], (
        "multidim-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "gauges-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"Multidim_core" in multidim_df.split(b"LABEL", 1)[1]
    assert b"\nRUN " not in multidim_df.split(b"LABEL", 1)[1], "no layer may follow LABEL"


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
    assert sum(1 for p in paths if p.parent == LIVE_DIR) == len(CONFIRMED_BUG_IDS) + 2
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
    paths = [ROCQ_DIR / name for name in MULTIDIM_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in MULTIDIM_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in MULTIDIM_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in MULTIDIM_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert not _theorem_names("Extract.v"), "Extract.v must not state theorems"
    assert REALS_ONLY_THEOREMS <= theorems
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert not (REALS_ONLY_THEOREMS & COMPCERT_PARAM_THEOREMS)
    assert HEADLINE_THEOREMS <= theorems, sorted(HEADLINE_THEOREMS - theorems)
    # The bridge theorems are exactly the two axiom classes: no theorem of the bridge is closed, and no
    # theorem outside the bridge belongs to an axiom class.
    bridge_theorems = {t for t in theorems if t.startswith("MultidimCompCertBridge.")}
    assert bridge_theorems == REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    # Every theorem whose statement mentions ClightBigstep.exec_stmt is in the CompCert-parameter class, and
    # every theorem of that class mentions it.
    statements = _theorem_statements(BRIDGE_FILE)
    assert len(statements) == len(bridge_theorems)
    over_exec_stmt = {f"MultidimCompCertBridge.{thm}" for thm, text in statements.items() if "exec_stmt" in text}
    assert over_exec_stmt == COMPCERT_PARAM_THEOREMS
    assert len(theorems) == len(directives) == 124


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_ml = ROCQ_DIR / "extracted" / "multidim_core_rocq.ml"
    extracted_mli = ROCQ_DIR / "extracted" / "multidim_core_rocq.mli"
    for path in (extracted_ml, extracted_mli):
        code = _strip_ocaml_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
        assert "Float_shim" not in code, f"{path.name}: float shim in an integer-only domain"
        assert not re.search(r"\bfloat\b", code), f"{path.name}: float type in an integer-only domain"
    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes|Q)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    assert set(re.findall(r"\bZarith_shim\.([A-Za-z0-9_]+)", ml_code)) == EXTRACTED_ZARITH_NAMES
    shim_src = (ROCQ_DIR / "zarith_shim.ml").read_text(encoding="utf-8")
    for shim_name in sorted(EXTRACTED_ZARITH_NAMES - {"z"}):
        assert re.search(rf"^let {shim_name}\b", shim_src, re.M), f"zarith_shim.ml does not define {shim_name}"
    # Stdlib.succ realizes the successor of nat. The modules Nat and Pos used by the code are the ones the
    # extraction itself defines in this file, not Zarith's.
    assert set(re.findall(r"\bStdlib\.[A-Za-z_.]+", ml_code)) == {"Stdlib.succ"}
    used_modules = set(re.findall(r"\b([A-Z][A-Za-z0-9_]*)\.[a-z_]", ml_code)) - {"Stdlib", "Zarith_shim"}
    defined_modules = set(re.findall(r"^module ([A-Z][A-Za-z0-9_]*) =", ml_code, re.M))
    assert used_modules <= defined_modules, f"modules used but not defined here: {used_modules - defined_modules}"
    # The inexact realizations declared in Extract.v are outside the extraction closure.
    for stub in INEXACT_EXTRACTION_STUBS:
        assert stub not in ml_code, f"inexact extraction stub {stub} reached the extracted code"

    rdata = _load_rocq_report()
    assert rdata["extracted_sha256"] == {
        "extracted/multidim_core_rocq.ml": _sha256(extracted_ml),
        "extracted/multidim_core_rocq.mli": _sha256(extracted_mli),
    }, "the committed extraction is not the one verify.sh audited"


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_MULTIDIM_OPS) == 63
    assert len(set(REQUIRED_MULTIDIM_OPS)) == len(REQUIRED_MULTIDIM_OPS)

    mli_values = _mli_api_values()
    assert len(set(mli_values)) == len(mli_values)
    assert sorted(mli_values) == sorted(REQUIRED_MULTIDIM_OPS)

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "multidim_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for multidim_core_rocq.ml"
    listed = re.findall(r"\bMultidimApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert listed == list(REQUIRED_MULTIDIM_OPS), "Extraction command and REQUIRED_MULTIDIM_OPS differ"
    assert len(extraction.group(1).split()) == len(listed), "the Extraction command lists non-API values"

    api_src = _rocq_source("MultidimApi.v")
    defined = re.findall(r"^\s*Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    assert defined == list(REQUIRED_MULTIDIM_OPS)
    # The interface is made of plain wrappers: it states no theorem and exports no upstream variant.
    assert not _theorem_names("MultidimApi.v") and not _lemma_names("MultidimApi.v")
    assert not [op for op in REQUIRED_MULTIDIM_OPS if "upstream" in op]

    # The guarded operations exist in NegativeWitnesses.v only: neither the interface nor the extraction
    # has them, and api_ao_add_index is the unchecked operation.
    assert "Definition api_ao_add_index : oracle -> aoffset -> mbound -> option aoffset := ao_add_index." in api_src
    witness_src = _rocq_source("NegativeWitnesses.v")
    extracted_ml = (ROCQ_DIR / "extracted" / "multidim_core_rocq.ml").read_text(encoding="utf-8")
    for definition in WITNESS_ONLY_DEFINITIONS:
        defines = rf"^(Definition|Fixpoint|Record|Inductive)\s+{definition}\b"
        assert re.search(defines, witness_src, re.M), definition
        assert not re.search(rf"\b{definition}\b", api_src), f"{definition} reached MultidimApi.v"
        assert not re.search(rf"\b{definition}\b", extracted_ml), f"{definition} reached the extraction"
        for name in MULTIDIM_V_FILES:
            if name not in ("NegativeWitnesses.v", "Extract.v"):
                assert not re.search(rf"\b{definition}\b", _rocq_source(name)), f"{definition} is used in {name}"

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "Multidim_core_rocq" in probe_src
    for op in ("api_set", "api_get", "api_join", "api_widen", "api_incr_bound", "api_ao_of_ival", "api_is_included"):
        assert re.search(rf"\.{op}\b", probe_src), f"diff_probe.ml does not call {op}"

    assert _load_rocq_report()["exported_operations_count"] == len(mli_values)


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)

    for name in MULTIDIM_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    # The figures of this domain, pinned.
    assert rdata["theorem_count"] == 124
    assert rdata["lemma_count"] == 267
    assert rdata["closed_under_global_context_count"] == 95
    assert rdata["stdlib_reals_only_count"] == 24
    assert rdata["stdlib_reals_and_compcert_count"] == 5
    assert rdata["theorems_by_file"]["NegativeWitnesses.v"] == 28

    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    named: set[str] = set()
    for entry in rdata["negative_witnesses"]:
        for thm in entry["refutations"] + entry["fixed_theorems"] + entry["companions"]:
            assert thm in nw_theorems, f"{entry['id']}: {thm} is not a Theorem of NegativeWitnesses.v"
            assert thm not in named, f"{thm} belongs to two entries"
            named.add(thm)
    assert named == nw_theorems, f"theorems outside every entry: {sorted(nw_theorems - named)}"
    # A refutation is stated as the negation of a specification, its fixed counterpart is not.
    for thm, statement in _theorem_statements("NegativeWitnesses.v").items():
        text = statement.lstrip(" :\n")
        if thm.startswith("refute_"):
            assert text.startswith("~"), f"{thm} is not stated as a negation"
        if thm.startswith("fixed_"):
            assert "~" not in text, f"{thm} is stated with a negation"


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_diff_report()
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 600
    assert data["part_a_oracle"]["records"] >= 20000
    assert data["part_e_multidim_core"]["checks"] >= 100000
    assert data["framac"]["oracle_programs_with_failures"] == 3

    # The discrepancies of the upstream domain on the oracle programs are attributed to the two unsigned-wrap
    # defects and to nothing else.
    attributed = {
        p["name"]: p["attributed_to"] for p in data["part_b_live_multidim"]["programs_with_failures_not_in_control_run"]
    }
    assert attributed == {
        "seg_idx_unsigned_wrap": "bug_multidim_unsigned_wrap_bound",
        "seg_idx_unsigned_down_wrap": "bug_multidim_unsigned_wrap_incr",
        "md_idx_unsigned": "bug_multidim_unsigned_wrap_bound",
    }

    by_id = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    union = by_id["bug_multidim_union_padding"]
    assert union["points_dead_for_multidim_but_reached"] == ["after"]
    assert union["location"].startswith(f"{UPSTREAM_DIR}typed_memory.ml:228")
    memexec = by_id["bug_multidim_memexec_stale_bounds"]
    # The defect needs the memexec cache: with -eva-no-memexec the upstream domain shows every point.
    assert "-eva-no-memexec" in memexec["extra_run"]["command"]
    assert set(memexec["concrete_reached"]) <= set(memexec["extra_run"]["shows"])
    assert sorted(memexec["points_dead_for_multidim_but_reached"]) == ["end2", "hit"]
    addrof = by_id["bug_multidim_oracle_addrof_crash"]
    assert addrof["framac_multidim_exit_code"] == 4
    assert "This type of array index expression is not supported" in addrof["observed"]
    empty = by_id["bug_multidim_partition_empty_crash"]
    assert empty["framac_multidim_exit_code"] == 125
    assert f"{UPSTREAM_DIR}segmentation.ml" in empty["observed"] and "Assertion failed" in empty["observed"]

    # The report itself says that the repair of three defects is not in the extracted interface.
    assert (
        "guard_no_wrap exists in NegativeWitnesses.v only"
        in (by_id["bug_multidim_unsigned_wrap_bound"]["multidim_core_sound_basis"])
    )
    assert "the caller must pass None" in by_id["bug_multidim_unsigned_wrap_incr"]["multidim_core_sound_basis"]
    assert (
        "add_index_checked exists in NegativeWitnesses.v only"
        in (by_id["bug_multidim_pointer_index_range"]["multidim_core_sound_basis"])
    )
    rejected = {entry["bug_id"]: entry for entry in data["rejected_candidates"]}
    assert "refuses values below 3" in rejected["cand_multidim_segment_limit_below_three"]["description"]


@pytest.mark.unit
def test_live_reproducers_match_the_report() -> None:
    data = _load_diff_report()
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert 'LIVE_DIR="${SCRIPT_DIR}/live"' in run_diff
    for entry in data["known_bugs"]:
        bug_id = entry["bug_id"]
        path = (DIFF_DIR / entry["reproducer_file"]).resolve()
        assert path == (LIVE_DIR / BUG_REPRODUCERS[bug_id]).resolve()
        text = path.read_text(encoding="utf-8")
        # The report embeds the lines of the reproducer it ran: they are those of the committed file.
        assert entry["reproducer"].split("\n") == text.splitlines(), f"{bug_id}: the report ran another text"
        # One file for Frama-C and for the compiled run.
        assert "#ifdef __FRAMAC__" in text and "Frama_C_show_each_" in text
        opts = re.findall(r"^// OPTS: (.*)$", text, re.M)
        assert opts, f"{path.name}: no OPTS line"
        assert f" {opts[0]} {path.name}" in entry["command"], f"{bug_id}: the command does not use the OPTS line"
        for point in entry["concrete_reached"]:
            assert re.search(rf"\b(MARK|SHOW)\({point}\b", text), f"{path.name}: no point {point}"


@pytest.mark.unit
def test_witness_and_live_catalogue_is_consistent_across_sources() -> None:
    witness_lines = _witness_lines()
    assert witness_lines == WITNESS_CATALOGUE
    raw_witness = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    # Every live defect has a WITNESS line: the file has no other kind of machine-readable line.
    assert not re.search(r"^\s*LIVE\s+\w+=", raw_witness, re.M), "a LIVE line is back in NegativeWitnesses.v"

    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    report_entries = {entry["stem"]: entry for entry in rdata["negative_witnesses"]}
    assert sorted(report_entries) == sorted(witness_lines)
    known = {entry["bug_id"]: entry for entry in ddata["known_bugs"]}
    rejected = {entry["bug_id"] for entry in ddata["rejected_candidates"]}
    assert not (set(known) & rejected)
    all_ids = [e["bug_id"] for e in ddata["known_bugs"]] + [e["bug_id"] for e in ddata["rejected_candidates"]]
    assert len(set(all_ids)) == len(all_ids), "catalogue ids must be unique"
    assert all(i.startswith("bug_multidim_") for i in known) and all(i.startswith("cand_multidim_") for i in rejected)

    # WITNESS lines: an entry of class bug names a known bug reproduced live, in the same upstream file.
    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    statements = _theorem_statements("NegativeWitnesses.v")
    stem_of_bug: dict[str, str] = {}
    for stem, (cls, upstream_file, lines, diff_id) in witness_lines.items():
        assert cls in WITNESS_CLASSES
        entry = report_entries[stem]
        assert (entry["classification"], entry["upstream_lines"], entry["diff_report_id"]) == (cls, lines, diff_id)
        numbers = _span_numbers(lines)
        assert all(1 <= n <= UPSTREAM_FILE_LINES[upstream_file] for n in numbers), f"{stem}: lines {lines}"
        # Every entry has at least one closed refutation theorem and one fixed counterpart, in the file itself.
        refutations = sorted(t for t in nw_theorems if re.fullmatch(rf"refute_{stem}(_[a-z0-9_]+)?", t))
        fixed = sorted(t for t in nw_theorems if re.fullmatch(rf"fixed_{stem}(_[a-z0-9_]+)?_satisfies_spec", t))
        assert refutations and refutations == sorted(entry["refutations"]), f"{stem}: refutation theorems"
        assert fixed and fixed == sorted(entry["fixed_theorems"]), f"{stem}: fixed theorems"
        for thm in refutations:
            assert re.match(r"\s*~", statements[thm].split(":", 1)[1]), f"{thm} is not a negation"
            assert f"NegativeWitnesses.{thm}" in rdata["closed_under_global_context_theorems"], f"{thm} not closed"
        if cls == "bug":
            assert diff_id is not None and diff_id in known, f"{stem}: bug entry without a known_bugs entry"
            assert diff_id not in stem_of_bug, f"{diff_id} is named by two WITNESS lines"
            assert known[diff_id]["reproduced_live"] is True
            assert upstream_file in known[diff_id]["location"], f"{stem}: {upstream_file} not in the location"
            # Every bound of the cited spans is a line number of the location of the defect.
            assert set(numbers) <= _location_numbers(known[diff_id]["location"]), f"{stem}: lines {lines}"
            stem_of_bug[diff_id] = stem
        else:
            # A model-level finding is never a live defect: no known_bugs entry may be named.
            assert diff_id is None or diff_id in rejected, f"{stem}: {cls} entry names a live defect"
            assert stem not in REDUCED_MODEL_STEMS

    # Each known bug is the diff= of exactly one WITNESS line of class bug (with a refutation theorem, above).
    assert stem_of_bug == _witness_bug_stems()
    assert set(stem_of_bug) == set(known) == set(CONFIRMED_BUG_IDS)
    assert all(entry["reproduced_live"] is True for entry in known.values())
    assert len(known) == len(stem_of_bug) == 10

    # Five defects have their theorems on the types and operations of Multidim_core: those the diff report
    # places inside the modelled core. The five others have theorems on reduced models of the glue only, and
    # the diff report still (rightly) places them outside the modelled core.
    inside = {bug_id for bug_id, entry in known.items() if entry["inside_modelled_core"]}
    on_core = {bug_id for bug_id, stem in stem_of_bug.items() if stem not in REDUCED_MODEL_STEMS}
    on_reduced = {bug_id for bug_id, stem in stem_of_bug.items() if stem in REDUCED_MODEL_STEMS}
    assert on_core == inside == set(MODEL_LEVEL_BUG_CHECKS)
    assert on_reduced == set(known) - inside and len(on_reduced) == len(REDUCED_MODEL_STEMS) == 5
    assert set(REDUCED_MODEL_STEMS) <= set(witness_lines)
    reduced_names = (
        "rstate",
        "ref_inv",
        "assign_refs",
        "bexp",
        *(n for pair in REDUCED_MODEL_STEMS.values() for n in pair),
    )
    for stem, (spec, upstream_op) in REDUCED_MODEL_STEMS.items():
        upstream_file = witness_lines[stem][1]
        # A reduced-model defect is in the glue, or needs a bound the model cannot express.
        assert upstream_file in UPSTREAM_GLUE_FILES or stem == "linearity_addrof", stem
        refutation = statements[f"refute_{stem}"]
        assert re.search(rf"\b{spec}\b", refutation) and re.search(rf"\b{upstream_op}\b", refutation), refutation
        assert re.search(rf"\b{spec}\b", statements[f"fixed_{stem}_satisfies_spec"]), stem
    # The theorems of the entries on Multidim_core use no reduced model.
    for stem in set(witness_lines) - set(REDUCED_MODEL_STEMS):
        for thm, text in statements.items():
            if re.match(rf"(refute|fixed|companion)_{stem}(_|$)", thm):
                used = [name for name in reduced_names if re.search(rf"\b{name}\b", text)]
                assert not used, f"{thm} is stated on a reduced model: {used}"
    assert set(rdata["diff_report"]["known_bug_ids"]) == set(known)
    assert set(rdata["diff_report"]["rejected_candidate_ids"]) == rejected
    assert rdata["diff_report"]["top_level_keys"] == sorted(ddata)

    # The header of NegativeWitnesses.v says in words what the catalogue says.
    header = " ".join(raw_witness.split("From Stdlib", 1)[0].split())
    assert "are stated on the types and operations of Multidim_core" in header
    assert "Multidim_core has no model of that glue" in header
    assert "REDUCED models defined in this file from the cited lines" in header
    assert "the live evidence is the replay of the differential probe" in header
    core_part, reduced_part = header.split("are stated on the types and operations of Multidim_core", 1)
    for stem in set(witness_lines) - set(REDUCED_MODEL_STEMS):
        assert f"[{stem}]" in core_part.rsplit("diff=none", 1)[1], f"header: {stem} is not listed as on Multidim_core"
    assert "The five others are defects of the glue" in reduced_part


@pytest.mark.unit
def test_c99_oracle_contract() -> None:
    src = (DIFF_DIR / "c99_multidim_oracle.c").read_text(encoding="utf-8")
    programs = _oracle_programs()
    assert len(programs) == _load_diff_report()["part_a_oracle"]["programs"] == 153
    assert f"This file holds {len(programs)} small" in src
    assert len({p.name for p in programs}) == len(programs), "program names must be unique"
    # The macros are plain assignments without the & operator, so that they never make a local address-taken.
    for macro in ("OBSERVE", "OBSERVE_BASE", "SNAP"):
        definition = re.search(rf"^#define {macro}\(.*?\n(?:.*\\\n)*.*\n", src, re.M)
        assert definition, f"macro {macro} not found"
        assert "&" not in definition.group(0), f"macro {macro} uses the & operator"
    assert src.index("#include <stdint.h>") < src.index("PROG-BEGIN id=1 ")
    assert src.index(f"PROG-END id={len(programs)} ") < src.index("#include <stdio.h>")
    # The kind "ofs" of the gauges oracle and its OBSERVE_BASE line are not used here.
    assert "    OBSERVE_BASE(" not in src

    # TYPES blocks: file scope, immediately before the PROG-BEGIN line of their program, tags p<n>_.
    blocks: dict[int, str] = {}
    for match in re.finditer(r"^/\* TYPES-BEGIN id=(\d+) \*/\n(.*?)^/\* TYPES-END id=(\d+) \*/\n", src, re.M | re.S):
        prog_id = int(match.group(1))
        assert prog_id == int(match.group(3)) and prog_id not in blocks
        assert src[match.end() :].startswith(f"/* PROG-BEGIN id={prog_id} "), f"TYPES block {prog_id} is misplaced"
        tags = re.findall(r"\b(?:struct|union)\s+(\w+)", match.group(2))
        assert tags and all(tag.startswith(f"p{prog_id}_") for tag in tags), f"TYPES block {prog_id}: tags {tags}"
        assert "typedef" not in match.group(2) and not re.search(r":\s*\d+\s*;", match.group(2))
        blocks[prog_id] = match.group(2)
    assert blocks, "no program declares a struct or a union"

    forbidden = re.compile(r"\b(switch|goto|return|sizeof|float|double|typedef|char|short|int|long|unsigned)\b")
    families: dict[str, int] = {}
    snapshots = 0
    for prog in programs:
        where = f"prog_{prog.prog_id}"
        family = prog.name.split("_", 1)[0]
        assert family in ORACLE_FAMILIES, f"{where}: unknown family in {prog.name}"
        families[family] = families.get(family, 0) + 1
        assert prog.inputs and len(prog.inputs) == len(prog.params), f"{where}: one IN line per parameter"
        for (param, lo, hi), decl in zip(prog.inputs, prog.params, strict=True):
            assert int(lo) <= int(hi), f"{where}: empty range for {param}"
            assert re.fullmatch(rf"u?int(8|16|32|64)_t {param}", decl), f"{where}: parameter {decl!r}"
        assert prog.observed, f"{where}: no observed local"
        names = [name for name, _ in prog.observed]
        assert len(set(names)) == len(names), f"{where}: duplicate OBS"
        assert not (set(names) & {param for param, _, _ in prog.inputs}), f"{where}: a parameter is observed"
        for name, kind in prog.observed:
            assert kind in ORACLE_OBS_KINDS, f"{where}: kind {kind}"
            # An observed local is a scalar integer local with an initializer.
            assert re.search(rf"^    u?int(8|16|32|64)_t {name} = [^;]+;$", prog.body, re.M), f"{where}: {name}"

        # Epilogue: OBSERVE(k, <name>) for the k-th OBS line.
        expected_epilogue = [f"    OBSERVE({slot}, {name});" for slot, (name, _kind) in enumerate(prog.observed)]
        assert prog.epilogue.splitlines() == [*expected_epilogue, "}"], f"{where}: unexpected epilogue"

        # Body: no forbidden construct, no macro of the driver, snapshots on observed locals.
        code = re.sub(r"/\*.*?\*/", "", prog.body, flags=re.S)
        hits = sorted(set(forbidden.findall(code)))
        assert not hits, f"{where}: forbidden constructs {hits}"
        assert "?" not in code and "OBSERVE" not in code, where
        called = set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", code)) - {"if", "while", "for", "SNAP"}
        assert not called, f"{where}: function call in a body: {sorted(called)}"
        snaps = re.findall(r"^\s*SNAP\((\d+), (\w+)\);$", prog.body, re.M)
        assert len(snaps) == prog.body.count("SNAP("), f"{where}: a SNAP is not alone on its line"
        assert [int(point) for point, _ in snaps] == list(range(1, len(snaps) + 1)), f"{where}: SNAP points"
        assert {name for _, name in snaps} <= set(names), f"{where}: SNAP of a local that is not observed"
        snapshots += len(snaps)
        # A struct or union tag used by a body is one of the TYPES block of that very program.
        for tag in re.findall(r"\b(?:struct|union)\s+(\w+)", code):
            assert tag.startswith(f"p{prog.prog_id}_") and prog.prog_id in blocks, f"{where}: tag {tag}"

        # Driver lines after PROG-END: typed call thunk and table row.
        assert f"static void call_{prog.prog_id}(const arg_t *v)" in src
        assert f"static const prog_desc_t desc_{prog.prog_id} = {{" in src
    assert snapshots > 0
    assert set(families) == set(ORACLE_FAMILIES), f"families without program: {set(ORACLE_FAMILIES) - set(families)}"
    # The two oracle programs that carry the unsigned-wrap triggers of the attribution table of the probe.
    by_name = {prog.name: prog for prog in programs}
    assert "a[(uint32_t)(i + 4294967295U)] =" in by_name["seg_idx_unsigned_wrap"].body
    assert "for (i = 9U; i < 10U; i--)" in by_name["seg_idx_unsigned_down_wrap"].body

    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert '"${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}"' in run_diff
    assert "for cc in gcc clang; do" in run_diff and "for opt in O2 O0; do" in run_diff
    assert 'cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt"' in run_diff
    assert "-fsanitize=address,undefined -fno-sanitize-recover=all" in run_diff
    assert 'MIN_RECORDS="${DIFF_MIN_RECORDS:-15000}"' in run_diff
    assert 'export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-600}"' in run_diff


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")

    part_b = ddata["part_b_live_multidim"]
    part_d = ddata["part_d_direct_calls"]
    part_e = ddata["part_e_multidim_core"]
    adds = part_b["what_multidim_adds"]
    against_cvalue = part_e["oracle_programs_against_cvalue"]
    against_upstream = part_e["oracle_programs_against_upstream_multidim"]
    figures: dict[str, int] = {
        "theorems": rdata["theorem_count"],
        "lemmas": rdata["lemma_count"],
        "proved statements": rdata["total_proved_statements"],
        "closed theorems": rdata["closed_under_global_context_count"],
        "Reals-only theorems": rdata["stdlib_reals_only_count"],
        "CompCert-parameter theorems": rdata["stdlib_reals_and_compcert_count"],
        "Rocq LoC": rdata["rocq_loc_total"],
        "bridge theorems": rdata["compcert_bridge"]["bridge_theorem_count"],
        "bridge lemmas": rdata["compcert_bridge"]["bridge_lemma_count"],
        "extracted .ml LoC": rdata["ocaml_loc"]["extracted/multidim_core_rocq.ml"],
        "extracted .mli LoC": rdata["ocaml_loc"]["extracted/multidim_core_rocq.mli"],
        "oracle programs": part_b["programs"],
        "oracle records": part_b["records"],
        "oracle program points": part_b["program_points"],
        "checks per run": part_b["controls"][0]["checks"],
        "part B checks": sum(c["checks"] for c in part_b["configurations"]),
        "part B control checks": sum(c["checks"] for c in part_b["controls"]),
        "live failures attributed": part_b["failures_attributed_to_known_bugs"],
        "part D cases": part_d["cases"],
        "part D strong writes": part_d["counters"]["strong_writes"],
        "part D weak writes": part_d["counters"]["weak_writes"],
        "part E checks": part_e["checks"],
        "part B multidim tighter": adds["multidim_tighter"],
        "part B multidim equal": adds["equal"],
        "part E core tighter than cvalue": against_cvalue["multidim_core_tighter"],
        "part E core equal to cvalue": against_cvalue["equal"],
        "part E core equal to upstream": against_upstream["equal"],
        "part E upstream tighter": against_upstream["upstream_multidim_tighter"],
        "part E only in the core run": against_upstream["only_in_multidim_core_run"],
    }
    for label, value in figures.items():
        assert _fmt(value) in readme, f"README.md does not give the {label} figure {_fmt(value)}"
    for label in (
        "theorems",
        "closed theorems",
        "Rocq LoC",
        "oracle records",
        "part E checks",
        "live failures attributed",
    ):
        assert _fmt(figures[label]) in tcb, f"TCB_AUDIT.md does not give the {label} figure"
        assert _fmt(figures[label]) in plan, f"the plan does not give the {label} figure"
    for name in MULTIDIM_V_FILES:
        row = f"| [`./rocq/{name}`](./rocq/{name}) | {rdata['rocq_loc_by_file'][name]:,} | "
        row += f"{rdata['theorems_by_file'][name]} | {rdata['lemmas_by_file'][name]} |"
        assert row in tcb, f"TCB_AUDIT.md: stale table row for {name}"
        plan_row = f"| `{name}` | {rdata['rocq_loc_by_file'][name]:,} | "
        plan_row += f"{rdata['theorems_by_file'][name]} | {rdata['lemmas_by_file'][name]} |"
        assert plan_row in plan, f"the plan: stale table row for {name}"

    # The failures of each failing oracle program, as the README quotes them.
    for prog in part_b["programs_with_failures_not_in_control_run"]:
        assert f"`{prog['name']}`" in readme and _fmt(prog["failures"]) in readme, prog["name"]

    known = {entry["bug_id"]: entry for entry in ddata["known_bugs"]}
    for doc_name, text in (("README.md", readme), ("TCB_AUDIT.md", tcb), ("plan", plan)):
        for bug_id in CONFIRMED_BUG_IDS:
            assert f"`{bug_id}`" in text, f"{doc_name} does not name {bug_id}"
        # Model-level findings are named with their class and never presented as live defects.
        for stem, (cls, _file, _lines, _diff) in WITNESS_CATALOGUE.items():
            if cls != "bug":
                assert f"`{cls}_{stem}`" in text, f"{doc_name} does not name {cls}_{stem}"
                assert f"`bug_{stem}`" not in text and f"`bug_multidim_{stem}`" not in text
        # The option of the user's specification does not exist in 34.0~beta; the docs name the real one.
        assert "`-eva-multidim-segment-limit`" in text, f"{doc_name} does not name the segment-limit option"
        assert "`-eva-multidim-slice-limit`" in text, f"{doc_name} does not say that the slice-limit option is absent"
        # The honesty points of the brief.
        for needle in ("`add_index_checked`", "`guard_no_wrap`", "`api_ao_add_index`", "manual counterfactual runs"):
            assert needle in text, f"{doc_name} does not mention {needle}"
        for glue_file in UPSTREAM_GLUE_FILES:
            assert f"`{glue_file}`" in text, f"{doc_name} does not name the unmodelled file {glue_file}"
        # Every live defect has a WITNESS line and a refutation theorem; five of them on reduced models of the
        # glue, whose faithfulness is an assumption and whose live evidence is the replay of the probe.
        assert "`LIVE`" not in text, f"{doc_name} still speaks of LIVE lines"
        assert "no model, no theorem" not in text and "have no theorem" not in text, f"{doc_name}: stale wording"
        for needle in (
            "closed refutation theorem",
            "types and operations of `Multidim_core`",
            "reduced model",
            "`rstate`",
            "`ref_inv`",
            "`assign_refs`",
            "`bexp`",
            "faithful",
            "assumption",
            "replay of the probe",
            "`inside_modelled_core: false`",
        ):
            assert needle in text, f"{doc_name} does not mention {needle}"
        # Fuel: sufficiency is not proved and exhaustion was not measured; no claim that it was enough.
        assert "uel exhaustion was not measured" in text, f"{doc_name}: fuel wording"
        assert not re.search(r"fuel[^.\n]*\b(is|was) enough (for|in) the runs", text), f"{doc_name}: fuel claim"
        design_lines = WITNESS_CATALOGUE["weak_erase_array_bounds"]
        assert f"`{design_lines[1]}:{design_lines[2]}`" in text or doc_name == "TCB_AUDIT.md", doc_name
        assert "250-262" not in text, f"{doc_name}: stale lines of weak_erase_array_bounds"
    # The README lists each live defect with its upstream file and lines, its reproducer and its theorem status.
    for bug_id in CONFIRMED_BUG_IDS:
        reproducer = BUG_REPRODUCERS[bug_id]
        assert f"[`./diff/live/{reproducer}`](./diff/live/{reproducer})" in readme, f"README.md: reproducer of {bug_id}"
        location = known[bug_id]["location"].removeprefix(UPSTREAM_DIR)
        first = re.match(r"([a-z_]+\.ml):(\d+(?:-\d+)?)", location)
        assert first, location
        assert f"`{first.group(1)}:{first.group(2)}" in readme, f"README.md: location of {bug_id} ({first.group(0)})"
    for stem, (cls, _file, _lines, _diff) in WITNESS_CATALOGUE.items():
        for entry in rdata["negative_witnesses"]:
            if entry["stem"] == stem and cls == "bug":
                for thm in (*entry["refutations"], *entry["fixed_theorems"]):
                    assert f"`{thm}`" in readme, f"README.md does not name {thm}"
                assert f"`WITNESS {stem}`" in readme, f"README.md does not give the WITNESS entry {stem}"
                assert f"`{stem}`" in tcb, f"TCB_AUDIT.md does not list the entry {stem}"
    for cand in REJECTED_CANDIDATE_IDS:
        assert f"`{cand}`" in readme, f"README.md does not list {cand}"
    assert f"`{UPSTREAM_DIR}`" in readme
    # Routing rule of AGENTS.md, Section 1: nothing is filed from this repository.
    assert "no upstream bug report is created in this repository" in readme
    assert "Nothing has been reported upstream" in readme
    assert not list(PROTO_ROOT.rglob("*upstream*report*")), "no upstream report file may live in multidim-verified/"


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = PLAN_DOC.read_text(encoding="utf-8")
    assert "> **Status: COMPLETED (Shipped in [`../multidim-verified/`](../multidim-verified/README.md))**" in plan
    assert "IN PROGRESS" not in plan
    headings = re.findall(r"^### (3\.\d) (.*)$", plan, re.M)
    assert headings == [
        ("3.1", "Deviations from the plan and from upstream"),
        ("3.2", "Proof figures"),
        ("3.3", "Differential figures"),
        ("3.4", "Findings"),
        ("3.5", "Limitations"),
    ]
    assert [m for m in re.findall(r"^## (\d)\. ", plan, re.M)] == ["0", "1", "2", "3"]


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


def _stage_multidim_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "multidim-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_multidim_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=MULTIDIM_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/multidim-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/multidim-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="multidim-verified-rocq",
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
    stage = tmp_path / "multidim-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="multidim-verified-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42", "DIFF_RANDOM_CASES": "600"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)

    # The report holds no timing field and no path of the build directory: with the same seed, the fresh
    # report must be the checked-in one, key for key.
    checked_in = _load_diff_report()
    drift = sorted(k for k in set(data) | set(checked_in) if data.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated diff_report.json differs from the checked-in report on: {drift}"
    # The ten live defects reproduced in this very run, and the WITNESS catalogue still matches it.
    assert [e["bug_id"] for e in data["known_bugs"] if e["reproduced_live"]] == list(CONFIRMED_BUG_IDS)
    assert set(_witness_bug_stems()) == {entry["bug_id"] for entry in data["known_bugs"]}
