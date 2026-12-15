"""Host unit tests and Docker integration tests for gauges-verified/."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tomllib
import uuid
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_GAUGES_VERIFIED.md"

GAUGES_V_FILES: tuple[str, ...] = (
    "GaugesTypes.v",
    "GaugesBounds.v",
    "GaugesLattice.v",
    "GaugesTransfer.v",
    "GaugesCexp.v",
    "GaugesApi.v",
    "GaugesCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

# The two extraction files: Extract.v (axiom audit, and the module Frama-C links) and ExtractDiff.v (the
# module the differential harness links). Neither states a theorem.
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")

# Files whose theorems must all print "Closed under the global context".
CLOSED_ONLY_FILES: tuple[str, ...] = (
    "GaugesTypes.v",
    "GaugesBounds.v",
    "GaugesLattice.v",
    "GaugesTransfer.v",
    "GaugesCexp.v",
    "GaugesApi.v",
    "NegativeWitnesses.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "hptmap-verified",
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "HptmapVerified",
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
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

REQUIRED_GAUGES_OPS: tuple[str, ...] = (
    # 24 bounds (G.Bounds)
    "api_gb_make",
    "api_gb_lo",
    "api_gb_hi",
    "api_gb_zero",
    "api_gb_singleton",
    "api_gb_inject_range",
    "api_gb_enlarge",
    "api_gb_equal",
    "api_gb_is_included",
    "api_gb_delta",
    "api_gb_join",
    "api_gb_add",
    "api_gb_narrow",
    "api_gb_succ",
    "api_gb_neg",
    "api_gb_mul_ct",
    "api_gb_mul",
    "api_gb_widen",
    "api_gb_to_itv",
    "api_gb_from_itv",
    "api_gb_classify_sign",
    "api_div_towards_minus_infty",
    "api_div_towards_plus_infty",
    "api_gb_backward_nb",
    # 10 values (an integer, or a pointer into one base)
    "api_gv_make",
    "api_gv_base",
    "api_gv_itv",
    "api_gv_of_int",
    "api_gv_of_itv",
    "api_gv_add",
    "api_gv_neg",
    "api_gv_scale",
    "api_gv_shift",
    "api_gv_project_int",
    # 9 gauges (G.Gauge)
    "api_gauge_make",
    "api_gauge_ct_part",
    "api_gauge_coeffs",
    "api_gauge_ct",
    "api_gauge_neg",
    "api_gauge_mul_ct",
    "api_gauge_mul",
    "api_gauge_add",
    "api_gauge_sub",
    # 13 states and their accessors
    "api_iter_precise",
    "api_iter_multiple",
    "api_state_make",
    "api_state_values",
    "api_state_loops",
    "api_empty",
    "api_top",
    "api_find_value",
    "api_coeffs_of",
    "api_extract_gauge",
    "api_eval_gauge",
    "api_store_gauge",
    "api_kill_base",
    # 26 configuration, expression and destination constructors, transfer functions
    "api_config_make",
    "api_config_default",
    "api_typ_int",
    "api_typ_ptr",
    "api_typ_other",
    "api_exp_leaf",
    "api_exp_var",
    "api_exp_cast",
    "api_exp_neg",
    "api_exp_bin",
    "api_fits_in_type",
    "api_fits_in_type_upstream",
    "api_gauge_from_state_upstream",
    "api_translate_exp",
    "api_translate_exp_upstream",
    "api_dest_var",
    "api_dest_bases",
    "api_dest_top",
    "api_assign",
    "api_assign_upstream",
    "api_kill_list",
    "api_eval_var",
    "api_backward_loop",
    "api_assume",
    "api_bind_arg",
    "api_start_call",
    # 10 lattice and loop lifecycle
    "api_enter_loop",
    "api_inc",
    "api_leave_loop",
    "api_join",
    "api_join_upstream",
    "api_is_included",
    "api_widen",
    "api_widen_upstream",
    "api_narrow",
    "api_kill_bases",
    # 18 adapter-core checked loop-stack, C-exp translation & canonicalization
    "api_gauges_ext_top",
    "api_gauges_ext_empty",
    "api_gauges_canon_state",
    "api_gauges_is_included_checked",
    "api_gauges_join_checked",
    "api_gauges_widen_checked",
    "api_gauges_narrow_checked",
    "api_gauges_enter_loop_checked",
    "api_gauges_leave_loop_checked",
    "api_gauges_inc_checked",
    "api_gauges_kill_bases_checked",
    "api_gauges_top_preserve_loops",
    "api_gauges_eval_var_checked",
    "api_gauges_assume_checked",
    "api_gauges_start_call_checked",
    "api_gauges_gv_make_checked",
    "api_gauges_translate_cexp",
    "api_gauges_assign_cexp",
    # 15 HptmapVerified parametric *_hc hooks and pset helpers
    "api_mk_gauges_hc_hooks",
    "api_gv_eqb",
    "api_mc_cardinal",
    "api_mc_to_list",
    "api_ps_empty",
    "api_ps_of_list_hc",
    "api_gauges_is_included_checked_hc",
    "api_gauges_join_checked_hc",
    "api_gauges_widen_checked_hc",
    "api_gauges_inc_checked_hc",
    "api_gauges_leave_loop_checked_hc",
    "api_gauges_kill_bases_checked_hc",
    "api_gauges_kill_pset_checked_hc",
    "api_gauges_start_call_checked_hc",
    "api_gauges_assign_cexp_hc",
    # 5 decisions the verified-gauges adapter took natively: join/widen shortcut, assume list,
    # assume-then-assign, optional-variable lookup
    "api_gauges_join_checked_hc_fast",
    "api_gauges_widen_checked_hc_fast",
    "api_gauges_assume_list",
    "api_gauges_assign_cexp_after_assume_hc",
    "api_gauges_eval_opt_var",
)

# The values of the extracted module that a Frama-C file names
# (dropin-integration/eva_plugins/verified_gauges/verified_gauges.ml): the roots of rocq/Extract.v, extracted
# to gauges_core_rocq.ml. base_null0 is GaugesTypes.base_null, renamed by extraction because CvalTypes.base_null
# is extracted too. rocq/ExtractDiff.v extracts gauges_diff_rocq.ml under the same directives: its 131 roots are
# GaugesTypes.base_null and the 130 operations of REQUIRED_GAUGES_OPS that the differential harness runs, so
# every root of Extract.v is one of them.
FRAMA_C_FACING_VALUES: tuple[str, ...] = (
    "base_null0",
    "api_gb_equal",
    "api_gv_base",
    "api_gv_itv",
    "api_state_values",
    "api_state_loops",
    "api_config_make",
    "api_typ_int",
    "api_typ_ptr",
    "api_typ_other",
    "api_dest_var",
    "api_dest_bases",
    "api_dest_top",
    "api_gauges_ext_top",
    "api_gauges_ext_empty",
    "api_gauges_narrow_checked",
    "api_gauges_enter_loop_checked",
    "api_gauges_top_preserve_loops",
    "api_gauges_gv_make_checked",
    "api_mk_gauges_hc_hooks",
    "api_gv_eqb",
    "api_mc_cardinal",
    "api_ps_empty",
    "api_ps_of_list_hc",
    "api_gauges_is_included_checked_hc",
    "api_gauges_inc_checked_hc",
    "api_gauges_leave_loop_checked_hc",
    "api_gauges_kill_bases_checked_hc",
    "api_gauges_kill_pset_checked_hc",
    "api_gauges_start_call_checked_hc",
    "api_gauges_join_checked_hc_fast",
    "api_gauges_widen_checked_hc_fast",
    "api_gauges_assume_list",
    "api_gauges_assign_cexp_after_assume_hc",
    "api_gauges_eval_opt_var",
)

EXTRACTED_MODULES: tuple[str, ...] = ("gauges_core_rocq", "gauges_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

# Faithful transcriptions of the upstream code, exported for differential testing only. They are part of
# the 130 exported operations but they are not verified operations: api_join_upstream and api_widen_upstream
# are proved unsound (GaugesApi.api_join_upstream_unsound, GaugesApi.api_widen_upstream_unsound).
UPSTREAM_VARIANT_OPS: tuple[str, ...] = (
    "api_fits_in_type_upstream",
    "api_gauge_from_state_upstream",
    "api_translate_exp_upstream",
    "api_assign_upstream",
    "api_join_upstream",
    "api_widen_upstream",
)

# Identifiers of the live defects in diff/diff_report.json (known_bugs).
CONFIRMED_BUG_IDS: tuple[str, ...] = (
    "bug_gauges_pointer_narrow_cast",
    "bug_gauges_absolute_pointer_wrap",
)

BUG_CATEGORIES: dict[str, str] = {
    "bug_gauges_pointer_narrow_cast": "soundness",
    "bug_gauges_absolute_pointer_wrap": "soundness_outside_iso_c",
}

# The WITNESS lines of NegativeWitnesses.v: stem -> (class, lines of gauges_domain.ml, diff_report id or None).
WITNESS_CATALOGUE: dict[str, tuple[str, str, str | None]] = {
    "join_iterations_swap": ("design", "632-634", "cand_join_iterations_swap"),
    "messy_join": ("design", "599-616,661-670,674,694,1272", "cand_messy_join_live"),
    "pointer_narrow_cast": ("bug", "992-993,1031-1051", "bug_gauges_pointer_narrow_cast"),
    "absolute_pointer_wrap": ("bug", "1011-1014,1035-1039", "bug_gauges_absolute_pointer_wrap"),
    "gauge_from_state_truncation": ("design", "964-977", None),
    "backward_loop_distinct_ids": ("precond", "913-921", None),
    "bounds_delta_not_pointwise": ("design", "82-91", None),
    "store_gauge_precise_coeff": ("precond", "1057-1075", None),
    "empty_loop_stack": ("precond", "547-549,739-743", None),
    "mul_ct_zero_imprecise": ("design", "115-120", None),
}

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design", "precond", "cand"})

REJECTED_CANDIDATE_IDS: tuple[str, ...] = (
    "cand_messy_join_live",
    "cand_unsigned_negation_unchecked",
    "cand_backward_loop_rounding",
    "cand_kill_without_error_top",
    "cand_backward_loop_other_base",
    "cand_narrowing_wraparound",
    "cand_calls",
    "cand_join_iterations_swap",
)

# Measured with Print Assumptions on the offline build of Extract.v: bridge theorems over Cop and
# Clight.eval_expr depend on the 4 Stdlib.Reals axioms and nothing else.
REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "GaugesCompCertBridge.bridge_sem_binop_sound",
        "GaugesCompCertBridge.bridge_sem_neg_sound",
        "GaugesCompCertBridge.bridge_sem_cast_sound",
        "GaugesCompCertBridge.bridge_sem_lt_sound",
        "GaugesCompCertBridge.bridge_no_alarm_wrap",
        "GaugesCompCertBridge.bridge_eval_expr_gexp_sem",
        "GaugesCompCertBridge.bridge_translate_exp_sound",
        "GaugesCompCertBridge.bridge_translate_exp_wrap_sound",
        "GaugesCompCertBridge.bridge_expr_defined_sound",
        "GaugesCompCertBridge.bridge_guard_lt_sound",
    }
)

# Theorems over ClightBigstep.exec_stmt (directly or through bridge_stmt_sound): the 4 Stdlib.Reals axioms
# plus the two parameters that CompCert 3.18 itself declares in compcert.common.Events.
COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "GaugesCompCertBridge.bridge_sset_sound",
        "GaugesCompCertBridge.bridge_sset_wrap_sound",
        "GaugesCompCertBridge.bridge_sset_kill_sound",
        "GaugesCompCertBridge.bridge_stmt_skip",
        "GaugesCompCertBridge.bridge_stmt_break",
        "GaugesCompCertBridge.bridge_stmt_continue",
        "GaugesCompCertBridge.bridge_stmt_seq",
        "GaugesCompCertBridge.bridge_stmt_ifthenelse",
        "GaugesCompCertBridge.bridge_stmt_sset",
        "GaugesCompCertBridge.bridge_stmt_sset_kill",
        "GaugesCompCertBridge.bridge_sloop_exit",
        "GaugesCompCertBridge.bridge_sloop_sound",
        "GaugesCompCertBridge.bridge_sloop_skip_sound",
        "GaugesCompCertBridge.bridge_stmt_sloop",
        "GaugesCompCertBridge.bridge_counted_body_sound",
        "GaugesCompCertBridge.bridge_example_a_sound",
        "GaugesCompCertBridge.bridge_example_b_sound",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "GaugesLattice.g_join_sound_l",
        "GaugesLattice.g_join_sound_r",
        "GaugesLattice.g_widen_sound_l",
        "GaugesLattice.g_widen_sound_r",
        "GaugesLattice.g_is_included_sound",
        "GaugesLattice.g_join_upstream_unsound",
        "GaugesTransfer.g_translate_exp_sound",
        "GaugesTransfer.g_assign_sound",
        "GaugesTransfer.g_backward_loop_sound",
        "GaugesApi.api_join_sound",
        "GaugesApi.api_assign_sound",
        "GaugesApi.api_join_upstream_unsound",
        "GaugesApi.api_widen_upstream_unsound",
        "GaugesCompCertBridge.bridge_translate_exp_sound",
        "GaugesCompCertBridge.bridge_sloop_exit",
        "GaugesCompCertBridge.bridge_sloop_sound",
        "GaugesCompCertBridge.bridge_sloop_skip_sound",
        "GaugesCompCertBridge.bridge_example_a_sound",
        "GaugesCompCertBridge.bridge_example_b_sound",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# The Zarith_shim names the extracted code references (the type z and 31 values).
EXTRACTED_ZARITH_NAMES: frozenset[str] = frozenset(
    {
        "z",
        "z_2p",
        "z_2p1",
        "z_abs",
        "z_add",
        "z_case",
        "z_compare",
        "z_double",
        "z_ediv",
        "z_eqb",
        "z_fdiv",
        "z_fmod",
        "z_gcd",
        "z_geb",
        "z_gtb",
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
        "z_pow",
        "z_pred_double",
        "z_shiftl",
        "z_shiftr",
        "z_sub",
        "z_succ",
        "z_zero",
    }
)

# Realization texts of Extract.v that are not exact (pruning stubs for constants outside the extraction
# closure). None of them may occur in the extracted code. The stub of Pos.size_nat, "(fun _ -> 0)", is not
# listed: the same text is the exact zero and negative arms of the extracted Z.to_nat, so its absence cannot
# be checked textually. "(fun x -> x)" is also used by exact Z.of_N and pure HptmapVerified default hooks.
INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun _ _ -> assert false)",
    "(fun a -> (a, a))",
    "(fun _ _ p -> p)",
    "(fun _ x _ -> x)",
)

PART_B_CONFIGURATIONS: tuple[str, ...] = ("default", "slevel20", "nounroll", "nwso")

PART_C_CONFIGURATIONS: tuple[str, ...] = (
    "default",
    "wuo",
    "nwso",
    "wsd",
    "wud",
    "nwpd",
    "slevel3",
    "slevel7",
    "slevel25",
    "nounroll",
    "minunroll2_slevel5",
    "wdelay1_slevel2",
    "slevel12",
    "nounroll_slevel5",
)

PART_E_CONFIGURATIONS: tuple[str, ...] = (
    "oracle_default",
    "oracle_nounroll",
    "snippets_default",
    "snippets_wuo",
    "snippets_nwso",
    "snippets_slevel7",
    "snippets_nounroll",
    "snippets_nounroll_slevel5",
)

ORACLE_OBS_KINDS: frozenset[str] = frozenset({"int", "uint", "long", "ulong"})

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
GAUGES_ROCQ_IMAGE = "gauges-rocq:local"
# The verify.sh job rebuilds the four sibling theories and the gauges theory from scratch (about one minute
# of dune build on the development machine); the run_diff.sh job compiles the extraction and the probe, builds
# the oracle and the snippets with four compilers and a sanitizer, and starts several dozen Eva analyses.
# Generous margins for slower or loaded machines.
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 3600
# Process spawning from Git Bash / Windows is occasionally flaky on docker cp; the copy is retried.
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


def _mli_api_values(module: str = "gauges_diff_rocq") -> list[str]:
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


class _OracleProgram:
    """One program of c99_gauges_oracle.c, as delimited by its PROG-BEGIN / PROG-END markers."""

    def __init__(self, prog_id: int, name: str, text: str) -> None:
        self.prog_id = prog_id
        self.name = name
        self.text = text
        self.inputs = re.findall(r"^/\* IN (\w+) (-?\d+) (-?\d+) \*/$", text, re.M)
        self.observed = re.findall(r"^/\* OBS (\w+) (int|uint|long|ulong|ofs \w+) \*/$", text, re.M)
        header = re.search(rf"^static void prog_{prog_id}\(([^)]*)\)\n\{{\n", text, re.M)
        assert header, f"prog_{prog_id}: function header not found"
        self.params = [p.strip() for p in header.group(1).split(",")]
        rest = text[header.end() :]
        assert rest.count("    /* EPILOGUE */\n") == 1, f"prog_{prog_id}: exactly one EPILOGUE comment expected"
        self.body, self.epilogue = rest.split("    /* EPILOGUE */\n", 1)


def _oracle_programs() -> list[_OracleProgram]:
    src = (DIFF_DIR / "c99_gauges_oracle.c").read_text(encoding="utf-8")
    begins = list(re.finditer(r"^/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) \*/$", src, re.M))
    ends = list(re.finditer(r"^/\* PROG-END id=(\d+) \*/$", src, re.M))
    assert len(begins) == len(ends), "PROG-BEGIN / PROG-END markers of c99_gauges_oracle.c do not pair up"
    programs: list[_OracleProgram] = []
    for index, (begin, end) in enumerate(zip(begins, ends, strict=True), 1):
        assert int(begin.group(1)) == int(end.group(1)) == index, "program ids must be consecutive from 1"
        assert begin.end() < end.start(), "PROG-END before its PROG-BEGIN"
        programs.append(_OracleProgram(index, begin.group(2), src[begin.end() + 1 : end.start()]))
    return programs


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
    """Validate all mandatory invariants of gauges-verified/rocq/rocq_report.json."""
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
    # The roots of ExtractDiff.v: the 130 GaugesApi operations and GaugesTypes.base_null.
    assert rdata["exported_operations_count"] == len(REQUIRED_GAUGES_OPS) + 1 == 131
    assert rdata["diff_harness_operations"] == len(REQUIRED_GAUGES_OPS) + 1 == 131
    assert rdata["frama_c_facing_operations"] == len(FRAMA_C_FACING_VALUES) == 35
    assert rdata["extraction_directives_identical"] is True
    assert isinstance(rdata["extraction_directive_count"], int) and rdata["extraction_directive_count"] > 0
    blocks = rdata["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)
    assert isinstance(rdata["gauges_build_warning_count"], int) and rdata["gauges_build_warning_count"] >= 0

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(GAUGES_V_FILES)
    assert sorted(lemmas_by_file) == sorted(GAUGES_V_FILES)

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

    # Every theorem outside the CompCert bridge is closed.
    max_class = rdata["assumption_file_max_class"]
    by_file = rdata["assumption_class_counts_by_file"]
    for name in CLOSED_ONLY_FILES:
        assert max_class[name] == "closed", f"{name} may hold non-closed theorems"
        if theorems_by_file[name]:
            assert by_file[name] == {"closed": theorems_by_file[name], "reals": 0, "reals_compcert": 0}, name
        in_file = [t for t in closed_names if t.startswith(f"{name[:-2]}.")]
        assert len(in_file) == theorems_by_file[name], f"{name} has non-closed theorems"
    assert max_class["GaugesCompCertBridge.v"] == "reals_compcert"
    bridge_counts = by_file["GaugesCompCertBridge.v"]
    assert bridge_counts["reals"] == reals and bridge_counts["reals_compcert"] == reals_compcert
    assert sum(bridge_counts.values()) == theorems_by_file["GaugesCompCertBridge.v"]
    assert sum(counts["closed"] for counts in by_file.values()) == closed

    # Negative-witness catalogue: one entry per WITNESS line, identified by <class>_<stem>.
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
        assert entry["upstream_file"].endswith("gauges_domain.ml")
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
            assert entry["live_status"] == "confirmed_live", f"{stem}: a bug entry must be confirmed live"
            assert entry["category"] == BUG_CATEGORIES[str(diff_id)]
        elif diff_id is None:
            assert entry["live_status"] == "no_diff_report_entry" and entry["category"] is None
        else:
            # A model-level finding whose live counterpart was hunted and rejected: never a live defect.
            assert diff_id.startswith("cand_")
            assert entry["live_status"] == "rejected_candidate_not_reached_live"
            assert entry["category"] == "rejected"
        ids_by_class[cls].append(entry["id"])
    assert {cls: sorted(ids) for cls, ids in rdata["negative_witness_ids_by_class"].items()} == {
        cls: sorted(ids) for cls, ids in ids_by_class.items()
    }
    assert len(ids_by_class["bug"]) == len(CONFIRMED_BUG_IDS)

    diff_summary = rdata["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed" and diff_summary["passed"] is True
    assert diff_summary["frama_c_version"] == "35.0~~dev"
    assert sorted(diff_summary["known_bug_ids"]) == sorted(CONFIRMED_BUG_IDS)
    assert sorted(diff_summary["known_bugs_reproduced_live"]) == sorted(CONFIRMED_BUG_IDS)
    assert sorted(diff_summary["rejected_candidate_ids"]) == sorted(REJECTED_CANDIDATE_IDS)
    assert diff_summary["documented_precondition_ids"] == []
    core = diff_summary["gauges_core"]
    assert core["available"] is True, "rocq_report.json was produced without the Gauges_core differential section"
    assert core["checks"] > 0
    assert core["soundness_failures"] == 0 and core["crashes"] == 0 and core["failure_samples"] == 0
    framac = diff_summary["framac"]
    assert framac["catalogued_defects"] == len(CONFIRMED_BUG_IDS)
    assert framac["catalogued_defects_not_reproduced"] == 0
    assert framac["defined_reproducers_missed_by_gauges_core"] == 0
    assert rdata["notes"] == []

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["GaugesCompCertBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["GaugesCompCertBridge.v"]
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


def _assert_run_stat_clean(stat: dict[str, Any], where: str) -> None:
    """One Frama-C run of the report: no failure of any kind and no crash."""
    for key in ("value_failures", "reachability_failures", "proved_false_checks", "failures_also_in_control_run"):
        assert stat[key] == 0, f"{where}: {key} = {stat[key]}"
    assert stat["crash"] is None, f"{where}: crash {stat['crash']}"
    assert stat["checks"] > 0, f"{where}: no check"
    assert stat["records_excluded_by_true_alarm"] >= 0
    assert isinstance(stat["alarms"], int) and stat["alarms"] >= 0
    assert "-eva" in stat["options"]


def _glue_stats(line: str) -> dict[str, int]:
    """The counters of a [gcore-stat] line of Part E."""
    assert "[gcore-stat]" in line, line
    stats = {key: int(val) for key, val in re.findall(r"\b([a-z_]+)=(\d+)", line)}
    for key in ("joins", "joins_where_verified_and_upstream_variant_differ", "join", "widen", "inc", "leave_loop"):
        assert key in stats, f"{key} missing in {line!r}"
    assert "conversion_fallbacks" in stats
    return stats


def _assert_part_e_domain(section: dict[str, Any], domain: str, oracle_checks: int) -> None:
    assert section["eva_domain"] == domain
    assert section["soundness_failures_not_in_control_run"] == 0
    assert section["crashes"] == 0
    configurations = section["configurations"]
    assert [c["name"] for c in configurations] == list(PART_E_CONFIGURATIONS)
    for stat in configurations:
        _assert_run_stat_clean(stat, f"part E {domain} {stat['name']}")
        assert f"-eva-domains {domain} " in stat["options"]
        assert "-load-module ./diff_probe.cmxs" in stat["options"]
        if stat["name"].startswith("oracle_"):
            assert stat["checks"] == oracle_checks
    assert section["checks"] == sum(c["checks"] for c in configurations)
    glue = section["glue_fallbacks"]
    assert len(glue) == len(PART_E_CONFIGURATIONS)
    for name, line in zip(PART_E_CONFIGURATIONS, glue, strict=True):
        assert line.startswith(f"{name}: [gcore-stat] {domain} "), line
        stats = _glue_stats(line)
        assert stats["joins"] > 0
        assert stats["join"] <= stats["joins"]
    for key in ("oracle_programs_against_cvalue", "snippets_against_cvalue"):
        assert section[key]["cvalue_tighter"] >= 0 and section[key]["only_in_gauges_core_run"] == 0
    for key in ("oracle_programs_against_upstream_gauges", "snippets_against_upstream_gauges"):
        assert section[key]["upstream_gauges_tighter"] >= 0 and section[key]["only_in_gauges_core_run"] == 0


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of gauges-verified/diff/diff_report.json."""
    assert data["schema_version"] == 1
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"] == "35.0~~dev"
    assert data["ocaml_version"] == "5.5.2"
    for key in (
        "framac_unexplained_samples",
        "framac_control_failure_samples",
        "gauges_core_failure_samples",
        "gauges_core_upstream_variant_failure_samples",
    ):
        assert data[key] == [], f"{key} is not empty"

    config = data["config"]
    # The self-test switches of run_diff.sh must be off in a shipped report.
    assert config["self_test_mutation"] == "0"
    assert config["self_test_core_fault"] is False
    assert config["unparsed_value_texts_counted_as_top"] == 0
    assert "gcc and clang" in config["ground_truth_compilers"]
    assert "-fsanitize=undefined,address" in config["snippet_sanitizers"]
    assert len(config["part_b_configurations"]) == len(PART_B_CONFIGURATIONS)
    assert len(config["part_c_configurations"]) == len(PART_C_CONFIGURATIONS)
    for options in config["part_b_configurations"] + config["part_c_configurations"]:
        assert options.startswith(config["base_options"]) and "-eva-domains gauges " in options

    # Part A: four-way C99 oracle.
    programs = len(_oracle_programs())
    part_a = data["part_a_oracle"]
    assert part_a["four_way_agreement"] is True
    assert part_a["programs"] == programs
    assert part_a["records"] >= 15000, "the oracle contract asks for at least 15,000 records"

    # Part B: live Frama-C gauges domain on the oracle programs, with a cvalue-only control run.
    part_b = data["part_b_oracle_programs"]
    assert part_b["programs"] == programs
    assert part_b["records"] == part_a["records"]
    assert part_b["program_points"] > 0
    control = part_b["control"]
    assert control["name"] == "control_cvalue" and "-eva-domains" not in control["options"]
    _assert_run_stat_clean(control, "part B control")
    assert [c["name"] for c in part_b["configurations"]] == list(PART_B_CONFIGURATIONS)
    for stat in part_b["configurations"]:
        _assert_run_stat_clean(stat, f"part B {stat['name']}")
        assert stat["checks"] == control["checks"]
        assert stat["options"] in config["part_b_configurations"]
    assert part_b["what_gauges_adds"]["only_in_gauges_run"] == 0

    # Part C: seeded generated snippets, every option set paired with its control run.
    part_c = data["part_c_snippets"]
    assert part_c["snippets"] == data["random_cases"]
    assert sum(part_c["families"].values()) == part_c["snippets"]
    assert 0 <= part_c["snippets_dropped_for_undefined_behaviour"] < part_c["snippets"]
    assert part_c["concrete_records"] > 0 and part_c["program_points"] > 0 and part_c["acsl_checks"] > 0
    c_stats = {c["name"]: c for c in part_c["configurations"]}
    assert len(c_stats) == len(part_c["configurations"]) == 2 * len(PART_C_CONFIGURATIONS)
    for name in PART_C_CONFIGURATIONS:
        gauges_run = c_stats[name]
        control_run = c_stats[f"{name}_control"]
        _assert_run_stat_clean(gauges_run, f"part C {name}")
        _assert_run_stat_clean(control_run, f"part C {name}_control")
        assert gauges_run["options"] in config["part_c_configurations"]
        assert "-eva-domains" not in control_run["options"]
        assert gauges_run["checks"] == control_run["checks"]
        assert gauges_run["records_excluded_by_true_alarm"] == control_run["records_excluded_by_true_alarm"]
    assert part_c["what_gauges_adds"]["only_in_gauges_run"] == 0

    # Part D: direct calls of the installed Eva__Gauges_domain.D.
    part_d = data["part_d_direct_calls"]
    assert part_d["direct_calls"], "part D lists no direct call"
    for call in part_d["direct_calls"]:
        assert isinstance(call["call"], str) and call["call"]
        assert isinstance(call["outcome"], str) and call["outcome"]
    laws = part_d["loop_stack_laws"]
    assert laws["cases"] > 0 and laws["law_failures"] == 0 and laws["exceptions"] == 0 and laws["samples"] == []

    # Part E: the extracted Gauges_core run by Eva as two domains through the glue of the probe.
    part_e = data["part_e_gauges_core"]
    assert part_e["available"] is True
    assert part_e["soundness_failures"] == 0 and part_e["crashes"] == 0
    oracle_checks = control["checks"]
    _assert_part_e_domain(part_e["verified_operations"], "gauges-core", oracle_checks)
    _assert_part_e_domain(part_e["upstream_variants"], "gauges-core-upstream", oracle_checks)
    assert part_e["checks"] == part_e["verified_operations"]["checks"]

    framac = data["framac"]
    assert framac["failures_not_in_control_run"] == 0
    assert framac["failures_also_in_control_run"] == 0
    assert framac["crashes"] == 0
    assert framac["catalogued_defects"] == len(data["known_bugs"]) == len(CONFIRMED_BUG_IDS)
    assert framac["catalogued_defects_not_reproduced"] == 0
    assert framac["defined_reproducers_missed_by_gauges_core"] == 0

    # Catalogue: live defects and rejected candidates only. Model-level findings (design_ / precond_) are
    # in NegativeWitnesses.v and rocq_report.json, never here.
    known_bugs = data["known_bugs"]
    assert [entry["bug_id"] for entry in known_bugs] == list(CONFIRMED_BUG_IDS)
    for entry in known_bugs:
        bug_id = entry["bug_id"]
        assert entry["class"] == "known_bug"
        assert entry["category"] == BUG_CATEGORIES[bug_id]
        assert entry["reproduced_live"] is True, f"{bug_id}: not reproduced live"
        for key in ("location", "description", "reproducer", "command", "control_command", "concrete_sanitizer"):
            assert isinstance(entry[key], str) and entry[key], f"{bug_id}: empty {key}"
        assert "gauges_domain.ml:" in entry["location"]
        assert "-eva-domains gauges " in entry["command"]
        assert "-eva-domains" not in entry["control_command"]
        reached = set(entry["concrete_reached"])
        dead = set(entry["points_dead_for_gauges_but_reached"])
        # Unsoundness: a point the concrete program reaches is dead for Eva with the gauges domain, with no
        # alarm, while the same analysis without the domain shows it.
        assert dead and dead <= reached, f"{bug_id}: no reached point is dead for the gauges domain"
        assert not (dead & set(entry["framac_gauges_shows"]))
        assert entry["framac_gauges_alarms"] == 0
        assert reached <= set(entry["framac_control_shows"])
        # The verified operations keep every such point; the faithful-upstream variants lose them too.
        assert reached <= set(entry["gauges_core_shows"])
        assert entry["gauges_core_shows_every_point_dead_for_gauges"] is True
        assert entry["gauges_core_upstream_variant_reproduces"] is True
        assert not (dead & set(entry["gauges_core_upstream_variant_shows"]))

    rejected = data["rejected_candidates"]
    assert [entry["bug_id"] for entry in rejected] == list(REJECTED_CANDIDATE_IDS)
    for entry in rejected:
        assert entry["class"] == "rejected" and entry["category"] == "rejected"
        for key in ("location", "description", "evidence"):
            assert isinstance(entry[key], str) and entry[key], f"{entry['bug_id']}: empty {key}"
    other_keys = [key for key in data if key.startswith(("design", "documented_precond"))]
    assert not other_keys, f"unexpected catalogue sections: {other_keys}"


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in GAUGES_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        *(f"rocq/extracted/{name}" for name in EXTRACTED_FILES),
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_gauges_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_gauges_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_GAUGES_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(GAUGES_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == sorted(EXTRACTED_FILES), f"Unexpected files in extracted/: {extracted}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name GaugesVerified)" in dune_src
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
    assert not stray, f"Unexpected Rocq cache or build files under gauges-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge = _rocq_source("GaugesCompCertBridge.v")
    assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", bridge)
    assert re.search(r"From compcert\.common Require Import[^.]*\bValues\b", bridge)
    assert re.search(r"From compcert\.lib Require Import[^.]*\bIntegers\b", bridge)
    for name in GAUGES_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(
            r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome|val)\b", src, re.M
        )
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"
        # CompCert enters through the bridge only: the domain itself is stated on plain integers.
        if name not in ("GaugesCompCertBridge.v", *EXTRACTION_V_FILES):
            assert "compcert" not in src, f"{name} must not depend on CompCert"


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    imported: set[str] = set()
    for name in GAUGES_V_FILES:
        imported.update(re.findall(r"^From\s+(\w+Verified)\s+Require", _rocq_source(name), re.M))
    # The dune stanza lists five sibling theories; the proofs use HptmapVerified, IvalVerified and CvalueVerified directly.
    assert imported == {"GaugesVerified", "HptmapVerified", "IvalVerified", "CvalueVerified"}, sorted(imported)
    types_src = _rocq_source("GaugesTypes.v")
    assert "From IvalVerified Require IvalSpec IvalLattice IvalArith." in types_src
    assert "From CvalueVerified Require CvalTypes." in types_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing gauges-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: gauges-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Gauges_core is integer-only and ships the Zarith shim only: {shims}"
    assert _load_rocq_report()["zarith_shim_sha256"] == _sha256(ROCQ_DIR / "zarith_shim.ml")


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    gauges_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in gauges_df and b"LABEL" in engine_df
    assert gauges_df.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "gauges-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"Gauges_core" in gauges_df.split(b"LABEL", 1)[1]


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
    paths = [ROCQ_DIR / name for name in GAUGES_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in GAUGES_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in GAUGES_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in GAUGES_V_FILES for thm in _theorem_names(name)}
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
    # Only bridge theorems belong to an axiom class.
    axiom_classes = REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    leaked = sorted(t for t in axiom_classes if not t.startswith("GaugesCompCertBridge."))
    assert not leaked, f"theorems outside the bridge must be closed: {leaked}"
    # Every theorem whose statement mentions ClightBigstep.exec_stmt, or the statement-soundness predicate
    # defined on it, is in the CompCert-parameter class; no closed theorem mentions Clight.eval_expr.
    src = _rocq_source("GaugesCompCertBridge.v")
    for thm, statement in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", src, re.M | re.S):
        full = f"GaugesCompCertBridge.{thm}"
        if re.search(r"\bexec_stmt\b|\bbridge_stmt_sound\b", statement):
            assert full in COMPCERT_PARAM_THEOREMS, f"{thm} is stated over exec_stmt"
        elif re.search(r"\beval_expr\b", statement):
            assert full in REALS_ONLY_THEOREMS, f"{thm} is stated over eval_expr"

    # The header of Extract.v gives the per-file theorem counts and their total.
    raw = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    header = "\n".join(raw.splitlines()[8:12])
    total = 0
    for name in GAUGES_V_FILES:
        if name in EXTRACTION_V_FILES:
            continue
        count = len(_theorem_names(name))
        total += count
        assert f"{name[:-2]} ({count})" in header, f"Extract.v header: stale theorem count for {name}"
    assert f"= {total} theorems" in header
    assert total == len(theorems) == 384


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
        assert "Float_shim" not in code, f"{path.name}: float shim in an integer-only domain"
        assert not re.search(r"\bfloat\b", code), f"{path.name}: float type in an integer-only domain"
    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes|Q)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    zarith_names = set(re.findall(r"\bZarith_shim\.([A-Za-z0-9_]+)", ml_code))
    stdlib_names = set(re.findall(r"\bStdlib\.[A-Za-z_.]+", ml_code))
    # Stdlib.succ realizes the successor of nat. The modules Pos, Coq_Pos and Z used by the code are the
    # ones the extraction itself defines in this file (Extraction Blacklist Z), not Zarith's. The module
    # Frama-C links holds a subset of the definitions of the harness module (verify.sh gate 4).
    if module == "gauges_diff_rocq":
        assert zarith_names == EXTRACTED_ZARITH_NAMES
        assert stdlib_names == {"Stdlib.succ"}
    else:
        assert zarith_names <= EXTRACTED_ZARITH_NAMES
        assert stdlib_names <= {"Stdlib.succ"}
    used_modules = set(re.findall(r"\b([A-Z][A-Za-z0-9_]*)\.[a-z_]", ml_code)) - {"Stdlib", "Zarith_shim"}
    defined_modules = set(re.findall(r"^module ([A-Z][A-Za-z0-9_]*) =", ml_code, re.M))
    assert used_modules <= defined_modules, f"modules used but not defined here: {used_modules - defined_modules}"
    # The inexact realizations declared in Extract.v are outside the extraction closure.
    for stub in INEXACT_EXTRACTION_STUBS:
        assert stub not in ml_code, f"inexact extraction stub {stub} reached the extracted code"
    # The only occurrences of "(fun _ -> 0)" are the two exact arms of Z.to_nat.
    if module == "gauges_diff_rocq":
        assert ml_code.count("(fun _ -> 0)") == 2 and "(fun p -> Pos.to_nat p)\n      (fun _ -> 0)" in ml_code
    else:
        assert ml_code.count("(fun _ -> 0)") in (0, 2)
        assert "(fun _ -> 0)" not in ml_code or "(fun p -> Pos.to_nat p)\n      (fun _ -> 0)" in ml_code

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
    assert len(REQUIRED_GAUGES_OPS) == 130
    assert len(set(REQUIRED_GAUGES_OPS)) == len(REQUIRED_GAUGES_OPS)
    assert set(UPSTREAM_VARIANT_OPS) <= set(REQUIRED_GAUGES_OPS)
    assert sorted(op for op in REQUIRED_GAUGES_OPS if op.endswith("_upstream")) == sorted(UPSTREAM_VARIANT_OPS)

    mli_values = _mli_api_values()
    assert len(set(mli_values)) == len(mli_values)
    assert sorted(mli_values) == sorted(REQUIRED_GAUGES_OPS)

    extract_src = _rocq_source("ExtractDiff.v")
    extraction = re.search(r'Extraction "gauges_diff_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "ExtractDiff.v has no Extraction command for gauges_diff_rocq.ml"
    listed = re.findall(r"\bGaugesApi\.(api_[A-Za-z0-9_]+)", extraction.group(1))
    assert listed == list(REQUIRED_GAUGES_OPS), "Extraction command and REQUIRED_GAUGES_OPS differ"
    others = [x for x in extraction.group(1).split() if not x.startswith("GaugesApi.")]
    assert others == ["GaugesTypes.base_null"], f"the Extraction command lists other non-API values: {others}"

    api_src = _rocq_source("GaugesApi.v")
    defined = re.findall(r"^\s*Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    assert defined == list(REQUIRED_GAUGES_OPS)
    # The two faithful-upstream lattice variants are proved unsound on the API itself.
    api_theorems = set(_theorem_names("GaugesApi.v"))
    assert {"api_join_upstream_unsound", "api_widen_upstream_unsound"} <= api_theorems
    for op in UPSTREAM_VARIANT_OPS:
        assert f"{op}_sound" not in api_theorems, f"{op} must not carry a soundness theorem"

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module GC = Gauges_diff_rocq" in probe_src
    for op in ("api_join", "api_join_upstream", "api_widen", "api_widen_upstream", "api_inc", "api_leave_loop"):
        assert f"GC.{op}" in probe_src, f"diff_probe.ml does not call GC.{op}"

    # The exported operations are the roots of ExtractDiff.v: these api_* values and GaugesTypes.base_null.
    assert _load_rocq_report()["exported_operations_count"] == len(mli_values) + 1


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v")
    diff = _extraction_roots("ExtractDiff.v")
    assert len(core) == len(set(core)) == len(FRAMA_C_FACING_VALUES) == 35
    assert diff == ["GaugesTypes.base_null", *(f"GaugesApi.{op}" for op in REQUIRED_GAUGES_OPS)]
    assert len(diff) == len(set(diff)) == 131
    # base_null0 is GaugesTypes.base_null; every other Frama-C-facing value is a GaugesApi operation that the
    # harness module extracts too.
    assert [name for name in FRAMA_C_FACING_VALUES if not name.startswith("api_")] == ["base_null0"]
    assert sorted(core) == sorted(
        ["GaugesTypes.base_null", *(f"GaugesApi.{op}" for op in FRAMA_C_FACING_VALUES if op.startswith("api_"))]
    )
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too).
    assert set(core) <= set(diff)

    core_ml = (ROCQ_DIR / "extracted" / "gauges_core_rocq.ml").read_text(encoding="utf-8")
    core_mli = (ROCQ_DIR / "extracted" / "gauges_core_rocq.mli").read_text(encoding="utf-8")
    declared = set(re.findall(r"^val ([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
    assert not set(FRAMA_C_FACING_VALUES) - declared, sorted(set(FRAMA_C_FACING_VALUES) - declared)
    assert "type base_id0 = base_id" in core_ml and "let base_null0 =\n  base_null\n" in core_ml

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too).
    def directives(name: str) -> list[str]:
        sentences = [" ".join(x.split()) for x in re.split(r"\.\s*\n", _rocq_source(name))]
        return [x for x in sentences if x.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

    assert directives("Extract.v") and directives("Extract.v") == directives("ExtractDiff.v")


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)

    for name in GAUGES_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    # The figures of the brief of this domain, pinned.
    assert rdata["theorem_count"] == 384
    assert rdata["closed_under_global_context_count"] == 357
    assert rdata["stdlib_reals_only_count"] == 10
    assert rdata["stdlib_reals_and_compcert_count"] == 17
    assert rdata["theorems_by_file"]["NegativeWitnesses.v"] == 42

    nw_theorems = set(_theorem_names("NegativeWitnesses.v"))
    named: set[str] = set()
    for entry in rdata["negative_witnesses"]:
        for thm in entry["refutations"] + entry["fixed_theorems"] + entry["companions"]:
            assert thm in nw_theorems, f"{entry['id']}: {thm} is not a Theorem of NegativeWitnesses.v"
            assert thm not in named, f"{thm} belongs to two entries"
            named.add(thm)
    assert named == nw_theorems, f"theorems outside every entry: {sorted(nw_theorems - named)}"
    # A refutation is stated as the negation of a specification, its fixed counterpart is not.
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
    assert data["seed"] == 42
    assert data["random_cases"] == 150
    assert data["part_a_oracle"]["records"] >= 20000
    assert data["part_c_snippets"]["concrete_records"] >= 50000
    assert data["part_e_gauges_core"]["checks"] >= 70000
    assert data["part_c_snippets"]["snippets_dropped_for_undefined_behaviour"] == 0

    # On every join Eva issued in Part E, the verified join and the faithful-upstream join agreed: the
    # crossed bindings of join_iterations (design_join_iterations_swap) were not reached by the live hunt.
    for kind in ("verified_operations", "upstream_variants"):
        for line in data["part_e_gauges_core"][kind]["glue_fallbacks"]:
            stats = _glue_stats(line)
            assert stats["joins_where_verified_and_upstream_variant_differ"] == 0, line
            assert stats["widen"] == 0 and stats["inc"] == 0 and stats["leave_loop"] == 0, line
            assert stats["conversion_fallbacks"] == 0, line
    # Direct calls violating the loop-stack precondition: join answers the empty state, the other
    # operations raise (assertions at lines 549 and 741, List.for_all2, MessyJoin).
    outcomes = {c["call"]: c["outcome"] for c in data["part_d_direct_calls"]["direct_calls"]}
    assert outcomes["join_of_different_loop_depths"].startswith("returns")
    assert "line 549" in outcomes["incr_loop_counter_after_join_of_different_loop_depths"]
    assert "line 741" in outcomes["leave_loop_after_join_of_different_loop_depths"]
    assert "List.for_all2" in outcomes["is_included_of_different_loop_depths"]
    assert "MessyJoin" in outcomes["widen_of_different_loop_depths"]
    assert "line 549" in outcomes["incr_loop_counter_outside_loop"]

    by_id = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    narrow = by_id["bug_gauges_pointer_narrow_cast"]
    assert narrow["command"] == "frama-c -no-unicode -eva -eva-domains gauges  repro_ptr_narrow.c"
    assert narrow["points_dead_for_gauges_but_reached"] == ["diff"]
    assert narrow["concrete_sanitizer"] == "clean"
    wrap = by_id["bug_gauges_absolute_pointer_wrap"]
    assert "-warn-unsigned-overflow" in wrap["command"]
    assert wrap["points_dead_for_gauges_but_reached"] == ["wrapped", "end"]
    # The reproducer steps an absolute address below 0: outside ISO C, and the sanitizer says so.
    assert wrap["concrete_sanitizer"].startswith("reports:")


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    witness_lines = _witness_lines()
    assert witness_lines == WITNESS_CATALOGUE

    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    report_entries = {entry["stem"]: entry for entry in rdata["negative_witnesses"]}
    assert sorted(report_entries) == sorted(witness_lines)
    known = {entry["bug_id"]: entry for entry in ddata["known_bugs"]}
    rejected = {entry["bug_id"] for entry in ddata["rejected_candidates"]}
    assert not (set(known) & rejected)
    all_ids = [e["bug_id"] for e in ddata["known_bugs"]] + [e["bug_id"] for e in ddata["rejected_candidates"]]
    assert len(set(all_ids)) == len(all_ids), "catalogue ids must be unique"
    assert all(i.startswith("bug_") for i in known) and all(i.startswith("cand_") for i in rejected)

    bug_diff_ids: set[str] = set()
    for stem, (cls, lines, diff_id) in witness_lines.items():
        assert cls in WITNESS_CLASSES
        entry = report_entries[stem]
        assert (entry["classification"], entry["upstream_lines"], entry["diff_report_id"]) == (cls, lines, diff_id)
        if cls == "bug":
            # A live defect: its diff entry is a known bug reproduced live, at the same source lines.
            assert diff_id is not None and diff_id in known, f"{stem}: bug entry without a known_bugs entry"
            assert known[diff_id]["reproduced_live"] is True
            for span in lines.split(","):
                assert span in known[diff_id]["location"], f"{stem}: lines {span} not in the diff location"
            bug_diff_ids.add(diff_id)
        else:
            # A model-level finding is never a live defect: no known_bugs entry may be named.
            assert diff_id is None or diff_id in rejected, f"{stem}: {cls} entry names a live defect"
    assert bug_diff_ids == set(known) == set(CONFIRMED_BUG_IDS)
    assert set(rdata["diff_report"]["known_bug_ids"]) == set(known)
    assert set(rdata["diff_report"]["rejected_candidate_ids"]) == rejected

    # The cited lines exist in the header and every line number is within the upstream file (1,282 lines).
    for _cls, lines, _diff in witness_lines.values():
        for span in lines.split(","):
            bounds = [int(x) for x in span.split("-")]
            assert 1 <= bounds[0] <= bounds[-1] <= 1282, span


@pytest.mark.unit
def test_c99_oracle_contract() -> None:
    src = (DIFF_DIR / "c99_gauges_oracle.c").read_text(encoding="utf-8")
    programs = _oracle_programs()
    assert len(programs) == _load_diff_report()["part_a_oracle"]["programs"] == 143
    assert len({p.name for p in programs}) == len(programs), "program names must be unique"
    # The macros are plain assignments without the & operator, so that they never make a local address-taken.
    for macro in ("OBSERVE", "OBSERVE_BASE", "SNAP"):
        definition = re.search(rf"^#define {macro}\(.*?\n(?:.*\\\n)*.*\n", src, re.M)
        assert definition, f"macro {macro} not found"
        assert "&" not in definition.group(0), f"macro {macro} uses the & operator"
    assert src.index("#include <stdint.h>") < src.index("PROG-BEGIN id=1 ")
    assert src.index("PROG-END id=143 ") < src.index("#include <stdio.h>")

    forbidden = re.compile(r"\b(switch|goto|return|sizeof|float|double|struct|union|char|short|int|long|unsigned)\b")
    address_of_scalar = 0
    ofs_slots = 0
    snapshots = 0
    for prog in programs:
        where = f"prog_{prog.prog_id}"
        assert prog.inputs and len(prog.inputs) == len(prog.params), f"{where}: one IN line per parameter"
        for (param, lo, hi), decl in zip(prog.inputs, prog.params, strict=True):
            assert int(lo) <= int(hi), f"{where}: empty range for {param}"
            assert re.fullmatch(rf"u?int(8|16|32|64)_t {param}", decl), f"{where}: parameter {decl!r}"
        assert prog.observed, f"{where}: no observed local"
        names = [name for name, _ in prog.observed]
        assert len(set(names)) == len(names), f"{where}: duplicate OBS"
        assert not (set(names) & {param for param, _, _ in prog.inputs}), f"{where}: a parameter is observed"

        # Epilogue: OBSERVE(k, <name>) for the k-th OBS line, followed by OBSERVE_BASE for an "ofs" slot.
        expected_epilogue: list[str] = []
        for slot, (name, kind) in enumerate(prog.observed):
            expected_epilogue.append(f"    OBSERVE({slot}, {name});")
            if kind.startswith("ofs "):
                ofs_slots += 1
                array = kind.split()[1]
                expected_epilogue.append(f"    OBSERVE_BASE({slot}, {array});")
                assert re.search(rf"^    u?int(8|16|32|64)_t {array}\[\d+\] = \{{0\}};$", prog.body, re.M), (
                    f"{where}: {array} is not a local array initialized with {{0}}"
                )
            else:
                assert kind in ORACLE_OBS_KINDS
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
        address_of_scalar += len(re.findall(r"=\s*&[A-Za-z_]\w*;", code))

        # Driver lines after PROG-END: typed call thunk and table row.
        assert f"static void call_{prog.prog_id}(const arg_t *v)" in src
        assert f"static const prog_desc_t desc_{prog.prog_id} = {{" in src
    assert snapshots > 0
    assert ofs_slots == src.count("    OBSERVE_BASE(") > 0
    # Reading 6 of the header: bodies do take the address of local scalars.
    assert address_of_scalar > 0, "no body takes the address of a local scalar"

    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert '"${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}"' in run_diff
    assert "for cc in gcc clang; do" in run_diff and "for opt in O2 O0; do" in run_diff
    assert 'cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt"' in run_diff


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rdata = _load_rocq_report()
    ddata = _load_diff_report()
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")

    part_b = ddata["part_b_oracle_programs"]
    part_c = ddata["part_c_snippets"]
    part_e = ddata["part_e_gauges_core"]
    c_gauges = [c for c in part_c["configurations"] if not c["name"].endswith("_control")]
    c_control = [c for c in part_c["configurations"] if c["name"].endswith("_control")]
    figures: dict[str, int] = {
        "theorems": rdata["theorem_count"],
        "lemmas": rdata["lemma_count"],
        "proved statements": rdata["total_proved_statements"],
        "closed theorems": rdata["closed_under_global_context_count"],
        "Reals-only theorems": rdata["stdlib_reals_only_count"],
        "CompCert-parameter theorems": rdata["stdlib_reals_and_compcert_count"],
        "Rocq LoC": rdata["rocq_loc_total"],
        "bridge theorems": rdata["compcert_bridge"]["bridge_theorem_count"],
        "extracted core .ml LoC": rdata["ocaml_loc"]["extracted/gauges_core_rocq.ml"],
        "extracted core .mli LoC": rdata["ocaml_loc"]["extracted/gauges_core_rocq.mli"],
        "extracted diff .ml LoC": rdata["ocaml_loc"]["extracted/gauges_diff_rocq.ml"],
        "extracted diff .mli LoC": rdata["ocaml_loc"]["extracted/gauges_diff_rocq.mli"],
        "oracle programs": part_b["programs"],
        "oracle records": part_b["records"],
        "oracle program points": part_b["program_points"],
        "part B checks per run": part_b["control"]["checks"],
        "part B checks": sum(c["checks"] for c in part_b["configurations"]),
        "snippet records": part_c["concrete_records"],
        "snippet program points": part_c["program_points"],
        "part C gauges checks": sum(c["checks"] for c in c_gauges),
        "part C control checks": sum(c["checks"] for c in c_control),
        "part E checks": part_e["checks"],
        "part B gauges tighter": part_b["what_gauges_adds"]["gauges_tighter"],
        "part C gauges tighter": part_c["what_gauges_adds"]["gauges_tighter"],
        "part C gauges equal": part_c["what_gauges_adds"]["equal"],
        "part E snippets equal": part_e["verified_operations"]["snippets_against_upstream_gauges"]["equal"],
        "part E oracle equal": part_e["verified_operations"]["oracle_programs_against_upstream_gauges"]["equal"],
    }
    for label, value in figures.items():
        assert _fmt(value) in readme, f"README.md does not give the {label} figure {_fmt(value)}"
    for label in ("theorems", "closed theorems", "Rocq LoC", "oracle records", "part E checks"):
        assert _fmt(figures[label]) in tcb, f"TCB_AUDIT.md does not give the {label} figure"
    for name in GAUGES_V_FILES:
        row = f"| [`./rocq/{name}`](./rocq/{name}) | {rdata['rocq_loc_by_file'][name]:,} | "
        row += f"{rdata['theorems_by_file'][name]} | {rdata['lemmas_by_file'][name]} |"
        assert row in tcb, f"TCB_AUDIT.md: stale table row for {name}"

    # Per-run glue counters quoted by the README: the range of joins that fell back to top.
    fallbacks = [_glue_stats(line)["join"] for line in part_e["verified_operations"]["glue_fallbacks"]]
    assert f"`{min(fallbacks)}` to `{max(fallbacks)}`" in readme

    for doc_name, text in (("README.md", readme), ("TCB_AUDIT.md", tcb), ("plan", plan)):
        for bug_id in CONFIRMED_BUG_IDS:
            assert f"`{bug_id}`" in text, f"{doc_name} does not name {bug_id}"
        # Model-level findings are named with their class and never presented as live defects.
        for stem, (cls, _lines, _diff) in WITNESS_CATALOGUE.items():
            if cls != "bug":
                assert f"`{cls}_{stem}`" in text, f"{doc_name} does not name {cls}_{stem}"
                assert f"`bug_{stem}`" not in text and f"`bug_gauges_{stem}`" not in text
        assert "soundness_outside_iso_c" in text, f"{doc_name} does not give the category of the second defect"
    for cand in REJECTED_CANDIDATE_IDS:
        assert f"`{cand}`" in readme, f"README.md does not list {cand}"
    # Routing rule of AGENTS.md, Section 1: nothing is filed from this repository.
    assert "no upstream bug report is created in this repository" in readme
    assert not list(PROTO_ROOT.rglob("*upstream*report*")), "no upstream report file may live in gauges-verified/"


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = PLAN_DOC.read_text(encoding="utf-8")
    assert "> **Status: COMPLETED (Shipped in [`../gauges-verified/`](../gauges-verified/README.md))**" in plan
    assert "IN PROGRESS" not in plan
    for worker in ("bounds-lattice-prover", "transfer-prover", "oracle-builder", "compcert-prover", "diff-hunter"):
        assert f"`{worker}`" in plan
    assert "`witness-prover`" in plan and "`qa-auditor`" in plan


@pytest.mark.unit
def test_root_readme_and_pyproject_integration() -> None:
    root_readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    defect_catalog = (REPO_ROOT / "docs" / "DEFECT_CATALOG.md").read_text(encoding="utf-8")
    tcb_docs = (REPO_ROOT / "docs" / "TCB_AND_BRIDGES.md").read_text(encoding="utf-8")
    docker_docs = (REPO_ROOT / "docs" / "DOCKER_REPRODUCTION.md").read_text(encoding="utf-8")
    for needle in (
        "| 8 | **`Gauges_core`** |",
        "[README](./gauges-verified/README.md)",
        "[TCB](./gauges-verified/TCB_AUDIT.md)",
        "[Defect Catalog](./docs/DEFECT_CATALOG.md)",
        "[TCB](./docs/TCB_AND_BRIDGES.md)",
        "[`./docs/DOCKER_REPRODUCTION.md`](./docs/DOCKER_REPRODUCTION.md)",
    ):
        assert needle in root_readme, f"root README.md lacks {needle!r}"
    assert "`bug_gauges_pointer_narrow_cast`" in defect_catalog
    assert "`bug_gauges_absolute_pointer_wrap`" in defect_catalog
    assert "[`../gauges-verified/TCB_AUDIT.md`](../gauges-verified/TCB_AUDIT.md)" in tcb_docs
    assert "docker build -f gauges-verified/docker/Dockerfile.rocq -t gauges-rocq:local gauges-verified" in docker_docs
    assert (REPO_ROOT / "docs" / "PLAN_GAUGES_VERIFIED.md").exists()
    # The domain is no longer listed as outside the verified scope.
    assert "such as `Equality` and `Gauges`" not in root_readme

    pyproject = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert "gauges-verified/tests" in pyproject["tool"]["pytest"]["ini_options"]["testpaths"]
    assert "gauges-verified/tests" in pyproject["tool"]["ruff"]["src"]
    assert pyproject["tool"]["pytest"]["ini_options"]["testpaths"] == pyproject["tool"]["ruff"]["src"]
    for domain in (*SIBLING_DOMAINS, "octagons-verified", "model-verified", "engine-verified"):
        assert f"{domain}/tests" in pyproject["tool"]["ruff"]["src"]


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


def _stage_gauges_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "gauges-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_gauges_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=GAUGES_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/gauges-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/gauges-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="gauges-verified-rocq",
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
    stage = tmp_path / "gauges-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="gauges-verified-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42", "DIFF_RANDOM_CASES": "150"},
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
    # Both live defects reproduced in this very run, and the witness catalogue still matches it.
    assert [e["bug_id"] for e in data["known_bugs"] if e["reproduced_live"]] == list(CONFIRMED_BUG_IDS)
    bug_diffs = {diff for cls, _lines, diff in _witness_lines().values() if cls == "bug"}
    assert bug_diffs == {entry["bug_id"] for entry in data["known_bugs"]}
