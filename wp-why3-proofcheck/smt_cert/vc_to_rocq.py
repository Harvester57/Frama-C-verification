"""Exact SMT-LIB2 WP Verification Condition to Rocq 9.2 translator and auditor.

Translates Frama-C WP / Why3 emitted verification conditions (``;; Goal "wp"``)
directly into self-contained Rocq 9.2 ``.v`` proof obligations importing Wave 1's
verified ``WpWhy3IntMem`` and ``WpWhy3FloatMath`` libraries:
- Preserves the exact goal binders, types, hypotheses, and conclusion (zero weakening).
- Universally quantifies uninterpreted WP symbols (``region``, ``linked``, ``sconst``)
  so no proof can exploit a particular consistency-model instantiation.
- Zero ``Admitted``, zero custom axioms, checked via ``Print Assumptions``.
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from .sexpr import SExpr, SExprAtom, SExprError, SExprList, atom_str, is_atom, is_list, parse_sexprs

TIER1_STRATEGIES: tuple[str, ...] = (
    "rocq_lia",
    "rocq_cdiv_nia",
    "rocq_cbits",
    "rocq_flocq",
    "rocq_mem",
    "default",
)

EXTERNAL_ROCQ_MAX_BYTES: int = 131072
EXTERNAL_ROCQ_MAX_NAME_LEN: int = 160

ALLOWED_REALS_AXIOMS: frozenset[str] = frozenset(
    {
        "ClassicalDedekindReals.sig_forall_dec",
        "ClassicalDedekindReals.sig_not_dec",
        "Classical_Prop.classic",
        "FunctionalExtensionality.functional_extensionality_dep",
    }
)

ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS: frozenset[str] = frozenset(
    {
        "ClassicalEpsilon.constructive_indefinite_description",
        "Classical_Prop.classic",
    }
)

_SHIFT_SCAN_IMPORT_LINE: str = "From WpWhy3IntMem Require Import ShiftScanConsistency."

# Forbidden proof-escape and environment-hijack tokens in generated or audited Rocq VC files.
_FORBIDDEN_ROCQ_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("admitted", re.compile(r"\bAdmitted\s*\.", re.MULTILINE)),
    ("admit", re.compile(r"\badmit\b", re.MULTILINE)),
    (
        "axiom",
        re.compile(
            r"^\s*(?:(?:Local|Global)\s+)?(?:Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|Hypothesis|Hypotheses|Context)\b",
            re.MULTILINE,
        ),
    ),
    ("abort", re.compile(r"\bAbort\s*\.", re.MULTILINE)),
    ("give_up", re.compile(r"\bgive_up\b", re.MULTILINE)),
    (
        "section_or_module",
        re.compile(r"^\s*(?:Section|End|Module|Declare\s+Module|Include)\b", re.MULTILINE),
    ),
    (
        "notation",
        re.compile(
            r"^\s*(?:(?:Local|Global)\s+)?(?:Notation|Infix|Reserved\s+Notation|Tactic\s+Notation)\b",
            re.MULTILINE,
        ),
    ),
    (
        "option_mutation",
        re.compile(r"^\s*(?:(?:Local|Global)\s+)?(?:Set|Unset|Add|Remove)\s+", re.MULTILINE),
    ),
    (
        "opacity_or_strategy",
        re.compile(r"^\s*(?:(?:Local|Global)\s+)?(?:Opaque|Transparent|Strategy)\b", re.MULTILINE),
    ),
    (
        "coercion_or_canonical",
        re.compile(
            r"^\s*(?:(?:Local|Global)\s+)?(?:Coercion|Identity\s+Coercion|Canonical)\b",
            re.MULTILINE,
        ),
    ),
    (
        "program_or_class",
        re.compile(
            r"^\s*(?:Program\b|(?:(?:Local|Global)\s+)?(?:Class|Existing\s+Class)\b)",
            re.MULTILINE,
        ),
    ),
    (
        "hint_extern",
        re.compile(
            r"^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Export)\s+)?Hint\s+Extern\b",
            re.MULTILINE,
        ),
    ),
    (
        "ltac",
        re.compile(r"\b(?:Ltac2|Ltac)\b", re.MULTILINE),
    ),
    (
        "load_or_ml_module",
        re.compile(r"\b(?:Load|Declare\s+ML\s+Module)\b", re.MULTILINE),
    ),
    (
        "hint_db",
        re.compile(r"\bHint\s+(?:Resolve|Rewrite)\b", re.MULTILINE),
    ),
    (
        "existing_instances",
        re.compile(r"\bExisting\s+Instances\b", re.MULTILINE),
    ),
)

_ALLOWED_IMPORT_LINES: frozenset[str] = frozenset(
    {
        "From Stdlib Require Import ZArith Lia Bool.",
        "From WpWhy3IntMem Require Import IntMemPrelude CintRealization CdivRealization CbitsRealization MemAddrRealization MemoryRealization.",
        "From Stdlib Require Import Reals Lra.",
        "From Flocq Require Import Core IEEE754.BinarySingleNaN.",
        "From WpWhy3FloatMath Require Import FlocqBridge CmathRealization CfloatRealization.",
    }
)

_ALLOWED_INSTANCE_LINES: frozenset[str] = frozenset(
    {
        "Local Existing Instance MemAddr.DecEq_addr.",
    }
)

_IMPORT_LINE_RE = re.compile(r"^\s*(?:From\s+\S+\s+)?(?:Require|Import|Export)\b")
_INSTANCE_LINE_RE = re.compile(r"^\s*(?:(?:Local|Global)\s+)?(?:Declare\s+Instance|Existing\s+Instance|Instance)\b")

# Rocq reserved words that must be alpha-renamed if they appear as SMT2 variable names.
_ROCQ_RESERVED: frozenset[str] = frozenset(
    {
        "as",
        "at",
        "by",
        "cofix",
        "else",
        "end",
        "exists",
        "exists2",
        "fix",
        "for",
        "forall",
        "fun",
        "if",
        "in",
        "is",
        "let",
        "match",
        "mod",
        "of",
        "return",
        "struct",
        "then",
        "using",
        "where",
        "with",
        "Prop",
        "Set",
        "Type",
        "True",
        "False",
        "bool",
        "true",
        "false",
        "Z",
        "R",
        "addr",
        "base",
        "offset",
        "shift",
        "null",
        "global",
        "region",
        "linked",
        "sconst",
        "scinit",
        "framed",
        "eqmem",
        "memcpy",
        "valid_rw",
        "valid_rd",
        "valid_obj",
        "invalid",
        "included",
        "separated",
        "land",
        "lor",
        "lxor",
        "lnot",
        "lsl",
        "lsr",
        "div",
        "cmod",
        "abs",
        "sqrt",
        "exp",
        "min",
        "max",
        "id",
        "not",
        "and",
        "or",
        "iff",
        "eq",
        "lt",
        "le",
        "gt",
        "ge",
        "map",
        "get",
        "set",
        "list",
        "nil",
        "cons",
        "option",
        "Some",
        "None",
        "I",
        "O",
        "S",
        "IZR",
        "Rabs",
        "Cint",
        "Cdiv",
        "Cbits",
        "Cfloat",
        "MemAddr",
        "Memory",
        "Map",
        "Ltac",
        "Ltac2",
        "Load",
    }
)

_CINT_PREDICATES: dict[str, str] = {
    "is_bool": "Cint.is_bool",
    "is_uint8": "Cint.is_uint8",
    "is_sint8": "Cint.is_sint8",
    "is_uint16": "Cint.is_uint16",
    "is_sint16": "Cint.is_sint16",
    "is_uint32": "Cint.is_uint32",
    "is_sint32": "Cint.is_sint32",
    "is_uint64": "Cint.is_uint64",
    "is_sint64": "Cint.is_sint64",
    "is_uint128": "Cint.is_uint128",
    "is_sint128": "Cint.is_sint128",
    "is_uint": "Cint.is_uint",
    "is_sint": "Cint.is_sint",
}

_CINT_CONVERSIONS: dict[str, str] = {
    "to_uint8": "Cint.to_uint8",
    "to_sint8": "Cint.to_sint8",
    "to_uint16": "Cint.to_uint16",
    "to_sint16": "Cint.to_sint16",
    "to_uint32": "Cint.to_uint32",
    "to_sint32": "Cint.to_sint32",
    "to_uint64": "Cint.to_uint64",
    "to_sint64": "Cint.to_sint64",
    "to_uint128": "Cint.to_uint128",
    "to_sint128": "Cint.to_sint128",
    "to_uint": "Cint.to_uint",
    "to_sint": "Cint.to_sint",
}

_CHUNK_PREDICATES: dict[str, str] = {
    "is_bool_chunk": "Cint.is_bool",
    "is_uint8_chunk": "Cint.is_uint8",
    "is_sint8_chunk": "Cint.is_sint8",
    "is_uint16_chunk": "Cint.is_uint16",
    "is_sint16_chunk": "Cint.is_sint16",
    "is_uint32_chunk": "Cint.is_uint32",
    "is_sint32_chunk": "Cint.is_sint32",
    "is_uint64_chunk": "Cint.is_uint64",
    "is_sint64_chunk": "Cint.is_sint64",
    "is_uint128_chunk": "Cint.is_uint128",
    "is_sint128_chunk": "Cint.is_sint128",
}

_CBITS_FUNCS: dict[str, str] = {
    "land": "Cbits.land",
    "lor": "Cbits.lor",
    "lxor": "Cbits.lxor",
    "lnot": "Cbits.lnot",
    "lsl": "Cbits.lsl",
    "lsr": "Cbits.lsr",
}


class TranslationError(ValueError):
    """Raised when an SMT2 WP VC cannot be faithfully translated into Rocq 9.2."""


@dataclass(frozen=True)
class _UserDefInfo:
    """Metadata for a translated user-defined ACSL preamble symbol."""

    smt_name: str
    rocq_name: str
    param_sorts: tuple[str, ...]
    ret_sort: str
    kind: str  # "inlined" (Class 1/2), "fixpoint" (Class 3a), "ground_table" (V3), or "recursive" (Class 3b)
    rocq_type: str = ""
    extra_uninterp: tuple[str, ...] = ()
    extra_oracles: tuple[str, ...] = ()
    extra_recs: tuple[str, ...] = ()
    hyp_name: str = ""
    unfold_lemma_name: str = ""
    q_default_lemma_name: str = ""


@dataclass(frozen=True)
class RocqTranslationResult:
    """Result of translating one Frama-C WP SMT2 VC into a Rocq 9.2 ``.v`` file."""

    ok: bool
    vc_name: str
    theorem_name: str
    smt2_sha256: str
    uses_reals_or_floats: bool
    rocq_source: str = ""
    error: str = ""
    uninterpreted_params: tuple[str, ...] = ()
    chunk_predicates_used: tuple[str, ...] = ()
    user_definitions_inlined: tuple[str, ...] = ()
    user_recursive_defs_assumed: tuple[str, ...] = ()
    user_fixpoint_defs: tuple[str, ...] = ()
    user_ground_table_defs: tuple[str, ...] = ()
    consistency_witness_lemmas: tuple[str, ...] = ()
    consistency_witness_block: str = ""
    header_env: str = ""
    target_stmt: str = ""
    default_proof_body: str = ""
    strategy: str = "default"
    used_memory: bool = False
    imports: tuple[str, ...] = ()


@dataclass(frozen=True)
class RocqSkeletonResult:
    """Read-only Rocq 9.2 skeleton template and cryptographic metadata for one VC."""

    ok: bool
    vc_name: str
    theorem_name: str
    smt2_sha256: str
    skeleton_v: str = ""
    metadata: dict[str, Any] = field(default_factory=dict)
    error: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "vc_name": self.vc_name,
            "theorem_name": self.theorem_name,
            "smt2_sha256": self.smt2_sha256,
            "skeleton_v": self.skeleton_v,
            "metadata": dict(self.metadata),
            "error": self.error,
        }


@dataclass(frozen=True)
class ExternalRocqProofResult:
    """Result of zero-trust verification of an externally supplied Rocq 9.2 proof."""

    ok: bool
    vc_name: str
    theorem_name: str
    smt2_sha256: str
    rocq_sha256: str = ""
    assumption_class: str = "invalid"
    assumptions: tuple[str, ...] = ()
    unexpected_axioms: tuple[str, ...] = ()
    elapsed_ms: float = 0.0
    coqc_error: str = ""
    stage_failed: str = ""
    hygiene_violations: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "vc_name": self.vc_name,
            "theorem_name": self.theorem_name,
            "smt2_sha256": self.smt2_sha256,
            "rocq_sha256": self.rocq_sha256,
            "assumption_class": self.assumption_class,
            "assumptions": list(self.assumptions),
            "unexpected_axioms": list(self.unexpected_axioms),
            "elapsed_ms": self.elapsed_ms,
            "coqc_error": self.coqc_error,
            "stage_failed": self.stage_failed,
            "hygiene_violations": list(self.hygiene_violations),
        }


@dataclass
class _SortEnv:
    """Tracks SMT2 variable sorts and translated Rocq names across nested scopes."""

    var_sorts: dict[str, str] = field(default_factory=dict)
    var_names: dict[str, str] = field(default_factory=dict)
    uses_reals_or_floats: bool = False
    used_uninterpreted: set[str] = field(default_factory=set)
    used_chunks: set[str] = field(default_factory=set)
    used_cdiv: bool = False
    used_zdiv: bool = False
    used_cbits: bool = False
    used_memory: bool = False
    used_floats: bool = False
    user_defs: dict[str, _UserDefInfo] = field(default_factory=dict)
    used_user_recs: set[str] = field(default_factory=set)
    used_oracles: set[str] = field(default_factory=set)

    def copy_scope(self) -> _SortEnv:
        child = _SortEnv(
            var_sorts=dict(self.var_sorts),
            var_names=dict(self.var_names),
            uses_reals_or_floats=self.uses_reals_or_floats,
            used_uninterpreted=self.used_uninterpreted,
            used_chunks=self.used_chunks,
            used_cdiv=self.used_cdiv,
            used_zdiv=self.used_zdiv,
            used_cbits=self.used_cbits,
            used_memory=self.used_memory,
            used_floats=self.used_floats,
            user_defs=self.user_defs,
            used_user_recs=self.used_user_recs,
            used_oracles=self.used_oracles,
        )
        return child

    def fork_trial(self) -> _SortEnv:
        """Create an isolated copy for speculative translation without mutating flags on failure."""
        return _SortEnv(
            var_sorts=dict(self.var_sorts),
            var_names=dict(self.var_names),
            uses_reals_or_floats=self.uses_reals_or_floats,
            used_uninterpreted=set(self.used_uninterpreted),
            used_chunks=set(self.used_chunks),
            used_cdiv=self.used_cdiv,
            used_zdiv=self.used_zdiv,
            used_cbits=self.used_cbits,
            used_memory=self.used_memory,
            used_floats=self.used_floats,
            user_defs=self.user_defs,
            used_user_recs=set(self.used_user_recs),
            used_oracles=set(self.used_oracles),
        )

    def commit_trial(self, trial: _SortEnv) -> None:
        """Merge flags and used-symbol sets from a successful speculative translation."""
        self.uses_reals_or_floats = self.uses_reals_or_floats or trial.uses_reals_or_floats
        self.used_uninterpreted.update(trial.used_uninterpreted)
        self.used_chunks.update(trial.used_chunks)
        self.used_cdiv = self.used_cdiv or trial.used_cdiv
        self.used_zdiv = self.used_zdiv or trial.used_zdiv
        self.used_cbits = self.used_cbits or trial.used_cbits
        self.used_memory = self.used_memory or trial.used_memory
        self.used_floats = self.used_floats or trial.used_floats
        self.used_user_recs.update(trial.used_user_recs)
        self.used_oracles.update(trial.used_oracles)

    def merge_flags_from(self, child: _SortEnv) -> None:
        self.uses_reals_or_floats = self.uses_reals_or_floats or child.uses_reals_or_floats
        self.used_uninterpreted.update(child.used_uninterpreted)
        self.used_chunks.update(child.used_chunks)
        self.used_cdiv = self.used_cdiv or child.used_cdiv
        self.used_zdiv = self.used_zdiv or child.used_zdiv
        self.used_cbits = self.used_cbits or child.used_cbits
        self.used_memory = self.used_memory or child.used_memory
        self.used_floats = self.used_floats or child.used_floats
        self.used_user_recs.update(child.used_user_recs)
        self.used_oracles.update(child.used_oracles)

    def bind(self, smt_name: str, sort_tag: str) -> str:
        safe = _sanitize_ident(smt_name)
        existing = set(self.var_names.values())
        candidate = safe
        idx = 1
        while candidate in existing:
            candidate = f"{safe}_{idx}"
            idx += 1
        self.var_sorts[smt_name] = sort_tag
        self.var_names[smt_name] = candidate
        return candidate


def _sanitize_ident(name: str) -> str:
    """Convert an SMT-LIB2 identifier into a valid, non-reserved Rocq identifier."""
    raw = name.strip("|")
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"v_{cleaned}"
    if cleaned in _ROCQ_RESERVED or cleaned.startswith(("wp_", "H_wp_")):
        cleaned = f"v_{cleaned}"
    return cleaned


def _extract_goal_wp_expr(smt2_text: str) -> SExpr:
    """Extract the exact formula ``G`` from ``;; Goal "wp"\\n(assert (not G))``."""
    marker = ';; Goal "wp"'
    idx = smt2_text.rfind(marker)
    if idx == -1:
        raise TranslationError('SMT2 file does not contain expected marker `;; Goal "wp"`')
    tail = smt2_text[idx + len(marker) :]
    exprs = parse_sexprs(tail)
    for expr in exprs:
        if is_list(expr, "assert") and len(expr) == 2:
            inner = expr[1]
            if is_list(inner, "not") and len(inner) == 2:
                return inner[1]
            raise TranslationError('Goal assertion under `;; Goal "wp"` is not of form `(assert (not <goal>))`')
    raise TranslationError('No `(assert (not ...))` found after `;; Goal "wp"`')


def _parse_sort(sort_expr: SExpr, env: _SortEnv) -> tuple[str, str]:
    """Return ``(sort_tag, rocq_type_str)`` for an SMT-LIB2 sort expression."""
    if isinstance(sort_expr, SExprAtom):
        s = sort_expr.value
        if s == "Int":
            return ("Int", "Z")
        if s == "Real":
            env.uses_reals_or_floats = True
            return ("Real", "R")
        if s == "Bool":
            return ("Bool", "bool")
        if s == "addr":
            env.used_memory = True
            return ("addr", "MemAddr.addr")
        if s == "Float32":
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("Float32", "Cfloat.f32")
        if s == "Float64":
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("Float64", "Cfloat.f64")
        if s == "sign":
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("sign", "Cfloat.sign")
        raise TranslationError(f"Unsupported atomic SMT2 sort: {s!r}")

    if is_list(sort_expr, "Array") and len(sort_expr) == 3:
        k_tag, k_rocq = _parse_sort(sort_expr[1], env)
        v_tag, v_rocq = _parse_sort(sort_expr[2], env)
        env.used_memory = True
        return (f"Array({k_tag},{v_tag})", f"(Map.map {k_rocq} {v_rocq})")

    if is_list(sort_expr, "_") and len(sort_expr) == 4 and is_atom(sort_expr[1], "FloatingPoint"):
        eb = atom_str(sort_expr[2])
        sb = atom_str(sort_expr[3])
        if eb == "8" and sb == "24":
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("Float32", "Cfloat.f32")
        if eb == "11" and sb == "53":
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("Float64", "Cfloat.f64")

    raise TranslationError(f"Unsupported compound SMT2 sort: {sort_expr}")


def _emit_real_literal(text: str) -> str:
    """Convert an SMT2 decimal or integer numeral into an exact Rocq ``R`` expression."""
    if "." in text:
        frac = Fraction(text)
        if frac.denominator == 1:
            return f"(IZR ({frac.numerator})%Z)"
        return f"((IZR ({frac.numerator})%Z) / (IZR ({frac.denominator})%Z))%R"
    val = int(text)
    return f"(IZR ({val})%Z)"


def _emit_flocq_fp_literal(sign_tok: str, exp_tok: str, mant_tok: str) -> tuple[str, str]:
    """Translate ``(fp #bS #bE #bM)`` into an exact Flocq ``BinarySingleNaN.binary_float``.

    Returns ``(sort_tag, rocq_term)`` where ``sort_tag`` is ``"Float32"`` or ``"Float64"``.
    Uses ``@B754_finite prec emax s mant exp eq_refl`` so ``is_finite`` and ``B2R``
    evaluate by kernel reduction in 0ms without axioms.
    """
    if not (sign_tok.startswith("#b") and exp_tok.startswith("#b") and mant_tok.startswith("#b")):
        raise TranslationError(f"Unsupported non-binary fp literal: ({sign_tok}, {exp_tok}, {mant_tok})")
    s_bits = sign_tok[2:]
    e_bits = exp_tok[2:]
    m_bits = mant_tok[2:]
    if len(s_bits) != 1:
        raise TranslationError(f"Invalid fp sign bit length: {sign_tok}")

    if len(e_bits) == 8 and len(m_bits) == 23:
        prec, emax, bias, sort_tag = 24, 128, 127, "Float32"
    elif len(e_bits) == 11 and len(m_bits) == 52:
        prec, emax, bias, sort_tag = 53, 1024, 1023, "Float64"
    else:
        raise TranslationError(f"Unsupported IEEE-754 bit widths: exp={len(e_bits)}, mant={len(m_bits)}")

    sign_bool = "true" if s_bits == "1" else "false"
    e_val = int(e_bits, 2)
    m_val = int(m_bits, 2)
    e_max_raw = (1 << len(e_bits)) - 1

    if e_val == 0 and m_val == 0:
        return (sort_tag, f"(@B754_zero {prec} {emax} {sign_bool})")
    if e_val == e_max_raw and m_val == 0:
        return (sort_tag, f"(@B754_infinity {prec} {emax} {sign_bool})")
    if e_val == e_max_raw and m_val != 0:
        return (sort_tag, f"(@B754_nan {prec} {emax})")

    if e_val > 0:
        # Normal finite number: mant = 2^(prec-1) + m_val, exp = e_val - bias - (prec - 1)
        mant = (1 << (prec - 1)) + m_val
        exp = e_val - bias - (prec - 1)
    else:
        # Subnormal finite number
        mant = m_val
        exp = 1 - bias - (prec - 1)

    return (sort_tag, f"(@B754_finite {prec} {emax} {sign_bool} ({mant}%positive) ({exp}%Z) eq_refl)")


def _bool_eqb(s1: str, t1: str, s2: str, t2: str) -> str:
    """Emit a Rocq decidable boolean equality for compatible value sorts."""
    if s1 == "Int" and s2 == "Int":
        return f"(Z.eqb {t1} {t2})"
    if s1 == "Bool" and s2 == "Bool":
        return f"(Bool.eqb {t1} {t2})"
    if s1 == "addr" and s2 == "addr":
        return f"(MemAddr.addr_eqb {t1} {t2})"
    raise TranslationError(f"Boolean equality on unsupported sorts ({s1}, {s2})")


def _translate_user_call(
    smt_name: str,
    arg_exprs: tuple[SExpr, ...],
    env: _SortEnv,
) -> tuple[str, str]:
    """Translate an application of a user-defined ACSL preamble symbol ``P_*`` / ``L_*``."""
    info = env.user_defs[smt_name]
    if len(arg_exprs) != len(info.param_sorts):
        raise TranslationError(
            f"User symbol `{smt_name}` expected {len(info.param_sorts)} arg(s), got {len(arg_exprs)}"
        )
    translated_args: list[str] = []
    for param_sort, arg_expr in zip(info.param_sorts, arg_exprs, strict=True):
        if param_sort == "Bool":
            translated_args.append(_translate_bool_expr(arg_expr, env))
        else:
            a_sort, a_rocq = _infer_term(arg_expr, env)
            if param_sort == "Real" and a_sort == "Int":
                a_rocq = f"(IZR {a_rocq})"
            elif a_sort != param_sort:
                raise TranslationError(f"User symbol `{smt_name}` expected arg sort {param_sort}, got {a_sort}")
            translated_args.append(a_rocq)

    env.used_uninterpreted.update(info.extra_uninterp)
    env.used_oracles.update(info.extra_oracles)
    env.used_user_recs.update(info.extra_recs)
    if info.kind == "recursive":
        env.used_user_recs.add(smt_name)
        extra_args: list[str] = []
    else:
        extra_args = (
            [f"wp_{u}" for u in info.extra_uninterp]
            + list(info.extra_oracles)
            + [env.user_defs[r].rocq_name for r in info.extra_recs]
        )
    call_parts = [info.rocq_name, *extra_args, *translated_args]
    call_str = call_parts[0] if len(call_parts) == 1 else f"({' '.join(call_parts)})"
    return (info.ret_sort, call_str)


def _infer_term(expr: SExpr, env: _SortEnv) -> tuple[str, str]:
    """Translate an SMT-LIB2 term into ``(sort_tag, rocq_term_str)``."""
    if isinstance(expr, SExprAtom):
        tok = expr.value
        if tok in env.var_names:
            return (env.var_sorts[tok], env.var_names[tok])
        if tok in env.user_defs:
            ret_sort, call_str = _translate_user_call(tok, (), env)
            if ret_sort == "Prop":
                raise TranslationError(f"Prop-valued user symbol `{tok}` used in term position")
            return (ret_sort, call_str)
        if tok == "true":
            return ("Bool", "true")
        if tok == "false":
            return ("Bool", "false")
        if tok == "null":
            env.used_memory = True
            return ("addr", "MemAddr.null")
        if tok in ("Positive", "Negative", "NaN_Sign"):
            env.uses_reals_or_floats = True
            env.used_floats = True
            return ("sign", f"Cfloat.{tok}")
        if re.fullmatch(r"[0-9]+", tok):
            return ("Int", f"({tok})%Z")
        if re.fullmatch(r"[0-9]+\.[0-9]+", tok):
            env.uses_reals_or_floats = True
            return ("Real", _emit_real_literal(tok))
        raise TranslationError(f"Unknown SMT2 term atom: {tok!r}")

    if len(expr) == 0:
        raise TranslationError("Empty S-expression term")

    head_node = expr[0]
    if is_list(head_node, "_"):
        # Indexed operator such as (_ to_fp 11 53)
        raise TranslationError(f"Unsupported indexed term operator in goal: {head_node}")

    head = atom_str(head_node)

    # Annotated term (! term :named ... :pattern ...)
    if head == "!" and len(expr) >= 2:
        return _infer_term(expr[1], env)

    # Local let binding inside term (evaluate RHS bindings in outer env before copying flags)
    if head == "let" and len(expr) == 3 and isinstance(expr[1], SExprList):
        evaluated: list[tuple[str, str, str]] = []
        for b in expr[1]:
            if not isinstance(b, SExprList) or len(b) != 2:
                raise TranslationError(f"Malformed let binding: {b}")
            b_name = atom_str(b[0])
            b_sort, b_rocq = _infer_term(b[1], env)
            evaluated.append((b_name, b_sort, b_rocq))
        child_env = env.copy_scope()
        bindings: list[tuple[str, str]] = []
        for b_name, b_sort, b_rocq in evaluated:
            r_name = child_env.bind(b_name, b_sort)
            bindings.append((r_name, b_rocq))
        body_sort, body_rocq = _infer_term(expr[2], child_env)
        env.merge_flags_from(child_env)
        out = body_rocq
        for r_name, b_rocq in reversed(bindings):
            out = f"(let {r_name} := {b_rocq} in {out})"
        return (body_sort, out)

    # IEEE-754 concrete literal (fp #bS #bE #bM)
    if head == "fp" and len(expr) == 4:
        env.uses_reals_or_floats = True
        env.used_floats = True
        return _emit_flocq_fp_literal(atom_str(expr[1]), atom_str(expr[2]), atom_str(expr[3]))

    # Unary minus
    if head == "-" and len(expr) == 2:
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Int":
            return ("Int", f"(- {t1})%Z")
        if s1 == "Real":
            return ("Real", f"(- {t1})%R")
        raise TranslationError(f"Unary `-` on unsupported sort {s1}")

    # N-ary arithmetic +, -, *, /
    if head in ("+", "-", "*") and len(expr) >= 3:
        parts = [_infer_term(arg, env) for arg in expr.items[1:]]
        sorts = {s for s, _ in parts}
        if sorts == {"Int"}:
            op = f" {head} "
            return ("Int", f"({op.join(t for _, t in parts)})%Z")
        if sorts <= {"Real", "Int"} and "Real" in sorts:
            env.uses_reals_or_floats = True
            coerced = [f"(IZR {t})" if s == "Int" else t for s, t in parts]
            op = f" {head} "
            return ("Real", f"({op.join(coerced)})%R")
        raise TranslationError(f"Arithmetic `{head}` on incompatible sorts {sorts}")

    if head == "/" and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        env.uses_reals_or_floats = True
        r1 = f"(IZR {t1})" if s1 == "Int" else t1
        r2 = f"(IZR {t2})" if s2 == "Int" else t2
        return ("Real", f"({r1} / {r2})%R")

    # Cdiv (C99 truncated) / SMT-LIB2 Euclidean division & modulo, parameterized at divisor 0
    if head in ("div1", "cdiv") and len(expr) == 3:
        env.used_cdiv = True
        env.used_uninterpreted.add("cdiv0")
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(ComputerDivision.cdiv_safe wp_cdiv0 {t1} {t2})")
    if head in ("mod1", "cmod") and len(expr) == 3:
        env.used_cdiv = True
        env.used_uninterpreted.add("cmod0")
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(ComputerDivision.cmod_safe wp_cmod0 {t1} {t2})")
    if head == "div" and len(expr) == 3:
        env.used_zdiv = True
        env.used_uninterpreted.add("div0")
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(EuclideanDivision.smt_ediv_safe wp_div0 {t1} {t2})")
    if head == "mod" and len(expr) == 3:
        env.used_zdiv = True
        env.used_uninterpreted.add("mod0")
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(EuclideanDivision.smt_emod_safe wp_mod0 {t1} {t2})")

    # Cint conversions (to_uint32, to_sint32, ..., to_bool)
    if head == "to_bool" and len(expr) == 2:
        s1, t1 = _infer_term(expr[1], env)
        if s1 != "Int":
            raise TranslationError(f"to_bool applied to non-Int sort {s1}")
        return ("Int", f"(Cint.to_bool {t1})")
    if head in _CINT_CONVERSIONS:
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return ("Int", f"({_CINT_CONVERSIONS[head]} {' '.join(args)})")

    # Cbits bitwise ops
    if head in _CBITS_FUNCS:
        env.used_cbits = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return ("Int", f"({_CBITS_FUNCS[head]} {' '.join(args)})")

    if head == "abs" and len(expr) == 2:
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Int":
            return ("Int", f"(Z.abs {t1})")
        if s1 == "Real":
            env.uses_reals_or_floats = True
            return ("Real", f"(Rabs {t1})")

    if head in ("min", "max") and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 == "Int" and s2 == "Int":
            z_fn = "Z.min" if head == "min" else "Z.max"
            return ("Int", f"({z_fn} {t1} {t2})")
        if {s1, s2} <= {"Real", "Int"} and "Real" in (s1, s2):
            env.uses_reals_or_floats = True
            r1 = f"(IZR {t1})" if s1 == "Int" else t1
            r2 = f"(IZR {t2})" if s2 == "Int" else t2
            r_fn = "Rmin" if head == "min" else "Rmax"
            return ("Real", f"({r_fn} {r1} {r2})")
        raise TranslationError(f"`{head}` applied to incompatible sorts ({s1}, {s2})")

    if head == "to_real" and len(expr) == 2:
        env.uses_reals_or_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Real":
            return ("Real", t1)
        return ("Real", f"(IZR {t1})")

    # Memory / Addr terms
    if head in ("mk_addr", "addrqtmk") and len(expr) == 3:
        env.used_memory = True
        _, b = _infer_term(expr[1], env)
        _, o = _infer_term(expr[2], env)
        return ("addr", f"(MemAddr.mkaddr {b} {o})")
    if head == "int_of_addr" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("int_of_addr")
        _, p = _infer_term(expr[1], env)
        return ("Int", f"(wp_int_of_addr {p})")
    if head == "addr_of_int" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.update(("addr_of_int", "int_of_addr", "static_malloc"))
        _, n = _infer_term(expr[1], env)
        return ("addr", f"(wp_addr_of_int {n})")
    if head == "static_malloc" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("static_malloc")
        _, b = _infer_term(expr[1], env)
        return ("Int", f"(wp_static_malloc {b})")
    if head == "base" and len(expr) == 2:
        env.used_memory = True
        _, p = _infer_term(expr[1], env)
        return ("Int", f"(MemAddr.base {p})")
    if head == "offset" and len(expr) == 2:
        env.used_memory = True
        _, p = _infer_term(expr[1], env)
        return ("Int", f"(MemAddr.offset {p})")
    if head == "shift" and len(expr) == 3:
        env.used_memory = True
        _, p = _infer_term(expr[1], env)
        _, k = _infer_term(expr[2], env)
        return ("addr", f"(MemAddr.shift {p} {k})")
    if head == "global" and len(expr) == 2:
        env.used_memory = True
        _, b = _infer_term(expr[1], env)
        return ("addr", f"(MemAddr.global {b})")
    if head == "region" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("region")
        _, b = _infer_term(expr[1], env)
        return ("Int", f"(wp_region {b})")
    if head == "select" and len(expr) == 3:
        env.used_memory = True
        ms, m = _infer_term(expr[1], env)
        _, k = _infer_term(expr[2], env)
        val_sort = _array_val_sort(ms)
        return (val_sort, f"(Map.get {m} {k})")
    if head == "store" and len(expr) == 4:
        env.used_memory = True
        ms, m = _infer_term(expr[1], env)
        _, k = _infer_term(expr[2], env)
        _, v = _infer_term(expr[3], env)
        return (ms, f"(Map.set {m} {k} {v})")
    if re.fullmatch(r"memcpy\d*", head) and len(expr) == 6:
        env.used_memory = True
        ms, m0 = _infer_term(expr[1], env)
        _, a0 = _infer_term(expr[2], env)
        _, m1 = _infer_term(expr[3], env)
        _, a1 = _infer_term(expr[4], env)
        _, sz = _infer_term(expr[5], env)
        return (ms, f"(Memory.memcpy {m0} {a0} {m1} {a1} {sz})")

    # Float terms
    if head == "fp.to_real" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Float32":
            return ("Real", f"(Cfloat.of_f32 {t1})")
        if s1 == "Float64":
            return ("Real", f"(Cfloat.of_f64 {t1})")
        raise TranslationError(f"fp.to_real applied to non-float sort {s1}")
    if head == "of_f32" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 != "Float32":
            raise TranslationError(f"of_f32 applied to non-Float32 sort {s1}")
        return ("Real", f"(Cfloat.of_f32 {t1})")
    if head == "of_f64" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 != "Float64":
            raise TranslationError(f"of_f64 applied to non-Float64 sort {s1}")
        return ("Real", f"(Cfloat.of_f64 {t1})")
    if head == "to_f32" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        _, t1 = _infer_term(expr[1], env)
        return ("Float32", f"(Cfloat.to_f32 {t1})")
    if head == "to_f64" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        _, t1 = _infer_term(expr[1], env)
        return ("Float64", f"(Cfloat.to_f64 {t1})")
    if head == "fp.neg" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Float32":
            return ("Float32", f"(Cfloat.F32.neg {t1})")
        if s1 == "Float64":
            return ("Float64", f"(Cfloat.F64.neg {t1})")
        raise TranslationError(f"fp.neg applied to non-float sort {s1}")

    # User-defined ACSL logic functions (L_*)
    if head not in env.var_names and head in env.user_defs:
        ret_sort, call_str = _translate_user_call(head, expr.items[1:], env)
        if ret_sort == "Prop":
            raise TranslationError(f"Prop-valued user symbol `{head}` used in term position")
        return (ret_sort, call_str)

    # Term-level ite (returns Z/R/addr/bool/etc.)
    if head == "ite" and len(expr) == 4:
        cond_bool = _translate_bool_expr(expr[1], env)
        st, tt = _infer_term(expr[2], env)
        se, te = _infer_term(expr[3], env)
        if st != se:
            raise TranslationError(f"Term ite branch sort mismatch: {st} vs {se}")
        return (st, f"(if {cond_bool} then {tt} else {te})")

    # Boolean-valued expression used in term position (e.g., stored in (Array addr Bool))
    if head in (
        "not",
        "and",
        "or",
        "=>",
        "=",
        "distinct",
        "<",
        "<=",
        ">",
        ">=",
        "bit_testb",
        "addr_le_bool",
        "addr_lt_bool",
        "separated",
    ):
        b_expr = _translate_bool_expr(expr, env)
        return ("Bool", b_expr)

    raise TranslationError(f"Unsupported SMT2 term operator `{head}` in: {expr}")


def _array_val_sort(array_sort: str) -> str:
    """Extract value sort ``V`` from ``Array(K,V)``."""
    if not array_sort.startswith("Array(") or not array_sort.endswith(")"):
        raise TranslationError(f"Expected Array sort, got {array_sort!r}")
    inner = array_sort[6:-1]
    depth = 0
    for idx, ch in enumerate(inner):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "," and depth == 0:
            return inner[idx + 1 :]
    raise TranslationError(f"Malformed Array sort: {array_sort!r}")


def _translate_bool_expr(expr: SExpr, env: _SortEnv) -> str:
    """Translate a decidable SMT-LIB2 boolean expression into a Rocq ``bool`` term."""
    if isinstance(expr, SExprAtom):
        tok = expr.value
        if tok == "true":
            return "true"
        if tok == "false":
            return "false"
        if tok in env.var_names and env.var_sorts[tok] == "Bool":
            return env.var_names[tok]
        if tok in env.user_defs:
            ret_sort, call_str = _translate_user_call(tok, (), env)
            if ret_sort == "Bool":
                return call_str
            raise TranslationError(f"User symbol `{tok}` has sort {ret_sort}, expected Bool")
        raise TranslationError(f"Cannot convert atom {tok!r} to Rocq bool")

    if len(expr) == 0:
        raise TranslationError("Empty S-expression bool term")

    head = atom_str(expr[0])
    if head == "!" and len(expr) >= 2:
        return _translate_bool_expr(expr[1], env)
    if head == "let" and len(expr) == 3 and isinstance(expr[1], SExprList):
        evaluated: list[tuple[str, str, str]] = []
        for b in expr[1]:
            if not isinstance(b, SExprList) or len(b) != 2:
                raise TranslationError(f"Malformed let binding in bool expr: {b}")
            b_name = atom_str(b[0])
            b_sort, b_rocq = _infer_term(b[1], env)
            evaluated.append((b_name, b_sort, b_rocq))
        child_env = env.copy_scope()
        bindings: list[tuple[str, str]] = []
        for b_name, b_sort, b_rocq in evaluated:
            r_name = child_env.bind(b_name, b_sort)
            bindings.append((r_name, b_rocq))
        body_rocq = _translate_bool_expr(expr[2], child_env)
        env.merge_flags_from(child_env)
        out = body_rocq
        for r_name, b_rocq in reversed(bindings):
            out = f"(let {r_name} := {b_rocq} in {out})"
        return out
    if head == "not" and len(expr) == 2:
        return f"(negb {_translate_bool_expr(expr[1], env)})"
    if head == "and" and len(expr) >= 2:
        parts = [_translate_bool_expr(a, env) for a in expr.items[1:]]
        return f"({' && '.join(parts)})"
    if head == "or" and len(expr) >= 2:
        parts = [_translate_bool_expr(a, env) for a in expr.items[1:]]
        return f"({' || '.join(parts)})"
    if head == "=>" and len(expr) >= 3:
        parts = [_translate_bool_expr(a, env) for a in expr.items[1:]]
        out = parts[-1]
        for prem in reversed(parts[:-1]):
            out = f"(implb {prem} {out})"
        return out
    if head == "ite" and len(expr) == 4:
        c = _translate_bool_expr(expr[1], env)
        t = _translate_bool_expr(expr[2], env)
        e = _translate_bool_expr(expr[3], env)
        return f"(if {c} then {t} else {e})"
    if head in ("<", "<=", ">", ">=") and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 == "Int" and s2 == "Int":
            if head == "<":
                return f"(Z.ltb {t1} {t2})"
            if head == "<=":
                return f"(Z.leb {t1} {t2})"
            if head == ">":
                return f"(Z.ltb {t2} {t1})"
            return f"(Z.leb {t2} {t1})"
        raise TranslationError(f"Boolean comparison `{head}` on non-Int sorts ({s1}, {s2})")
    if head == "=" and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        return _bool_eqb(s1, t1, s2, t2)
    if head == "distinct" and len(expr) >= 3:
        terms = [_infer_term(a, env) for a in expr.items[1:]]
        pairs = [
            f"(negb {_bool_eqb(terms[i][0], terms[i][1], terms[j][0], terms[j][1])})"
            for i in range(len(terms))
            for j in range(i + 1, len(terms))
        ]
        return f"({' && '.join(pairs)})"
    if head in ("fp.lt", "fp.leq") and len(expr) == 3:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 != s2 or s1 not in ("Float32", "Float64"):
            raise TranslationError(f"`{head}` applied to incompatible/non-float sorts ({s1}, {s2})")
        mod = "Cfloat.F32" if s1 == "Float32" else "Cfloat.F64"
        op = "ltb" if head == "fp.lt" else "leb"
        return f"({mod}.{op} {t1} {t2})"
    if head == "bit_testb" and len(expr) == 3:
        env.used_cbits = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return f"(Cbits.bit_testb {t1} {t2})"
    if head == "separated" and len(expr) == 5:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.separatedb {' '.join(args)})"
    if head in ("addr_le", "addr_le_bool") and len(expr) == 3:
        env.used_memory = True
        env.used_uninterpreted.update(("addr_le", "addr_le_bool"))
        _, p = _infer_term(expr[1], env)
        _, q = _infer_term(expr[2], env)
        return f"(wp_addr_le_bool {p} {q})"
    if head in ("addr_lt", "addr_lt_bool") and len(expr) == 3:
        env.used_memory = True
        env.used_uninterpreted.update(("addr_lt", "addr_lt_bool"))
        _, p = _infer_term(expr[1], env)
        _, q = _infer_term(expr[2], env)
        return f"(wp_addr_lt_bool {p} {q})"
    if head == "select" and len(expr) == 3:
        val_sort, rocq_term = _infer_term(expr, env)
        if val_sort == "Bool":
            return rocq_term
        raise TranslationError(f"Boolean select on non-Bool array value sort: {val_sort}")
    if head not in env.var_names and head in env.user_defs:
        ret_sort, call_str = _translate_user_call(head, expr.items[1:], env)
        if ret_sort == "Bool":
            return call_str
        raise TranslationError(f"User symbol `{head}` has sort {ret_sort}, expected Bool")

    raise TranslationError(f"Unsupported bool-level SMT2 operator `{head}`")


def _translate_prop(expr: SExpr, env: _SortEnv) -> str:
    """Translate an SMT-LIB2 formula into a Rocq ``Prop`` preserving exact structure."""
    if isinstance(expr, SExprAtom):
        tok = expr.value
        if tok == "true":
            return "True"
        if tok == "false":
            return "False"
        if tok in env.var_names:
            if env.var_sorts[tok] == "Bool":
                return f"({env.var_names[tok]} = true)"
            if env.var_sorts[tok] == "Prop":
                return env.var_names[tok]
        if tok in env.user_defs:
            ret_sort, call_str = _translate_user_call(tok, (), env)
            if ret_sort == "Prop":
                return call_str
            if ret_sort == "Bool":
                return f"({call_str} = true)"
        raise TranslationError(f"Unsupported atomic Prop formula: {tok!r}")

    if len(expr) == 0:
        raise TranslationError("Empty S-expression formula")

    head = atom_str(expr[0])

    # Annotated formula (! body :pattern ...)
    if head == "!" and len(expr) >= 2:
        return _translate_prop(expr[1], env)

    # Quantifiers
    if head in ("forall", "exists") and len(expr) == 3 and isinstance(expr[1], SExprList):
        child_env = env.copy_scope()
        binders: list[str] = []
        for b in expr[1]:
            if not isinstance(b, SExprList) or len(b) != 2:
                raise TranslationError(f"Malformed quantifier binder: {b}")
            b_name = atom_str(b[0])
            sort_tag, rocq_ty = _parse_sort(b[1], child_env)
            r_name = child_env.bind(b_name, sort_tag)
            binders.append(f"({r_name} : {rocq_ty})")
        body = _translate_prop(expr[2], child_env)
        env.merge_flags_from(child_env)
        if head == "forall":
            return f"(forall {' '.join(binders)}, {body})"
        # Rocq `exists` takes nested single binders if multiple vars
        out = body
        for binder in reversed(binders):
            out = f"(exists {binder}, {out})"
        return out

    # Local let binding around Prop (evaluate RHS bindings in outer env before copying flags)
    if head == "let" and len(expr) == 3 and isinstance(expr[1], SExprList):
        evaluated: list[tuple[str, str, str]] = []
        for b in expr[1]:
            if not isinstance(b, SExprList) or len(b) != 2:
                raise TranslationError(f"Malformed let binding: {b}")
            b_name = atom_str(b[0])
            trial = env.fork_trial()
            try:
                b_sort, b_rocq = _infer_term(b[1], trial)
                env.commit_trial(trial)
            except TranslationError:
                b_rocq = _translate_prop(b[1], env)
                b_sort = "Prop"
            evaluated.append((b_name, b_sort, b_rocq))
        child_env = env.copy_scope()
        bindings: list[tuple[str, str]] = []
        for b_name, b_sort, b_rocq in evaluated:
            r_name = child_env.bind(b_name, b_sort)
            bindings.append((r_name, b_rocq))
        body = _translate_prop(expr[2], child_env)
        env.merge_flags_from(child_env)
        out = body
        for r_name, b_rocq in reversed(bindings):
            out = f"(let {r_name} := {b_rocq} in {out})"
        return out

    # Propositional connectives
    if head == "not" and len(expr) == 2:
        return f"(~ {_translate_prop(expr[1], env)})"
    if head == "=>" and len(expr) >= 3:
        parts = [_translate_prop(a, env) for a in expr.items[1:]]
        out = parts[-1]
        for prem in reversed(parts[:-1]):
            out = f"({prem} -> {out})"
        return out
    if head == "and" and len(expr) >= 2:
        parts = [_translate_prop(a, env) for a in expr.items[1:]]
        return f"({' /\\ '.join(parts)})"
    if head == "or" and len(expr) >= 2:
        parts = [_translate_prop(a, env) for a in expr.items[1:]]
        return f"({' \\/ '.join(parts)})"
    if head == "ite" and len(expr) == 4:
        c = _translate_prop(expr[1], env)
        t = _translate_prop(expr[2], env)
        e = _translate_prop(expr[3], env)
        return f"(({c} /\\ {t}) \\/ ((~ {c}) /\\ {e}))"

    # Equality and disequality
    if head in ("=", "<->") and len(expr) == 3:
        if head == "<->":
            p1 = _translate_prop(expr[1], env)
            p2 = _translate_prop(expr[2], env)
            return f"({p1} <-> {p2})"
        # Check if both sides are value terms vs Prop-only formulas (without polluting env on failure)
        trial = env.fork_trial()
        try:
            s1, t1 = _infer_term(expr[1], trial)
            s2, t2 = _infer_term(expr[2], trial)
            if s1 == "Real" and s2 == "Int":
                t2 = f"(IZR {t2})"
            elif s1 == "Int" and s2 == "Real":
                t1 = f"(IZR {t1})"
            env.commit_trial(trial)
            return f"({t1} = {t2})"
        except TranslationError:
            p1 = _translate_prop(expr[1], env)
            p2 = _translate_prop(expr[2], env)
            return f"({p1} <-> {p2})"

    if head == "distinct" and len(expr) >= 3:
        terms = [_infer_term(a, env)[1] for a in expr.items[1:]]
        pairs = [f"({terms[i]} <> {terms[j]})" for i in range(len(terms)) for j in range(i + 1, len(terms))]
        return f"({' /\\ '.join(pairs)})"

    # Numeric comparisons
    if head in ("<", "<=", ">", ">=") and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 == "Int" and s2 == "Int":
            return f"({t1} {head} {t2})%Z"
        if "Real" in (s1, s2):
            env.uses_reals_or_floats = True
            r1 = f"(IZR {t1})" if s1 == "Int" else t1
            r2 = f"(IZR {t2})" if s2 == "Int" else t2
            return f"({r1} {head} {r2})%R"
        raise TranslationError(f"Comparison `{head}` on unsupported sorts ({s1}, {s2})")

    # Cint predicates
    if head in _CINT_PREDICATES:
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"({_CINT_PREDICATES[head]} {' '.join(args)})"

    # Chunk predicates (is_sint32_chunk, is_uint8_chunk, ...)
    if head in _CHUNK_PREDICATES and len(expr) == 2:
        env.used_memory = True
        env.used_chunks.add(head)
        _, m = _infer_term(expr[1], env)
        return f"(wp_{head} {m})"

    # Cbits predicates
    if head == "bit_test" and len(expr) == 3:
        env.used_cbits = True
        _, x = _infer_term(expr[1], env)
        _, k = _infer_term(expr[2], env)
        return f"(Cbits.bit_test {x} {k})"

    # MemAddr / Memory predicates
    if head == "valid_rw" and len(expr) == 4:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.valid_rw {' '.join(args)})"
    if head == "valid_rd" and len(expr) == 4:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.valid_rd {' '.join(args)})"
    if head == "valid_obj" and len(expr) == 3:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.valid_obj {' '.join(args)})"
    if head == "invalid" and len(expr) == 4:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.invalid {' '.join(args)})"
    if head == "included" and len(expr) == 5:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.included {' '.join(args)})"
    if head == "separated" and len(expr) == 5:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.separated {' '.join(args)})"
    if head == "addr_le" and len(expr) == 3:
        env.used_memory = True
        env.used_uninterpreted.add("addr_le")
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(wp_addr_le {' '.join(args)})"
    if head == "addr_lt" and len(expr) == 3:
        env.used_memory = True
        env.used_uninterpreted.add("addr_lt")
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(wp_addr_lt {' '.join(args)})"
    if head in ("addr_le_bool", "addr_lt_bool") and len(expr) == 3:
        return f"({_translate_bool_expr(expr, env)} = true)"
    if head == "statically_allocated" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("static_malloc")
        _, b = _infer_term(expr[1], env)
        return f"(wp_statically_allocated wp_static_malloc {b})"
    if head == "linked" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("linked")
        _, m = _infer_term(expr[1], env)
        return f"(wp_linked {m})"
    if head == "sconst" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("sconst")
        _, m = _infer_term(expr[1], env)
        return f"(wp_sconst {m})"
    if head == "scinit" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("binit")
        _, m = _infer_term(expr[1], env)
        return f"(wp_scinit wp_binit {m})"
    if head == "framed" and len(expr) == 2:
        env.used_memory = True
        env.used_uninterpreted.add("region")
        _, m = _infer_term(expr[1], env)
        return f"(wp_framed wp_region {m})"
    if re.fullmatch(r"eqmem\d*", head) and len(expr) == 5:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(Memory.eqmem {' '.join(args)})"

    # Float predicates (Cfloat / Flocq)
    if head in ("fp.isFinite32", "is_finite_f32") and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        _, t1 = _infer_term(expr[1], env)
        return f"(Cfloat.is_finite_f32 {t1})"
    if head in ("fp.isFinite64", "is_finite_f64") and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        _, t1 = _infer_term(expr[1], env)
        return f"(Cfloat.is_finite_f64 {t1})"
    if head == "fp.isFinite" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Float32":
            return f"(Cfloat.is_finite_f32 {t1})"
        if s1 == "Float64":
            return f"(Cfloat.is_finite_f64 {t1})"
        raise TranslationError(f"fp.isFinite applied to non-float sort {s1}")
    if head == "is_NaN_f32" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 != "Float32":
            raise TranslationError(f"is_NaN_f32 applied to non-Float32 sort {s1}")
        return f"(Cfloat.is_NaN_f32 {t1})"
    if head == "is_NaN_f64" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 != "Float64":
            raise TranslationError(f"is_NaN_f64 applied to non-Float64 sort {s1}")
        return f"(Cfloat.is_NaN_f64 {t1})"
    if head == "fp.isNaN" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        if s1 == "Float32":
            return f"(Cfloat.is_NaN_f32 {t1})"
        if s1 == "Float64":
            return f"(Cfloat.is_NaN_f64 {t1})"
        raise TranslationError(f"fp.isNaN applied to non-float sort {s1}")
    if head in ("fp.lt", "fp.leq", "fp.gt", "fp.geq", "fp.eq") and len(expr) == 3:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 != s2 or s1 not in ("Float32", "Float64"):
            raise TranslationError(f"`{head}` applied to incompatible/non-float sorts ({s1}, {s2})")
        mod = "Cfloat.F32" if s1 == "Float32" else "Cfloat.F64"
        if head == "fp.lt":
            return f"({mod}.lt {t1} {t2})"
        if head == "fp.leq":
            return f"({mod}.le {t1} {t2})"
        if head == "fp.gt":
            return f"({mod}.lt {t2} {t1})"
        if head == "fp.geq":
            return f"({mod}.le {t2} {t1})"
        return f"({mod}.eq {t1} {t2})"

    # Boolean-valued select applied directly as Prop
    if head == "select" and len(expr) == 3:
        s, t = _infer_term(expr, env)
        if s == "Bool":
            return f"({t} = true)"

    # User-defined ACSL predicates/functions (P_*, L_*)
    if head not in env.var_names and head in env.user_defs:
        ret_sort, call_str = _translate_user_call(head, expr.items[1:], env)
        if ret_sort == "Prop":
            return call_str
        if ret_sort == "Bool":
            return f"({call_str} = true)"
        raise TranslationError(f"Non-boolean user symbol `{head}` ({ret_sort}) used in Prop position")

    raise TranslationError(f"Unsupported SMT2 Prop operator `{head}` in: {expr}")


_BUILTIN_SMT_SYMBOLS: frozenset[str] = frozenset(
    {
        "true",
        "false",
        "not",
        "and",
        "or",
        "=>",
        "=",
        "<->",
        "distinct",
        "ite",
        "<",
        "<=",
        ">",
        ">=",
        "+",
        "-",
        "*",
        "/",
        "div",
        "div1",
        "cdiv",
        "mod",
        "mod1",
        "cmod",
        "abs",
        "min",
        "max",
        "to_real",
        "to_bool",
        "select",
        "store",
        "mk_addr",
        "addrqtmk",
        "base",
        "offset",
        "shift",
        "null",
        "global",
        "region",
        "linked",
        "sconst",
        "scinit",
        "binit",
        "framed",
        "eqmem",
        "memcpy",
        "memcpy1",
        "valid_rw",
        "valid_rd",
        "valid_obj",
        "invalid",
        "included",
        "separated",
        "addr_le",
        "addr_lt",
        "addr_le_bool",
        "addr_lt_bool",
        "int_of_addr",
        "addr_of_int",
        "statically_allocated",
        "static_malloc",
        "table_of_base",
        "table_to_offset",
        "bit_test",
        "bit_testb",
        "fp",
        "fp.to_real",
        "fp.neg",
        "fp.isFinite",
        "fp.isFinite32",
        "fp.isFinite64",
        "fp.isNaN",
        "fp.lt",
        "fp.leq",
        "fp.gt",
        "fp.geq",
        "fp.eq",
        "of_f32",
        "of_f64",
        "to_f32",
        "to_f64",
        "is_finite_f32",
        "is_finite_f64",
        "is_NaN_f32",
        "is_NaN_f64",
        "Positive",
        "Negative",
        "NaN_Sign",
        "ty",
        "uni",
        "sort",
        "witness",
        "const",
        "map",
        "get",
        "set",
        "empty",
        "add",
        "union",
        "inter",
        "subset",
        "mem",
        "length",
        "nil",
        "cons",
        "hd",
        "tl",
        "nth",
        "power",
        "real_of_int",
        "from_int",
        "truncate",
        "round",
        "ceil",
        "floor",
        "sqrt",
        "exp",
        "two_power_abs",
        "max_uint8",
        "max_sint8",
        "max_uint16",
        "max_sint16",
        "max_uint32",
        "max_sint32",
        "max_uint64",
        "max_sint64",
        "max_uint128",
        "max_sint128",
    }
    | set(_CINT_PREDICATES)
    | set(_CINT_CONVERSIONS)
    | set(_CHUNK_PREDICATES)
    | set(_CBITS_FUNCS)
)

_WHY3_GLUE_RE = re.compile(
    r"^(?:t2tb\d*|tb2t\d*|Tuple\d+|infix_.*|prefix_.*|mixfix_.*|Match_.*|proj_.*|Q_.*|(?:memcpy|eqmem)\d+)$"
)
_PREAMBLE_COMMENT_RE = re.compile(r'^;+\s*"([^"]+)"\s*$')
_UNINTERP_ORDER: tuple[str, ...] = (
    "region",
    "linked",
    "sconst",
    "binit",
    "addr_le",
    "addr_lt",
    "addr_le_bool",
    "addr_lt_bool",
    "static_malloc",
    "int_of_addr",
    "addr_of_int",
    "div0",
    "mod0",
    "cdiv0",
    "cmod0",
)
_UNINTERP_ROCQ_TYPES: dict[str, str] = {
    "region": "Z -> Z",
    "linked": "MemAddr.malloc -> Prop",
    "sconst": "Map.map MemAddr.addr Z -> Prop",
    "binit": "Z -> Prop",
    "addr_le": "MemAddr.addr -> MemAddr.addr -> Prop",
    "addr_lt": "MemAddr.addr -> MemAddr.addr -> Prop",
    "addr_le_bool": "MemAddr.addr -> MemAddr.addr -> bool",
    "addr_lt_bool": "MemAddr.addr -> MemAddr.addr -> bool",
    "static_malloc": "Z -> Z",
    "int_of_addr": "MemAddr.addr -> Z",
    "addr_of_int": "Z -> MemAddr.addr",
    "div0": "Z -> Z",
    "mod0": "Z -> Z",
    "cdiv0": "Z -> Z",
    "cmod0": "Z -> Z",
}


def _is_builtin_or_why3_glue(name: str) -> bool:
    """Return True if ``name`` is a built-in SMT2/frama_c_wp symbol, Why3 glue, or Q_* axiom."""
    if name in _BUILTIN_SMT_SYMBOLS:
        return True
    if name.startswith("is_") and name.endswith("_chunk"):
        return True
    return bool(_WHY3_GLUE_RE.match(name))


def _strip_annot(expr: SExpr) -> SExpr:
    """Unwrap ``(! inner :named ... :pattern ...)`` wrappers."""
    cur = expr
    while is_list(cur, "!") and len(cur) >= 2:
        cur = cur[1]
    return cur


def _parse_preamble_commands(preamble_text: str) -> list[tuple[str | None, SExpr]]:
    """Parse top-level SMT2 commands before ``;; Goal "wp"``, preserving preceding ``;; "<name>"`` comments."""
    commands: list[tuple[str | None, SExpr]] = []
    n = len(preamble_text)
    i = 0
    depth = 0
    cmd_start = -1
    pending_comment: str | None = None

    while i < n:
        ch = preamble_text[i]
        if depth == 0 and ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            nl = preamble_text.find("\n", i)
            end = n if nl == -1 else nl
            if depth == 0:
                line = preamble_text[i:end].strip()
                m = _PREAMBLE_COMMENT_RE.match(line)
                if m:
                    pending_comment = m.group(1)
            i = end + 1
            continue
        if ch == '"':
            i += 1
            while i < n:
                if preamble_text[i] == '"':
                    if i + 1 < n and preamble_text[i + 1] == '"':
                        i += 2
                        continue
                    i += 1
                    break
                i += 1
            continue
        if ch == "|":
            end = preamble_text.find("|", i + 1)
            if end == -1:
                raise SExprError(f"Unterminated quoted symbol in preamble at offset {i}")
            i = end + 1
            continue
        if ch == "(":
            if depth == 0:
                cmd_start = i
            depth += 1
            i += 1
            continue
        if ch == ")":
            if depth <= 0:
                raise SExprError(f"Unmatched closing parenthesis in preamble at offset {i}")
            depth -= 1
            if depth == 0 and cmd_start >= 0:
                parsed = parse_sexprs(preamble_text[cmd_start : i + 1])
                if len(parsed) == 1:
                    commands.append((pending_comment, parsed[0]))
                pending_comment = None
                cmd_start = -1
            i += 1
            continue
        i += 1

    if depth != 0:
        raise SExprError(f"Unclosed parenthesis in SMT2 preamble: {depth} open list(s)")
    return commands


def _collect_free_symbols(expr: SExpr, candidate_syms: set[str], initial_bound: frozenset[str]) -> set[str]:
    """Iteratively collect all free symbols in ``expr`` belonging to ``candidate_syms``."""
    found: set[str] = set()
    stack: list[tuple[SExpr, frozenset[str]]] = [(expr, initial_bound)]
    while stack:
        cur, bound = stack.pop()
        if isinstance(cur, SExprAtom):
            if cur.value not in bound and cur.value in candidate_syms:
                found.add(cur.value)
            continue
        if len(cur) == 0:
            continue
        head_node = cur[0]
        if isinstance(head_node, SExprAtom):
            head = head_node.value
            if head == "!" and len(cur) >= 2:
                stack.append((cur[1], bound))
                continue
            if head in ("forall", "exists") and len(cur) == 3 and isinstance(cur[1], SExprList):
                new_names: list[str] = []
                for b in cur[1]:
                    if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                        new_names.append(b[0].value)
                stack.append((cur[2], bound | frozenset(new_names)))
                continue
            if head == "let" and len(cur) == 3 and isinstance(cur[1], SExprList):
                let_names: list[str] = []
                for b in cur[1]:
                    if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                        let_names.append(b[0].value)
                        stack.append((b[1], bound))
                stack.append((cur[2], bound | frozenset(let_names)))
                continue
            if head not in bound and head in candidate_syms:
                found.add(head)
            for arg in cur.items[1:]:
                stack.append((arg, bound))
        else:
            for item in cur.items:
                stack.append((item, bound))
    return found


def _scan_bool_required_in_expr(
    expr: SExpr,
    bool_syms: set[str],
    param_sorts_by_sym: dict[str, tuple[str, ...]],
    bound: frozenset[str],
    *,
    in_bool_ctx: bool,
    non_bool_user_syms: frozenset[str] = frozenset(),
) -> set[str]:
    """Iteratively find user ``Bool`` symbols required to return Rocq ``bool`` (not ``Prop``)."""
    required: set[str] = set()
    stack: list[tuple[SExpr, frozenset[str], bool]] = [(expr, bound, in_bool_ctx)]
    while stack:
        cur, bnd, bctx = stack.pop()
        if isinstance(cur, SExprAtom):
            if bctx and cur.value not in bnd and cur.value in bool_syms:
                required.add(cur.value)
            continue
        if len(cur) == 0:
            continue
        head_node = cur[0]
        if not isinstance(head_node, SExprAtom):
            for item in cur.items:
                stack.append((item, bnd, False))
            continue
        head = head_node.value
        if head == "!" and len(cur) >= 2:
            stack.append((cur[1], bnd, bctx))
            continue
        if head in ("forall", "exists") and len(cur) == 3 and isinstance(cur[1], SExprList):
            new_names = [
                b[0].value for b in cur[1] if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom)
            ]
            stack.append((cur[2], bnd | frozenset(new_names), False))
            continue
        if head == "let" and len(cur) == 3 and isinstance(cur[1], SExprList):
            let_names: list[str] = []
            for b in cur[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    let_names.append(b[0].value)
                    stack.append((b[1], bnd, bctx))
            stack.append((cur[2], bnd | frozenset(let_names), bctx))
            continue
        if head == "ite" and len(cur) == 4:
            is_term_ite = (
                bctx
                or _looks_like_value_term(cur[2], bnd, non_bool_user_syms)
                or _looks_like_value_term(cur[3], bnd, non_bool_user_syms)
            )
            stack.append((cur[1], bnd, is_term_ite))
            stack.append((cur[2], bnd, bctx))
            stack.append((cur[3], bnd, bctx))
            continue
        if head == "store" and len(cur) == 4:
            stack.append((cur[1], bnd, False))
            stack.append((cur[2], bnd, False))
            stack.append((cur[3], bnd, True))
            continue
        if head not in bnd and head in param_sorts_by_sym:
            if bctx and head in bool_syms:
                required.add(head)
            p_sorts = param_sorts_by_sym[head]
            for idx, arg in enumerate(cur.items[1:]):
                arg_bctx = idx < len(p_sorts) and p_sorts[idx] == "Bool"
                stack.append((arg, bnd, arg_bctx))
            continue
        if bctx and head in ("not", "and", "or", "=>", "distinct"):
            for arg in cur.items[1:]:
                stack.append((arg, bnd, True))
            continue
        if head == "=" and len(cur) == 3 and bctx:
            stack.append((cur[1], bnd, True))
            stack.append((cur[2], bnd, True))
            continue
        for arg in cur.items[1:]:
            stack.append((arg, bnd, False))
    return required


def _looks_like_value_term(
    expr: SExpr,
    bound: frozenset[str],
    non_bool_user_syms: frozenset[str] = frozenset(),
) -> bool:
    """Heuristic check for whether an ``ite`` branch is a non-Prop value term."""
    cur = _strip_annot(expr)
    if isinstance(cur, SExprAtom):
        if cur.value in non_bool_user_syms and cur.value not in bound:
            return True
        return cur.value not in ("true", "false") and (
            cur.value in bound or bool(re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", cur.value))
        )
    if len(cur) == 0 or not isinstance(cur[0], SExprAtom):
        return False
    h = cur[0].value
    if h not in bound and h in non_bool_user_syms:
        return True
    return (
        h
        in (
            "+",
            "-",
            "*",
            "/",
            "div",
            "div1",
            "cdiv",
            "mod",
            "mod1",
            "cmod",
            "abs",
            "min",
            "max",
            "shift",
            "mk_addr",
            "addrqtmk",
            "select",
            "store",
            "to_real",
            "to_bool",
        )
        or h in _CINT_CONVERSIONS
        or h in _CBITS_FUNCS
    )


def _tarjan_scc_topo(nodes: list[str], deps: dict[str, set[str]]) -> list[list[str]]:
    """Return strongly connected components of ``nodes`` in callee-before-caller topological order."""
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index_counter
        indices[v] = index_counter
        lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)

        for w in sorted(deps.get(v, set())):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])

        if lowlink[v] == indices[v]:
            scc: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.append(w)
                if w == v:
                    break
            sccs.append(sorted(scc))

    for n in sorted(nodes):
        if n not in indices:
            strongconnect(n)
    return sccs


def _sanitize_user_rocq_suffix(smt_name: str, used_names: set[str]) -> str:
    """Create a collision-free Rocq identifier suffix for a user ACSL preamble symbol."""
    raw = smt_name.strip("|")
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned:
        cleaned = "sym"
    candidate = cleaned
    idx = 1
    while f"wp_{candidate}" in used_names or f"H_{candidate}_def" in used_names:
        candidate = f"{cleaned}_{idx}"
        idx += 1
    used_names.add(f"wp_{candidate}")
    used_names.add(f"H_{candidate}_def")
    return candidate


def _collect_all_var_names(expr: SExpr) -> set[str]:
    """Collect all identifier atoms appearing anywhere in ``expr`` (free or bound)."""
    names: set[str] = set()
    stack: list[SExpr] = [expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, SExprAtom):
            names.add(cur.value)
        else:
            for item in cur.items:
                stack.append(item)
    return names


def _alpha_rename_sexpr(expr: SExpr, rename_map: dict[str, str]) -> SExpr:
    """Capture-avoidingly rename free variable atoms according to ``rename_map``."""
    if not rename_map:
        return expr
    if isinstance(expr, SExprAtom):
        mapped = rename_map.get(expr.value)
        if mapped is not None:
            return SExprAtom(mapped)
        return expr
    if len(expr) == 0:
        return expr
    head_node = expr[0]
    if isinstance(head_node, SExprAtom):
        head = head_node.value
        if head == "!" and len(expr) >= 2:
            return SExprList((expr[0], _alpha_rename_sexpr(expr[1], rename_map), *expr.items[2:]))
        if head in ("forall", "exists") and len(expr) == 3 and isinstance(expr[1], SExprList):
            shadowed: set[str] = set()
            for b in expr[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    shadowed.add(b[0].value)
            inner_map = {k: v for k, v in rename_map.items() if k not in shadowed}
            if not inner_map:
                return expr
            return SExprList((expr[0], expr[1], _alpha_rename_sexpr(expr[2], inner_map)))
        if head == "let" and len(expr) == 3 and isinstance(expr[1], SExprList):
            new_bindings: list[SExpr] = []
            shadowed = set()
            for b in expr[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    shadowed.add(b[0].value)
                    new_bindings.append(SExprList((b[0], _alpha_rename_sexpr(b[1], rename_map))))
                else:
                    new_bindings.append(b)
            inner_map = {k: v for k, v in rename_map.items() if k not in shadowed}
            return SExprList((expr[0], SExprList(tuple(new_bindings)), _alpha_rename_sexpr(expr[2], inner_map)))
        # Keep function-call heads untouched if they are not renamed; rename arguments.
        new_head = _alpha_rename_sexpr(head_node, rename_map) if head in rename_map else head_node
        return SExprList((new_head, *(_alpha_rename_sexpr(arg, rename_map) for arg in expr.items[1:])))
    return SExprList(tuple(_alpha_rename_sexpr(item, rename_map) for item in expr.items))


def _is_param_sort_guard(expr: SExpr, param_names: set[str]) -> bool:
    """Return True iff ``expr`` is a conjunction of ``is_*`` / ``is_*_chunk`` guards over ``param_names``."""
    cur = _strip_annot(expr)
    if not isinstance(cur, SExprList) or len(cur) < 2 or not isinstance(cur[0], SExprAtom):
        return False
    head = cur[0].value
    if head == "and":
        return all(_is_param_sort_guard(arg, param_names) for arg in cur.items[1:])
    if (head in _CINT_PREDICATES or head in _CHUNK_PREDICATES) and len(cur) == 2:
        arg = _strip_annot(cur[1])
        return isinstance(arg, SExprAtom) and arg.value in param_names
    return False


def _expr_has_quantifier(expr: SExpr) -> bool:
    """Return True if ``expr`` contains any ``forall`` or ``exists`` sub-expression."""
    stack: list[SExpr] = [expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, SExprList) and len(cur) > 0:
            if isinstance(cur[0], SExprAtom) and cur[0].value in ("forall", "exists"):
                return True
            stack.extend(cur.items)
    return False


def _match_strict_class2_def(
    sym: str,
    arg_sorts: list[SExpr],
    formula: SExpr,
) -> tuple[list[tuple[str, SExpr]], SExpr] | None:
    """Match Class-2+ definitional assertions for ``sym`` with outer ``let``, ``ite``, guards, and binder permutation.

    Handles:
    - ``(forall ((v1 S1)...) (= (sym ...) rhs))`` / ``(<-> (sym ...) rhs)`` (with arbitrary binder permutation)
    - Arbitrarily nested outer ``(let ((x1 e1)...) ...)`` wrappers (capture-avoidingly alpha-renamed and sunk into RHS;
      rejects fail-closed if a ``let`` shadows a ``forall`` parameter referenced on the LHS)
    - Outer ``(ite cond (= (sym ...) rhs1) (= (sym ...) rhs2))`` case-split definitions (e.g., Why3 ``L_cmp'def``)
    - Parameter-sort guards ``(=> (is_uint64 n) ...)`` (conjunctions of ``is_*`` / ``is_*_chunk`` over parameters only)
    - 0-ary ``(= sym rhs)``
    """
    inner = _strip_annot(formula)
    binder_map: dict[str, SExpr] = {}
    if len(arg_sorts) > 0:
        if not is_list(inner, "forall") or len(inner) != 3 or not isinstance(inner[1], SExprList):
            return None
        binders = list(inner[1])
        if len(binders) != len(arg_sorts):
            return None
        for binder in binders:
            if not isinstance(binder, SExprList) or len(binder) != 2 or not isinstance(binder[0], SExprAtom):
                return None
            p_name = binder[0].value
            if p_name in binder_map:
                return None
            binder_map[p_name] = binder[1]
        body_root = inner[2]
    else:
        if is_list(inner, "forall") and len(inner) == 3 and isinstance(inner[1], SExprList) and len(inner[1]) == 0:
            body_root = inner[2]
        else:
            body_root = inner

    avoid_names = _collect_all_var_names(formula) | set(binder_map) | {sym}
    fresh_counter = 0

    def _fresh_name(base: str) -> str:
        nonlocal fresh_counter
        while True:
            fresh_counter += 1
            cand = f"__let_{base}_{fresh_counter}"
            if cand not in avoid_names:
                avoid_names.add(cand)
                return cand

    def _match_lhs_app(lhs_node: SExpr) -> list[tuple[str, SExpr]] | None:
        lhs = _strip_annot(lhs_node)
        if len(arg_sorts) == 0:
            if is_atom(lhs, sym) or (is_list(lhs, sym) and len(lhs) == 1):
                return []
            return None
        if not is_list(lhs, sym) or len(lhs) != 1 + len(arg_sorts):
            return None
        ordered: list[tuple[str, SExpr]] = []
        seen: set[str] = set()
        for arg_node, expected_sort in zip(lhs.items[1:], arg_sorts, strict=True):
            arg_clean = _strip_annot(arg_node)
            if not isinstance(arg_clean, SExprAtom):
                return None
            p_name = arg_clean.value
            if p_name not in binder_map or p_name in seen:
                return None
            if binder_map[p_name] != expected_sort:
                return None
            seen.add(p_name)
            ordered.append((p_name, expected_sort))
        if len(seen) != len(binder_map):
            return None
        return ordered

    def _unwrap(node: SExpr, active_let_names: frozenset[str]) -> tuple[list[tuple[str, SExpr]], SExpr] | None:
        cur = _strip_annot(node)
        if not isinstance(cur, SExprList) or len(cur) == 0 or not isinstance(cur[0], SExprAtom):
            return None
        head = cur[0].value

        # Case 1: (= lhs rhs) or (<-> lhs rhs)
        if head in ("=", "<->") and len(cur) == 3:
            lhs_params = _match_lhs_app(cur[1])
            if lhs_params is not None:
                return (lhs_params, cur[2])
            # Also support symmetric orientation (= rhs (sym ...)) when LHS is not (sym ...)
            rhs_params = _match_lhs_app(cur[2])
            if rhs_params is not None:
                return (rhs_params, cur[1])
            return None

        # Case 2: Outer (let ((x1 e1) ...) body) -> alpha-rename collisions & sink into RHS
        if head == "let" and len(cur) == 3 and isinstance(cur[1], SExprList):
            rename_map: dict[str, str] = {}
            new_bindings: list[SExpr] = []
            new_let_names: set[str] = set(active_let_names)
            for b in cur[1]:
                if not isinstance(b, SExprList) or len(b) != 2 or not isinstance(b[0], SExprAtom):
                    return None
                v_name = b[0].value
                if v_name in binder_map or v_name in active_let_names or v_name == sym:
                    fresh = _fresh_name(v_name)
                    rename_map[v_name] = fresh
                    new_bindings.append(SExprList((SExprAtom(fresh), b[1])))
                    new_let_names.add(fresh)
                else:
                    avoid_names.add(v_name)
                    new_bindings.append(b)
                    new_let_names.add(v_name)
            renamed_body = _alpha_rename_sexpr(cur[2], rename_map) if rename_map else cur[2]
            inner_res = _unwrap(renamed_body, frozenset(new_let_names))
            if inner_res is None:
                return None
            ordered_params, inner_rhs = inner_res
            sunk = SExprList((SExprAtom("let"), SExprList(tuple(new_bindings)), inner_rhs))
            return (ordered_params, sunk)

        # Case 3: Outer (ite cond then_branch else_branch) where both branches define (sym ...)
        if head == "ite" and len(cur) == 4:
            res_t = _unwrap(cur[2], active_let_names)
            if res_t is None:
                return None
            res_e = _unwrap(cur[3], active_let_names)
            if res_e is None:
                return None
            if res_t[0] != res_e[0]:
                return None
            folded = SExprList((SExprAtom("ite"), cur[1], res_t[1], res_e[1]))
            return (res_t[0], folded)

        # Case 4: Parameter-sort guard (=> guard rest)
        if head == "=>" and len(cur) >= 3:
            guards = cur.items[1:-1]
            unshadowed_params = set(binder_map) - set(active_let_names)
            if all(_is_param_sort_guard(g, unshadowed_params) for g in guards):
                return _unwrap(cur.items[-1], active_let_names)
            return None

        return None

    return _unwrap(body_root, frozenset())


def _has_valid_def_head(sym: str, formula: SExpr) -> bool:
    """Validate that a Class 3 definitional assertion has head ``(= (<sym> ...) ...)`` or ``(<-> (<sym> ...) ...)``."""
    inner = _strip_annot(formula)
    if is_list(inner, "forall") and len(inner) == 3:
        inner = _strip_annot(inner[2])
    while is_list(inner, "let") and len(inner) == 3:
        inner = _strip_annot(inner[2])
    while is_list(inner, "=>") and len(inner) >= 3:
        inner = _strip_annot(inner.items[-1])
    if is_list(inner, "ite") and len(inner) == 4:
        return _has_valid_def_head(sym, inner[2]) and _has_valid_def_head(sym, inner[3])
    if not (is_list(inner, "=") or is_list(inner, "<->")) or len(inner) != 3:
        return False
    lhs = _strip_annot(inner[1])
    rhs = _strip_annot(inner[2])
    return is_atom(lhs, sym) or is_list(lhs, sym) or is_atom(rhs, sym) or is_list(rhs, sym)


def _format_arrow_type(param_types: list[str], ret_type: str) -> str:
    """Format a Rocq function/predicate type ``T1 -> T2 -> R``."""
    if not param_types:
        return ret_type
    return " -> ".join([*param_types, ret_type])


# ---------------------------------------------------------------------------
# V2 & V3 Helpers: Class 3a Fixpoint, Class 3b Shift-Scan, V3 Ground Tables
# ---------------------------------------------------------------------------


def _parse_int_literal(expr: SExpr) -> int | None:
    """Parse an SMT-LIB2 integer literal ``k`` or ``(- k)``."""
    cur = _strip_annot(expr)
    if isinstance(cur, SExprAtom) and re.fullmatch(r"[0-9]+", cur.value):
        return int(cur.value)
    if is_list(cur, "-") and len(cur) == 2:
        inner = _strip_annot(cur[1])
        if isinstance(inner, SExprAtom) and re.fullmatch(r"[0-9]+", inner.value):
            return -int(inner.value)
    return None


def _is_var_minus_one(expr: SExpr, var_name: str) -> bool:
    """Return True if ``expr`` is ``(- v 1)``, ``(+ v (- 1))``, or ``(+ (- 1) v)``."""
    cur = _strip_annot(expr)
    if is_list(cur, "-") and len(cur) == 3:
        return is_atom(_strip_annot(cur[1]), var_name) and _parse_int_literal(cur[2]) == 1
    if is_list(cur, "+") and len(cur) == 3:
        a1, a2 = _strip_annot(cur[1]), _strip_annot(cur[2])
        if is_atom(a1, var_name) and _parse_int_literal(a2) == -1:
            return True
        if is_atom(a2, var_name) and _parse_int_literal(a1) == -1:
            return True
    return False


def _is_var_plus_one(expr: SExpr, var_name: str) -> bool:
    """Return True if ``expr`` is ``(+ v 1)`` or ``(+ 1 v)``."""
    cur = _strip_annot(expr)
    if is_list(cur, "+") and len(cur) == 3:
        a1, a2 = _strip_annot(cur[1]), _strip_annot(cur[2])
        if is_atom(a1, var_name) and _parse_int_literal(a2) == 1:
            return True
        if is_atom(a2, var_name) and _parse_int_literal(a1) == 1:
            return True
    return False


def _match_uint_wrap_dec(expr: SExpr, var_name: str) -> str | None:
    """If ``expr`` is ``(to_uintW (- v 1))`` / ``(to_uintW (+ (- 1) v))``, return ``to_uintW``."""
    cur = _strip_annot(expr)
    if isinstance(cur, SExprList) and len(cur) == 2 and isinstance(cur[0], SExprAtom):
        head = cur[0].value
        if head in ("to_uint8", "to_uint16", "to_uint32", "to_uint64", "to_uint128"):
            if _is_var_minus_one(cur[1], var_name):
                return head
    return None


def _match_var_eq_const(expr: SExpr, var_name: str) -> int | None:
    """If ``expr`` is ``(= v k)`` or ``(= k v)`` for integer literal ``k``, return ``k``."""
    cur = _strip_annot(expr)
    if is_list(cur, "=") and len(cur) == 3:
        a1, a2 = _strip_annot(cur[1]), _strip_annot(cur[2])
        if is_atom(a1, var_name):
            return _parse_int_literal(a2)
        if is_atom(a2, var_name):
            return _parse_int_literal(a1)
    return None


def _match_var_le_const(expr: SExpr, var_name: str) -> tuple[int, bool] | None:
    """Match countdown guard on ``var_name``.

    Returns ``(k_eff, is_base_when_true)`` where base case triggers iff ``var_name <= k_eff``.
    """
    cur = _strip_annot(expr)
    if not isinstance(cur, SExprList) or len(cur) != 3 or not isinstance(cur[0], SExprAtom):
        return None
    op = cur[0].value
    a1, a2 = _strip_annot(cur[1]), _strip_annot(cur[2])
    if op == "<=":
        if is_atom(a1, var_name):
            k = _parse_int_literal(a2)
            if k is not None:
                return (k, True)
        if is_atom(a2, var_name):
            k = _parse_int_literal(a1)
            if k is not None:
                # k <= v  <=>  base when v <= k - 1 (flipped!)
                return (k - 1, False)
    elif op == "<":
        if is_atom(a1, var_name):
            k = _parse_int_literal(a2)
            if k is not None:
                return (k - 1, True)
        if is_atom(a2, var_name):
            k = _parse_int_literal(a1)
            if k is not None:
                # k < v  <=>  base when v <= k (flipped!)
                return (k, False)
    elif op == ">=":
        if is_atom(a1, var_name):
            k = _parse_int_literal(a2)
            if k is not None:
                return (k - 1, False)
        if is_atom(a2, var_name):
            k = _parse_int_literal(a1)
            if k is not None:
                return (k, True)
    elif op == ">":
        if is_atom(a1, var_name):
            k = _parse_int_literal(a2)
            if k is not None:
                return (k, False)
        if is_atom(a2, var_name):
            k = _parse_int_literal(a1)
            if k is not None:
                return (k - 1, True)
    return None


def _collect_self_calls(expr: SExpr, sym: str, bound: frozenset[str]) -> list[SExprList]:
    """Collect all unshadowed applications ``(sym ...)`` inside ``expr``."""
    calls: list[SExprList] = []
    stack: list[tuple[SExpr, frozenset[str]]] = [(expr, bound)]
    while stack:
        cur, bnd = stack.pop()
        if isinstance(cur, SExprAtom) or len(cur) == 0:
            continue
        head_node = cur[0]
        if isinstance(head_node, SExprAtom):
            head = head_node.value
            if head == "!" and len(cur) >= 2:
                stack.append((cur[1], bnd))
                continue
            if head in ("forall", "exists") and len(cur) == 3 and isinstance(cur[1], SExprList):
                new_b = [b[0].value for b in cur[1] if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom)]
                stack.append((cur[2], bnd | frozenset(new_b)))
                continue
            if head == "let" and len(cur) == 3 and isinstance(cur[1], SExprList):
                let_b: list[str] = []
                for b in cur[1]:
                    if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                        let_b.append(b[0].value)
                        stack.append((b[1], bnd))
                stack.append((cur[2], bnd | frozenset(let_b)))
                continue
            if head == sym and head not in bnd:
                calls.append(cur)
            for arg in cur.items[1:]:
                stack.append((arg, bnd))
        else:
            for item in cur.items:
                stack.append((item, bnd))
    return calls


def _has_sym_free(expr: SExpr, sym: str, bound: frozenset[str] = frozenset()) -> bool:
    return sym in _collect_free_symbols(expr, {sym}, bound)


def _extract_combiner_and_rec_call(expr: SExpr, sym: str) -> tuple[str, SExprList] | None:
    """Match a recursive leaf of form ``(sym ...)``, ``(+ 1 (sym ...))``, or ``(to_u/sintW (+ 1 (sym ...)))``."""
    cur = _strip_annot(expr)
    if is_list(cur, sym):
        if any(_has_sym_free(a, sym) for a in cur.items[1:]):
            return None
        return ("id", cur)
    if is_list(cur, "+") and len(cur) == 3:
        a1, a2 = _strip_annot(cur[1]), _strip_annot(cur[2])
        if _parse_int_literal(a1) == 1 and is_list(a2, sym):
            if not any(_has_sym_free(a, sym) for a in a2.items[1:]):
                return ("add1_Z", a2)
        if _parse_int_literal(a2) == 1 and is_list(a1, sym):
            if not any(_has_sym_free(a, sym) for a in a1.items[1:]):
                return ("add1_Z", a1)
    if isinstance(cur, SExprList) and len(cur) == 2 and isinstance(cur[0], SExprAtom):
        wrap = cur[0].value
        if wrap in ("to_uint8", "to_uint16", "to_uint32", "to_uint64", "to_uint128", "to_sint8", "to_sint16", "to_sint32", "to_sint64", "to_sint128"):
            inner_res = _extract_combiner_and_rec_call(cur[1], sym)
            if inner_res is not None and inner_res[0] == "add1_Z":
                return (f"add1_{wrap}", inner_res[1])
    return None


def _combiner_rocq_lambda_and_orb(comb_kind: str, ret_tag: str) -> tuple[str, str, str] | None:
    """Return ``(comb_fun_rocq, orb_fun_rocq, orb_proof_rocq)`` for a Class-3b combiner."""
    if comb_kind == "id":
        default_by_sort = {
            "Int": "0%Z",
            "addr": "MemAddr.null",
            "Bool": "false",
            "Real": "0%R",
        }
        d_val = default_by_sort.get(ret_tag)
        if d_val is None:
            return None
        return ("(fun __r => __r)", f"(fun _ => {d_val})", "intro __z; reflexivity.")
    if ret_tag != "Int":
        return None
    if comb_kind == "add1_Z":
        return ("(fun __r => (1%Z + __r)%Z)", "(fun __z => (- __z)%Z)", "intro __z; lia.")
    if comb_kind.startswith("add1_to_uint"):
        bits = comb_kind[len("add1_to_uint") :]
        fn = f"Cint.to_uint{bits}"
        return (
            f"(fun __r => ({fn} (1%Z + __r)%Z))",
            f"(fun __z => ({fn} (- __z)%Z))",
            f"intro __z; unfold {fn}, CintHelpers.to_uint_w, CintHelpers.max_uint_w; "
            "rewrite Z.add_mod_idemp_r by lia; f_equal; lia.",
        )
    if comb_kind.startswith("add1_to_sint"):
        bits = comb_kind[len("add1_to_sint") :]
        fn = f"Cint.to_sint{bits}"
        return (
            f"(fun __r => ({fn} (1%Z + __r)%Z))",
            f"(fun __z => ({fn} (- __z)%Z))",
            f"intro __z; unfold {fn}, CintHelpers.to_sint_w, CintHelpers.max_uint_w, CintHelpers.max_sint_w; "
            "replace (1%Z + (((- (__z + 1%Z)) + 2 ^ (" + bits + " - 1)) mod 2 ^ " + bits + " - 2 ^ (" + bits + " - 1)) + 2 ^ (" + bits + " - 1))%Z "
            "with ((((- (__z + 1%Z)) + 2 ^ (" + bits + " - 1)) mod 2 ^ " + bits + ") + 1%Z)%Z by lia; "
            "rewrite Z.add_mod_idemp_l by lia; f_equal; f_equal; lia.",
        )
    return None


def _try_translate_class3a_fixpoint(
    sym: str,
    rocq_name: str,
    c_params: list[tuple[str, SExpr]],
    ret_sort_expr: SExpr,
    c_rhs: SExpr,
    env: _SortEnv,
    bool_required: set[str],
) -> tuple[list[str], list[str], _UserDefInfo, _SortEnv] | None:
    """Attempt Class-3a constructive ``Fixpoint`` + proved unfolding lemma translation.

    Supports:
    1. Wrapped unsigned countdown (e.g. ``L_strnlen``):
       ``(ite (or (= cnt 0) stop_extra) base (wrap (+ 1 (sym ... (to_uintW (+ (- 1) cnt))))))``
       (or ``(ite (= cnt 0) base ...)``). Always terminates for every ``cnt : Z``.
    2. Bounded integer countdown (``<= n k``, ``< n k``, ``>= n k``, ``> n k``):
       ``(ite (<= n k) base step)`` / ``(ite (or (<= n k) stop_extra) base step)``
       where every recursive call passes ``n - 1``. Always terminates for every ``n : Z``.

    Returns ``(def_lines, helper_lemma_lines, user_def_info, def_env)`` or ``None``.
    """
    rhs = _strip_annot(c_rhs)
    if not is_list(rhs, "ite") or len(rhs) != 4:
        return None
    cond = _strip_annot(rhs[1])
    then_e = _strip_annot(rhs[2])
    else_e = _strip_annot(rhs[3])

    # Parse parameter sorts in a trial env
    def_env = _SortEnv(user_defs=dict(env.user_defs))
    try:
        ret_tag, ret_rocq_ty = _parse_sort(ret_sort_expr, def_env)
    except TranslationError:
        return None
    if ret_tag == "Bool" and sym not in bool_required:
        return None  # Fixpoints are value-returning terms/bools

    param_names: list[str] = []
    param_tags: list[str] = []
    param_rocq_tys: list[str] = []
    param_rocq_names: list[str] = []
    for p_name, p_sort in c_params:
        try:
            p_tag, p_rocq_ty = _parse_sort(p_sort, def_env)
        except TranslationError:
            return None
        r_p = def_env.bind(p_name, p_tag)
        param_names.append(p_name)
        param_tags.append(p_tag)
        param_rocq_tys.append(p_rocq_ty)
        param_rocq_names.append(r_p)

    # -----------------------------------------------------------------------
    # Variant 1: Wrapped unsigned countdown (L_strnlen pattern)
    # -----------------------------------------------------------------------
    if not _has_sym_free(then_e, sym) and _has_sym_free(else_e, sym):
        comb_match = _extract_combiner_and_rec_call(else_e, sym)
        if comb_match is not None:
            comb_kind, rec_call = comb_match
            if len(rec_call) == 1 + len(c_params):
                # Look for (= cnt 0) either directly or as a disjunct of (or (= cnt 0) stop_extra)
                cond_disjuncts: list[SExpr] = list(cond.items[1:]) if is_list(cond, "or") and len(cond) >= 3 else [cond]
                for cnt_idx, (p_name, p_tag) in enumerate(zip(param_names, param_tags, strict=True)):
                    if p_tag != "Int":
                        continue
                    wrap_dec = _match_uint_wrap_dec(rec_call[1 + cnt_idx], p_name)
                    if wrap_dec is None:
                        continue
                    # Ensure (= cnt 0) is among cond_disjuncts
                    eq0_indices = [i for i, d in enumerate(cond_disjuncts) if _match_var_eq_const(d, p_name) == 0]
                    if len(eq0_indices) != 1:
                        continue
                    extra_disjuncts = [d for i, d in enumerate(cond_disjuncts) if i != eq0_indices[0]]
                    if any(_has_sym_free(d, sym) or _has_sym_free(d, p_name) for d in extra_disjuncts):
                        continue
                    if _has_sym_free(then_e, p_name):
                        continue
                    # Other rec args must not reference cnt or sym
                    other_rec_args = [rec_call[1 + i] for i in range(len(c_params)) if i != cnt_idx]
                    if any(_has_sym_free(a, sym) or _has_sym_free(a, p_name) for a in other_rec_args):
                        continue

                    # Translate all pieces in def_env
                    trial_env = def_env.fork_trial()
                    try:
                        stop_extra_rocq = ""
                        if extra_disjuncts:
                            stop_parts = [_translate_bool_expr(d, trial_env) for d in extra_disjuncts]
                            stop_extra_rocq = " || ".join(stop_parts)
                        if ret_tag == "Bool":
                            base_rocq = _translate_bool_expr(then_e, trial_env)
                        else:
                            b_tag, base_rocq = _infer_term(then_e, trial_env)
                            if b_tag != ret_tag:
                                continue
                        rec_other_rocq = []
                        for i, a_expr in enumerate(rec_call.items[1:]):
                            if i == cnt_idx:
                                continue
                            if param_tags[i] == "Bool":
                                rec_other_rocq.append(_translate_bool_expr(a_expr, trial_env))
                            else:
                                a_tag, a_r = _infer_term(a_expr, trial_env)
                                if a_tag != param_tags[i]:
                                    raise TranslationError("sort mismatch")
                                rec_other_rocq.append(a_r)
                        _, cnt_dec_rocq = _infer_term(rec_call[1 + cnt_idx], trial_env)
                        cond_full_rocq = _translate_bool_expr(cond, trial_env)
                    except TranslationError:
                        continue

                    def_env.commit_trial(trial_env)
                    extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
                    extra_oracles = tuple(sorted(def_env.used_oracles))
                    extra_recs = tuple(sorted(def_env.used_user_recs))
                    extra_binders = (
                        [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
                        + [f"({o} : Z -> Z)" for o in extra_oracles]
                        + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
                    )
                    extra_args = (
                        [f"wp_{u}" for u in extra_uninterp]
                        + list(extra_oracles)
                        + [env.user_defs[r].rocq_name for r in extra_recs]
                    )

                    aux_name = f"{rocq_name}_aux"
                    unfold_name = f"{rocq_name}_unfold"
                    other_binders = [
                        f"({param_rocq_names[i]} : {param_rocq_tys[i]})" for i in range(len(c_params)) if i != cnt_idx
                    ]
                    all_param_binders = [
                        f"({param_rocq_names[i]} : {param_rocq_tys[i]})" for i in range(len(c_params))
                    ]
                    aux_call = " ".join([aux_name, *extra_args, "__fuel'", *rec_other_rocq])

                    def _apply_comb(inner_call: str) -> str:
                        if comb_kind == "id":
                            return f"({inner_call})"
                        if comb_kind == "add1_Z":
                            return f"(1%Z + ({inner_call}))%Z"
                        if comb_kind.startswith("add1_to_"):
                            c_fn = comb_kind[len("add1_") :]
                            return f"(Cint.{c_fn} (1%Z + ({inner_call}))%Z)"
                        raise TranslationError(f"Unsupported Class-3a combiner {comb_kind}")

                    aux_step = _apply_comb(aux_call)
                    if stop_extra_rocq:
                        aux_s_branch = f"if ({stop_extra_rocq})%bool then {base_rocq} else {aux_step}"
                    else:
                        aux_s_branch = aux_step

                    aux_binder_str = " ".join([*extra_binders, "(__fuel : nat)", *other_binders])
                    def_binder_str = " ".join([*extra_binders, *all_param_binders])
                    wrapper_aux_call = " ".join([aux_name, *extra_args, f"(Z.to_nat {cnt_dec_rocq})", *rec_other_rocq])
                    wrapper_step = _apply_comb(wrapper_aux_call)

                    def_lines = [
                        f"Fixpoint {aux_name} {aux_binder_str} {{struct __fuel}} : {ret_rocq_ty} :=",
                        "  match __fuel with",
                        f"  | O => {base_rocq}",
                        f"  | S __fuel' => {aux_s_branch}",
                        "  end.",
                        f"Definition {rocq_name} {def_binder_str} : {ret_rocq_ty} :=",
                        f"  if ({cond_full_rocq})%bool then {base_rocq} else {wrapper_step}.",
                    ]

                    # Proved unfolding lemma (0 axioms, Closed under the global context)
                    bits = wrap_dec[len("to_uint") :]
                    full_call = " ".join([rocq_name, *extra_args, *param_rocq_names])
                    rec_full_args = [
                        (cnt_dec_rocq if i == cnt_idx else rec_other_rocq[i if i < cnt_idx else i - 1])
                        for i in range(len(c_params))
                    ]
                    rec_full_call = " ".join([rocq_name, *extra_args, *rec_full_args])
                    rhs_unfold = f"if ({cond_full_rocq})%bool then {base_rocq} else {_apply_comb(rec_full_call)}"

                    # Build clean 0-axiom proof for unfold lemma
                    rec_cprime_args = [
                        ("__c'" if i == cnt_idx else rec_other_rocq[i if i < cnt_idx else i - 1])
                        for i in range(len(c_params))
                    ]
                    rec_cprime_call = " ".join([rocq_name, *extra_args, *rec_cprime_args])
                    aux_cprime_call = " ".join([aux_name, *extra_args, "(Z.to_nat __c')", *rec_other_rocq])
                    stop_sub_step = (
                        "destruct (Z.eqb __c' 0%Z) eqn:__Hz0; [apply Z.eqb_eq in __Hz0; rewrite __Hz0; reflexivity | apply Z.eqb_neq in __Hz0].\n"
                        "      replace (Z.to_nat __c') with (S (Z.to_nat (__c' - 1%Z))) by lia.\n"
                        f"      cbn [{aux_name} orb].\n"
                        f"      replace (Cint.to_uint{bits} (- 1%Z + __c')%Z) with (__c' - 1%Z)%Z by (rewrite Cint.id_uint{bits} by (unfold Cint.is_uint{bits}, Cint.max_uint{bits}; lia); lia).\n"
                        "      reflexivity."
                    )
                    # Note: if cond_disjuncts had (= cnt 0) second in (or extra (= cnt 0)), handle general bool destruct!
                    lemma_lines = [
                        "",
                        f"Lemma {unfold_name} : forall {def_binder_str},",
                        f"  {full_call} = {rhs_unfold}.",
                        "Proof.",
                        f"  intros {' '.join([*(f'wp_{u}' for u in extra_uninterp), *extra_oracles, *(env.user_defs[r].rocq_name for r in extra_recs), *param_rocq_names])}.",
                        f"  unfold {rocq_name} at 1.",
                        f"  destruct ({cond_full_rocq})%bool eqn:__Hcond; [reflexivity |].",
                        f"  set (__c' := {cnt_dec_rocq}).",
                        f"  assert (__Heq : ({aux_cprime_call}) = ({rec_cprime_call})).",
                        f"  {{ unfold {rocq_name}.",
                        f"    assert (__Hc' : Cint.is_uint{bits} __c') by (unfold __c'; apply Cint.is_to_uint{bits}).",
                        f"    unfold Cint.is_uint{bits}, Cint.max_uint{bits} in __Hc'.",
                        f"    {stop_sub_step} }}",
                        "  rewrite __Heq. reflexivity.",
                        "Qed.",
                    ]
                    info = _UserDefInfo(
                        smt_name=sym,
                        rocq_name=rocq_name,
                        param_sorts=tuple(param_tags),
                        ret_sort=ret_tag,
                        kind="fixpoint",
                        extra_uninterp=extra_uninterp,
                        extra_oracles=extra_oracles,
                        extra_recs=extra_recs,
                        unfold_lemma_name=unfold_name,
                    )
                    return (def_lines, lemma_lines, info, def_env)

    # -----------------------------------------------------------------------
    # Variant 2: Direct bounded integer countdown (<= n k / < n k / >= / >)
    # -----------------------------------------------------------------------
    cond_disjuncts = list(cond.items[1:]) if is_list(cond, "or") and len(cond) >= 3 else [cond]
    for n_idx, (p_name, p_tag) in enumerate(zip(param_names, param_tags, strict=True)):
        if p_tag != "Int":
            continue
        le_match: tuple[int, bool] | None = None
        le_disj_idx: int = -1
        for di, d in enumerate(cond_disjuncts):
            m = _match_var_le_const(d, p_name)
            if m is not None:
                le_match = m
                le_disj_idx = di
                break
        if le_match is None:
            continue
        k_eff, is_base_when_true = le_match
        if not is_base_when_true and len(cond_disjuncts) > 1:
            continue  # only simple flipped guard (ite (> n k) step base)
        base_branch = then_e if is_base_when_true else else_e
        step_branch = else_e if is_base_when_true else then_e
        if _has_sym_free(base_branch, sym):
            continue
        extra_disjuncts = [d for i, d in enumerate(cond_disjuncts) if i != le_disj_idx]
        if any(_has_sym_free(d, sym) for d in extra_disjuncts):
            continue
        rec_calls = _collect_self_calls(step_branch, sym, frozenset())
        if not rec_calls:
            continue
        # Verify EVERY recursive call decreases p_name by exactly 1 and has no nested sym call in args
        valid_calls = True
        for rc in rec_calls:
            if len(rc) != 1 + len(c_params):
                valid_calls = False
                break
            if any(_has_sym_free(a, sym) for a in rc.items[1:]):
                valid_calls = False
                break
            if not _is_var_minus_one(rc[1 + n_idx], p_name):
                valid_calls = False
                break
        if not valid_calls:
            continue

        # Translate step_branch with sym mapped to auxiliary call (aux_name fuel' ...)
        aux_name = f"{rocq_name}_aux"
        unfold_name = f"{rocq_name}_unfold"
        trial_env = def_env.fork_trial()
        # Temporarily register sym as an inlined-like local placeholder pointing to (aux_name __fuel')
        # We do a clean two-step: first translate without sym-recursion by replacing sym calls
        try:
            cond_full_rocq = _translate_bool_expr(cond, trial_env)
            stop_extra_rocq = ""
            if extra_disjuncts:
                stop_extra_rocq = " || ".join(_translate_bool_expr(d, trial_env) for d in extra_disjuncts)
            if ret_tag == "Bool":
                base_rocq = _translate_bool_expr(base_branch, trial_env)
            else:
                b_tag, base_rocq = _infer_term(base_branch, trial_env)
                if b_tag != ret_tag:
                    continue
            # Register temporary self-def to translate step_branch for BOTH aux and unfold
            aux_placeholder = f"__AUX_CALL__{rocq_name}__"
            trial_env.user_defs = dict(trial_env.user_defs)
            trial_env.user_defs[sym] = _UserDefInfo(
                smt_name=sym,
                rocq_name=aux_placeholder,
                param_sorts=tuple(param_tags),
                ret_sort=ret_tag,
                kind="inlined",
            )
            if ret_tag == "Bool":
                step_placeholder_rocq = _translate_bool_expr(step_branch, trial_env)
            else:
                s_tag, step_placeholder_rocq = _infer_term(step_branch, trial_env)
                if s_tag != ret_tag:
                    continue
        except TranslationError:
            continue

        def_env.commit_trial(trial_env)
        extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
        extra_oracles = tuple(sorted(def_env.used_oracles))
        extra_recs = tuple(sorted(def_env.used_user_recs))
        extra_binders = (
            [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
            + [f"({o} : Z -> Z)" for o in extra_oracles]
            + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
        )
        extra_args = (
            [f"wp_{u}" for u in extra_uninterp]
            + list(extra_oracles)
            + [env.user_defs[r].rocq_name for r in extra_recs]
        )
        all_param_binders = [f"({param_rocq_names[i]} : {param_rocq_tys[i]})" for i in range(len(c_params))]
        r_n = param_rocq_names[n_idx]
        aux_prefix = " ".join([aux_name, *extra_args, "__fuel'"])
        real_prefix = " ".join([rocq_name, *extra_args])

        step_aux_rocq = step_placeholder_rocq.replace(aux_placeholder, aux_prefix)
        step_unfold_rocq = step_placeholder_rocq.replace(aux_placeholder, real_prefix)
        aux_s_branch = (
            f"if ({stop_extra_rocq})%bool then {base_rocq} else {step_aux_rocq}"
            if stop_extra_rocq
            else step_aux_rocq
        )

        aux_binder_str = " ".join([*extra_binders, "(__fuel : nat)", *all_param_binders])
        def_binder_str = " ".join([*extra_binders, *all_param_binders])
        fuel_expr = f"(Z.to_nat ({r_n} - ({k_eff})%Z)%Z)"

        def_lines = [
            f"Fixpoint {aux_name} {aux_binder_str} {{struct __fuel}} : {ret_rocq_ty} :=",
            "  match __fuel with",
            f"  | O => {base_rocq}",
            f"  | S __fuel' => {aux_s_branch}",
            "  end.",
            f"Definition {rocq_name} {def_binder_str} : {ret_rocq_ty} :=",
            f"  {aux_name} {' '.join([*extra_args, fuel_expr, *param_rocq_names])}.",
        ]

        full_call = " ".join([rocq_name, *extra_args, *param_rocq_names])
        if is_base_when_true:
            rhs_unfold = f"if ({cond_full_rocq})%bool then {base_rocq} else {step_unfold_rocq}"
        else:
            rhs_unfold = f"if ({cond_full_rocq})%bool then {step_unfold_rocq} else {base_rocq}"

        # Unfolding lemma proved cleanly via Z.leb_spec + lia (0 axioms)
        intro_names = " ".join(
            [*(f"wp_{u}" for u in extra_uninterp), *extra_oracles, *(env.user_defs[r].rocq_name for r in extra_recs), *param_rocq_names]
        )
        lemma_lines = [
            "",
            f"Lemma {unfold_name} : forall {def_binder_str},",
            f"  {full_call} = {rhs_unfold}.",
            "Proof.",
            f"  intros {intro_names}.",
            f"  unfold {rocq_name}.",
            f"  destruct (Z.leb_spec {r_n} ({k_eff})%Z) as [__Hle | __Hgt].",
            f"  - replace {fuel_expr} with O by lia.",
            f"    cbn [{aux_name}].",
            "    repeat match goal with",
            "    | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b); try lia",
            "    | |- context[Z.ltb ?a ?b] => destruct (Z.ltb_spec a b); try lia",
            "    end; cbn [orb]; try reflexivity.",
            f"  - replace {fuel_expr} with (S (Z.to_nat (({r_n} - 1%Z) - ({k_eff})%Z)%Z)) by lia.",
            f"    cbn [{aux_name}].",
            "    repeat match goal with",
            "    | |- context[Z.leb ?a ?b] => destruct (Z.leb_spec a b); try lia",
            "    | |- context[Z.ltb ?a ?b] => destruct (Z.ltb_spec a b); try lia",
            "    end; cbn [orb].",
            f"    repeat match goal with | |- context[Z.to_nat ?e] => progress (replace (Z.to_nat e) with (Z.to_nat (({r_n} - 1%Z) - ({k_eff})%Z)%Z) by (f_equal; lia)) end.",
            "    try reflexivity.",
            "Qed.",
        ]
        info = _UserDefInfo(
            smt_name=sym,
            rocq_name=rocq_name,
            param_sorts=tuple(param_tags),
            ret_sort=ret_tag,
            kind="fixpoint",
            extra_uninterp=extra_uninterp,
            extra_oracles=extra_oracles,
            extra_recs=extra_recs,
            unfold_lemma_name=unfold_name,
        )
        return (def_lines, lemma_lines, info, def_env)

    return None


@dataclass(frozen=True)
class _ShiftScanBranch:
    """One leaf in an unwrapped Class-3b ``ite`` decision tree."""

    guards: tuple[tuple[SExpr, bool], ...]  # (cond_expr, must_be_true)
    leaf_expr: SExpr
    is_rec: bool
    comb_kind: str = ""
    rec_call: SExprList | None = None


def _decompose_shift_scan_tree(
    expr: SExpr,
    sym: str,
    outer_lets: list[tuple[str, SExpr]],
) -> tuple[list[tuple[str, SExpr]], list[_ShiftScanBranch]] | None:
    """Unwrap outer ``let`` bindings and an ``ite`` tree into guarded base/recursive leaves."""
    cur = _strip_annot(expr)
    lets = list(outer_lets)
    while is_list(cur, "let") and len(cur) == 3 and isinstance(cur[1], SExprList):
        for b in cur[1]:
            if not isinstance(b, SExprList) or len(b) != 2 or not isinstance(b[0], SExprAtom):
                return None
            if _has_sym_free(b[1], sym):
                return None
            lets.append((b[0].value, b[1]))
        cur = _strip_annot(cur[2])

    branches: list[_ShiftScanBranch] = []

    def _walk(node: SExpr, guards: tuple[tuple[SExpr, bool], ...]) -> bool:
        c = _strip_annot(node)
        if is_list(c, "ite") and len(c) == 4:
            if _has_sym_free(c[1], sym):
                return False
            return _walk(c[2], (*guards, (c[1], True))) and _walk(c[3], (*guards, (c[1], False)))
        if not _has_sym_free(c, sym):
            branches.append(_ShiftScanBranch(guards=guards, leaf_expr=c, is_rec=False))
            return True
        comb_res = _extract_combiner_and_rec_call(c, sym)
        if comb_res is None:
            return False
        branches.append(
            _ShiftScanBranch(
                guards=guards,
                leaf_expr=c,
                is_rec=True,
                comb_kind=comb_res[0],
                rec_call=comb_res[1],
            )
        )
        return True

    if not _walk(cur, ()):
        return None
    rec_branches = [b for b in branches if b.is_rec]
    base_branches = [b for b in branches if not b.is_rec]
    if len(rec_branches) != 1 or len(base_branches) < 1:
        return None
    return (lets, branches)


def _try_translate_class3b_shift_scan(
    sym: str,
    rocq_name: str,
    hyp_name: str,
    witness_name: str,
    c_params: list[tuple[str, SExpr]],
    ret_sort_expr: SExpr,
    c_rhs: SExpr,
    env: _SortEnv,
    bool_required: set[str],
) -> tuple[str, tuple[str, str, str], list[str], _UserDefInfo, _SortEnv] | None:
    """Attempt Class-3b verified-consistent shift-scan translation (Locked Decision V-Rec-A).

    Matches recurrences whose single recursive call strictly advances at least one ``addr``
    parameter via ``(shift p 1)`` or ``Int`` parameter via ``p - 1`` / ``p + 1``, with
    combiner in ``{id, +1, to_uintW(1 + _), to_sintW(1 + _)}``.

    Returns ``(rec_binder, rec_hyp_tuple, witness_lemma_lines, user_def_info, def_env)`` or ``None``.
    """
    decomp = _decompose_shift_scan_tree(c_rhs, sym, [])
    if decomp is None:
        return None
    outer_lets, branches = decomp
    rec_branch = next(b for b in branches if b.is_rec)
    base_branches = [b for b in branches if not b.is_rec]
    assert rec_branch.rec_call is not None
    rec_call = rec_branch.rec_call
    if len(rec_call) != 1 + len(c_params):
        return None

    # Check outer_lets don't shadow c_params and rec_call args don't mention outer_lets
    param_names = [p for p, _ in c_params]
    let_names = {ln for ln, _ in outer_lets}
    if let_names & set(param_names):
        return None
    if any(_collect_free_symbols(a, let_names, frozenset()) for a in rec_call.items[1:]):
        return None

    def_env = _SortEnv(user_defs=dict(env.user_defs))
    try:
        ret_tag, ret_rocq_ty = _parse_sort(ret_sort_expr, def_env)
    except TranslationError:
        return None
    if ret_tag == "Bool" and sym not in bool_required:
        return None

    comb_info = _combiner_rocq_lambda_and_orb(rec_branch.comb_kind, ret_tag)
    if comb_info is None:
        return None
    comb_rocq, orb_rocq, orb_proof_rocq = comb_info

    param_tags: list[str] = []
    param_rocq_tys: list[str] = []
    param_rocq_names: list[str] = []
    for p_name, p_sort in c_params:
        try:
            p_tag, p_rocq_ty = _parse_sort(p_sort, def_env)
        except TranslationError:
            return None
        r_p = def_env.bind(p_name, p_tag)
        param_tags.append(p_tag)
        param_rocq_tys.append(p_rocq_ty)
        param_rocq_names.append(r_p)

    # STRICT RANK CHECK: find a parameter whose rank strictly increases by +1 on rec_call
    rank_expr_rocq: str | None = None
    rank_proof_rocq: str = ""
    for idx, (p_name, p_tag, r_p) in enumerate(zip(param_names, param_tags, param_rocq_names, strict=True)):
        r_arg = _strip_annot(rec_call[1 + idx])
        if p_tag == "addr" and is_list(r_arg, "shift") and len(r_arg) == 3:
            if is_atom(_strip_annot(r_arg[1]), p_name) and _parse_int_literal(r_arg[2]) == 1:
                rank_expr_rocq = f"(MemAddr.offset {r_p})"
                rank_proof_rocq = "unfold MemAddr.shift; cbn [MemAddr.base MemAddr.offset]; lia."
                break
        if p_tag == "Int" and _is_var_minus_one(r_arg, p_name):
            rank_expr_rocq = f"(- {r_p})%Z"
            rank_proof_rocq = "lia."
            break
        if p_tag == "Int" and _is_var_plus_one(r_arg, p_name):
            rank_expr_rocq = r_p
            rank_proof_rocq = "lia."
            break
    if rank_expr_rocq is None:
        return None

    # Translate outer let bindings and next-state args
    let_rocq_bindings: list[tuple[str, str]] = []
    try:
        rec_args_rocq: list[str] = []
        for idx, a_expr in enumerate(rec_call.items[1:]):
            if param_tags[idx] == "Bool":
                rec_args_rocq.append(_translate_bool_expr(a_expr, def_env))
            else:
                a_tag, a_r = _infer_term(a_expr, def_env)
                if a_tag != param_tags[idx]:
                    return None
                rec_args_rocq.append(a_r)
        body_env = def_env.copy_scope()
        for l_name, l_expr in outer_lets:
            l_tag, l_r = _infer_term(l_expr, body_env)
            r_l = body_env.bind(l_name, l_tag)
            let_rocq_bindings.append((r_l, l_r))
        def_env.merge_flags_from(body_env)
    except TranslationError:
        return None

    def _wrap_lets(body_str: str) -> str:
        out = body_str
        for r_l, l_r in reversed(let_rocq_bindings):
            out = f"(let {r_l} := {l_r} in {out})"
        return out

    # Helper for state tuple packing/unpacking
    if len(param_rocq_names) == 1:
        st_ty = param_rocq_tys[0]
        next_tuple = rec_args_rocq[0]
        cur_tuple = param_rocq_names[0]
        st_pat = param_rocq_names[0]
        st_intro = param_rocq_names[0]
    else:
        st_ty = "(" + " * ".join(param_rocq_tys) + ")%type"
        next_tuple = "(" + ", ".join(rec_args_rocq) + ")"
        cur_tuple = "(" + ", ".join(param_rocq_names) + ")"
        st_pat = "(" + ", ".join(param_rocq_names) + ")"
        # Left-associated pair intro pattern matching Rocq's left-associative `*` product:
        # 2 params: [a b], 3 params: [[a b] c], 4 params: [[[a b] c] d]
        st_intro = param_rocq_names[0]
        for p_rn in param_rocq_names[1:]:
            st_intro = f"[{st_intro} {p_rn}]"

    def _st_fun(inner_body: str) -> str:
        if len(param_rocq_names) == 1:
            return f"(fun {st_pat} => {inner_body})"
        return f"(fun __st => let '{st_pat} := __st in {inner_body})"

    rocq_type = _format_arrow_type(param_rocq_tys, ret_rocq_ty)
    param_binders_str = " ".join(f"({rp} : {rt})" for rp, rt in zip(param_rocq_names, param_rocq_tys, strict=True))
    param_names_str = " ".join(param_rocq_names)

    # Register self temporarily for translating RHS equation
    body_env.user_defs = dict(body_env.user_defs)
    body_env.user_defs[sym] = _UserDefInfo(
        smt_name=sym,
        rocq_name=rocq_name,
        param_sorts=tuple(param_tags),
        ret_sort=ret_tag,
        kind="recursive",
        rocq_type=rocq_type,
        hyp_name=hyp_name,
    )

    # Try Subcase 3b-bool first (all ite conditions translate to Rocq bool!)
    bool_trial = body_env.fork_trial()
    bool_ok = True
    try:
        # Translate full RHS directly in bool mode
        if ret_tag == "Bool":
            rhs_rocq = _translate_bool_expr(c_rhs, bool_trial)
        else:
            r_t, rhs_rocq = _infer_term(c_rhs, bool_trial)
            if r_t != ret_tag:
                bool_ok = False
        # Also translate each distinct guard condition as bool, and each base leaf
        cond_bool_list: list[tuple[SExpr, str]] = []
        seen_cond_ids: dict[int, str] = {}
        for br in branches:
            for g_expr, _ in br.guards:
                if id(g_expr) not in seen_cond_ids:
                    seen_cond_ids[id(g_expr)] = _translate_bool_expr(g_expr, bool_trial)
                    cond_bool_list.append((g_expr, seen_cond_ids[id(g_expr)]))
        base_leaf_rocqs: list[tuple[_ShiftScanBranch, str]] = []
        for br in base_branches:
            if ret_tag == "Bool":
                bl = _translate_bool_expr(br.leaf_expr, bool_trial)
            else:
                _, bl = _infer_term(br.leaf_expr, bool_trial)
            base_leaf_rocqs.append((br, bl))
    except TranslationError:
        bool_ok = False

    if bool_ok:
        def_env.commit_trial(bool_trial)
        # Note: exclude self from extra_recs
        extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
        extra_oracles = tuple(sorted(def_env.used_oracles))
        extra_recs = tuple(sorted(r for r in def_env.used_user_recs if r != sym))

        # Construct stopb (true iff NOT taking rec_branch) and base (evaluated on base branches)
        rec_cond_parts = [
            seen_cond_ids[id(g)] if must_t else f"(negb {seen_cond_ids[id(g)]})" for g, must_t in rec_branch.guards
        ]
        stopb_inner = f"(negb ({' && '.join(rec_cond_parts)}))%bool" if rec_cond_parts else "false"
        # Build base_inner by nested if over base_branches
        base_inner = base_leaf_rocqs[-1][1]
        for br, bl in reversed(base_leaf_rocqs[:-1]):
            g_parts = [seen_cond_ids[id(g)] if must_t else f"(negb {seen_cond_ids[id(g)]})" for g, must_t in br.guards]
            g_conj = " && ".join(g_parts) if g_parts else "true"
            base_inner = f"(if ({g_conj})%bool then {bl} else {base_inner})"

        def _make_eq_spec(fn_ident: str) -> str:
            rhs_for_fn = rhs_rocq.replace(rocq_name, fn_ident)
            return f"(forall {param_binders_str}, {fn_ident} {param_names_str} = {rhs_for_fn})"

        hyp_prop = _make_eq_spec(rocq_name)
        witness_extra_binders = (
            [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
            + [f"({o} : Z -> Z)" for o in extra_oracles]
            + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
        )
        witness_prefix = f"forall {' '.join(witness_extra_binders)}, " if witness_extra_binders else ""
        witness_intros = (
            "  intros "
            + " ".join(
                [*(f"wp_{u}" for u in extra_uninterp), *extra_oracles, *(env.user_defs[r].rocq_name for r in extra_recs)]
            )
            + "."
            if witness_extra_binders
            else ""
        )
        def _inline_lets_in_cond(cond_s: str) -> str:
            res_s = cond_s
            for r_l, l_r in reversed(let_rocq_bindings):
                res_s = re.sub(rf"\b{re.escape(r_l)}\b", f"({l_r})", res_s)
            return res_s

        destruct_conds = " ".join(f"destruct ({_inline_lets_in_cond(c_b)})%bool;" for _, c_b in cond_bool_list)
        witness_lines = [
            "",
            f"Lemma {witness_name} :",
            f"  {witness_prefix}exists __fn : {rocq_type}, {_make_eq_spec('__fn')}.",
            "Proof.",
            *([] if not witness_intros else [witness_intros]),
            "  destruct (ShiftScanConsistency.step_scan_bool_consistent",
            f"    {st_ty}",
            f"    {ret_rocq_ty}",
            f"    {_st_fun(next_tuple)}",
            f"    {_st_fun(rank_expr_rocq)}",
            f"    {_st_fun(_wrap_lets(stopb_inner))}",
            f"    {_st_fun(_wrap_lets(base_inner))}",
            f"    {comb_rocq}",
            f"    {orb_rocq}) as [__f __Hf].",
            f"  - intros {st_intro}. {rank_proof_rocq}",
            f"  - {orb_proof_rocq}",
            f"  - exists (fun {param_binders_str} => __f {cur_tuple}).",
            f"    intros {param_names_str}.",
            f"    specialize (__Hf {cur_tuple}). cbn in __Hf.",
            "    rewrite __Hf.",
            f"    cbv zeta; {destruct_conds} reflexivity.",
            "Qed.",
        ]
        info = _UserDefInfo(
            smt_name=sym,
            rocq_name=rocq_name,
            param_sorts=tuple(param_tags),
            ret_sort=ret_tag,
            kind="recursive",
            rocq_type=rocq_type,
            extra_uninterp=extra_uninterp,
            extra_oracles=extra_oracles,
            extra_recs=extra_recs,
            hyp_name=hyp_name,
        )
        return (f"({rocq_name} : {rocq_type})", (hyp_name, hyp_prop, sym), witness_lines, info, def_env)

    # -----------------------------------------------------------------------
    # Subcase 3b-prop: Prop stop condition (e.g., L_strspn, L_strcspn, L_strpbrk)
    # -----------------------------------------------------------------------
    # Allow 1 base branch (L_strspn, L_strcspn) OR 2 base branches where first guard is bool-decidable (L_strpbrk)!
    prop_trial = body_env.fork_trial()
    try:
        base_leaf_rocqs_p: list[tuple[_ShiftScanBranch, str]] = []
        for br in base_branches:
            if ret_tag == "Bool":
                bl = _translate_bool_expr(br.leaf_expr, prop_trial)
            else:
                b_t, bl = _infer_term(br.leaf_expr, prop_trial)
                if b_t != ret_tag:
                    return None
            base_leaf_rocqs_p.append((br, bl))

        if len(base_branches) == 1:
            # Single ite: stop is the base branch's guard (usually 1 guard)
            if len(base_branches[0].guards) != 1:
                return None
            g_expr, g_pos = base_branches[0].guards[0]
            g_prop = _translate_prop(g_expr, prop_trial)
            stop_prop = g_prop if g_pos else f"(~ {g_prop})"
            base_term = base_leaf_rocqs_p[0][1]
            two_branch_mode = False
        elif len(base_branches) == 2:
            # Nested ite C1 b1 (ite C2 b2 rec) where C1 is bool-decidable and C2 is Prop (L_strpbrk!)
            b0, b1 = base_branches[0], base_branches[1]
            if len(b0.guards) != 1 or len(b1.guards) != 2:
                return None
            c1_expr, c1_pos = b0.guards[0]
            c2_expr, c2_pos = b1.guards[1]
            if b1.guards[0] != (c1_expr, not c1_pos):
                return None
            c1_bool = _translate_bool_expr(c1_expr, prop_trial)
            c1_prop = _translate_prop(c1_expr, prop_trial)
            c2_prop = _translate_prop(c2_expr, prop_trial)
            c1_eff = c1_prop if c1_pos else f"(~ {c1_prop})"
            c2_eff = c2_prop if c2_pos else f"(~ {c2_prop})"
            c1_bool_eff = c1_bool if c1_pos else f"(negb {c1_bool})"
            stop_prop = f"({c1_eff} \\/ {c2_eff})"
            base_term = f"(if ({c1_bool_eff})%bool then {base_leaf_rocqs_p[0][1]} else {base_leaf_rocqs_p[1][1]})"
            two_branch_mode = True
        else:
            return None
    except TranslationError:
        return None

    def_env.commit_trial(prop_trial)
    extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
    extra_oracles = tuple(sorted(def_env.used_oracles))
    extra_recs = tuple(sorted(r for r in def_env.used_user_recs if r != sym))

    def _apply_comb_rocq(inner_call: str) -> str:
        if rec_branch.comb_kind == "id":
            return f"({inner_call})"
        if rec_branch.comb_kind == "add1_Z":
            return f"(1%Z + ({inner_call}))%Z"
        if rec_branch.comb_kind.startswith("add1_to_"):
            c_fn = rec_branch.comb_kind[len("add1_") :]
            return f"(Cint.{c_fn} (1%Z + ({inner_call}))%Z)"
        return f"({comb_rocq} ({inner_call}))"

    def _make_prop_spec(fn_ident: str) -> str:
        rec_call_fn = f"{fn_ident} {' '.join(rec_args_rocq)}"
        step_fn = _apply_comb_rocq(rec_call_fn)
        if not two_branch_mode:
            inner = f"((({stop_prop}) -> {fn_ident} {param_names_str} = {base_term}) /\\ ((~ ({stop_prop})) -> {fn_ident} {param_names_str} = {step_fn}))"
        else:
            inner = (
                f"((({c1_eff}) -> {fn_ident} {param_names_str} = {base_leaf_rocqs_p[0][1]}) /\\ "
                f"((~ ({c1_eff})) -> ({c2_eff}) -> {fn_ident} {param_names_str} = {base_leaf_rocqs_p[1][1]}) /\\ "
                f"((~ ({c1_eff})) -> (~ ({c2_eff})) -> {fn_ident} {param_names_str} = {step_fn}))"
            )
        return f"(forall {param_binders_str}, {_wrap_lets(inner)})"

    hyp_prop = _make_prop_spec(rocq_name)
    witness_extra_binders = (
        [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
        + [f"({o} : Z -> Z)" for o in extra_oracles]
        + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
    )
    witness_prefix = f"forall {' '.join(witness_extra_binders)}, " if witness_extra_binders else ""
    witness_intros = (
        "  intros "
        + " ".join(
            [*(f"wp_{u}" for u in extra_uninterp), *extra_oracles, *(env.user_defs[r].rocq_name for r in extra_recs)]
        )
        + "."
        if witness_extra_binders
        else ""
    )
    if not two_branch_mode:
        final_step = "    exact __Hf."
    else:
        final_step = (
            "    destruct __Hf as [__Hs __Hc]. repeat split; intros.\n"
            "    - rewrite __Hs by (left; assumption). "
            "rewrite ?Z.eqb_eq, ?Z.eqb_neq in *; destruct (Z.eqb_spec _ 0%Z); try reflexivity; try lia.\n"
            "    - rewrite __Hs by (right; assumption). "
            "destruct (Z.eqb_spec _ 0%Z); try reflexivity; try lia.\n"
            "    - apply __Hc. intros [__H1 | __H2]; contradiction."
        )
    witness_lines = [
        "",
        f"Lemma {witness_name} :",
        f"  {witness_prefix}exists __fn : {rocq_type}, {_make_prop_spec('__fn')}.",
        "Proof.",
        *([] if not witness_intros else [witness_intros]),
        "  destruct (ShiftScanConsistency.step_scan_consistent",
        f"    {st_ty}",
        f"    {ret_rocq_ty}",
        f"    {_st_fun(next_tuple)}",
        f"    {_st_fun(rank_expr_rocq)}",
        f"    {_st_fun(_wrap_lets(stop_prop))}",
        f"    {_st_fun(_wrap_lets(base_term))}",
        f"    {comb_rocq}",
        f"    {orb_rocq}) as [__f __Hf].",
        f"  - intros {st_intro}. {rank_proof_rocq}",
        f"  - {orb_proof_rocq}",
        f"  - exists (fun {param_binders_str} => __f {cur_tuple}).",
        f"    intros {param_names_str}.",
        f"    specialize (__Hf {cur_tuple}). cbn in __Hf.",
        final_step,
        "Qed.",
    ]
    info = _UserDefInfo(
        smt_name=sym,
        rocq_name=rocq_name,
        param_sorts=tuple(param_tags),
        ret_sort=ret_tag,
        kind="recursive",
        rocq_type=rocq_type,
        extra_uninterp=extra_uninterp,
        extra_oracles=extra_oracles,
        extra_recs=extra_recs,
        hyp_name=hyp_name,
    )
    return (f"({rocq_name} : {rocq_type})", (hyp_name, hyp_prop, sym), witness_lines, info, def_env)


@dataclass(frozen=True)
class _GroundTableSpec:
    """Parsed and consistency-checked V3 disjoint ground-table ``Q_*`` specification."""

    sym: str
    ground_map: dict[int, int]
    ground_q_asserts: tuple[tuple[str, SExpr], ...]
    default_rule: tuple[str, str, SExpr, SExpr, SExpr] | None  # (q_name, var_name, guard, default_expr, full_expr)
    guard_deps: frozenset[str]
    is_totally_covered: bool


def _eval_simple_int_guard(
    guard: SExpr,
    var_name: str,
    val: int,
    user_define_funs: dict[str, tuple[list[tuple[str, SExpr]], SExpr, SExpr]],
    user_declare_funs: dict[str, tuple[list[SExpr], SExpr]],
    def_assertions: dict[str, list[SExpr]],
    depth: int = 0,
) -> bool | None:
    """Best-effort exact evaluator for simple linear/predicate guards on one integer ``val``."""
    if depth > 6:
        return None
    cur = _strip_annot(guard)
    if isinstance(cur, SExprAtom):
        if cur.value == "true":
            return True
        if cur.value == "false":
            return False
        return None
    if len(cur) == 0 or not isinstance(cur[0], SExprAtom):
        return None
    h = cur[0].value
    if h == "not" and len(cur) == 2:
        sub = _eval_simple_int_guard(cur[1], var_name, val, user_define_funs, user_declare_funs, def_assertions, depth + 1)
        return None if sub is None else (not sub)
    if h == "and" and len(cur) >= 2:
        subs = [_eval_simple_int_guard(a, var_name, val, user_define_funs, user_declare_funs, def_assertions, depth + 1) for a in cur.items[1:]]
        if any(s is False for s in subs):
            return False
        return True if all(s is True for s in subs) else None
    if h == "or" and len(cur) >= 2:
        subs = [_eval_simple_int_guard(a, var_name, val, user_define_funs, user_declare_funs, def_assertions, depth + 1) for a in cur.items[1:]]
        if any(s is True for s in subs):
            return True
        return False if all(s is False for s in subs) else None
    if h in ("<=", "<", ">=", ">", "=") and len(cur) == 3:
        def _eval_int(e: SExpr) -> int | None:
            e = _strip_annot(e)
            if is_atom(e, var_name):
                return val
            return _parse_int_literal(e)
        v1, v2 = _eval_int(cur[1]), _eval_int(cur[2])
        if v1 is None or v2 is None:
            return None
        if h == "<=":
            return v1 <= v2
        if h == "<":
            return v1 < v2
        if h == ">=":
            return v1 >= v2
        if h == ">":
            return v1 > v2
        return v1 == v2
    # Unfold unary Class-1/2 predicate (e.g. P_isupper)
    if len(cur) == 2 and is_atom(_strip_annot(cur[1]), var_name):
        if h in user_define_funs:
            params, _, body = user_define_funs[h]
            if len(params) == 1:
                return _eval_simple_int_guard(body, params[0][0], val, user_define_funs, user_declare_funs, def_assertions, depth + 1)
        if h in user_declare_funs and len(def_assertions.get(h, [])) == 1:
            a_sorts, _ = user_declare_funs[h]
            m = _match_strict_class2_def(h, a_sorts, def_assertions[h][0])
            if m is not None and len(m[0]) == 1:
                return _eval_simple_int_guard(
                    m[1], m[0][0][0], val, user_define_funs, user_declare_funs, def_assertions, depth + 1
                )
    return None


def _extract_finite_excluded_range(
    guard: SExpr,
    var_name: str,
    user_define_funs: dict[str, tuple[list[tuple[str, SExpr]], SExpr, SExpr]],
    user_declare_funs: dict[str, tuple[list[SExpr], SExpr]],
    def_assertions: dict[str, list[SExpr]],
    depth: int = 0,
) -> set[int] | None:
    """If ``guard`` holds for all integers EXCEPT a finite set ``S`` (e.g. ``not (65 <= c <= 90)``), return ``S``."""
    if depth > 4:
        return None
    cur = _strip_annot(guard)
    if is_list(cur, "not") and len(cur) == 2:
        inner = _strip_annot(cur[1])
        # Unfold unary predicate (e.g. P_isupper c as define-fun OR declare-fun+'def)
        if isinstance(inner, SExprList) and len(inner) == 2 and isinstance(inner[0], SExprAtom) and is_atom(_strip_annot(inner[1]), var_name):
            pred = inner[0].value
            if pred in user_define_funs:
                d_params, _, d_body = user_define_funs[pred]
                if len(d_params) == 1:
                    return _extract_finite_excluded_range(
                        SExprList((SExprAtom("not"), d_body)),
                        d_params[0][0],
                        user_define_funs,
                        user_declare_funs,
                        def_assertions,
                        depth + 1,
                    )
            if pred in user_declare_funs and len(def_assertions.get(pred, [])) == 1:
                m = _match_strict_class2_def(pred, user_declare_funs[pred][0], def_assertions[pred][0])
                if m is not None and len(m[0]) == 1:
                    return _extract_finite_excluded_range(
                        SExprList((SExprAtom("not"), m[1])),
                        m[0][0][0],
                        user_define_funs,
                        user_declare_funs,
                        def_assertions,
                        depth + 1,
                    )
        # (and (<= lo c) (<= c hi))
        if is_list(inner, "and") and len(inner) == 3:
            lo: int | None = None
            hi: int | None = None
            for part in inner.items[1:]:
                p = _strip_annot(part)
                if is_list(p, "<=") and len(p) == 3:
                    a1, a2 = _strip_annot(p[1]), _strip_annot(p[2])
                    if is_atom(a2, var_name) and _parse_int_literal(a1) is not None:
                        lo = _parse_int_literal(a1)
                    elif is_atom(a1, var_name) and _parse_int_literal(a2) is not None:
                        hi = _parse_int_literal(a2)
                elif is_list(p, "<") and len(p) == 3:
                    a1, a2 = _strip_annot(p[1]), _strip_annot(p[2])
                    if is_atom(a2, var_name) and _parse_int_literal(a1) is not None:
                        lo = (_parse_int_literal(a1) or 0) + 1
                    elif is_atom(a1, var_name) and _parse_int_literal(a2) is not None:
                        hi = (_parse_int_literal(a2) or 0) - 1
            if lo is not None and hi is not None and 0 <= hi - lo <= 512:
                return set(range(lo, hi + 1))
    return None


def _try_match_ground_table_q_asserts(
    sym: str,
    arg_sorts: list[SExpr],
    ret_sort: SExpr,
    q_assertions: list[tuple[str, SExpr]],
    all_user_syms: set[str],
    user_define_funs: dict[str, tuple[list[tuple[str, SExpr]], SExpr, SExpr]],
    user_declare_funs: dict[str, tuple[list[SExpr], SExpr]],
    def_assertions: dict[str, list[SExpr]],
) -> _GroundTableSpec | None:
    """Match V3 disjoint ground-table ``Q_*`` assertions for unary ``Int -> Int`` symbol ``sym``.

    Fails closed (returns ``None``) on any contradiction, zero ground cases, or
    non-table ``Q_*`` assertion over ``sym`` and defined predicates.
    """
    if len(arg_sorts) != 1 or not is_atom(arg_sorts[0], "Int") or not is_atom(ret_sort, "Int"):
        return None

    defined_syms = set(user_define_funs) | {s for s, a in def_assertions.items() if len(a) == 1}
    relevant_qs: list[tuple[str, SExpr, set[str]]] = []
    for q_name, q_expr in q_assertions:
        free_u = _collect_free_symbols(q_expr, all_user_syms, frozenset())
        if sym not in free_u:
            continue
        other_u = free_u - {sym}
        # Ignore cross-symbol axioms involving ANOTHER uninterpreted symbol (e.g., L_toupper in Q_tl/Q_tu)
        if any(o not in defined_syms for o in other_u):
            continue
        relevant_qs.append((q_name, q_expr, other_u))

    if not relevant_qs:
        return None

    direct_vals: dict[int, int] = {}
    aliases: list[tuple[int, int]] = []
    ground_q_asserts: list[tuple[str, SExpr]] = []
    default_rule: tuple[str, str, SExpr, SExpr, SExpr] | None = None
    guard_deps: set[str] = set()

    def _match_sym_ground_app(e: SExpr) -> int | None:
        c = _strip_annot(e)
        if is_list(c, sym) and len(c) == 2:
            return _parse_int_literal(c[1])
        return None

    def _split_and(e: SExpr) -> list[SExpr]:
        c = _strip_annot(e)
        if is_list(c, "and") and len(c) >= 2:
            out: list[SExpr] = []
            for a in c.items[1:]:
                out.extend(_split_and(a))
            return out
        return [c]

    def _try_parse_ground_q(q_expr: SExpr) -> bool:
        conjuncts = _split_and(q_expr)
        local_direct: list[tuple[int, int]] = []
        local_aliases: list[tuple[int, int]] = []
        for conj in conjuncts:
            if not is_list(conj, "=") or len(conj) < 3:
                return False
            keys: list[int] = []
            vals: list[int] = []
            for arg in conj.items[1:]:
                k = _match_sym_ground_app(arg)
                if k is not None:
                    keys.append(k)
                    continue
                v = _parse_int_literal(arg)
                if v is not None:
                    vals.append(v)
                    continue
                return False
            if not keys:
                return False
            if len(set(vals)) > 1:
                return False  # contradictory chained equality (= (sym 1) 2 3)
            if vals:
                for k in keys:
                    local_direct.append((k, vals[0]))
            else:
                if len(keys) < 2:
                    return False
                for k in keys[1:]:
                    local_aliases.append((keys[0], k))
        for k, v in local_direct:
            if k in direct_vals and direct_vals[k] != v:
                return False  # contradictory ground assignment
            direct_vals[k] = v
        aliases.extend(local_aliases)
        return True

    def _try_parse_default_q(q_name: str, q_expr: SExpr, other_u: set[str]) -> bool:
        nonlocal default_rule
        cur = _strip_annot(q_expr)
        if not is_list(cur, "forall") or len(cur) != 3 or not isinstance(cur[1], SExprList) or len(cur[1]) != 1:
            return False
        b = cur[1][0]
        if not isinstance(b, SExprList) or len(b) != 2 or not isinstance(b[0], SExprAtom) or not is_atom(b[1], "Int"):
            return False
        v_name = b[0].value
        body = _strip_annot(cur[2])
        guards: list[SExpr] = []
        while is_list(body, "=>") and len(body) >= 3:
            guards.extend(body.items[1:-1])
            body = _strip_annot(body.items[-1])
        if not guards:
            return False  # unguarded forall (like Q_mystery_axiom) MUST fail closed!
        if not is_list(body, "=") or len(body) != 3:
            return False
        lhs, rhs = _strip_annot(body[1]), _strip_annot(body[2])
        if is_list(lhs, sym) and len(lhs) == 2 and is_atom(_strip_annot(lhs[1]), v_name):
            def_expr = rhs
        elif is_list(rhs, sym) and len(rhs) == 2 and is_atom(_strip_annot(rhs[1]), v_name):
            def_expr = lhs
        else:
            return False
        guard_expr = guards[0] if len(guards) == 1 else SExprList((SExprAtom("and"), *guards))
        if _has_sym_free(guard_expr, sym) or _has_sym_free(def_expr, sym):
            return False
        if default_rule is not None:
            return False  # multiple default rules: reject fail-closed
        default_rule = (q_name, v_name, guard_expr, def_expr, q_expr)
        guard_deps.update(other_u)
        return True

    for q_name, q_expr, other_u in relevant_qs:
        if not other_u and _try_parse_ground_q(q_expr):
            ground_q_asserts.append((q_name, q_expr))
        elif _try_parse_default_q(q_name, q_expr, other_u):
            continue
        else:
            # Any contradictory or non-table Q_* over sym fails closed!
            return None

    # Resolve alias equalities via fixed point; fail closed on contradiction or unresolved alias
    resolved = dict(direct_vals)
    changed = True
    while changed:
        changed = False
        for k1, k2 in aliases:
            if k1 in resolved and k2 in resolved:
                if resolved[k1] != resolved[k2]:
                    return None
            elif k1 in resolved:
                resolved[k2] = resolved[k1]
                changed = True
            elif k2 in resolved:
                resolved[k1] = resolved[k2]
                changed = True
    for k1, k2 in aliases:
        if k1 not in resolved or k2 not in resolved or resolved[k1] != resolved[k2]:
            return None

    if not resolved:
        return None  # MUST have at least one ground case!

    # Check disjointness of default_rule against every ground key (statically if evaluable)
    is_totally_covered = False
    if default_rule is not None:
        _, v_name, guard_expr, _, _ = default_rule
        for k in sorted(resolved):
            ev = _eval_simple_int_guard(guard_expr, v_name, k, user_define_funs, user_declare_funs, def_assertions)
            if ev is True:
                return None  # default guard overlaps a ground key -> fail closed!
        excluded = _extract_finite_excluded_range(
            guard_expr, v_name, user_define_funs, user_declare_funs, def_assertions
        )
        if excluded is not None and excluded.issubset(set(resolved)):
            is_totally_covered = True

    return _GroundTableSpec(
        sym=sym,
        ground_map=resolved,
        ground_q_asserts=tuple(ground_q_asserts),
        default_rule=default_rule,
        guard_deps=frozenset(guard_deps),
        is_totally_covered=is_totally_covered,
    )


def _translate_ground_table_def(
    spec: _GroundTableSpec,
    rocq_name: str,
    env: _SortEnv,
) -> tuple[list[str], list[str], _UserDefInfo, _SortEnv, str | None]:
    """Synthesize concrete Rocq ``Definition`` + proved ``Q_*`` lemmas for a V3 ground table."""
    sym = spec.sym
    def_env = _SortEnv(user_defs=dict(env.user_defs))
    r_c = def_env.bind(spec.default_rule[1] if spec.default_rule else "c", "Int")
    oracle_name: str | None = None
    default_rocq: str
    default_guard_prop: str | None = None
    default_guard_bool: str | None = None
    q_default_lemma_name = ""

    if spec.default_rule is not None:
        q_def_name, v_name, guard_expr, def_expr, _ = spec.default_rule
        d_tag, default_rocq = _infer_term(def_expr, def_env)
        if d_tag != "Int":
            raise TranslationError(f"Ground-table default expression for `{sym}` has non-Int sort {d_tag}")
        default_guard_prop = _translate_prop(guard_expr, def_env)
        if not spec.is_totally_covered:
            oracle_name = f"{rocq_name}_default"
            def_env.used_oracles.add(oracle_name)
            try:
                default_guard_bool = _translate_bool_expr(guard_expr, def_env)
            except TranslationError as exc:
                raise TranslationError(
                    f"Partial ground-table default guard for `{sym}` is not decidable bool"
                ) from exc
    else:
        oracle_name = f"{rocq_name}_default"
        def_env.used_oracles.add(oracle_name)
        default_rocq = f"({oracle_name} {r_c})"

    extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
    extra_oracles = tuple(sorted(def_env.used_oracles))
    extra_recs = tuple(sorted(def_env.used_user_recs))
    extra_binders = (
        [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
        + [f"({o} : Z -> Z)" for o in extra_oracles]
        + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
    )
    extra_args = (
        [f"wp_{u}" for u in extra_uninterp]
        + list(extra_oracles)
        + [env.user_defs[r].rocq_name for r in extra_recs]
    )

    # Build concrete if-Z.eqb chain
    if spec.default_rule is not None and not spec.is_totally_covered and default_guard_bool is not None:
        tail_expr = f"(if ({default_guard_bool})%bool then {default_rocq} else ({oracle_name} {r_c}))"
    else:
        tail_expr = default_rocq

    body = tail_expr
    for k in reversed(sorted(spec.ground_map)):
        v = spec.ground_map[k]
        body = f"(if Z.eqb {r_c} ({k})%Z then ({v})%Z else {body})"

    all_binders = [*extra_binders, f"({r_c} : Z)"]
    def_lines = [f"Definition {rocq_name} {' '.join(all_binders)} : Z := {body}."]

    # Emit proved Q_* lemmas for EVERY ingested Q_* assertion!
    helper_lemmas: list[str] = []
    # Register sym temporarily so we can translate the exact Q_* assertions
    lemma_env = _SortEnv(user_defs=dict(env.user_defs))
    info = _UserDefInfo(
        smt_name=sym,
        rocq_name=rocq_name,
        param_sorts=("Int",),
        ret_sort="Int",
        kind="ground_table",
        extra_uninterp=extra_uninterp,
        extra_oracles=extra_oracles,
        extra_recs=extra_recs,
    )
    lemma_env.user_defs[sym] = info
    extra_forall = f"forall {' '.join(extra_binders)}, " if extra_binders else ""
    extra_intros = (
        "intros "
        + " ".join(
            [*(f"wp_{u}" for u in extra_uninterp), *extra_oracles, *(env.user_defs[r].rocq_name for r in extra_recs)]
        )
        + ". "
        if extra_binders
        else ""
    )

    for q_name, q_expr in spec.ground_q_asserts:
        safe_q = re.sub(r"[^A-Za-z0-9_]", "_", q_name)
        q_prop = _translate_prop(q_expr, lemma_env)
        helper_lemmas.append(
            f"Lemma {rocq_name}_{safe_q} : {extra_forall}{q_prop}.\n"
            f"Proof. {extra_intros}repeat split; reflexivity. Qed."
        )

    if spec.default_rule is not None and default_guard_prop is not None:
        q_def_name, _, _, _, _ = spec.default_rule
        safe_q = re.sub(r"[^A-Za-z0-9_]", "_", q_def_name)
        q_default_lemma_name = f"{rocq_name}_{safe_q}"
        guard_unfold_names = [env.user_defs[d].rocq_name for d in sorted(spec.guard_deps) if d in env.user_defs]
        unfold_list = ", ".join([rocq_name, *guard_unfold_names])
        call_c = " ".join([rocq_name, *extra_args, r_c])
        extra_part = " ".join(extra_binders) + " " if extra_binders else ""
        if not spec.is_totally_covered and default_guard_bool is not None:
            tail_tac = (
                "repeat match goal with | |- context[if ?b then _ else _] => destruct b eqn:?; try reflexivity end; "
                "rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq, "
                "?andb_true_iff, ?andb_false_iff, ?orb_true_iff, ?orb_false_iff, ?negb_true_iff, ?negb_false_iff in *; "
                "try lia; try reflexivity."
            )
        else:
            tail_tac = "reflexivity."
        helper_lemmas.append(
            f"Lemma {q_default_lemma_name} : forall {extra_part}({r_c} : Z), {default_guard_prop} -> {call_c} = {default_rocq}.\n"
            f"Proof. {extra_intros}intros {r_c} __Hguard. unfold {unfold_list} in *. "
            f"repeat match goal with | |- context[Z.eqb {r_c} ?__k] => destruct (Z.eqb_spec {r_c} __k); [subst; try lia; try reflexivity | ] end; {tail_tac} Qed."
        )
        info = _UserDefInfo(
            smt_name=sym,
            rocq_name=rocq_name,
            param_sorts=("Int",),
            ret_sort="Int",
            kind="ground_table",
            extra_uninterp=extra_uninterp,
            extra_oracles=extra_oracles,
            extra_recs=extra_recs,
            q_default_lemma_name=q_default_lemma_name,
        )

    return (def_lines, helper_lemmas, info, def_env, oracle_name)


@dataclass
class _PreamblePlan:
    """Translated Class 1/2/3a/V3 definitions and Class 3b recursive binders/hypotheses/witnesses."""

    inlined_defs: list[str]
    inlined_rocq_names: list[str]
    rec_binders: list[str]
    rec_hyps: list[tuple[str, str, str]]
    inlined_smt_names: tuple[str, ...]
    recursive_smt_names: tuple[str, ...]
    fixpoint_smt_names: tuple[str, ...] = ()
    ground_table_smt_names: tuple[str, ...] = ()
    oracle_binders: list[str] = field(default_factory=list)
    helper_lemmas: list[str] = field(default_factory=list)
    unfold_lemma_names: list[str] = field(default_factory=list)
    q_default_lemma_names: list[str] = field(default_factory=list)
    ground_table_rocq_names: list[str] = field(default_factory=list)
    consistency_witness_lemmas: tuple[str, ...] = ()
    consistency_witness_lines: list[str] = field(default_factory=list)


def _analyze_and_translate_preamble(
    preamble_text: str,
    goal_expr: SExpr,
    env: _SortEnv,
) -> _PreamblePlan:
    """Parse SMT2 preamble before ``;; Goal "wp"`` and translate reachable Class 1/2/3a/3b/V3 user definitions."""
    commands = _parse_preamble_commands(preamble_text)

    user_define_funs: dict[str, tuple[list[tuple[str, SExpr]], SExpr, SExpr]] = {}
    user_declare_funs: dict[str, tuple[list[SExpr], SExpr]] = {}
    def_assertions: dict[str, list[SExpr]] = {}
    q_assertions: list[tuple[str, SExpr]] = []

    for comment, cmd in commands:
        if is_list(cmd, "define-fun") and len(cmd) == 5 and isinstance(cmd[2], SExprList):
            name = atom_str(cmd[1])
            if _is_builtin_or_why3_glue(name):
                continue
            if name in user_define_funs or name in user_declare_funs:
                raise TranslationError(f"Duplicate user define-fun `{name}` in preamble")
            params: list[tuple[str, SExpr]] = []
            for p in cmd[2]:
                if not isinstance(p, SExprList) or len(p) != 2:
                    raise TranslationError(f"Malformed define-fun parameter in `{name}`: {p}")
                params.append((atom_str(p[0]), p[1]))
            user_define_funs[name] = (params, cmd[3], cmd[4])
        elif is_list(cmd, "declare-fun") and len(cmd) == 4 and isinstance(cmd[2], SExprList):
            name = atom_str(cmd[1])
            if _is_builtin_or_why3_glue(name):
                continue
            if name in user_define_funs or name in user_declare_funs:
                raise TranslationError(f"Duplicate user declare-fun `{name}` in preamble")
            user_declare_funs[name] = (list(cmd[2]), cmd[3])
        elif is_list(cmd, "assert") and len(cmd) == 2 and comment is not None:
            if comment.startswith("Q_"):
                # Collected strictly for V3 disjoint ground-table synthesis; arbitrary Q_* are NEVER assumed.
                q_assertions.append((comment, cmd[1]))
                continue
            target: str | None = None
            if comment.endswith("'def"):
                target = comment[:-4]
            elif comment.endswith("__def"):
                target = comment[:-5]
            elif comment.endswith("_def"):
                target = comment[:-4]
            if target is not None and target in user_declare_funs:
                def_assertions.setdefault(target, []).append(cmd[1])

    all_user_syms = set(user_define_funs) | set(user_declare_funs)
    if not all_user_syms:
        return _PreamblePlan([], [], [], [], (), ())

    # Compute dependency closure reachable from goal_expr (V1 RHS-only deps + V3 ground-table guard deps)
    deps: dict[str, set[str]] = {}
    ground_table_specs: dict[str, _GroundTableSpec] = {}
    matched_defs: dict[str, tuple[list[tuple[str, SExpr]], SExpr] | None] = {}
    worklist = sorted(_collect_free_symbols(goal_expr, all_user_syms, frozenset()))
    closure: set[str] = set()
    while worklist:
        sym = worklist.pop()
        if sym in closure:
            continue
        closure.add(sym)
        if sym in user_define_funs:
            params, _, body = user_define_funs[sym]
            bound = frozenset(p_name for p_name, _ in params)
            sym_deps = _collect_free_symbols(body, all_user_syms, bound)
        else:
            asserts = def_assertions.get(sym, [])
            arg_sorts, ret_sort = user_declare_funs[sym]
            if len(asserts) == 0:
                gt_spec = _try_match_ground_table_q_asserts(
                    sym,
                    arg_sorts,
                    ret_sort,
                    q_assertions,
                    all_user_syms,
                    user_define_funs,
                    user_declare_funs,
                    def_assertions,
                )
                if gt_spec is None:
                    raise TranslationError(
                        f"Unsupported uninterpreted user symbol `{sym}` (missing definitional 'def/_def assertion)"
                    )
                ground_table_specs[sym] = gt_spec
                sym_deps = set(gt_spec.guard_deps)
            elif len(asserts) > 1:
                raise TranslationError(f"Multiple definitional assertions for user symbol `{sym}`")
            else:
                class2_probe = _match_strict_class2_def(sym, arg_sorts, asserts[0])
                matched_defs[sym] = class2_probe
                if class2_probe is not None:
                    c_params, c_rhs = class2_probe
                    # V1 FIX: collect RHS dependencies ONLY from c_rhs (never from LHS head `(sym ...)`)
                    sym_deps = _collect_free_symbols(c_rhs, all_user_syms, frozenset(p_name for p_name, _ in c_params))
                else:
                    sym_deps = _collect_free_symbols(asserts[0], all_user_syms, frozenset())
        deps[sym] = sym_deps
        for dep in sorted(sym_deps):
            if dep not in closure:
                worklist.append(dep)

    if not closure:
        return _PreamblePlan([], [], [], [], (), ())

    # Precompute parameter sort tags and bool-required status for Bool-returning user symbols
    flag_probe_env = _SortEnv()
    param_sorts_by_sym: dict[str, tuple[str, ...]] = {}
    bool_syms: set[str] = set()
    quantified_bool_syms: set[str] = set()
    for sym in sorted(closure):
        if sym in user_define_funs:
            params, ret_sort, body = user_define_funs[sym]
            p_tags = tuple(_parse_sort(p_sort, flag_probe_env)[0] for _, p_sort in params)
            ret_tag = _parse_sort(ret_sort, flag_probe_env)[0]
            if ret_tag == "Bool" and _expr_has_quantifier(body):
                quantified_bool_syms.add(sym)
        else:
            arg_sorts, ret_sort = user_declare_funs[sym]
            p_tags = tuple(_parse_sort(a_sort, flag_probe_env)[0] for a_sort in arg_sorts)
            ret_tag = _parse_sort(ret_sort, flag_probe_env)[0]
            if ret_tag == "Bool":
                m = matched_defs.get(sym)
                if m is not None and _expr_has_quantifier(m[1]):
                    quantified_bool_syms.add(sym)
        param_sorts_by_sym[sym] = p_tags
        if ret_tag == "Bool":
            bool_syms.add(sym)

    non_bool_user_syms = frozenset(sym for sym in closure if sym not in bool_syms)
    bool_required = _scan_bool_required_in_expr(
        goal_expr,
        bool_syms,
        param_sorts_by_sym,
        frozenset(),
        in_bool_ctx=False,
        non_bool_user_syms=non_bool_user_syms,
    )
    changed = True
    while changed:
        changed = False
        for sym in sorted(closure):
            if sym in ground_table_specs:
                continue
            in_bool = sym in bool_required and sym not in quantified_bool_syms
            if sym in user_define_funs:
                params, _, body = user_define_funs[sym]
                bnd = frozenset(p_name for p_name, _ in params)
                newly = _scan_bool_required_in_expr(
                    body,
                    bool_syms,
                    param_sorts_by_sym,
                    bnd,
                    in_bool_ctx=in_bool,
                    non_bool_user_syms=non_bool_user_syms,
                )
            else:
                matched = matched_defs.get(sym)
                if matched is not None:
                    c_params, c_body = matched
                    bnd = frozenset(p_name for p_name, _ in c_params)
                    newly = _scan_bool_required_in_expr(
                        c_body,
                        bool_syms,
                        param_sorts_by_sym,
                        bnd,
                        in_bool_ctx=in_bool,
                        non_bool_user_syms=non_bool_user_syms,
                    )
                else:
                    newly = _scan_bool_required_in_expr(
                        def_assertions[sym][0],
                        bool_syms,
                        param_sorts_by_sym,
                        frozenset(),
                        in_bool_ctx=False,
                        non_bool_user_syms=non_bool_user_syms,
                    )
            if not newly.issubset(bool_required):
                bool_required.update(newly)
                changed = True
    # Quantified Bool predicates (like P_in_array with exists) MUST remain Prop, never Rocq bool.
    bool_required -= quantified_bool_syms

    sccs = _tarjan_scc_topo(sorted(closure), deps)
    used_rocq_names: set[str] = set()
    suffix_by_sym: dict[str, str] = {sym: _sanitize_user_rocq_suffix(sym, used_rocq_names) for sym in sorted(closure)}

    inlined_defs: list[str] = []
    inlined_rocq_names: list[str] = []
    inlined_smt_names: list[str] = []
    fixpoint_smt_names: list[str] = []
    ground_table_smt_names: list[str] = []
    ground_table_rocq_names: list[str] = []
    oracle_binders: list[str] = []
    helper_lemmas: list[str] = []
    unfold_lemma_names: list[str] = []
    q_default_lemma_names: list[str] = []
    rec_binders: list[str] = []
    rec_hyps: list[tuple[str, str, str]] = []
    recursive_smt_names: list[str] = []
    consistency_witness_lemmas: list[str] = []
    consistency_witness_lines: list[str] = []

    for scc in sccs:
        is_cyclic_scc = len(scc) > 1 or (len(scc) == 1 and scc[0] in deps.get(scc[0], set()))
        if not is_cyclic_scc:
            sym = scc[0]
            suffix = suffix_by_sym[sym]
            rocq_name = f"wp_{suffix}"

            # V3: Disjoint ground-table Q_* synthesizer
            if sym in ground_table_specs:
                gt_defs, gt_lemmas, gt_info, gt_env, gt_oracle = _translate_ground_table_def(
                    ground_table_specs[sym], rocq_name, env
                )
                inlined_defs.extend(gt_defs)
                inlined_smt_names.append(sym)
                ground_table_smt_names.append(sym)
                ground_table_rocq_names.append(rocq_name)
                helper_lemmas.extend(gt_lemmas)
                if gt_info.q_default_lemma_name:
                    q_default_lemma_names.append(gt_info.q_default_lemma_name)
                if gt_oracle is not None:
                    oracle_binders.append(f"({gt_oracle} : Z -> Z)")
                env.merge_flags_from(gt_env)
                env.user_defs[sym] = gt_info
                continue

            class2_match: tuple[list[tuple[str, SExpr]], SExpr] | None
            if sym in user_define_funs:
                params, ret_sort_expr, body_expr = user_define_funs[sym]
                class2_match = (params, body_expr)
            else:
                _, ret_sort_expr = user_declare_funs[sym]
                class2_match = matched_defs.get(sym)

            if class2_match is not None:
                c_params, c_body = class2_match
                def_env = _SortEnv(user_defs=dict(env.user_defs))
                ret_tag, ret_rocq_ty = _parse_sort(ret_sort_expr, def_env)
                binders: list[str] = []
                param_tags: list[str] = []
                for p_name, p_sort in c_params:
                    p_tag, p_rocq_ty = _parse_sort(p_sort, def_env)
                    r_p = def_env.bind(p_name, p_tag)
                    binders.append(f"({r_p} : {p_rocq_ty})")
                    param_tags.append(p_tag)

                if ret_tag == "Bool" and sym not in bool_required:
                    body_rocq = _translate_prop(c_body, def_env)
                    effective_ret_tag = "Prop"
                    effective_ret_ty = "Prop"
                elif ret_tag == "Bool":
                    # Speculatively try bool translation; if it uses a Prop-only subterm, fall back to Prop
                    b_trial = def_env.fork_trial()
                    try:
                        body_rocq = _translate_bool_expr(c_body, b_trial)
                        def_env.commit_trial(b_trial)
                        effective_ret_tag = "Bool"
                        effective_ret_ty = "bool"
                    except TranslationError:
                        body_rocq = _translate_prop(c_body, def_env)
                        effective_ret_tag = "Prop"
                        effective_ret_ty = "Prop"
                else:
                    b_tag, body_rocq = _infer_term(c_body, def_env)
                    if ret_tag == "Real" and b_tag == "Int":
                        body_rocq = f"(IZR {body_rocq})"
                    elif b_tag != ret_tag:
                        raise TranslationError(
                            f"Definition `{sym}` body sort {b_tag} does not match declared sort {ret_tag}"
                        )
                    effective_ret_tag = ret_tag
                    effective_ret_ty = ret_rocq_ty

                extra_uninterp = tuple(u for u in _UNINTERP_ORDER if u in def_env.used_uninterpreted)
                extra_oracles = tuple(sorted(def_env.used_oracles))
                extra_recs = tuple(sorted(def_env.used_user_recs))
                extra_binders = (
                    [f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})" for u in extra_uninterp]
                    + [f"({o} : Z -> Z)" for o in extra_oracles]
                    + [f"({env.user_defs[r].rocq_name} : {env.user_defs[r].rocq_type})" for r in extra_recs]
                )
                all_binders = [*extra_binders, *binders]
                binder_str = f" {' '.join(all_binders)}" if all_binders else ""
                inlined_defs.append(f"Definition {rocq_name}{binder_str} : {effective_ret_ty} := {body_rocq}.")
                inlined_rocq_names.append(rocq_name)
                inlined_smt_names.append(sym)
                env.merge_flags_from(def_env)
                env.user_defs[sym] = _UserDefInfo(
                    smt_name=sym,
                    rocq_name=rocq_name,
                    param_sorts=tuple(param_tags),
                    ret_sort=effective_ret_tag,
                    kind="inlined",
                    extra_uninterp=extra_uninterp,
                    extra_oracles=extra_oracles,
                    extra_recs=extra_recs,
                )
                continue

        # V2: Single-symbol recursive definitions (Class 3a constructive Fixpoint, else Class 3b ShiftScanConsistency)
        if is_cyclic_scc and len(scc) == 1 and scc[0] in user_declare_funs:
            sym = scc[0]
            rec_match = matched_defs.get(sym)
            if rec_match is not None:
                c_params, c_rhs = rec_match
                _, ret_sort_expr = user_declare_funs[sym]
                suffix = suffix_by_sym[sym]
                rocq_name = f"wp_{suffix}"

                # Try Class 3a (Constructive Fixpoint, 0 axioms) first!
                fix_res = _try_translate_class3a_fixpoint(
                    sym, rocq_name, c_params, ret_sort_expr, c_rhs, env, bool_required
                )
                if fix_res is not None:
                    f_defs, f_lemmas, f_info, f_env = fix_res
                    inlined_defs.extend(f_defs)
                    inlined_smt_names.append(sym)
                    fixpoint_smt_names.append(sym)
                    helper_lemmas.extend(f_lemmas)
                    if f_info.unfold_lemma_name:
                        unfold_lemma_names.append(f_info.unfold_lemma_name)
                    env.merge_flags_from(f_env)
                    env.user_defs[sym] = f_info
                    continue

                # Try Class 3b (Verified-Consistent Shift-Scan, Locked V-Rec-A)!
                hyp_name = f"H_{suffix}_def"
                witness_name = f"__wp_def_consistent_{suffix}"
                ss_res = _try_translate_class3b_shift_scan(
                    sym, rocq_name, hyp_name, witness_name, c_params, ret_sort_expr, c_rhs, env, bool_required
                )
                if ss_res is not None:
                    r_binder, r_hyp, w_lines, r_info, r_env = ss_res
                    rec_binders.append(r_binder)
                    rec_hyps.append(r_hyp)
                    recursive_smt_names.append(sym)
                    consistency_witness_lemmas.append(witness_name)
                    consistency_witness_lines.extend(w_lines)
                    env.merge_flags_from(r_env)
                    env.user_defs[sym] = r_info
                    continue

        # Fail closed on any unverified recursive / mutual-recursive / non-strict definitional assertion
        if is_cyclic_scc:
            raise TranslationError(f"Unsupported Class-3 recursive user symbol(s) in Tier 1: {', '.join(scc)}")
        raise TranslationError(f"Unsupported Class-3 non-strict definitional assertion for user symbol `{scc[0]}`")

    return _PreamblePlan(
        inlined_defs=inlined_defs,
        inlined_rocq_names=inlined_rocq_names,
        rec_binders=rec_binders,
        rec_hyps=rec_hyps,
        inlined_smt_names=tuple(inlined_smt_names),
        recursive_smt_names=tuple(recursive_smt_names),
        fixpoint_smt_names=tuple(fixpoint_smt_names),
        ground_table_smt_names=tuple(ground_table_smt_names),
        oracle_binders=oracle_binders,
        helper_lemmas=helper_lemmas,
        unfold_lemma_names=unfold_lemma_names,
        q_default_lemma_names=q_default_lemma_names,
        ground_table_rocq_names=ground_table_rocq_names,
        consistency_witness_lemmas=tuple(consistency_witness_lemmas),
        consistency_witness_lines=consistency_witness_lines,
    )


_CINT_BOUNDS_UNFOLD: str = (
    "unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, "
    "Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.is_uint128, "
    "Cint.is_sint128, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, "
    "Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, Cint.max_uint128, "
    "Cint.max_sint128 in *"
)


def _build_header_and_target(
    theorem_name: str,
    goal_prop: str,
    env: _SortEnv,
    preamble_plan: _PreamblePlan | None = None,
) -> tuple[str, str, tuple[str, ...]]:
    """Build the canonical ``(header_env, target_stmt, imports)`` tuple for one VC."""
    plan = preamble_plan or _PreamblePlan([], [], [], [], (), ())
    import_lines: list[str] = [
        "From Stdlib Require Import ZArith Lia Bool.",
        "From WpWhy3IntMem Require Import IntMemPrelude CintRealization CdivRealization CbitsRealization MemAddrRealization MemoryRealization.",
    ]
    if plan.consistency_witness_lemmas:
        import_lines.append(_SHIFT_SCAN_IMPORT_LINE)
    if env.uses_reals_or_floats:
        import_lines.extend(
            [
                "From Stdlib Require Import Reals Lra.",
                "From Flocq Require Import Core IEEE754.BinarySingleNaN.",
                "From WpWhy3FloatMath Require Import FlocqBridge CmathRealization CfloatRealization.",
            ]
        )

    lines: list[str] = [
        f"(** Auto-generated Rocq 9.2 WP Verification Condition: {theorem_name} *)",
        *import_lines,
        "Open Scope Z_scope.",
    ]
    if env.used_memory:
        lines.append("Local Existing Instance MemAddr.DecEq_addr.")
    lines.append("")

    # Emit exact chunk definitions used by this VC
    for chunk_name in sorted(env.used_chunks):
        cint_pred = _CHUNK_PREDICATES[chunk_name]
        lines.append(
            f"Definition wp_{chunk_name} (m : Map.map MemAddr.addr Z) : Prop :="
            f" forall p : MemAddr.addr, {cint_pred} (Map.get m p)."
        )

    if "binit" in env.used_uninterpreted:
        lines.append(
            "Definition wp_scinit (binit : Z -> Prop) (m : Map.map MemAddr.addr bool) : Prop :="
            " forall b : Z, binit b -> forall p : MemAddr.addr, MemAddr.base p = b -> Map.get m p = true."
        )
    if "region" in env.used_uninterpreted:
        lines.append(
            "Definition wp_framed (region : Z -> Z) (m : Map.map MemAddr.addr MemAddr.addr) : Prop :="
            " forall p : MemAddr.addr, region (MemAddr.base p) <= 0 -> region (MemAddr.base (Map.get m p)) <= 0."
        )
    if "static_malloc" in env.used_uninterpreted:
        lines.append(
            "Definition wp_statically_allocated (static_malloc : Z -> Z) (b : Z) : Prop :="
            " b = 0 \\/ static_malloc b > 0."
        )

    if plan.inlined_defs:
        lines.append("")
        lines.extend(plan.inlined_defs)

    if plan.helper_lemmas:
        lines.append("")
        lines.extend(plan.helper_lemmas)

    # Build universal parameter prefix for abstract/uninterpreted WP symbols + exact memaddr.mlw axioms
    uninterp_binders: list[str] = []
    for u in _UNINTERP_ORDER:
        if u in env.used_uninterpreted:
            uninterp_binders.append(f"(wp_{u} : {_UNINTERP_ROCQ_TYPES[u]})")
    if "addr_le" in env.used_uninterpreted:
        uninterp_binders.append(
            "(H_wp_addr_le_def : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (wp_addr_le p q <-> MemAddr.offset p <= MemAddr.offset q))"
        )
    if "addr_lt" in env.used_uninterpreted:
        uninterp_binders.append(
            "(H_wp_addr_lt_def : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (wp_addr_lt p q <-> MemAddr.offset p < MemAddr.offset q))"
        )
    if "addr_le_bool" in env.used_uninterpreted:
        uninterp_binders.append(
            "(H_wp_addr_le_bool_def : forall p q : MemAddr.addr, wp_addr_le p q <-> wp_addr_le_bool p q = true)"
        )
    if "addr_lt_bool" in env.used_uninterpreted:
        uninterp_binders.append(
            "(H_wp_addr_lt_bool_def : forall p q : MemAddr.addr, wp_addr_lt p q <-> wp_addr_lt_bool p q = true)"
        )
    if "int_of_addr" in env.used_uninterpreted:
        uninterp_binders.append("(H_wp_addr_of_null : wp_int_of_addr MemAddr.null = 0)")
    if "addr_of_int" in env.used_uninterpreted:
        uninterp_binders.append(
            "(H_wp_addr_of_int_bijection : forall p : MemAddr.addr, wp_statically_allocated wp_static_malloc (MemAddr.base p) -> wp_addr_of_int (wp_int_of_addr p) = p)"
        )
    # V3 uninterpreted default oracles for partial ground tables (e.g., L_hex_to_bin outside mapped keys)
    if plan.oracle_binders:
        uninterp_binders.extend(plan.oracle_binders)
    # V2 Class-3b universally quantified shift-scan functions + their verified-consistent defining equations
    if plan.rec_binders:
        uninterp_binders.extend(plan.rec_binders)
    for hyp_name, hyp_prop, _ in plan.rec_hyps:
        uninterp_binders.append(f"({hyp_name} : {hyp_prop})")

    if uninterp_binders:
        full_stmt = f"forall {' '.join(uninterp_binders)}, {goal_prop}"
    else:
        full_stmt = goal_prop

    return ("\n".join(lines), full_stmt, tuple(import_lines))


def _build_builtin_helpers(env: _SortEnv, *, strategy: str = "default") -> list[str]:
    """Emit zero-axiom Qed helper lemmas required by ``strategy``."""
    lines: list[str] = []
    inc_mem = env.used_memory and strategy in ("default", "rocq_mem")
    inc_cdiv = env.used_cdiv and strategy in ("default", "rocq_cdiv_nia")
    inc_zdiv = env.used_zdiv and strategy in ("default", "rocq_cdiv_nia")
    inc_cbits = env.used_cbits and strategy in ("default", "rocq_cbits")
    inc_floats = env.used_floats and strategy in ("default", "rocq_flocq")

    # Helper lemmas for Flocq comparisons, Cdiv/Z.div/Cbits bounds, and MemAddr.shift (all Qed, zero axioms)
    if inc_mem:
        lines.extend(
            [
                "",
                "Lemma wp_shift_eq_iff : forall (p : MemAddr.addr) (i j : Z),",
                "  MemAddr.shift p i = MemAddr.shift p j <-> i = j.",
                "Proof.",
                "  intros [b o] i j. unfold MemAddr.shift. cbn [MemAddr.base MemAddr.offset].",
                "  split; [intro H; injection H; lia | intro H; subst; reflexivity].",
                "Qed.",
                "Lemma wp_shift_congr : forall (p : MemAddr.addr) (i j : Z),",
                "  i = j -> MemAddr.shift p i = MemAddr.shift p j.",
                "Proof.",
                "  intros p i j H. subst. reflexivity.",
                "Qed.",
                "Lemma wp_not_addr_le_neq : forall (ord : MemAddr.addr -> MemAddr.addr -> Prop),",
                "  (forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (ord p q <-> MemAddr.offset p <= MemAddr.offset q)) ->",
                "  forall p q : MemAddr.addr, ~ ord p q -> p <> q.",
                "Proof.",
                "  intros ord Hdef p q Hn Heq. subst q. apply Hn. apply Hdef; [reflexivity | lia].",
                "Qed.",
                "Lemma wp_addr_le_shift_neq : forall (ord : MemAddr.addr -> MemAddr.addr -> Prop),",
                "  (forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (ord p q <-> MemAddr.offset p <= MemAddr.offset q)) ->",
                "  forall (p q : MemAddr.addr) (i j : Z),",
                "  ord p q -> i < j -> MemAddr.shift p i <> MemAddr.shift q j.",
                "Proof.",
                "  intros ord Hdef p q i j Hle Hlt Heq.",
                "  unfold MemAddr.shift in Heq. injection Heq as Hbase Hoff.",
                "  specialize (Hdef p q Hbase). apply Hdef in Hle. lia.",
                "Qed.",
                "Lemma wp_not_addr_le_shift_neq : forall (ord : MemAddr.addr -> MemAddr.addr -> Prop),",
                "  (forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (ord p q <-> MemAddr.offset p <= MemAddr.offset q)) ->",
                "  forall (p q : MemAddr.addr) (i j : Z),",
                "  ~ ord p q -> j <= i -> MemAddr.shift p i <> MemAddr.shift q j.",
                "Proof.",
                "  intros ord Hdef p q i j Hn Hle Heq.",
                "  unfold MemAddr.shift in Heq. injection Heq as Hbase Hoff.",
                "  specialize (Hdef p q Hbase).",
                "  apply Hn. apply Hdef. lia.",
                "Qed.",
            ]
        )

    if inc_cdiv:
        lines.extend(
            [
                "",
                "Lemma wp_cdiv_nonneg_bounds : forall a b : Z, 0 <= a -> 0 < b -> 0 <= ComputerDivision.div a b <= a.",
                "Proof.",
                "  intros a b Ha Hb. unfold ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia].",
                "Qed.",
                "Lemma wp_cmod_nonneg_bounds : forall a b : Z, 0 <= a -> 0 < b ->",
                "  0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a.",
                "Proof.",
                "  intros a b Ha Hb. unfold ComputerDivision.cmod, ComputerDivision.div.",
                "  rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod a b ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound a b ltac:(lia)). lia.",
                "Qed.",
                "Lemma wp_cdiv_le_mono_num : forall a b d : Z, 0 <= a -> a <= b -> 0 < d -> ComputerDivision.div a d <= ComputerDivision.div b d.",
                "Proof.",
                "  intros a b d Ha Hab Hd. unfold ComputerDivision.div.",
                "  rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_mono; lia.",
                "Qed.",
                "Lemma wp_cdiv_avg_bounds : forall a b : Z, 0 <= a -> 0 <= b ->",
                "  (a <= b -> a <= ComputerDivision.div (a + b) 2 <= b) /\\ (b <= a -> b <= ComputerDivision.div (a + b) 2 <= a).",
                "Proof.",
                "  intros a b Ha Hb. unfold ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod (a + b) 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)). split; intros; lia.",
                "Qed.",
                "Lemma wp_cdiv_half_diff : forall lo hi : Z, 0 <= lo -> lo <= hi -> lo <= lo + ComputerDivision.div (hi - lo) 2 <= hi.",
                "Proof.",
                "  intros lo hi Hlo Hlh. unfold ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod (hi - lo) 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound (hi - lo) 2 ltac:(lia)). lia.",
                "Qed.",
                "Lemma wp_cdiv_by2 : forall x : Z, 0 <= x -> 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1.",
                "Proof.",
                "  intros x Hx. unfold ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod x 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.",
                "Qed.",
            ]
        )

    if inc_zdiv:
        lines.extend(
            [
                "",
                "Lemma wp_zdiv_nonneg_bounds : forall a b : Z, 0 <= a -> 0 < b ->",
                "  0 <= Z.div a b <= a /\\ 0 <= Z.modulo a b < b /\\ Z.div a b * b + Z.modulo a b = a.",
                "Proof.",
                "  intros a b Ha Hb.",
                "  pose proof (Z.div_mod a b ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound a b ltac:(lia)).",
                "  assert (0 <= Z.div a b) by (apply Z.div_pos; lia).",
                "  assert (Z.div a b <= a) by (apply Z.div_le_upper_bound; nia).",
                "  lia.",
                "Qed.",
                "Lemma wp_zdiv_by2 : forall x : Z, 0 <= x -> 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1.",
                "Proof.",
                "  intros x Hx.",
                "  pose proof (Z.div_mod x 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.",
                "Qed.",
            ]
        )

    if inc_cbits:
        lines.extend(
            [
                "",
                "Lemma wp_land_nonneg : forall a b : Z, (0 <= a \\/ 0 <= b) -> 0 <= Cbits.land a b.",
                "Proof. intros a b H. unfold Cbits.land. apply Z.land_nonneg. exact H. Qed.",
                "Lemma wp_land_mask_ones : forall k x : Z, 0 <= k -> 0 <= Cbits.land (2 ^ k - 1) x < 2 ^ k.",
                "Proof.",
                "  intros k x Hk. unfold Cbits.land. rewrite Z.land_comm.",
                "  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).",
                "  rewrite Z.land_ones by exact Hk.",
                "  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.",
                "Qed.",
            ]
        )

    if inc_floats:
        lines.extend(
            [
                "",
                "Lemma wp_bf_lt_iff : forall prec emax (x y : binary_float prec emax),",
                "  bf_is_finite x -> bf_is_finite y ->",
                "  (bf_lt x y <-> (B2R x < B2R y)%R).",
                "Proof.",
                "  intros prec emax x y Hx Hy. unfold bf_lt, bf_ltb, bf_is_finite in *.",
                "  rewrite Bcompare_correct by assumption.",
                "  destruct (Rcompare_spec (B2R x) (B2R y)) as [Hr|Hr|Hr]; split; intro Hc; try lra; try discriminate; reflexivity.",
                "Qed.",
                "Lemma wp_bf_le_iff : forall prec emax (x y : binary_float prec emax),",
                "  bf_is_finite x -> bf_is_finite y ->",
                "  (bf_le x y <-> (B2R x <= B2R y)%R).",
                "Proof.",
                "  intros prec emax x y Hx Hy. unfold bf_le, bf_leb, bf_is_finite in *.",
                "  rewrite Bcompare_correct by assumption.",
                "  destruct (Rcompare_spec (B2R x) (B2R y)) as [Hr|Hr|Hr]; split; intro Hc; try lra; try discriminate; reflexivity.",
                "Qed.",
                "Lemma wp_bf_not_lt_le : forall prec emax (x y : binary_float prec emax),",
                "  bf_is_finite x -> bf_is_finite y ->",
                "  ~ bf_lt x y -> (B2R y <= B2R x)%R.",
                "Proof.",
                "  intros prec emax x y Hx Hy Hn.",
                "  rewrite wp_bf_lt_iff in Hn by assumption. lra.",
                "Qed.",
                "Lemma wp_F2R_neg : forall (m e : Z), (e < 0)%Z ->",
                "  F2R (Defs.Float radix2 m e) = (IZR m / IZR (2 ^ (- e)))%R.",
                "Proof.",
                "  intros m e He. unfold F2R. cbn [Defs.Fnum Defs.Fexp].",
                "  replace e with (- (- e))%Z at 1 by lia.",
                "  rewrite bpow_opp. unfold Rdiv. f_equal. f_equal.",
                "  symmetry. apply (IZR_Zpower radix2). lia.",
                "Qed.",
                "Lemma wp_F2R_nonneg : forall (m e : Z), (0 <= e)%Z ->",
                "  F2R (Defs.Float radix2 m e) = (IZR m * IZR (2 ^ e))%R.",
                "Proof.",
                "  intros m e He. unfold F2R. cbn [Defs.Fnum Defs.Fexp].",
                "  f_equal. symmetry. apply (IZR_Zpower radix2). exact He.",
                "Qed.",
            ]
        )

    return lines


def _build_tactic_intro_block(plan: _PreamblePlan, *, indent: str = "  ") -> list[str]:
    """Emit shared bounded let-unfold, inlined user-def unfold, and propositional intro steps."""
    unfold_inlined_tac = (
        f"do 2 (try unfold {', '.join(plan.inlined_rocq_names)} in *)" if plan.inlined_rocq_names else "idtac"
    )
    return [
        f"{indent}intros;",
        f"{indent}do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        f"{indent}{unfold_inlined_tac};",
        f"{indent}repeat match goal with",
        f"{indent}| H : _ /\\ _ |- _ => destruct H",
        f"{indent}| H : _ \\/ _ |- _ => destruct H",
        f"{indent}| |- _ /\\ _ => split",
        f"{indent}| |- _ -> _ => intro",
        f"{indent}| |- ~ _ => intro",
        f"{indent}| |- forall _, _ => intro",
        f"{indent}end;",
        f"{indent}do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        f"{indent}try subst;",
    ]


def _build_v3_ground_table_steps(plan: _PreamblePlan) -> list[str]:
    """Emit fast ground-table evaluation, default-guard rewrite, and lockstep-pruned Z.eqb split steps."""
    if not plan.ground_table_rocq_names:
        return []
    steps: list[str] = ["  try tauto;"]
    for q_def in plan.q_default_lemma_names:
        steps.append(
            f"  try (repeat rewrite {q_def} in * by (unfold {', '.join(plan.inlined_rocq_names)} in *; lia));"
            if plan.inlined_rocq_names
            else f"  try (repeat rewrite {q_def} in * by lia);"
        )
    gt_list = ", ".join(plan.ground_table_rocq_names)
    steps.extend(
        [
            f"  try (unfold {gt_list} in *;",
            "       cbn [Z.eqb] in *;",
            "       try congruence; try lia;",
            "       do 40 (try (timeout 1 match goal with",
            "             | H : context[if Z.eqb ?x ?k then _ else _] |- _ =>",
            "                 destruct (Z.eqb_spec x k) as [__Hgt_eq | __Hgt_ne];",
            "                 [ try rewrite __Hgt_eq in *; cbn [Z.eqb] in *; try discriminate; try lia; try congruence",
            '                 | let __Hgt_f := fresh "__Hgt_f" in',
            "                   assert (Z.eqb x k = false) as __Hgt_f by (apply Z.eqb_neq; exact __Hgt_ne);",
            "                   rewrite __Hgt_f in *; clear __Hgt_f ]",
            "             | |- context[if Z.eqb ?x ?k then _ else _] =>",
            "                 destruct (Z.eqb_spec x k) as [__Hgt_eq | __Hgt_ne];",
            "                 [ try rewrite __Hgt_eq in *; cbn [Z.eqb] in *; try discriminate; try lia; try congruence",
            '                 | let __Hgt_f := fresh "__Hgt_f" in',
            "                   assert (Z.eqb x k = false) as __Hgt_f by (apply Z.eqb_neq; exact __Hgt_ne);",
            "                   rewrite __Hgt_f in *; clear __Hgt_f ]",
            "             end));",
            "       try congruence; try lia);",
        ]
    )
    return steps


def _build_tactic_rocq_lia(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Lightweight fast linear integer / Cint bounds strategy (minimal compile overhead)."""
    lines = _build_tactic_intro_block(plan, indent="  ")
    lines.extend(_build_v3_ground_table_steps(plan))
    lines.extend(
        [
            f"  try (rewrite ?Cint.id_uint8, ?Cint.id_sint8, ?Cint.id_uint16, ?Cint.id_sint16, ?Cint.id_uint32, ?Cint.id_sint32, ?Cint.id_uint64, ?Cint.id_sint64, ?Cint.id_uint128, ?Cint.id_sint128 in * by ({_CINT_BOUNDS_UNFOLD}; lia); {_CINT_BOUNDS_UNFOLD}; lia);",
            "  try (unfold Cint.to_uint8, Cint.to_sint8, Cint.to_uint16, Cint.to_sint16, Cint.to_uint32, Cint.to_sint32, Cint.to_uint64, Cint.to_sint64, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, CintHelpers.to_uint_w, CintHelpers.to_sint_w, CintHelpers.max_uint_w, CintHelpers.max_sint_w in *;",
            "       repeat rewrite Z.mod_small in * by lia; lia);",
            "  try (unfold implb, Cint.to_bool in *;",
            "       do 4 (try match goal with",
            "             | |- context[if ?c then _ else _] => destruct c eqn:?",
            "             | _ : context[if ?c then _ else _] |- _ => destruct c eqn:?",
            "             end);",
            "       rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq, ?andb_true_iff, ?andb_false_iff, ?orb_true_iff, ?orb_false_iff, ?negb_true_iff, ?negb_false_iff, ?Bool.eqb_true_iff in *;",
            f"       {_CINT_BOUNDS_UNFOLD}; try congruence; try lia);",
            "  try congruence; try lia.",
        ]
    )
    return lines


def _build_tactic_rocq_cdiv_nia(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Specialized Cdiv / Z.quot / Z.rem / cmod / Euclidean div & non-linear arithmetic strategy."""
    lines = _build_tactic_intro_block(plan, indent="  ")
    lines.append(
        f"  try (rewrite ?Cint.id_uint8, ?Cint.id_sint8, ?Cint.id_uint16, ?Cint.id_sint16, ?Cint.id_uint32, ?Cint.id_sint32, ?Cint.id_uint64, ?Cint.id_sint64 in * by ({_CINT_BOUNDS_UNFOLD}; lia));"
    )
    lines.append(f"  {_CINT_BOUNDS_UNFOLD};")
    lines.append("  try lia;")
    if env.used_cdiv:
        lines.extend(
            [
                "  try (repeat match goal with",
                "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                "                 | rewrite Map.get_set_other in H by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
                "       | |- context[Map.get (Map.set _ _ _) _] =>",
                "           first [ rewrite Map.get_set_same",
                "                 | rewrite Map.get_set_other by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.cdiv_safe ?f ?a ?b] => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia",
                "       | H : context[ComputerDivision.cdiv_safe ?f ?a ?b] |- _ => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia",
                "       | |- context[ComputerDivision.cmod_safe ?g ?a ?b] => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia",
                "       | H : context[ComputerDivision.cmod_safe ?g ?a ?b] |- _ => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.div ?x 2] =>",
                "           match goal with",
                "           | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.div ?x 2] |- _ =>",
                "           match goal with",
                "           | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.div ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.div ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | |- context[ComputerDivision.cmod ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.cmod ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with | H : _ /\\ _ |- _ => destruct H end;",
                "       try lia; try (timeout 3 nia));",
                "  try (unfold ComputerDivision.div, ComputerDivision.cmod in *;",
                "       repeat match goal with",
                "       | |- context[Z.quot ?a ?b] =>",
                "           match goal with",
                "           | H0 : a = b * Z.quot a b + Z.rem a b |- _ => fail 1",
                "           | _ => pose proof (Z.quot_rem a b ltac:(lia))",
                "           end",
                "       | H : context[Z.quot ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : a = b * Z.quot a b + Z.rem a b |- _ => fail 1",
                "           | _ => pose proof (Z.quot_rem a b ltac:(lia))",
                "           end",
                "       end;",
                "       rewrite ?Z.quot_div_nonneg, ?Z.rem_mod_nonneg in * by lia;",
                "       try lia; try (timeout 3 nia));",
            ]
        )
    if env.used_zdiv:
        lines.extend(
            [
                "  try (repeat match goal with",
                "       | |- context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] =>",
                "           first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ]",
                "       | H : context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] |- _ =>",
                "           first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ]",
                "       | |- context[EuclideanDivision.smt_emod_safe ?g ?a ?b] =>",
                "           first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ]",
                "       | H : context[EuclideanDivision.smt_emod_safe ?g ?a ?b] |- _ =>",
                "           first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[Z.div ?x 2] =>",
                "           match goal with",
                "           | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_by2 x ltac:(lia))",
                "           end",
                "       | H : context[Z.div ?x 2] |- _ =>",
                "           match goal with",
                "           | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_by2 x ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with",
                "       | |- context[Z.div ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | |- context[Z.modulo ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with | H : _ /\\ _ |- _ => destruct H end;",
                "       try lia; try (timeout 3 nia));",
            ]
        )
    lines.append("  try lia; try (timeout 3 nia); try congruence.")
    return lines


def _build_tactic_rocq_cbits(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Specialized Cbits bitwise masks, shifts, and Z.testbit strategy."""
    lines = _build_tactic_intro_block(plan, indent="  ")
    lines.append(
        f"  try (rewrite ?Cint.id_uint8, ?Cint.id_sint8, ?Cint.id_uint16, ?Cint.id_sint16, ?Cint.id_uint32, ?Cint.id_sint32, ?Cint.id_uint64, ?Cint.id_sint64 in * by ({_CINT_BOUNDS_UNFOLD}; lia));"
    )
    lines.append(f"  {_CINT_BOUNDS_UNFOLD};")
    lines.append("  try lia;")
    if env.used_cbits:
        lines.extend(
            [
                "  try (do 8 (try match goal with",
                '       | |- context[Cbits.land 1 ?x] => match goal with | _ : 0 <= Cbits.land 1 x < 2 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 1 x ltac:(lia)) as H; change (2 ^ 1 - 1) with 1 in H; change (2 ^ 1) with 2 in H end',
                '       | |- context[Cbits.land 3 ?x] => match goal with | _ : 0 <= Cbits.land 3 x < 4 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 2 x ltac:(lia)) as H; change (2 ^ 2 - 1) with 3 in H; change (2 ^ 2) with 4 in H end',
                '       | |- context[Cbits.land 7 ?x] => match goal with | _ : 0 <= Cbits.land 7 x < 8 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 3 x ltac:(lia)) as H; change (2 ^ 3 - 1) with 7 in H; change (2 ^ 3) with 8 in H end',
                '       | |- context[Cbits.land 15 ?x] => match goal with | _ : 0 <= Cbits.land 15 x < 16 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 4 x ltac:(lia)) as H; change (2 ^ 4 - 1) with 15 in H; change (2 ^ 4) with 16 in H end',
                '       | |- context[Cbits.land 31 ?x] => match goal with | _ : 0 <= Cbits.land 31 x < 32 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 5 x ltac:(lia)) as H; change (2 ^ 5 - 1) with 31 in H; change (2 ^ 5) with 32 in H end',
                '       | |- context[Cbits.land 63 ?x] => match goal with | _ : 0 <= Cbits.land 63 x < 64 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 6 x ltac:(lia)) as H; change (2 ^ 6 - 1) with 63 in H; change (2 ^ 6) with 64 in H end',
                '       | |- context[Cbits.land 127 ?x] => match goal with | _ : 0 <= Cbits.land 127 x < 128 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 7 x ltac:(lia)) as H; change (2 ^ 7 - 1) with 127 in H; change (2 ^ 7) with 128 in H end',
                '       | |- context[Cbits.land 255 ?x] => match goal with | _ : 0 <= Cbits.land 255 x < 256 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 8 x ltac:(lia)) as H; change (2 ^ 8 - 1) with 255 in H; change (2 ^ 8) with 256 in H end',
                '       | |- context[Cbits.land 65535 ?x] => match goal with | _ : 0 <= Cbits.land 65535 x < 65536 |- _ => fail 1 | _ => let H := fresh "Hmask" in pose proof (wp_land_mask_ones 16 x ltac:(lia)) as H; change (2 ^ 16 - 1) with 65535 in H; change (2 ^ 16) with 65536 in H end',
                "       | |- context[Cbits.land ?a ?b] => match goal with | _ : 0 <= Cbits.land a b |- _ => fail 1 | _ => pose proof (wp_land_nonneg a b ltac:(lia)) end",
                "       end); lia);",
                "  try (unfold Cbits.land, Cbits.lor, Cbits.lxor, Cbits.lnot, Cbits.lsl, Cbits.lsr, Cbits.bit_test in *;",
                "       rewrite ?Z.shiftl_mul_pow2, ?Z.shiftr_div_pow2 in * by lia;",
                "       try (apply Z.bits_inj'; intros __bi __Hbi;",
                "            rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, ?Z.lnot_spec, ?Z.shiftl_spec, ?Z.shiftr_spec, ?Z.bits_0 in * by lia;",
                "            try destruct (Z.testbit _ _); try destruct (Z.testbit _ _); try reflexivity; try congruence);",
                "       try lia; try (timeout 3 nia));",
            ]
        )
    lines.append("  try lia; try (timeout 3 nia); try congruence.")
    return lines


def _build_tactic_rocq_flocq(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Specialized Cfloat / Cmath / Reals / Flocq strategy."""
    lines = _build_tactic_intro_block(plan, indent="  ")
    lines.append(f"  try ({_CINT_BOUNDS_UNFOLD}; lia);")
    if env.used_floats:
        lines.extend(
            [
                "  try (unfold Cfloat.is_finite_f32, Cfloat.is_finite_f64, Cfloat.F32.t_isFinite, Cfloat.F64.t_isFinite, Cfloat.of_f32, Cfloat.of_f64, Cfloat.F32.t_real, Cfloat.F64.t_real, Cfloat.F32.lt, Cfloat.F64.lt, Cfloat.F32.le, Cfloat.F64.le in *;",
                "       repeat match goal with",
                "       | H : bf_lt ?x ?y |- _ => rewrite wp_bf_lt_iff in H by (try assumption; unfold bf_is_finite; reflexivity)",
                "       | H : ~ bf_lt ?x ?y |- _ => apply wp_bf_not_lt_le in H; [ | try assumption; unfold bf_is_finite; reflexivity | try assumption; unfold bf_is_finite; reflexivity ]",
                "       | H : bf_le ?x ?y |- _ => rewrite wp_bf_le_iff in H by (try assumption; unfold bf_is_finite; reflexivity)",
                "       end;",
                "       try (unfold bf_is_finite; reflexivity);",
                "       cbn [B2R SpecFloat.cond_Zopp Zaux.cond_Zopp] in *;",
                "       repeat match goal with",
                "       | |- context[F2R (Defs.Float radix2 ?m ?e)] =>",
                "           first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ]",
                "       | H : context[F2R (Defs.Float radix2 ?m ?e)] |- _ =>",
                "           first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[(2 ^ ?p)%Z] => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in *",
                "       | H : context[(2 ^ ?p)%Z] |- _ => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in *",
                "       end;",
                "       rewrite ?opp_IZR in *;",
                "       try lra; try assumption);",
            ]
        )
    if env.uses_reals_or_floats:
        lines.extend(
            [
                "  try (unfold Rabs, Rmin, Rmax in *;",
                "       repeat match goal with",
                "       | |- context[Rcase_abs ?r] => destruct (Rcase_abs r)",
                "       | _ : context[Rcase_abs ?r] |- _ => destruct (Rcase_abs r)",
                "       | |- context[Rle_dec ?a ?b] => destruct (Rle_dec a b)",
                "       | _ : context[Rle_dec ?a ?b] |- _ => destruct (Rle_dec a b)",
                "       end;",
                "       rewrite ?opp_IZR, ?plus_IZR, ?mult_IZR in *;",
                "       try lra);",
                "  try lra; try assumption; try congruence; try lia.",
            ]
        )
    else:
        lines.append("  try congruence; try lia.")
    return lines


def _build_tactic_rocq_mem(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Specialized MemAddr / Map.get_set / MemAddr.separated / quantifier instantiation strategy."""
    lines = _build_tactic_intro_block(plan, indent="  ")
    lines.extend(
        _build_stage_b_core_steps(
            env,
            plan,
            include_mem=env.used_memory,
            include_cdiv=False,
            include_zdiv=False,
            include_cbits=False,
            include_floats=False,
            closing_line="  try congruence; try lia.",
        )
    )
    return lines


def _build_tactic_default(env: _SortEnv, plan: _PreamblePlan) -> list[str]:
    """Default backward-compatible two-stage tactic pipeline (Stage A fast baseline + Stage B extended)."""
    unfold_inlined_tac = (
        f"do 2 (try unfold {', '.join(plan.inlined_rocq_names)} in *)" if plan.inlined_rocq_names else "idtac"
    )
    lines: list[str] = [
        "  first [",
        "    (* Stage A: Fast baseline 108/108 WP VC solver (backtracks cleanly if unsolved) *)",
        "    solve [",
        "      intros;",
        "      do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        f"      {unfold_inlined_tac};",
        "      repeat match goal with",
        "      | H : _ /\\ _ |- _ => destruct H",
        "      | H : _ \\/ _ |- _ => destruct H",
        "      | |- _ /\\ _ => split",
        "      | |- _ -> _ => intro",
        "      | |- forall _, _ => intro",
        "      end;",
        "      do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        "      try subst;",
        "      try (rewrite ?Cint.id_uint8, ?Cint.id_sint8, ?Cint.id_uint16, ?Cint.id_sint16, ?Cint.id_uint32, ?Cint.id_sint32, ?Cint.id_uint64, ?Cint.id_sint64 in * by (unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *; lia); unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *; lia);",
        "      try (unfold Cint.to_uint8, Cint.to_sint8, Cint.to_uint16, Cint.to_sint16, Cint.to_uint32, Cint.to_sint32, Cint.to_uint64, Cint.to_sint64, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, CintHelpers.to_uint_w, CintHelpers.to_sint_w, CintHelpers.max_uint_w, CintHelpers.max_sint_w in *; repeat rewrite Z.mod_small in * by lia; lia);",
        *(
            [
                "      try solve [ unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.valid_obj, MemAddr.invalid, MemAddr.included, MemAddr.separated, MemAddr.shift, MemAddr.null, MemAddr.global, Memory.eqmem in *; cbn [MemAddr.base MemAddr.offset] in *; repeat match goal with | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia)) | H : _ /\\ _ |- _ => destruct H end; repeat match goal with | H : context[Map.get (Map.set _ _ _) _] |- _ => first [ rewrite Map.get_set_same in H | rewrite Map.get_set_other in H by (intro Heq; try congruence; injection Heq; intros; lia) ] | |- context[Map.get (Map.set _ _ _) _] => first [ rewrite Map.get_set_same | rewrite Map.get_set_other by (intro Heq; try congruence; injection Heq; intros; lia) ] end; unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *; first [ congruence | lia ] ];",
                "      try solve [ unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.included, MemAddr.separated, MemAddr.shift in *; cbn [MemAddr.base MemAddr.offset] in *; repeat match goal with | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia)) | H : _ /\\ _ |- _ => destruct H | H : MemAddr.mkaddr _ _ = MemAddr.mkaddr _ _ |- _ => injection H; intros; clear H | H : context[Map.get (Map.set ?m ?k ?v) ?k'] |- _ => first [ rewrite Map.get_set_same in H | rewrite Map.get_set_other in H by (intro Heq; try congruence; destruct k, k'; injection Heq; intros; lia) ] | |- context[Map.get (Map.set ?m ?k ?v) ?k'] => first [ rewrite Map.get_set_same | rewrite Map.get_set_other by (intro Heq; try congruence; destruct k, k'; injection Heq; intros; lia) ] end; try (match goal with | H : forall p : MemAddr.addr, _ |- context[Map.get _ ?q] => specialize (H q) end); unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *; first [ congruence | lia ] ];",
            ]
            if env.used_memory
            else []
        ),
        *(
            [
                "      try (unfold Cint.is_sint32, Cint.is_uint32, Cint.max_sint32, Cint.max_uint32 in *; repeat match goal with | H : context[Map.get (Map.set _ _ _) _] |- _ => first [ rewrite Map.get_set_same in H | rewrite Map.get_set_other in H by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ] | |- context[Map.get (Map.set _ _ _) _] => first [ rewrite Map.get_set_same | rewrite Map.get_set_other by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ] end; repeat match goal with | |- context[ComputerDivision.cdiv_safe ?f ?a ?b] => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia | H : context[ComputerDivision.cdiv_safe ?f ?a ?b] |- _ => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia | |- context[ComputerDivision.cmod_safe ?g ?a ?b] => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia | H : context[ComputerDivision.cmod_safe ?g ?a ?b] |- _ => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia end; repeat match goal with | |- context[ComputerDivision.div ?x 2] => match goal with | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1 | _ => pose proof (wp_cdiv_by2 x ltac:(lia)) end | H : context[ComputerDivision.div ?x 2] |- _ => match goal with | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1 | _ => pose proof (wp_cdiv_by2 x ltac:(lia)) end end; repeat match goal with | |- context[ComputerDivision.div ?a ?b] => match goal with | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1 | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia)) end | H : context[ComputerDivision.div ?a ?b] |- _ => match goal with | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1 | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia)) end | |- context[ComputerDivision.cmod ?a ?b] => match goal with | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1 | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia)) end | H : context[ComputerDivision.cmod ?a ?b] |- _ => match goal with | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1 | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia)) end end; repeat match goal with | H : _ /\\ _ |- _ => destruct H end; try lia; try (timeout 3 nia));",
            ]
            if env.used_cdiv
            else []
        ),
        *(
            [
                "      try (unfold Cint.is_sint32, Cint.is_uint32, Cint.max_sint32, Cint.max_uint32 in *; repeat match goal with | |- context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] => first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ] | H : context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] |- _ => first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ] | |- context[EuclideanDivision.smt_emod_safe ?g ?a ?b] => first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ] | H : context[EuclideanDivision.smt_emod_safe ?g ?a ?b] |- _ => first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ] end; repeat match goal with | |- context[Z.div ?x 2] => match goal with | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1 | _ => pose proof (wp_zdiv_by2 x ltac:(lia)) end | H : context[Z.div ?x 2] |- _ => match goal with | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1 | _ => pose proof (wp_zdiv_by2 x ltac:(lia)) end end; repeat match goal with | |- context[Z.div ?a ?b] => match goal with | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1 | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia)) end | |- context[Z.modulo ?a ?b] => match goal with | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1 | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia)) end end; repeat match goal with | H : _ /\\ _ |- _ => destruct H end; try lia; try (timeout 3 nia));",
            ]
            if env.used_zdiv
            else []
        ),
        *(
            [
                "      try (unfold Cint.is_uint32, Cint.is_sint32, Cint.max_uint32, Cint.max_sint32 in *; repeat match goal with | |- context[Cbits.land 7 ?x] => pose proof (wp_land_mask_ones 3 x ltac:(lia)) | |- context[Cbits.land 15 ?x] => pose proof (wp_land_mask_ones 4 x ltac:(lia)) | |- context[Cbits.land 255 ?x] => pose proof (wp_land_mask_ones 8 x ltac:(lia)) | |- context[Cbits.land ?a ?b] => pose proof (wp_land_nonneg a b) end; lia);",
            ]
            if env.used_cbits
            else []
        ),
        *(
            [
                "      try (unfold Cfloat.is_finite_f32, Cfloat.is_finite_f64, Cfloat.F32.t_isFinite, Cfloat.F64.t_isFinite, Cfloat.of_f32, Cfloat.of_f64, Cfloat.F32.t_real, Cfloat.F64.t_real, Cfloat.F32.lt, Cfloat.F64.lt, Cfloat.F32.le, Cfloat.F64.le in *; repeat match goal with | H : bf_lt ?x ?y |- _ => rewrite wp_bf_lt_iff in H by (try assumption; unfold bf_is_finite; reflexivity) | H : ~ bf_lt ?x ?y |- _ => apply wp_bf_not_lt_le in H; [ | try assumption; unfold bf_is_finite; reflexivity | try assumption; unfold bf_is_finite; reflexivity ] | H : bf_le ?x ?y |- _ => rewrite wp_bf_le_iff in H by (try assumption; unfold bf_is_finite; reflexivity) end; try (unfold bf_is_finite; reflexivity); cbn [B2R SpecFloat.cond_Zopp Zaux.cond_Zopp] in *; repeat match goal with | |- context[F2R (Defs.Float radix2 ?m ?e)] => first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ] | H : context[F2R (Defs.Float radix2 ?m ?e)] |- _ => first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ] end; repeat match goal with | |- context[(2 ^ ?p)%Z] => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in * | H : context[(2 ^ ?p)%Z] |- _ => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in * end; rewrite ?opp_IZR in *; try lra; try assumption);",
            ]
            if env.used_floats
            else []
        ),
        "      try (",
        "        try (match goal with | |- (forall _ : Z, _) <-> (?v = 0%Z) => split; [ intro Hall; destruct (Z.eq_dec v 0%Z) as [Hv0 | Hvne]; [ exact Hv0 | match goal with | Hne : (~ (v = 0%Z)) -> exists _ : Z, _ |- _ => destruct (Hne Hvne) as [kw [Hw1 [Hw2 Hw3]]]; exfalso; apply Hw1; apply Hall; lia end ] | intros Hv0 k Hk1 Hk2; match goal with | H0 : (v = 0%Z) -> forall _ : Z, _ |- _ => apply (H0 Hv0 k); lia end ] | |- (?v = 0%Z) <-> (forall _ : Z, _) => split; [ intros Hv0 k Hk1 Hk2; match goal with | H0 : (v = 0%Z) -> forall _ : Z, _ |- _ => apply (H0 Hv0 k); lia end | intro Hall; destruct (Z.eq_dec v 0%Z) as [Hv0 | Hvne]; [ exact Hv0 | match goal with | Hne : (~ (v = 0%Z)) -> exists _ : Z, _ |- _ => destruct (Hne Hvne) as [kw [Hw1 [Hw2 Hw3]]]; exfalso; apply Hw1; apply Hall; lia end ] ] end);",
        "        repeat match goal with | H : (?x = 0%Z) -> _ |- _ => specialize (H ltac:(lia)) | H : (~ (?x = 0%Z)) -> _ |- _ => specialize (H ltac:(lia)) | H : exists _ : Z, _ |- _ => destruct H as [?kw ?Hkw] | H : _ /\\ _ |- _ => destruct H end;",
        f"        try (match goal with | |- context[Map.get (Map.set _ (MemAddr.shift ?a ?idx) _) (MemAddr.shift ?a ?k)] => destruct (Z.eq_dec k idx); [ subst; rewrite Map.get_set_same; try reflexivity; try lia | rewrite Map.get_set_other by ({'rewrite wp_shift_eq_iff; lia' if env.used_memory else 'intro Heq; try congruence; injection Heq; intros; lia'}) ] end);",
        "        repeat match goal with | H : context[Map.get (Map.set _ _ _) _] |- _ => first [ rewrite Map.get_set_same in H | rewrite Map.get_set_other in H by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ] | |- context[Map.get (Map.set _ _ _) _] => first [ rewrite Map.get_set_same | rewrite Map.get_set_other by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ] end;",
        "        try (match goal with | |- context[MemAddr.shift ?a ?k] => assert (k = 0%Z) as __Hk0 by lia; rewrite __Hk0 in *; clear __Hk0; try lia; try congruence end);",
        "        try (match goal with | |- exists _ : Z, _ => first [ solve [ exists 0%Z; repeat split; try reflexivity; try lia; try congruence ] | match goal with | x : Z |- _ => solve [ exists x; repeat split; try reflexivity; try lia; try congruence ] end ] end);",
        "        try (match goal with | H : forall _ : Z, _ |- context[MemAddr.shift _ ?k] => solve [ pose proof (H k) as __Hinst; repeat match goal with | H0 : (?a <= ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : (?a < ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : (?a > ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : _ /\\ _ |- _ => destruct H0 end; try congruence; try lia ] end);",
        "        try (match goal with | Hle : ?k <= ?idx |- context[MemAddr.shift _ ?k] => solve [ destruct (Z.eq_dec k idx); [ subst; try lia; try congruence | match goal with | H : forall _ : Z, _ |- _ => pose proof (H k) as __Hinst; repeat match goal with | H0 : (?a <= ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : (?a < ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : (?a > ?b) -> _ |- _ => specialize (H0 ltac:(lia)) | H0 : _ /\\ _ |- _ => destruct H0 end; try congruence; try lia end ] ] end);",
        "        try congruence; try lia",
        "      );",
        "      try congruence; try lia",
        "    ]",
        "  |",
        "    (* Stage B: Extended VerKer mem*/str* and boolean-reflection solver *)",
        "    intros;",
        "    (* Bounded SMT2 let-binding unfolding so domain terms are visible without DAG blowup *)",
        "    do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        f"    {unfold_inlined_tac};",
        "    repeat match goal with",
        "    | H : _ /\\ _ |- _ => destruct H",
        "    | H : _ \\/ _ |- _ => destruct H",
        "    | |- _ /\\ _ => split",
        "    | |- _ -> _ => intro",
        "    | |- ~ _ => intro",
        "    | |- forall _, _ => intro",
        "    end;",
        "    do 64 (try (timeout 1 match goal with x := _ |- _ => unfold x in *; clear x end));",
        "    try subst;",
    ]
    lines.extend(
        _build_stage_b_core_steps(
            env,
            plan,
            include_mem=env.used_memory,
            include_cdiv=env.used_cdiv,
            include_zdiv=env.used_zdiv,
            include_cbits=env.used_cbits,
            include_floats=env.used_floats,
            closing_line="  ].",
        )
    )
    return lines


def _build_stage_b_core_steps(
    env: _SortEnv,
    plan: _PreamblePlan,
    *,
    include_mem: bool,
    include_cdiv: bool,
    include_zdiv: bool,
    include_cbits: bool,
    include_floats: bool,
    closing_line: str,
) -> list[str]:
    """Build Stage B domain solver steps shared between ``default`` and ``rocq_mem``."""
    tactic_steps: list[str] = []

    # V4: Normalize nested MemAddr.shift (shift p i) j -> shift p (i + j) early before Map/quantifier steps
    if include_mem:
        tactic_steps.append("  try (repeat rewrite MemAddr.shift_shift in *);")

    # V2 Class-3a: Goal-first bounded one-step unfolding for constructive Fixpoint lemmas (e.g. intro_valid_strn_len)
    if plan.unfold_lemma_names:
        for u_lem in plan.unfold_lemma_names:
            tactic_steps.extend(
                [
                    "  try solve [",
                    f"       {_CINT_BOUNDS_UNFOLD};",
                    "       try (repeat match goal with | x : Z |- _ => assert (x = 0%Z) by lia; subst x end);",
                    "       try (match goal with | H : (?a < ?b) -> _ |- _ => specialize (H ltac:(lia)) end);",
                    "       do 2 (try match goal with",
                    f"             | |- context[Cint.to_uint64 ?x] => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia)",
                    f"             | _ : context[Cint.to_uint64 ?x] |- _ => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia)",
                    "             end);",
                    f"       first [ rewrite {u_lem} | symmetry; rewrite {u_lem} ];",
                    "       repeat match goal with | H : ?lhs = ?rhs |- context[?lhs] => rewrite H end;",
                    "       repeat match goal with",
                    "       | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)",
                    "       end; cbn [orb andb];",
                    "       try (match goal with | H : (?a < ?b) -> _ |- _ => specialize (H ltac:(lia)) end);",
                    "       try (match goal with",
                    "            | Hfa : forall _ : Z, _, Heq : Map.get ?m (MemAddr.shift ?a ?k) = ?v |- _ =>",
                    "                exfalso; apply (Hfa k ltac:(lia) ltac:(lia)); exact Heq",
                    "            | Hfa : forall _ : Z, _, Heq : Map.get ?m ?a = ?v |- _ =>",
                    "                exfalso; apply (Hfa 0%Z ltac:(lia) ltac:(lia)); rewrite MemAddr.shift_0; exact Heq",
                    "            end);",
                    "       do 2 (try match goal with",
                    f"             | |- context[Cint.to_uint64 ?x] => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia)",
                    "             end);",
                    "       try congruence; try lia ];",
                ]
            )

    # V2 Class-3b: Goal-first bounded one-step rewrite/specialization for verified-consistent shift-scan equations
    # NOTE: Keep inside `try solve [...]` so we NEVER corrupt `wp_L_strlen` goals when direct arithmetic solves them!
    if plan.rec_hyps:
        for hyp_name, _, _ in plan.rec_hyps:
            tactic_steps.extend(
                [
                    "  try solve [",
                    f"       {_CINT_BOUNDS_UNFOLD};",
                    "       try (repeat match goal with | x : Z |- _ => assert (x = 0%Z) by lia; subst x end);",
                    "       do 2 (try match goal with",
                    f"             | |- context[Cint.to_uint64 ?x] => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia)",
                    f"             | _ : context[Cint.to_uint64 ?x] |- _ => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia)",
                    "             end);",
                    f"       first [ rewrite {hyp_name}; repeat match goal with | H : ?lhs = ?rhs |- context[?lhs] => rewrite H end; "
                    "repeat match goal with | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) end; "
                    "try (match goal with | Hfa : forall _ : Z, _, Heq : Map.get ?m (MemAddr.shift ?a ?k) = ?v |- _ => exfalso; apply (Hfa k ltac:(lia) ltac:(lia)); exact Heq | Hfa : forall _ : Z, _, Heq : Map.get ?m ?a = ?v |- _ => exfalso; apply (Hfa 0%Z ltac:(lia) ltac:(lia)); rewrite MemAddr.shift_0; exact Heq end); "
                    f"do 2 (try match goal with | |- context[Cint.to_uint64 ?x] => rewrite (Cint.id_uint64 x) in * by ({_CINT_BOUNDS_UNFOLD}; timeout 1 lia) end); "
                    "first [ congruence | lia ] "
                    f"| symmetry; rewrite {hyp_name}; repeat match goal with | H : ?lhs = ?rhs |- context[?lhs] => rewrite H end; "
                    "repeat match goal with | |- context[Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) end; "
                    "first [ reflexivity | congruence | lia ] ] ];",
                ]
            )

    # V3: Fast ground-table evaluation & default-guard rewriting
    tactic_steps.extend(_build_v3_ground_table_steps(plan))

    if include_mem:
        tactic_steps.extend(
            [
                "  (* Instantiate chunk predicates on Map.get terms so Cint.id_* sees value bounds *)",
                "  try (do 8 (try match goal with",
                "       | H : forall p : MemAddr.addr, _, _ : context[Map.get _ ?q] |- _ =>",
                "           let Tq := type of q in unify Tq MemAddr.addr;",
                "           let T := type of (H q) in",
                "           match goal with | _ : T |- _ => fail 1 | _ => pose proof (H q) end",
                "       | H : forall p : MemAddr.addr, _ |- context[Map.get _ ?q] =>",
                "           let Tq := type of q in unify Tq MemAddr.addr;",
                "           let T := type of (H q) in",
                "           match goal with | _ : T |- _ => fail 1 | _ => pose proof (H q) end",
                "       end));",
            ]
        )

    # Standalone non-destructive Cint.id_* normalization pass BEFORE memory/quantifier blocks
    cint_bounds_unfold = (
        "unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, "
        "Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.is_uint128, "
        "Cint.is_sint128, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, "
        "Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, Cint.max_uint128, "
        "Cint.max_sint128 in *"
    )
    id_cint_rules = (
        ("to_uint8", "id_uint8"),
        ("to_sint8", "id_sint8"),
        ("to_uint16", "id_uint16"),
        ("to_sint16", "id_sint16"),
        ("to_uint32", "id_uint32"),
        ("to_sint32", "id_sint32"),
        ("to_uint64", "id_uint64"),
        ("to_sint64", "id_sint64"),
        ("to_uint128", "id_uint128"),
        ("to_sint128", "id_sint128"),
    )
    tactic_steps.append("  do 2 (")
    for fn_name, id_lemma in id_cint_rules:
        tactic_steps.extend(
            [
                "    try match goal with",
                f"        | |- context[Cint.{fn_name} ?x] => rewrite (Cint.{id_lemma} x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
                f"        | _ : context[Cint.{fn_name} ?x] |- _ => rewrite (Cint.{id_lemma} x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
                "        end;",
            ]
        )
    tactic_steps.append("    idtac);")

    # Pure integer arithmetic / modular conversion discharge
    tactic_steps.extend(
        [
            f"  try ({cint_bounds_unfold}; lia);",
            "  try (unfold Cint.to_uint8, Cint.to_sint8, Cint.to_uint16, Cint.to_sint16, Cint.to_uint32, Cint.to_sint32, Cint.to_uint64, Cint.to_sint64, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, CintHelpers.to_uint_w, CintHelpers.to_sint_w, CintHelpers.max_uint_w, CintHelpers.max_sint_w in *;",
            "       repeat rewrite Z.mod_small in * by lia; lia);",
        ]
    )

    addr_ord_steps: list[str] = []
    if "addr_le_bool" in env.used_uninterpreted or "addr_lt_bool" in env.used_uninterpreted:
        addr_ord_steps.append(
            "repeat match goal with "
            "| Hbool : forall p q : MemAddr.addr, ?ord p q <-> ?ordb p q = true, H : context[?ordb ?p ?q = true] |- _ => "
            "    tryif constr_eq H Hbool then fail 1 else rewrite <- Hbool in H "
            "| Hbool : forall p q : MemAddr.addr, ?ord p q <-> ?ordb p q = true |- context[?ordb ?p ?q = true] => "
            "    rewrite <- Hbool "
            "| Hbool : forall p q : MemAddr.addr, ?ord p q <-> ?ordb p q = true, H : ?ordb ?p ?q = false |- _ => "
            "    match goal with | _ : ~ ord p q |- _ => fail 1 "
            "    | _ => assert (~ ord p q) by (intro __Hord; apply Hbool in __Hord; rewrite H in __Hord; discriminate) end "
            "end"
        )
    if "addr_le" in env.used_uninterpreted or "addr_lt" in env.used_uninterpreted:
        addr_ord_steps.append(
            "repeat match goal with "
            "| Hdef : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (?ord p q <-> MemAddr.offset p <= MemAddr.offset q), H : context[?ord ?p ?q] |- _ => "
            "    tryif constr_eq H Hdef then fail 1 else rewrite (Hdef p q) in H by (unfold MemAddr.shift, MemAddr.null, MemAddr.global in *; cbn [MemAddr.base MemAddr.offset] in *; lia) "
            "| Hdef : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (?ord p q <-> MemAddr.offset p <= MemAddr.offset q) |- context[?ord ?p ?q] => "
            "    rewrite (Hdef p q) by (unfold MemAddr.shift, MemAddr.null, MemAddr.global in *; cbn [MemAddr.base MemAddr.offset] in *; lia) "
            "| Hdef : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (?ord p q <-> MemAddr.offset p < MemAddr.offset q), H : context[?ord ?p ?q] |- _ => "
            "    tryif constr_eq H Hdef then fail 1 else rewrite (Hdef p q) in H by (unfold MemAddr.shift, MemAddr.null, MemAddr.global in *; cbn [MemAddr.base MemAddr.offset] in *; lia) "
            "| Hdef : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (?ord p q <-> MemAddr.offset p < MemAddr.offset q) |- context[?ord ?p ?q] => "
            "    rewrite (Hdef p q) by (unfold MemAddr.shift, MemAddr.null, MemAddr.global in *; cbn [MemAddr.base MemAddr.offset] in *; lia) "
            "end"
        )
    addr_ord_tac = "; ".join(addr_ord_steps) if addr_ord_steps else "idtac"

    mem_neq_side = (
        "try (rewrite ?MemAddr.shift_shift, ?MemAddr.shift_0 in *; "
        "first [ eapply MemAddr.separated_shift_neq; [ eassumption | lia | lia ] "
        "| eapply MemAddr.separated_shift_neq_sym; [ eassumption | lia | lia ] "
        "| eapply wp_addr_le_shift_neq; [ eassumption | eassumption | lia ] "
        "| (intro __Hsym; symmetry in __Hsym; revert __Hsym; eapply wp_addr_le_shift_neq; [ eassumption | eassumption | lia ]) "
        "| eapply wp_not_addr_le_shift_neq; [ eassumption | eassumption | lia ] "
        "| (intro __Hsym; symmetry in __Hsym; revert __Hsym; eapply wp_not_addr_le_shift_neq; [ eassumption | eassumption | lia ]) ]); "
        "unfold MemAddr.separated, MemAddr.shift, MemAddr.null, MemAddr.global in *; "
        "cbn [MemAddr.base MemAddr.offset] in *; "
        f"{addr_ord_tac}; "
        "intro Heq; try congruence; try (symmetry in Heq; congruence); "
        "try (pose proof (f_equal MemAddr.base Heq); pose proof (f_equal MemAddr.offset Heq)); "
        "try (match goal with | Hdef : forall p q : MemAddr.addr, MemAddr.base p = MemAddr.base q -> (?ord p q <-> MemAddr.offset p <= MemAddr.offset q), Hn : ~ ?ord ?p ?q |- _ => "
        "     pose proof (wp_not_addr_le_neq ord Hdef p q Hn); "
        "     destruct p, q; cbn [MemAddr.base MemAddr.offset] in *; "
        "     match goal with | Hneq : MemAddr.mkaddr _ _ <> MemAddr.mkaddr _ _ |- _ => apply Hneq; f_equal; lia end end); "
        "lia"
    )

    if include_mem:
        tactic_steps.extend(
            [
                "  (* Fast polynomial Map.get/Map.set and valid_rw/valid_rd/wp_addr_le/wp_addr_lt/shift solver *)",
                "  try solve [",
                "       unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.valid_obj, MemAddr.invalid, MemAddr.included, MemAddr.separated, MemAddr.shift, MemAddr.null, MemAddr.global, Memory.eqmem in *;",
                "       cbn [MemAddr.base MemAddr.offset] in *;",
                f"       {addr_ord_tac};",
                "       repeat match goal with",
                "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
                "       | H : _ /\\ _ |- _ => destruct H",
                "       end;",
                "       repeat match goal with",
                "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                f"                 | rewrite Map.get_set_other in H by ({mem_neq_side}) ]",
                "       | |- context[Map.get (Map.set _ _ _) _] =>",
                "           first [ rewrite Map.get_set_same",
                f"                 | rewrite Map.get_set_other by ({mem_neq_side}) ]",
                "       end;",
                "       unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *;",
                "       first [ congruence | lia ] ];",
                "  (* Handle mkaddr equality/disequality, single bounded aliasing split, and chunk predicates *)",
                "  try solve [",
                "       unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.included, MemAddr.separated, MemAddr.shift, MemAddr.null, MemAddr.global in *;",
                "       cbn [MemAddr.base MemAddr.offset] in *;",
                f"       {addr_ord_tac};",
                "       repeat match goal with",
                "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
                "       | H : _ /\\ _ |- _ => destruct H",
                "       | H : MemAddr.mkaddr _ _ = MemAddr.mkaddr _ _ |- _ => injection H; intros; clear H",
                "       | H : context[Map.get (Map.set ?m ?k ?v) ?k'] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                f"                 | rewrite Map.get_set_other in H by ({mem_neq_side}) ]",
                "       | |- context[Map.get (Map.set ?m ?k ?v) ?k'] =>",
                "           first [ rewrite Map.get_set_same",
                f"                 | rewrite Map.get_set_other by ({mem_neq_side}) ]",
                "       end;",
                "       try (match goal with",
                "            | H : context[Map.get (Map.set ?m ?k ?v) ?k'] |- _ =>",
                "                let T := type of k in unify T MemAddr.addr;",
                '                let __Eaddr := fresh "__Eaddr" in',
                "                destruct (MemAddr.addr_eqb k' k) eqn:__Eaddr;",
                "                [ apply MemAddr.addr_eqb_spec in __Eaddr;",
                "                  try (pose proof (f_equal MemAddr.base __Eaddr); pose proof (f_equal MemAddr.offset __Eaddr));",
                "                  rewrite __Eaddr in *; repeat rewrite Map.get_set_same in *",
                "                | assert (k' <> k) as __Hneq by (intro __Heq; apply MemAddr.addr_eqb_spec in __Heq; rewrite __Eaddr in __Heq; discriminate);",
                "                  repeat rewrite Map.get_set_other in * by exact __Hneq ]",
                "            | |- context[Map.get (Map.set ?m ?k ?v) ?k'] =>",
                "                let T := type of k in unify T MemAddr.addr;",
                '                let __Eaddr := fresh "__Eaddr" in',
                "                destruct (MemAddr.addr_eqb k' k) eqn:__Eaddr;",
                "                [ apply MemAddr.addr_eqb_spec in __Eaddr;",
                "                  try (pose proof (f_equal MemAddr.base __Eaddr); pose proof (f_equal MemAddr.offset __Eaddr));",
                "                  rewrite __Eaddr in *; repeat rewrite Map.get_set_same in *",
                "                | assert (k' <> k) as __Hneq by (intro __Heq; apply MemAddr.addr_eqb_spec in __Heq; rewrite __Eaddr in __Heq; discriminate);",
                "                  repeat rewrite Map.get_set_other in * by exact __Hneq ]",
                "            end);",
                "       try (match goal with",
                "            | H : forall p : MemAddr.addr, _ |- context[Map.get _ ?q] =>",
                "                let Tq := type of q in unify Tq MemAddr.addr; pose proof (H q)",
                "            end);",
                "       unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *;",
                "       first [ congruence | lia ] ];",
            ]
        )

    if include_cdiv:
        tactic_steps.extend(
            [
                "  try (unfold Cint.is_sint32, Cint.is_uint32, Cint.max_sint32, Cint.max_uint32 in *;",
                "       repeat match goal with",
                "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                "                 | rewrite Map.get_set_other in H by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
                "       | |- context[Map.get (Map.set _ _ _) _] =>",
                "           first [ rewrite Map.get_set_same",
                "                 | rewrite Map.get_set_other by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.cdiv_safe ?f ?a ?b] => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia",
                "       | H : context[ComputerDivision.cdiv_safe ?f ?a ?b] |- _ => rewrite (ComputerDivision.cdiv_safe_nz f a b) in * by lia",
                "       | |- context[ComputerDivision.cmod_safe ?g ?a ?b] => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia",
                "       | H : context[ComputerDivision.cmod_safe ?g ?a ?b] |- _ => rewrite (ComputerDivision.cmod_safe_nz g a b) in * by lia",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.div ?x 2] =>",
                "           match goal with",
                "           | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.div ?x 2] |- _ =>",
                "           match goal with",
                "           | H0 : 2 * ComputerDivision.div x 2 <= x /\\ x <= 2 * ComputerDivision.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with",
                "       | |- context[ComputerDivision.div ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.div ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | |- context[ComputerDivision.cmod ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[ComputerDivision.cmod ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= ComputerDivision.cmod a b < b /\\ ComputerDivision.div a b * b + ComputerDivision.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with | H : _ /\\ _ |- _ => destruct H end;",
                "       try lia; try (timeout 3 nia));",
            ]
        )

    if include_zdiv:
        tactic_steps.extend(
            [
                "  try (unfold Cint.is_sint32, Cint.is_uint32, Cint.max_sint32, Cint.max_uint32 in *;",
                "       repeat match goal with",
                "       | |- context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] =>",
                "           first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ]",
                "       | H : context[EuclideanDivision.smt_ediv_safe ?f ?a ?b] |- _ =>",
                "           first [ rewrite (EuclideanDivision.smt_ediv_safe_pos f a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_ediv_safe_nz f a b) in * by lia; try rewrite (EuclideanDivision.smt_ediv_neg a b) in * by lia) ]",
                "       | |- context[EuclideanDivision.smt_emod_safe ?g ?a ?b] =>",
                "           first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ]",
                "       | H : context[EuclideanDivision.smt_emod_safe ?g ?a ?b] |- _ =>",
                "           first [ rewrite (EuclideanDivision.smt_emod_safe_pos g a b) in * by lia",
                "                 | (rewrite (EuclideanDivision.smt_emod_safe_nz g a b) in * by lia; try rewrite (EuclideanDivision.smt_emod_neg a b) in * by lia) ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[Z.div ?x 2] =>",
                "           match goal with",
                "           | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_by2 x ltac:(lia))",
                "           end",
                "       | H : context[Z.div ?x 2] |- _ =>",
                "           match goal with",
                "           | H0 : 2 * Z.div x 2 <= x /\\ x <= 2 * Z.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_by2 x ltac:(lia))",
                "           end",
                "       | |- context[Z.div ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | |- context[Z.modulo ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Z.div a b <= a /\\ _ |- _ => fail 1",
                "           | _ => pose proof (wp_zdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with | H : _ /\\ _ |- _ => destruct H end;",
                "       try lia; try (timeout 3 nia));",
            ]
        )

    if include_cbits:
        tactic_steps.extend(
            [
                "  try (unfold Cint.is_uint32, Cint.is_sint32, Cint.max_uint32, Cint.max_sint32 in *;",
                "       repeat match goal with",
                "       | |- context[Cbits.land 7 ?x] => pose proof (wp_land_mask_ones 3 x ltac:(lia))",
                "       | |- context[Cbits.land 15 ?x] => pose proof (wp_land_mask_ones 4 x ltac:(lia))",
                "       | |- context[Cbits.land 255 ?x] => pose proof (wp_land_mask_ones 8 x ltac:(lia))",
                "       | |- context[Cbits.land ?a ?b] => pose proof (wp_land_nonneg a b)",
                "       end; lia);",
            ]
        )

    if include_floats:
        tactic_steps.extend(
            [
                "  try (unfold Cfloat.is_finite_f32, Cfloat.is_finite_f64, Cfloat.F32.t_isFinite, Cfloat.F64.t_isFinite, Cfloat.of_f32, Cfloat.of_f64, Cfloat.F32.t_real, Cfloat.F64.t_real, Cfloat.F32.lt, Cfloat.F64.lt, Cfloat.F32.le, Cfloat.F64.le in *;",
                "       repeat match goal with",
                "       | H : bf_lt ?x ?y |- _ => rewrite wp_bf_lt_iff in H by (try assumption; unfold bf_is_finite; reflexivity)",
                "       | H : ~ bf_lt ?x ?y |- _ => apply wp_bf_not_lt_le in H; [ | try assumption; unfold bf_is_finite; reflexivity | try assumption; unfold bf_is_finite; reflexivity ]",
                "       | H : bf_le ?x ?y |- _ => rewrite wp_bf_le_iff in H by (try assumption; unfold bf_is_finite; reflexivity)",
                "       end;",
                "       try (unfold bf_is_finite; reflexivity);",
                "       cbn [B2R SpecFloat.cond_Zopp Zaux.cond_Zopp] in *;",
                "       repeat match goal with",
                "       | |- context[F2R (Defs.Float radix2 ?m ?e)] =>",
                "           first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ]",
                "       | H : context[F2R (Defs.Float radix2 ?m ?e)] |- _ =>",
                "           first [ rewrite (wp_F2R_neg m e ltac:(lia)) in * | rewrite (wp_F2R_nonneg m e ltac:(lia)) in * ]",
                "       end;",
                "       repeat match goal with",
                "       | |- context[(2 ^ ?p)%Z] => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in *",
                "       | H : context[(2 ^ ?p)%Z] |- _ => let v := eval vm_compute in (2 ^ p)%Z in change (2 ^ p)%Z with v in *",
                "       end;",
                "       rewrite ?opp_IZR in *;",
                "       try lra; try assumption);",
            ]
        )

    # Quantified loop invariant / array element discharge (non-branching explosion!)
    shift_neq_tac = (
        f"try (rewrite wp_shift_eq_iff; lia); {mem_neq_side}"
        if env.used_memory
        else "intro Heq; try congruence; injection Heq; intros; lia"
    )
    shift_eq_replace = (
        "try (replace (MemAddr.shift a k) with (MemAddr.shift a idx) in * by (apply wp_shift_congr; lia)); "
        if env.used_memory
        else ""
    )
    step3_neq_tac = (
        "rewrite wp_shift_eq_iff; lia" if env.used_memory else "intro Heq; try congruence; injection Heq; intros; lia"
    )
    shift_eq_close_tac = (
        "try match goal with\n"
        "                  | Hc : Map.get ?m1 (MemAddr.shift ?a ?k1) = Map.get ?m2 (MemAddr.shift ?b ?k2) |-\n"
        "                         Map.get ?m1 (MemAddr.shift ?a ?j1) = Map.get ?m2 (MemAddr.shift ?b ?j2) =>\n"
        "                      replace (MemAddr.shift a j1) with (MemAddr.shift a k1) by (apply wp_shift_congr; lia);\n"
        "                      replace (MemAddr.shift b j2) with (MemAddr.shift b k2) by (apply wp_shift_congr; lia);\n"
        "                      exact Hc\n"
        "                  | Hc : Map.get ?m1 (MemAddr.shift ?a ?k1) = Map.get ?m2 (MemAddr.shift ?b ?k2) |-\n"
        "                         Map.get ?m2 (MemAddr.shift ?b ?j2) = Map.get ?m1 (MemAddr.shift ?a ?j1) =>\n"
        "                      replace (MemAddr.shift a j1) with (MemAddr.shift a k1) by (apply wp_shift_congr; lia);\n"
        "                      replace (MemAddr.shift b j2) with (MemAddr.shift b k2) by (apply wp_shift_congr; lia);\n"
        "                      symmetry; exact Hc\n"
        "                  | Hc : Map.get ?m (MemAddr.shift ?a ?k1) = ?v |-\n"
        "                         Map.get ?m (MemAddr.shift ?a ?j1) = ?w =>\n"
        "                      replace (MemAddr.shift a j1) with (MemAddr.shift a k1) by (apply wp_shift_congr; lia);\n"
        "                      rewrite Hc; try reflexivity; try lia; try congruence\n"
        "                  | Hc : ?v = Map.get ?m (MemAddr.shift ?a ?k1) |-\n"
        "                         ?w = Map.get ?m (MemAddr.shift ?a ?j1) =>\n"
        "                      replace (MemAddr.shift a j1) with (MemAddr.shift a k1) by (apply wp_shift_congr; lia);\n"
        "                      rewrite <- Hc; try reflexivity; try lia; try congruence\n"
        "                  | |- Map.get ?m (MemAddr.shift ?a ?j1) = Map.get ?m (MemAddr.shift ?a ?j2) =>\n"
        "                      f_equal; apply wp_shift_congr; lia\n"
        "                  end"
        if env.used_memory
        else "idtac"
    )
    spec_inst_hyps = (
        "repeat match goal with\n"
        "                  | H0 : (?a <= ?b) -> _ |- _ => specialize (H0 ltac:(lia))\n"
        "                  | H0 : (?a < ?b) -> _ |- _ => specialize (H0 ltac:(lia))\n"
        "                  | H0 : (?a > ?b) -> _ |- _ => specialize (H0 ltac:(lia))\n"
        "                  | H0 : (?a >= ?b) -> _ |- _ => specialize (H0 ltac:(lia))\n"
        "                  | H0 : (?a = ?b) -> _ |- _ => specialize (H0 ltac:(first [ reflexivity | lia | congruence ]))\n"
        "                  | H0 : (~ (?a = ?b)) -> _ |- _ => specialize (H0 ltac:(first [ lia | congruence ]))\n"
        "                  | H0 : (_ /\\ _) -> _ |- _ => specialize (H0 ltac:(repeat split; lia))\n"
        "                  | H0 : _ /\\ _ |- _ => destruct H0\n"
        "                  end"
    )
    exists_close_tac = (
        "repeat split; try assumption; "
        "rewrite ?MemAddr.shift_0 in *; "
        f"{cint_bounds_unfold}; "
        "repeat rewrite Map.get_set_same in *; "
        "try assumption; try reflexivity; try lia; try congruence; "
        "try (unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.shift in *; cbn [MemAddr.base MemAddr.offset] in *; "
        "     repeat match goal with | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia)) | H : _ /\\ _ |- _ => destruct H end; "
        "     intros; lia); "
        "try (intros ?k ?Hk1 ?Hk2; match goal with | H : forall _ : Z, _ |- _ => apply (H k); lia end)"
    )
    tactic_steps.extend(
        [
            "  (* Quantified array / loop invariant solver *)",
            "  try (",
            "       unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.valid_obj, MemAddr.invalid, MemAddr.included, MemAddr.separated in *;",
            f"       {addr_ord_tac};",
            "       (* Step 1: Discharge biconditional goals (e.g., memcmp diff = 0 <-> forall k, ...) *)",
            "       try (match goal with",
            "            | |- (forall _ : Z, _) <-> (?v = 0%Z) =>",
            "                split;",
            "                [ intro Hall; destruct (Z.eq_dec v 0%Z) as [Hv0 | Hvne];",
            "                  [ exact Hv0",
            "                  | match goal with",
            "                    | Hne : (~ (v = 0%Z)) -> exists _ : Z, _ |- _ =>",
            "                        destruct (Hne Hvne) as [kw [Hw1 [Hw2 Hw3]]];",
            "                        exfalso; apply Hw1; apply Hall; lia",
            "                    end ]",
            "                | intros Hv0 k Hk1 Hk2;",
            "                  match goal with",
            "                  | H0 : (v = 0%Z) -> forall _ : Z, _ |- _ => apply (H0 Hv0 k); lia",
            "                  end ]",
            "            | |- (?v = 0%Z) <-> (forall _ : Z, _) =>",
            "                split;",
            "                [ intros Hv0 k Hk1 Hk2;",
            "                  match goal with",
            "                  | H0 : (v = 0%Z) -> forall _ : Z, _ |- _ => apply (H0 Hv0 k); lia",
            "                  end",
            "                | intro Hall; destruct (Z.eq_dec v 0%Z) as [Hv0 | Hvne];",
            "                  [ exact Hv0",
            "                  | match goal with",
            "                    | Hne : (~ (v = 0%Z)) -> exists _ : Z, _ |- _ =>",
            "                        destruct (Hne Hvne) as [kw [Hw1 [Hw2 Hw3]]];",
            "                        exfalso; apply Hw1; apply Hall; lia",
            "                    end ] ]",
            "            end);",
            "       (* Step 2: Specialize guarded conditional hypotheses and unpack existentials *)",
            "       repeat match goal with",
            "       | H : (?x = 0%Z) -> _ |- _ => specialize (H ltac:(lia))",
            "       | H : (~ (?x = 0%Z)) -> _ |- _ => specialize (H ltac:(lia))",
            "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
            "       | H : exists _ : Z, _ |- _ => destruct H as [?kw ?Hkw]",
            "       | H : _ /\\ _ |- _ => destruct H",
            "       end;",
            "       (* Step 3: Simplify Map.get / Map.set, handle k = idx (falling through to Step 6), and single aliasing split *)",
            "       try (repeat rewrite MemAddr.shift_shift in *);",
            "       try (match goal with",
            "            | Hsep : MemAddr.separated (MemAddr.shift ?a 0%Z) ?la (MemAddr.shift ?b 0%Z) ?lb |- _ =>",
            "                rewrite !MemAddr.shift_0 in Hsep",
            "            end);",
            "       (* Fast Map.get (Map.set m (shift a idx) v) (shift a k) when k = idx via lia (e.g. memmove_assert) *)",
            "       try (repeat match goal with",
            "            | |- context[Map.get (Map.set ?m (MemAddr.shift ?a ?idx) ?v) (MemAddr.shift ?a ?k)] =>",
            "                tryif constr_eq k idx then rewrite Map.get_set_same",
            "                else (replace (MemAddr.shift a k) with (MemAddr.shift a idx) by (apply wp_shift_congr; lia); rewrite Map.get_set_same)",
            "            | H : context[Map.get (Map.set ?m (MemAddr.shift ?a ?idx) ?v) (MemAddr.shift ?a ?k)] |- _ =>",
            "                tryif constr_eq k idx then rewrite Map.get_set_same in H",
            "                else (replace (MemAddr.shift a k) with (MemAddr.shift a idx) in H by (apply wp_shift_congr; lia); rewrite Map.get_set_same in H)",
            "            end);",
            "       (* Fast shift-address congruence for Map.get (Map.set m (shift a idx) (Map.get m (shift b idx))) (shift b k) when k = idx *)",
            "       try (match goal with",
            "            | |- Map.get (Map.set ?m (MemAddr.shift ?a ?idx) (Map.get ?m (MemAddr.shift ?b ?idx))) (MemAddr.shift ?b ?k) = Map.get ?m (MemAddr.shift ?b ?idx) =>",
            "                replace (MemAddr.shift b k) with (MemAddr.shift b idx) by (apply wp_shift_congr; lia);",
            "                destruct (MemAddr.addr_eqb (MemAddr.shift b idx) (MemAddr.shift a idx)) eqn:__Eab;",
            "                [ apply MemAddr.addr_eqb_spec in __Eab; rewrite __Eab; rewrite Map.get_set_same; reflexivity",
            "                | rewrite Map.get_set_other by (intro __Heq; apply MemAddr.addr_eqb_spec in __Heq; rewrite __Eab in __Heq; discriminate); reflexivity ]",
            "            end);",
            "       try (match goal with",
            "            | H : context[Map.get (Map.set _ (MemAddr.shift ?a ?idx) _) (MemAddr.shift ?a ?k)] |- _ =>",
            f"                destruct (Z.eq_dec k idx); [ try subst; {shift_eq_replace}repeat rewrite Map.get_set_same in *; try reflexivity; try lia | repeat rewrite Map.get_set_other in * by ({step3_neq_tac}) ]",
            "            | |- context[Map.get (Map.set _ (MemAddr.shift ?a ?idx) _) (MemAddr.shift ?a ?k)] =>",
            f"                destruct (Z.eq_dec k idx); [ try subst; {shift_eq_replace}repeat rewrite Map.get_set_same in *; try reflexivity; try lia | repeat rewrite Map.get_set_other in * by ({step3_neq_tac}) ]",
            "            end);",
            "       repeat match goal with",
            "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
            "           first [ rewrite Map.get_set_same in H",
            f"                 | timeout 1 (rewrite Map.get_set_other in H by ({shift_neq_tac})) ]",
            "       | |- context[Map.get (Map.set _ _ _) _] =>",
            "           first [ rewrite Map.get_set_same",
            f"                 | timeout 1 (rewrite Map.get_set_other by ({shift_neq_tac})) ]",
            "       end;",
            "       try (match goal with",
            "            | H : context[Map.get (Map.set ?m ?k ?v) ?k'] |- _ =>",
            "                let T := type of k in unify T MemAddr.addr;",
            '                let __Eaddr := fresh "__Eaddr" in',
            "                destruct (MemAddr.addr_eqb k' k) eqn:__Eaddr;",
            "                [ apply MemAddr.addr_eqb_spec in __Eaddr;",
            "                  try (pose proof (f_equal MemAddr.base __Eaddr); pose proof (f_equal MemAddr.offset __Eaddr));",
            "                  rewrite __Eaddr in *; repeat rewrite Map.get_set_same in *",
            "                | assert (k' <> k) as __Hneq by (intro __Heq; apply MemAddr.addr_eqb_spec in __Heq; rewrite __Eaddr in __Heq; discriminate);",
            "                  repeat rewrite Map.get_set_other in * by exact __Hneq ]",
            "            | |- context[Map.get (Map.set ?m ?k ?v) ?k'] =>",
            "                let T := type of k in unify T MemAddr.addr;",
            '                let __Eaddr := fresh "__Eaddr" in',
            "                destruct (MemAddr.addr_eqb k' k) eqn:__Eaddr;",
            "                [ apply MemAddr.addr_eqb_spec in __Eaddr;",
            "                  try (pose proof (f_equal MemAddr.base __Eaddr); pose proof (f_equal MemAddr.offset __Eaddr));",
            "                  rewrite __Eaddr in *; repeat rewrite Map.get_set_same in *",
            "                | assert (k' <> k) as __Hneq by (intro __Heq; apply MemAddr.addr_eqb_spec in __Heq; rewrite __Eaddr in __Heq; discriminate);",
            "                  repeat rewrite Map.get_set_other in * by exact __Hneq ]",
            "            end);",
            "       (* Step 4: Normalize forced zero index in MemAddr.shift (e.g., 0 <= k <= 0) *)",
            "       try (match goal with",
            "            | |- context[MemAddr.shift ?a ?k] =>",
            "                assert (k = 0%Z) as __Hk0 by lia; rewrite __Hk0 in *; clear __Hk0; try lia; try congruence",
            "            | _ : context[MemAddr.shift ?a ?k] |- _ =>",
            "                assert (k = 0%Z) as __Hk0 by lia; rewrite __Hk0 in *; clear __Hk0; try lia; try congruence",
            "            end);",
            "       (* Step 5: Discharge existential and valid_strn disjunctive-existential goals *)",
            "       try (match goal with",
            "            | |- _ \\/ exists _ : Z, _ =>",
            f"                first [ solve [ left; {exists_close_tac} ]",
            f"                      | solve [ right; exists 0%Z; {exists_close_tac} ]",
            "                      | match goal with",
            "                        | Himp : (?x < ?y) -> _ |- _ =>",
            "                            solve [ destruct (Z.lt_ge_cases x y);",
            f"                                    [ specialize (Himp ltac:(lia)); right; exists x; {exists_close_tac}",
            f"                                    | left; {exists_close_tac} ] ]",
            "                        end",
            "                      | match goal with",
            f"                        | x : Z |- _ => solve [ right; exists x; {exists_close_tac} ]",
            "                        end ]",
            "            | |- exists _ : Z, _ =>",
            f"                first [ solve [ exists 0%Z; {exists_close_tac} ]",
            f"                      | solve [ exists 1%Z; {exists_close_tac} ]",
            "                      | match goal with",
            f"                        | x : Z |- _ => solve [ exists x; {exists_close_tac} ]",
            "                        end",
            "                      | match goal with",
            f"                        | _ : context[MemAddr.shift _ ?e] |- _ => solve [ exists e; {exists_close_tac} ]",
            "                        end",
            "                      | match goal with",
            f"                        | |- context[MemAddr.shift _ ?e] => solve [ exists e; {exists_close_tac} ]",
            "                        end",
            "                      | match goal with",
            f"                        | _ : context[(?a - 1)%Z] |- _ => solve [ exists (a - 1)%Z; {exists_close_tac} ]",
            "                        end",
            "                      | match goal with",
            f"                        | _ : context[(?a + 1)%Z] |- _ => solve [ exists (a + 1)%Z; {exists_close_tac} ]",
            "                        end ]",
            "            end);",
            "       (* Step 5b: Derive string/array first-mismatch lower bound hi <= idx from forall (< hi -> <> v) + (= v) *)",
            f"       {cint_bounds_unfold};",
            "       try (do 4 (try match goal with",
            "            | Hfa : forall _ : Z, _, Heq : Map.get ?m (MemAddr.shift ?a ?idx) = ?v |- _ =>",
            "                let T := type of (Hfa idx) in",
            "                match T with",
            "                | (_ <= idx) -> (idx < ?hi) -> ~ (Map.get ?m (MemAddr.shift ?a idx) = ?v) =>",
            "                    tryif (assert (hi <= idx) by lia) then fail else",
            "                    assert (hi <= idx) by (destruct (Z.lt_ge_cases idx hi); [ exfalso; apply (Hfa idx ltac:(lia) ltac:(lia)); exact Heq | lia ])",
            "                | (_ <= idx) -> (idx < ?hi) -> (Map.get ?m (MemAddr.shift ?a idx) <> ?v) =>",
            "                    tryif (assert (hi <= idx) by lia) then fail else",
            "                    assert (hi <= idx) by (destruct (Z.lt_ge_cases idx hi); [ exfalso; apply (Hfa idx ltac:(lia) ltac:(lia)); exact Heq | lia ])",
            "                end",
            "            end));",
            "       (* V4 Step 5c: Strict witness separation (idx <> cur when m[a+idx]=v and m[a+cur]<>v, or m[a+i]<>m[a] -> i<>0) + Cint.id_uint64 *)",
            "       try (match goal with",
            "            | Hfa : forall _ : Z, _, Heq : Map.get ?m ?a = ?v |- _ =>",
            "                let T := type of (Hfa 0%Z) in",
            "                match T with",
            "                | (_ <= 0%Z) -> (0%Z < ?hi) -> ~ (Map.get ?m (MemAddr.shift ?a 0%Z) = ?v) =>",
            "                    tryif (assert (hi <= 0%Z) by lia) then fail else",
            "                    assert (hi <= 0%Z) by (destruct (Z.lt_ge_cases 0%Z hi); [ exfalso; apply (Hfa 0%Z ltac:(lia) ltac:(lia)); rewrite MemAddr.shift_0; exact Heq | lia ])",
            "                | (_ <= 0%Z) -> (0%Z < ?hi) -> (Map.get ?m (MemAddr.shift ?a 0%Z) <> ?v) =>",
            "                    tryif (assert (hi <= 0%Z) by lia) then fail else",
            "                    assert (hi <= 0%Z) by (destruct (Z.lt_ge_cases 0%Z hi); [ exfalso; apply (Hfa 0%Z ltac:(lia) ltac:(lia)); rewrite MemAddr.shift_0; exact Heq | lia ])",
            "                end",
            "            end);",
            "       try (do 6 (try match goal with",
            "            | Heq : Map.get ?m (MemAddr.shift ?a ?idx) = ?v, Hne : ~ (Map.get ?m (MemAddr.shift ?a ?cur) = ?v) |- _ =>",
            "                tryif (assert (idx <> cur) by lia) then fail else",
            "                assert (idx <> cur) by (intro __Heq_idx; rewrite __Heq_idx in Heq; exact (Hne Heq))",
            "            | Heq : Map.get ?m (MemAddr.shift ?a ?idx) = ?v, Hne : Map.get ?m (MemAddr.shift ?a ?cur) <> ?v |- _ =>",
            "                tryif (assert (idx <> cur) by lia) then fail else",
            "                assert (idx <> cur) by (intro __Heq_idx; rewrite __Heq_idx in Heq; exact (Hne Heq))",
            "            | Hne : Map.get ?m (MemAddr.shift ?a ?idx) <> Map.get ?m ?a |- _ =>",
            "                tryif (assert (idx <> 0%Z) by lia) then fail else",
            "                assert (idx <> 0%Z) by (intro __Heq_idx; rewrite __Heq_idx, MemAddr.shift_0 in Hne; exact (Hne eq_refl))",
            "            | Hne : ~ (Map.get ?m (MemAddr.shift ?a ?idx) = Map.get ?m ?a) |- _ =>",
            "                tryif (assert (idx <> 0%Z) by lia) then fail else",
            "                assert (idx <> 0%Z) by (intro __Heq_idx; rewrite __Heq_idx, MemAddr.shift_0 in Hne; exact (Hne eq_refl))",
            "            | Hne : Map.get ?m ?a <> Map.get ?m (MemAddr.shift ?a ?idx) |- _ =>",
            "                tryif (assert (idx <> 0%Z) by lia) then fail else",
            "                assert (idx <> 0%Z) by (intro __Heq_idx; rewrite __Heq_idx, MemAddr.shift_0 in Hne; exact (Hne eq_refl))",
            "            end));",
            "       try (do 2 (try match goal with",
            f"            | |- context[Cint.to_uint64 ?x] => rewrite (Cint.id_uint64 x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
            f"            | _ : context[Cint.to_uint64 ?x] |- _ => rewrite (Cint.id_uint64 x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
            f"            | |- context[Cint.to_uint32 ?x] => rewrite (Cint.id_uint32 x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
            f"            | _ : context[Cint.to_uint32 ?x] |- _ => rewrite (Cint.id_uint32 x) in * by ({cint_bounds_unfold}; timeout 1 lia)",
            "            end));",
            "       try (rewrite ?MemAddr.shift_0 in *; first [ assumption | contradiction | congruence | lia ]);",
            f"       try solve [ {shift_eq_close_tac} ];",
            "       try solve [ unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.shift in *; cbn [MemAddr.base MemAddr.offset] in *; repeat match goal with | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia)) | H : _ /\\ _ |- _ => destruct H end; intros; lia ];",
            "       (* V4 Step 5d: Valid subrange discharging via MemAddr.valid_{rw,rd}_shift_subrange *)",
            "       try (match goal with",
            "            | H : MemAddr.valid_rw ?m ?p ?n |- MemAddr.valid_rw ?m (MemAddr.shift ?p ?i) ?k =>",
            "                solve [ eapply MemAddr.valid_rw_shift_subrange; [ exact H | lia | lia | lia ] ]",
            "            | H : MemAddr.valid_rd ?m ?p ?n |- MemAddr.valid_rd ?m (MemAddr.shift ?p ?i) ?k =>",
            "                solve [ eapply MemAddr.valid_rd_shift_subrange; [ exact H | lia | lia | lia ] ]",
            "            | H : MemAddr.valid_rw ?m ?p ?n |- MemAddr.valid_rd ?m (MemAddr.shift ?p ?i) ?k =>",
            "                solve [ apply MemAddr.valid_rw_rd; eapply MemAddr.valid_rw_shift_subrange; [ exact H | lia | lia | lia ] ]",
            "            end);",
            "       repeat match goal with",
            "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
            "       | |- (?n > 0) -> _ => intro",
            "       | H : _ /\\ _ |- _ => destruct H",
            "       | |- _ /\\ _ => split",
            "       end;",
            "       (* Step 6: Backtracking forall specialization across goal/hyp shift indices and Z vars (incl. |- False) *)",
            "       try (match goal with",
            "            | H : forall _ : Z, _ |- context[MemAddr.shift _ ?k] =>",
            "                solve [",
            "                  pose proof (H k) as __Hspec;",
            f"                  {spec_inst_hyps};",
            "                  try (match goal with",
            "                       | Hneq : ~ (?x = ?x) |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ?x <> ?x |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ~ (?x = ?y) |- _ => exfalso; apply Hneq; try reflexivity; f_equal; lia",
            "                       end);",
            f"                  {shift_eq_close_tac};",
            "                  try congruence; try lia",
            "                ]",
            "            | H : forall _ : Z, _, _ : context[MemAddr.shift _ ?e] |- _ =>",
            "                solve [",
            "                  pose proof (H e) as __Hspec;",
            f"                  {spec_inst_hyps};",
            "                  try (match goal with",
            "                       | Hneq : ~ (?x = ?x) |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ?x <> ?x |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ~ (?x = ?y) |- _ => exfalso; apply Hneq; try reflexivity; f_equal; lia",
            "                       end);",
            f"                  {shift_eq_close_tac};",
            "                  try congruence; try lia",
            "                ]",
            "            | H : forall _ : Z, _, x : Z |- _ =>",
            "                solve [",
            "                  pose proof (H x) as __Hspec;",
            f"                  {spec_inst_hyps};",
            "                  try (match goal with",
            "                       | Hneq : ~ (?x = ?x) |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ?x <> ?x |- _ => exfalso; exact (Hneq eq_refl)",
            "                       | Hneq : ~ (?x = ?y) |- _ => exfalso; apply Hneq; try reflexivity; f_equal; lia",
            "                       end);",
            f"                  {shift_eq_close_tac};",
            "                  try congruence; try lia",
            "                ]",
            "            end);",
            f"       {shift_eq_close_tac};",
            "       (* Step 7: Generalized boundary split Z.eq_dec k e for hypothesis MemAddr.shift a e (incl. |- False) *)",
            "       try (match goal with",
            "            | Hcur : ~ (Map.get ?m (MemAddr.shift ?a ?e) = ?v), Htgt : Map.get ?m (MemAddr.shift ?a ?k) = ?v |- False =>",
            "                tryif constr_eq k e then (apply Hcur; exact Htgt) else",
            "                solve [",
            "                  destruct (Z.eq_dec k e);",
            "                  [ apply Hcur; "
            + ("replace (MemAddr.shift a e) with (MemAddr.shift a k) by (apply wp_shift_congr; lia); " if env.used_memory else "")
            + "exact Htgt",
            "                  | match goal with",
            "                    | H : forall _ : Z, _ |- _ =>",
            "                        pose proof (H k) as __Hinst;",
            f"                        {spec_inst_hyps}; try (apply __Hinst; exact Htgt); try contradiction; try congruence; try lia",
            "                    end ]",
            "                ]",
            "            | Hcur : Map.get ?m (MemAddr.shift ?a ?e) <> Map.get ?m (MemAddr.shift ?a ?k), Hfa : forall _ : Z, _ |- False =>",
            "                tryif constr_eq k e then (apply Hcur; reflexivity) else",
            "                solve [",
            "                  destruct (Z.eq_dec k e);",
            "                  [ apply Hcur; "
            + ("replace (MemAddr.shift a e) with (MemAddr.shift a k) by (apply wp_shift_congr; lia); " if env.used_memory else "")
            + "reflexivity",
            "                  | pose proof (Hfa k) as __Hinst;",
            f"                    {spec_inst_hyps}; try (apply __Hinst; reflexivity); try contradiction; try congruence; try lia ]",
            "                ]",
            "            | Hcur : ~ (_ (Map.get ?m (MemAddr.shift ?a ?e)) = ?v), Hfa : forall _ : Z, _ |- False =>",
            "                match goal with",
            "                | k : Z |- _ =>",
            "                    tryif constr_eq k e then fail 1 else",
            "                    solve [",
            "                      destruct (Z.eq_dec k e);",
            "                      [ apply Hcur; "
            + ("replace (MemAddr.shift a e) with (MemAddr.shift a k) by (apply wp_shift_congr; lia); " if env.used_memory else "")
            + "try reflexivity; try congruence; try lia",
            "                      | pose proof (Hfa k) as __Hinst;",
            f"                        {spec_inst_hyps}; try (apply __Hinst; reflexivity); try contradiction; try congruence; try lia ]",
            "                    ]",
            "                end",
            "            | _ : context[MemAddr.shift ?a ?e] |- context[MemAddr.shift ?a ?k] =>",
            "                tryif constr_eq k e then fail 1 else",
            "                solve [",
            "                  destruct (Z.eq_dec k e);",
            "                  [ try subst;",
            f"                    {('try (replace (MemAddr.shift a k) with (MemAddr.shift a e) in * by (apply wp_shift_congr; lia)); ' if env.used_memory else '')}repeat rewrite Map.get_set_same in *;",
            "                    try (match goal with",
            "                         | H : forall _ : Z, _ |- _ =>",
            "                             pose proof (H k) as __Hinst;",
            f"                             {spec_inst_hyps}",
            "                         end); try lia; try congruence",
            "                  | repeat rewrite Map.get_set_other in * by (" + step3_neq_tac + ");",
            "                    match goal with",
            "                    | H : forall _ : Z, _ |- _ =>",
            "                        pose proof (H k) as __Hinst;",
            f"                        {spec_inst_hyps}; try congruence; try lia",
            "                    end ]",
            "                ]",
            "            | Hle : ?k <= ?idx |- context[MemAddr.shift _ ?k] =>",
            "                solve [",
            "                  destruct (Z.eq_dec k idx);",
            "                  [ try subst; try lia; try congruence",
            "                  | match goal with",
            "                    | H : forall _ : Z, _ |- _ =>",
            "                        pose proof (H k) as __Hinst;",
            f"                        {spec_inst_hyps}; try congruence; try lia",
            "                    end ]",
            "                ]",
            "            end);",
            "       unfold MemAddr.separated, MemAddr.included, MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.shift, MemAddr.null, MemAddr.global in *;",
            "       cbn [MemAddr.base MemAddr.offset] in *;",
            f"       {addr_ord_tac};",
            "       try congruence; try lia);",
            "  (* Bounded boolean reflection fallback for ite/Z.ltb/Z.leb/wp_addr_le_bool/to_bool *)",
            "  try (unfold implb, Cint.to_bool in *;",
            "       do 4 (try match goal with",
            "             | |- context[if ?c then _ else _] => destruct c eqn:?",
            "             | _ : context[if ?c then _ else _] |- _ => destruct c eqn:?",
            "             end);",
            "       rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq, ?andb_true_iff, ?andb_false_iff, ?orb_true_iff, ?orb_false_iff, ?negb_true_iff, ?negb_false_iff, ?Bool.eqb_true_iff in *;",
            *(
                [
                    "       repeat rewrite MemAddr.addr_eqb_spec in *;",
                    "       cbn [MemAddr.base MemAddr.offset] in *;",
                    f"       {addr_ord_tac};",
                ]
                if env.used_memory
                else []
            ),
            "       try congruence; try lia)" + (";" if closing_line.strip() != "]." else ""),
            closing_line,
        ]
    )

    return tactic_steps


def _build_strategy_proof_body(
    env: _SortEnv,
    plan: _PreamblePlan,
    strategy: str = "default",
) -> str:
    """Dispatch named Tier-1 tactic strategy builder and return the proof body string."""
    if strategy not in TIER1_STRATEGIES:
        raise TranslationError(f"Unknown Tier-1 Rocq strategy: {strategy!r}; expected one of {TIER1_STRATEGIES}")
    if strategy == "rocq_lia":
        tactic_lines = _build_tactic_rocq_lia(env, plan)
    elif strategy == "rocq_cdiv_nia":
        tactic_lines = _build_tactic_rocq_cdiv_nia(env, plan)
    elif strategy == "rocq_cbits":
        tactic_lines = _build_tactic_rocq_cbits(env, plan)
    elif strategy == "rocq_flocq":
        tactic_lines = _build_tactic_rocq_flocq(env, plan)
    elif strategy == "rocq_mem":
        tactic_lines = _build_tactic_rocq_mem(env, plan)
    else:
        tactic_lines = _build_tactic_default(env, plan)
    return "\n".join(tactic_lines)


def _build_rocq_file_parts(
    theorem_name: str,
    goal_prop: str,
    env: _SortEnv,
    preamble_plan: _PreamblePlan | None = None,
    *,
    strategy: str = "default",
) -> tuple[str, str, str, str, tuple[str, ...], str]:
    """Assemble ``(rocq_source, header_env, target_stmt, proof_body, imports, witness_block)`` for ``strategy``."""
    if strategy not in TIER1_STRATEGIES:
        raise TranslationError(f"Unknown Tier-1 Rocq strategy: {strategy!r}; expected one of {TIER1_STRATEGIES}")
    plan = preamble_plan or _PreamblePlan([], [], [], [], (), ())
    header_env, full_stmt, imports = _build_header_and_target(theorem_name, goal_prop, env, plan)
    helper_lines = _build_builtin_helpers(env, strategy=strategy)
    proof_body = _build_strategy_proof_body(env, plan, strategy=strategy)
    witness_block = "\n".join(plan.consistency_witness_lines).strip()

    lines: list[str] = [
        header_env,
        "",
        "Definition __wp_target_before : Prop :=",
        f"  {full_stmt}.",
    ]
    lines.extend(helper_lines)
    lines.extend(
        [
            "",
            f"Theorem {theorem_name} :",
            f"  {full_stmt}.",
            "Proof.",
            proof_body,
            "Qed.",
            "",
            "Lemma __wp_target_invariance : True.",
            "Proof.",
            "  let a := eval cbv delta [__wp_target_before] in __wp_target_before in",
            f"  let b := type of {theorem_name} in",
            "  constr_eq a b; exact I.",
            "Qed.",
        ]
    )
    if witness_block:
        lines.extend(["", witness_block])
    lines.extend(["", f"Print Assumptions {theorem_name}."])
    for w_name in plan.consistency_witness_lemmas:
        lines.append(f"Print Assumptions {w_name}.")
    lines.append("")
    return ("\n".join(lines), header_env, full_stmt, proof_body, imports, witness_block)


def _build_rocq_file(
    theorem_name: str,
    goal_prop: str,
    env: _SortEnv,
    preamble_plan: _PreamblePlan | None = None,
    *,
    strategy: str = "default",
) -> str:
    """Assemble a complete, self-contained Rocq 9.2 VC proof file with structured solver tactics."""
    rocq_source, _, _, _, _, _ = _build_rocq_file_parts(
        theorem_name,
        goal_prop,
        env,
        preamble_plan,
        strategy=strategy,
    )
    return rocq_source


def build_target_invariance_harness(
    header_env: str,
    helper_block: str,
    theorem_name: str,
    target_stmt: str,
    proof_body: str,
    *,
    consistency_witness_block: str = "",
    consistency_witness_lemmas: tuple[str, ...] = (),
) -> str:
    """Build a zero-Admitted Rocq 9.2 file verifying that ``helper_block`` does not alter ``target_stmt``.

    Elaborates ``__wp_target_before`` strictly before ``helper_block``, then proves
    ``theorem_name`` after ``helper_block`` and checks syntactic ``constr_eq`` invariance
    between the unfolded pre-helper definition and the kernel type of ``theorem_name``.
    """
    lines = [
        header_env.rstrip(),
        "",
        "Definition __wp_target_before : Prop :=",
        f"  {target_stmt}.",
        "",
        helper_block.rstrip(),
        "",
        f"Theorem {theorem_name} :",
        f"  {target_stmt}.",
        "Proof.",
        f"  {proof_body.strip()}",
        "Qed.",
        "",
        "Lemma __wp_target_invariance : True.",
        "Proof.",
        "  let a := eval cbv delta [__wp_target_before] in __wp_target_before in",
        f"  let b := type of {theorem_name} in",
        "  constr_eq a b; exact I.",
        "Qed.",
    ]
    if consistency_witness_block.strip():
        lines.extend(["", consistency_witness_block.strip()])
    lines.extend(["", f"Print Assumptions {theorem_name}."])
    for w_name in consistency_witness_lemmas:
        lines.append(f"Print Assumptions {w_name}.")
    lines.append("")
    return "\n".join(lines)


def translate_smt2_vc_to_rocq(
    smt2_text: str,
    vc_name: str,
    *,
    allow_user_acsl_axioms: bool = False,
    strategy: str = "default",
) -> RocqTranslationResult:
    """Translate a Frama-C WP Why3 ``.smt2`` verification condition into Rocq 9.2."""
    digest = hashlib.sha256(smt2_text.encode("utf-8")).hexdigest()
    theorem_name = "vc_" + re.sub(r"[^A-Za-z0-9_]", "_", vc_name)
    try:
        if strategy not in TIER1_STRATEGIES:
            raise TranslationError(f"Unknown Tier-1 Rocq strategy: {strategy!r}; expected one of {TIER1_STRATEGIES}")
        if allow_user_acsl_axioms:
            raise TranslationError("Arbitrary user ACSL Q_* axioms are forbidden in Rocq translation")
        marker = ';; Goal "wp"'
        marker_idx = smt2_text.rfind(marker)
        if marker_idx == -1:
            raise TranslationError('SMT2 file does not contain expected marker `;; Goal "wp"`')
        preamble_text = smt2_text[:marker_idx]
        goal_expr = _extract_goal_wp_expr(smt2_text)
        env = _SortEnv()
        preamble_plan = _analyze_and_translate_preamble(preamble_text, goal_expr, env)
        goal_prop = _translate_prop(goal_expr, env)
        rocq_source, header_env, target_stmt, proof_body, imports, witness_block = _build_rocq_file_parts(
            theorem_name,
            goal_prop,
            env,
            preamble_plan,
            strategy=strategy,
        )
        return RocqTranslationResult(
            ok=True,
            vc_name=vc_name,
            theorem_name=theorem_name,
            smt2_sha256=digest,
            uses_reals_or_floats=env.uses_reals_or_floats,
            rocq_source=rocq_source,
            uninterpreted_params=tuple(sorted(env.used_uninterpreted)),
            chunk_predicates_used=tuple(sorted(env.used_chunks)),
            user_definitions_inlined=preamble_plan.inlined_smt_names,
            user_recursive_defs_assumed=preamble_plan.recursive_smt_names,
            user_fixpoint_defs=preamble_plan.fixpoint_smt_names,
            user_ground_table_defs=preamble_plan.ground_table_smt_names,
            consistency_witness_lemmas=preamble_plan.consistency_witness_lemmas,
            consistency_witness_block=witness_block,
            header_env=header_env,
            target_stmt=target_stmt,
            default_proof_body=proof_body,
            strategy=strategy,
            used_memory=env.used_memory,
            imports=imports,
        )
    except (SExprError, TranslationError, ValueError) as exc:
        return RocqTranslationResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=theorem_name,
            smt2_sha256=digest,
            uses_reals_or_floats=False,
            error=str(exc),
            strategy=strategy,
        )


def export_rocq_skeleton(smt2_text: str, vc_name: str) -> RocqSkeletonResult:
    """Export a read-only Rocq 9.2 skeleton template and cryptographic metadata for a VC.

    The returned ``skeleton_v`` is a read-only template containing ``Admitted.`` for
    human/external proof authoring and must never be passed directly to the verifier.
    """
    trans = translate_smt2_vc_to_rocq(smt2_text, vc_name, strategy="default")
    if not trans.ok:
        return RocqSkeletonResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            skeleton_v="",
            metadata={},
            error=trans.error,
        )

    skeleton_v = "\n".join(
        [
            "(* READ-ONLY ROCQ SKELETON TEMPLATE -- NEVER PASS DIRECTLY TO VERIFIER *)",
            trans.header_env.rstrip(),
            "",
            "Definition __wp_target_before : Prop :=",
            f"  {trans.target_stmt}.",
            "",
            "(* Supply optional helper_block definitions/lemmas below this line *)",
            "",
            f"Theorem {trans.theorem_name} :",
            f"  {trans.target_stmt}.",
            "Proof.",
            "  (* Supply proof_body *)",
            "Admitted.",
            "",
        ]
    )
    metadata: dict[str, Any] = {
        "vc_name": trans.vc_name,
        "smt2_sha256": trans.smt2_sha256,
        "theorem_name": trans.theorem_name,
        "used_memory": trans.used_memory,
        "used_float": trans.uses_reals_or_floats,
        "imports": list(trans.imports),
        "uninterpreted_params": list(trans.uninterpreted_params),
        "header_env_sha256": hashlib.sha256(trans.header_env.encode("utf-8")).hexdigest(),
        "target_stmt_sha256": hashlib.sha256(trans.target_stmt.encode("utf-8")).hexdigest(),
    }
    return RocqSkeletonResult(
        ok=True,
        vc_name=trans.vc_name,
        theorem_name=trans.theorem_name,
        smt2_sha256=trans.smt2_sha256,
        skeleton_v=skeleton_v,
        metadata=metadata,
        error="",
    )


def _strip_rocq_comments_and_strings(text: str) -> str:
    """Strip nested ``(* ... *)`` comments (preserving separation) and blank string interiors.

    Matches Rocq 9.2's lexer by tracking double-quoted strings (with ``""`` escapes) both
    at top level and inside ``(* ... *)`` comments, and replaces each stripped top-level
    comment with an ASCII space (preserving embedded newlines) so adjacent tokens separated
    by a comment cannot glue together into a single identifier.
    """
    out: list[str] = []
    depth = 0
    in_string = False
    i = 0
    n = len(text)
    while i < n:
        if in_string:
            if text[i] == '"':
                if i + 1 < n and text[i + 1] == '"':
                    i += 2
                    continue
                in_string = False
                if depth == 0:
                    out.append('"')
            elif text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            if depth == 0:
                out.append(" ")
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and text[i] == "*" and text[i + 1] == ")":
            depth -= 1
            i += 2
            continue
        if text[i] == '"':
            in_string = True
            if depth == 0:
                out.append('"')
            i += 1
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def audit_rocq_source_hygiene(
    rocq_source: str,
    *,
    require_invariance: bool = True,
    allow_shift_scan_import: bool | None = None,
) -> list[str]:
    """Fail-closed static check that a Rocq VC file has zero proof escapes or env hijacks."""
    stripped = _strip_rocq_comments_and_strings(rocq_source)
    violations: list[str] = []
    for kind, pattern in _FORBIDDEN_ROCQ_PATTERNS:
        if pattern.search(stripped):
            violations.append(f"forbidden_rocq_construct:{kind}")

    # Allow ShiftScanConsistency import ONLY when Class 3b consistency witness lemmas are present
    has_witness = (
        "Lemma __wp_def_consistent_" in stripped and "Print Assumptions __wp_def_consistent_" in stripped
    )
    shift_scan_ok = has_witness if allow_shift_scan_import is None else bool(allow_shift_scan_import and has_witness)
    allowed_imports = (
        _ALLOWED_IMPORT_LINES | {_SHIFT_SCAN_IMPORT_LINE} if shift_scan_ok else _ALLOWED_IMPORT_LINES
    )

    # Audit import and instance lines against strict canonical allowlists
    for raw_line in stripped.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if _IMPORT_LINE_RE.match(line) and line not in allowed_imports:
            if "forbidden_rocq_construct:stray_import" not in violations:
                violations.append("forbidden_rocq_construct:stray_import")
        if _INSTANCE_LINE_RE.match(line) and line not in _ALLOWED_INSTANCE_LINES:
            if "forbidden_rocq_construct:instance" not in violations:
                violations.append("forbidden_rocq_construct:instance")

    if "Qed." not in stripped:
        violations.append("missing_qed_terminator")

    if require_invariance:
        if (
            "Definition __wp_target_before : Prop :=" not in stripped
            or "Lemma __wp_target_invariance : True." not in stripped
            or "constr_eq " not in stripped
        ):
            violations.append("missing_target_invariance_check")

    return violations


# Zero-trust external Rocq fragment rules (applied anywhere in stripped fragment, not only line start).
_EXTERNAL_FRAGMENT_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("require_import_export_from", re.compile(r"\b(?:Require|Import|Export|From)\b")),
    ("scope_mutation", re.compile(r"\b(?:Open|Close)\s+Scope\b")),
    ("admitted", re.compile(r"\bAdmitted\b")),
    ("admit", re.compile(r"\badmit\b")),
    (
        "axiom_or_parameter",
        re.compile(
            r"\b(?:Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|Hypothesis|Hypotheses|Context)\b"
        ),
    ),
    ("abort_or_give_up", re.compile(r"\b(?:Abort|give_up)\b")),
    ("section_or_module", re.compile(r"\b(?:Section|End|Module)\b")),
    ("notation_or_infix", re.compile(r"\b(?:Notation|Infix)\b")),
    ("option_mutation", re.compile(r"\b(?:Set|Unset|Add|Remove)\b")),
    ("opacity_or_strategy", re.compile(r"\b(?:Opaque|Transparent|Strategy)\b")),
    ("coercion_or_canonical", re.compile(r"\b(?:Coercion|Canonical)\b")),
    ("class_or_program", re.compile(r"\b(?:Class|Program)\b")),
    ("hint_or_ltac", re.compile(r"\b(?:Hint|Ltac2|Ltac)\b")),
    ("load_declare_instance_include", re.compile(r"\b(?:Load|Declare|Existing|Instance|Include)\b")),
    ("extraction_redirect_drop", re.compile(r"\b(?:Extraction|Redirect|Drop)\b")),
    ("register_or_primitive", re.compile(r"\b(?:Register|Primitive)\b")),
    ("admit_or_obligation", re.compile(r"\b(?:Admit|Obligation|Obligations)\b")),
    ("bind_or_delimit_scope", re.compile(r"\b(?:Bind|Delimit)\b")),
    ("bypass_check", re.compile(r"\bbypass_check\b")),
    (
        "vernac_query_or_output",
        re.compile(r"\b(?:Print|About|Check|Search|Locate|Eval|Compute|Show|Inspect|Test|Fail|Succeed|Timeout)\b"),
    ),
    ("harness_symbol_tamper", re.compile(r"\b(?:__wp_target_before|__wp_target_invariance|__wp_def_consistent_\w*)\b")),
)

_PROOF_BODY_BREAKOUT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("proof_terminator_breakout", re.compile(r"\b(?:Qed|Defined|Save|Proof)\b")),
    (
        "vernac_decl_in_proof_body",
        re.compile(
            r"\b(?:Theorem|Lemma|Proposition|Corollary|Fact|Remark|Goal|Definition|Fixpoint|Inductive|Example|CoFixpoint|CoInductive|Record|Structure|Let)\b"
        ),
    ),
)


def _check_rocq_lexical_balance(text: str) -> list[str]:
    """Verify nested ``(* ... *)`` comments and ``\"...\"`` strings are balanced and safe.

    Matches Rocq 9.2's lexer by tracking double-quoted strings (with ``""`` escapes)
    inside ``(* ... *)`` comments as well, and rejects any double quote inside a comment
    (``string_in_rocq_comment``) fail-closed so comment/string lexer differentials cannot
    desynchronize static hygiene from ``coqc``.
    """
    depth = 0
    in_string = False
    unmatched_close = False
    string_in_comment = False
    i = 0
    n = len(text)
    while i < n:
        if in_string:
            if text[i] == '"':
                if i + 1 < n and text[i + 1] == '"':
                    i += 2
                    continue
                in_string = False
            i += 1
            continue
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
            continue
        if i + 1 < n and text[i] == "*" and text[i + 1] == ")":
            if depth > 0:
                depth -= 1
            else:
                unmatched_close = True
            i += 2
            continue
        if text[i] == '"':
            in_string = True
            if depth > 0:
                string_in_comment = True
            i += 1
            continue
        i += 1

    issues: list[str] = []
    if depth > 0:
        issues.append("unclosed_rocq_comment")
    if in_string:
        issues.append("unclosed_rocq_string")
    if unmatched_close:
        issues.append("unmatched_comment_close")
    if string_in_comment:
        issues.append("string_in_rocq_comment")
    return issues


def audit_external_rocq_fragment(
    fragment: str,
    *,
    role: str,
    max_bytes: int = EXTERNAL_ROCQ_MAX_BYTES,
) -> list[str]:
    """Zero-trust static hygiene check on an external ``helper_block`` or ``proof_body``."""
    if role not in ("helper_block", "proof_body"):
        return [f"invalid_fragment_role:{role}"]

    violations: list[str] = []

    def _add(v: str) -> None:
        if v not in violations:
            violations.append(v)

    frag_bytes = len(fragment.encode("utf-8"))
    if frag_bytes > max_bytes:
        _add(f"fragment_too_large:{role}:{frag_bytes}>{max_bytes}")

    for lex_issue in _check_rocq_lexical_balance(fragment):
        _add(lex_issue)

    stripped = _strip_rocq_comments_and_strings(fragment)

    for kind, pattern in _FORBIDDEN_ROCQ_PATTERNS:
        if pattern.search(stripped):
            _add(f"forbidden_rocq_construct:{kind}")

    for kind, pattern in _EXTERNAL_FRAGMENT_FORBIDDEN_PATTERNS:
        if pattern.search(stripped):
            _add(f"forbidden_external_construct:{kind}")

    if role == "proof_body":
        if not stripped.strip():
            _add("empty_proof_body")
        for kind, pattern in _PROOF_BODY_BREAKOUT_PATTERNS:
            if pattern.search(stripped):
                _add(f"forbidden_proof_body_construct:{kind}")

    return violations


def _parse_print_assumptions_blocks(stdout_text: str) -> tuple[list[tuple[bool, list[str]]], bool]:
    """Parse consecutive ``Print Assumptions`` blocks strictly from ``coqc`` stdout.

    Returns ``(blocks, has_stray_output)`` where each block is ``(is_closed, axiom_names)``.
    """
    non_empty_lines = [ln for ln in stdout_text.splitlines() if ln.strip()]
    if not non_empty_lines:
        return ([], False)

    blocks: list[tuple[bool, list[str]]] = []
    has_stray = False
    i = 0
    n = len(non_empty_lines)
    while i < n:
        raw = non_empty_lines[i]
        rstripped = raw.rstrip()
        if rstripped == "Closed under the global context":
            blocks.append((True, []))
            i += 1
            continue
        if rstripped == "Axioms:":
            axioms: list[str] = []
            i += 1
            while i < n:
                nxt = non_empty_lines[i]
                nxt_r = nxt.rstrip()
                if nxt_r == "Closed under the global context" or nxt_r == "Axioms:":
                    break
                # Multi-line type continuation is indented with leading whitespace.
                if nxt[0].isspace():
                    if not axioms:
                        has_stray = True
                    i += 1
                    continue
                line = nxt.strip()
                if ":" in line:
                    ax_name = line.split(":", 1)[0].strip()
                    if ax_name and not any(ch.isspace() for ch in ax_name):
                        axioms.append(ax_name)
                    else:
                        has_stray = True
                else:
                    has_stray = True
                i += 1
            if not axioms:
                has_stray = True
            blocks.append((False, axioms))
            continue
        # Stray line outside any Print Assumptions block
        has_stray = True
        i += 1
    return (blocks, has_stray)


def audit_rocq_assumptions(
    stdout_text: str,
    *,
    allow_reals_axioms: bool = False,
    consistency_witness_count: int = 0,
) -> dict[str, Any]:
    """Audit ``Print Assumptions`` output from ``coqc`` fail-closed.

    Audits the main VC theorem strictly separately from any Class-3b
    ``__wp_def_consistent_*`` witness lemmas:
    - Main VC theorem MUST be ``Closed under the global context`` (or subset of
      ``ALLOWED_REALS_AXIOMS`` when ``allow_reals_axioms=True``).
    - Each consistency witness lemma (``consistency_witness_count`` trailing
      ``Print Assumptions`` blocks) may use ONLY ``ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS``
      (plus ``ALLOWED_REALS_AXIOMS`` if ``allow_reals_axioms=True``).
    - Rejects any stray, missing, extra, or malformed output lines fail-closed.
    """
    if consistency_witness_count < 0:
        return {
            "ok": False,
            "closed": False,
            "main_closed": False,
            "axioms_used": [],
            "main_axioms_used": [],
            "consistency_witness_axioms_used": [],
            "consistency_witness_count": consistency_witness_count,
            "unexpected_axioms": ["invalid_consistency_witness_count"],
            "assumption_class": "invalid",
        }

    non_empty_lines = [ln for ln in stdout_text.splitlines() if ln.strip()]
    if not non_empty_lines:
        return {
            "ok": False,
            "closed": False,
            "main_closed": False,
            "axioms_used": [],
            "main_axioms_used": [],
            "consistency_witness_axioms_used": [],
            "consistency_witness_count": consistency_witness_count,
            "unexpected_axioms": ["missing_print_assumptions_output"],
            "assumption_class": "invalid",
        }

    blocks, has_stray = _parse_print_assumptions_blocks(stdout_text)
    expected_blocks = 1 + consistency_witness_count
    if not blocks:
        reason = (
            "stray_print_assumptions_output"
            if any("Closed under the global context" in ln or "Axioms:" in ln for ln in non_empty_lines)
            else "missing_print_assumptions_output"
        )
        return {
            "ok": False,
            "closed": False,
            "main_closed": False,
            "axioms_used": [],
            "main_axioms_used": [],
            "consistency_witness_axioms_used": [],
            "consistency_witness_count": consistency_witness_count,
            "unexpected_axioms": [reason],
            "assumption_class": "invalid",
        }

    if len(blocks) != expected_blocks:
        all_axs = sorted({ax for _, axs in blocks for ax in axs})
        main_allowed = ALLOWED_REALS_AXIOMS if allow_reals_axioms else frozenset()
        reason = (
            "stray_print_assumptions_output" if len(blocks) > expected_blocks else "missing_print_assumptions_output"
        )
        unexpected_mismatch = sorted({ax for ax in all_axs if ax not in main_allowed} | {reason})
        return {
            "ok": False,
            "closed": False,
            "main_closed": False,
            "axioms_used": all_axs,
            "main_axioms_used": sorted(set(blocks[0][1])) if blocks else [],
            "consistency_witness_axioms_used": sorted({ax for _, axs in blocks[1:] for ax in axs}),
            "consistency_witness_count": consistency_witness_count,
            "unexpected_axioms": unexpected_mismatch,
            "assumption_class": "unexpected_axioms" if all_axs else "invalid",
        }

    main_closed, main_axioms = blocks[0]
    witness_blocks = blocks[1:]
    main_allowed = ALLOWED_REALS_AXIOMS if allow_reals_axioms else frozenset()
    witness_allowed = (
        ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS | ALLOWED_REALS_AXIOMS
        if allow_reals_axioms
        else ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS
    )

    main_unexpected = {ax for ax in main_axioms if ax not in main_allowed}
    witness_axioms: list[str] = []
    witness_unexpected: set[str] = set()
    witnesses_struct_ok = True
    for w_closed, w_axs in witness_blocks:
        witness_axioms.extend(w_axs)
        if not w_closed and not w_axs:
            witnesses_struct_ok = False
        for ax in w_axs:
            if ax not in witness_allowed:
                witness_unexpected.add(ax)

    all_axioms = sorted(set(main_axioms) | set(witness_axioms))
    unexpected_set = main_unexpected | witness_unexpected
    if has_stray:
        unexpected_set.add("stray_print_assumptions_output")
    if (not main_closed and not main_axioms) or not witnesses_struct_ok:
        unexpected_set.add("missing_print_assumptions_output")

    unexpected = sorted(unexpected_set)
    main_ok = (main_closed and not main_axioms) or (not main_closed and len(main_axioms) > 0 and not main_unexpected)
    ok = main_ok and witnesses_struct_ok and len(unexpected) == 0 and not has_stray

    if ok:
        if consistency_witness_count > 0:
            assumption_class = "classical_consistency_witness"
        elif main_closed:
            assumption_class = "closed"
        else:
            assumption_class = "stdlib_reals_only"
    elif all_axioms:
        assumption_class = "unexpected_axioms"
    else:
        assumption_class = "invalid"

    return {
        "ok": ok,
        "closed": bool(ok and main_closed and consistency_witness_count == 0),
        "main_closed": bool(main_ok and main_closed),
        "axioms_used": all_axioms,
        "main_axioms_used": sorted(set(main_axioms)),
        "consistency_witness_axioms_used": sorted(set(witness_axioms)),
        "consistency_witness_count": consistency_witness_count,
        "unexpected_axioms": unexpected,
        "assumption_class": assumption_class,
    }


def verify_external_rocq_proof(
    smt2_text: str,
    vc_name: str,
    helper_block: str,
    proof_body: str,
    int_mem_vo: Path,
    float_math_vo: Path,
    *,
    timeout_sec: int = 30,
    expected_smt2_sha256: str | None = None,
    expected_theorem_name: str | None = None,
) -> ExternalRocqProofResult:
    """Zero-trust verification of an externally supplied Rocq 9.2 proof for one SMT2 VC.

    Independently translates ``smt2_text``, enforces cryptographic SHA-256 and theorem
    bindings, audits ``helper_block`` and ``proof_body`` fail-closed, assembles the
    ``__wp_target_invariance`` harness, compiles with ``coqc`` in a clean temp directory,
    and audits ``Print Assumptions``.
    """
    t0 = time.monotonic()

    def _elapsed_ms() -> float:
        return round((time.monotonic() - t0) * 1000.0, 3)

    # 0. Enforce safe vc_name / theorem_name bounds fail-closed before translation or filesystem I/O
    smt2_sha256 = hashlib.sha256(smt2_text.encode("utf-8")).hexdigest()
    theorem_name = "vc_" + re.sub(r"[^A-Za-z0-9_]", "_", vc_name)
    if (
        not vc_name
        or not vc_name.strip()
        or len(vc_name) > EXTERNAL_ROCQ_MAX_NAME_LEN
        or len(theorem_name) > EXTERNAL_ROCQ_MAX_NAME_LEN
    ):
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=theorem_name,
            smt2_sha256=smt2_sha256,
            elapsed_ms=_elapsed_ms(),
            coqc_error=(
                f"invalid vc_name/theorem_name length: vc_name={len(vc_name)}, "
                f"theorem_name={len(theorem_name)} (max {EXTERNAL_ROCQ_MAX_NAME_LEN})"
            ),
            stage_failed="invalid_vc_name",
        )

    # 1. Independently translate smt2_text
    trans = translate_smt2_vc_to_rocq(smt2_text, vc_name, strategy="default")

    # 2. Enforce expected_smt2_sha256 and expected_theorem_name bindings fail-closed
    if expected_smt2_sha256 is not None and trans.smt2_sha256 != expected_smt2_sha256:
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            elapsed_ms=_elapsed_ms(),
            coqc_error=f"smt2_sha256 mismatch: expected {expected_smt2_sha256}, got {trans.smt2_sha256}",
            stage_failed="smt2_sha256_mismatch",
        )
    if expected_theorem_name is not None and trans.theorem_name != expected_theorem_name:
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            elapsed_ms=_elapsed_ms(),
            coqc_error=f"theorem_name mismatch: expected {expected_theorem_name!r}, got {trans.theorem_name!r}",
            stage_failed="theorem_name_mismatch",
        )
    if not trans.ok:
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            elapsed_ms=_elapsed_ms(),
            coqc_error=trans.error,
            stage_failed="translation",
        )

    # 3. Audit helper_block and proof_body plus combined byte budget
    frag_violations: list[str] = []
    for v in audit_external_rocq_fragment(helper_block, role="helper_block"):
        if v not in frag_violations:
            frag_violations.append(v)
    for v in audit_external_rocq_fragment(proof_body, role="proof_body"):
        if v not in frag_violations:
            frag_violations.append(v)
    combined_bytes = len(helper_block.encode("utf-8")) + len(proof_body.encode("utf-8"))
    if combined_bytes > EXTERNAL_ROCQ_MAX_BYTES:
        frag_violations.append(f"combined_fragment_too_large:{combined_bytes}>{EXTERNAL_ROCQ_MAX_BYTES}")
    if frag_violations:
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            elapsed_ms=_elapsed_ms(),
            stage_failed="fragment_hygiene",
            hygiene_violations=tuple(frag_violations),
        )

    # 4. Assemble target-invariance harness
    assembled_v = build_target_invariance_harness(
        trans.header_env,
        helper_block,
        trans.theorem_name,
        trans.target_stmt,
        proof_body,
        consistency_witness_block=trans.consistency_witness_block,
        consistency_witness_lemmas=trans.consistency_witness_lemmas,
    )
    rocq_sha256 = hashlib.sha256(assembled_v.encode("utf-8")).hexdigest()

    # 5. Full assembled-source hygiene audit
    source_violations = audit_rocq_source_hygiene(
        assembled_v,
        require_invariance=True,
        allow_shift_scan_import=bool(trans.consistency_witness_lemmas),
    )
    if source_violations:
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            rocq_sha256=rocq_sha256,
            elapsed_ms=_elapsed_ms(),
            stage_failed="source_hygiene",
            hygiene_violations=tuple(source_violations),
        )

    # Locate the constr_eq line in __wp_target_invariance for precise failure diagnostics
    invariance_line: int | None = None
    for idx, ln in enumerate(assembled_v.splitlines(), start=1):
        if "constr_eq a b; exact I." in ln:
            invariance_line = idx
            break

    # 6. Compile with coqc in an isolated temporary directory
    int_mem_path = Path(int_mem_vo)
    float_math_path = Path(float_math_vo)
    with tempfile.TemporaryDirectory(prefix="wp_ext_rocq_") as tmp_dir:
        v_path = Path(tmp_dir) / f"{trans.theorem_name}.v"
        v_path.write_text(assembled_v, encoding="utf-8", newline="\n")
        cmd = [
            "coqc",
            "-Q",
            str(int_mem_path),
            "WpWhy3IntMem",
            "-Q",
            str(float_math_path),
            "WpWhy3FloatMath",
            str(v_path),
        ]
        try:
            proc = subprocess.run(
                cmd,
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_sec,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            err_tail = exc.stderr if isinstance(exc.stderr, str) else ""
            return ExternalRocqProofResult(
                ok=False,
                vc_name=vc_name,
                theorem_name=trans.theorem_name,
                smt2_sha256=trans.smt2_sha256,
                rocq_sha256=rocq_sha256,
                elapsed_ms=_elapsed_ms(),
                coqc_error=f"TIMEOUT after {timeout_sec}s\n{err_tail}".strip()[:1000],
                stage_failed="coqc_timeout",
            )
        except FileNotFoundError as exc:
            return ExternalRocqProofResult(
                ok=False,
                vc_name=vc_name,
                theorem_name=trans.theorem_name,
                smt2_sha256=trans.smt2_sha256,
                rocq_sha256=rocq_sha256,
                elapsed_ms=_elapsed_ms(),
                coqc_error=str(exc),
                stage_failed="coqc_unavailable",
            )

    if proc.returncode != 0:
        combined_err = (proc.stderr.strip() or proc.stdout.strip())[-1000:]
        is_invariance_fail = (
            invariance_line is not None and f"line {invariance_line}," in combined_err
        ) or "__wp_target_invariance" in combined_err
        return ExternalRocqProofResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=trans.theorem_name,
            smt2_sha256=trans.smt2_sha256,
            rocq_sha256=rocq_sha256,
            elapsed_ms=_elapsed_ms(),
            coqc_error=combined_err,
            stage_failed="target_invariance" if is_invariance_fail else "coqc",
        )

    assump = audit_rocq_assumptions(
        proc.stdout,
        allow_reals_axioms=trans.uses_reals_or_floats,
        consistency_witness_count=len(trans.consistency_witness_lemmas),
    )
    ok = bool(assump["ok"])
    return ExternalRocqProofResult(
        ok=ok,
        vc_name=vc_name,
        theorem_name=trans.theorem_name,
        smt2_sha256=trans.smt2_sha256,
        rocq_sha256=rocq_sha256,
        assumption_class=str(assump["assumption_class"]),
        assumptions=tuple(assump["axioms_used"]),
        unexpected_axioms=tuple(assump["unexpected_axioms"]),
        elapsed_ms=_elapsed_ms(),
        coqc_error="" if ok else f"unexpected_axioms:{assump['unexpected_axioms']}",
        stage_failed="" if ok else "assumptions",
        hygiene_violations=(),
    )


def translate_smt2_file_to_rocq(
    smt2_path: Path,
    vc_name: str | None = None,
    *,
    strategy: str = "default",
) -> RocqTranslationResult:
    """Read an ``.smt2`` file from disk and translate its ``;; Goal "wp"`` to Rocq 9.2."""
    name = vc_name or smt2_path.stem
    return translate_smt2_vc_to_rocq(smt2_path.read_text(encoding="utf-8"), name, strategy=strategy)
