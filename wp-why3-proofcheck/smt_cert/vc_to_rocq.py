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
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from .sexpr import SExpr, SExprAtom, SExprError, SExprList, atom_str, is_atom, is_list, parse_sexprs

ALLOWED_REALS_AXIOMS: frozenset[str] = frozenset(
    {
        "ClassicalDedekindReals.sig_forall_dec",
        "ClassicalDedekindReals.sig_not_dec",
        "Classical_Prop.classic",
        "FunctionalExtensionality.functional_extensionality_dep",
    }
)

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
        )
        return child

    def merge_flags_from(self, child: _SortEnv) -> None:
        self.uses_reals_or_floats = self.uses_reals_or_floats or child.uses_reals_or_floats
        self.used_cdiv = self.used_cdiv or child.used_cdiv
        self.used_zdiv = self.used_zdiv or child.used_zdiv
        self.used_cbits = self.used_cbits or child.used_cbits
        self.used_memory = self.used_memory or child.used_memory
        self.used_floats = self.used_floats or child.used_floats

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
    if cleaned in _ROCQ_RESERVED or cleaned.startswith("wp_"):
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


def _infer_term(expr: SExpr, env: _SortEnv) -> tuple[str, str]:
    """Translate an SMT-LIB2 term into ``(sort_tag, rocq_term_str)``."""
    if isinstance(expr, SExprAtom):
        tok = expr.value
        if tok in env.var_names:
            return (env.var_sorts[tok], env.var_names[tok])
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

    # Cdiv / Euclidean division & modulo
    if head in ("div1", "cdiv") and len(expr) == 3:
        env.used_cdiv = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(Cdiv.div {t1} {t2})")
    if head in ("mod1", "cmod") and len(expr) == 3:
        env.used_cdiv = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(Cdiv.cmod {t1} {t2})")
    if head == "div" and len(expr) == 3:
        env.used_zdiv = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(Z.div {t1} {t2})")
    if head == "mod" and len(expr) == 3:
        env.used_zdiv = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return ("Int", f"(Z.modulo {t1} {t2})")

    # Cint conversions (to_uint32, to_sint32, ...)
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

    if head == "to_real" and len(expr) == 2:
        env.uses_reals_or_floats = True
        _, t1 = _infer_term(expr[1], env)
        return ("Real", f"(IZR {t1})")

    # Memory / Addr terms
    if head == "mk_addr" and len(expr) == 3:
        env.used_memory = True
        _, b = _infer_term(expr[1], env)
        _, o = _infer_term(expr[2], env)
        return ("addr", f"(MemAddr.mkaddr {b} {o})")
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
    if head in ("memcpy", "memcpy1") and len(expr) == 6:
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
        _, t1 = _infer_term(expr[1], env)
        return ("Real", f"(Cfloat.of_f32 {t1})")
    if head == "of_f64" and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        _, t1 = _infer_term(expr[1], env)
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

    # Term-level ite (returns Z/R/addr/bool/etc.)
    if head == "ite" and len(expr) == 4:
        cond_bool = _translate_bool_expr(expr[1], env)
        st, tt = _infer_term(expr[2], env)
        se, te = _infer_term(expr[3], env)
        if st != se:
            raise TranslationError(f"Term ite branch sort mismatch: {st} vs {se}")
        return (st, f"(if {cond_bool} then {tt} else {te})")

    # Boolean-valued expression used in term position (e.g., stored in (Array addr Bool))
    if head in ("not", "and", "or", "=", "<", "<=", ">", ">=", "bit_testb"):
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
        if expr.value == "true":
            return "true"
        if expr.value == "false":
            return "false"
        if expr.value in env.var_names and env.var_sorts[expr.value] == "Bool":
            return env.var_names[expr.value]
        raise TranslationError(f"Cannot convert atom {expr.value!r} to Rocq bool")

    head = atom_str(expr[0])
    if head == "not" and len(expr) == 2:
        return f"(negb {_translate_bool_expr(expr[1], env)})"
    if head == "and" and len(expr) >= 3:
        parts = [_translate_bool_expr(a, env) for a in expr.items[1:]]
        return f"({' && '.join(parts)})"
    if head == "or" and len(expr) >= 3:
        parts = [_translate_bool_expr(a, env) for a in expr.items[1:]]
        return f"({' || '.join(parts)})"
    if head in ("<", "<=", ">", ">=") and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 == "Int" and s2 == "Int":
            op_map = {"<": "Z.ltb", "<=": "Z.leb", ">": "Z.gtb", ">=": "Z.geb"}
            return f"({op_map[head]} {t1} {t2})"
        raise TranslationError(f"Boolean comparison `{head}` on non-Int sorts ({s1}, {s2})")
    if head == "=" and len(expr) == 3:
        s1, t1 = _infer_term(expr[1], env)
        s2, t2 = _infer_term(expr[2], env)
        if s1 == "Int" and s2 == "Int":
            return f"(Z.eqb {t1} {t2})"
        if s1 == "Bool" and s2 == "Bool":
            return f"(Bool.eqb {t1} {t2})"
        if s1 == "addr" and s2 == "addr":
            return f"(MemAddr.addr_eqb {t1} {t2})"
        raise TranslationError(f"Boolean equality on unsupported sorts ({s1}, {s2})")
    if head == "fp.lt" and len(expr) == 3:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        mod = "Cfloat.F32" if s1 == "Float32" else "Cfloat.F64"
        return f"({mod}.ltb {t1} {t2})"
    if head == "fp.leq" and len(expr) == 3:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        mod = "Cfloat.F32" if s1 == "Float32" else "Cfloat.F64"
        return f"({mod}.leb {t1} {t2})"
    if head == "bit_testb" and len(expr) == 3:
        env.used_cbits = True
        _, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
        return f"(Cbits.bit_testb {t1} {t2})"
    if head == "separated" and len(expr) == 5:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.separatedb {' '.join(args)})"

    raise TranslationError(f"Unsupported bool-level SMT2 operator `{head}`")


def _translate_prop(expr: SExpr, env: _SortEnv) -> str:
    """Translate an SMT-LIB2 formula into a Rocq ``Prop`` preserving exact structure."""
    if isinstance(expr, SExprAtom):
        tok = expr.value
        if tok == "true":
            return "True"
        if tok == "false":
            return "False"
        if tok in env.var_names and env.var_sorts[tok] == "Bool":
            return f"({env.var_names[tok]} = true)"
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
            b_sort, b_rocq = _infer_term(b[1], env)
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
    if head == "=" and len(expr) == 3:
        # Check if both sides are Prop-only formulas vs value terms
        try:
            s1, t1 = _infer_term(expr[1], env)
            s2, t2 = _infer_term(expr[2], env)
            if s1 == "Real" and s2 == "Int":
                t2 = f"(IZR {t2})"
            elif s1 == "Int" and s2 == "Real":
                t1 = f"(IZR {t1})"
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
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.addr_le {' '.join(args)})"
    if head == "addr_lt" and len(expr) == 3:
        env.used_memory = True
        args = [_infer_term(a, env)[1] for a in expr.items[1:]]
        return f"(MemAddr.addr_lt {' '.join(args)})"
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
    if head == "eqmem" and len(expr) == 5:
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
        pred = "Cfloat.is_finite_f32" if s1 == "Float32" else "Cfloat.is_finite_f64"
        return f"({pred} {t1})"
    if head in ("fp.isNaN", "is_NaN_f32", "is_NaN_f64") and len(expr) == 2:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        pred = "Cfloat.is_NaN_f32" if (head == "is_NaN_f32" or s1 == "Float32") else "Cfloat.is_NaN_f64"
        return f"({pred} {t1})"
    if head in ("fp.lt", "fp.leq", "fp.gt", "fp.geq", "fp.eq") and len(expr) == 3:
        env.uses_reals_or_floats = True
        env.used_floats = True
        s1, t1 = _infer_term(expr[1], env)
        _, t2 = _infer_term(expr[2], env)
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

    raise TranslationError(f"Unsupported SMT2 Prop operator `{head}` in: {expr}")


def _build_rocq_file(
    theorem_name: str,
    goal_prop: str,
    env: _SortEnv,
) -> str:
    """Assemble a complete, self-contained Rocq 9.2 VC proof file with structured solver tactics."""
    lines: list[str] = [
        f"(** Auto-generated Rocq 9.2 WP Verification Condition: {theorem_name} *)",
        "From Stdlib Require Import ZArith Lia Bool.",
        "From WpWhy3IntMem Require Import IntMemPrelude CintRealization CdivRealization CbitsRealization MemAddrRealization MemoryRealization.",
    ]
    if env.uses_reals_or_floats:
        lines.extend(
            [
                "From Stdlib Require Import Reals Lra.",
                "From Flocq Require Import Core IEEE754.BinarySingleNaN.",
                "From WpWhy3FloatMath Require Import FlocqBridge CmathRealization CfloatRealization.",
            ]
        )

    lines.append("Open Scope Z_scope.")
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

    # Build universal parameter prefix for uninterpreted symbols
    uninterp_binders: list[str] = []
    if "region" in env.used_uninterpreted:
        uninterp_binders.append("(wp_region : Z -> Z)")
    if "linked" in env.used_uninterpreted:
        uninterp_binders.append("(wp_linked : MemAddr.malloc -> Prop)")
    if "sconst" in env.used_uninterpreted:
        uninterp_binders.append("(wp_sconst : Map.map MemAddr.addr Z -> Prop)")
    if "binit" in env.used_uninterpreted:
        uninterp_binders.append("(wp_binit : Z -> Prop)")

    if uninterp_binders:
        full_stmt = f"forall {' '.join(uninterp_binders)}, {goal_prop}"
    else:
        full_stmt = goal_prop

    # Capture the elaborated target proposition strictly BEFORE any helper lemmas
    # so the Rocq kernel can verify syntactic constr_eq invariance after helpers.
    lines.extend(
        [
            "",
            "Definition __wp_target_before : Prop :=",
            f"  {full_stmt}.",
        ]
    )

    # Helper lemmas for Flocq comparisons, Cdiv/Z.div/Cbits bounds, and MemAddr.shift (all Qed, zero axioms)
    if env.used_memory:
        lines.extend(
            [
                "",
                "Lemma wp_shift_eq_iff : forall (p : MemAddr.addr) (i j : Z),",
                "  MemAddr.shift p i = MemAddr.shift p j <-> i = j.",
                "Proof.",
                "  intros [b o] i j. unfold MemAddr.shift. cbn [MemAddr.base MemAddr.offset].",
                "  split; [intro H; injection H; lia | intro H; subst; reflexivity].",
                "Qed.",
            ]
        )

    if env.used_cdiv:
        lines.extend(
            [
                "",
                "Lemma wp_cdiv_nonneg_bounds : forall a b : Z, 0 <= a -> 0 < b -> 0 <= Cdiv.div a b <= a.",
                "Proof.",
                "  intros a b Ha Hb. unfold Cdiv.div, ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia].",
                "Qed.",
                "Lemma wp_cmod_nonneg_bounds : forall a b : Z, 0 <= a -> 0 < b ->",
                "  0 <= Cdiv.cmod a b < b /\\ Cdiv.div a b * b + Cdiv.cmod a b = a.",
                "Proof.",
                "  intros a b Ha Hb. unfold Cdiv.cmod, Cdiv.div, ComputerDivision.cmod, ComputerDivision.div.",
                "  rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod a b ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound a b ltac:(lia)). lia.",
                "Qed.",
                "Lemma wp_cdiv_le_mono_num : forall a b d : Z, 0 <= a -> a <= b -> 0 < d -> Cdiv.div a d <= Cdiv.div b d.",
                "Proof.",
                "  intros a b d Ha Hab Hd. unfold Cdiv.div, ComputerDivision.div.",
                "  rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_mono; lia.",
                "Qed.",
                "Lemma wp_cdiv_avg_bounds : forall a b : Z, 0 <= a -> 0 <= b ->",
                "  (a <= b -> a <= Cdiv.div (a + b) 2 <= b) /\\ (b <= a -> b <= Cdiv.div (a + b) 2 <= a).",
                "Proof.",
                "  intros a b Ha Hb. unfold Cdiv.div, ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod (a + b) 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)). split; intros; lia.",
                "Qed.",
                "Lemma wp_cdiv_half_diff : forall lo hi : Z, 0 <= lo -> lo <= hi -> lo <= lo + Cdiv.div (hi - lo) 2 <= hi.",
                "Proof.",
                "  intros lo hi Hlo Hlh. unfold Cdiv.div, ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod (hi - lo) 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound (hi - lo) 2 ltac:(lia)). lia.",
                "Qed.",
                "Lemma wp_cdiv_by2 : forall x : Z, 0 <= x -> 2 * Cdiv.div x 2 <= x /\\ x <= 2 * Cdiv.div x 2 + 1.",
                "Proof.",
                "  intros x Hx. unfold Cdiv.div, ComputerDivision.div.",
                "  rewrite Z.quot_div_nonneg by lia.",
                "  pose proof (Z.div_mod x 2 ltac:(lia)).",
                "  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.",
                "Qed.",
            ]
        )

    if env.used_zdiv:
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

    if env.used_cbits:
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

    if env.used_floats:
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

    lines.extend(
        [
            "",
            f"Theorem {theorem_name} :",
            f"  {full_stmt}.",
            "Proof.",
            "  intros.",
            "  (* Unfold SMT2 let-bindings so domain terms are visible to tactics *)",
            "  repeat match goal with x := _ |- _ => unfold x in *; clear x end.",
            "  (* Structured deterministic WP VC solver: zero axioms, zero Admitted *)",
            "  repeat match goal with",
            "  | H : _ /\\ _ |- _ => destruct H",
            "  | H : _ \\/ _ |- _ => destruct H",
            "  | |- _ /\\ _ => split",
            "  | |- _ -> _ => intro",
            "  | |- forall _, _ => intro",
            "  end;",
            "  repeat match goal with x := _ |- _ => unfold x in *; clear x end;",
            "  try subst;",
        ]
    )

    # Domain-tailored tactic cascade (fast, deterministic, terminates cleanly)
    tactic_steps: list[str] = [
        "  try (rewrite ?Cint.id_uint8, ?Cint.id_sint8, ?Cint.id_uint16, ?Cint.id_sint16, ?Cint.id_uint32, ?Cint.id_sint32, ?Cint.id_uint64, ?Cint.id_sint64 in * by (unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *; lia);",
        "       unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.is_uint128, Cint.is_sint128, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, Cint.max_uint128, Cint.max_sint128 in *; lia);",
        "  try (unfold Cint.to_uint8, Cint.to_sint8, Cint.to_uint16, Cint.to_sint16, Cint.to_uint32, Cint.to_sint32, Cint.to_uint64, Cint.to_sint64, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64, CintHelpers.to_uint_w, CintHelpers.to_sint_w, CintHelpers.max_uint_w, CintHelpers.max_sint_w in *;",
        "       repeat rewrite Z.mod_small in * by lia; lia);",
    ]

    if env.used_memory:
        tactic_steps.extend(
            [
                "  (* Fast polynomial Map.get/Map.set and valid_rw/valid_rd/shift solver *)",
                "  try solve [",
                "       unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.valid_obj, MemAddr.invalid, MemAddr.included, MemAddr.separated, MemAddr.shift, MemAddr.null, MemAddr.global, Memory.eqmem in *;",
                "       cbn [MemAddr.base MemAddr.offset] in *;",
                "       repeat match goal with",
                "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
                "       | H : _ /\\ _ |- _ => destruct H",
                "       end;",
                "       repeat match goal with",
                "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                "                 | rewrite Map.get_set_other in H by (intro Heq; try congruence; injection Heq; intros; lia) ]",
                "       | |- context[Map.get (Map.set _ _ _) _] =>",
                "           first [ rewrite Map.get_set_same",
                "                 | rewrite Map.get_set_other by (intro Heq; try congruence; injection Heq; intros; lia) ]",
                "       end;",
                "       unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *;",
                "       first [ congruence | lia ] ];",
                "  (* Handle mkaddr equality/disequality and chunk predicates without exponential splits *)",
                "  try solve [",
                "       unfold MemAddr.valid_rw, MemAddr.valid_rd, MemAddr.included, MemAddr.separated, MemAddr.shift in *;",
                "       cbn [MemAddr.base MemAddr.offset] in *;",
                "       repeat match goal with",
                "       | H : (?n > 0) -> _ |- _ => specialize (H ltac:(lia))",
                "       | H : _ /\\ _ |- _ => destruct H",
                "       | H : MemAddr.mkaddr _ _ = MemAddr.mkaddr _ _ |- _ => injection H; intros; clear H",
                "       | H : context[Map.get (Map.set ?m ?k ?v) ?k'] |- _ =>",
                "           first [ rewrite Map.get_set_same in H",
                "                 | rewrite Map.get_set_other in H by (intro Heq; try congruence; destruct k, k'; injection Heq; intros; lia) ]",
                "       | |- context[Map.get (Map.set ?m ?k ?v) ?k'] =>",
                "           first [ rewrite Map.get_set_same",
                "                 | rewrite Map.get_set_other by (intro Heq; try congruence; destruct k, k'; injection Heq; intros; lia) ]",
                "       end;",
                "       try (match goal with",
                "            | H : forall p : MemAddr.addr, _ |- context[Map.get _ ?q] => specialize (H q)",
                "            end);",
                "       unfold Cint.is_bool, Cint.is_uint8, Cint.is_sint8, Cint.is_uint16, Cint.is_sint16, Cint.is_uint32, Cint.is_sint32, Cint.is_uint64, Cint.is_sint64, Cint.max_uint8, Cint.max_sint8, Cint.max_uint16, Cint.max_sint16, Cint.max_uint32, Cint.max_sint32, Cint.max_uint64, Cint.max_sint64 in *;",
                "       first [ congruence | lia ] ];",
            ]
        )

    if env.used_cdiv:
        tactic_steps.extend(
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
                "       | |- context[Cdiv.div ?x 2] =>",
                "           match goal with",
                "           | H0 : 2 * Cdiv.div x 2 <= x /\\ x <= 2 * Cdiv.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       | H : context[Cdiv.div ?x 2] |- _ =>",
                "           match goal with",
                "           | H0 : 2 * Cdiv.div x 2 <= x /\\ x <= 2 * Cdiv.div x 2 + 1 |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_by2 x ltac:(lia))",
                "           end",
                "       end;",
                "       repeat match goal with",
                "       | |- context[Cdiv.div ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Cdiv.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[Cdiv.div ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= Cdiv.div a b <= a |- _ => fail 1",
                "           | _ => pose proof (wp_cdiv_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | |- context[Cdiv.cmod ?a ?b] =>",
                "           match goal with",
                "           | H0 : 0 <= Cdiv.cmod a b < b /\\ Cdiv.div a b * b + Cdiv.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       | H : context[Cdiv.cmod ?a ?b] |- _ =>",
                "           match goal with",
                "           | H0 : 0 <= Cdiv.cmod a b < b /\\ Cdiv.div a b * b + Cdiv.cmod a b = a |- _ => fail 1",
                "           | _ => pose proof (wp_cmod_nonneg_bounds a b ltac:(lia) ltac:(lia))",
                "           end",
                "       end;",
                "       unfold Cint.is_sint32, Cint.is_uint32, Cint.max_sint32, Cint.max_uint32 in *;",
                "       repeat match goal with | H : _ /\\ _ |- _ => destruct H end;",
                "       try lia; try (timeout 3 nia));",
            ]
        )

    if env.used_zdiv:
        tactic_steps.extend(
            [
                "  try (repeat match goal with",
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

    if env.used_cbits:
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

    if env.used_floats:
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
        "rewrite wp_shift_eq_iff; lia" if env.used_memory else "intro Heq; try congruence; injection Heq; intros; lia"
    )
    tactic_steps.extend(
        [
            "  (* Quantified array / loop invariant solver *)",
            "  try (",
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
            "       | H : exists _ : Z, _ |- _ => destruct H as [?kw ?Hkw]",
            "       | H : _ /\\ _ |- _ => destruct H",
            "       end;",
            "       (* Step 3: Simplify Map.get / Map.set and handle k = i step-update case splits *)",
            "       try (match goal with",
            "            | |- context[Map.get (Map.set _ (MemAddr.shift ?a ?idx) _) (MemAddr.shift ?a ?k)] =>",
            f"                destruct (Z.eq_dec k idx); [ subst; rewrite Map.get_set_same; try reflexivity; try lia | rewrite Map.get_set_other by ({shift_neq_tac}) ]",
            "            end);",
            "       repeat match goal with",
            "       | H : context[Map.get (Map.set _ _ _) _] |- _ =>",
            "           first [ rewrite Map.get_set_same in H",
            "                 | rewrite Map.get_set_other in H by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
            "       | |- context[Map.get (Map.set _ _ _) _] =>",
            "           first [ rewrite Map.get_set_same",
            "                 | rewrite Map.get_set_other by (intro Heq; try congruence; try (symmetry in Heq; congruence); injection Heq; intros; lia) ]",
            "       end;",
            "       (* Step 4: Normalize forced zero index in MemAddr.shift (e.g., 0 <= k <= 0) *)",
            "       try (match goal with",
            "            | |- context[MemAddr.shift ?a ?k] =>",
            "                assert (k = 0%Z) as __Hk0 by lia; rewrite __Hk0 in *; clear __Hk0; try lia; try congruence",
            "            end);",
            "       (* Step 5: Discharge existential goals by trying 0%Z and each Z variable in context *)",
            "       try (match goal with",
            "            | |- exists _ : Z, _ =>",
            "                first [ solve [ exists 0%Z; repeat split; try reflexivity; try lia; try congruence ]",
            "                      | match goal with",
            "                        | x : Z |- _ => solve [ exists x; repeat split; try reflexivity; try lia; try congruence ]",
            "                        end ]",
            "            end);",
            "       (* Step 6: Direct specialization of forall-quantified invariant on goal index k *)",
            "       try (match goal with",
            "            | H : forall _ : Z, _ |- context[MemAddr.shift _ ?k] =>",
            "                solve [",
            "                  pose proof (H k) as __Hinst;",
            "                  repeat match goal with",
            "                  | H0 : (?a <= ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                  | H0 : (?a < ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                  | H0 : (?a > ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                  | H0 : _ /\\ _ |- _ => destruct H0",
            "                  end; try congruence; try lia",
            "                ]",
            "            end);",
            "       (* Step 7: Step-preservation split k <= idx -> k = idx \\/ k < idx *)",
            "       try (match goal with",
            "            | Hle : ?k <= ?idx |- context[MemAddr.shift _ ?k] =>",
            "                solve [",
            "                  destruct (Z.eq_dec k idx);",
            "                  [ subst; try lia; try congruence",
            "                  | match goal with",
            "                    | H : forall _ : Z, _ |- _ =>",
            "                        pose proof (H k) as __Hinst;",
            "                        repeat match goal with",
            "                        | H0 : (?a <= ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                        | H0 : (?a < ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                        | H0 : (?a > ?b) -> _ |- _ => specialize (H0 ltac:(lia))",
            "                        | H0 : _ /\\ _ |- _ => destruct H0",
            "                        end; try congruence; try lia",
            "                    end ]",
            "                ]",
            "            end);",
            "       try congruence; try lia).",
        ]
    )

    lines.extend(tactic_steps)
    lines.extend(
        [
            "Qed.",
            "",
            "Lemma __wp_target_invariance : True.",
            "Proof.",
            "  let a := eval cbv delta [__wp_target_before] in __wp_target_before in",
            f"  let b := type of {theorem_name} in",
            "  constr_eq a b; exact I.",
            "Qed.",
            "",
            f"Print Assumptions {theorem_name}.",
            "",
        ]
    )
    return "\n".join(lines)


def build_target_invariance_harness(
    header_env: str,
    helper_block: str,
    theorem_name: str,
    target_stmt: str,
    proof_body: str,
) -> str:
    """Build a zero-Admitted Rocq 9.2 file verifying that ``helper_block`` does not alter ``target_stmt``.

    Elaborates ``__wp_target_before`` strictly before ``helper_block``, then proves
    ``theorem_name`` after ``helper_block`` and checks syntactic ``constr_eq`` invariance
    between the unfolded pre-helper definition and the kernel type of ``theorem_name``.
    """
    return "\n".join(
        [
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
            "",
            f"Print Assumptions {theorem_name}.",
            "",
        ]
    )


def translate_smt2_vc_to_rocq(
    smt2_text: str,
    vc_name: str,
) -> RocqTranslationResult:
    """Translate a Frama-C WP Why3 ``.smt2`` verification condition into Rocq 9.2."""
    digest = hashlib.sha256(smt2_text.encode("utf-8")).hexdigest()
    theorem_name = "vc_" + re.sub(r"[^A-Za-z0-9_]", "_", vc_name)
    try:
        goal_expr = _extract_goal_wp_expr(smt2_text)
        env = _SortEnv()
        goal_prop = _translate_prop(goal_expr, env)
        rocq_source = _build_rocq_file(theorem_name, goal_prop, env)
        return RocqTranslationResult(
            ok=True,
            vc_name=vc_name,
            theorem_name=theorem_name,
            smt2_sha256=digest,
            uses_reals_or_floats=env.uses_reals_or_floats,
            rocq_source=rocq_source,
            uninterpreted_params=tuple(sorted(env.used_uninterpreted)),
            chunk_predicates_used=tuple(sorted(env.used_chunks)),
        )
    except (SExprError, TranslationError, ValueError) as exc:
        return RocqTranslationResult(
            ok=False,
            vc_name=vc_name,
            theorem_name=theorem_name,
            smt2_sha256=digest,
            uses_reals_or_floats=False,
            error=str(exc),
        )


def _strip_rocq_comments_and_strings(text: str) -> str:
    """Strip nested ``(* ... *)`` comments and blank double-quoted string interiors."""
    out: list[str] = []
    depth = 0
    in_string = False
    i = 0
    n = len(text)
    while i < n:
        if depth == 0 and in_string:
            if text[i] == '"':
                if i + 1 < n and text[i + 1] == '"':
                    i += 2
                    continue
                in_string = False
                out.append('"')
            elif text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and text[i] == "*" and text[i + 1] == ")":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if text[i] == '"':
                in_string = True
                out.append('"')
            else:
                out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def audit_rocq_source_hygiene(rocq_source: str, *, require_invariance: bool = True) -> list[str]:
    """Fail-closed static check that a Rocq VC file has zero proof escapes or env hijacks."""
    stripped = _strip_rocq_comments_and_strings(rocq_source)
    violations: list[str] = []
    for kind, pattern in _FORBIDDEN_ROCQ_PATTERNS:
        if pattern.search(stripped):
            violations.append(f"forbidden_rocq_construct:{kind}")

    # Audit import and instance lines against strict canonical allowlists
    for raw_line in stripped.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if _IMPORT_LINE_RE.match(line) and line not in _ALLOWED_IMPORT_LINES:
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


def audit_rocq_assumptions(
    stdout_text: str,
    *,
    allow_reals_axioms: bool = False,
) -> dict[str, Any]:
    """Audit ``Print Assumptions`` output from ``coqc`` fail-closed.

    Returns ``{"ok": bool, "closed": bool, "axioms_used": list[str], "unexpected_axioms": list[str]}``.
    """
    text = stdout_text.strip()
    if "Closed under the global context" in text:
        return {
            "ok": True,
            "closed": True,
            "axioms_used": [],
            "unexpected_axioms": [],
            "assumption_class": "closed",
        }

    if "Axioms:" not in text:
        return {
            "ok": False,
            "closed": False,
            "axioms_used": [],
            "unexpected_axioms": ["missing_print_assumptions_output"],
            "assumption_class": "invalid",
        }

    after = text.split("Axioms:", 1)[1]
    axioms: list[str] = []
    for raw_line in after.splitlines():
        if not raw_line.strip():
            continue
        # Rocq Print Assumptions indents multi-line type continuations with leading whitespace.
        if raw_line[0].isspace():
            continue
        line = raw_line.strip()
        if ":" in line:
            ax_name = line.split(":", 1)[0].strip()
            if ax_name:
                axioms.append(ax_name)
        elif not axioms:
            axioms.append(line)

    allowed = ALLOWED_REALS_AXIOMS if allow_reals_axioms else frozenset()
    unexpected = sorted(ax for ax in axioms if ax not in allowed)
    ok = len(unexpected) == 0 and len(axioms) > 0
    return {
        "ok": ok,
        "closed": False,
        "axioms_used": sorted(set(axioms)),
        "unexpected_axioms": unexpected,
        "assumption_class": "stdlib_reals_only" if ok else "unexpected_axioms",
    }


def translate_smt2_file_to_rocq(smt2_path: Path, vc_name: str | None = None) -> RocqTranslationResult:
    """Read an ``.smt2`` file from disk and translate its ``;; Goal "wp"`` to Rocq 9.2."""
    name = vc_name or smt2_path.stem
    return translate_smt2_vc_to_rocq(smt2_path.read_text(encoding="utf-8"), name)
