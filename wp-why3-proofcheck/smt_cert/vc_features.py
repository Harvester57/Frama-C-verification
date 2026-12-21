"""Fast, deterministic stdlib-only SMT-LIB2 AST feature extractor for WP VCs.

Designed for `<1 ms` median extraction latency over Frama-C WP / Why3 `.smt2`
files:
- Uses `smt_cert.sexpr.parse_sexprs` on the `;; Goal "wp"` section rather than
  parsing tens of kilobytes of Why3 standard prelude on every VC.
- Counts top-level preamble declarations via compiled regexes and only parses
  individual preamble user definitions when referenced free by the goal.
- Provides a strictly zero-false-positive `detect_static_tier1_blocker` check
  aligned with `smt_cert.vc_to_rocq.translate_smt2_vc_to_rocq`: it only flags
  VCs that Tier-1 Rocq translation is guaranteed to reject.
"""

from __future__ import annotations

import re
import time
from dataclasses import dataclass
from typing import Any

from .sexpr import SExpr, SExprAtom, SExprError, SExprList, is_atom, is_list, parse_sexprs

_GOAL_MARKER = ';; Goal "wp"'

_CINT_PREDICATES: frozenset[str] = frozenset(
    {
        "is_bool",
        "is_uint8",
        "is_sint8",
        "is_uint16",
        "is_sint16",
        "is_uint32",
        "is_sint32",
        "is_uint64",
        "is_sint64",
        "is_uint128",
        "is_sint128",
        "is_uint",
        "is_sint",
    }
)

_CINT_CONVERSIONS: frozenset[str] = frozenset(
    {
        "to_bool",
        "to_uint8",
        "to_sint8",
        "to_uint16",
        "to_sint16",
        "to_uint32",
        "to_sint32",
        "to_uint64",
        "to_sint64",
        "to_uint128",
        "to_sint128",
        "to_uint",
        "to_sint",
    }
)

_CHUNK_PREDICATES: frozenset[str] = frozenset(
    {
        "is_bool_chunk",
        "is_uint8_chunk",
        "is_sint8_chunk",
        "is_uint16_chunk",
        "is_sint16_chunk",
        "is_uint32_chunk",
        "is_sint32_chunk",
        "is_uint64_chunk",
        "is_sint64_chunk",
        "is_uint128_chunk",
        "is_sint128_chunk",
    }
)

_CDIV_OPS: frozenset[str] = frozenset({"div", "div1", "cdiv", "mod", "mod1", "cmod"})

_CBITS_OPS: frozenset[str] = frozenset({"land", "lor", "lxor", "lnot", "lsl", "lsr", "bit_test", "bit_testb"})

_MEMORY_OPS: frozenset[str] = frozenset(
    {
        "mk_addr",
        "addrqtmk",
        "int_of_addr",
        "addr_of_int",
        "static_malloc",
        "base",
        "offset",
        "shift",
        "null",
        "global",
        "region",
        "select",
        "store",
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
        "statically_allocated",
        "linked",
        "sconst",
        "scinit",
        "framed",
    }
)

_FLOAT_SUPPORTED_OPS: frozenset[str] = frozenset(
    {
        "fp",
        "fp.to_real",
        "of_f32",
        "of_f64",
        "to_f32",
        "to_f64",
        "fp.neg",
        "fp.isFinite32",
        "is_finite_f32",
        "fp.isFinite64",
        "is_finite_f64",
        "fp.isFinite",
        "is_NaN_f32",
        "is_NaN_f64",
        "fp.isNaN",
        "fp.lt",
        "fp.leq",
        "fp.gt",
        "fp.geq",
        "fp.eq",
    }
)

_FLOAT_FEATURE_EXTRA_OPS: frozenset[str] = frozenset(
    {
        "round_float",
        "round_double",
        "add_f32",
        "add_f64",
        "sub_f32",
        "sub_f64",
        "mul_f32",
        "mul_f64",
        "div_f32",
        "div_f64",
        "RNE",
        "RNA",
        "RTP",
        "RTN",
        "RTZ",
        "roundNearestTiesToEven",
        "roundNearestTiesToAway",
        "roundTowardPositive",
        "roundTowardNegative",
        "roundTowardZero",
    }
)

_CMATH_FEATURE_OPS: frozenset[str] = frozenset(
    {
        "/",
        "to_real",
        "sqrt",
        "exp",
        "log",
        "sin",
        "cos",
        "tan",
        "atan",
        "asin",
        "acos",
        "pow",
        "power",
        "floor",
        "ceil",
        "round",
        "truncate",
        "real_of_int",
    }
)

_BITVEC_FEATURE_OPS: frozenset[str] = frozenset(
    {
        "bvadd",
        "bvsub",
        "bvmul",
        "bvudiv",
        "bvurem",
        "bvsdiv",
        "bvsrem",
        "bvsmod",
        "bvand",
        "bvor",
        "bvxor",
        "bvnot",
        "bvneg",
        "bvshl",
        "bvlshr",
        "bvashr",
        "bvult",
        "bvule",
        "bvugt",
        "bvuge",
        "bvslt",
        "bvsle",
        "bvsgt",
        "bvsge",
        "bvcomp",
        "concat",
        "bv2nat",
    }
)

_SUPPORTED_ATOMIC_SORTS: frozenset[str] = frozenset({"Int", "Real", "Bool", "addr", "Float32", "Float64", "sign"})

_SUPPORTED_ATOMS: frozenset[str] = frozenset({"true", "false", "null", "Positive", "Negative", "NaN_Sign"})

# Exact set of built-in list heads translated by vc_to_rocq.py.
_SUPPORTED_HEADS: frozenset[str] = (
    frozenset(
        {
            "!",
            "let",
            "forall",
            "exists",
            "not",
            "and",
            "or",
            "=>",
            "=",
            "<->",
            "distinct",
            "ite",
            "+",
            "-",
            "*",
            "/",
            "<",
            "<=",
            ">",
            ">=",
            "abs",
            "min",
            "max",
            "to_real",
        }
    )
    | _CINT_PREDICATES
    | _CINT_CONVERSIONS
    | _CHUNK_PREDICATES
    | _CDIV_OPS
    | _CBITS_OPS
    | _MEMORY_OPS
    | _FLOAT_SUPPORTED_OPS
)

# Mirrors vc_to_rocq._BUILTIN_SMT_SYMBOLS + _WHY3_GLUE_RE: symbols skipped by
# _analyze_and_translate_preamble so they can NEVER become user_defs.
_PREAMBLE_SKIPPED_SYMBOLS: frozenset[str] = (
    frozenset(
        {
            "binit",
            "table_of_base",
            "table_to_offset",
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
    )
    | _SUPPORTED_HEADS
    | _SUPPORTED_ATOMS
)

_WHY3_GLUE_RE = re.compile(
    r"^(?:t2tb\d*|tb2t\d*|Tuple\d+|infix_.*|prefix_.*|mixfix_.*|Match_.*|proj_.*|Q_.*|(?:memcpy|eqmem)\d+)$"
)
_MEMCPY_EQMEM_RE = re.compile(r"^(?:memcpy|eqmem)\d*$")
_INT_LITERAL_RE = re.compile(r"^[0-9]+$")
_REAL_LITERAL_RE = re.compile(r"^[0-9]+\.[0-9]+$")


def _count_top_level_decls(text: str) -> tuple[int, int, int]:
    """Count top-level `(declare-fun`, `(declare-const`, and `(assert` commands fast."""
    if not text:
        return 0, 0, 0
    decl_fun = text.count("\n(declare-fun") + (1 if text.startswith("(declare-fun") else 0)
    decl_const = text.count("\n(declare-const") + (1 if text.startswith("(declare-const") else 0)
    asserts = text.count("\n(assert") + (1 if text.startswith("(assert") else 0)
    return decl_fun, decl_const, asserts


@dataclass(frozen=True)
class VcFeatures:
    """Compact syntactic and domain features extracted from a Frama-C WP SMT2 VC."""

    sexpr_node_count: int
    max_ast_depth: int
    assertion_count: int
    decl_fun_count: int
    decl_const_count: int
    forall_count: int
    exists_count: int
    let_count: int
    ite_count: int
    has_memory: bool
    has_mem_shift: bool
    has_map_get_set: bool
    has_separated: bool
    has_cint: bool
    has_cdiv: bool
    has_cbits: bool
    has_cfloat: bool
    has_cmath: bool
    has_nonlinear_mul: bool
    has_bitvec: bool
    static_tier1_blocker: str
    extraction_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "sexpr_node_count": self.sexpr_node_count,
            "max_ast_depth": self.max_ast_depth,
            "assertion_count": self.assertion_count,
            "decl_fun_count": self.decl_fun_count,
            "decl_const_count": self.decl_const_count,
            "forall_count": self.forall_count,
            "exists_count": self.exists_count,
            "let_count": self.let_count,
            "ite_count": self.ite_count,
            "has_memory": self.has_memory,
            "has_mem_shift": self.has_mem_shift,
            "has_map_get_set": self.has_map_get_set,
            "has_separated": self.has_separated,
            "has_cint": self.has_cint,
            "has_cdiv": self.has_cdiv,
            "has_cbits": self.has_cbits,
            "has_cfloat": self.has_cfloat,
            "has_cmath": self.has_cmath,
            "has_nonlinear_mul": self.has_nonlinear_mul,
            "has_bitvec": self.has_bitvec,
            "static_tier1_blocker": self.static_tier1_blocker,
            "extraction_ms": self.extraction_ms,
        }

    def to_numeric_vector(self) -> dict[str, float]:
        """Return deterministic float feature vector for decision-tree evaluation."""
        return {
            "sexpr_node_count": float(self.sexpr_node_count),
            "max_ast_depth": float(self.max_ast_depth),
            "assertion_count": float(self.assertion_count),
            "decl_fun_count": float(self.decl_fun_count),
            "decl_const_count": float(self.decl_const_count),
            "forall_count": float(self.forall_count),
            "exists_count": float(self.exists_count),
            "let_count": float(self.let_count),
            "ite_count": float(self.ite_count),
            "has_memory": 1.0 if self.has_memory else 0.0,
            "has_mem_shift": 1.0 if self.has_mem_shift else 0.0,
            "has_map_get_set": 1.0 if self.has_map_get_set else 0.0,
            "has_separated": 1.0 if self.has_separated else 0.0,
            "has_cint": 1.0 if self.has_cint else 0.0,
            "has_cdiv": 1.0 if self.has_cdiv else 0.0,
            "has_cbits": 1.0 if self.has_cbits else 0.0,
            "has_cfloat": 1.0 if self.has_cfloat else 0.0,
            "has_cmath": 1.0 if self.has_cmath else 0.0,
            "has_nonlinear_mul": 1.0 if self.has_nonlinear_mul else 0.0,
            "has_bitvec": 1.0 if self.has_bitvec else 0.0,
            "has_static_tier1_blocker": 1.0 if self.static_tier1_blocker else 0.0,
        }


def _is_preamble_skipped(name: str) -> bool:
    if name in _PREAMBLE_SKIPPED_SYMBOLS:
        return True
    if name.startswith("is_") and name.endswith("_chunk"):
        return True
    return bool(_WHY3_GLUE_RE.match(name))


def _is_supported_head(name: str) -> bool:
    return name in _SUPPORTED_HEADS or bool(_MEMCPY_EQMEM_RE.match(name))


def _is_numeric_literal(expr: SExpr) -> bool:
    cur = expr
    while is_list(cur, "!") and len(cur) >= 2:
        cur = cur[1]
    if is_list(cur, "-") and len(cur) == 2:
        cur = cur[1]
        while is_list(cur, "!") and len(cur) >= 2:
            cur = cur[1]
    if isinstance(cur, SExprAtom):
        v = cur.value
        return bool(_INT_LITERAL_RE.match(v) or _REAL_LITERAL_RE.match(v))
    return False


def _validate_sort(sort_expr: SExpr) -> tuple[str, bool, bool, bool, bool]:
    """Iteratively validate an SMT-LIB2 sort against `vc_to_rocq._parse_sort`.

    Returns ``(blocker, has_memory, has_cfloat, has_cmath, has_bitvec)``.
    """
    blocker = ""
    has_memory = False
    has_cfloat = False
    has_cmath = False
    has_bitvec = False
    stack: list[SExpr] = [sort_expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, SExprAtom):
            s = cur.value
            if s == "addr":
                has_memory = True
            elif s in ("Float32", "Float64", "sign"):
                has_cfloat = True
            elif s == "Real":
                has_cmath = True
            elif s not in _SUPPORTED_ATOMIC_SORTS and not blocker:
                blocker = f"unsupported_sort:{s}"
            continue
        if is_list(cur, "Array") and len(cur) == 3:
            has_memory = True
            stack.append(cur[1])
            stack.append(cur[2])
            continue
        if is_list(cur, "_") and len(cur) == 4 and is_atom(cur[1], "FloatingPoint"):
            if isinstance(cur[2], SExprAtom) and isinstance(cur[3], SExprAtom):
                eb, sb = cur[2].value, cur[3].value
                if (eb == "8" and sb == "24") or (eb == "11" and sb == "53"):
                    has_cfloat = True
                    continue
            has_cfloat = True
            if not blocker:
                blocker = "unsupported_sort:FloatingPoint"
            continue
        if is_list(cur, "_") and len(cur) >= 2 and is_atom(cur[1], "BitVec"):
            has_bitvec = True
            if not blocker:
                blocker = "unsupported_sort:BitVec"
            continue
        if not blocker:
            head_tok = cur[0].value if len(cur) > 0 and isinstance(cur[0], SExprAtom) else "compound"
            blocker = f"unsupported_sort:{head_tok}"
    return blocker, has_memory, has_cfloat, has_cmath, has_bitvec


def _is_valid_flocq_fp_literal(expr: SExprList) -> bool:
    if len(expr) != 4:
        return False
    a1, a2, a3 = expr[1], expr[2], expr[3]
    if not (isinstance(a1, SExprAtom) and isinstance(a2, SExprAtom) and isinstance(a3, SExprAtom)):
        return False
    s_tok, e_tok, m_tok = a1.value, a2.value, a3.value
    if not (s_tok.startswith("#b") and e_tok.startswith("#b") and m_tok.startswith("#b")):
        return False
    if len(s_tok) != 3:
        return False
    e_len = len(e_tok) - 2
    m_len = len(m_tok) - 2
    return (e_len == 8 and m_len == 23) or (e_len == 11 and m_len == 52)


def _extract_balanced_sexpr(text: str, start_idx: int) -> str | None:
    """Extract one balanced top-level S-expression starting at ``start_idx`` (which must be '(')."""
    n = len(text)
    if start_idx < 0 or start_idx >= n or text[start_idx] != "(":
        return None
    depth = 0
    i = start_idx
    while i < n:
        ch = text[i]
        if ch == ";":
            nl = text.find("\n", i)
            if nl == -1:
                return None
            i = nl + 1
            continue
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == '"':
                    if i + 1 < n and text[i + 1] == '"':
                        i += 2
                        continue
                    i += 1
                    break
                i += 1
            continue
        if ch == "|":
            end = text.find("|", i + 1)
            if end == -1:
                return None
            i = end + 1
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return text[start_idx : i + 1]
        i += 1
    return None


_PREAMBLE_NAMED_COMMENT_RE = re.compile(r'^;+\s*"([^"]+)"\s*$')
_Q_COMMENT_RE = re.compile(r'^;+\s*"Q_[^"]*"\s*$', re.MULTILINE)


def _strip_annot(expr: SExpr) -> SExpr:
    cur = expr
    while is_list(cur, "!") and len(cur) >= 2:
        cur = cur[1]
    return cur


def _is_int_lit_expr(expr: SExpr) -> bool:
    cur = _strip_annot(expr)
    if isinstance(cur, SExprAtom) and _INT_LITERAL_RE.match(cur.value):
        return True
    if is_list(cur, "-") and len(cur) == 2:
        inner = _strip_annot(cur[1])
        return isinstance(inner, SExprAtom) and bool(_INT_LITERAL_RE.match(inner.value))
    return False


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


def _has_valid_def_head(sym: str, formula: SExpr) -> bool:
    """Validate that a `'def`/`_def` assertion matches V1/V2 structural head shapes.

    Zero-FP contract: accepts arbitrarily nested `let`, parameter-sort `=>` guards,
    `ite` case-splits (`L_cmp`), `forall` binder permutation, symmetric
    `(= rhs (sym ...))`, and Class-3a/3b recursive definitions, while still
    rejecting forged non-definitional assertions such as `(assert false)` or
    non-sort guards like `(=> false (= (sym x) 1))`.
    """
    cur = _strip_annot(formula)
    param_names: set[str] = set()
    if is_list(cur, "forall") and len(cur) == 3 and isinstance(cur[1], SExprList):
        for binder in cur[1]:
            if isinstance(binder, SExprList) and len(binder) == 2 and isinstance(binder[0], SExprAtom):
                param_names.add(binder[0].value)
        cur = _strip_annot(cur[2])

    def _unwrap_check(node: SExpr, active_lets: frozenset[str]) -> bool:
        c = _strip_annot(node)
        if not isinstance(c, SExprList) or len(c) == 0 or not isinstance(c[0], SExprAtom):
            return False
        head = c[0].value
        if head in ("=", "<->") and len(c) == 3:
            lhs = _strip_annot(c[1])
            rhs = _strip_annot(c[2])
            return is_atom(lhs, sym) or is_list(lhs, sym) or is_atom(rhs, sym) or is_list(rhs, sym)
        if head == "let" and len(c) == 3 and isinstance(c[1], SExprList):
            new_lets = set(active_lets)
            for b in c[1]:
                if isinstance(b, SExprList) and len(b) == 2 and isinstance(b[0], SExprAtom):
                    new_lets.add(b[0].value)
            return _unwrap_check(c[2], frozenset(new_lets))
        if head == "ite" and len(c) == 4:
            return _unwrap_check(c[2], active_lets) and _unwrap_check(c[3], active_lets)
        if head == "=>" and len(c) >= 3:
            unshadowed = param_names - set(active_lets)
            if all(_is_param_sort_guard(g, unshadowed) for g in c.items[1:-1]):
                return _unwrap_check(c.items[-1], active_lets)
            return False
        return False

    return _unwrap_check(cur, frozenset())


def _extract_immediate_assert_after_comment(preamble_text: str, after_pos: int) -> str | None:
    """Extract the top-level `(assert ...)` immediately following a named `;; "..."` comment."""
    n = len(preamble_text)
    i = after_pos
    while i < n:
        ch = preamble_text[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            nl = preamble_text.find("\n", i)
            end = n if nl == -1 else nl
            line = preamble_text[i:end].strip()
            if _PREAMBLE_NAMED_COMMENT_RE.match(line):
                return None
            i = end + 1
            continue
        if ch == "(":
            raw = _extract_balanced_sexpr(preamble_text, i)
            if raw is not None and re.match(r"^\(\s*assert(?=[\s(])", raw):
                return raw
            return None
        return None
    return None


def _has_ground_table_eq(sym: str, expr: SExpr) -> bool:
    """Return True if ``expr`` is a ground `=` or `and`-conjunction mapping `(sym <int_lit>)` to an int literal."""
    stack: list[SExpr] = [expr]
    while stack:
        cur = _strip_annot(stack.pop())
        if is_list(cur, "and") and len(cur) >= 2:
            stack.extend(cur.items[1:])
            continue
        if is_list(cur, "=") and len(cur) >= 3:
            has_sym_app = False
            has_int_val = False
            for arg in cur.items[1:]:
                a = _strip_annot(arg)
                if is_list(a, sym) and len(a) == 2 and _is_int_lit_expr(a[1]):
                    has_sym_app = True
                elif _is_int_lit_expr(a):
                    has_int_val = True
            if has_sym_app and has_int_val:
                return True
    return False


def _has_v3_ground_table_q_candidate(preamble_text: str, sym: str) -> bool:
    """Return True if ``preamble_text`` has a V3 ground-table `;; "Q_*"` assertion for unary `(Int) -> Int` ``sym``.

    Zero-FP invariant: `vc_to_rocq._try_match_ground_table_q_asserts` requires at
    least one ground key equality `(= (sym <int_lit>) <int_lit>)` (or `and` thereof)
    under a `;; "Q_*"` comment. Any symbol matching this check is passed through to
    `vc_to_rocq` for fail-closed consistency validation, while unguarded `forall`
    axioms (`Q_mystery_ax`) and forged `(assert false)` (`Q_false`) remain blocked.
    """
    for m in _Q_COMMENT_RE.finditer(preamble_text):
        raw_assert = _extract_immediate_assert_after_comment(preamble_text, m.end())
        if raw_assert is None or sym not in raw_assert:
            continue
        try:
            a_parsed = parse_sexprs(raw_assert)
        except SExprError:
            continue
        if len(a_parsed) == 1 and is_list(a_parsed[0], "assert") and len(a_parsed[0]) == 2:
            if _has_ground_table_eq(sym, a_parsed[0][1]):
                return True
    return False


def _inspect_unknown_symbols_in_preamble(
    preamble_text: str,
    unknown_syms: set[str],
) -> tuple[str, dict[str, bool]]:
    """Verify unknown goal symbols against preamble user declarations/definitions.

    Returns ``(blocker, extra_domain_flags)``. Strictly zero false positives:
    only flags symbols that `vc_to_rocq._analyze_and_translate_preamble` is
    guaranteed to reject.
    """
    extra_flags = {
        "has_memory": False,
        "has_mem_shift": False,
        "has_map_get_set": False,
        "has_separated": False,
        "has_cint": False,
        "has_cdiv": False,
        "has_cbits": False,
        "has_cfloat": False,
        "has_cmath": False,
        "has_nonlinear_mul": False,
        "has_bitvec": False,
    }
    worklist = sorted(unknown_syms)
    visited: set[str] = set()

    while worklist:
        sym = worklist.pop()
        if sym in visited:
            continue
        visited.add(sym)

        # Built-in / Why3 glue symbols are skipped by _analyze_and_translate_preamble
        # and are not in _SUPPORTED_HEADS/_SUPPORTED_ATOMS -> guaranteed failure.
        if _is_preamble_skipped(sym):
            return f"unsupported_op:{sym}", extra_flags

        esc = re.escape(sym)
        def_match = re.search(rf"\(\s*define-fun\s+{esc}(?=[\s(])", preamble_text)
        if def_match is not None:
            raw_cmd = _extract_balanced_sexpr(preamble_text, def_match.start())
            if raw_cmd is None:
                continue
            try:
                parsed = parse_sexprs(raw_cmd)
            except SExprError:
                continue
            if len(parsed) != 1 or not is_list(parsed[0], "define-fun") or len(parsed[0]) != 5:
                continue
            cmd = parsed[0]
            if not isinstance(cmd[2], SExprList):
                continue
            # Validate parameter and return sorts
            param_names: list[str] = []
            for p in cmd[2]:
                if isinstance(p, SExprList) and len(p) == 2 and isinstance(p[0], SExprAtom):
                    param_names.append(p[0].value)
                    sb, sm, sf, sc, sbv = _validate_sort(p[1])
                    extra_flags["has_memory"] |= sm
                    extra_flags["has_cfloat"] |= sf
                    extra_flags["has_cmath"] |= sc
                    extra_flags["has_bitvec"] |= sbv
                    if sb:
                        return sb, extra_flags
            sb, sm, sf, sc, sbv = _validate_sort(cmd[3])
            extra_flags["has_memory"] |= sm
            extra_flags["has_cfloat"] |= sf
            extra_flags["has_cmath"] |= sc
            extra_flags["has_bitvec"] |= sbv
            if sb:
                return sb, extra_flags

            # Walk define-fun body to propagate domain flags & detect guaranteed blockers
            b_res = _walk_expr(cmd[4], initial_bound=frozenset(param_names), count_root_forall=True)
            for k in extra_flags:
                extra_flags[k] |= b_res["flags"][k]
            if b_res["blocker"]:
                return b_res["blocker"], extra_flags
            for dep in sorted(b_res["unknown_syms"]):
                if dep not in visited:
                    worklist.append(dep)
            continue

        decl_match = re.search(rf"\(\s*declare-fun\s+{esc}(?=[\s(])", preamble_text)
        if decl_match is None:
            # Neither define-fun nor declare-fun in preamble -> guaranteed TranslationError
            return f"undeclared_symbol:{sym}", extra_flags

        # Validate declare-fun sorts and check unary `(Int) -> Int` eligibility for V3 Q_* tables
        is_unary_int_to_int = False
        raw_decl = _extract_balanced_sexpr(preamble_text, decl_match.start())
        if raw_decl is not None:
            try:
                d_parsed = parse_sexprs(raw_decl)
                if (
                    len(d_parsed) == 1
                    and is_list(d_parsed[0], "declare-fun")
                    and len(d_parsed[0]) == 4
                    and isinstance(d_parsed[0][2], SExprList)
                ):
                    arg_sorts_decl = d_parsed[0][2].items
                    ret_sort_decl = d_parsed[0][3]
                    is_unary_int_to_int = (
                        len(arg_sorts_decl) == 1
                        and is_atom(arg_sorts_decl[0], "Int")
                        and is_atom(ret_sort_decl, "Int")
                    )
                    for s_expr in (*arg_sorts_decl, ret_sort_decl):
                        sb, sm, sf, sc, sbv = _validate_sort(s_expr)
                        extra_flags["has_memory"] |= sm
                        extra_flags["has_cfloat"] |= sf
                        extra_flags["has_cmath"] |= sc
                        extra_flags["has_bitvec"] |= sbv
                        if sb:
                            return sb, extra_flags
            except SExprError:
                pass

        # Check for definitional comment `;; "<sym>'def"`, `_def`, or `__def`
        # (For quoted symbols `|foo|`, conservatively check both exact and stripped.)
        cand_names = {sym}
        if sym.startswith("|") and sym.endswith("|") and len(sym) >= 2:
            cand_names.add(sym[1:-1])
        def_comment_match = None
        for cname in cand_names:
            cm = re.search(
                rf'^;+\s*"{re.escape(cname)}(?:\'def|__def|_def)"\s*$',
                preamble_text,
                re.MULTILINE,
            )
            if cm is not None:
                def_comment_match = cm
                break

        if def_comment_match is None:
            # V3: Unary `(Int) -> Int` symbols with ground-table `;; "Q_*"` assertions
            # (e.g. `L_tolower`, `L_hex_to_bin`) are validated fail-closed by vc_to_rocq.
            if is_unary_int_to_int and _has_v3_ground_table_q_candidate(preamble_text, sym):
                continue
            # Guaranteed rejection in vc_to_rocq.py: missing 'def/_def and no V3 Q_* table
            return f"uninterpreted_user_symbol:{sym}", extra_flags

        # Inspect the immediate assertion after the definitional comment:
        # allow V1 (`let`/`=>`/`ite`/binder-permuted/symmetric) and V2 (Class-3a/3b recursive)
        # definitional heads; still block malformed/forged heads (e.g. `(assert false)` or
        # non-sort guards like `(=> false ...)`).
        raw_assert = _extract_immediate_assert_after_comment(preamble_text, def_comment_match.end())
        if raw_assert is not None:
            try:
                a_parsed = parse_sexprs(raw_assert)
            except SExprError:
                a_parsed = []
            if len(a_parsed) == 1 and is_list(a_parsed[0], "assert") and len(a_parsed[0]) == 2:
                if not _has_valid_def_head(sym, a_parsed[0][1]):
                    return f"non_strict_user_def:{sym}", extra_flags

    return "", extra_flags


def _walk_expr(
    root: SExpr,
    *,
    initial_bound: frozenset[str] = frozenset(),
    count_root_forall: bool = False,
) -> dict[str, Any]:
    """Single iterative pass over an S-expression collecting AST counts, domain flags, and blockers."""
    node_count = 0
    max_depth = 0
    forall_count = 0
    exists_count = 0
    let_count = 0
    ite_count = 0

    has_memory = False
    has_mem_shift = False
    has_map_get_set = False
    has_separated = False
    has_cint = False
    has_cdiv = False
    has_cbits = False
    has_cfloat = False
    has_cmath = False
    has_nonlinear_mul = False
    has_bitvec = False

    blocker = ""
    unknown_syms: set[str] = set()

    # Stack frames: (node, depth, bound_vars, is_root_goal)
    stack: list[tuple[SExpr, int, frozenset[str], bool]] = [(root, 1, initial_bound, not count_root_forall)]

    while stack:
        cur, depth, bound, is_root_goal = stack.pop()
        node_count += 1
        if depth > max_depth:
            max_depth = depth

        if isinstance(cur, SExprAtom):
            tok = cur.value
            if cur.is_string:
                if not blocker:
                    blocker = "unsupported_string_literal"
                continue
            if tok in bound:
                continue
            if tok in _SUPPORTED_ATOMS:
                if tok == "null":
                    has_memory = True
                elif tok in ("Positive", "Negative", "NaN_Sign"):
                    has_cfloat = True
                continue
            if _INT_LITERAL_RE.match(tok):
                continue
            if _REAL_LITERAL_RE.match(tok):
                has_cmath = True
                continue
            if tok.startswith(("#b", "#x")):
                has_bitvec = True
                if not blocker:
                    blocker = "unsupported_bitvec_literal"
                continue
            if tok in _FLOAT_FEATURE_EXTRA_OPS:
                has_cfloat = True
            unknown_syms.add(tok)
            continue

        items = cur.items
        if not items:
            if not blocker:
                blocker = "empty_sexpr"
            continue

        head_node = items[0]
        if isinstance(head_node, SExprList):
            # Indexed operator in term/prop position such as `((_ to_fp 11 53) ...)` or `((_ extract 7 0) ...)`
            if is_list(head_node, "_"):
                op_name = (
                    head_node[1].value if len(head_node) >= 2 and isinstance(head_node[1], SExprAtom) else "indexed"
                )
                if op_name in (
                    "extract",
                    "zero_extend",
                    "sign_extend",
                    "rotate_left",
                    "rotate_right",
                    "repeat",
                ) or op_name.startswith("bv"):
                    has_bitvec = True
                elif "fp" in op_name or op_name.startswith("to_fp"):
                    has_cfloat = True
                if not blocker:
                    blocker = f"unsupported_indexed_op:{op_name}"
            elif not blocker:
                blocker = "unsupported_compound_head"
            # Still inspect arguments for domain feature flags
            for arg in items[1:]:
                stack.append((arg, depth + 1, bound, False))
            continue

        head = head_node.value

        # Unwrap annotation `(! inner :attr ...)` — vc_to_rocq ignores attributes!
        if head == "!" and len(items) >= 2:
            stack.append((items[1], depth + 1, bound, is_root_goal))
            continue

        # Standalone indexed symbol in term/prop position such as `(_ +zero 8 24)` or `(_ bv0 32)`
        if head == "_":
            op_name = items[1].value if len(items) >= 2 and isinstance(items[1], SExprAtom) else "indexed"
            if op_name.startswith("bv") or op_name == "BitVec":
                has_bitvec = True
            elif op_name in ("+zero", "-zero", "+oo", "-oo", "NaN", "FloatingPoint"):
                has_cfloat = True
            if not blocker:
                blocker = f"unsupported_indexed_op:{op_name}"
            continue

        # Quantifiers
        if head in ("forall", "exists") and len(items) == 3 and isinstance(items[1], SExprList):
            if head == "forall":
                if not is_root_goal:
                    forall_count += 1
            else:
                exists_count += 1
            new_names: list[str] = []
            for binder in items[1]:
                if isinstance(binder, SExprList) and len(binder) == 2 and isinstance(binder[0], SExprAtom):
                    new_names.append(binder[0].value)
                    sb, sm, sf, sc, sbv = _validate_sort(binder[1])
                    has_memory |= sm
                    has_cfloat |= sf
                    has_cmath |= sc
                    has_bitvec |= sbv
                    if sb and not blocker:
                        blocker = sb
            stack.append((items[2], depth + 1, bound | frozenset(new_names), False))
            continue

        # Let bindings
        if head == "let" and len(items) == 3 and isinstance(items[1], SExprList):
            let_count += 1
            let_names: list[str] = []
            for binder in items[1]:
                if isinstance(binder, SExprList) and len(binder) == 2 and isinstance(binder[0], SExprAtom):
                    let_names.append(binder[0].value)
                    stack.append((binder[1], depth + 1, bound, False))
            stack.append((items[2], depth + 1, bound | frozenset(let_names), False))
            continue

        # IEEE-754 concrete literal `(fp #bS #bE #bM)` — do NOT treat #b args as bitvectors
        if head == "fp" and len(items) == 4:
            has_cfloat = True
            if not _is_valid_flocq_fp_literal(cur) and not blocker:
                blocker = "unsupported_fp_literal"
            continue

        # Structural counts
        if head == "ite":
            ite_count += 1

        # Domain flags
        if head in _CINT_PREDICATES or head in _CINT_CONVERSIONS:
            has_cint = True
        elif head in _CHUNK_PREDICATES:
            has_cint = True
            has_memory = True
        elif head in _CDIV_OPS:
            has_cdiv = True
        elif head in _CBITS_OPS:
            has_cbits = True
        elif head in _MEMORY_OPS or _MEMCPY_EQMEM_RE.match(head):
            has_memory = True
            if head == "shift":
                has_mem_shift = True
            elif head in ("select", "store"):
                has_map_get_set = True
            elif head == "separated":
                has_separated = True
        elif head in _FLOAT_SUPPORTED_OPS or head in _FLOAT_FEATURE_EXTRA_OPS or head.startswith("fp."):
            has_cfloat = True
        elif head in _CMATH_FEATURE_OPS:
            has_cmath = True
        elif head in _BITVEC_FEATURE_OPS or head.startswith("bv"):
            has_bitvec = True

        if head == "*" and len(items) >= 3:
            non_const = 0
            for arg in items[1:]:
                if not _is_numeric_literal(arg):
                    non_const += 1
                    if non_const >= 2:
                        has_nonlinear_mul = True
                        break

        if head not in bound and not _is_supported_head(head):
            unknown_syms.add(head)

        for arg in items[1:]:
            stack.append((arg, depth + 1, bound, False))

    return {
        "node_count": node_count,
        "max_depth": max_depth,
        "forall_count": forall_count,
        "exists_count": exists_count,
        "let_count": let_count,
        "ite_count": ite_count,
        "flags": {
            "has_memory": has_memory,
            "has_mem_shift": has_mem_shift,
            "has_map_get_set": has_map_get_set,
            "has_separated": has_separated,
            "has_cint": has_cint,
            "has_cdiv": has_cdiv,
            "has_cbits": has_cbits,
            "has_cfloat": has_cfloat,
            "has_cmath": has_cmath,
            "has_nonlinear_mul": has_nonlinear_mul,
            "has_bitvec": has_bitvec,
        },
        "blocker": blocker,
        "unknown_syms": unknown_syms,
    }


def extract_vc_features(smt2_text: str) -> VcFeatures:
    """Extract deterministic syntactic and domain features from a WP SMT-LIB2 VC."""
    t0 = time.perf_counter()

    marker_idx = smt2_text.rfind(_GOAL_MARKER)
    if marker_idx == -1:
        decl_fun_count, decl_const_count, assertion_count = _count_top_level_decls(smt2_text)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return VcFeatures(
            sexpr_node_count=0,
            max_ast_depth=0,
            assertion_count=assertion_count,
            decl_fun_count=decl_fun_count,
            decl_const_count=decl_const_count,
            forall_count=0,
            exists_count=0,
            let_count=0,
            ite_count=0,
            has_memory=False,
            has_mem_shift=False,
            has_map_get_set=False,
            has_separated=False,
            has_cint=False,
            has_cdiv=False,
            has_cbits=False,
            has_cfloat=False,
            has_cmath=False,
            has_nonlinear_mul=False,
            has_bitvec="BitVec" in smt2_text,
            static_tier1_blocker="missing_goal_wp_marker",
            extraction_ms=round(elapsed_ms, 4),
        )

    preamble_text = smt2_text[:marker_idx]
    tail_text = smt2_text[marker_idx + len(_GOAL_MARKER) :]

    decl_fun_count, decl_const_count, assertion_count = _count_top_level_decls(preamble_text)

    try:
        tail_exprs = parse_sexprs(tail_text)
    except SExprError:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return VcFeatures(
            sexpr_node_count=0,
            max_ast_depth=0,
            assertion_count=assertion_count,
            decl_fun_count=decl_fun_count,
            decl_const_count=decl_const_count,
            forall_count=0,
            exists_count=0,
            let_count=0,
            ite_count=0,
            has_memory=False,
            has_mem_shift=False,
            has_map_get_set=False,
            has_separated=False,
            has_cint=False,
            has_cdiv=False,
            has_cbits=False,
            has_cfloat=False,
            has_cmath=False,
            has_nonlinear_mul=False,
            has_bitvec=False,
            static_tier1_blocker="sexpr_parse_error",
            extraction_ms=round(elapsed_ms, 4),
        )

    goal_expr: SExpr | None = None
    structural_blocker = ""
    for expr in tail_exprs:
        if is_list(expr, "declare-fun"):
            decl_fun_count += 1
        elif is_list(expr, "declare-const"):
            decl_const_count += 1
        elif is_list(expr, "assert"):
            assertion_count += 1
            if goal_expr is None and not structural_blocker:
                if len(expr) == 2 and is_list(expr[1], "not") and len(expr[1]) == 2:
                    goal_expr = expr[1][1]
                else:
                    structural_blocker = "goal_wp_not_negated"

    if goal_expr is None:
        blocker = structural_blocker or "missing_goal_wp_assert"
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return VcFeatures(
            sexpr_node_count=0,
            max_ast_depth=0,
            assertion_count=assertion_count,
            decl_fun_count=decl_fun_count,
            decl_const_count=decl_const_count,
            forall_count=0,
            exists_count=0,
            let_count=0,
            ite_count=0,
            has_memory=False,
            has_mem_shift=False,
            has_map_get_set=False,
            has_separated=False,
            has_cint=False,
            has_cdiv=False,
            has_cbits=False,
            has_cfloat=False,
            has_cmath=False,
            has_nonlinear_mul=False,
            has_bitvec=False,
            static_tier1_blocker=blocker,
            extraction_ms=round(elapsed_ms, 4),
        )

    walk = _walk_expr(goal_expr, initial_bound=frozenset(), count_root_forall=False)
    flags = walk["flags"]
    blocker = walk["blocker"]

    if not blocker and walk["unknown_syms"]:
        pre_blocker, extra_flags = _inspect_unknown_symbols_in_preamble(preamble_text, walk["unknown_syms"])
        for k, v in extra_flags.items():
            flags[k] |= v
        if pre_blocker:
            blocker = pre_blocker

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return VcFeatures(
        sexpr_node_count=walk["node_count"],
        max_ast_depth=walk["max_depth"],
        assertion_count=assertion_count,
        decl_fun_count=decl_fun_count,
        decl_const_count=decl_const_count,
        forall_count=walk["forall_count"],
        exists_count=walk["exists_count"],
        let_count=walk["let_count"],
        ite_count=walk["ite_count"],
        has_memory=flags["has_memory"],
        has_mem_shift=flags["has_mem_shift"],
        has_map_get_set=flags["has_map_get_set"],
        has_separated=flags["has_separated"],
        has_cint=flags["has_cint"],
        has_cdiv=flags["has_cdiv"],
        has_cbits=flags["has_cbits"],
        has_cfloat=flags["has_cfloat"],
        has_cmath=flags["has_cmath"],
        has_nonlinear_mul=flags["has_nonlinear_mul"],
        has_bitvec=flags["has_bitvec"],
        static_tier1_blocker=blocker,
        extraction_ms=round(elapsed_ms, 4),
    )


def detect_static_tier1_blocker(smt2_text: str) -> str:
    """Return a concise non-empty blocker reason iff Tier-1 Rocq translation is guaranteed to fail.

    Zero-false-positive contract: returns ``""`` whenever ``translate_smt2_vc_to_rocq``
    could possibly succeed (including borderline or complex user definitions).
    """
    return extract_vc_features(smt2_text).static_tier1_blocker
