"""Shared token-level structural fingerprinter for WhyML and Rocq expressions.

Compiles a WhyML proposition/definition body OR a Rocq proposition/definition
body into the exact same ``StructuralFingerprint`` IR so 1:1 structural
correspondence checking is alpha-invariant yet strictly fail-closed on any
semantic mutation (dropped guards, altered operators, swapped byte offsets,
changed numeric constants, dropped constructors, or modified quantifiers).
"""

from __future__ import annotations

import re
from collections import Counter
from dataclasses import dataclass

from .ir import (
    GUARD_SYMBOLS,
    StructuralFingerprint,
    normalize_number,
    normalize_symbol,
    normalize_type,
)

# Token specification shared across WhyML and Rocq.
_TOKEN_RE = re.compile(
    r"""
    (?P<WS>\s+)
    | (?P<HEX>0[xX][0-9a-fA-F]+)
    | (?P<FLOAT>\d+\.\d*(?![a-zA-Z_]))
    | (?P<INT>\d+)
    | (?P<SCOPE>%[a-zA-Z_][a-zA-Z0-9_]*)
    | (?P<OP3><->|<=\.|>=\.|<-)
    | (?P<OP2><=|>=|<>|!=|/\x5c|\x5c/|->|=>|&&|\|\||==|\+\+|<\.|>\.|\+\.|-\.|\*\.|/\.|\.\+|::|\.\.)
    | (?P<QUAL>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)
    | (?P<TVAR>'[a-zA-Z_][a-zA-Z0-9_]*)
    | (?P<IDENT>[A-Za-z_][A-Za-z0-9_']*)
    | (?P<SYM>[=<>+\-*/~:,;.()\[\]{}|@])
    """,
    re.VERBOSE,
)

# Keywords that are syntactic structure, never semantic symbols.
_KEYWORDS: frozenset[str] = frozenset(
    {
        "forall",
        "exists",
        "fun",
        "let",
        "in",
        "if",
        "then",
        "else",
        "match",
        "with",
        "end",
        "not",
        "as",
        "return",
        "for",
        "type",
        "prop",
        "sprop",
        "by",
        "so",
        "absurd",
        "true",
        "false",
        "begin",
        "assert",
        "variant",
        "requires",
        "ensures",
        "result",
        "rec",
        "ghost",
        "struct",
        "and",
        "or",
    }
)

_WHYML_COMP_OPS: dict[str, str] = {
    "=": "=",
    "<>": "<>",
    "!=": "<>",
    "<": "<",
    "<.": "<",
    "<=": "<=",
    "<=.": "<=",
    ">": ">",
    ">.": ">",
    ">=": ">=",
    ">=.": ">=",
}

_PREFIX_COMP_OPS: dict[str, str] = {
    "int.(<)": "<",
    "int.(<=)": "<=",
    "int.(>)": ">",
    "int.(>=)": ">=",
    "z.lt": "<",
    "z.le": "<=",
    "z.gt": ">",
    "z.ge": ">=",
    "z_ge_dec": ">=",
    "z.ge_dec": ">=",
    "z_le_dec": "<=",
    "z.le_dec": "<=",
    "z.eqb": "=",
    "eqb": "=",
    "z.leb": "<=",
    "z.ltb": "<",
    "rlt": "<",
    "rle": "<=",
    "rgt": ">",
    "rge": ">=",
    "qlt": "<",
    "qle": "<=",
}

_ARITH_OPS: dict[str, str] = {
    "+": "+",
    "+.": "+",
    "int.(+)": "+",
    "z.add": "+",
    "rplus": "+",
    "-": "-",
    "-.": "-",
    "int.(-)": "-",
    "z.sub": "-",
    "rminus": "-",
    "ropp": "-",
    "*": "*",
    "*.": "*",
    "int.(*)": "*",
    "z.mul": "*",
    "rmult": "*",
    "/": "/",
    "/.": "/",
    "rdiv": "/",
}


@dataclass(frozen=True)
class Tok:
    kind: str
    value: str


def tokenize(text: str) -> list[Tok]:
    """Tokenize WhyML or Rocq text (comments already stripped)."""
    # Pre-normalize WhyML qualified operator forms like `Int.(+)`, `Int.( * )`, `Int.(<)`, `M.(...)`, `F32.(.+)`
    cleaned = re.sub(r"Int\.\(\s*\*\s*\)", "Int.(*)", text)
    cleaned = re.sub(r"Int\.\(\s*\+\s*\)", "Int.(+)", cleaned)
    cleaned = re.sub(r"Int\.\(\s*-\s*\)", "Int.(-)", cleaned)
    cleaned = re.sub(r"Int\.\(\s*<\s*\)", "Int.(<)", cleaned)
    cleaned = re.sub(r"Int\.\(\s*<=\s*\)", "Int.(<=)", cleaned)
    cleaned = re.sub(r"Int\.\(\s*>\s*\)", "Int.(>)", cleaned)
    cleaned = re.sub(r"Int\.\(\s*>=\s*\)", "Int.(>=)", cleaned)
    # Strip Why3 attributes like [@ W:...]
    cleaned = re.sub(r"\[@[^\]]*\]", " ", cleaned)
    # Strip Rocq implicit/scope braces/markers like `(...)%Z`, `(...)%R`
    # Keep `%Z`/`%R` tokenized as SCOPE so we can skip them cleanly.

    tokens: list[Tok] = []
    pos = 0
    n = len(cleaned)
    while pos < n:
        # Check Int.(op) special tokens first
        if cleaned.startswith("Int.(", pos):
            end = cleaned.find(")", pos + 5)
            if end != -1 and end - pos <= 10:
                tokens.append(Tok("QUALOP", cleaned[pos : end + 1]))
                pos = end + 1
                continue
        m = _TOKEN_RE.match(cleaned, pos)
        if not m:
            pos += 1
            continue
        kind = m.lastgroup or "SYM"
        val = m.group(0)
        pos = m.end()
        if kind == "WS" or kind == "SCOPE":
            continue
        # Fix `<=.` matched as `<=` + `.` or `>=.` etc.
        tokens.append(Tok(kind, val))
    return tokens


def strip_whyml_triggers(tokens: list[Tok], start: int) -> int:
    """If ``tokens[start]`` is ``[`` (WhyML trigger list), return index past matching ``]``."""
    if start >= len(tokens) or tokens[start].value != "[":
        return start
    depth = 0
    i = start
    while i < len(tokens):
        if tokens[i].value == "[":
            depth += 1
        elif tokens[i].value == "]":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return start


def _infer_whyml_unannotated_type(var_name: str, body_text: str) -> str:
    """Best-effort local type inference for unannotated WhyML quantifier binders."""
    v = re.escape(var_name)
    # Real indicators (checked BEFORE F32./F64. because F32.in_range/F32.round/to_f32 take real!)
    if re.search(
        rf"\b(?:F32\.in_range|F64\.in_range|F32\.round|F64\.round|to_f32|to_f64|"
        rf"exp|log|log2|log10|sqrt|pow|sin|cos|atan|asin|acos|sqr)\b[^.;]*\b{v}\b",
        body_text,
    ):
        return "real"
    # Float32 / Float64 indicators
    if re.search(rf"\b(?:of_f32|is_finite_f32|F32\.\w+|sign_f32)\s*\(?\s*{v}\b", body_text):
        return "f32"
    if re.search(rf"\b(?:of_f64|is_finite_f64|F64\.\w+|sign_f64)\s*\(?\s*{v}\b", body_text):
        return "f64"
    if re.search(rf"\b{v}\b\s*(?:<\.|<=\.|>\.|>=\.|\+\.|-\.|\*\.|/\.|[<>]=?\s*\d+\.)", body_text):
        return "real"
    if re.search(rf"\d+\.\d*\s*(?:[<>]=?|<\.|<=\.|>\.|>=\.)\s*{v}\b", body_text):
        return "real"
    # Addr indicators
    if re.search(rf"\b{v}\.(?:base|offset)\b", body_text):
        return "addr"
    # Sequence / List indicators
    if re.search(rf"\bL\.Cons\s+\w+\s+{v}\b", body_text) or re.search(rf"\b{v}\s*\[", body_text):
        return "seq"
    if re.search(rf"\b(?:length|repeat|nth|concat|tail|head)\s+\(?\s*{v}\b", body_text):
        return "list"
    # Element of polymorphic list/seq (`Cons x l`)
    if re.search(rf"\b(?:L\.)?Cons\s+{v}\b", body_text):
        return "tvar"
    # Int indicators (e.g. `0 <= k`, `k < length`, `n > 0`, `k - 1`, `u[k]`)
    if re.search(rf"\b(?:0|1)\s*<=?\s*{v}\b|\b{v}\s*[<>]=?\s*(?:0|1|length)\b|\[\s*{v}\b", body_text):
        return "int"
    return "unknown"


def _parse_whyml_quantifier(
    tokens: list[Tok],
    pos: int,
    body_text: str,
) -> tuple[int, list[tuple[str, str]]]:
    """Parse WhyML quantifier binders after ``forall``/``exists`` up to ``.``.

    Returns ``(next_pos, [(var_name, normalized_type), ...])``.
    """
    binders: list[tuple[str, str]] = []
    pending_names: list[str] = []
    i = pos
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok.value == ".":
            for name in pending_names:
                binders.append((name, _infer_whyml_unannotated_type(name, body_text)))
            return i + 1, binders
        if tok.value == "[":
            # Flush any pending unannotated names before trigger
            for name in pending_names:
                binders.append((name, _infer_whyml_unannotated_type(name, body_text)))
            pending_names.clear()
            i = strip_whyml_triggers(tokens, i)
            continue
        if tok.value == ",":
            # Comma can separate `a, b: int` OR `x: 'a, u`
            # Look ahead: if we hit `:` before `.`, `[`, `,` (without another `:`), wait —
            # In WhyML: `forall a, b, n: int.` means a, b, n all have type int!
            # Whereas `forall x: 'a, u.` means x has type 'a (already flushed at `:`) and u is unannotated.
            i += 1
            continue
        if tok.value == ":":
            # Collect type tokens until `,` or `[` or `.` (respecting parens)
            i += 1
            type_toks: list[str] = []
            paren = 0
            while i < n:
                t = tokens[i]
                if t.value == "(":
                    paren += 1
                elif t.value == ")":
                    if paren == 0:
                        break
                    paren -= 1
                elif paren == 0 and t.value in (",", ".", "["):
                    break
                type_toks.append(t.value)
                i += 1
            norm_t = normalize_type(" ".join(type_toks))
            for name in pending_names:
                binders.append((name, norm_t))
            pending_names.clear()
            continue
        if tok.kind == "IDENT":
            pending_names.append(tok.value)
        i += 1
    for name in pending_names:
        binders.append((name, _infer_whyml_unannotated_type(name, body_text)))
    return i, binders


def _parse_rocq_quantifier(tokens: list[Tok], pos: int) -> tuple[int, list[tuple[str, str]], list[str]]:
    """Parse Rocq quantifier binders after ``forall``/``exists`` up to ``,``.

    Returns ``(next_pos, value_binders, type_param_names)``.
    """
    value_binders: list[tuple[str, str]] = []
    type_params: list[str] = []
    i = pos
    n = len(tokens)

    def _add_group(names: list[str], raw_type: str, is_implicit: bool = False) -> None:
        t_clean = raw_type.strip()
        if t_clean in ("Type", "Set", "SProp"):
            type_params.extend(names)
            return
        # Skip Rocq implicit typeclass constraints like `{_ : Inhabited A}` or `` `{Inhabited A} ``
        typeclass_heads = ("Inhabited", "DecEq", "EqDec", "Class")
        if t_clean.split(" ")[0] in typeclass_heads:
            return
        if is_implicit and t_clean == "unknown" and names and names[0] in typeclass_heads:
            return
        norm_t = normalize_type(t_clean)
        for nm in names:
            value_binders.append((nm, norm_t))

    pending: list[str] = []
    while i < n:
        tok = tokens[i]
        if tok.value == ",":
            for nm in pending:
                value_binders.append((nm, "unknown"))
            return i + 1, value_binders, type_params
        if tok.value in ("(", "{"):
            close = ")" if tok.value == "(" else "}"
            i += 1
            group_names: list[str] = []
            group_type: list[str] = []
            in_type = False
            depth = 1
            while i < n and depth > 0:
                t = tokens[i]
                if t.value == tok.value:
                    depth += 1
                    if in_type:
                        group_type.append(t.value)
                elif t.value == close:
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                    if in_type:
                        group_type.append(t.value)
                elif depth == 1 and t.value == ":" and not in_type:
                    in_type = True
                elif in_type:
                    group_type.append(t.value)
                elif t.kind == "IDENT":
                    group_names.append(t.value)
                i += 1
            if group_names:
                _add_group(
                    group_names,
                    " ".join(group_type) if in_type else "unknown",
                    is_implicit=(tok.value == "{"),
                )
            continue
        if tok.value == ":":
            i += 1
            type_toks: list[str] = []
            paren = 0
            while i < n:
                t = tokens[i]
                if t.value == "(":
                    paren += 1
                elif t.value == ")":
                    if paren == 0:
                        break
                    paren -= 1
                elif paren == 0 and t.value == ",":
                    break
                type_toks.append(t.value)
                i += 1
            _add_group(pending, " ".join(type_toks))
            pending.clear()
            continue
        if tok.kind == "IDENT":
            pending.append(tok.value)
        i += 1
    for nm in pending:
        value_binders.append((nm, "unknown"))
    return i, value_binders, type_params


def _extract_byte_offsets(text: str, lang: str) -> tuple[int, ...]:
    """Extract ordered byte offset indices (e.g. ``[0, 1, 2, 3]`` vs ``[3, 2, 1, 0]``).

    Captures:
    - WhyML ``b[o]`` / ``b[o+1]`` / ``b[o + 2]`` in ``bread_*bits``
    - WhyML ``set ... (o+3) b3`` / ``set ... o b0`` in ``bwrite_*bits``
    - Rocq ``get b o`` / ``get b (o + 1)`` / ``b o`` / ``b (o + 1)`` and
      ``set ... (o + 3) b3`` / ``set ... o b0`` in byte codecs/RWBytes
    """
    offsets: list[int] = []
    # Pattern 1: map indexing `ident[o]` or `ident[o + k]`
    for m in re.finditer(r"\b[a-zA-Z_][a-zA-Z0-9_]*\s*\[\s*([a-zA-Z_][a-zA-Z0-9_]*)(?:\s*\+\s*(\d+))?\s*\]", text):
        idx_var = m.group(1)
        delta = m.group(2)
        if delta is not None:
            offsets.append(int(delta))
        elif idx_var in ("o", "off", "ofs", "offset", "or", "ow", "i", "k"):
            offsets.append(0)

    if offsets:
        return tuple(offsets)

    # Pattern 2: `set <expr> (o + k) b_j` or `set <expr> o b_j` (WhyML or Rocq)
    # Match `(o + k) b<digits>` or `o b<digits>`
    set_matches = list(
        re.finditer(
            r"(?:\(\s*o\s*\+\s*(\d+)\s*\)|\b(o)\b)\s+b\d+\b",
            text,
        )
    )
    if set_matches:
        for m in set_matches:
            offsets.append(int(m.group(1)) if m.group(1) is not None else 0)
        return tuple(offsets)

    # Pattern 3: Rocq `get b (o + k)` / `get b o` / `M.get b (o + k)`
    if lang == "rocq":
        get_matches = list(
            re.finditer(
                r"\b(?:M\.)?get\s+[a-zA-Z_]\w*\s+(?:\(\s*o\s*\+\s*(\d+)\s*\)|\b(o)\b)",
                text,
            )
        )
        if get_matches:
            for m in get_matches:
                offsets.append(int(m.group(1)) if m.group(1) is not None else 0)
            return tuple(offsets)

    return ()


def _classify_operand(
    toks: list[Tok],
    bound_vars: set[str],
    seq_vars: set[str] | None = None,
) -> str:
    """Coarse operand classification for comparison direction signatures."""
    if not toks:
        return "e"
    # Strip outer parens
    inner = toks
    while len(inner) >= 2 and inner[0].value == "(" and inner[-1].value == ")":
        inner = inner[1:-1]
    if not inner:
        return "e"
    if len(inner) == 1:
        t = inner[0]
        if t.kind in ("INT", "FLOAT", "HEX"):
            num = normalize_number(t.value)
            return "0" if num == "0" else f"n:{num}"
        if t.kind == "IDENT":
            if t.value in ("R0",):
                return "0"
            if t.value in ("R1",):
                return "n:1"
            if t.value in ("Nil", "nil"):
                return "nil"
            if seq_vars and t.value in seq_vars:
                # WhyML `meta coercion function length`: comparing against a seq var means `length s` (expr).
                return "e"
            if t.value in bound_vars:
                return "v"
    if len(inner) == 2 and inner[0].value in ("-", "-.") and inner[1].kind in ("INT", "FLOAT", "HEX"):
        return f"n:-{normalize_number(inner[1].value)}"
    if any(normalize_symbol(t.value) == "nil" for t in inner) and len(inner) <= 3:
        return "nil"
    return "e"


def _analyze_comparisons(
    tokens: list[Tok],
    bound_vars: set[str],
    seq_vars: set[str] | None = None,
) -> tuple[Counter[str], list[str], int, list[str]]:
    """Scan tokens for infix & prefix comparisons, including chained inequalities.

    Returns ``(comp_counts, comp_directions, extra_conj_from_chains, derived_guards)``.
    """
    comp_counts: Counter[str] = Counter()
    comp_dirs: list[str] = []
    extra_conj = 0
    derived_guards: list[str] = []

    # 1. Handle prefix comparisons like `Int.(<) 0 x`, `Z.lt 0 x`, `Rlt a b`, `Z_ge_dec x 0`, `Z.eqb k 0`
    n = len(tokens)
    i = 0
    while i < n:
        tl = tokens[i].value.lower()
        if tl in _PREFIX_COMP_OPS:
            op = _PREFIX_COMP_OPS[tl]
            # Grab next two simple operands if available
            lhs_tok = tokens[i + 1 : i + 2] if i + 1 < n else []
            rhs_tok = tokens[i + 2 : i + 3] if i + 2 < n else []
            lhs_cls = _classify_operand(lhs_tok, bound_vars, seq_vars)
            rhs_cls = _classify_operand(rhs_tok, bound_vars, seq_vars)
            _record_comp(op, lhs_cls, rhs_cls, comp_counts, comp_dirs, derived_guards)
        i += 1

    # 2. Split token stream into atomic clause segments separated by logical connectives,
    #    then detect single or chained infix comparisons inside each segment.
    #    We do this at every parenthesis depth so `(0 <= i < 8)` and top-level `0 <= i < 8`
    #    are both analyzed accurately.
    _scan_infix_comparisons(tokens, bound_vars, comp_counts, comp_dirs, derived_guards, seq_vars)

    # Count chains (two or more ordering ops in same atomic expression without logical connective)
    extra_conj = _count_chained_comparisons(tokens)
    return comp_counts, comp_dirs, extra_conj, derived_guards


def _record_comp(
    raw_op: str,
    lhs_cls: str,
    rhs_cls: str,
    comp_counts: Counter[str],
    comp_dirs: list[str],
    derived_guards: list[str],
) -> None:
    """Canonicalize a comparison (flipping `>` to `<` and `>=` to `<=`) and extract guards."""
    if raw_op == ">":
        op = "<"
        lhs_cls, rhs_cls = rhs_cls, lhs_cls
    elif raw_op == ">=":
        op = "<="
        lhs_cls, rhs_cls = rhs_cls, lhs_cls
    else:
        op = raw_op

    comp_counts[op] += 1
    comp_dirs.append(f"{lhs_cls}{op}{rhs_cls}")

    if op == "<>" and ("0" in (lhs_cls, rhs_cls)):
        derived_guards.append("nonzero_guard")
    if op == "<>" and ("nil" in (lhs_cls, rhs_cls)):
        derived_guards.append("nonnil_guard")
    if op == "<=" and lhs_cls == "0":
        derived_guards.append("nonneg_guard")
    if op == "<" and lhs_cls == "0":
        derived_guards.append("pos_guard")


_LOGICAL_SPLITTERS: frozenset[str] = frozenset(
    {"->", "<->", "/\\", "\\/", "&&", "||", ",", ".", ";", "then", "else", "if", "in", "|", "=>"}
)


def _scan_infix_comparisons(
    tokens: list[Tok],
    bound_vars: set[str],
    comp_counts: Counter[str],
    comp_dirs: list[str],
    derived_guards: list[str],
    seq_vars: set[str] | None = None,
) -> None:
    """Scan all infix comparison operators, respecting parens and detecting chains."""
    n = len(tokens)
    # Build segments at each paren level recursively.
    idx = 0
    current_ops: list[tuple[int, str]] = []
    segment_start = 0

    def flush_segment(seg_end: int) -> None:
        if not current_ops:
            return
        for k, (op_idx, raw_op) in enumerate(current_ops):
            l_start = segment_start if k == 0 else current_ops[k - 1][0] + 1
            r_end = seg_end if k + 1 == len(current_ops) else current_ops[k + 1][0]
            ord_seq = seq_vars if raw_op in ("<", "<=", ">", ">=") else None
            lhs_cls = _classify_operand(tokens[l_start:op_idx], bound_vars, ord_seq)
            rhs_cls = _classify_operand(tokens[op_idx + 1 : r_end], bound_vars, ord_seq)
            _record_comp(raw_op, lhs_cls, rhs_cls, comp_counts, comp_dirs, derived_guards)

    while idx < n:
        v = tokens[idx].value
        if v == "(":
            # Find matching `)` and recurse inside it
            depth = 1
            j = idx + 1
            while j < n and depth > 0:
                if tokens[j].value == "(":
                    depth += 1
                elif tokens[j].value == ")":
                    depth -= 1
                j += 1
            _scan_infix_comparisons(
                tokens[idx + 1 : j - 1], bound_vars, comp_counts, comp_dirs, derived_guards, seq_vars
            )
            idx = j
            continue
        if v in _LOGICAL_SPLITTERS:
            flush_segment(idx)
            current_ops.clear()
            segment_start = idx + 1
            idx += 1
            continue
        if v in _WHYML_COMP_OPS:
            # Skip `=` that belongs to `let x = ...` or record `{ base = ... }`
            prev_val = tokens[idx - 1].value if idx > 0 else ""
            prev2_val = tokens[idx - 2].value if idx > 1 else ""
            if v == "=" and (prev2_val == "let" or prev_val in ("base", "offset") and prev2_val in ("{", ";", "with")):
                idx += 1
                continue
            current_ops.append((idx, _WHYML_COMP_OPS[v]))
        idx += 1
    flush_segment(n)


def _count_chained_comparisons(tokens: list[Tok]) -> int:
    """Count extra implicit conjunctions from chained ordering comparisons (e.g. `0 <= i < 8`)."""
    extra = 0
    n = len(tokens)
    idx = 0
    order_ops_in_seg = 0
    while idx < n:
        v = tokens[idx].value
        if v == "(":
            depth = 1
            j = idx + 1
            while j < n and depth > 0:
                if tokens[j].value == "(":
                    depth += 1
                elif tokens[j].value == ")":
                    depth -= 1
                j += 1
            extra += _count_chained_comparisons(tokens[idx + 1 : j - 1])
            idx = j
            continue
        if v in _LOGICAL_SPLITTERS or v in ("=", "<>", "!="):
            if order_ops_in_seg >= 2:
                extra += order_ops_in_seg - 1
            order_ops_in_seg = 0
        elif v in ("<", "<=", ">", ">=", "<.", "<=.", ">.", ">=."):
            order_ops_in_seg += 1
        idx += 1
    if order_ops_in_seg >= 2:
        extra += order_ops_in_seg - 1
    return extra


def fingerprint_formula(
    text: str,
    lang: str,
    *,
    extra_binders: list[tuple[str, str]] | None = None,
    constructors: tuple[str, ...] = (),
) -> StructuralFingerprint:
    """Build a ``StructuralFingerprint`` from a WhyML or Rocq formula/body.

    Args:
        text: Comment-stripped WhyML or Rocq formula or definition body.
        lang: ``"whyml"`` or ``"rocq"``.
        extra_binders: Pre-bound parameters (e.g. from ``let [rec] lemma (x: int)``
            or ``function f (x: int)``).
        constructors: Optional explicit algebraic type constructors.
    """
    tokens = tokenize(text)
    bound_vars: set[str] = set()
    seq_vars: set[str] = set()
    binder_types: list[str] = []
    quantifier_count = 0
    exists_count = 0

    if extra_binders:
        for nm, typ in extra_binders:
            bound_vars.add(nm)
            if typ == "seq":
                seq_vars.add(nm)
            binder_types.append(typ)
            quantifier_count += 1

    implication_count = 0
    iff_count = 0
    conj_count = 0
    disj_count = 0
    neg_count = 0
    if_count = 0
    match_count = 0
    match_branch_count = 0
    symbols: Counter[str] = Counter()
    guards: list[str] = []
    numeric_constants: list[str] = []
    field_accesses: list[str] = []
    has_false_literal = False

    # Pass 1: walk tokens to collect quantifiers, bound vars, connectives, symbols, constants.
    n = len(tokens)
    i = 0
    in_match_depth = 0
    in_match_pattern = False
    after_fun = False
    # Track body tokens excluding quantifier binder headers so comparisons/symbols don't double-count types.
    body_tokens: list[Tok] = []

    while i < n:
        tok = tokens[i]
        v = tok.value

        if v == "forall":
            if lang == "whyml":
                next_i, qbinders = _parse_whyml_quantifier(tokens, i + 1, text)
                for nm, typ in qbinders:
                    bound_vars.add(nm)
                    if typ == "seq":
                        seq_vars.add(nm)
                    binder_types.append(typ)
                    quantifier_count += 1
                i = next_i
                continue
            else:
                next_i, qbinders, tparams = _parse_rocq_quantifier(tokens, i + 1)
                for tp in tparams:
                    bound_vars.add(tp)
                for nm, typ in qbinders:
                    bound_vars.add(nm)
                    if typ == "seq":
                        seq_vars.add(nm)
                    binder_types.append(typ)
                    quantifier_count += 1
                i = next_i
                continue

        if v == "exists":
            if lang == "whyml":
                next_i, qbinders = _parse_whyml_quantifier(tokens, i + 1, text)
                for nm, _typ in qbinders:
                    bound_vars.add(nm)
                    exists_count += 1
                i = next_i
                continue
            else:
                next_i, qbinders, tparams = _parse_rocq_quantifier(tokens, i + 1)
                for tp in tparams:
                    bound_vars.add(tp)
                for nm, _typ in qbinders:
                    bound_vars.add(nm)
                    exists_count += 1
                i = next_i
                continue

        # Track `let x = ... in` local binder
        if v == "let" and i + 1 < n and tokens[i + 1].kind == "IDENT":
            bound_vars.add(tokens[i + 1].value)

        # Track `fun x ->` / `fun x =>`
        if v == "fun":
            after_fun = True
            j = i + 1
            while j < n and tokens[j].value not in ("->", "=>"):
                if tokens[j].kind == "IDENT":
                    bound_vars.add(tokens[j].value)
                j += 1
            i = j + 1
            continue

        # Track `match ... with | pat -> ... end`
        if v == "match":
            match_count += 1
            in_match_depth += 1
            body_tokens.append(tok)
            i += 1
            continue
        if v == "end" and in_match_depth > 0:
            in_match_depth -= 1
            in_match_pattern = False
            body_tokens.append(tok)
            i += 1
            continue
        if v == "|" and in_match_depth > 0:
            match_branch_count += 1
            in_match_pattern = True
            body_tokens.append(tok)
            i += 1
            continue
        if in_match_pattern:
            if v in ("->", "=>"):
                in_match_pattern = False
                body_tokens.append(tok)
                i += 1
                continue
            # Lowercase identifiers in match pattern are bound pattern variables
            if tok.value == "_":
                i += 1
                continue
            if tok.kind == "IDENT" and tok.value[0].islower():
                bound_vars.add(tok.value)
            elif tok.kind in ("IDENT", "QUAL"):
                sym = normalize_symbol(tok.value)
                if sym not in _KEYWORDS:
                    symbols[sym] += 1
            i += 1
            continue

        # Strip WhyML parenthesized type ascriptions like `(nil : list 'a)` from body_tokens
        if lang == "whyml" and v == ":":
            j = i + 1
            pdepth = 0
            while j < n:
                tv = tokens[j].value
                if tv == "(":
                    pdepth += 1
                elif tv == ")":
                    if pdepth == 0:
                        break
                    pdepth -= 1
                elif pdepth == 0 and tv in (",", ";", "->", "<->", "/\\", "\\/", "=", "<>", "<", "<=", ">", ">="):
                    break
                j += 1
            i = j
            continue

        # Connectives
        if v == "->":
            if after_fun:
                after_fun = False
            else:
                implication_count += 1
        elif v == "<->":
            iff_count += 1
        elif v in ("/\\", "&&"):
            conj_count += 1
        elif v in ("\\/", "||"):
            disj_count += 1
        elif v in ("not", "~", "negb"):
            neg_count += 1
        elif v == "if":
            if_count += 1

        body_tokens.append(tok)
        i += 1

    # Pass 2: scan body_tokens for symbols, constants, field accesses, guards, false literal.
    m = len(body_tokens)
    j = 0
    while j < m:
        tok = body_tokens[j]
        v = tok.value

        # Rocq fraction `(/ 2)` or `(1 / 2)` -> normalized constant `0.5`
        if (
            lang == "rocq"
            and v == "/"
            and j + 1 < m
            and body_tokens[j + 1].kind == "INT"
            and body_tokens[j + 1].value == "2"
        ):
            if j > 0 and body_tokens[j - 1].kind == "INT" and body_tokens[j - 1].value == "1":
                if numeric_constants and numeric_constants[-1] == "1":
                    numeric_constants[-1] = "0.5"
                else:
                    numeric_constants.append("0.5")
                j += 2
                continue
            if j == 0 or body_tokens[j - 1].value in ("(", " "):
                numeric_constants.append("0.5")
                j += 2
                continue

        # Negative numeric literal `-1`, `-. 1.0`
        if v in ("-", "-.") and j + 1 < m and body_tokens[j + 1].kind in ("INT", "FLOAT", "HEX"):
            prev_v = body_tokens[j - 1].value if j > 0 else ""
            is_unary = j == 0 or prev_v in (
                "(",
                "[",
                "=",
                "<>",
                "<",
                "<=",
                ">",
                ">=",
                "<.",
                "<=.",
                ">.",
                ">=.",
                "->",
                "<->",
                "/\\",
                "\\/",
                ",",
                "+",
                "-",
                "*",
                "/",
                "then",
                "else",
            )
            if is_unary:
                num_str = normalize_number(body_tokens[j + 1].value)
                numeric_constants.append(f"-{num_str}" if num_str != "0" else "0")
                j += 2
                continue

        if tok.kind in ("INT", "FLOAT", "HEX"):
            numeric_constants.append(normalize_number(v))
            j += 1
            continue

        # WhyML indexing & slicing `[...]` -> canonical map_get / map_set / prefix / suffix / slice
        if lang == "whyml" and v == "[":
            # Scan to matching `]`
            bdepth = 1
            k = j + 1
            has_update = False
            dotdot_pos = -1
            while k < m and bdepth > 0:
                kv = body_tokens[k].value
                if kv == "[":
                    bdepth += 1
                elif kv == "]":
                    bdepth -= 1
                    if bdepth == 0:
                        break
                elif bdepth == 1:
                    if kv == "<-":
                        has_update = True
                    elif kv == "..":
                        dotdot_pos = k
                k += 1
            if has_update:
                symbols["map_set"] += 1
            elif dotdot_pos != -1:
                if dotdot_pos == j + 1:
                    symbols["prefix"] += 1
                elif dotdot_pos == k - 1:
                    symbols["suffix"] += 1
                else:
                    symbols["slice"] += 1
            else:
                symbols["map_get"] += 1
            j += 1
            continue

        # WhyML record literal `{ base = ...; offset = ... }` and update `{ a1 with offset = ... }`
        if lang == "whyml" and v == "{":
            # Look ahead to matching `}`
            rdepth = 1
            k = j + 1
            has_with = False
            has_base_lbl = False
            has_offset_lbl = False
            while k < m and rdepth > 0:
                kv = body_tokens[k].value
                if kv == "{":
                    rdepth += 1
                elif kv == "}":
                    rdepth -= 1
                elif rdepth == 1:
                    if kv == "with":
                        has_with = True
                    elif kv == "base" and k + 1 < m and body_tokens[k + 1].value == "=":
                        has_base_lbl = True
                    elif kv == "offset" and k + 1 < m and body_tokens[k + 1].value == "=":
                        has_offset_lbl = True
                k += 1
            if has_with and has_offset_lbl:
                # `{ a1 with offset = ... }` implicitly copies `a1.base` (same as `mkaddr (base a1) off`)
                field_accesses.append("base")
                symbols["base"] += 1
                symbols["mkaddr"] += 1
            elif has_base_lbl and has_offset_lbl:
                # `{ base = b; offset = o }` is `mkaddr b o`
                symbols["mkaddr"] += 1
            j += 1
            continue

        # Skip WhyML record field labels (`base =`, `offset =`) inside `{ ... }`
        if lang == "whyml" and v in ("base", "offset") and j + 1 < m and body_tokens[j + 1].value == "=":
            prev_v = body_tokens[j - 1].value if j > 0 else ""
            if prev_v in ("{", ";", "with"):
                j += 2
                continue

        # Rocq unary `/` (Rinv) -> canonical `inv`
        if lang == "rocq" and v == "/":
            prev_v = body_tokens[j - 1].value if j > 0 else ""
            if j == 0 or prev_v in (
                "(",
                "=",
                "<>",
                "<",
                "<=",
                ">",
                ">=",
                "->",
                "<->",
                "/\\",
                "\\/",
                ",",
                "+",
                "-",
                "*",
                "/",
                "then",
                "else",
            ):
                symbols["inv"] += 1
                j += 1
                continue

        if tok.kind == "QUALOP":
            vl = v.lower()
            if vl in _ARITH_OPS:
                symbols[_ARITH_OPS[vl]] += 1
            j += 1
            continue

        if v in _ARITH_OPS:
            symbols[_ARITH_OPS[v]] += 1
            j += 1
            continue

        if v == "++":
            symbols["concat"] += 1
            j += 1
            continue

        if v == "==":
            symbols["seq_eq"] += 1
            j += 1
            continue

        if v == "false" or v == "False":
            has_false_literal = True
            j += 1
            continue

        # Record field access `p.base`, `p.offset`, `s.length` in QUAL tokens
        if tok.kind == "QUAL":
            if v.lower() in _PREFIX_COMP_OPS:
                j += 1
                continue
            parts = v.split(".")
            if len(parts) == 2 and parts[0] in bound_vars:
                fld = normalize_symbol(parts[1])
                field_accesses.append(fld)
                symbols[fld] += 1
                j += 1
                continue
            sym = normalize_symbol(v)
            if sym not in _KEYWORDS:
                symbols[sym] += 1
                if sym in GUARD_SYMBOLS:
                    guards.append(sym)
            j += 1
            continue

        if tok.kind == "IDENT":
            if v.lower() in _PREFIX_COMP_OPS:
                j += 1
                continue
            # Skip WhyML local module open syntax like `M.(...)` or `S.(...)`
            if j + 2 < m and body_tokens[j + 1].value == "." and body_tokens[j + 2].value == "(":
                j += 2
                continue
            # Skip Rocq sort `Set` (capitalized) while keeping `set` (Map.set)
            if v in ("Set", "Type", "Prop", "SProp"):
                j += 1
                continue
            # Rocq R0/R1 real constants
            if lang == "rocq" and v == "R0":
                numeric_constants.append("0")
                j += 1
                continue
            if lang == "rocq" and v == "R1":
                numeric_constants.append("1")
                j += 1
                continue
            if v in bound_vars or v == "_":
                # WhyML `meta coercion function length` on seq vars in ordering comparisons (`i <= s`)
                if lang == "whyml" and v in seq_vars:
                    prev_v = body_tokens[j - 1].value if j > 0 else ""
                    next_v = body_tokens[j + 1].value if j + 1 < m else ""
                    if prev_v in ("<", "<=", ">", ">=") or next_v in ("<", "<=", ">", ">="):
                        symbols["length"] += 1
                j += 1
                continue
            vl = v.lower()
            if vl in _KEYWORDS:
                j += 1
                continue
            sym = normalize_symbol(v)
            if sym in ("base", "offset"):
                field_accesses.append(sym)
            symbols[sym] += 1
            if sym in GUARD_SYMBOLS:
                guards.append(sym)
            j += 1
            continue

        j += 1

    # Pass 3: comparisons & chained inequalities
    comp_counts, comp_dirs, extra_conj, derived_guards = _analyze_comparisons(
        body_tokens, bound_vars, seq_vars if lang == "whyml" else None
    )
    conj_count += extra_conj
    guards.extend(derived_guards)

    # Detect overflow rounding guards explicitly (cfloat #164/#166)
    if "f32_round" in symbols and "f32_max_real" in symbols:
        if "is_negative_infinite_f32" in symbols:
            guards.append("overflow_round_guard_f32_neg")
        if "is_positive_infinite_f32" in symbols:
            guards.append("overflow_round_guard_f32_pos")
    if "f64_round" in symbols and "f64_max_real" in symbols:
        if "is_negative_infinite_f64" in symbols:
            guards.append("overflow_round_guard_f64_neg")
        if "is_positive_infinite_f64" in symbols:
            guards.append("overflow_round_guard_f64_pos")

    # Byte offsets
    byte_offsets = _extract_byte_offsets(text, lang)

    return StructuralFingerprint(
        quantifier_count=quantifier_count,
        exists_count=exists_count,
        binder_types=tuple(binder_types),
        implication_count=implication_count,
        iff_count=iff_count,
        conj_count=conj_count,
        disj_count=disj_count,
        neg_count=neg_count,
        if_count=if_count,
        match_count=match_count,
        match_branch_count=match_branch_count,
        comparisons=dict(sorted(comp_counts.items())),
        comparison_directions=tuple(comp_dirs),
        guards=tuple(sorted(guards)),
        symbols=dict(sorted(symbols.items())),
        numeric_constants=tuple(numeric_constants),
        byte_offsets=byte_offsets,
        constructors=constructors,
        field_accesses=tuple(field_accesses),
        has_false_literal=has_false_literal,
    )
