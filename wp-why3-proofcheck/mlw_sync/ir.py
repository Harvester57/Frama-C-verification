"""Shared canonical structural IR for WhyML .mlw and Rocq 9.2 .v comparison.

Both ``whyml_parser`` and ``rocq_parser`` compile propositions and definitions
into the same ``StructuralFingerprint`` representation so that structural drift
(dropped guards, altered comparisons, swapped byte indices, changed constants,
missing/extra quantifiers, renamed predicates, or unproved realizations) is
detected fail-closed.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import asdict, dataclass, field
from typing import Any

# Canonical mapping from WhyML/Rocq type tokens to normalized base types.
TYPE_ALIASES: dict[str, str] = {
    "int": "int",
    "z": "int",
    "integer": "int",
    "offset": "int",
    "real": "real",
    "r": "real",
    "bool": "bool",
    "f32": "f32",
    "float32": "f32",
    "binary32": "f32",
    "f64": "f64",
    "float64": "f64",
    "binary64": "f64",
    "addr": "addr",
    "malloc": "malloc",
    "memory": "memory",
    "init": "init",
    "vblock": "vblock",
    "iblock": "iblock",
    "block": "block",
    "map": "map",
    "list": "list",
    "seq": "seq",
    "set": "set",
    "table": "table",
    "mode": "mode",
    "rounding_mode": "mode",
    "sign": "sign",
    "float_sign": "sign",
    "byte": "byte",
    "unit": "unit",
}

# Canonical symbol aliases across WhyML and Rocq realizations.
# Keys are lowercase (either qualified like "f32.eq" or unqualified like "rabs").
SYMBOL_ALIASES: dict[str, str] = {
    # Float32 / Float64 qualified names
    "f32.eq": "f32_eq",
    "f32_eq": "f32_eq",
    "feq_f32": "f32_eq",
    "f32.in_range": "f32_in_range",
    "f32_in_range": "f32_in_range",
    "f32.round": "f32_round",
    "f32_round": "f32_round",
    "f32.max_real": "f32_max_real",
    "f32_max_real": "f32_max_real",
    "f32.is_zero": "f32_is_zero",
    "f32_is_zero": "f32_is_zero",
    "is_zero_f32": "f32_is_zero",
    "f32.is_positive": "f32_is_positive",
    "f32_is_positive": "f32_is_positive",
    "is_positive_f32": "f32_is_positive",
    "f32.is_negative": "f32_is_negative",
    "f32_is_negative": "f32_is_negative",
    "is_negative_f32": "f32_is_negative",
    "f32.is_nan": "is_nan_f32",
    "f32.is_infinite": "is_infinite_f32",
    "f32.is_plus_infinity": "is_positive_infinite_f32",
    "f32.is_minus_infinity": "is_negative_infinite_f32",
    "f32.t'real": "of_f32",
    "f32.t'isfinite": "is_finite_f32",
    "f32.le": "le_f32",
    "f32.lt": "lt_f32",
    "f32.neg": "neg_f32",
    "f32.sqrt": "sqrt_f32",
    "f64.eq": "f64_eq",
    "f64_eq": "f64_eq",
    "feq_f64": "f64_eq",
    "f64.in_range": "f64_in_range",
    "f64_in_range": "f64_in_range",
    "f64.round": "f64_round",
    "f64_round": "f64_round",
    "f64.max_real": "f64_max_real",
    "f64_max_real": "f64_max_real",
    "f64.is_zero": "f64_is_zero",
    "f64_is_zero": "f64_is_zero",
    "is_zero_f64": "f64_is_zero",
    "f64.is_positive": "f64_is_positive",
    "f64_is_positive": "f64_is_positive",
    "is_positive_f64": "f64_is_positive",
    "f64.is_negative": "f64_is_negative",
    "f64_is_negative": "f64_is_negative",
    "is_negative_f64": "f64_is_negative",
    "f64.is_nan": "is_nan_f64",
    "f64.is_infinite": "is_infinite_f64",
    "f64.is_plus_infinity": "is_positive_infinite_f64",
    "f64.is_minus_infinity": "is_negative_infinite_f64",
    "f64.t'real": "of_f64",
    "f64.t'isfinite": "is_finite_f64",
    "f64.le": "le_f64",
    "f64.lt": "lt_f64",
    "f64.neg": "neg_f64",
    "f64.sqrt": "sqrt_f64",
    "cnv.to_float64": "to_float64",
    "to_float64": "to_float64",
    "cnv.to_float32": "to_float32",
    "to_float32": "to_float32",
    "rounding.rne": "rne",
    "mode_ne": "rne",
    "rne": "rne",
    "rounding.rna": "rna",
    "mode_na": "rna",
    "rna": "rna",
    "rounding.rtp": "rtp",
    "mode_up": "rtp",
    "rtp": "rtp",
    "rounding.rtn": "rtn",
    "mode_dn": "rtn",
    "rtn": "rtn",
    "rounding.rtz": "rtz",
    "mode_zr": "rtz",
    "rtz": "rtz",
    # Math / Reals / Ints
    "z.abs": "abs",
    "rabs": "abs",
    "abs": "abs",
    "rtrigo_def.exp": "exp",
    "exp": "exp",
    "rpower.ln": "log",
    "ln": "log",
    "log": "log",
    "rinv": "inv",
    "inv": "inv",
    "rsqr": "sqr",
    "sqr": "sqr",
    "r_sqrt.sqrt": "sqrt",
    "sqrt": "sqrt",
    "trigo.sin": "sin",
    "sin": "sin",
    "trigo.cos": "cos",
    "cos": "cos",
    "trigo.atan": "atan",
    "atan": "atan",
    "izr": "from_int",
    "from_int": "from_int",
    "z.pow": "power",
    "zpower": "power",
    "power": "power",
    "z.quot": "div",
    "cdiv": "div",
    "cd.div": "div",
    "div": "div",
    "z.rem": "mod",
    "cmod": "mod",
    "cd.mod": "mod",
    "mod": "mod",
    # Lists / Sequences / Maps / Booleans
    "l.cons": "cons",
    "s.l.cons": "cons",
    "cons": "cons",
    "l.nil": "nil",
    "s.l.nil": "nil",
    "nil": "nil",
    "s.length": "length",
    "l.length": "length",
    "zlength": "length",
    "length": "length",
    "m.get": "map_get",
    "get": "map_get",
    "m.set": "map_set",
    "set": "map_set",
    "true": "true",
    "false": "false",
    "s.create": "create",
    "set.mem": "set_mem",
    "set.empty": "set_empty",
    "set.add": "set_add",
    # Record fields
    "addr_base": "base",
    "base": "base",
    "addr_offset": "offset",
    "offset": "offset",
    # Cfloat sign constructors
    "positive": "positive",
    "negative": "negative",
    "nan_sign": "nan_sign",
}

# Known guard predicate names tracked explicitly in ``guards``.
GUARD_SYMBOLS: frozenset[str] = frozenset(
    {
        "is_finite_f32",
        "is_finite_f64",
        "f32_in_range",
        "f64_in_range",
        "is_nan_f32",
        "is_nan_f64",
        "is_infinite_f32",
        "is_infinite_f64",
        "is_positive_infinite_f32",
        "is_positive_infinite_f64",
        "is_negative_infinite_f32",
        "is_negative_infinite_f64",
        "f32_is_zero",
        "f64_is_zero",
        "f32_is_positive",
        "f32_is_negative",
        "f64_is_positive",
        "f64_is_negative",
        "valid_rd",
        "valid_rw",
        "valid_obj",
        "invalid",
        "separated",
        "included",
        "sepoffset",
        "statically_allocated",
        "is_bool",
        "is_uint",
        "is_sint",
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
        "vlist_eq",
        "eqmem",
        "beq_blocks",
        "binit",
        "region",
    }
)

# Canonical comparison operators.
# Note: '>' is canonicalized to '<' with swapped operands, and '>=' to '<='
# with swapped operands so '0 < x' and 'x > 0' normalize identically while
# '<' vs '<=' and 'a < b' vs 'b < a' remain strictly distinct!
COMPARISON_OPS: tuple[str, ...] = ("=", "<>", "<", "<=")

# Canonical mapping from canonical .mlw filename to expected Rocq realization path
# (relative to wp-why3-proofcheck/rocq/).
MLW_TO_ROCQ_REALIZATION: dict[str, str] = {
    "cdiv.mlw": "realizations_int_mem/CdivRealization.v",
    "cint.mlw": "realizations_int_mem/CintRealization.v",
    "cbits.mlw": "realizations_int_mem/CbitsRealization.v",
    "memaddr.mlw": "realizations_int_mem/MemAddrRealization.v",
    "memory.mlw": "realizations_int_mem/MemoryRealization.v",
    "sequence.mlw": "realizations_int_mem/SequenceRealization.v",
    "vlist.mlw": "realizations_int_mem/VlistRealization.v",
    "vset.mlw": "realizations_int_mem/VsetRealization.v",
    "membytes_le.mlw": "realizations_int_mem/MemBytesLERealization.v",
    "membytes_be.mlw": "realizations_int_mem/MemBytesBERealization.v",
    "cmath.mlw": "realizations_float_math/CmathRealization.v",
    "cfloat.mlw": "realizations_float_math/CfloatRealization.v",
}


def normalize_type(raw: str) -> str:
    """Normalize a WhyML or Rocq type expression into a canonical type label."""
    s = raw.strip()
    if not s:
        return "unknown"
    # Strip outer parens
    while s.startswith("(") and s.endswith(")") and _balanced_outer_parens(s):
        s = s[1:-1].strip()
    # Polymorphic type variable 'a or single uppercase letter A/B in Rocq
    if re.fullmatch(r"'[a-zA-Z0-9_]+", s):
        return "tvar"
    if re.fullmatch(r"[A-Z]", s) and s not in ("Z", "R"):
        return "tvar"
    # Function arrow type
    if "->" in s:
        return "fn"
    # Strip module qualifiers from head token (e.g. S.seq -> seq, VB.vblock -> vblock, M.map -> map)
    parts = s.split()
    head = parts[0]
    if "." in head:
        head = head.rsplit(".", 1)[-1]
    head_l = head.lower()
    if head_l in ("list", "seq", "set", "map", "block", "option"):
        return head_l
    if head_l in TYPE_ALIASES:
        return TYPE_ALIASES[head_l]
    # Rocq binary_float / binary32 / binary64
    if "binary_float" in s:
        if "24" in s and "128" in s:
            return "f32"
        if "53" in s and "1024" in s:
            return "f64"
    return head_l


def _balanced_outer_parens(s: str) -> bool:
    depth = 0
    for idx, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and idx < len(s) - 1:
                return False
    return depth == 0


def normalize_symbol(raw: str) -> str:
    """Normalize a WhyML or Rocq identifier/qualified symbol to canonical lowercase form."""
    s = raw.strip()
    sl = s.lower()
    if sl in SYMBOL_ALIASES:
        return SYMBOL_ALIASES[sl]
    if "." in sl:
        # Preserve f32/f64 precision prefix when qualified
        prefix, tail = sl.rsplit(".", 1)
        last_mod = prefix.rsplit(".", 1)[-1]
        if last_mod in ("f32", "f64"):
            key = f"{last_mod}.{tail}"
            if key in SYMBOL_ALIASES:
                return SYMBOL_ALIASES[key]
            return f"{last_mod}_{tail}"
        if tail in SYMBOL_ALIASES:
            return SYMBOL_ALIASES[tail]
        return tail
    return sl


def normalize_number(raw: str) -> str:
    """Normalize integer (decimal/hex) and real literals into canonical decimal strings."""
    s = raw.strip()
    if not s:
        return s
    # Hex integer
    if s.startswith(("0x", "0X")):
        return str(int(s, 16))
    # Plain integer
    if re.fullmatch(r"\d+", s):
        return str(int(s))
    # Decimal real like 0.0, 0., 1.0, 1., 0.5, 10.0
    if re.fullmatch(r"\d+\.\d*", s):
        int_part, frac_part = s.split(".", 1)
        int_norm = str(int(int_part))
        frac_norm = frac_part.rstrip("0")
        if not frac_norm:
            return int_norm
        return f"{int_norm}.{frac_norm}"
    return s


@dataclass(frozen=True)
class StructuralFingerprint:
    """Canonical structural AST fingerprint shared by WhyML and Rocq parsers."""

    quantifier_count: int = 0
    exists_count: int = 0
    binder_types: tuple[str, ...] = ()
    implication_count: int = 0
    iff_count: int = 0
    conj_count: int = 0
    disj_count: int = 0
    neg_count: int = 0
    if_count: int = 0
    match_count: int = 0
    match_branch_count: int = 0
    comparisons: dict[str, int] = field(default_factory=dict)
    comparison_directions: tuple[str, ...] = ()
    guards: tuple[str, ...] = ()
    symbols: dict[str, int] = field(default_factory=dict)
    numeric_constants: tuple[str, ...] = ()
    byte_offsets: tuple[int, ...] = ()
    constructors: tuple[str, ...] = ()
    field_accesses: tuple[str, ...] = ()
    has_false_literal: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "quantifier_count": self.quantifier_count,
            "exists_count": self.exists_count,
            "binder_types": list(self.binder_types),
            "implication_count": self.implication_count,
            "iff_count": self.iff_count,
            "conj_count": self.conj_count,
            "disj_count": self.disj_count,
            "neg_count": self.neg_count,
            "if_count": self.if_count,
            "match_count": self.match_count,
            "match_branch_count": self.match_branch_count,
            "comparisons": dict(sorted(self.comparisons.items())),
            "comparison_directions": list(self.comparison_directions),
            "guards": list(self.guards),
            "symbols": dict(sorted(self.symbols.items())),
            "numeric_constants": list(self.numeric_constants),
            "byte_offsets": list(self.byte_offsets),
            "constructors": list(self.constructors),
            "field_accesses": list(self.field_accesses),
            "has_false_literal": self.has_false_literal,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> StructuralFingerprint:
        return cls(
            quantifier_count=int(data.get("quantifier_count", 0)),
            exists_count=int(data.get("exists_count", 0)),
            binder_types=tuple(data.get("binder_types", ())),
            implication_count=int(data.get("implication_count", 0)),
            iff_count=int(data.get("iff_count", 0)),
            conj_count=int(data.get("conj_count", 0)),
            disj_count=int(data.get("disj_count", 0)),
            neg_count=int(data.get("neg_count", 0)),
            if_count=int(data.get("if_count", 0)),
            match_count=int(data.get("match_count", 0)),
            match_branch_count=int(data.get("match_branch_count", 0)),
            comparisons={str(k): int(v) for k, v in data.get("comparisons", {}).items()},
            comparison_directions=tuple(data.get("comparison_directions", ())),
            guards=tuple(data.get("guards", ())),
            symbols={str(k): int(v) for k, v in data.get("symbols", {}).items()},
            numeric_constants=tuple(data.get("numeric_constants", ())),
            byte_offsets=tuple(int(x) for x in data.get("byte_offsets", ())),
            constructors=tuple(data.get("constructors", ())),
            field_accesses=tuple(data.get("field_accesses", ())),
            has_false_literal=bool(data.get("has_false_literal", False)),
        )

    def digest(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


@dataclass(frozen=True)
class MlwDeclaration:
    """Single parsed declaration (obligation or definition) from a WhyML .mlw file."""

    file: str
    theory: str
    container_kind: str  # "theory" or "module"
    kind: str  # "axiom", "ac_axiom", "lemma", "let_lemma", "goal", "type", "function", "predicate", "constant"
    name: str
    line: int
    raw_statement: str
    fingerprint: StructuralFingerprint
    is_obligation: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "theory": self.theory,
            "container_kind": self.container_kind,
            "kind": self.kind,
            "name": self.name,
            "line": self.line,
            "is_obligation": self.is_obligation,
            "fingerprint_digest": self.fingerprint.digest(),
            "fingerprint": self.fingerprint.to_dict(),
        }


@dataclass(frozen=True)
class MlwFileSummary:
    """Parsed representation of one .mlw file."""

    file: str
    sha256: str
    size_bytes: int
    line_count: int
    theories: tuple[str, ...]
    modules: tuple[str, ...]
    ac_clones: int
    declarations: tuple[MlwDeclaration, ...]

    @property
    def obligations(self) -> list[MlwDeclaration]:
        return [d for d in self.declarations if d.is_obligation]

    @property
    def definitions(self) -> list[MlwDeclaration]:
        return [d for d in self.declarations if not d.is_obligation]

    def counts(self) -> dict[str, int]:
        axioms = sum(1 for d in self.declarations if d.kind == "axiom")
        ac_axioms = sum(1 for d in self.declarations if d.kind == "ac_axiom")
        lemmas = sum(1 for d in self.declarations if d.kind in ("lemma", "let_lemma"))
        goals = sum(1 for d in self.declarations if d.kind == "goal")
        types = sum(1 for d in self.declarations if d.kind == "type")
        functions = sum(1 for d in self.declarations if d.kind == "function")
        predicates = sum(1 for d in self.declarations if d.kind == "predicate")
        constants = sum(1 for d in self.declarations if d.kind == "constant")
        return {
            "theories": len(self.theories),
            "modules": len(self.modules),
            "types": types,
            "functions": functions,
            "predicates": predicates,
            "constants": constants,
            "axioms": axioms,
            "ac_clones": self.ac_clones,
            "ac_axioms": ac_axioms,
            "lemmas": lemmas,
            "goals": goals,
            "total_obligations": axioms + ac_axioms + lemmas + goals,
        }


@dataclass(frozen=True)
class RocqTheorem:
    """Single parsed Theorem/Lemma declaration inside a Rocq realization file."""

    file: str
    module: str
    kind: str  # "Theorem" or "Lemma"
    name: str
    line: int
    raw_statement: str
    terminator: str  # "Qed", "Defined", "Admitted", "Abort", "MISSING"
    fingerprint: StructuralFingerprint


@dataclass(frozen=True)
class RocqDefinition:
    """Single parsed Definition/Fixpoint/Inductive/Record inside a Rocq realization file."""

    file: str
    module: str
    kind: str  # "Definition", "Fixpoint", "Inductive", "Record"
    name: str
    line: int
    raw_body: str
    fingerprint: StructuralFingerprint


@dataclass(frozen=True)
class RocqForbiddenItem:
    """Forbidden construct inside a Rocq realization file (Admitted, Axiom, Parameter, etc.)."""

    file: str
    module: str
    kind: str
    name: str
    line: int
    detail: str


@dataclass(frozen=True)
class RocqFileSummary:
    """Parsed representation of one Rocq 9.2 realization file."""

    file: str
    modules: tuple[str, ...]
    theorems: tuple[RocqTheorem, ...]
    definitions: tuple[RocqDefinition, ...]
    forbidden: tuple[RocqForbiddenItem, ...]


@dataclass(frozen=True)
class DriftFinding:
    """One fail-closed structural or integrity drift finding."""

    severity: str  # "ERROR" or "WARNING"
    category: str
    file: str
    theory: str
    symbol: str
    message: str
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AuditReport:
    """Structured fail-closed drift audit report."""

    ok: bool
    mode: str
    files_checked: int
    obligations_checked: int
    definitions_checked: int
    error_count: int
    warning_count: int
    findings: tuple[DriftFinding, ...]
    per_file_summary: dict[str, dict[str, Any]] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "mode": self.mode,
            "files_checked": self.files_checked,
            "obligations_checked": self.obligations_checked,
            "definitions_checked": self.definitions_checked,
            "error_count": self.error_count,
            "warning_count": self.warning_count,
            "findings": [f.to_dict() for f in self.findings],
            "per_file_summary": self.per_file_summary,
        }


def strip_nested_comments(text: str) -> str:
    """Strip nested OCaml/WhyML/Rocq ``(* ... *)`` comments preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        if depth == 0 and ch == '"':
            in_string = not in_string
            out.append(ch)
            i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
            else:
                if ch == '"':
                    in_string = False
                out.append(ch)
                i += 1
        elif i + 1 < n and ch == "(" and text[i + 1] == "*":
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and i + 1 < n and ch == "*" and text[i + 1] == ")":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if ch == "\n" else " ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)
