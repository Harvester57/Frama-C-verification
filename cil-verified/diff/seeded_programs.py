"""Seeded UB-free C99 programs for Part C of the Cil_core differential.

One generator produces, from the same abstract syntax:
  - the C program (printed observations ``key=value`` / Eva show_each);
  - the exact Python truth of every observation (x86_64, gcc/clang
    implementation-defined choices: modulo conversion to signed kinds,
    arithmetic right shift of negative values);
  - the OCaml cases of the extracted model (seeded_cases.ml), built with the
    constructors of Cil_core_rocq.expr / otype / init, so that the Part E
    harness recomputes every observation with the verified operations.

Each program has three sections:
  1. integer expressions over literal operands (constant expressions, also
     placed as enumerator values when the value fits in int, so that the
     CIL front end folds them in every mode) and over non-const global
     variables;
  2. a random struct layout (members of every integer kind, arrays,
     bit-fields including zero-width ones, packed or not): sizeof,
     alignment, offsetof of every named non-bit-field member, and the
     signedness of the promoted type of every bit-field;
  3. a designated initializer of a fixed nested aggregate (global and
     local).

The defect shapes of the nine live defects are excluded by construction:
  - no expression has undefined behavior in any subexpression (excludes
    constfold_overflow_wrap and constfold_absorb_ub);
  - no floating-point value (excludes the two double-rounding defects);
  - globals are neither const nor volatile (excludes both
    substitute_const_globals defects);
  - a brace list never follows an explicit initialization of an element of
    the same subobject (excludes desig_brace_reinit_stale);
  - no union initializer, no VLA (excludes the two rejections).
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field

C_TYPES = [
    "_Bool",
    "char",
    "signed char",
    "unsigned char",
    "short",
    "unsigned short",
    "int",
    "unsigned int",
    "long",
    "unsigned long",
    "long long",
    "unsigned long long",
]
ML_IK = [
    "IBool",
    "IChar",
    "ISChar",
    "IUChar",
    "IShort",
    "IUShort",
    "IInt",
    "IUInt",
    "ILong",
    "IULong",
    "ILongLong",
    "IULongLong",
]
SIZE = [1, 1, 1, 1, 2, 2, 4, 4, 8, 8, 8, 8]
SIGNED = [False, True, True, False, True, False, True, False, True, False, True, False]
RANK = [0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
INT, LL, ULL = 6, 10, 11

UNOPS = ["ONeg", "OBNot", "OLNot"]
UNOP_C = {"ONeg": "-", "OBNot": "~", "OLNot": "!"}
ARITH = ["OAdd", "OSub", "OMul", "ODiv", "OMod", "OBAnd", "OBOr", "OBXor"]
SHIFT = ["OShl", "OShr"]
CMP = ["OEq", "ONe", "OLt", "OGt", "OLe", "OGe"]
LOGIC = ["OLAnd", "OLOr"]
BIN_C = {
    "OAdd": "+",
    "OSub": "-",
    "OMul": "*",
    "ODiv": "/",
    "OMod": "%",
    "OShl": "<<",
    "OShr": ">>",
    "OBAnd": "&",
    "OBOr": "|",
    "OBXor": "^",
    "OEq": "==",
    "ONe": "!=",
    "OLt": "<",
    "OGt": ">",
    "OLe": "<=",
    "OGe": ">=",
    "OLAnd": "&&",
    "OLOr": "||",
}


def bits(k: int) -> int:
    return 8 * SIZE[k]


def kmin(k: int) -> int:
    return -(2 ** (bits(k) - 1)) if SIGNED[k] else 0


def kmax(k: int) -> int:
    if k == 0:
        return 1
    return 2 ** (bits(k) - 1) - 1 if SIGNED[k] else 2 ** bits(k) - 1


def conv(k: int, v: int) -> int:
    if k == 0:
        return 0 if v == 0 else 1
    m = 2 ** bits(k)
    if SIGNED[k]:
        return (v + m // 2) % m - m // 2
    return v % m


def promote(k: int) -> int:
    return INT if RANK[k] < RANK[INT] else k


def uac(a: int, b: int) -> int:
    a, b = promote(a), promote(b)
    if a == b:
        return a
    if SIGNED[a] == SIGNED[b]:
        return a if RANK[a] > RANK[b] else b
    u, s = (a, b) if not SIGNED[a] else (b, a)
    if RANK[u] >= RANK[s]:
        return u
    if SIZE[s] > SIZE[u]:
        return s
    return s + 1


def s64(v: int) -> int:
    return conv(LL, v)


def quot(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


# ---------------------------------------------------------------------------
# expressions: (ml, c, kind, value or None for UB anywhere, constant?)
# ---------------------------------------------------------------------------


@dataclass
class Ex:
    ml: str
    c: str
    k: int
    v: int | None
    const: bool


def zs(v: int) -> str:
    return f'(zs "{v}")'


def cast(e: Ex, k: int) -> Ex:
    if e.k == k:
        return e
    v = None if e.v is None else conv(k, e.v)
    return Ex(f"(ECast ({ML_IK[k]}, {e.ml}))", f"(({C_TYPES[k]})({e.c}))", k, v, e.const)


def lit(v: int) -> Ex:
    k = LL if v <= 2**63 - 1 else ULL
    suffix = "LL" if k == LL else "ULL"
    if v == -(2**63):
        c = "(-9223372036854775807LL - 1)"
    else:
        c = f"{v}{suffix}" if v >= 0 else f"(-{-v}{suffix})"
    return Ex(f"(EConst ({zs(v)}, {ML_IK[k]}))", c, k, v, True)


class Gen:
    def __init__(self, rnd: random.Random, nvars: int) -> None:
        self.r = rnd
        self.vars: list[tuple[int, int]] = []
        for _ in range(nvars):
            k = self.r.choice([3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2])
            self.vars.append((k, self.rand_in(k)))

    def rand_in(self, k: int) -> int:
        r = self.r.random()
        lo, hi = kmin(k), kmax(k)
        if r < 0.25:
            return self.r.choice([lo, hi, 0, 1, -1 if SIGNED[k] else hi - 1])
        if r < 0.6:
            return self.r.randint(max(lo, -300), min(hi, 300))
        return self.r.randint(lo, hi)

    def leaf(self, allow_vars: bool) -> Ex:
        if allow_vars and self.vars and self.r.random() < 0.5:
            i = self.r.randrange(len(self.vars))
            k, v = self.vars[i]
            return Ex(f"(EVar ({i}, {ML_IK[k]}))", f"x{i}", k, conv(k, v), False)
        k = self.r.choice([6, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5, 0])
        if self.r.random() < 0.15:
            # out-of-range literal converted to k (C99 6.3.1.3, gcc/clang modulo)
            v = self.r.randint(-(2**40), 2**40)
            v = max(min(v, 2**63 - 1), -(2**63) + 1)
            return cast(lit(v), k)
        v = self.rand_in(k)
        if v == -(2**63):
            v += 1
        return cast(lit(v), k)

    def expr(self, depth: int, allow_vars: bool) -> Ex:
        if depth == 0 or self.r.random() < 0.2:
            return self.leaf(allow_vars)
        c = self.r.random()
        if c < 0.12:
            a = self.expr(depth - 1, allow_vars)
            op = self.r.choice(UNOPS)
            if op == "OLNot":
                v = None if a.v is None else int(a.v == 0)
                return Ex(f"(EUn (OLNot, {a.ml}, IInt))", f"(!({a.c}))", INT, v, a.const)
            k = promote(a.k)
            a2 = cast(a, k)
            if a2.v is None:
                v = None
            elif op == "ONeg":
                v = -a2.v if not SIGNED[k] or kmin(k) <= -a2.v <= kmax(k) else None
                v = None if v is None else (v if SIGNED[k] else conv(k, v))
            else:
                v = conv(k, ~a2.v)
            return Ex(f"(EUn ({op}, {a2.ml}, {ML_IK[k]}))", f"({UNOP_C[op]}({a2.c}))", k, v, a.const)
        if c < 0.22:
            a = self.expr(depth - 1, allow_vars)
            k = self.r.randrange(12)
            return (
                cast(a, k)
                if a.k != k
                else Ex(f"(ECast ({ML_IK[k]}, {a.ml}))", f"(({C_TYPES[k]})({a.c}))", k, a.v, a.const)
            )
        if c < 0.3:
            t = self.expr(depth - 1, allow_vars)
            a = self.expr(depth - 1, allow_vars)
            b = self.expr(depth - 1, allow_vars)
            k = uac(a.k, b.k)
            a2, b2 = cast(a, k), cast(b, k)
            v = None if (t.v is None or a2.v is None or b2.v is None) else (a2.v if t.v != 0 else b2.v)
            return Ex(
                f"(ECond ({t.ml}, {a2.ml}, {b2.ml}, {ML_IK[k]}))",
                f"(({t.c}) ? ({a2.c}) : ({b2.c}))",
                k,
                v,
                t.const and a.const and b.const,
            )
        a = self.expr(depth - 1, allow_vars)
        b = self.expr(depth - 1, allow_vars)
        const = a.const and b.const
        if c < 0.72:
            op = self.r.choice(ARITH)
            k = uac(a.k, b.k)
            a2, b2 = cast(a, k), cast(b, k)
            v = self.arith(op, k, a2.v, b2.v)
            return Ex(
                f"(EBin ({op}, {a2.ml}, {b2.ml}, {ML_IK[k]}, {ML_IK[k]}))",
                f"(({a2.c}) {BIN_C[op]} ({b2.c}))",
                k,
                v,
                const,
            )
        if c < 0.82:
            op = self.r.choice(SHIFT)
            k1, k2 = promote(a.k), promote(b.k)
            if self.r.random() < 0.7:
                b = cast(lit(self.r.randrange(bits(k1))), k2)
            a2, b2 = cast(a, k1), cast(b, k2)
            v = None
            if a2.v is not None and b2.v is not None and 0 <= b2.v < bits(k1):
                if op == "OShr":
                    v = a2.v >> b2.v
                elif not SIGNED[k1]:
                    v = conv(k1, a2.v << b2.v)
                elif a2.v >= 0 and (a2.v << b2.v) <= kmax(k1):
                    v = a2.v << b2.v
            return Ex(
                f"(EBin ({op}, {a2.ml}, {b2.ml}, {ML_IK[k1]}, {ML_IK[k1]}))",
                f"(({a2.c}) {BIN_C[op]} ({b2.c}))",
                k1,
                v,
                const,
            )
        if c < 0.93:
            op = self.r.choice(CMP)
            k = uac(a.k, b.k)
            a2, b2 = cast(a, k), cast(b, k)
            v = None
            if a2.v is not None and b2.v is not None:
                x, y = a2.v, b2.v
                v = int({"OEq": x == y, "ONe": x != y, "OLt": x < y, "OGt": x > y, "OLe": x <= y, "OGe": x >= y}[op])
            return Ex(
                f"(EBin ({op}, {a2.ml}, {b2.ml}, {ML_IK[k]}, IInt))",
                f"(({a2.c}) {BIN_C[op]} ({b2.c}))",
                INT,
                v,
                const,
            )
        op = self.r.choice(LOGIC)
        v = None
        if a.v is not None and b.v is not None:
            v = int(a.v != 0 and b.v != 0) if op == "OLAnd" else int(a.v != 0 or b.v != 0)
        return Ex(f"(EBin ({op}, {a.ml}, {b.ml}, IInt, IInt))", f"(({a.c}) {BIN_C[op]} ({b.c}))", INT, v, const)

    @staticmethod
    def arith(op: str, k: int, a: int | None, b: int | None) -> int | None:
        if a is None or b is None:
            return None
        if op in ("OAdd", "OSub", "OMul"):
            r = a + b if op == "OAdd" else a - b if op == "OSub" else a * b
            if SIGNED[k]:
                return r if kmin(k) <= r <= kmax(k) else None
            return conv(k, r)
        if op in ("ODiv", "OMod"):
            if b == 0:
                return None
            q = quot(a, b)
            if SIGNED[k] and not kmin(k) <= q <= kmax(k):
                return None
            return conv(k, q) if op == "ODiv" else conv(k, a - b * q)
        r = a & b if op == "OBAnd" else a | b if op == "OBOr" else a ^ b
        return conv(k, r)

    def ub_free(self, depth: int, allow_vars: bool, need_var: bool) -> Ex:
        for _ in range(500):
            e = self.expr(depth, allow_vars)
            if e.v is not None and (not need_var or not e.const) and (allow_vars or e.const):
                return e
        raise RuntimeError("no UB-free expression found")


# ---------------------------------------------------------------------------
# layouts
# ---------------------------------------------------------------------------

BF_KINDS = [6, 7, 3, 5, 4, 11, 10, 0]


@dataclass
class Member:
    name: str
    decl: str
    fd: tuple[int, int, int, int]
    bf: tuple[int, int] | None  # (kind, width) for a named bit-field
    has_offset: bool


def gen_layout(r: random.Random) -> tuple[bool, list[Member]]:
    packed = r.random() < 0.25
    mem: list[Member] = []
    for i in range(r.randint(2, 6)):
        c = r.random()
        name = f"m{i}"
        if c < 0.4:
            k = r.randrange(12)
            mem.append(Member(name, f"{C_TYPES[k]} {name}", (SIZE[k], SIZE[k], -1, 0), None, True))
        elif c < 0.55:
            k = r.randrange(12)
            n = r.randint(1, 4)
            mem.append(Member(name, f"{C_TYPES[k]} {name}[{n}]", (n * SIZE[k], SIZE[k], -1, 0), None, True))
        elif c < 0.62 and mem:
            k = r.choice([6, 7, 3, 11])
            mem.append(Member("", f"{C_TYPES[k]} : 0", (SIZE[k], SIZE[k], 0, 0), None, False))
        else:
            k = r.choice(BF_KINDS)
            w = 1 if k == 0 else r.randint(1, bits(k))
            mem.append(Member(name, f"{C_TYPES[k]} {name} : {w}", (SIZE[k], SIZE[k], w, 0), (k, w), False))
    if all(m.name == "" for m in mem):
        mem.append(Member("mz", "int mz", (4, 4, -1, 0), None, True))
    return packed, mem


# ---------------------------------------------------------------------------
# initializers of struct N { int a[3]; int b; struct { int c; int d[2]; } e; }
# ---------------------------------------------------------------------------

LEAVES: list[tuple[int, ...]] = [(0, 0), (0, 1), (0, 2), (1,), (2, 0), (2, 1, 0), (2, 1, 1)]
LEAF_NAMES = ["a0", "a1", "a2", "b", "c", "d0", "d1"]
AGGS: list[tuple[int, ...]] = [(0,), (2,), (2, 1)]
OTYPE_N = "(OStruct [OArr (3, OScalar); OScalar; OStruct [OScalar; OArr (2, OScalar)]])"


def path_c(base: tuple[int, ...], rel: tuple[int, ...]) -> str:
    """C designator for rel, interpreted inside the subobject at base."""
    out = ""
    full = base + rel
    for d in range(len(base), len(full)):
        prefix = full[:d]
        x = full[d]
        if prefix == ():
            out += [".a", ".b", ".e"][x]
        elif prefix == (0,) or prefix == (2, 1):
            out += f"[{x}]"
        elif prefix == (2,):
            out += [".c", ".d"][x]
    return out


Item = tuple[tuple[int, ...], int | list[tuple[tuple[int, ...], int]]]


def gen_init(r: random.Random) -> tuple[list[Item], dict[str, int]]:
    items: list[Item] = []
    explicit: list[tuple[int, ...]] = []
    state = {lf: 0 for lf in LEAVES}
    for _ in range(r.randint(1, 5)):
        if r.random() < 0.3:
            cands = [p for p in AGGS if not any(e[: len(p)] == p for e in explicit)]
            if cands:
                p = r.choice(cands)
                under = [lf for lf in LEAVES if lf[: len(p)] == p]
                inner: list[tuple[tuple[int, ...], int]] = []
                for lf in r.sample(under, r.randint(1, min(2, len(under)))):
                    inner.append((lf[len(p) :], r.randint(1, 99)))
                for lf in under:
                    state[lf] = 0
                for rel, v in inner:
                    state[p + rel] = v
                    explicit.append(p + rel)
                items.append((p, inner))
                continue
        lf = r.choice(LEAVES)
        v = r.randint(1, 99)
        state[lf] = v
        explicit.append(lf)
        items.append((lf, v))
    return items, {LEAF_NAMES[i]: state[lf] for i, lf in enumerate(LEAVES)}


def init_c(items: list[Item]) -> str:
    parts = []
    for p, x in items:
        if isinstance(x, int):
            parts.append(f"{path_c((), p)} = {x}")
        else:
            inner = ", ".join(f"{path_c(p, rel)} = {v}" for rel, v in x)
            parts.append(f"{path_c((), p)} = {{ {inner} }}")
    return "{ " + ", ".join(parts) + " }"


def ml_path(p: tuple[int, ...]) -> str:
    return "[" + "; ".join(str(x) for x in p) + "]"


def init_ml(items: list[Item]) -> str:
    parts = []
    for p, x in items:
        if isinstance(x, int):
            parts.append(f"({ml_path(p)}, IExpr {zs(x)})")
        else:
            inner = "; ".join(f"({ml_path(rel)}, IExpr {zs(v)})" for rel, v in x)
            parts.append(f"({ml_path(p)}, IBrace [{inner}])")
    return "[" + "; ".join(parts) + "]"


# ---------------------------------------------------------------------------
# programs
# ---------------------------------------------------------------------------


@dataclass
class Program:
    name: str
    source: str
    truth: dict[str, int] = field(default_factory=dict)
    ml: str = ""
    n_const: int = 0
    n_enum: int = 0
    n_var: int = 0


def gen_program(seed: int, idx: int) -> Program:
    r = random.Random(seed * 1000003 + idx)
    g = Gen(r, r.randint(2, 5))
    name = f"p{idx:03d}"
    truth: dict[str, int] = {}
    src: list[str] = [f"/* Part C seeded program {name} (seed {seed}). */", '#include "show.h"', "#include <stddef.h>"]
    for i, (k, v) in enumerate(g.vars):
        src.append(f"{C_TYPES[k]} x{i} = {lit(v).c};")
    exprs_ml: list[str] = []
    enums: list[str] = []
    body: list[str] = []
    n_const = r.randint(5, 7)
    n_var = r.randint(3, 5)
    n_enum = 0
    for j in range(n_const + n_var):
        is_const = j < n_const
        e = g.ub_free(r.randint(1, 3), not is_const, not is_const)
        assert e.v is not None
        key = f"{'c' if is_const else 'v'}{j}"
        body.append(f"  SHOW({key}, {e.c});")
        truth[key] = s64(e.v)
        exprs_ml.append(f'("{key}", {e.ml})')
        if is_const and kmin(INT) <= e.v <= kmax(INT):
            enums.append(f"  EN{j} = {e.c}")
            body.append(f"  SHOW(en{j}, EN{j});")
            truth[f"en{j}"] = e.v
            exprs_ml.append(f'("en{j}", {e.ml})')
            n_enum += 1
    if enums:
        src.append("enum {\n" + ",\n".join(enums) + "\n};")
    packed, mem = gen_layout(r)
    attr = " __attribute__((packed))" if packed else ""
    src.append(f"struct{attr} S {{ " + " ".join(m.decl + ";" for m in mem) + " };")
    src.append("struct AS { char c; struct S t; };")
    src.append("struct S s;")
    body.append("  SHOW(sz, sizeof(struct S));")
    body.append("  SHOW(al, offsetof(struct AS, t));")
    offs: list[str] = []
    bfs: list[str] = []
    for i, m in enumerate(mem):
        if m.has_offset:
            body.append(f"  SHOW(off_{m.name}, offsetof(struct S, {m.name}));")
            offs.append(f'({i}, "off_{m.name}")')
        if m.bf is not None:
            body.append(f"  SHOW(bsg_{m.name}, ((+s.{m.name}) * 0 - 1 < 0));")
            body.append(f"  SHOW(bsz_{m.name}, sizeof(+s.{m.name}));")
            bfs.append(f'("{m.name}", {m.bf[0]}, {m.bf[1]})')
    items, state = gen_init(r)
    src.append("struct N { int a[3]; int b; struct { int c; int d[2]; } e; };")
    src.append(f"struct N gi = {init_c(items)};")
    body.append(f"  {{ struct N li = {init_c(items)};")
    for i, lf in enumerate(LEAVES):
        acc = path_c((), lf)
        body.append(f"    SHOW(g_{LEAF_NAMES[i]}, gi{acc});")
        body.append(f"    SHOW(l_{LEAF_NAMES[i]}, li{acc});")
        truth[f"g_{LEAF_NAMES[i]}"] = state[LEAF_NAMES[i]]
        truth[f"l_{LEAF_NAMES[i]}"] = state[LEAF_NAMES[i]]
    body.append("  }")
    src.append("int main(void)\n{")
    src.extend(body)
    src.append("  return 0;\n}")
    fds = "; ".join(f'(((zs "{a}", zs "{b}"), zs "{c}"), zs "{d}")' for a, b, c, d in (m.fd for m in mem))
    rho = "; ".join(zs(conv(k, v)) for k, v in g.vars)
    ml = (
        f'  {{ name = "{name}"; rho = [{rho}];\n'
        f"    exprs = [{'; '.join(exprs_ml)}];\n"
        f"    packed = {'true' if packed else 'false'}; fds = [{fds}];\n"
        f"    offs = [{'; '.join(offs)}]; bfs = [{'; '.join(bfs)}];\n"
        f"    items = {init_ml(items)} }}"
    )
    return Program(name, "\n".join(src) + "\n", truth, ml, n_const, n_enum, n_var)


def generate_programs(seed: int, count: int) -> list[Program]:
    return [gen_program(seed, i) for i in range(count)]


def ocaml_cases(progs: list[Program]) -> str:
    head = (
        "(* Generated by seeded_programs.py: Part C cases for the extracted model. *)\n"
        "module BigZ = Z\n"
        "open Cil_core_rocq\n"
        "let zs = BigZ.of_string\n"
        "type case = { name : string; rho : BigZ.t list; exprs : (string * expr) list;\n"
        "  packed : bool; fds : (((BigZ.t * BigZ.t) * BigZ.t) * BigZ.t) list;\n"
        "  offs : (int * string) list; bfs : (string * int * int) list;\n"
        "  items : (int list * init) list }\n"
        f"let otype_n = {OTYPE_N}\n"
        'let leaf_names = ["a0"; "a1"; "a2"; "b"; "c"; "d0"; "d1"]\n'
        "let leaf_paths = [[0; 0]; [0; 1]; [0; 2]; [1]; [2; 0]; [2; 1; 0]; [2; 1; 1]]\n"
        "let cases = [\n"
    )
    return head + ";\n".join(p.ml for p in progs) + "\n]\n"
