#!/usr/bin/env python3
"""Part C generator: seeded C99 programs for the three-way RTE campaign.

Every program defines one function ``f`` whose statements are
``rK = <expr>;``. Expressions are printed with every C conversion
written as an explicit cast, so that the post-CIL AST equals the
``Rte_core`` AST emitted next to it (OCaml values over the extracted
constructors). Each program also gets input vectors; ``main_<n>.c``
calls ``f`` with vector ``argv[1]``.

Shapes of the confirmed defects (#192-#197) are not generated, so any
structural mismatch between live ``frama-c -rte`` and the verified
generator signals a new defect.

Usage: seeded_programs.py OUT_DIR [--seed N] [--count N] [--stmts N]
"""

from __future__ import annotations

import argparse
import json
import random
import struct
from dataclasses import dataclass, field
from pathlib import Path

# ---------------------------------------------------------------------------
# C types (x86_64 LP64)
# ---------------------------------------------------------------------------

C_NAME = {
    "char": "char",
    "schar": "signed char",
    "uchar": "unsigned char",
    "short": "short",
    "ushort": "unsigned short",
    "int": "int",
    "uint": "unsigned int",
    "long": "long",
    "ulong": "unsigned long",
    "ll": "long long",
    "ull": "unsigned long long",
    "float": "float",
    "double": "double",
}
IK = {
    "char": "IChar",
    "schar": "ISChar",
    "uchar": "IUChar",
    "short": "IShort",
    "ushort": "IUShort",
    "int": "IInt",
    "uint": "IUInt",
    "long": "ILong",
    "ulong": "IULong",
    "ll": "ILongLong",
    "ull": "IULongLong",
}
RANK = {"char": 1, "schar": 1, "uchar": 1, "short": 2, "ushort": 2, "int": 3, "uint": 3}
RANK.update({"long": 4, "ulong": 4, "ll": 5, "ull": 5})
SIZE = {"char": 1, "schar": 1, "uchar": 1, "short": 2, "ushort": 2, "int": 4, "uint": 4}
SIZE.update({"long": 8, "ulong": 8, "ll": 8, "ull": 8, "float": 4, "double": 8})
SIGNED = {"char", "schar", "short", "int", "long", "ll"}
UNSIGNED_OF = {"int": "uint", "long": "ulong", "ll": "ull"}
INTS = list(IK)
FLOATS = ["float", "double"]


def is_float(t: str) -> bool:
    return t in FLOATS


def ml_typ(t: str) -> str:
    if t == "float":
        return "(TFloat FFloat)"
    if t == "double":
        return "(TFloat FDouble)"
    if t == "ptr_int":
        return "(TPtr (TInt IInt))"
    return f"(TInt {IK[t]})"


def int_range(t: str) -> tuple[int, int]:
    bits = 8 * SIZE[t]
    if t in SIGNED:
        return -(2 ** (bits - 1)), 2 ** (bits - 1) - 1
    return 0, 2**bits - 1


def promote(t: str) -> str:
    if is_float(t):
        return t
    return "int" if RANK[t] < 3 else t


def usual(a: str, b: str) -> str:
    if "double" in (a, b):
        return "double"
    if "float" in (a, b):
        return "float"
    pa, pb = promote(a), promote(b)
    if pa == pb:
        return pa
    if (pa in SIGNED) == (pb in SIGNED):
        return pa if RANK[pa] >= RANK[pb] else pb
    u, s = (pa, pb) if pa not in SIGNED else (pb, pa)
    if RANK[u] >= RANK[s]:
        return u
    if SIZE[s] > SIZE[u]:
        return s
    return UNSIGNED_OF[s]


def zml(v: int) -> str:
    return f'(Zt.of_string "{v}")'


def f64_bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def f32_round(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------


@dataclass
class E:
    c: str  # C text
    ml: str  # OCaml AST (exp)
    t: str  # C type key
    const: bool = False


def var_ml(vid: int, t: str, glob: bool, formal: bool, addrof: bool = False) -> str:
    b = "true" if glob else "false"
    f = "true" if formal else "false"
    a = "true" if addrof else "false"
    return (
        f"{{ vid = {zml(vid)}; vtype = {t}; vglob = {b}; vformal = {f}; vtemp = false; vaddrof = {a} }}"
    )


PARAMS = [
    ("i0", "int"),
    ("i1", "int"),
    ("u0", "uint"),
    ("u1", "uint"),
    ("s0", "short"),
    ("us0", "ushort"),
    ("c0", "schar"),
    ("uc0", "uchar"),
    ("l0", "ll"),
    ("ul0", "ull"),
    ("f0", "float"),
    ("d0", "double"),
]
PTR_PARAM = ("p0", "ptr_int")
VID = {name: k + 1 for k, (name, _) in enumerate(PARAMS)}
VID["p0"] = 13
VID["ga"] = 20
VID["gm"] = 21
VID["gs"] = 22
VID["gbuf"] = 23
GA_INIT = [3, -1, 100, 0, 7, -2147483647]
GBUF_INIT = [5, -7, 2147483647, 0]
GS_N, GS_A, GS_D = 2, [1, 2, 3, 4], 0.5
TY_GA = f"(TArray ((TInt IInt), Some {zml(6)}))"
TY_GM_ROW = f"(TArray ((TInt IInt), Some {zml(4)}))"
TY_GM = f"(TArray ({TY_GM_ROW}, Some {zml(3)}))"
TY_GS = f"(TComp (true, {zml(32)}, {zml(8)}))"
TY_GBUF = f"(TArray ((TInt IInt), Some {zml(4)}))"
TY_GS_A = f"(TArray ((TInt IInt), Some {zml(4)}))"

GLOBALS_C = """struct S { int n; int a[4]; double d; };
int ga[6] = {3, -1, 100, 0, 7, -2147483647};
int gm[3][4];
struct S gs = {2, {1, 2, 3, 4}, 0.5};
int gbuf[4] = {5, -7, 2147483647, 0};
"""


def param_var(name: str) -> str:
    t = dict(PARAMS + [PTR_PARAM])[name]
    return var_ml(VID[name], ml_typ(t), False, True)


def global_var(name: str) -> str:
    ty = {"ga": TY_GA, "gm": TY_GM, "gs": TY_GS, "gbuf": TY_GBUF}[name]
    return var_ml(VID[name], ty, True, False, addrof=(name == "gbuf"))


INT_CONSTS = [0, 1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 63, 100, 255, 256, 1000, 65535, 2147483647]
FLOAT_CONSTS = [0.5, 1.0, 2.0, 3.25, 64.0, 1e10, 2147483520.0, 4294967296.0, 1e20]


# Safe mode: constants, indices and operators that stay defined on the
# SAFE_INPUTS profile, so that whole runs are UB-free and the
# no-false-alarm comparison covers every statement of the run.
SAFE_INT_CONSTS = [0, 1, 2, 3, 5, 7, 8]
SAFE_FLOAT_CONSTS = [0.5, 1.0, 2.0, 3.25]
SAFE_GA_INDICES = [0, 3, 4]


class Gen:
    def __init__(self, rnd: random.Random, safe: bool = False) -> None:
        self.r = rnd
        self.safe = safe

    # -- leaves -------------------------------------------------------------
    def const(self, t: str, nonzero: bool = False) -> E:
        r = self.r
        if t in ("int", "uint", "ll", "ull"):
            lo, hi = int_range(t)
            pool = SAFE_INT_CONSTS if self.safe else INT_CONSTS
            vals = [v for v in pool if lo <= v <= hi and (v != 0 or not nonzero)]
            if t in ("ll", "ull") and not self.safe:
                vals += [4294967296, 9223372036854775807]
            if t in ("uint", "ull") and not self.safe:
                vals += [hi]
            v = r.choice(vals)
            suffix = {"int": "", "uint": "U", "ll": "LL", "ull": "ULL"}[t]
            return E(f"{v}{suffix}", f"(EConst ({zml(v)}, {IK[t]}))", t, True)
        fpool = SAFE_FLOAT_CONSTS if self.safe else FLOAT_CONSTS
        if t == "double":
            x = r.choice(fpool)
            return E(
                f"{float.hex(x)}", f"(EFConst64 (api_f64_of_bits {zml(f64_bits(x))}))", t, True
            )
        if t == "float":
            x = f32_round(r.choice(fpool))
            return E(
                f"{float.hex(x)}f",
                f"(EFConst32 (api_f32_of_bits {zml(f32_bits(x))}))",
                t,
                True,
            )
        raise ValueError(t)

    def index(self, depth: int, n: int) -> E:
        r = self.r
        k = r.random()
        if self.safe:
            v = r.randrange(0, n)
            return E(str(v), f"(EConst ({zml(v)}, IInt))", "int", True)
        if k < 0.35:
            v = r.randrange(0, n + 1)
            return E(str(v), f"(EConst ({zml(v)}, IInt))", "int", True)
        base = self.expr(depth, r.choice(["int", "uint"]), allow_const=False)
        if base.t not in ("int", "uint"):
            base = self.cast(base, "int")
        if k < 0.75:
            m = E(str(n + 1), f"(EConst ({zml(n + 1)}, IInt))", "int", True)
            if base.t == "uint":
                m = E(f"{n + 1}U", f"(EConst ({zml(n + 1)}, IUInt))", "uint", True)
            return E(
                f"({base.c} % {m.c})",
                f"(EBinOp (Mod, {base.ml}, {m.ml}, {ml_typ(base.t)}))",
                base.t,
            )
        return base

    def lval_read(self, depth: int, want: str | None) -> E:
        r = self.r
        choices = ["param", "param", "param", "ga", "gm", "gs_a", "gs_n", "gs_d", "deref", "pidx"]
        if self.safe:
            choices = ["param", "param", "param", "ga", "gm", "gs_a", "gs_n", "gs_d"]
        kind = r.choice(choices)
        if kind == "ga" and self.safe:
            v = r.choice(SAFE_GA_INDICES)
            return E(
                f"ga[{v}]",
                f"(ELval (LV (LVar {global_var('ga')}, OIndex ((EConst ({zml(v)}, IInt)), ONo))))",
                "int",
            )
        if kind == "param":
            cands = [(n, t) for n, t in PARAMS if want is None or t == want]
            if not cands:
                cands = PARAMS
            n, t = r.choice(cands)
            return E(n, f"(ELval (LV (LVar {param_var(n)}, ONo)))", t)
        if kind == "ga":
            i = self.index(depth - 1, 6)
            return E(
                f"ga[{i.c}]",
                f"(ELval (LV (LVar {global_var('ga')}, OIndex ({i.ml}, ONo))))",
                "int",
            )
        if kind == "gm":
            i = self.index(depth - 1, 3)
            j = self.index(depth - 1, 4)
            return E(
                f"gm[{i.c}][{j.c}]",
                f"(ELval (LV (LVar {global_var('gm')}, OIndex ({i.ml}, OIndex ({j.ml}, ONo)))))",
                "int",
            )
        if kind == "gs_a":
            i = self.index(depth - 1, 4)
            return E(
                f"gs.a[{i.c}]",
                f"(ELval (LV (LVar {global_var('gs')}, OField ({TY_GS_A}, {zml(4)}, OIndex ({i.ml}, ONo)))))",
                "int",
            )
        if kind == "gs_n":
            return E(
                "gs.n",
                f"(ELval (LV (LVar {global_var('gs')}, OField ((TInt IInt), {zml(0)}, ONo))))",
                "int",
            )
        if kind == "gs_d":
            return E(
                "gs.d",
                f"(ELval (LV (LVar {global_var('gs')}, OField ((TFloat FDouble), {zml(24)}, ONo))))",
                "double",
            )
        p0 = f"(ELval (LV (LVar {param_var('p0')}, ONo)))"
        if kind == "deref":
            return E("(*p0)", f"(ELval (LV (LMem {p0}, ONo)))", "int")
        i = self.index(depth - 1, 4)
        return E(
            f"p0[{i.c}]",
            f"(ELval (LV (LMem (EBinOp (PlusPI, {p0}, {i.ml}, (TPtr (TInt IInt)))), ONo)))",
            "int",
        )

    # -- conversions --------------------------------------------------------
    def cast(self, e: E, t: str) -> E:
        if e.t == t:
            return e
        if e.const:
            if t in ("int", "uint", "ll", "ull", "float", "double"):
                return self.const(t)
            # no constant of a narrow type: go through a parameter of that type
            cands = [p for p, pt in PARAMS if pt == t]
            if cands:
                return E(cands[0], f"(ELval (LV (LVar {param_var(cands[0])}, ONo)))", t)
            e = E("i0", f"(ELval (LV (LVar {param_var('i0')}, ONo)))", "int")
        return E(f"(({C_NAME[t]}){e.c})", f"(ECast ({ml_typ(t)}, {e.ml}))", t)

    # -- expressions --------------------------------------------------------
    def expr(self, depth: int, want: str | None = None, allow_const: bool = True) -> E:
        r = self.r
        if depth <= 0 or r.random() < 0.25:
            if allow_const and want in ("int", "uint", "ll", "ull", "float", "double"):
                if r.random() < 0.3:
                    return self.const(want)
            e = self.lval_read(depth, want)
            return e
        op = r.choice(
            ["arith", "arith", "arith", "div", "shift", "bit", "cmp", "neg", "cast", "cast", "f2i"]
        )
        if self.safe and op == "neg":
            op = "cmp"
        if op == "arith":
            a = self.expr(depth - 1, want)
            b = self.expr(depth - 1, r.choice([a.t, want or a.t]), allow_const=not a.const)
            t = usual(a.t, b.t)
            a, b = self.cast(a, t), self.cast(b, t)
            o = r.choice(["+", "*"] if self.safe else ["+", "-", "*"])
            mlo = {"+": "PlusA", "-": "MinusA", "*": "Mult"}[o]
            return E(f"({a.c} {o} {b.c})", f"(EBinOp ({mlo}, {a.ml}, {b.ml}, {ml_typ(t)}))", t)
        if op == "div":
            a = self.expr(depth - 1, want)
            b = self.expr(depth - 1, a.t, allow_const=not a.const)
            t = usual(a.t, b.t)
            a, b = self.cast(a, t), self.cast(b, t)
            if b.const or self.safe:
                b = self.const(t, nonzero=True)
            o = "%" if (not is_float(t) and r.random() < 0.5) else "/"
            mlo = "Mod" if o == "%" else "Div"
            return E(f"({a.c} {o} {b.c})", f"(EBinOp ({mlo}, {a.ml}, {b.ml}, {ml_typ(t)}))", t)
        if op == "shift":
            a = self.expr(depth - 1, r.choice(INTS))
            if is_float(a.t):
                a = self.cast(a, "int")
            b = self.expr(depth - 1, r.choice(["int", "uint", "uchar"]), allow_const=not a.const)
            if self.safe:
                c = r.randrange(0, 4)
                b = E(str(c), f"(EConst ({zml(c)}, IInt))", "int", True)
            if is_float(b.t):
                b = self.cast(b, "int")
            ta, tb = promote(a.t), promote(b.t)
            a, b = self.cast(a, ta), self.cast(b, tb)
            o = r.choice(["<<", ">>"])
            mlo = "Shiftlt" if o == "<<" else "Shiftrt"
            return E(f"({a.c} {o} {b.c})", f"(EBinOp ({mlo}, {a.ml}, {b.ml}, {ml_typ(ta)}))", ta)
        if op == "bit":
            a = self.expr(depth - 1, r.choice(INTS))
            b = self.expr(depth - 1, r.choice(INTS), allow_const=not a.const)
            if is_float(a.t):
                a = self.cast(a, "int")
            if is_float(b.t):
                b = self.cast(b, "int")
            t = usual(a.t, b.t)
            a, b = self.cast(a, t), self.cast(b, t)
            o = r.choice(["&", "|", "^"])
            mlo = {"&": "BAnd", "|": "BOr", "^": "BXor"}[o]
            return E(f"({a.c} {o} {b.c})", f"(EBinOp ({mlo}, {a.ml}, {b.ml}, {ml_typ(t)}))", t)
        if op == "cmp":
            a = self.expr(depth - 1, want)
            b = self.expr(depth - 1, a.t, allow_const=not a.const)
            t = usual(a.t, b.t)
            a, b = self.cast(a, t), self.cast(b, t)
            o = r.choice(["<", ">", "==", "!="])
            mlo = {"<": "Lt", ">": "Gt", "==": "Eq", "!=": "Ne"}[o]
            return E(f"({a.c} {o} {b.c})", f"(EBinOp ({mlo}, {a.ml}, {b.ml}, (TInt IInt)))", "int")
        if op == "neg":
            a = self.expr(depth - 1, want, allow_const=False)
            t = promote(a.t)
            a = self.cast(a, t)
            if not is_float(t) and r.random() < 0.3:
                return E(f"(~{a.c})", f"(EUnOp (BNot, {a.ml}, {ml_typ(t)}))", t)
            return E(f"(-{a.c})", f"(EUnOp (Neg, {a.ml}, {ml_typ(t)}))", t)
        if op == "cast":
            a = self.expr(depth - 1, None, allow_const=False)
            tgt = r.choice(INTS + FLOATS)
            if is_float(a.t) and not is_float(tgt):
                tgt = r.choice(FLOATS) if r.random() < 0.3 else tgt
            if tgt == a.t:
                return a
            if is_float(a.t) and not is_float(tgt):
                return self.cast(a, tgt)
            if a.t == "float" and tgt == "double" or (not is_float(a.t)):
                return self.cast(a, tgt)
            return self.cast(a, tgt)
        # f2i: float-to-int conversion of a float-valued expression
        a = self.expr(depth - 1, r.choice(FLOATS), allow_const=False)
        if not is_float(a.t):
            a = self.cast(a, r.choice(FLOATS))
        tgt = r.choice(INTS)
        return self.cast(a, tgt)


# ---------------------------------------------------------------------------
# Programs
# ---------------------------------------------------------------------------

FLAG_SETS = {
    "default": ("", "api_flags_default"),
    "warn": (
        "-warn-unsigned-overflow -warn-signed-downcast -warn-unsigned-downcast "
        "-warn-right-shift-negative",
        "flags_warn",
    ),
    "trivial": (
        "-warn-unsigned-overflow -warn-signed-downcast -warn-unsigned-downcast "
        "-warn-right-shift-negative -rte-trivial-annotations",
        "(api_with_trivial flags_warn)",
    ),
}

INT_INPUTS = [0, 1, -1, 2, 3, 5, 7, 31, 100, -100]
INT_EXTREME = [32, 2147483647, -2147483648, 65535, -100000, 1000000]
UINT_INPUTS = [0, 1, 2, 5, 31, 100]
UINT_EXTREME = [32, 4294967295, 2147483648]
LL_INPUTS = [0, 1, -1, 3, 64, 1000]
LL_EXTREME = [9223372036854775807, -9223372036854775808, 4294967296]
ULL_INPUTS = [0, 1, 3, 63, 64]
ULL_EXTREME = [18446744073709551615, 4294967296]
F_INPUTS = [0.0, 0.5, -3.25, 2.0, 100.25, 1.0]
F_EXTREME = [1e10, 2147483520.0, -2147483904.0, 1e20, 3e9]
# Small positive inputs: most statements are UB-free on them, so the
# no-false-alarm check covers whole runs, not only prefixes.
SAFE_INPUTS = {"int": [1, 2, 3], "uint": [1, 2, 3], "ll": [1, 2, 3], "ull": [1, 2, 3], "float": [0.5, 1.0, 2.0]}


@dataclass
class Program:
    name: str
    flags: str
    stmts: list[tuple[str, str, str]] = field(default_factory=list)  # (type, C, ml)
    runs: list[dict[str, object]] = field(default_factory=list)


def gen_inputs(r: random.Random, extreme: float) -> dict[str, object]:
    if extreme < 0:
        safe: dict[str, object] = {}
        for n, t in PARAMS:
            cls = {"short": "int", "schar": "int", "ushort": "uint", "uchar": "uint", "double": "float"}.get(t, t)
            v = r.choice(SAFE_INPUTS[cls])
            safe[n] = f32_round(v) if t == "float" else v
        safe["p0"] = r.choice([0, 1])
        return safe

    def clamp(v: int, t: str) -> int:
        lo, hi = int_range(t)
        return max(lo, min(hi, v))

    def pick(normal: list, ext: list):  # type: ignore[type-arg]
        return r.choice(ext) if r.random() < extreme else r.choice(normal)

    d: dict[str, object] = {}
    for n, t in PARAMS:
        if t in ("int", "short", "schar"):
            d[n] = clamp(pick(INT_INPUTS, INT_EXTREME), t)
        elif t in ("uint", "ushort", "uchar"):
            d[n] = clamp(pick(UINT_INPUTS, UINT_EXTREME), t)
        elif t == "ll":
            d[n] = pick(LL_INPUTS, LL_EXTREME)
        elif t == "ull":
            d[n] = pick(ULL_INPUTS, ULL_EXTREME)
        elif t == "float":
            d[n] = f32_round(pick(F_INPUTS, F_EXTREME))
        else:
            d[n] = pick(F_INPUTS, F_EXTREME)
    d["p0"] = r.choice([0, 1, 2, 3, 3]) if r.random() >= extreme else r.choice([4, -1])
    return d


def make_program(r: random.Random, idx: int, nstmts: int) -> Program:
    flags = ["default", "warn", "trivial"][idx % 3]
    p = Program(f"prog{idx:02d}", flags)
    # every fourth program is generated in safe mode: its runs on the
    # safe input profile are UB-free end to end
    safe = idx % 4 == 3
    g = Gen(r, safe)
    for _ in range(nstmts):
        depth = 1 if safe else r.choice([1, 2, 2, 3])
        e = g.expr(depth, r.choice([None, None, "int", "double", "ll"]), False)
        p.stmts.append((e.t, e.c, e.ml))
    profile = (-1.0, -1.0, -1.0, -1.0, 0.0, 0.05, 0.1, 0.3) if safe else (-1.0, -1.0, 0.0, 0.0, 0.02, 0.05, 0.1, 0.3)
    p.runs = [gen_inputs(r, x) for x in profile]
    return p


def c_value(v: object, t: str) -> str:
    if t == "float":
        return f"{float.hex(float(v))}f"  # type: ignore[arg-type]
    if t == "double":
        return float.hex(float(v))  # type: ignore[arg-type]
    iv = int(v)  # type: ignore[call-overload]
    if t == "ll" and iv == -(2**63):
        return "(-9223372036854775807LL - 1)"
    if t == "int" and iv == -(2**31):
        return "(-2147483647 - 1)"
    suffix = {"uint": "U", "ll": "LL", "ull": "ULL"}.get(t, "")
    return f"({C_NAME[t]})({iv}{suffix})" if t not in ("int", "uint", "ll", "ull") else f"{iv}{suffix}"


def write_program(p: Program, out: Path) -> dict[str, object]:
    sig = ", ".join(f"{C_NAME[t]} {n}" for n, t in PARAMS) + ", int *p0"
    lines = [f"/* {p.name}: generated by seeded_programs.py, flags {p.flags} */", GLOBALS_C]
    lines.append(f"void f({sig})")
    lines.append("{")
    for k, (t, _, _) in enumerate(p.stmts):
        lines.append(f"  {C_NAME[t]} r{k};")
    first_line = len("\n".join(lines).split("\n")) + 1
    stmt_lines = []
    for k, (_, c, _) in enumerate(p.stmts):
        stmt_lines.append(first_line + k)
        lines.append(f"  r{k} = {c};")
    lines.append("}")
    (out / f"{p.name}.c").write_text("\n".join(lines) + "\n", encoding="ascii", newline="\n")
    main = ["#include <stdlib.h>", "struct S { int n; int a[4]; double d; };"]
    main.append("extern int gbuf[4];")
    main.append(f"void f({sig});")
    main.append("int main(int argc, char **argv) {")
    main.append("  int k = argc > 1 ? atoi(argv[1]) : 0;")
    main.append("  switch (k) {")
    for j, run in enumerate(p.runs):
        args = [c_value(run[n], t) for n, t in PARAMS]
        pv = int(run["p0"])  # type: ignore[call-overload]
        args.append("(int *)0" if pv < 0 else f"&gbuf[{pv}]")
        main.append(f"  case {j}: f({', '.join(args)}); break;")
    main.append("  default: break;")
    main.append("  }")
    main.append("  return 0;")
    main.append("}")
    (out / f"main_{p.name}.c").write_text("\n".join(main) + "\n", encoding="ascii", newline="\n")
    return {
        "name": p.name,
        "flags": p.flags,
        "framac_flags": FLAG_SETS[p.flags][0],
        "stmt_lines": stmt_lines,
        "stmt_types": [t for t, _, _ in p.stmts],
        "runs": len(p.runs),
    }


def ml_val(v: object, t: str) -> str:
    if t == "float":
        return f"(VF32 (api_f32_of_bits {zml(f32_bits(float(v)))}))"  # type: ignore[arg-type]
    if t == "double":
        return f"(VF64 (api_f64_of_bits {zml(f64_bits(float(v)))}))"  # type: ignore[arg-type]
    return f"(VInt {zml(int(v))})"  # type: ignore[call-overload]


def write_corpus_ml(progs: list[Program], out: Path) -> None:
    lines = [
        "(* Generated by seeded_programs.py: Part C corpus over the extracted Rte_core. *)",
        "module Zt = Z",
        "open Rte_core_rocq",
        "let flags_warn = { api_flags_default with f_unsigned_overflow = true;",
        "  f_signed_downcast = true; f_unsigned_downcast = true; f_right_shift_negative = true }",
        "type prog = { name : string; flags : flags; stmts : (int * instr) list;",
        "  vars : (Zt.t * Zt.t) list; runs : (Zt.t * Zt.t * val0) list list }",
    ]
    # var blocks: params, p0, globals, locals rK (vid 100 + k)
    for p in progs:
        sizes = [(VID[n], SIZE[t]) for n, t in PARAMS] + [(13, 8), (20, 24), (21, 48), (22, 32)]
        sizes += [(23, 16)]
        sizes += [(100 + k, SIZE[t]) for k, (t, _, _) in enumerate(p.stmts)]
        stmts = []
        for k, (t, _, ml) in enumerate(p.stmts):
            lv = f"(LV (LVar {var_ml(100 + k, ml_typ(t), False, False)}, ONo))"
            stmts.append(f"({k}, ISet ({lv}, {ml}))")
        runs = []
        for run in p.runs:
            cells = [(VID[n], 0, ml_val(run[n], t)) for n, t in PARAMS]
            pv = int(run["p0"])  # type: ignore[call-overload]
            ptr = "(VPtr (Zt.zero, Zt.zero))" if pv < 0 else f"(VPtr ({zml(23)}, {zml(4 * pv)}))"
            cells.append((13, 0, ptr))
            cells += [(20, 4 * i, f"(VInt {zml(v)})") for i, v in enumerate(GA_INIT)]
            cells += [(21, 4 * i, "(VInt Zt.zero)") for i in range(12)]
            cells += [(22, 0, f"(VInt {zml(GS_N)})")]
            cells += [(22, 4 + 4 * i, f"(VInt {zml(v)})") for i, v in enumerate(GS_A)]
            cells += [(22, 24, ml_val(GS_D, "double"))]
            cells += [(23, 4 * i, f"(VInt {zml(v)})") for i, v in enumerate(GBUF_INIT)]
            runs.append("[" + "; ".join(f"({zml(b)}, {zml(o)}, {v})" for b, o, v in cells) + "]")
        fl = FLAG_SETS[p.flags][1]
        lines.append(f"let {p.name} = {{ name = {json.dumps(p.name)}; flags = {fl};")
        lines.append("  stmts = [" + ";\n    ".join(stmts) + "];")
        lines.append("  vars = [" + "; ".join(f"({zml(v)}, {zml(s)})" for v, s in sizes) + "];")
        lines.append("  runs = [" + ";\n    ".join(runs) + "] }")
    lines.append("let corpus = [" + "; ".join(p.name for p in progs) + "]")
    (out / "partc_corpus.ml").write_text("\n".join(lines) + "\n", encoding="ascii", newline="\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--stmts", type=int, default=25)
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    r = random.Random(a.seed)
    progs = [make_program(r, k, a.stmts) for k in range(a.count)]
    meta = [write_program(p, out) for p in progs]
    write_corpus_ml(progs, out)
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="ascii")
    print(f"[partc] {len(progs)} programs, {sum(len(p.stmts) for p in progs)} statements")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
