#!/usr/bin/env python3
"""Generator of the Part A C99 oracle c99_cil_transform_oracle.c.

    python3 gen_c99_oracle.py [OUT.c]      (default: ./c99_cil_transform_oracle.c)

The oracle prints one record per line (x86_64, LP64):

    COND <L> <T2> <T3> <c> <v2> <v3> <r>   L x = c ? (T2)v2 : (T3)v3;  r = x
    BOOL <T> <mode> <v> <r>                _Bool b = (T)v by call / var
    CASG <K> <R> <op> <x> <v> <r>          K x = x0; x op= (R)v;  r = x
    INC  <K> <op> <x> <e> <r>              e = x++ / ++x / x-- / --x; r = x
    SW   <table> <x> <r>                   switch dispatch (SWITCH_TABLES)

Kinds: bool char schar uchar short ushort int uint long ulong llong ullong
and bit-fields bf_sW / bf_uW (signed int / unsigned int, W in 1..31).
Cases whose evaluation has undefined behavior (signed overflow in the
computation type, division by zero, INT_MIN / -1, invalid shift counts,
left shifts of negative values) are not emitted; implementation-defined
conversions to signed types (modular on gcc and clang) are.  The truth
is recomputed independently in diff_driver.py (part_a).
"""

from __future__ import annotations

import sys
from pathlib import Path

# name -> (C type, value bits, signed)
PLAIN: dict[str, tuple[str, int, bool]] = {
    "bool": ("_Bool", 1, False),
    "char": ("char", 8, True),
    "schar": ("signed char", 8, True),
    "uchar": ("unsigned char", 8, False),
    "short": ("short", 16, True),
    "ushort": ("unsigned short", 16, False),
    "int": ("int", 32, True),
    "uint": ("unsigned int", 32, False),
    "long": ("long", 64, True),
    "ulong": ("unsigned long", 64, False),
    "llong": ("long long", 64, True),
    "ullong": ("unsigned long long", 64, False),
}
RANK = {
    "bool": 0,
    "char": 1,
    "schar": 1,
    "uchar": 1,
    "short": 2,
    "ushort": 2,
    "int": 3,
    "uint": 3,
    "long": 4,
    "ulong": 4,
    "llong": 5,
    "ullong": 5,
}
BF_WIDTHS = list(range(1, 32))
BITFIELDS = [f"bf_{s}{w}" for s in ("s", "u") for w in BF_WIDTHS]
KINDS = list(PLAIN) + BITFIELDS
COND_BRANCH = ["bool", "char", "short", "int", "uint", "llong", "ullong"]
COND_LVALUES = list(PLAIN) + ["bf_s1", "bf_u1", "bf_s7", "bf_u7", "bf_s16", "bf_u16", "bf_s31", "bf_u31"]
BOOL_SOURCES = ["char", "schar", "uchar", "short", "ushort", "int", "uint", "long", "llong", "ullong"]
CASG_RHS = ["int", "uint", "llong"]
OPS = ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"]
OPSYM = {
    "add": "+=",
    "sub": "-=",
    "mul": "*=",
    "div": "/=",
    "mod": "%=",
    "and": "&=",
    "or": "|=",
    "xor": "^=",
    "shl": "<<=",
    "shr": ">>=",
}
INC_OPS = {"postinc": "x++", "preinc": "++x", "postdec": "x--", "predec": "--x"}
RHS_VALUES = {
    "int": [-3, -1, 1, 2, 7, 31],
    "uint": [0, 1, 3, 5, 2**31, 2**32 - 1],
    "llong": [-5, 2, 3, 40],
}

# Switch tables: blocks of (labels, delta, break).  A label is ("case", k),
# ("range", lo, hi) or ("default",).  Body: r = r * 3 + delta.
Label = tuple[object, ...]
SWITCH_TABLES: list[list[tuple[list[Label], int, bool]]] = [
    [([("case", 1)], 1, True), ([("case", 2)], 2, False), ([("case", 3)], 3, True), ([("default",)], 4, True)],
    [([("case", 1)], 1, True), ([("default",)], 9, False), ([("case", 4)], 4, True), ([("case", 5)], 5, False)],
    [([("case", 1), ("default",)], 10, True), ([("case", 2)], 20, True)],
    [([("default",), ("case", 1)], 10, True), ([("case", 2)], 20, True)],
    [([("range", 0, 3)], 1, False), ([("range", 4, 6), ("case", -1)], 2, True), ([("default",)], 7, True)],
    [([("case", 0)], 1, False), ([("case", 1)], 2, False), ([("case", 2)], 3, False), ([("case", 7)], 4, True)],
    [([("case", 5)], 5, True), ([("case", 3), ("default",), ("case", 4)], 6, False), ([("case", 6)], 1, True)],
    [([("default",)], 1, True)],
    [([("case", 2), ("range", 6, 8)], 3, True), ([("case", -2)], 4, False)],
    [([("case", 8)], 2, False), ([("default",)], 5, False), ([("case", 0)], 6, False), ([("range", 1, 2)], 7, True)],
]
SWITCH_X = list(range(-3, 10))


def kind_bits(k: str) -> tuple[int, bool]:
    """(value bits, signed) of a kind."""
    if k in PLAIN:
        return PLAIN[k][1], PLAIN[k][2]
    return int(k[4:]), k[3] == "s"


def kind_range(k: str) -> tuple[int, int]:
    if k == "bool":
        return 0, 1
    w, s = kind_bits(k)
    return (-(2 ** (w - 1)), 2 ** (w - 1) - 1) if s else (0, 2**w - 1)


def promote(k: str) -> str:
    if k in BITFIELDS or RANK[k] < 3:
        return "int"
    return k


def common(a: str, b: str) -> str:
    """Usual arithmetic conversions of two promoted kinds (LP64)."""
    a, b = promote(a), promote(b)
    if a == b:
        return a
    (_, sa), (_, sb) = kind_bits(a), kind_bits(b)
    if sa == sb:
        return a if RANK[a] > RANK[b] else b
    u, s = (a, b) if not sa else (b, a)
    if RANK[u] >= RANK[s]:
        return u
    if kind_bits(s)[0] > kind_bits(u)[0]:
        return s
    return {"long": "ulong", "llong": "ullong", "int": "uint"}[s]


def fits(k: str, v: int) -> bool:
    lo, hi = kind_range(k)
    return lo <= v <= hi


def casg_defined(k: str, r: str, op: str, x: int, v: int) -> bool:
    """Is `x op= v` (x of kind k, v of kind r) free of undefined behavior?"""
    if op in ("shl", "shr"):
        pt = promote(k)
        w, s = kind_bits(pt)
        if not 0 <= v < w:
            return False
        if op == "shl" and s:
            return x >= 0 and fits(pt, x << v)
        return True
    ct = common(k, r)
    w, s = kind_bits(ct)
    a = x % (2**w) if not s else x
    b = v % (2**w) if not s else v
    if not s:
        return op not in ("div", "mod") or b != 0
    if op in ("div", "mod"):
        if b == 0:
            return False
        q = abs(a) // abs(b) * (1 if (a >= 0) == (b >= 0) else -1)
        return fits(ct, q)
    res = {"add": a + b, "sub": a - b, "mul": a * b}.get(op, 0)
    return fits(ct, res)


def inc_defined(k: str, op: str, x: int) -> bool:
    pt = promote(k)
    if kind_bits(pt)[1]:
        return fits(pt, x + (1 if op.endswith("inc") else -1))
    return True


def sample(k: str) -> list[int]:
    lo, hi = kind_range(k)
    vals = [lo, hi, 0, 1, -1, lo + 1, hi - 1, 2]
    out: list[int] = []
    for v in vals:
        if lo <= v <= hi and v not in out:
            out.append(v)
    return out


COND_VALUES = {
    "bool": [0, 1],
    "char": [-128, -1, 127],
    "short": [-32768, -1, 32767],
    "int": [-(2**31), -1, 2**31 - 1],
    "uint": [0, 2**31, 2**32 - 1],
    "llong": [-(2**63), -1, 2**63 - 1],
    "ullong": [0, 2**63, 2**64 - 1],
}


def ctype(k: str) -> str:
    if k in PLAIN:
        return PLAIN[k][0]
    return "int" if k[3] == "s" else "unsigned int"


def lit(k: str, v: int) -> str:
    """C literal for value v of kind k (no implicit conversion warnings)."""
    w, s = kind_bits(promote(k) if k in BITFIELDS else k)
    if k == "bool":
        return str(v)
    if s:
        if w == 64:
            return f"({v + 1}LL - 1)" if v == -(2**63) else f"{v}LL"
        return f"({v + 1} - 1)" if v == -(2**31) else str(v)
    return f"{v}ULL" if w == 64 else f"{v}U"


def fmt(k: str) -> tuple[str, str]:
    """printf format and cast for a kind."""
    if kind_bits(k)[1] or k in BITFIELDS and k[3] == "s":
        return "%lld", "(long long)"
    return "%llu", "(unsigned long long)"


def lvalue(k: str) -> tuple[str, str]:
    """(declaration, lvalue expression) of an object of kind k."""
    if k in BITFIELDS:
        return "struct BF s; memset(&s, 0, sizeof s);", f"s.{k[3:]}"
    return f"{ctype(k)} x;", "x"


def gen() -> str:
    out: list[str] = []
    w = out.append
    w("/* Generated by gen_c99_oracle.py: do not edit.  Part A C99 oracle for")
    w("   CilTransform_core (see the generator for the record formats). */")
    w("#include <stdio.h>")
    w("#include <string.h>")
    w("")
    fields = " ".join(f"signed int s{n} : {n};" for n in BF_WIDTHS) + " "
    fields += " ".join(f"unsigned int u{n} : {n};" for n in BF_WIDTHS)
    w(f"struct BF {{ {fields} }};")
    w("volatile int vc;")
    w("")
    # COND: one function per branch-type pair, switch over the lvalue kind
    for t2 in COND_BRANCH:
        for t3 in COND_BRANCH:
            f2, c2 = fmt(t2)
            f3, c3 = fmt(t3)
            a2 = ", ".join(lit(t2, v) for v in COND_VALUES[t2])
            a3 = ", ".join(lit(t3, v) for v in COND_VALUES[t3])
            w(f"static void cond_{t2}_{t3}(void) {{")
            w(f"  static const {ctype(t2)} a2[] = {{{a2}}};")
            w(f"  static const {ctype(t3)} a3[] = {{{a3}}};")
            w("  unsigned c, i, j;")
            w("  for (c = 0; c < 2; c++)")
            w("    for (i = 0; i < sizeof a2 / sizeof a2[0]; i++)")
            w("      for (j = 0; j < sizeof a3 / sizeof a3[0]; j++) {")
            w("        vc = (int)c;")
            for lk in COND_LVALUES:
                decl, lv = lvalue(lk)
                fl, cl = fmt(lk)
                w(f"        {{ {decl} {lv} = vc ? a2[i] : a3[j];")
                w(
                    f'          printf("COND {lk} {t2} {t3} %u {f2} {f3} {fl}\\n", c, '
                    f"{c2}a2[i], {c3}a3[j], {cl}{lv}); }}"
                )
            w("      }")
            w("}")
    # BOOL: _Bool stores of call results and variables
    for t in BOOL_SOURCES:
        vals = ", ".join(lit(t, v) for v in sample(t) + [kind_range(t)[1] // 2 + 1])
        f, c = fmt(t)
        w(f"static {ctype(t)} ret_{t}({ctype(t)} v) {{ return v; }}")
        w(f"static void bool_{t}(void) {{")
        w(f"  static const {ctype(t)} a[] = {{{vals}}};")
        w("  unsigned i;")
        w("  for (i = 0; i < sizeof a / sizeof a[0]; i++) {")
        w("    _Bool b;")
        w(f"    {ctype(t)} v = a[i];")
        w(f"    b = ret_{t}(v);")
        w(f'    printf("BOOL {t} call {f} %d\\n", {c}v, (int)b);')
        w("    b = v;")
        w(f'    printf("BOOL {t} var {f} %d\\n", {c}v, (int)b);')
        w("  }")
        w("}")
    # CASG: one table per (kind, rhs kind), switch over the operator
    ncasg = 0
    for k in KINDS:
        for r in CASG_RHS:
            rows = []
            for oi, op in enumerate(OPS):
                for x in sample(k)[:4]:
                    for v in RHS_VALUES[r]:
                        if casg_defined(k, r, op, x, v):
                            rows.append(f"{{{oi}, {lit(k, x)}, {lit(r, v)}}}")
            ncasg += len(rows)
            decl, lv = lvalue(k)
            fk, ck = fmt(k)
            fr, cr = fmt(r)
            w(f"static void casg_{k}_{r}(void) {{")
            w(f"  static const struct {{ int op; {ctype(k)} x; {ctype(r)} v; }} t[] = {{")
            for i in range(0, len(rows), 6):
                w("    " + ", ".join(rows[i : i + 6]) + ",")
            w("  };")
            w('  static const char *const opn[] = {"' + '", "'.join(OPS) + '"};')
            w("  unsigned i;")
            w("  for (i = 0; i < sizeof t / sizeof t[0]; i++) {")
            w(f"    {decl}")
            w(f"    {ctype(r)} v = t[i].v;")
            w(f"    {lv} = t[i].x;")
            w("    switch (t[i].op) {")
            for oi, op in enumerate(OPS):
                w(f"    case {oi}: {lv} {OPSYM[op]} v; break;")
            w("    default: break;")
            w("    }")
            w(f'    printf("CASG {k} {r} %s {fk} {fr} {fk}\\n", opn[t[i].op], {ck}t[i].x, {cr}v, {ck}{lv});')
            w("  }")
            w("}")
    # INC: postfix / prefix increments and decrements
    for k in KINDS:
        decl, lv = lvalue(k)
        fk, ck = fmt(k)
        w(f"static void inc_{k}(void) {{")
        rows = []
        for oi, op in enumerate(INC_OPS):
            for x in sample(k):
                if inc_defined(k, op, x):
                    rows.append(f"{{{oi}, {lit(k, x)}}}")
        w(f"  static const struct {{ int op; {ctype(k)} x; }} t[] = {{" + ", ".join(rows) + "};")
        w('  static const char *const opn[] = {"' + '", "'.join(INC_OPS) + '"};')
        w("  unsigned i;")
        w("  for (i = 0; i < sizeof t / sizeof t[0]; i++) {")
        w(f"    {decl}")
        e_t = "long long" if fk == "%lld" else "unsigned long long"
        w(f"    {e_t} e = 0;")
        w(f"    {lv} = t[i].x;")
        w("    switch (t[i].op) {")
        for oi, op in enumerate(INC_OPS):
            w(f"    case {oi}: e = ({e_t})({INC_OPS[op].replace('x', lv)}); break;")
        w("    default: break;")
        w("    }")
        w(f'    printf("INC {k} %s {fk} {fk} {fk}\\n", opn[t[i].op], {ck}t[i].x, e, {ck}{lv});')
        w("  }")
        w("}")
    # SW: switch dispatch tables
    for ti, table in enumerate(SWITCH_TABLES):
        w(f"static int sw_{ti}(int x) {{")
        w("  int r = 1;")
        w("  switch (x) {")
        for labels, delta, brk in table:
            labs = []
            for lab in labels:
                if lab[0] == "case":
                    labs.append(f"case {lab[1]}:")
                elif lab[0] == "range":
                    labs.append(f"case {lab[1]} ... {lab[2]}:")
                else:
                    labs.append("default:")
            w("  " + " ".join(labs) + f" r = r * 3 + {delta};" + (" break;" if brk else ""))
        w("  }")
        w("  return r;")
        w("}")
    w("int main(void) {")
    w("  int x;")
    for t2 in COND_BRANCH:
        for t3 in COND_BRANCH:
            w(f"  cond_{t2}_{t3}();")
    for t in BOOL_SOURCES:
        w(f"  bool_{t}();")
    for k in KINDS:
        for r in CASG_RHS:
            w(f"  casg_{k}_{r}();")
    for k in KINDS:
        w(f"  inc_{k}();")
    w(f"  for (x = {SWITCH_X[0]}; x <= {SWITCH_X[-1]}; x++) {{")
    for ti in range(len(SWITCH_TABLES)):
        w(f'    printf("SW {ti} %d %d\\n", x, sw_{ti}(x));')
    w("  }")
    w("  return 0;")
    w("}")
    return "\n".join(out) + "\n"


def main(argv: list[str]) -> int:
    dest = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent / "c99_cil_transform_oracle.c"
    dest.write_text(gen(), encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
