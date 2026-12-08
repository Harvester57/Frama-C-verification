#!/usr/bin/env python3
"""Seeded program and input generator for the KernelSpec_core differential.

  python3 seeded_programs.py OUTDIR --seed 42 --programs 48

Part C (OUTDIR/c, partc_meta.json): four families of C99+ACSL programs,
round-robin:
  cons  : loop programs with named assertions / invariants / admit / check
          annotations, analysed by Eva and WP (multi-emitter consolidation);
          the gcc/clang build prints the truth value of every annotation
          each time it is reached (OBSERVE);
  ghost : programs of the modelled ghost fragment (scalar ghost / non-ghost
          globals, pointers with declared pointee ghostness, builtin and
          asm writes, ghost functions, countdown loops); three texts: the
          annotated one (Frama-C), the ghost-instrumented one (ghost code
          executed) and the erased one (ghost statements removed, ghost
          declarations kept), plus the model encoding;
  reduc : Eva + reduc pipelines over float ranges, binary32 ranges, small
          integer sets, (negative) congruences and NaN-possible doubles;
  spec  : prototypes (pointer chains, const, void *, structures with
          pointer fields, varargs) and inline asm statements (outputs,
          pointer / address inputs, "memory" clobbers) with a worst-case
          implementation the gcc/clang build runs to observe the locations
          actually written.
Part D (OUTDIR/d): dependency graphs (graphs.txt), float bit patterns
(literals.txt), one prototype/asm file per generated-spec mode check
(infer.c + infer_meta.json) and the ghost acceptance sweep (ghost/,
ghost_meta.json).
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import struct
from pathlib import Path
from typing import Any

# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------


def bits_of(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def c_double(x: float) -> str:
    return repr(float(x)) if x == x else "0.0"


# ---------------------------------------------------------------------------
# Part C: consolidation programs (Eva + WP)
# ---------------------------------------------------------------------------

OBSERVE_HDR = """#ifdef __FRAMAC__
#define OBSERVE(tag, c)
#else
#include <stdio.h>
#define OBSERVE(tag, c) printf("%s=%d\\n", tag, (int)(c))
#endif
"""


def gen_cons(rng: random.Random, name: str) -> dict[str, Any]:
    k = rng.randint(1, 60)
    n = rng.randint(1, 4)
    writer = rng.choice(["x_input", "y_input", "x_same", "none", "x_input_guarded"])
    extra_check = rng.random() < 0.5
    use_admit = rng.random() < 0.4
    use_eva = rng.random() < 0.7
    inputs = [rng.choice([k, k, 0, k + 1]) for _ in range(5)]
    body: list[str] = []
    body.append(f'    OBSERVE("k_a", x == {k});')
    body.append(f'    OBSERVE("k_d", x == {k});')
    body.append(f"    //@ assert k_d: x == {k};")
    if writer == "x_input":
        body.append("    x = input();")
    elif writer == "x_input_guarded":
        body.append(f"    y = input();\n    if (y == {k}) x = y;")
    elif writer == "y_input":
        body.append("    y = input();")
    elif writer == "x_same":
        body.append("    x = x + 0;")
    body.append(f'    OBSERVE("k_c", x == {k});')
    body.append(f"    //@ assert k_c: x == {k};")
    if extra_check:
        body.append('    OBSERVE("k_e", y >= 0);')
        body.append("    //@ check k_e: y >= 0;")
    if use_admit:
        body.append('    OBSERVE("k_h", i >= 0);')
        body.append("    //@ admit k_h: i >= 0;")
    src = OBSERVE_HDR + "int input(void);\n\n"
    src += f"void f(int n) {{\n  int x = {k};\n  int y = 0;\n"
    src += (
        f"  /*@ loop invariant k_a: x == {k};\n      loop invariant k_b: 0 <= i;\n      loop assigns i, x, y;\n  */\n"
    )
    src += "  for (int i = 0; i < n; i++) {\n" + "\n".join(body) + "\n  }\n"
    src += f'  OBSERVE("k_a", x == {k});\n  OBSERVE("k_f", x == {k});\n  //@ assert k_f: x == {k};\n}}\n\n'
    src += "#ifndef __FRAMAC__\nstatic const int inputs[5] = {" + ", ".join(map(str, inputs)) + "};\n"
    src += "static int input_k = 0;\nint input(void) { return inputs[input_k++ % 5]; }\n#endif\n\n"
    src += f"int main(void) {{\n  f({n});\n  return 0;\n}}\n"
    wp = "-wp -wp-prover alt-ergo -wp-timeout 10 -wp-par 1 -wp-fct f"
    flags = ("-eva -then " + wp) if use_eva else wp
    return {"name": name, "kind": "cons", "src": src, "framac_flags": flags, "writer": writer}


# ---------------------------------------------------------------------------
# Part C / D.4: ghost fragment programs
# ---------------------------------------------------------------------------

# locations: 1 x1, 2 x2 (non-ghost int); 3 g3 (ghost int); 4 p4 (int *, to
# x1|x2); 5 q5 (ghost int *, to x1|x2); 6 r6 (ghost int \ghost *, to g3);
# 7 c7 (non-ghost loop counter); 8 gc8 (ghost loop counter in main);
# 9 gc9 (ghost loop counter in ghost functions)
GNAMES = {1: "x1", 2: "x2", 3: "g3", 4: "p4", 5: "q5", 6: "r6", 7: "c7", 8: "gc8", 9: "gc9"}
GHOST_LOCS = [3, 5, 6, 8, 9]
PTR_LOCS = [4, 5, 6]
PGHOST_LOCS = [6]


def _reads_var(e: Any) -> bool:
    if not isinstance(e, list) or not e:
        return False
    if e[0] in ("v", "d"):
        return True
    return any(_reads_var(x) for x in e[1:] if isinstance(x, list))


class GhostGen:
    def __init__(self, rng: random.Random, allow_spin: bool, verified_legal: bool = False) -> None:
        self.rng = rng
        self.allow_spin = allow_spin
        self.verified_legal = verified_legal

    def expr(self, ghost_ctx: bool) -> tuple[Any, str]:
        r = self.rng
        leaves: list[tuple[Any, str]] = [
            (["c", r.randint(0, 4)], None),  # type: ignore[list-item]
            (["v", 1], "x1"),
            (["v", 2], "x2"),
            (["d", 4], "(*p4)"),
        ]
        ghost_leaves = [(["v", 3], "g3"), (["d", 5], "(*q5)"), (["d", 6], "(*r6)")]
        if ghost_ctx or (not self.verified_legal and r.random() < 0.04):
            leaves += ghost_leaves

        def leaf() -> tuple[Any, str]:
            j, t = r.choice(leaves)
            if j[0] == "c":
                return j, str(j[1])
            return j, t

        a = leaf()
        if r.random() < 0.3:
            b = leaf()
            return ["add", a[0], b[0]], f"({a[1]} + {b[1]})"
        return a

    def lval(self, ghost_ctx: bool) -> tuple[Any, str]:
        r = self.rng
        ng = [(["var", 1], "x1"), (["var", 2], "x2"), (["deref", 4], "*p4")]
        gh = [(["var", 3], "g3"), (["deref", 6], "*r6")]
        bad = [(["deref", 5], "*q5")]
        if ghost_ctx:
            pool = gh if (self.verified_legal or r.random() < 0.92) else ng + bad
        else:
            pool = ng if (self.verified_legal or r.random() < 0.95) else gh + bad
        return r.choice(pool)

    def instr(self, ghost_ctx: bool, calls: bool) -> tuple[Any, str]:
        r = self.rng
        k = r.random()
        if k < 0.45:
            lv, lt = self.lval(ghost_ctx)
            e, et = self.expr(ghost_ctx)
            return ["set", lv, e], f"{lt} = {et};"
        if k < 0.55:
            if self.verified_legal:
                if ghost_ctx:
                    p = r.choice([5, 6])
                    x = 3 if p == 6 else r.choice([1, 2])
                else:
                    p = 4
                    x = r.choice([1, 2])
            else:
                p = r.choice([4, 5, 6]) if ghost_ctx else (4 if r.random() < 0.95 else r.choice([5, 6]))
                if p == 6:
                    x = 3 if r.random() < 0.95 else r.choice([1, 2])
                else:
                    x = r.choice([1, 2]) if r.random() < 0.95 else 3
            return ["addr", p, x], f"{GNAMES[p]} = &{GNAMES[x]};"
        if k < 0.68 and not (self.verified_legal and ghost_ctx):
            # builtin targets are non-ghost memory only: passing a pointer to
            # ghost memory (a ghost-qualified pointer) to the void * parameter is rejected
            # by Frama-C's cast check, a shape outside the modelled fragment
            bpool = (
                [(["var", 1], "x1"), (["var", 2], "x2"), (["deref", 4], "*p4")]
                if self.verified_legal
                else [(["var", 1], "x1"), (["var", 2], "x2"), (["deref", 4], "*p4"), (["deref", 5], "*q5")]
            )
            lv, lt = r.choice(bpool)
            if lv[0] == "var":
                arg = "&" + lt
            else:
                arg = GNAMES[lv[1]]
            return ["builtin", lv, ["c", 0]], f"__builtin_memset({arg}, 0, sizeof(int));"
        if k < 0.8:
            lv, lt = self.lval(ghost_ctx)
            e, et = self.expr(ghost_ctx)
            return ["asm", lv, e], f'__asm__ volatile ("movl %1, %0" : "=r"({lt}) : "r"({et}));'
        if calls and ghost_ctx:
            g = r.choice([1, 2])
            return ["call", g], f"gf{g}();"
        lv, lt = self.lval(ghost_ctx)
        e, et = self.expr(ghost_ctx)
        return ["set", lv, e], f"{lt} = {et};"

    def stmt(self, depth: int, ghost_ctx: bool, loops: bool, calls: bool) -> tuple[Any, str, str, str]:
        """(model, annotated text, instrumented text, erased text)"""
        r = self.rng
        k = r.random()
        if depth == 0 or k < 0.4:
            j, t = self.instr(ghost_ctx, calls)
            return j, t, t, t
        if not ghost_ctx and k < 0.6:
            j, t = self.ghost_block(depth - 1, loops, calls)
            return ["ghost", j], f"/*@ ghost {t} */", t, ";"
        if k < 0.75:
            a = self.stmt(depth - 1, ghost_ctx, loops, calls)
            b = self.stmt(depth - 1, ghost_ctx, loops, calls)
            return ["seq", a[0], b[0]], a[1] + "\n  " + b[1], a[2] + "\n  " + b[2], a[3] + "\n  " + b[3]
        if k < 0.88 or not loops or (self.verified_legal and ghost_ctx):
            # a constant condition is folded by the CIL front end, which drops
            # the dead branch before the ghost checks run: a shape outside the
            # modelled fragment, so if conditions always read a variable
            e, et = self.expr(ghost_ctx)
            while not _reads_var(e):
                e, et = self.expr(ghost_ctx)
            a = self.stmt(depth - 1, ghost_ctx, loops, calls)
            b = self.stmt(depth - 1, ghost_ctx, loops, calls)
            return (
                ["if", e, a[0], b[0]],
                f"if ({et}) {{ {a[1]} }} else {{ {b[1]} }}",
                f"if ({et}) {{ {a[2]} }} else {{ {b[2]} }}",
                f"if ({et}) {{ {a[3]} }} else {{ {b[3]} }}",
            )
        cnt = 8 if ghost_ctx else 7
        n = r.randint(0, 3)
        a = self.stmt(depth - 1, ghost_ctx, False, calls)
        cn = GNAMES[cnt]
        j = [
            "seq",
            ["set", ["var", cnt], ["c", n]],
            ["while", ["v", cnt], ["seq", a[0], ["set", ["var", cnt], ["add", ["v", cnt], ["c", -1]]]]],
        ]

        def mk(t: str) -> str:
            return f"{cn} = {n}; while ({cn}) {{ {t} {cn} = {cn} + -1; }}"

        return j, mk(a[1]), mk(a[2]), mk(a[3])

    def ghost_block(self, depth: int, loops: bool, calls: bool) -> tuple[Any, str]:
        j, t, _, _ = self.stmt(max(depth, 0), True, loops, calls)
        return j, t

    def fun_body(self, spin: bool) -> tuple[Any, str]:
        if spin and not self.verified_legal:
            return ["while", ["c", 1], ["skip"]], "while (1) ;"
        r = self.rng
        j, t, _, _ = self.stmt(1, True, False, False)
        if not self.verified_legal and r.random() < 0.4:
            n = r.randint(0, 2)
            inner, it, _, _ = self.stmt(1, True, False, False)
            j = [
                "seq",
                j,
                [
                    "seq",
                    ["set", ["var", 9], ["c", n]],
                    ["while", ["v", 9], ["seq", inner, ["set", ["var", 9], ["add", ["v", 9], ["c", -1]]]]],
                ],
            ]
            t = f"{t} gc9 = {n}; while (gc9) {{ {it} gc9 = gc9 + -1; }}"
        return j, t


def gen_ghost(
    rng: random.Random, name: str, allow_spin: bool, depth: int = 3, verified_legal: bool = False
) -> dict[str, Any]:
    gg = GhostGen(rng, allow_spin, verified_legal=verified_legal)
    init = {
        1: rng.randint(0, 5),
        2: rng.randint(0, 5),
        3: rng.randint(0, 5),
        4: rng.choice([1, 2]),
        5: rng.choice([1, 2]),
        6: 3,
        7: 0,
        8: 0,
        9: 0,
    }
    funs = []
    for g in (1, 2):
        spin = allow_spin and g == 2 and rng.random() < 0.3
        fj, ft = gg.fun_body(spin)
        funs.append((g, fj, ft))
    parts = [gg.stmt(depth, False, True, True) for _ in range(rng.randint(1, 3))]
    # every ghost function is called: the model checks a ghost function body
    # at its call sites only, Frama-C checks every ghost definition
    for g, _, _ in funs:
        parts.append((["ghost", ["call", g]], f"/*@ ghost gf{g}(); */", f"gf{g}();", ";"))
    model = parts[0][0]
    for p in parts[1:]:
        model = ["seq", model, p[0]]
    decls_ng = f"int x1 = {init[1]}, x2 = {init[2]}, c7 = 0;\nint *p4 = &{GNAMES[init[4]]};\n"
    decls_g_ann = (
        f"//@ ghost int g3 = {init[3]};\n//@ ghost int gc8 = 0;\n//@ ghost int gc9 = 0;\n"
        f"//@ ghost int *q5 = &{GNAMES[init[5]]};\n//@ ghost int \\ghost *r6 = &g3;\n"
    )
    decls_g_c = f"int g3 = {init[3]};\nint gc8 = 0;\nint gc9 = 0;\nint *q5 = &{GNAMES[init[5]]};\nint *r6 = &g3;\n"
    funs_ann = "".join(f"/*@ ghost void gf{g}(void) {{ {t} }} */\n" for g, _, t in funs)
    funs_c = "".join(f"void gf{g}(void) {{ {t} }}\n" for g, _, t in funs)
    body_ann = "\n  ".join(p[1] for p in parts)
    body_full = "\n  ".join(p[2] for p in parts)
    body_er = "\n  ".join(p[3] for p in parts)
    printer = "static int pid(int *p) { return p == &x1 ? 1 : p == &x2 ? 2 : p == &g3 ? 3 : 0; }\n"
    show = '  printf("V %d %d %d %d %d %d %d %d %d\\n", x1, x2, g3, pid(p4), pid(q5), pid(r6), c7, gc8, gc9);\n'
    ann = decls_ng + decls_g_ann + funs_ann + "int main(void) {\n  " + body_ann + "\n  return 0;\n}\n"
    full = (
        "#include <stdio.h>\n#include <string.h>\n"
        + decls_ng
        + decls_g_c
        + funs_c
        + printer
        + "int main(void) {\n  "
        + body_full
        + "\n"
        + show
        + "  return 0;\n}\n"
    )
    erased = (
        "#include <stdio.h>\n#include <string.h>\n"
        + decls_ng
        + decls_g_c
        + funs_c
        + printer
        + "int main(void) {\n  "
        + body_er
        + "\n"
        + show
        + "  return 0;\n}\n"
    )
    return {
        "name": name,
        "kind": "ghost",
        "src": ann,
        "full": full,
        "erased": erased,
        "model": {
            "case": name,
            "info": {"ghost": GHOST_LOCS, "ptr": PTR_LOCS, "pghost": PGHOST_LOCS},
            "fenv": [{"id": g, "body": fj} for g, fj, _ in funs],
            "prog": model,
            "mem": [[k, v] for k, v in init.items()],
            "locs": [1, 2, 3, 4, 5, 6, 7, 8, 9],
        },
    }


# ---------------------------------------------------------------------------
# Part C: reduc programs
# ---------------------------------------------------------------------------

FLOAT_POOL = [
    1.0 / 3.0,
    0.25,
    0.1,
    2.0 / 3.0,
    1e308,
    1e-5,
    123456.789,
    0.5,
    1.5,
    3.0,
    -0.1,
    -1.0 / 3.0,
    7.0 / 9.0,
    1e-300,
    9.5367431640625e-07,
    1234567890125.0,
    0.3,
    2.0,
]
F32_POOL = [0.1, 1.0 / 3.0, 0.25, 0.3, 2.5, 1e-3, 16777217.0, 0.7]


def gen_reduc(rng: random.Random, name: str) -> dict[str, Any]:
    """Reduc annotations are read in front of the MARK(k) statements; the
    gcc/clang build prints the state at each MARK."""
    a, b = rng.sample(FLOAT_POOL, 2)
    fa, fb = rng.sample(F32_POOL, 2)
    ia, ib = rng.sample(range(-9, 10), 2)
    lo = rng.choice([-399, -101, -37, -12, 1, 3, 5])
    m = rng.choice([2, 3, 4, 5, 8])
    hi = lo + m * rng.randint(4, 30)
    nan_kind = rng.choice(["none", "div", "union"])
    src = "volatile int v = 1;\nvolatile int mark;\n"
    if nan_kind == "union":
        src += "volatile unsigned long long nb = 0x3ff0000000000000ULL;\nunion U { unsigned long long u; double d; };\n"
    src += (
        "#ifdef __FRAMAC__\n#define MARK(k) mark = k\n#else\n#include <stdio.h>\n"
        '#define MARK(k) printf("M %d %a %a %d %d %d %a\\n", k, d0, (double)f0, i0, x, y, z)\n#endif\n'
    )
    src += "int main(void) {\n  double d0, z;\n  float f0;\n  int i0, x, y;\n"
    src += f"  d0 = v ? {c_double(a)} : {c_double(b)};\n"
    src += f"  f0 = v ? {c_double(fa)}f : {c_double(fb)}f;\n"
    src += f"  i0 = v ? {ia} : {ib};\n"
    src += f"  x = {lo};\n  y = {lo};\n"
    if nan_kind == "div":
        src += "  double zz = 0.0;\n  z = zz / zz;\n"
    elif nan_kind == "union":
        src += "  union U un;\n  un.u = nb;\n  z = un.d;\n"
    else:
        src += "  z = d0;\n"
    src += "  MARK(1);\n"
    src += f"  while (x < {hi}) {{\n    y = x;\n    MARK(2);\n    x = x + {m};\n  }}\n"
    src += "  MARK(3);\n  int r = v;\n  int t = 10 / r;\n"
    src += "  return t + (d0 > 0) + (f0 > 0) + i0 + (z > 0) + x + y;\n}\n"
    flags = "-eva -reduc -reduc-gen-annot all" + (" -warn-special-float none" if nan_kind == "div" else "")
    lo_d, hi_d = sorted([a, b])
    lo_f, hi_f = sorted([f32(fa), f32(fb)])
    designated = {
        "d0": ["float", str(bits_of(lo_d)), str(bits_of(hi_d)), False],
        "f0": ["float", str(bits_of(lo_f)), str(bits_of(hi_f)), False],
        "i0": ["small", [str(x) for x in sorted({ia, ib})]],
    }
    if nan_kind == "none":
        designated["z"] = designated["d0"]
    elif nan_kind == "div":
        designated["zz"] = ["float", str(bits_of(0.0)), str(bits_of(0.0)), False]
    elif nan_kind == "union":
        # Without -warn-special-float none, Eva emits an is_finite alarm on the
        # volatile union read z = un.d and reduces z to [-DBL_MAX, +DBL_MAX].
        dbl_max = 1.7976931348623157e308
        designated["z"] = ["float", str(bits_of(-dbl_max)), str(bits_of(dbl_max)), False]
    return {
        "name": name,
        "kind": "reduc",
        "src": src,
        "framac_flags": flags,
        "designated": designated,
        "nan_kind": nan_kind,
        "loop": [lo, hi, m],
    }


# ---------------------------------------------------------------------------
# Part C / D.3: prototypes and asm statements
# ---------------------------------------------------------------------------


def rand_cty(rng: random.Random, d: int) -> Any:
    k = rng.randint(0, 2 if d == 0 else 6)
    if k == 0:
        return "int"
    if k == 1:
        return "char"
    if k == 2:
        return ["struct", rng.random() < 0.6]
    if k == 3:
        return ["ptr", rng.random() < 0.25, "void"]
    return ["ptr", rng.random() < 0.25, rand_cty(rng, d - 1)]


def cty_c(t: Any, name: str) -> str:
    """C declaration of name with model type t (CPtr(c, u): c = the pointed
    object is const)"""
    flags = []
    while isinstance(t, list) and t[0] == "ptr":
        flags.append(t[1])
        t = t[2]
    if t in ("int", "char", "void"):
        base = t
    else:
        base = f"struct {'SP' if t[1] else 'SN'}"
    if not flags:
        return f"{base} {name}"
    s = base + (" const" if flags[-1] else "")
    for j in range(len(flags) - 1, 0, -1):
        s += " *" + (" const" if flags[j - 1] else "")
    return s + " *" + name


def proto_c(name: str, params: list[Any], variadic: bool) -> str:
    ps = [cty_c(t, f"a{i}") for i, t in enumerate(params)]
    if variadic:
        ps = ps + ["..."]
    return f"void {name}({', '.join(ps) if ps else 'void'})"


FIXED_PROTOS: list[tuple[list[Any], bool]] = [
    ([["ptr", False, "int"]], False),
    ([["ptr", False, ["ptr", False, "int"]]], False),
    ([["ptr", True, "int"]], False),
    ([["ptr", False, "char"]], False),
    ([["ptr", False, "void"]], False),
    ([["ptr", False, ["struct", True]]], False),
    ([["ptr", False, ["struct", False]]], False),
    (["int"], True),
    ([], False),
    (
        [
            "int",
            ["ptr", False, "int"],
            ["ptr", False, "char"],
            ["ptr", False, ["ptr", False, "int"]],
            ["ptr", True, "char"],
        ],
        False,
    ),
    ([["ptr", True, ["ptr", False, "int"]]], False),
    ([["ptr", False, ["ptr", True, "int"]]], False),
    ([["struct", True]], False),
    ([["ptr", False, ["ptr", False, ["ptr", False, "char"]]]], False),
]


def fix_variadic(params: list[Any], variadic: bool) -> list[Any]:
    """C99 needs a named parameter before "...": a trailing int"""
    if variadic and (not params or params[-1] != "int"):
        return params + ["int"]
    return params


def asm_c(outs: list[tuple[int, bool]], ins: list[Any], memory: bool, concrete: bool) -> str:
    """outs: (scalar index, inout); ins: ["ptr", k] | ["addr", x] | ["scalar"]"""
    ops_out = [f'"{"+r" if io else "=r"}"(s{x})' for x, io in outs]
    ops_in = []
    for i in ins:
        if i[0] == "ptr":
            ops_in.append(f'"r"(p{i[1]})')
        elif i[0] == "addr":
            ops_in.append(f'"r"(&s{i[1]})')
        else:
            ops_in.append('"r"(3)')
    tmpl: list[str] = []
    if concrete:
        for n, (_, io) in enumerate(outs):
            tmpl.append(f"addl $1, %{n}" if io else f"movl $5, %{n}")
        for n, i in enumerate(ins):
            if i[0] in ("ptr", "addr") and memory:
                tmpl.append(f"movl $7, (%{len(outs) + n})")
    t = "\\n\\t".join(tmpl)
    clob = ' : "memory"' if memory else ""
    return f'__asm__ volatile ("{t}" : {", ".join(ops_out)} : {", ".join(ops_in)}{clob});'


def rand_asm(rng: random.Random) -> dict[str, Any]:
    outs = [(x, rng.random() < 0.3) for x in sorted(rng.sample(range(4), rng.randint(0, 2)))]
    ins: list[Any] = []
    for _ in range(rng.randint(0, 3)):
        k = rng.random()
        if k < 0.4:
            ins.append(["ptr", rng.randint(0, 3)])
        elif k < 0.75:
            ins.append(["addr", rng.choice([x for x in range(4) if x not in [o for o, _ in outs]] or [0])])
        else:
            ins.append(["scalar"])
    # avoid duplicate pointer operands
    seen: set[str] = set()
    uniq = []
    for i in ins:
        key = json.dumps(i)
        if i[0] != "scalar" and key in seen:
            continue
        seen.add(key)
        uniq.append(i)
    return {"outs": outs, "ins": uniq, "memory": rng.random() < 0.5}


def write_body(params: list[Any], variadic: bool) -> str:
    """worst-case implementation: write every object writable through a
    chain of pointers to non-const (the model's may_write) and print it"""
    lines = []
    for i, t in enumerate(params):
        if isinstance(t, list) and t[0] == "struct" and t[1]:
            lines.append(f"  if (a{i}.q) {{ *a{i}.q = 99; obs_f({i}, 0); }}")
        e = f"a{i}"
        d = 0
        while isinstance(t, list) and t[0] == "ptr":
            d += 1
            c, u = t[1], t[2]
            lines.append(f"  if (!{e}) return;")
            if not c:
                if u in ("int", "char"):
                    lines.append(f"  *{e} = 99; obs_w({i}, {d});")
                elif u == "void":
                    lines.append(f"  *(char *){e} = 99; obs_w({i}, {d});")
                elif u[0] == "struct":
                    lines.append(f"  {e}->a = 99; obs_w({i}, {d});")
                else:
                    lines.append(f"  *{e} = *{e}; obs_w({i}, {d});")
            if isinstance(u, list) and u[0] == "struct" and u[1]:
                lines.append(f"  if ({e}->q) {{ *{e}->q = 99; obs_f({i}, {d}); }}")
            if not (isinstance(u, list) and u[0] == "ptr"):
                break
            e = f"(*{e})"
            t = u
    lines.append("  spec_g = 99; obs_g();")
    if variadic:
        last = f"a{len(params) - 1}"
        lines.append(
            f"  {{ va_list ap; va_start(ap, {last}); int *vp = va_arg(ap, int *); *vp = 99; va_end(ap); obs_v(); }}"
        )
    return "\n".join(lines)


def gen_spec(rng: random.Random, name: str) -> dict[str, Any]:
    protos = []
    for k in range(4):
        variadic = rng.random() < 0.2
        params = fix_variadic([rand_cty(rng, 3) for _ in range(rng.randint(0, 3))], variadic)
        protos.append({"name": f"f_{k}", "params": params, "variadic": variadic, "has_body": k == 3})
    asms = [rand_asm(rng) for _ in range(3)]
    return build_spec_file(name, protos, asms, concrete=True)


STRUCTS = "struct SP { int a; int *q; };\nstruct SN { int a; };\n"


def build_spec_file(
    name: str, protos: list[dict[str, Any]], asms: list[dict[str, Any]], concrete: bool
) -> dict[str, Any]:
    src = "#include <stdarg.h>\n#ifndef __FRAMAC__\n#include <stdio.h>\n#endif\n" + STRUCTS + "int spec_g;\n"
    src += "#ifndef __FRAMAC__\n"
    src += "static int cur_f = -1;\n"
    src += 'static void obs_w(int i, int d) { printf("W %d deref:%d:%d\\n", cur_f, i, d); }\n'
    src += 'static void obs_f(int i, int d) { printf("W %d field:%d:%d\\n", cur_f, i, d); }\n'
    src += 'static void obs_g(void) { printf("W %d globals\\n", cur_f); }\n'
    src += 'static void obs_v(void) { printf("W %d varargs\\n", cur_f); }\n#endif\n'
    for p in protos:
        sig = proto_c(p["name"], p["params"], p["variadic"])
        if p["has_body"]:
            src += f"{sig} {{\n  spec_g = 1;\n}}\n"
        else:
            src += f"{sig};\n"
    # asm statements
    src += "void a_main(void) {\n  int s0 = 0, s1 = 1, s2 = 2, s3 = 3;\n  int t0 = 0, t1 = 0, t2 = 0, t3 = 0;\n"
    src += "  int *p0 = &t0, *p1 = &t1, *p2 = &t2, *p3 = &t3;\n"
    asm_lines = []
    for k, a in enumerate(asms):
        line = asm_c(a["outs"], a["ins"], a["memory"], concrete)
        asm_lines.append(line)
        src += f"  {line}\n"
        src += "#ifndef __FRAMAC__\n"
        src += (
            f'  printf("A {k} %d %d %d %d %d %d %d %d\\n", s0, s1, s2, s3, t0, t1, t2, t3);\n'
            "  s0 = 0; s1 = 1; s2 = 2; s3 = 3; t0 = t1 = t2 = t3 = 0;\n"
        )
        src += "#endif\n"
    src += "}\n"
    # worst-case implementations and the driver main (gcc only)
    if concrete:
        src += "#ifndef __FRAMAC__\n"
        for p in protos:
            if p["has_body"]:
                continue
            sig = proto_c("w_" + p["name"], p["params"], p["variadic"])
            src += f"{sig} {{\n{write_body(p['params'], p['variadic'])}\n}}\n"
        src += "static int other_i = 0;\nstatic int *other_p = &other_i;\n"
        src += "int main(void) {\n"
        for k, p in enumerate(protos):
            if p["has_body"]:
                continue
            args = []
            prelude = []
            for i, t in enumerate(p["params"]):
                v, pre = build_arg(t, f"v{k}_{i}")
                prelude += pre
                args.append(v)
            if p["variadic"]:
                prelude.append(f"    int va{k} = 0;")
                args = args + [f"&va{k}"]
            src += "  {\n" + "\n".join(prelude) + f"\n    cur_f = {k};\n    w_{p['name']}({', '.join(args)});\n  }}\n"
        src += "  a_main();\n  return 0;\n}\n#endif\n"
    return {"name": name, "kind": "spec", "src": src, "protos": protos, "asms": asms}


def build_arg(t: Any, v: str) -> tuple[str, list[str]]:
    """an object graph for a parameter of type t: every pointer is valid"""
    if t in ("int", "char"):
        return "0", []
    if t[0] == "struct":
        if t[1]:
            return v, [f"    int {v}_q = 0; struct SP {v} = {{0, &{v}_q}};"]
        return v, [f"    struct SN {v} = {{0}};"]
    u = t[2]
    if u == "void":
        return f"(void *)&{v}_o", [f"    int {v}_o = 0;"]
    if u in ("int", "char"):
        return f"&{v}_o", [f"    {u} {v}_o = 0;"]
    sub, pre = build_arg(u, v + "x")
    if u[0] == "struct":
        return f"&{sub}", pre
    return f"&{v}_p", pre + [f"    {cty_c(u, v + '_p')} = {sub};"]


# ---------------------------------------------------------------------------
# Part D inputs
# ---------------------------------------------------------------------------


def gen_graphs(rng: random.Random, count: int) -> str:
    out = []
    for g in range(count):
        n = rng.randint(2, 5)
        nodes = list(range(1, n + 1))
        ems: dict[int, list[tuple[int, str, list[str]]]] = {k: [] for k in nodes}
        for k in nodes:
            for e in rng.sample([1, 2, 3], rng.randint(0, 3)):
                s = rng.choices(["T", "DK", "FIR", "FAR"], [5, 3, 2, 1])[0]
                hyps: list[str] = []
                if s in ("T", "DK"):
                    hyps = [str(h) for h in nodes if rng.random() < 0.35]
                    if rng.random() < 0.2:
                        hyps.append(rng.choice(["R1", "R2", "R3"]))
                ems[k].append((e, s, hyps))
        # nodes on a cycle (through True / Dont_know hypotheses) get no False
        edges = {k: {int(h) for _, _, hs in ems[k] for h in hs if not h.startswith("R")} for k in nodes}

        def reach(a: int, edges: dict[int, set[int]] = edges) -> set[int]:
            seen: set[int] = set()
            todo = list(edges[a])
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo += list(edges[x])
            return seen

        for k in nodes:
            if k in reach(k):
                ems[k] = [(e, s, hs) for e, s, hs in ems[k] if s in ("T", "DK")]
        out.append(f"G {g}")
        for k in nodes:
            out.append(f"N {k} {rng.randint(1, 3)}")
        for k in nodes:
            for e, s, hs in ems[k]:
                out.append(" ".join(["E", str(k), str(e), s] + hs))
        perms = list(itertools.permutations(nodes))
        orders = perms if len(perms) <= 6 else rng.sample(perms, 4)
        for o in orders:
            out.append("O " + " ".join(map(str, o)))
    return "\n".join(out) + "\n"


def gen_literals(rng: random.Random) -> list[int]:
    vals: list[float] = [
        1.0 / 3.0,
        0.25,
        1e308,
        0.1,
        -0.1,
        2.0 / 3.0,
        3.814697265625e-06,
        1234567890125.0,
        1234567890135.0,
        5e-324,
        2.2250738585072014e-308,
        1.7976931348623157e308,
        0.5,
        1.0,
        999999999999.5,
        0.30000000000000004,
        123456.789,
        1e22,
        1e23,
        -0.0,
        0.0,
    ]
    vals += [10.0**k for k in range(-30, 31)]
    vals += [f32(x) for x in (0.1, 1.0 / 3.0, 0.3, 3.4028234663852886e38, 1.1754943508222875e-38, 1e-45, 16777217.0)]
    vals += [2.0**k for k in range(-1074, 1024, 41)]
    bits = [bits_of(x) for x in vals]
    for _ in range(300):
        while True:
            b = rng.getrandbits(64)
            e = (b >> 52) & 0x7FF
            if e != 0x7FF:
                break
        bits.append(b)
    for _ in range(40):
        bits.append(rng.randint(1, (1 << 52) - 1))  # subnormals
    return bits


def gen_infer(rng: random.Random) -> dict[str, Any]:
    protos = []
    for k, (params, variadic) in enumerate(FIXED_PROTOS):
        protos.append(
            {"name": f"f_fix{k}", "params": fix_variadic(params, variadic), "variadic": variadic, "has_body": False}
        )
    for k in range(30):
        variadic = rng.random() < 0.15
        params = fix_variadic([rand_cty(rng, 3) for _ in range(rng.randint(0, 3))], variadic)
        protos.append({"name": f"f_r{k}", "params": params, "variadic": variadic, "has_body": k % 5 == 0})
    asms = [
        {"outs": [], "ins": [["addr", 0]], "memory": True},
        {"outs": [], "ins": [["ptr", 0]], "memory": False},
        {"outs": [(2, False)], "ins": [["scalar"]], "memory": False},
    ]
    asms += [rand_asm(rng) for _ in range(20)]
    return build_spec_file("infer", protos, asms, concrete=False)


def asm_model(a: dict[str, Any]) -> dict[str, Any]:
    ins = []
    for i in a["ins"]:
        ins.append(i if i[0] != "scalar" else ["scalar"])
    return {"outs": [x for x, _ in a["outs"]], "ins": ins, "memory": a["memory"]}


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--programs", type=int, default=48)
    ap.add_argument("--graphs", type=int, default=60)
    ap.add_argument("--ghost-sweep", type=int, default=160)
    a = ap.parse_args()
    out = Path(a.out)
    rng = random.Random(a.seed)
    (out / "c").mkdir(parents=True, exist_ok=True)
    (out / "d" / "ghost").mkdir(parents=True, exist_ok=True)
    meta = []
    kinds = ["cons", "ghost", "reduc", "spec"]
    ghost_idx = 0
    for i in range(a.programs):
        kind = kinds[i % 4]
        name = f"prog{i:03d}_{kind}"
        if kind == "cons":
            p = gen_cons(rng, name)
        elif kind == "ghost":
            p = gen_ghost(rng, name, allow_spin=False, depth=2)
            if ghost_idx % 3 == 0:
                p = gen_ghost(
                    random.Random(a.seed + 1000 + ghost_idx),
                    name,
                    allow_spin=False,
                    depth=2,
                    verified_legal=True,
                )
            ghost_idx += 1
        elif kind == "reduc":
            p = gen_reduc(rng, name)
        else:
            p = gen_spec(rng, name)
        (out / "c" / f"{name}.c").write_text(p.pop("src"), encoding="utf-8")
        if kind == "ghost":
            (out / "c" / f"{name}_full.c").write_text(p.pop("full"), encoding="utf-8")
            (out / "c" / f"{name}_erased.c").write_text(p.pop("erased"), encoding="utf-8")
        if kind == "spec":
            p["asm_model"] = [asm_model(x) for x in p["asms"]]
        meta.append(p)
    (out / "c" / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8")
    d = out / "d"
    (d / "graphs.txt").write_text(gen_graphs(rng, a.graphs), encoding="utf-8")
    (d / "literals.txt").write_text("\n".join(str(b) for b in gen_literals(rng)) + "\n", encoding="utf-8")
    inf = gen_infer(rng)
    (d / "infer.c").write_text(inf.pop("src"), encoding="utf-8")
    inf["asm_model"] = [asm_model(x) for x in inf["asms"]]
    (d / "infer_meta.json").write_text(json.dumps(inf, indent=1) + "\n", encoding="utf-8")
    gmeta = []
    for i in range(a.ghost_sweep):
        name = f"gs{i:03d}"
        p = gen_ghost(rng, name, allow_spin=True, depth=2)
        (d / "ghost" / f"{name}.c").write_text(p.pop("src"), encoding="utf-8")
        p.pop("full")
        p.pop("erased")
        gmeta.append(p)
    (d / "ghost_meta.json").write_text(json.dumps(gmeta, indent=1) + "\n", encoding="utf-8")
    print(
        f"[seeded] {a.programs} Part C programs, {a.graphs} graphs, {a.ghost_sweep} ghost sweep programs (seed {a.seed})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
