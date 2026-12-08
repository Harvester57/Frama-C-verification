"""Generator of the seeded inputs of Parts C and D (see run_diff.sh).

Part C: ``prog_NN.c`` holds one ACSL assertion ``A`` over constants in the
defect-relevant fragment of the ACSL typer (integer ``/`` and ``%`` with
negative operands, logic casts ``(_Bool)``, ``(char)``, ``(unsigned
char)``, ... of constants and of expressions, ``\\true`` / ``\\false`` under
``^^``, ``&&``, ``||``, ``!``, ``==>``).  Compiled with ``-DRUN`` the same
file evaluates the equivalent C99 expression at run time (every literal
goes through a ``volatile`` zero, so the sanitizers see the operations)
and prints ``TRUTH 0|1`` then ``DONE`` (the ground truth).  The same
assertion is written in prefix syntax to ``partc_corpus.txt`` for the
extracted model (partc_model.ml).  Every fifth program is a ``\\true ^^ P``
pattern (issue #237) and every fifth (offset 1) a ``(_Bool)k == k``
pattern (issue #240); divisors are never zero and every intermediate value
stays in [-2^20, 2^20], so the C side is UB-free.

Part D: ``partd_cases.txt`` lists the inputs of the in-process live probe
(diff_probe_upstream.ml) and of the model side (diff_probe_extracted.ml):
``FOLD`` integer terms for ``constFoldTermToInt`` (a full ``/`` and ``%``
grid with zero divisors plus random nested terms), ``COERCE`` logic casts
of constants for ``numeric_coerce`` and ``SAME`` behavior pairs for
``is_same_behavior``.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

Expr = tuple[Any, ...]

LIMIT = 2**20
REL_ACSL = {"eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
BIN_ACSL = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%"}
KIND_C = {
    "bool": "_Bool",
    "char": "char",
    "schar": "signed char",
    "uchar": "unsigned char",
    "short": "short",
    "ushort": "unsigned short",
}
KIND_BITS = {"bool": 1, "char": 8, "schar": 8, "uchar": 8, "short": 16, "ushort": 16}
KIND_SIGNED = {"bool": False, "char": True, "schar": True, "uchar": False, "short": True, "ushort": False}

# Part D literals m * 10^e (all exactly representable in the C source).
LITERALS = [(1, -1), (5, -1), (25, -2), (3, -1), (2, -1), (1, 0), (7, -3), (1, 1), (125, -3), (16777217, 0)]


class Overflow(Exception):
    pass


def tdiv(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) else -q


def wrap(kind: str, v: int) -> int:
    if kind == "bool":
        return 0 if v == 0 else 1
    m = 1 << KIND_BITS[kind]
    r = v % m
    if KIND_SIGNED[kind] and r >= m // 2:
        r -= m
    return r


def ev_term(e: Expr) -> int:
    if e[0] == "k":
        r = int(e[1])
    elif e[0] == "cast":
        r = wrap(str(e[1]), ev_term(e[2]))
    else:
        op, x, y = str(e[1]), ev_term(e[2]), ev_term(e[3])
        if op in ("div", "mod") and y == 0:
            raise Overflow
        if op == "add":
            r = x + y
        elif op == "sub":
            r = x - y
        elif op == "mul":
            r = x * y
        elif op == "div":
            r = tdiv(x, y)
        else:
            r = x - y * tdiv(x, y)
    if abs(r) >= LIMIT:
        raise Overflow
    return r


def ev_pred(p: Expr) -> bool:
    tag = p[0]
    if tag == "T":
        return True
    if tag == "F":
        return False
    if tag == "rel":
        a, b, r = ev_term(p[2]), ev_term(p[3]), str(p[1])
        return {"eq": a == b, "ne": a != b, "lt": a < b, "le": a <= b, "gt": a > b, "ge": a >= b}[r]
    if tag == "not":
        return not ev_pred(p[1])
    x, y = ev_pred(p[1]), ev_pred(p[2])
    return {"xor": x != y, "and": x and y, "or": x or y, "imp": (not x) or y}[tag]


def gen_term(rng: random.Random, depth: int) -> Expr:
    if depth == 0 or rng.random() < 0.3:
        return ("k", rng.randint(-20, 20))
    r = rng.random()
    if r < 0.25:
        kind = rng.choice(list(KIND_C))
        if rng.random() < 0.6:
            return ("cast", kind, ("k", rng.choice([0, 1, 2, 3, 127, 128, 200, 255, 256, 300, 40000, 65536])))
        return ("cast", kind, gen_term(rng, depth - 1))
    op = rng.choice(["add", "sub", "mul", "div", "div", "mod", "mod"])
    left = gen_term(rng, depth - 1)
    if op in ("div", "mod"):
        right: Expr = ("k", rng.choice([-7, -5, -3, -2, 2, 3, 4, 5, 7]))
    else:
        right = gen_term(rng, depth - 1)
    return ("bin", op, left, right)


def gen_rel(rng: random.Random, want: bool | None) -> Expr:
    for _ in range(200):
        a = gen_term(rng, 2)
        b = gen_term(rng, 1)
        try:
            va = ev_term(a)
            ev_term(b)
        except Overflow:
            continue
        r = rng.choice(list(REL_ACSL))
        if want is not None and rng.random() < 0.7:
            # anchor the right-hand side on the left value to control the truth
            b = ("k", va if r in ("eq", "le", "ge") else va + rng.choice([-1, 1]))
            if r == "ne":
                b = ("k", va)
            p: Expr = ("rel", r, a, b)
            if ev_pred(p) != want:
                p = ("not", p) if rng.random() < 0.5 else ("rel", {"eq": "ne", "ne": "eq"}.get(r, r), a, b)
            if ev_pred(p) == want:
                return p
            continue
        return ("rel", r, a, b)
    raise RuntimeError("no relation generated")


def gen_pred(rng: random.Random, depth: int, want: bool | None) -> Expr:
    if depth == 0 or rng.random() < 0.35:
        r = rng.random()
        if r < 0.1:
            return ("T",) if want is not False else ("F",)
        return gen_rel(rng, want)
    op = rng.choice(["xor", "xor", "and", "or", "not", "imp"])
    if op == "not":
        return ("not", gen_pred(rng, depth - 1, None if want is None else not want))
    return (op, gen_pred(rng, depth - 1, None), gen_pred(rng, depth - 1, None))


def make_pred(rng: random.Random, i: int) -> Expr:
    want = rng.random() < 0.5
    if i % 5 == 0:
        # issue #237 pattern: \true ^^ P (or P ^^ \true), P of either truth
        inner = gen_pred(rng, 1, rng.random() < 0.6)
        return ("xor", ("T",), inner) if rng.random() < 0.5 else ("xor", inner, ("T",))
    if i % 5 == 1:
        # issue #240 pattern: (_Bool)k == k on a constant k
        k = rng.choice([0, 1, 2, 3, 7, 100, 200, 255, 256, 300])
        base: Expr = ("rel", "eq", ("cast", "bool", ("k", k)), ("k", k))
        if rng.random() < 0.3:
            return ("and", base, gen_rel(rng, True))
        return base
    for _ in range(100):
        p = gen_pred(rng, 2, want)
        try:
            ev_pred(p)
        except Overflow:
            continue
        return p
    raise RuntimeError("no predicate generated")


def acsl_term(e: Expr) -> str:
    if e[0] == "k":
        return f"({e[1]})" if int(e[1]) < 0 else str(e[1])
    if e[0] == "cast":
        return (
            f"({KIND_C[str(e[1])]}){acsl_term(e[2])}" if e[2][0] == "k" else f"({KIND_C[str(e[1])]})({acsl_term(e[2])})"
        )
    return f"({acsl_term(e[2])} {BIN_ACSL[str(e[1])]} {acsl_term(e[3])})"


def acsl_pred(p: Expr) -> str:
    tag = p[0]
    if tag == "T":
        return "\\true"
    if tag == "F":
        return "\\false"
    if tag == "rel":
        return f"({acsl_term(p[2])} {REL_ACSL[str(p[1])]} {acsl_term(p[3])})"
    if tag == "not":
        return f"(! {acsl_pred(p[1])})"
    sym = {"xor": "^^", "and": "&&", "or": "||", "imp": "==>"}[tag]
    return f"({acsl_pred(p[1])} {sym} {acsl_pred(p[2])})"


def c_term(e: Expr) -> str:
    if e[0] == "k":
        return f"(V + ({e[1]}))"
    if e[0] == "cast":
        return f"((int)({KIND_C[str(e[1])]})({c_term(e[2])}))"
    return f"({c_term(e[2])} {BIN_ACSL[str(e[1])]} {c_term(e[3])})"


def c_pred(p: Expr) -> str:
    tag = p[0]
    if tag == "T":
        return "(V + 1)"
    if tag == "F":
        return "(V + 0)"
    if tag == "rel":
        return f"({c_term(p[2])} {REL_ACSL[str(p[1])]} {c_term(p[3])})"
    if tag == "not":
        return f"(!{c_pred(p[1])})"
    a, b = c_pred(p[1]), c_pred(p[2])
    if tag == "xor":
        return f"((!!{a}) != (!!{b}))"
    if tag == "and":
        return f"({a} && {b})"
    if tag == "or":
        return f"({a} || {b})"
    return f"((!{a}) || {b})"


def ml_term(e: Expr) -> str:
    if e[0] == "k":
        return f"K {e[1]}"
    if e[0] == "cast":
        return f"CAST {e[1]} {ml_term(e[2])}"
    return f"BIN {e[1]} {ml_term(e[2])} {ml_term(e[3])}"


def ml_pred(p: Expr) -> str:
    tag = p[0]
    if tag in ("T", "F"):
        return str(tag)
    if tag == "rel":
        return f"REL {p[1]} {ml_term(p[2])} {ml_term(p[3])}"
    if tag == "not":
        return f"NOT {ml_pred(p[1])}"
    return f"{str(tag).upper()} {ml_pred(p[1])} {ml_pred(p[2])}"


def c_file(p: Expr) -> str:
    return (
        "volatile int V = 0;\n"
        "void f(void)\n"
        "{\n"
        f"  /*@ assert A: {acsl_pred(p)}; */\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void)\n"
        "{\n"
        f"  int r = {c_pred(p)};\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        "  f();\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )


def fold_term(rng: random.Random, depth: int) -> str:
    if depth == 0 or rng.random() < 0.25:
        return f"K {rng.randint(-9, 9)}"
    if rng.random() < 0.15:
        return f"U {rng.choice(['neg', 'bnot', 'lnot'])} {fold_term(rng, depth - 1)}"
    op = rng.choice(
        ["add", "sub", "mul", "div", "div", "mod", "mod", "band", "bor", "bxor", "shl", "shr"]
        + ["eq", "ne", "le", "ge", "lt", "gt", "land", "lor"]
    )
    right = f"K {rng.randint(-2, 6)}" if op in ("shl", "shr") else fold_term(rng, depth - 1)
    return f"B {op} {fold_term(rng, depth - 1)} {right}"


def partd_cases(rng: random.Random) -> list[str]:
    lines = []
    for a in range(-12, 13):
        for b in range(-5, 6):
            lines.append(f"FOLD B div K {a} K {b}")
            lines.append(f"FOLD B mod K {a} K {b}")
    lines += [f"FOLD {fold_term(rng, 3)}" for _ in range(300)]
    for kind in ("bool", "char", "schar", "uchar", "short", "ushort", "int", "uint"):
        for v in (0, 1, 2, 127, 128, 255, 256, 300, 65535, 65536):
            lines.append(f"COERCE CI {kind} {v}")
    for fk in ("double", "float"):
        for m, e in LITERALS:
            lines.append(f"COERCE CF {fk} {m} {e}")
    base = "0 1 W- A-"
    pairs = [
        (base, base),
        (base, "0 1 W- F7"),
        ("0 1 W- F7", base),
        (base, "0 1 W- L7"),
        ("0 1 W- F7", "0 1 W- F8"),
        ("0 1 W- F7", "0 1 W- L7"),
        ("0 1 W- F7", "0 1 W- F7"),
        (base, "0 2 W- A-"),
        (base, "0 1 WA A-"),
        (base, "1 1 W- A-"),
        ("0 2 WA F7", "0 2 WA A-"),
    ]
    lines += [f"SAME B {x} B {y}" for x, y in pairs]
    return lines


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    out = Path(args.outdir)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    meta = []
    corpus = []
    for i in range(args.count):
        p = make_pred(rng, i)
        name = f"prog_{i:02d}"
        (out / f"{name}.c").write_text(c_file(p), encoding="utf-8", newline="\n")
        corpus.append(f"{name} {ml_pred(p)}")
        pattern = "pxor_true" if i % 5 == 0 else "bool_cast" if i % 5 == 1 else "random"
        meta.append({"name": name, "assertion": acsl_pred(p), "pattern": pattern, "expected_truth": ev_pred(p)})
    (out / "partc_corpus.txt").write_text("\n".join(corpus) + "\n", encoding="utf-8", newline="\n")
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    (out / "partd_cases.txt").write_text("\n".join(partd_cases(rng)) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {args.count} programs and the Part D case file (seed {args.seed})")


if __name__ == "__main__":
    main()
