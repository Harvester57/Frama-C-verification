"""Part C generator: seeded straight-line C functions with ACSL contracts.

Each program ``prog_NN.c`` defines ``int f(int a, int b)`` under
``requires -50 <= a <= 50 && 1 <= b <= 9`` with locals ``x, y`` built from
``+ - * / %`` (divisors are ``b`` or a non-zero constant) and ``if``
statements, returning ``x + y``, and one ``ensures`` clause that is true or
false on the input domain.  The same program is emitted as a
``WpVcTypes.fdecl`` value in ``partc_corpus.ml`` for the extracted model.
Compiled with ``-DRUN`` the C file enumerates the 909 inputs of the domain
and prints ``VIOL a b`` for every input whose result breaks the
``ensures`` clause (the C99 ground truth).  Candidates whose intermediate
values could leave ``[-2^30, 2^30]`` are rejected, so every run is UB-free.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

Expr = tuple[Any, ...]

A_RANGE = range(-50, 51)
B_RANGE = range(1, 10)
LIMIT = 2**30
VARS = {"a": 0, "b": 1, "x": 2, "y": 3}
C_OPS = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "lt": "<", "le": "<=", "eq": "=="}
ML_OPS = {
    "add": "OAdd",
    "sub": "OSub",
    "mul": "OMul",
    "div": "ODiv",
    "mod": "OMod",
    "lt": "OLt",
    "le": "OLe",
    "eq": "OEq",
}


class Overflow(Exception):
    pass


def tdiv(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) else -q


def ev(e: Expr, env: dict[str, int]) -> int:
    if e[0] == "c":
        r = int(e[1])
    elif e[0] == "v":
        r = env[str(e[1])]
    else:
        op, x, y = e[1], ev(e[2], env), ev(e[3], env)
        if op == "add":
            r = x + y
        elif op == "sub":
            r = x - y
        elif op == "mul":
            r = x * y
        elif op == "div":
            r = tdiv(x, y)
        elif op == "mod":
            r = x - y * tdiv(x, y)
        elif op == "lt":
            r = int(x < y)
        elif op == "le":
            r = int(x <= y)
        else:
            r = int(x == y)
    if abs(r) >= LIMIT:
        raise Overflow
    return r


def gen_expr(rng: random.Random, depth: int) -> Expr:
    if depth == 0 or rng.random() < 0.3:
        if rng.random() < 0.7:
            return ("v", rng.choice(["a", "b", "x", "y"]))
        return ("c", rng.randint(-9, 9))
    op = rng.choice(["add", "add", "sub", "sub", "mul", "div", "mod"])
    left = gen_expr(rng, depth - 1)
    if op in ("div", "mod"):
        right: Expr = ("v", "b") if rng.random() < 0.6 else ("c", rng.choice([2, 3, 5, -3, 7]))
    else:
        right = gen_expr(rng, depth - 1)
    return ("bin", op, left, right)


def gen_stmt(rng: random.Random) -> tuple:
    if rng.random() < 0.7:
        return ("set", rng.choice(["x", "y"]), gen_expr(rng, 2))
    cond: Expr = ("bin", rng.choice(["lt", "le", "eq"]), gen_expr(rng, 1), gen_expr(rng, 1))
    return (
        "if",
        cond,
        ("set", rng.choice(["x", "y"]), gen_expr(rng, 2)),
        ("set", rng.choice(["x", "y"]), gen_expr(rng, 2)),
    )


def run_prog(stmts: list, a: int, b: int) -> int:
    env = {"a": a, "b": b, "x": 0, "y": 0}

    def ex(s: tuple) -> None:
        if s[0] == "set":
            env[s[1]] = ev(s[2], env)
        elif ev(s[1], env) != 0:
            ex(s[2])
        else:
            ex(s[3])

    for s in stmts:
        ex(s)
    r = env["x"] + env["y"]
    if abs(r) >= LIMIT:
        raise Overflow
    return r


def c_expr(e: Expr) -> str:
    if e[0] == "c":
        return f"({e[1]})"
    if e[0] == "v":
        return str(e[1])
    return f"({c_expr(e[2])} {C_OPS[str(e[1])]} {c_expr(e[3])})"


def ml_z(k: int) -> str:
    return f"(BigZ.of_int ({k}))"


def ml_expr(e: Expr) -> str:
    if e[0] == "c":
        return f"(EConst {ml_z(int(e[1]))})"
    if e[0] == "v":
        return f"(EVar {VARS[str(e[1])]})"
    return f"(EBin ({ML_OPS[str(e[1])]}, {ml_expr(e[2])}, {ml_expr(e[3])}))"


def c_stmt(s: tuple) -> str:
    if s[0] == "set":
        return f"  {s[1]} = {c_expr(s[2])};"
    return f"  if {c_expr(s[1])} {{\n  {c_stmt(s[2])}\n  }} else {{\n  {c_stmt(s[3])}\n  }}"


def ml_stmt(s: tuple) -> str:
    if s[0] == "set":
        return f"(SAssign ({VARS[s[1]]}, {ml_expr(s[2])}))"
    return f"(SIf ({ml_expr(s[1])}, {ml_stmt(s[2])}, {ml_stmt(s[3])}))"


def ens_parts(kind: str, k: int) -> tuple[str, str, str]:
    """ACSL clause, C check on r, model predicate."""
    res, kz = "TResult", f"(TConst {ml_z(k)})"
    if kind == "ge":
        return f"\\result >= {k}", f"r >= {k}", f"(PRel (RLe, {kz}, {res}))"
    if kind == "le":
        return f"\\result <= {k}", f"r <= {k}", f"(PRel (RLe, {res}, {kz}))"
    if kind == "ne":
        return f"\\result != {k}", f"r != {k}", f"(PRel (RNe, {res}, {kz}))"
    return (
        f"\\result % 2 == {k}",
        f"r % 2 == {k}",
        f"(PRel (REq, TBin (OMod, {res}, TConst {ml_z(2)}), {kz}))",
    )


REQ_ML = (
    "(PAnd (PAnd (PRel (RLe, TConst (BigZ.of_int (-50)), TVar 0), PRel (RLe, TVar 0, TConst (BigZ.of_int 50))),"
    " PAnd (PRel (RLe, TConst (BigZ.of_int 1), TVar 1), PRel (RLe, TVar 1, TConst (BigZ.of_int 9)))))"
)


def make_program(rng: random.Random) -> dict | None:
    stmts = [gen_stmt(rng) for _ in range(rng.randint(2, 5))]
    try:
        results = [run_prog(stmts, a, b) for a in A_RANGE for b in B_RANGE]
    except Overflow:
        return None
    want_true = rng.random() < 0.5
    kind = rng.choice(["ge", "le", "ne", "mod2"])
    lo, hi = min(results), max(results)
    if kind == "ge":
        k = lo if want_true else lo + rng.randint(1, 3)
    elif kind == "le":
        k = hi if want_true else hi - rng.randint(1, 3)
    elif kind == "ne":
        k = hi + rng.randint(1, 5) if want_true else rng.choice(results)
    else:
        k = 0 if all(r % 2 == 0 for r in results) else rng.choice([0, 1, -1])
    acsl, c_chk, ml_ens = ens_parts(kind, k)
    return {"stmts": stmts, "acsl": acsl, "c_check": c_chk, "ml_ens": ml_ens}


def c_file(p: dict) -> str:
    body = "\n".join(c_stmt(s) for s in p["stmts"])
    return (
        "/*@ requires -50 <= a <= 50 && 1 <= b <= 9;\n"
        "    assigns \\nothing;\n"
        f"    ensures {p['acsl']};\n"
        "*/\n"
        "int f(int a, int b) {\n"
        "  int x = 0, y = 0;\n"
        f"{body}\n"
        "  return x + y;\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int a, b;\n"
        "  for (a = -50; a <= 50; a++)\n"
        "    for (b = 1; b <= 9; b++) {\n"
        "      int r = f(a, b);\n"
        f'      if (!({p["c_check"]})) printf("VIOL %d %d\\n", a, b);\n'
        "    }\n"
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )


def ml_fdecl(p: dict) -> str:
    body = "(SReturn (EBin (OAdd, EVar 2, EVar 3)))"
    for s in reversed(p["stmts"]):
        body = f"(SSeq ({ml_stmt(s)}, {body}))"
    body = f"(SSeq (SAssign (2, EConst BigZ.zero), SSeq (SAssign (3, EConst BigZ.zero), {body})))"
    return (
        "{ f_formals = [0; 1]; f_req = " + REQ_ML + "; f_ens = " + p["ml_ens"] + ";"
        " f_asg = [AAll 2; AAll 3]; f_body = " + body + " }"
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    out = Path(args.outdir)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    progs: list[dict] = []
    while len(progs) < args.count:
        p = make_program(rng)
        if p is not None:
            progs.append(p)
    meta = []
    ml = ["module BigZ = Z", "open Wp_vc_core_rocq", "", "let progs = ["]
    for i, p in enumerate(progs):
        name = f"prog_{i:02d}"
        (out / f"{name}.c").write_text(c_file(p), encoding="utf-8", newline="\n")
        ml.append(f'  ("{name}", {ml_fdecl(p)});')
        meta.append({"name": name, "ensures": p["acsl"], "statements": len(p["stmts"])})
    ml.append("]")
    (out / "partc_corpus.ml").write_text("\n".join(ml) + "\n", encoding="utf-8", newline="\n")
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {len(progs)} programs (seed {args.seed})")


if __name__ == "__main__":
    main()
