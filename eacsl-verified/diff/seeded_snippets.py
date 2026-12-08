#!/usr/bin/env python3
"""Seeded UB-free C99 + ACSL programs for Part C of run_diff.sh.

Every program declares six int variables x0..x5 with known values and an
int array arr[8] whose first K cells are initialized (pointer p0 == arr),
then states many non-blocking ``/*@ check P; */`` annotations, roughly half
true and half false.  For every check this module computes:
  - the exact ACSL truth (Python big integers, C99/ACSL truncated division);
  - the same predicate as an Eacsl_core_rocq OCaml value, so that Part E can
    evaluate it with the extracted ``api_eval_pred`` (three-way agreement).

The generator never produces the shapes of the nine confirmed live defects
(float literals, empty \\initialized ranges, conditional terms over
dereferences, GMP-sized range bounds, long long quantifier binders, (real)
casts, bit-fields, MIN % -1, and the UBSan runtime build) nor constructs that
E-ACSL reports as not yet supported (\\abs, \\min, \\max, extended
quantifiers, long long requiring GMP); every check is defined (no division
by zero, no negative shift count).
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import List, Optional, Tuple

ARR_LEN = 8
ARR_BASE = 4096  # abstract base address used by the OCaml model
INT_MIN = -(2**31)
INT_MAX = 2**31 - 1

# Expression / predicate trees: tuples tagged by their first element.
Expr = Tuple
Pred = Tuple


class Undefined(Exception):
    """Raised when a generated subterm has no ACSL value."""


def tquot(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def trem(a: int, b: int) -> int:
    return a - b * tquot(a, b)


@dataclass
class Env:
    xs: List[int]
    init_k: int
    bound: List[int] = field(default_factory=list)


def eval_e(e: Expr, env: Env) -> int:
    tag = e[0]
    if tag == "int":
        return e[1]
    if tag == "var":
        return env.xs[e[1]]
    if tag == "bnd":
        return env.bound[e[1]]
    if tag == "neg":
        return -eval_e(e[1], env)
    if tag == "bin":
        op, a, b = e[1], eval_e(e[2], env), eval_e(e[3], env)
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        if op in ("/", "%"):
            if b == 0:
                raise Undefined()
            return tquot(a, b) if op == "/" else trem(a, b)
        if op == "<<":
            if b < 0:
                raise Undefined()
            return a * (2**b)
        if op == ">>":
            if b < 0:
                raise Undefined()
            return a >> b
        if op == "&":
            return a & b
        if op == "|":
            return a | b
        if op == "^":
            return a ^ b
        raise ValueError(op)
    if tag == "if":
        return eval_e(e[2], env) if eval_p(e[1], env) else eval_e(e[3], env)
    if tag == "let":
        v = eval_e(e[1], env)
        env.bound.insert(0, v)
        try:
            return eval_e(e[2], env)
        finally:
            env.bound.pop(0)
    if tag == "arr":
        i = eval_e(e[1], env)
        if not (0 <= i < env.init_k):
            raise Undefined()
        return i * 3 - 5
    raise ValueError(tag)


def eval_p(p: Pred, env: Env) -> bool:
    tag = p[0]
    if tag == "rel":
        a, b = eval_e(p[2], env), eval_e(p[3], env)
        return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "==": a == b, "!=": a != b}[p[1]]
    if tag == "not":
        return not eval_p(p[1], env)
    if tag == "and":
        return eval_p(p[1], env) and eval_p(p[2], env)
    if tag == "or":
        return eval_p(p[1], env) or eval_p(p[2], env)
    if tag == "impl":
        return (not eval_p(p[1], env)) or eval_p(p[2], env)
    if tag in ("forall", "exists"):
        lo, hi = eval_e(p[1], env), eval_e(p[2], env)
        res = tag == "forall"
        for i in range(lo, hi + 1):
            env.bound.insert(0, i)
            try:
                v = eval_p(p[3], env)
            finally:
                env.bound.pop(0)
            if tag == "forall" and not v:
                return False
            if tag == "exists" and v:
                return True
        return res
    if tag in ("valid", "init"):
        lo, hi = eval_e(p[1], env), eval_e(p[2], env)
        if hi < lo:
            return True
        inside = 0 <= lo and hi < ARR_LEN
        if tag == "valid":
            return inside
        return inside and hi < env.init_k
    raise ValueError(tag)


# ---------------------------------------------------------------------------
# Rendering: ACSL text and OCaml values of the extracted syntax
# ---------------------------------------------------------------------------

def acsl_e(e: Expr, names: List[str]) -> str:
    tag = e[0]
    if tag == "int":
        return str(e[1]) if e[1] >= 0 else f"({e[1]})"
    if tag == "var":
        return f"x{e[1]}"
    if tag == "bnd":
        return names[e[1]]
    if tag == "neg":
        return f"(-{acsl_e(e[1], names)})"
    if tag == "bin":
        return f"({acsl_e(e[2], names)} {e[1]} {acsl_e(e[3], names)})"
    if tag == "if":
        return f"({acsl_p(e[1], names)} ? {acsl_e(e[2], names)} : {acsl_e(e[3], names)})"
    if tag == "let":
        n = f"l{len(names)}"
        return f"(\\let {n} = {acsl_e(e[1], names)}; {acsl_e(e[2], [n] + names)})"
    if tag == "arr":
        return f"arr[{acsl_e(e[1], names)}]"
    raise ValueError(tag)


def acsl_p(p: Pred, names: List[str]) -> str:
    tag = p[0]
    if tag == "rel":
        return f"{acsl_e(p[2], names)} {p[1]} {acsl_e(p[3], names)}"
    if tag == "not":
        return f"!({acsl_p(p[1], names)})"
    if tag in ("and", "or", "impl"):
        op = {"and": "&&", "or": "||", "impl": "==>"}[tag]
        return f"({acsl_p(p[1], names)} {op} {acsl_p(p[2], names)})"
    if tag in ("forall", "exists"):
        n = f"i{len(names)}"
        q = "\\forall" if tag == "forall" else "\\exists"
        conn = "==>" if tag == "forall" else "&&"
        return (f"({q} integer {n}; {acsl_e(p[1], names)} <= {n} <= {acsl_e(p[2], names)} "
                f"{conn} {acsl_p(p[3], [n] + names)})")
    if tag in ("valid", "init"):
        f = "\\valid" if tag == "valid" else "\\initialized"
        return f"{f}(p0 + ({acsl_e(p[1], names)} .. {acsl_e(p[2], names)}))"
    raise ValueError(tag)


OC_BIN = {"+": "OAdd", "-": "OSub", "*": "OMul", "/": "ODiv", "%": "OMod", "<<": "OShl", ">>": "OShr",
          "&": "OAnd", "|": "OOr", "^": "OXor"}
OC_REL = {"<": "RLt", "<=": "RLe", ">": "RGt", ">=": "RGe", "==": "REq", "!=": "RNe"}


def zlit(n: int) -> str:
    return f'(Z.of_string "{n}")'


def oc_e(e: Expr) -> str:
    tag = e[0]
    if tag == "int":
        return f"TInt {zlit(e[1])}"
    if tag == "var":
        return f"TVar {e[1]}"
    if tag == "bnd":
        return f"TBound {e[1]}"
    if tag == "neg":
        return f"TNeg ({oc_e(e[1])})"
    if tag == "bin":
        return f"TBin ({OC_BIN[e[1]]}, {oc_e(e[2])}, {oc_e(e[3])})"
    if tag == "if":
        return f"TIf ({oc_p(e[1])}, {oc_e(e[2])}, {oc_e(e[3])})"
    if tag == "let":
        return f"TLet ({oc_e(e[1])}, {oc_e(e[2])})"
    if tag == "arr":
        # arr[i] == *(p0 + i): modeled through the dereference of pointer
        # variable i + 1 bound by the harness (see diff_probe_extracted.ml).
        raise ValueError("arr is rendered by the harness")
    raise ValueError(tag)


def oc_p(p: Pred) -> str:
    tag = p[0]
    if tag == "rel":
        return f"PRel ({OC_REL[p[1]]}, {oc_e(p[2])}, {oc_e(p[3])})"
    if tag == "not":
        return f"PNot ({oc_p(p[1])})"
    if tag in ("and", "or", "impl"):
        c = {"and": "PAnd", "or": "POr", "impl": "PImpl"}[tag]
        return f"{c} ({oc_p(p[1])}, {oc_p(p[2])})"
    if tag in ("forall", "exists"):
        c = "PForall" if tag == "forall" else "PExists"
        return f"{c} ({oc_e(p[1])}, {oc_e(p[2])}, {oc_p(p[3])})"
    if tag in ("valid", "init"):
        c = "PValid" if tag == "valid" else "PInitialized"
        return f"{c} (0, Z.of_int 4, {oc_e(p[1])}, {oc_e(p[2])})"
    raise ValueError(tag)


def let_in_if(t: Tuple, inside: bool = False) -> bool:
    """A \\let inside a branch of a conditional term (#184, miscompiled)."""
    if not isinstance(t, tuple) or not t:
        return False
    if t[0] == "let" and inside:
        return True
    if t[0] == "if":
        return let_in_if(t[1], inside) or let_in_if(t[2], True) or let_in_if(t[3], True)
    return any(let_in_if(x, inside) for x in t[1:] if isinstance(x, tuple))


def has_arr(t: Tuple) -> bool:
    if not isinstance(t, tuple):
        return False
    if t and t[0] == "arr":
        return True
    return any(has_arr(x) for x in t[1:] if isinstance(x, tuple))


# ---------------------------------------------------------------------------
# Random generation
# ---------------------------------------------------------------------------

VALUES = [0, 1, -1, 2, -2, 3, 5, -7, 10, 13, -100, 255, 1000, -4096, 65535, 65536, 1 << 20,
          -(1 << 20), 1 << 30, -(1 << 30), INT_MAX, INT_MAX - 1, -INT_MAX]


class Gen:
    def __init__(self, rng: random.Random):
        self.rng = rng

    def expr(self, depth: int, nbound: int) -> Expr:
        r = self.rng
        if depth <= 0 or r.random() < 0.3:
            k = r.random()
            if nbound and k < 0.25:
                return ("bnd", r.randrange(nbound))
            if k < 0.65:
                return ("var", r.randrange(6))
            return ("int", r.choice([0, 1, 2, 3, 7, -5, 31, 100, -64, 1 << 16]))
        k = r.random()
        if k < 0.6:
            op = r.choice(["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"])
            a = self.expr(depth - 1, nbound)
            if op in ("<<", ">>"):
                b: Expr = ("int", r.randrange(0, 34))
            else:
                b = self.expr(depth - 1, nbound)
            return ("bin", op, a, b)
        if k < 0.7:
            return ("neg", self.expr(depth - 1, nbound))
        if k < 0.82:
            return ("if", self.rel(depth - 1, nbound), self.expr(depth - 1, nbound), self.expr(depth - 1, nbound))
        return ("let", self.expr(depth - 1, nbound), self.expr(depth - 1, nbound + 1))

    def rel(self, depth: int, nbound: int) -> Pred:
        r = self.rng
        return ("rel", r.choice(["<", "<=", ">", ">=", "==", "!="]), self.expr(depth, nbound), self.expr(depth, nbound))

    def pred(self, depth: int, nbound: int = 0) -> Pred:
        r = self.rng
        k = r.random()
        if depth <= 0 or k < 0.35:
            return self.rel(2, nbound)
        if k < 0.45:
            return ("not", self.pred(depth - 1, nbound))
        if k < 0.65:
            return (r.choice(["and", "or", "impl"]), self.pred(depth - 1, nbound), self.pred(depth - 1, nbound))
        if k < 0.82:
            lo = r.randrange(-3, 4)
            hi = lo + r.randrange(-1, 6)
            kind = r.choice(["forall", "exists"])
            body = self.pred(depth - 1, nbound + 1)
            if kind == "exists" and body[0] == "and":
                # #191: a conjunction after the bounds of \exists loses conjuncts
                body = ("not", ("not", body))
            return (kind, ("int", lo), ("int", hi), body)
        kind = r.choice(["valid", "init"])
        if kind == "valid":
            lo = r.randrange(-2, ARR_LEN)
        else:
            # in-block, non-empty ranges: #183 (empty ranges) is excluded, and
            # the runtime answers \initialized by address, so a range that
            # starts outside arr would observe a neighbouring stack object
            lo = r.randrange(0, ARR_LEN)
        hi = lo + r.randrange(0, 4)
        return (kind, ("int", lo), ("int", hi))


@dataclass
class Check:
    line: int
    acsl: str
    truth: bool
    ocaml: str


@dataclass
class Program:
    name: str
    source: str
    xs: List[int]
    init_k: int
    checks: List[Check]


def defined_truth(p: Pred, env: Env) -> Optional[bool]:
    try:
        return eval_p(p, env)
    except (Undefined, OverflowError, MemoryError):
        return None


def too_big(p: Pred) -> bool:
    """Reject shift amounts producing astronomically large constants."""
    s = repr(p)
    return len(s) > 900


def generate_programs(seed: int, count: int, checks_per_program: int) -> List[Program]:
    rng = random.Random(seed)
    gen = Gen(rng)
    progs: List[Program] = []
    for n in range(count):
        xs = [rng.choice(VALUES) for _ in range(6)]
        init_k = rng.randrange(1, ARR_LEN + 1)
        env = Env(xs, init_k)
        want_true = True
        preds: List[Tuple[Pred, bool]] = []
        attempts = 0
        while len(preds) < checks_per_program and attempts < 4000:
            attempts += 1
            p = gen.pred(3)
            if too_big(p) or has_arr(p) or let_in_if(p):
                continue
            t = defined_truth(p, env)
            if t is None or t != want_true:
                continue
            preds.append((p, t))
            want_true = not want_true
        header = [
            "#include <stddef.h>",
            "int main(void) {",
            "  " + " ".join(f"int x{i} = {v if v >= 0 else f'({v})'};" for i, v in enumerate(xs)),
            f"  int arr[{ARR_LEN}];",
            f"  for (int k = 0; k < {init_k}; k++) arr[k] = k * 3 - 5;",
            "  int *p0 = arr;",
        ]
        lines = list(header)
        checks: List[Check] = []
        for p, t in preds:
            lines.append(f"  /*@ check {acsl_p(p, [])}; */")
            checks.append(Check(len(lines), acsl_p(p, []), t, oc_p(p)))
        lines.append("  (void)p0; (void)arr[0];")
        lines.append("  " + " ".join(f"(void)x{i};" for i in range(6)))
        lines.append("  return 0;")
        lines.append("}")
        progs.append(Program(f"seed_{seed}_{n:03d}", "\n".join(lines) + "\n", xs, init_k, checks))
    return progs


def ocaml_cases(progs: List[Program]) -> str:
    """OCaml module listing (program, line, xs, init_k, truth, pred)."""
    out = ["(* Generated by seeded_snippets.py: Part C cases for the extracted model. *)",
           "module BigZ = Z", "open Eacsl_core_rocq", "module Z = BigZ", "", "let cases = ["]
    for pr in progs:
        xs = "; ".join(zlit(v) for v in pr.xs)
        for c in pr.checks:
            out.append(f'  ("{pr.name}", {c.line}, [{xs}], {pr.init_k}, {"true" if c.truth else "false"}, {c.ocaml});')
    out.append("]")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    import sys

    ps = generate_programs(int(sys.argv[1]) if len(sys.argv) > 1 else 42, 2, 6)
    for pr in ps:
        print(pr.source)
