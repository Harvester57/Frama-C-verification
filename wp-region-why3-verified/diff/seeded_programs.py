"""Part C generator: seeded straight-line pointer programs for WpRegionWhy3_core.

Every program declares, as locals of main, int variables x*, int* variables p*,
struct S { int *f; } variables s*, one uintptr_t variable u0 and int** variables
q*. A prelude makes every pointer valid (non-null, pointing to a variable of the
right type); the random body keeps that invariant, so the C program is UB-free.
Statements: address-of, pointer copy, deref load and store (through int* and
int**), struct copy, uintptr_t round trip, integer assignment.

Outputs, in OUT_DIR:
  prog_NNN.c         the C program; built without __FRAMAC__ it prints
                     'TGT <pointer> <target variable>' for every pointer, then DONE
  partc_meta.json    pointers, compared pairs and construct counts per program
  partc_corpus.ml    the same programs as stmt lists of the extracted model
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

NX, NP, NS, NU, NQ = 3, 2, 2, 1, 1


class Prog:
    def __init__(self) -> None:
        self.cells: list[str] = []
        for prefix, n, suffix in (("x", NX, ""), ("p", NP, ""), ("s", NS, ".f"), ("u", NU, ""), ("q", NQ, "")):
            self.cells += [f"{prefix}{i}{suffix}" for i in range(n)]
        self.idx = {c: i for i, c in enumerate(self.cells)}
        self.c_lines: list[str] = []
        self.ml: list[str] = []
        self.constructs = {"struct_copy": 0, "round_trip": 0, "deref_load": 0, "deref_store": 0}

    def emit(self, c: str, ml: str) -> None:
        self.c_lines.append(f"  {c}")
        self.ml.append(ml)

    def c(self, name: str) -> int:
        return self.idx[name]


XS = [f"x{i}" for i in range(NX)]
PS = [f"p{i}" for i in range(NP)]
SS = [f"s{i}" for i in range(NS)]
US = [f"u{i}" for i in range(NU)]
QS = [f"q{i}" for i in range(NQ)]
INTPTRS = PS + [f"{s}.f" for s in SS]


def gen_stmt(pr: Prog, rnd: random.Random) -> None:
    k = rnd.randrange(13)
    if k == 0:
        d, x = rnd.choice(INTPTRS), rnd.choice(XS)
        pr.emit(f"{d} = &{x};", f"SAssign ({pr.c(d)}, EAddr {pr.c(x)})")
    elif k in (1, 2):
        d, s = rnd.choice(INTPTRS), rnd.choice(INTPTRS)
        pr.emit(f"{d} = {s};", f"SAssign ({pr.c(d)}, ERead {pr.c(s)})")
    elif k == 3:
        x, p = rnd.choice(XS), rnd.choice(INTPTRS)
        pr.constructs["deref_load"] += 1
        pr.emit(f"{x} = *{p};", f"SAssign ({pr.c(x)}, EDeref {pr.c(p)})")
    elif k == 4:
        p, v = rnd.choice(INTPTRS), rnd.randrange(100)
        pr.constructs["deref_store"] += 1
        pr.emit(f"*{p} = {v};", f"SStore ({pr.c(p)}, EInt (BigZ.of_int {v}))")
    elif k == 5:
        d, q = rnd.choice(PS), rnd.choice(QS)
        pr.constructs["deref_load"] += 1
        pr.emit(f"{d} = *{q};", f"SAssign ({pr.c(d)}, EDeref {pr.c(q)})")
    elif k == 6:
        q = rnd.choice(QS)
        pr.constructs["deref_store"] += 1
        if rnd.randrange(2):
            x = rnd.choice(XS)
            pr.emit(f"*{q} = &{x};", f"SStore ({pr.c(q)}, EAddr {pr.c(x)})")
        else:
            s = rnd.choice(INTPTRS)
            pr.emit(f"*{q} = {s};", f"SStore ({pr.c(q)}, ERead {pr.c(s)})")
    elif k in (7, 8):
        a, b = rnd.sample(SS, 2)
        pr.constructs["struct_copy"] += 1
        pr.emit(f"{a} = {b};", f"SCopy ([{pr.c(a + '.f')}], [{pr.c(b + '.f')}])")
    elif k == 9:
        u = rnd.choice(US)
        pr.constructs["round_trip"] += 1
        if rnd.randrange(2):
            x = rnd.choice(XS)
            pr.emit(f"{u} = (uintptr_t)&{x};", f"SAssign ({pr.c(u)}, ERoundTrip (EAddr {pr.c(x)}))")
        else:
            s = rnd.choice(INTPTRS)
            pr.emit(f"{u} = (uintptr_t){s};", f"SAssign ({pr.c(u)}, ERoundTrip (ERead {pr.c(s)}))")
    elif k == 10:
        d, u = rnd.choice(INTPTRS), rnd.choice(US)
        pr.constructs["round_trip"] += 1
        pr.emit(f"{d} = (int *){u};", f"SAssign ({pr.c(d)}, ERoundTrip (ERead {pr.c(u)}))")
    elif k == 11:
        q, p = rnd.choice(QS), rnd.choice(PS)
        pr.emit(f"{q} = &{p};", f"SAssign ({pr.c(q)}, EAddr {pr.c(p)})")
    else:
        x, v = rnd.choice(XS), rnd.randrange(100)
        pr.emit(f"{x} = {v};", f"SAssign ({pr.c(x)}, EInt (BigZ.of_int {v}))")


def target_expr(ptr: str, cands: list[str], cast: str = "") -> str:
    expr = '"other"'
    for t in reversed(cands):
        expr = f'{cast}{ptr} == &{t} ? "{t}" : {expr}'
    return expr


def make_program(name: str, rnd: random.Random, length: int) -> tuple[str, dict[str, Any], str]:
    pr = Prog()
    for i, x in enumerate(XS):
        pr.emit(f"{x} = {i};", f"SAssign ({pr.c(x)}, EInt (BigZ.of_int {i}))")
    for i, p in enumerate(INTPTRS):
        x = XS[i % NX]
        pr.emit(f"{p} = &{x};", f"SAssign ({pr.c(p)}, EAddr {pr.c(x)})")
    for u in US:
        pr.emit(f"{u} = (uintptr_t)&{XS[0]};", f"SAssign ({pr.c(u)}, ERoundTrip (EAddr {pr.c(XS[0])}))")
    for i, q in enumerate(QS):
        p = PS[i % NP]
        pr.emit(f"{q} = &{p};", f"SAssign ({pr.c(q)}, EAddr {pr.c(p)})")
    prelude = len(pr.ml)
    for _ in range(rnd.randint(3, length)):
        gen_stmt(pr, rnd)
    ptrs_int = INTPTRS + US
    pairs = [[a, b] for i, a in enumerate(ptrs_int) for b in ptrs_int[i + 1 :]]
    pairs += [[a, b] for i, a in enumerate(QS) for b in QS[i + 1 :]]
    prints = []
    for p in INTPTRS:
        prints.append(f'  printf("TGT {p} %s\\n", {target_expr(p, XS)});')
    for u in US:
        prints.append(f'  printf("TGT {u} %s\\n", {target_expr(u, XS, "(int *)")});')
    for q in QS:
        prints.append(f'  printf("TGT {q} %s\\n", {target_expr(q, PS)});')
    src = "\n".join(
        [
            f"/* {name}: seeded pointer program (Part C of the WpRegionWhy3_core suite). */",
            "#include <stdint.h>",
            "#ifndef __FRAMAC__",
            "#include <stdio.h>",
            "#endif",
            "struct S {",
            "  int *f;",
            "};",
            "int main(void) {",
            "  int " + ", ".join(XS) + ";",
            "  int " + ", ".join("*" + p for p in PS) + ";",
            "  struct S " + ", ".join(SS) + ";",
            "  uintptr_t " + ", ".join(US) + ";",
            "  int " + ", ".join("**" + q for q in QS) + ";",
            *pr.c_lines[:prelude],
            "  /* random body */",
            *pr.c_lines[prelude:],
            "#ifndef __FRAMAC__",
            *prints,
            '  printf("DONE\\n");',
            "#endif",
            "  return 0;",
            "}",
            "",
        ]
    )
    meta = {
        "name": name,
        "pointers": INTPTRS + US + QS,
        "pairs": pairs,
        "constructs": pr.constructs,
        "statements": len(pr.ml),
    }
    names = "; ".join(f'"{c}"' for c in pr.cells)
    pair_idx = "; ".join(f"({pr.c(a)}, {pr.c(b)})" for a, b in pairs)
    ml = f'  ("{name}", {len(pr.cells)}, [| {names} |],\n   [ ' + ";\n     ".join(pr.ml) + f" ],\n   [ {pair_idx} ])"
    return src, meta, ml


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--length", type=int, default=8)
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rnd = random.Random(a.seed)
    metas = []
    mls = []
    for i in range(a.count):
        name = f"prog_{i:03d}"
        src, meta, ml = make_program(name, rnd, a.length)
        (out / f"{name}.c").write_text(src, encoding="utf-8", newline="\n")
        metas.append(meta)
        mls.append(ml)
    (out / "partc_meta.json").write_text(json.dumps(metas, indent=1) + "\n", encoding="utf-8", newline="\n")
    corpus = (
        "(* Generated by seeded_programs.py: Part C corpus for the extracted model. *)\n"
        "module BigZ = Z\n"
        "open Wp_region_why3_core_rocq\n\n"
        "let programs : (string * int * string array * stmt list * (int * int) list) list = [\n"
        + ";\n".join(mls)
        + "\n]\n"
    )
    (out / "partc_corpus.ml").write_text(corpus, encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {a.count} programs (seed {a.seed}) in {out}")


if __name__ == "__main__":
    main()
