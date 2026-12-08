#!/usr/bin/env python3
"""Seeded C99 program generator for Part C of FromPdgSlicing_core (Stage 43).

Generates deterministic UB-free C99 programs (seed=42) exercising straight-line
arithmetic, conditionals, bounded loops, local arrays, globals, and helper calls,
plus a matching OCaml corpus module (partc_corpus.ml) so the extracted Rocq
models (api_from_stmt, api_slice_stmt, api_impact_outputs) are cross-checked
against live Frama-C (-deps, -pdg, -slice-return, -sparecode-analysis, -impact)
and 4-way compiled C99 binaries (gcc/clang x -O0/-O2 + UBSan).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import random


def gen_program(idx: int, rng: random.Random) -> dict:
    """Generate a single UB-free deterministic C99 program and its model IR."""
    a_init = rng.randint(1, 12)
    b_init = rng.randint(1, 12)
    c_init = rng.randint(1, 9)
    k1 = rng.randint(1, 5)
    k2 = rng.randint(1, 5)
    n_iters = rng.randint(2, 5)
    use_branch = (idx % 2 == 0)
    use_loop = (idx % 3 != 0)
    use_dead_global = (idx % 2 == 1)

    # Model variable ids: 1=a, 2=b, 3=c, 4=acc, 5=dead, 6=i, 7=out
    c_lines = [
        "#include <stdio.h>",
        "int g_live = 0;",
        "int g_dead = 0;",
        "",
        "int helper(int u, int v) {",
        f"  return u * {k1} + v;",
        "}",
        "",
        "int compute(int a, int b, int c) {",
        "  int acc = helper(a, b);",
        f"  int dead = c * {k2} + 3;",
        "  g_live = a + 1;",
        "  g_dead = dead + 1;",
    ]
    model_stmts = [
        # acc = a * k1 + b
        f"SAssign (z 4, EBinop (BAdd, EBinop (BMul, EVar (z 1), EConst (z {k1})), EVar (z 2)))",
        # dead = c * k2 + 3
        f"SAssign (z 5, EBinop (BAdd, EBinop (BMul, EVar (z 3), EConst (z {k2})), EConst (z 3)))",
    ]
    if use_branch:
        c_lines += [
            "  if (a > b) {",
            "    acc = acc + g_live;",
            "  } else {",
            "    acc = acc + b;",
            "  }",
        ]
        model_stmts.append(
            "SIf (EBinop (BLt, EVar (z 2), EVar (z 1)), "
            "SAssign (z 4, EBinop (BAdd, EVar (z 4), EBinop (BAdd, EVar (z 1), EConst (z 1)))), "
            "SAssign (z 4, EBinop (BAdd, EVar (z 4), EVar (z 2))))"
        )
    if use_loop:
        c_lines += [
            "  int i = 0;",
            f"  while (i < {n_iters}) {{",
            "    acc = acc + i;",
            "    dead = dead + i;",
            "    i = i + 1;",
            "  }",
        ]
        model_stmts.append("SAssign (z 6, EConst (z 0))")
        model_stmts.append(
            f"SWhile (EBinop (BLt, EVar (z 6), EConst (z {n_iters})), "
            "SSeq (SAssign (z 4, EBinop (BAdd, EVar (z 4), EVar (z 6))), "
            "SSeq (SAssign (z 5, EBinop (BAdd, EVar (z 5), EVar (z 6))), "
            "SAssign (z 6, EBinop (BAdd, EVar (z 6), EConst (z 1))))))"
        )
    if use_dead_global:
        c_lines += [
            "  g_dead = dead * 2;",
        ]
        model_stmts.append("SAssign (z 5, EBinop (BMul, EVar (z 5), EConst (z 2)))")

    c_lines += [
        "  int out = acc;",
        "  /*@ assert out == acc; */",
        "  return out;",
        "}",
        "",
        "int main(void) {",
        f"  int r = compute({a_init}, {b_init}, {c_init});",
        '  printf("RET=%d\\n", r);',
        "  return 0;",
        "}",
        "",
    ]
    model_stmts.append("SAssign (z 7, EVar (z 4))")

    # Build a separate entry-point file without stdio for Frama-C -slice-return/-sparecode
    # so -print -ocode emits self-contained C that links with a tiny harness!
    fc_lines = [
        "int g_live = 0;",
        "int g_dead = 0;",
        "",
        "int helper(int u, int v) {",
        f"  return u * {k1} + v;",
        "}",
        "",
        "int compute(int a, int b, int c) {",
        "  int acc = helper(a, b);",
        f"  int dead = c * {k2} + 3;",
        "  g_live = a + 1;",
        "  g_dead = dead + 1;",
    ]
    if use_branch:
        fc_lines += [
            "  if (a > b) {",
            "    acc = acc + g_live;",
            "  } else {",
            "    acc = acc + b;",
            "  }",
        ]
    if use_loop:
        fc_lines += [
            "  int i = 0;",
            f"  while (i < {n_iters}) {{",
            "    acc = acc + i;",
            "    dead = dead + i;",
            "    i = i + 1;",
            "  }",
        ]
    if use_dead_global:
        fc_lines += [
            "  g_dead = dead * 2;",
        ]
    fc_lines += [
        "  int out = acc;",
        "  /*@ assert out == acc; */",
        "  return out;",
        "}",
        "",
        "int main(void) {",
        f"  return compute({a_init}, {b_init}, {c_init});",
        "}",
        "",
    ]

    # Compute expected exact integer value in Python as sanity check
    acc = a_init * k1 + b_init
    if use_branch:
        acc += (a_init + 1) if a_init > b_init else b_init
    if use_loop:
        for i in range(n_iters):
            acc += i

    # Fold model_stmts into right-nested SSeq
    ir = model_stmts[-1]
    for st in reversed(model_stmts[:-1]):
        ir = f"SSeq ({st}, {ir})"

    return {
        "name": f"prog_{idx:02d}",
        "a": a_init,
        "b": b_init,
        "c": c_init,
        "expected": acc,
        "c_src": "\n".join(c_lines),
        "fc_src": "\n".join(fc_lines),
        "model_ir": ir,
        "live_inputs": [1, 2],
        "dead_inputs": [3],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out_dir", type=pathlib.Path)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    meta = []
    ml_entries = []

    for i in range(args.count):
        p = gen_program(i, rng)
        (args.out_dir / f"{p['name']}.c").write_text(p["fc_src"], encoding="utf-8", newline="\n")
        (args.out_dir / f"{p['name']}_io.c").write_text(p["c_src"], encoding="utf-8", newline="\n")
        meta.append({
            "name": p["name"],
            "a": p["a"],
            "b": p["b"],
            "c": p["c"],
            "expected": p["expected"],
            "live_inputs": p["live_inputs"],
            "dead_inputs": p["dead_inputs"],
        })
        ml_entries.append(
            f'  ("{p["name"]}", {p["a"]}, {p["b"]}, {p["c"]}, {p["expected"]}, ({p["model_ir"]}))'
        )

    (args.out_dir / "meta.json").write_text(
        json.dumps({"seed": args.seed, "count": args.count, "programs": meta}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    ml_code = (
        "module BigZ = Z\n"
        "open From_pdg_slicing_core_rocq\n"
        "let z = BigZ.of_int\n"
        "let corpus : (string * int * int * int * int * stmt) list = [\n"
        + ";\n".join(ml_entries)
        + "\n]\n"
    )
    (args.out_dir / "partc_corpus.ml").write_text(ml_code, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
