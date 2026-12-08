#!/usr/bin/env python3
"""Seeded C99 program generator for Part C & Part D of SpecializedPlugins_core (Stage 46).

Generates 36 deterministic UB-free C99 programs (seed=42) across 6 families
exercising -aorai-automata (with paired .ya automata), -instantiate, -inout,
-volatile, -loop, -cg, -nonterm, and -semantic-const-folding (-scf), plus a
matching OCaml corpus module (partc_corpus.ml) so the extracted Rocq model
(Specialized_plugins_core_rocq) is cross-checked against live Frama-C and
4-way compiled C99 binaries (gcc/clang x -O0/-O2 + ASan/UBSan).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import random

FAMILIES = (
    "aorai_seq",
    "instantiate_mem",
    "inout_loop",
    "scf_const",
    "callgraph_chain",
    "volatile_loop",
)


def gen_program(idx: int, rng: random.Random) -> dict[str, object]:
    """Generate one UB-free C99 program, its .ya automaton, and model metadata."""
    family = FAMILIES[idx % len(FAMILIES)]
    a_init = rng.randint(1, 10)
    b_init = rng.randint(1, 10)
    c_init = rng.randint(1, 9)
    g_init = rng.randint(1, 7)
    k_mul = rng.randint(1, 4)
    n_iters = rng.randint(2, 6)

    c_lines: list[str] = []
    if family == "instantiate_mem":
        c_lines.append("#include <string.h>")

    c_lines += [
        f"int g_in = {g_init};",
        "int g_out = 0;",
    ]
    if family == "volatile_loop":
        c_lines.append("volatile int v_reg = 3;")

    c_lines += [
        "",
        "int leaf(int u) {",
        f"  return u * {k_mul} + 1;",
        "}",
    ]

    extra_calls = 0
    has_dead_fn = False
    if family == "aorai_seq":
        c_lines += [
            "",
            "int step1(int x) {",
            "  return x + 2;",
            "}",
        ]
        extra_calls = 1
    elif family == "callgraph_chain":
        c_lines += [
            "",
            "int mid(int x) {",
            "  return leaf(x) + 3;",
            "}",
            "",
            "int uncalled_dead(int z) {",
            "  return z * 7 + 11;",
            "}",
        ]
        extra_calls = 1
        has_dead_fn = True

    c_lines += [
        "",
        "int compute(int a, int b, int c) {",
        "  int acc = 0;",
    ]

    acc = 0
    if family == "aorai_seq":
        c_lines += [
            "  int s1 = step1(a);",
            "  acc = leaf(s1) + b + g_in;",
        ]
        acc = ((a_init + 2) * k_mul + 1) + b_init + g_init
    elif family == "instantiate_mem":
        c_lines += [
            "  int src[4] = { a, b, g_in, 0 };",
            "  int dst[4];",
            "  memset(dst, 0, sizeof(dst));",
            "  memcpy(dst, src, sizeof(dst));",
            "  acc = leaf(dst[0]) + dst[1] + dst[2] + dst[3];",
        ]
        acc = (a_init * k_mul + 1) + b_init + g_init
    elif family == "inout_loop":
        c_lines += [
            "  acc = leaf(a) + g_in;",
            "  if (a > b) {",
            "    acc = acc + b;",
            "  } else {",
            "    acc = acc + a;",
            "  }",
        ]
        acc = (a_init * k_mul + 1) + g_init + (b_init if a_init > b_init else a_init)
    elif family == "scf_const":
        c_lines += [
            f"  int k = ({k_mul} + 2) * 3 - 4;",
            "  acc = leaf(a) + b + g_in + k;",
        ]
        acc = (a_init * k_mul + 1) + b_init + g_init + ((k_mul + 2) * 3 - 4)
    elif family == "callgraph_chain":
        c_lines += [
            "  acc = mid(a) + b + g_in;",
        ]
        acc = ((a_init * k_mul + 1) + 3) + b_init + g_init
    elif family == "volatile_loop":
        c_lines += [
            "  int vr = v_reg;",
            "  acc = leaf(a) + b + g_in + vr;",
        ]
        acc = (a_init * k_mul + 1) + b_init + g_init + 3

    c_lines += [
        "  int i = 0;",
        f"  while (i < {n_iters}) {{",
        "    acc = acc + i;",
        "    i = i + 1;",
        "  }",
        "  g_out = acc;",
        "  (void)c;",
        "  return g_out;",
        "}",
        "",
        "int main(void) {",
        f"  return compute({a_init}, {b_init}, {c_init});",
        "}",
        "",
    ]
    for i in range(n_iters):
        acc += i

    if family == "aorai_seq":
        ya_src = (
            "%init: S0;\n"
            "%accept: S2;\n"
            "S0: { CALL(step1) } -> S1\n"
            "  | other -> S0;\n"
            "S1: { CALL(leaf) } -> S2\n"
            "  | other -> S1;\n"
            "S2: { 1 == 1 } -> S2;\n"
        )
    else:
        ya_src = (
            "%init: S0;\n"
            "%accept: S1;\n"
            "S0: { CALL(leaf) } -> S1\n"
            "  | other -> S0;\n"
            "S1: { 1 == 1 } -> S1;\n"
        )

    # Number of direct user-defined call edges in main/compute/helper graph
    # (main->compute, compute->leaf, plus optional extra_calls; instantiate_mem also calls memset/memcpy)
    user_edges = 2 + extra_calls
    if family == "instantiate_mem":
        user_edges += 2

    return {
        "name": f"prog_{idx:02d}",
        "family": family,
        "a": a_init,
        "b": b_init,
        "c": c_init,
        "g_in": g_init,
        "k_mul": k_mul,
        "n_iters": n_iters,
        "expected": acc,
        "user_edges": user_edges,
        "has_dead_fn": has_dead_fn,
        "has_volatile": family == "volatile_loop",
        "c_src": "\n".join(c_lines),
        "ya_src": ya_src,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out_dir", type=pathlib.Path)
    ap.add_argument("--count", type=int, default=36)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    meta: list[dict[str, object]] = []
    ml_entries: list[str] = []

    for i in range(args.count):
        p = gen_program(i, rng)
        name = str(p["name"])
        (args.out_dir / f"{name}.c").write_text(str(p["c_src"]), encoding="utf-8", newline="\n")
        (args.out_dir / f"{name}.ya").write_text(str(p["ya_src"]), encoding="utf-8", newline="\n")
        meta.append({
            "name": name,
            "family": p["family"],
            "a": p["a"],
            "b": p["b"],
            "c": p["c"],
            "g_in": p["g_in"],
            "k_mul": p["k_mul"],
            "n_iters": p["n_iters"],
            "expected": p["expected"],
            "user_edges": p["user_edges"],
            "has_dead_fn": p["has_dead_fn"],
            "has_volatile": p["has_volatile"],
        })
        has_dead = "true" if p["has_dead_fn"] else "false"
        has_vol = "true" if p["has_volatile"] else "false"
        ml_entries.append(
            f'  ("{name}", "{p["family"]}", {p["a"]}, {p["b"]}, {p["c"]}, '
            f'{p["g_in"]}, {p["n_iters"]}, {p["expected"]}, {p["user_edges"]}, '
            f'{has_dead}, {has_vol})'
        )

    (args.out_dir / "meta.json").write_text(
        json.dumps({"seed": args.seed, "count": args.count, "programs": meta}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    ml_code = (
        "(* Auto-generated seeded corpus metadata for Part C model verification. *)\n"
        "let corpus : (string * string * int * int * int * int * int * int * int * bool * bool) list = [\n"
        + ";\n".join(ml_entries)
        + "\n]\n"
    )
    (args.out_dir / "partc_corpus.ml").write_text(ml_code, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
