#!/usr/bin/env python3
"""Deterministic seeded C99 snippet generator for Part C of apron-glue-verified."""

from __future__ import annotations

import os
import pathlib
import random
import sys


def generate(seed: int, count: int) -> str:
    rng = random.Random(seed)
    lines: list[str] = [
        "/* Generated seeded C99 snippets for ApronGlue_core Part C. */",
        "#include <stdio.h>",
        "#include <stdint.h>",
        "#include <stdbool.h>",
        "",
        "static int s_rec_count = 0;",
        "static void srec(int sid, long long v) {",
        "#ifndef FRAMA_C_ORACLE",
        '  printf("S %d %lld\\n", sid, v);',
        "#else",
        "  (void)sid; (void)v;",
        "#endif",
        "  s_rec_count++;",
        "}",
        "",
        "static unsigned int s_helper_u32(unsigned int p) { return p; }",
        "static long long s_helper_s64(long long p) { return p; }",
        "",
    ]
    calls: list[str] = []
    for i in range(count):
        kind = i % 5
        if kind == 0:
            # Unsigned wraparound + widening cast
            delta = rng.randint(1, 20)
            a_val = 4294967296 - delta
            k = rng.randint(1, 30)
            lines.append(f"static void snip_{i}(void) {{")
            lines.append(f"  unsigned int a = {a_val}u;")
            lines.append(f"  unsigned long long y = (unsigned long long)(a + {k}u);")
            lines.append(f"  srec({i}, (long long)y);")
            lines.append("}")
        elif kind == 1:
            # Unsigned unary negation + widening cast + call
            u_val = rng.randint(1, 500)
            lines.append(f"static void snip_{i}(void) {{")
            lines.append(f"  unsigned int u = {u_val}u;")
            lines.append("  long long w = (long long)(-u);")
            lines.append("  unsigned int c = s_helper_u32(-u);")
            lines.append(f"  srec({i}, w - (long long)c);")
            lines.append("}")
        elif kind == 2:
            # C99 div/mod truncation toward zero
            a_val = rng.randint(-200, 200)
            b_val = rng.choice([-7, -5, -3, -2, 2, 3, 5, 7])
            lines.append(f"static void snip_{i}(void) {{")
            lines.append(f"  int a = {a_val};")
            lines.append(f"  int b = {b_val};")
            lines.append("  int q = a / b;")
            lines.append("  int r = a % b;")
            lines.append(f"  srec({i}, (long long)(q * b + r));")
            lines.append("}")
        elif kind == 3:
            # Narrowing cast + _Bool normalization + guard
            x_val = rng.randint(-300, 600)
            thresh = rng.randint(0, 255)
            lines.append(f"static void snip_{i}(void) {{")
            lines.append(f"  int x = {x_val};")
            lines.append("  unsigned char uc = (unsigned char)x;")
            lines.append("  _Bool nz = (_Bool)uc;")
            lines.append(f"  long long res = (uc >= {thresh}u) ? (long long)uc : (long long)nz;")
            lines.append(f"  srec({i}, s_helper_s64(res));")
            lines.append("}")
        else:
            # Self-referential update + nested scope + conditional
            init = rng.randint(-50, 50)
            step = rng.randint(1, 10)
            bound = rng.randint(2, 6)
            lines.append(f"static void snip_{i}(void) {{")
            lines.append(f"  int acc = {init};")
            lines.append(f"  for (int k = 0; k < {bound}; k++) {{")
            lines.append(f"    int loc = k * {step};")
            lines.append("    acc = acc + loc;")
            lines.append("  }")
            lines.append(f"  srec({i}, (long long)acc);")
            lines.append("}")
        calls.append(f"  snip_{i}();")

    lines.append("int main(void) {")
    lines.extend(calls)
    lines.append("#ifndef FRAMA_C_ORACLE")
    lines.append('  printf("TOTAL %d\\n", s_rec_count);')
    lines.append("#endif")
    lines.append("  return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n"


def main() -> int:
    seed = int(os.environ.get("DIFF_SEED", "42"))
    count = int(os.environ.get("DIFF_SNIPPETS", "40"))
    out_c = pathlib.Path(sys.argv[1])
    out_cnt = pathlib.Path(sys.argv[2])
    out_c.write_text(generate(seed, count), encoding="utf-8", newline="\n")
    out_cnt.write_text(f"{count}\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
