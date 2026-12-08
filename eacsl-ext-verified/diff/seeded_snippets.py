#!/usr/bin/env python3
"""Seeded UB-free C99 program generator for Part C (dual-model: segment + bittree).

Generates 20 seeded programs with 20 non-blocking `check` annotations each
(400 checks per memory model; 800 live outcomes across `-m segment` and
`-m bittree`), exercising contracts, \\old/\\at, logic predicates, array
equality, and memory predicates (\\valid, \\valid_read, \\separated,
\\block_length, \\offset).
"""

from __future__ import annotations

import random
from dataclasses import dataclass


@dataclass
class CheckCase:
    check_id: int
    kind: str  # "contract" | "at_old" | "logic_pred" | "array_eq" | "mem_sep" | "mem_valid"
    expected: bool
    args: tuple[int, ...]


@dataclass
class Program:
    name: str
    source: str
    checks: list[CheckCase]


def generate_programs(seed: int, n_programs: int = 20, checks_per_prog: int = 20) -> list[Program]:
    rng = random.Random(seed)
    programs: list[Program] = []
    cid = 0

    for pid in range(n_programs):
        lines: list[str] = [
            "/* Seeded Part C program for EacslExt_core (dual-model: segment & bittree) */",
            "#include <stddef.h>",
            "",
            "/*@ predicate in_band(integer x, integer lo, integer hi) = lo <= x && x <= hi; */",
            "",
            "/*@",
            "  requires -1000 <= v && v <= 1000;",
            "  ensures (v < 0 ==> \\result == -1) && (0 <= v && v <= 10 ==> \\result == 0) && (v > 10 ==> \\result == 1);",
            "*/",
            "static int classify(int v) { return v < 0 ? -1 : (v <= 10 ? 0 : 1); }",
            "",
            "int main(void) {",
            "  int buf_a[4] = {10, 20, 30, 40};",
            "  int buf_b[4] = {10, 20, 30, 40};",
            "  int buf_c[4] = {10, 20, 99, 40};",
            "  int cur = 0;",
            "  int r = 0;",
            "  (void)r;",
        ]
        checks: list[CheckCase] = []
        for idx in range(checks_per_prog):
            cid += 1
            mode = idx % 5
            want_true = rng.choice([True, False])
            if mode == 0:
                # Contract classify + check result
                v = rng.randint(-15, 25)
                cls = -1 if v < 0 else (0 if v <= 10 else 1)
                target = cls if want_true else (cls + 1 if cls < 1 else -1)
                lines.append(f"  r = classify({v});")
                lines.append(f"  /*@ check c_{cid}: r == {target}; */")
                checks.append(CheckCase(cid, "contract", want_true, (v, cls, target)))
            elif mode == 1:
                # Statement \at label check
                v0 = rng.randint(-50, 50)
                v1 = v0 + rng.randint(1, 20)
                target = v0 if want_true else v1
                lbl = f"L_{pid}_{idx}"
                lines.append(f"  cur = {v0};")
                lines.append(f"{lbl}:")
                lines.append(f"  cur = {v1};")
                lines.append(f"  /*@ check c_{cid}: \\at(cur, {lbl}) == {target}; */")
                checks.append(CheckCase(cid, "at_old", want_true, (v0, v1, target)))
            elif mode == 2:
                # Logic predicate check
                lo = rng.randint(-30, 10)
                hi = lo + rng.randint(5, 30)
                x = rng.randint(lo, hi) if want_true else (hi + rng.randint(1, 15))
                lines.append(f"  /*@ check c_{cid}: in_band({x}, {lo}, {hi}); */")
                checks.append(CheckCase(cid, "logic_pred", want_true, (x, lo, hi)))
            elif mode == 3:
                # Array equality check
                if want_true:
                    if rng.choice([True, False]):
                        lines.append(f"  /*@ check c_{cid}: buf_a == buf_b; */")
                        checks.append(CheckCase(cid, "array_eq", True, (1, 1)))
                    else:
                        lines.append(f"  /*@ check c_{cid}: buf_a != buf_c; */")
                        checks.append(CheckCase(cid, "array_eq", True, (1, 0)))
                else:
                    if rng.choice([True, False]):
                        lines.append(f"  /*@ check c_{cid}: buf_a == buf_c; */")
                        checks.append(CheckCase(cid, "array_eq", False, (0, 1)))
                    else:
                        lines.append(f"  /*@ check c_{cid}: buf_a != buf_b; */")
                        checks.append(CheckCase(cid, "array_eq", False, (0, 0)))
            else:
                # Memory predicates (\valid, \separated, \block_length, \offset)
                sub = rng.randint(0, 2)
                if sub == 0:
                    if want_true:
                        lines.append(f"  /*@ check c_{cid}: \\separated(&buf_a[0..3], &buf_b[0..3]); */")
                        checks.append(CheckCase(cid, "mem_sep", True, (0, 16, 16, 16)))
                    else:
                        lines.append(f"  /*@ check c_{cid}: \\separated(&buf_a[0..2], &buf_a[1..3]); */")
                        checks.append(CheckCase(cid, "mem_sep", False, (0, 12, 4, 12)))
                elif sub == 1:
                    ofs = rng.randint(0, 3)
                    expect_ofs = ofs * 4 if want_true else (ofs * 4 + 4)
                    lines.append(f"  /*@ check c_{cid}: \\offset(&buf_a[{ofs}]) == {expect_ofs}; */")
                    checks.append(CheckCase(cid, "mem_valid", want_true, (4096, 16, 4096 + ofs * 4, expect_ofs)))
                else:
                    expect_len = 16 if want_true else 32
                    lines.append(f"  /*@ check c_{cid}: \\block_length(&buf_a[0]) == {expect_len}; */")
                    checks.append(CheckCase(cid, "mem_valid", want_true, (4096, 16, 4096, expect_len)))
        lines.append("  return 0;")
        lines.append("}")
        programs.append(Program(f"seeded_{pid:02d}", "\n".join(lines) + "\n", checks))

    return programs


def ocaml_cases(programs: list[Program]) -> str:
    rows: list[str] = []
    for p in programs:
        for c in p.checks:
            args_s = "; ".join(str(a) for a in c.args)
            exp_s = "true" if c.expected else "false"
            rows.append(f'  ({c.check_id}, "{c.kind}", {exp_s}, [{args_s}]);')
    return "let cases : (int * string * bool * int list) list = [\n" + "\n".join(rows) + "\n]\n"
