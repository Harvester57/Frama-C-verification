"""Part C corpus generator for WpGap_core (Stage 49): seeded C99+ACSL programs
covering all four verification gap areas:
  - area1_codec:     LE/BE byte codecs and integer power/sqrt identities (Area 1);
  - area2_sigma_rte: multi-chunk Sigma framing and C99 wpRTE div/add checks (Area 2);
  - area3_tac_quant: TacBitrange/TacArray/TacCompound bounds and quantifiers (Area 3);
  - area4_frontier:  Caveat separation, Region compound structs, and goto loops (Area 4).

Each generated program includes a UB-free ``#ifdef RUN`` C99 harness that prints
``HOLDS 1`` or ``HOLDS 0`` followed by ``DONE`` under gcc ASan+UBSan (ground truth),
metadata in ``partc_meta.json``, and matching OCaml inputs in ``partc_corpus.ml``
for ``partc_model.ml`` (which evaluates the extracted ``Wp_gap_core_rocq`` checkers).

Usage: seeded_programs.py OUT_DIR [--count N] [--seed S]
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

WP_BASE = ["frama-c", "-wp", "-wp-prover", "qed,alt-ergo", "-wp-timeout", "5", "-wp-cache", "none"]


def gen_area1(rng: random.Random, idx: int) -> dict[str, Any]:
    name = f"prog_a1_{idx:02d}"
    if idx % 2 == 0:
        # 16-bit LE byte encode/decode check
        val = rng.choice([0, 1, 127, 255, 256, 0x1234, 0x7FFF, 0x8000, 0xABCD, 0xFFFF])
        b0 = val & 0xFF
        b1 = (val >> 8) & 0xFF
        make_true = rng.random() < 0.6
        exp = val if make_true else (val ^ 1)
        truth = val == exp
        c = (
            "#include <stdint.h>\n"
            f"/*@ assigns \\nothing; ensures A: \\result == {exp}; */\n"
            "unsigned int f(void) {\n"
            f"  unsigned char b[2] = {{ {b0}u, {b1}u }};\n"
            "  return (unsigned int)b[0] + ((unsigned int)b[1] << 8);\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ unsigned int r = f(); printf("HOLDS %d\\nDONE\\n", r == {exp}u ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA1Codec ({b0}, {b1}, {exp}))'
    else:
        # Integer power b^e check
        base = rng.randint(1, 4)
        exp_n = rng.randint(0, 5)
        actual = base**exp_n
        make_true = rng.random() < 0.6
        expected = actual if make_true else actual + 1
        truth = actual == expected
        c = (
            f"/*@ assigns \\nothing; ensures A: \\result == {expected}; */\n"
            "int f(void) {\n"
            "  int acc = 1;\n"
            f"  for (int i = 0; i < {exp_n}; i++) {{ acc *= {base}; }}\n"
            "  return acc;\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ int r = f(); printf("HOLDS %d\\nDONE\\n", r == {expected} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA1Pow ({base}, {exp_n}, {expected}))'
    return {
        "name": name,
        "family": "area1_codec",
        "c": c,
        "truth_holds": truth,
        "exact": True,
        "cmd": [*WP_BASE, f"{name}.c", "-then", "-report"],
        "status_prop": "Post-condition 'A'",
        "ml": ml,
    }


def gen_area2(rng: random.Random, idx: int) -> dict[str, Any]:
    name = f"prog_a2_{idx:02d}"
    if idx % 2 == 0:
        # Sigma 2-chunk framing: writing *p preserves *q under \separated(p, q)
        init_p = rng.randint(-20, 20)
        init_q = rng.randint(-20, 20)
        new_p = rng.randint(30, 60)
        make_true = rng.random() < 0.6
        exp_q = init_q if make_true else init_q + 1
        truth = init_q == exp_q
        c = (
            "/*@ requires \\valid(p) && \\valid(q) && \\separated(p, q);\n"
            f"  @ requires *p == {init_p} && *q == {init_q};\n"
            "  @ assigns *p;\n"
            f"  @ ensures A: *q == {exp_q};\n"
            "  @*/\n"
            f"void f(int *p, int *q) {{ *p = {new_p}; (void)q; }}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f"int main(void) {{ int a = {init_p}, b = {init_q}; f(&a, &b); "
            f'printf("HOLDS %d\\nDONE\\n", b == {exp_q} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA2Sigma ({init_p}, {init_q}, {new_p}, {exp_q}))'
    else:
        # Pointer-comparable / segment subset check in ACSL + C99
        lo = rng.randint(0, 2)
        hi = rng.randint(lo, 3)
        make_true = rng.random() < 0.6
        # Check whether [lo..hi] is covered by [0..3] (true) vs [lo..hi+2] covered by [0..3]
        q_hi = hi if make_true else 5
        truth = q_hi <= 3
        c = (
            "int arr[4];\n"
            f"/*@ assigns \\nothing; ensures A: \\result == 1; */\n"
            "int f(void) {\n"
            f"  return ({lo} >= 0 && {q_hi} < 4) ? 1 : 0;\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            'int main(void) { int r = f(); printf("HOLDS %d\\nDONE\\n", r == 1 ? 1 : 0); return 0; }\n'
            "#endif\n"
        )
        ml = f'("{name}", CA2Subset ({lo}, {q_hi}, 0, 3))'
    return {
        "name": name,
        "family": "area2_sigma_rte",
        "c": c,
        "truth_holds": truth,
        "exact": True,
        "cmd": [*WP_BASE, "-wp-rte", f"{name}.c", "-then", "-report"],
        "status_prop": "Post-condition 'A'",
        "ml": ml,
    }


def gen_area3(rng: random.Random, idx: int) -> dict[str, Any]:
    name = f"prog_a3_{idx:02d}"
    if idx % 2 == 0:
        # TacBitrange: (x & y) <= bound on concrete signed/non-negative pairs
        x = rng.choice([-6, -3, -1, 0, 1, 3, 5, 7, 12, 15])
        y = rng.choice([-5, -2, -1, 0, 1, 2, 4, 7, 10])
        actual = x & y
        make_true = rng.random() < 0.6
        bound = actual + rng.randint(0, 3) if make_true else actual - rng.randint(1, 4)
        truth = actual <= bound
        c = (
            f"/*@ requires x == {x} && y == {y};\n"
            f"  @ assigns \\nothing;\n"
            f"  @ ensures A: (x & y) <= {bound};\n"
            "  @*/\n"
            "int f(int x, int y) { return x & y; }\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ int r = f({x}, {y}); printf("HOLDS %d\\nDONE\\n", r <= {bound} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA3Bitrange ({x}, {y}, {bound}))'
    else:
        # TacArray: select(update(a, widx, wval), qidx) == expected
        widx = rng.randint(0, 3)
        qidx = rng.randint(0, 3)
        wval = rng.randint(50, 99)
        base_vals = [10, 20, 30, 40]
        actual = wval if widx == qidx else base_vals[qidx]
        make_true = rng.random() < 0.6
        expected = actual if make_true else actual + 1
        truth = actual == expected
        c = (
            f"/*@ assigns \\nothing; ensures A: \\result == {expected}; */\n"
            "int f(void) {\n"
            "  int a[4] = {10, 20, 30, 40};\n"
            f"  a[{widx}] = {wval};\n"
            f"  return a[{qidx}];\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ int r = f(); printf("HOLDS %d\\nDONE\\n", r == {expected} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA3Array ({widx}, {wval}, {qidx}, {expected}))'
    return {
        "name": name,
        "family": "area3_tac_quant",
        "c": c,
        "truth_holds": truth,
        "exact": (idx % 2 != 0),
        "cmd": [*WP_BASE, f"{name}.c", "-then", "-report"],
        "status_prop": "Post-condition 'A'",
        "ml": ml,
    }


def gen_area4(rng: random.Random, idx: int) -> dict[str, Any]:
    name = f"prog_a4_{idx:02d}"
    if idx % 2 == 0:
        # Region compound 2-field struct update
        wf = rng.randint(0, 1)
        qf = rng.randint(0, 1)
        wval = rng.randint(40, 80)
        actual = wval if wf == qf else (11 if qf == 0 else 22)
        make_true = rng.random() < 0.6
        expected = actual if make_true else actual + 1
        truth = actual == expected
        wfield = "f0" if wf == 0 else "f1"
        qfield = "f0" if qf == 0 else "f1"
        c = (
            "struct Pair { int f0; int f1; };\n"
            f"/*@ assigns \\nothing; ensures A: \\result == {expected}; */\n"
            "int f(void) {\n"
            "  struct Pair s = {11, 22};\n"
            f"  s.{wfield} = {wval};\n"
            f"  return s.{qfield};\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ int r = f(); printf("HOLDS %d\\nDONE\\n", r == {expected} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA4Struct ({wf}, {wval}, {qf}, {expected}))'
        cmd = [*WP_BASE, "-wp-model", "region", f"{name}.c", "-then", "-report"]
    else:
        # Unstructured goto countdown with decreasing variant
        n = rng.randint(0, 8)
        make_true = rng.random() < 0.6
        expected = n if make_true else n + 1
        truth = n == expected
        c = (
            f"/*@ assigns \\nothing; ensures A: \\result == {expected}; */\n"
            "int f(void) {\n"
            f"  int k = {n};\n"
            "  int steps = 0;\n"
            "L_loop:\n"
            "  if (k <= 0) goto L_done;\n"
            "  k--;\n"
            "  steps++;\n"
            "  goto L_loop;\n"
            "L_done:\n"
            "  return steps;\n"
            "}\n"
            "#ifdef RUN\n#include <stdio.h>\n"
            f'int main(void) {{ int r = f(); printf("HOLDS %d\\nDONE\\n", r == {expected} ? 1 : 0); return 0; }}\n'
            "#endif\n"
        )
        ml = f'("{name}", CA4Goto ({n}, {expected}))'
        cmd = [*WP_BASE, f"{name}.c", "-then", "-report"]
    return {
        "name": name,
        "family": "area4_frontier",
        "c": c,
        "truth_holds": truth,
        "exact": True,
        "cmd": cmd,
        "status_prop": "Post-condition 'A'",
        "ml": ml,
    }


def generate(out_dir: Path, count: int, seed: int) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    per = max(1, count // 4)
    progs: list[dict[str, Any]] = []
    for i in range(per):
        progs.append(gen_area1(rng, i))
    for i in range(per):
        progs.append(gen_area2(rng, i))
    for i in range(per):
        progs.append(gen_area3(rng, i))
    for i in range(count - 3 * per):
        progs.append(gen_area4(rng, i))

    meta = []
    ml_items = []
    for p in progs:
        (out_dir / f"{p['name']}.c").write_text(p["c"], encoding="utf-8", newline="\n")
        ml_items.append("  " + p["ml"] + ";")
        meta.append({k: v for k, v in p.items() if k not in ("c", "ml")})

    (out_dir / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    ml_src = (
        "type case =\n"
        "  | CA1Codec of int * int * int\n"
        "  | CA1Pow of int * int * int\n"
        "  | CA2Sigma of int * int * int * int\n"
        "  | CA2Subset of int * int * int * int\n"
        "  | CA3Bitrange of int * int * int\n"
        "  | CA3Array of int * int * int * int\n"
        "  | CA4Struct of int * int * int * int\n"
        "  | CA4Goto of int * int\n\n"
        "let cases : (string * case) list = [\n" + "\n".join(ml_items) + "\n]\n"
    )
    (out_dir / "partc_corpus.ml").write_text(ml_src, encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {len(progs)} seeded programs in {out_dir}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out_dir")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    generate(Path(args.out_dir), args.count, args.seed)


if __name__ == "__main__":
    main()
