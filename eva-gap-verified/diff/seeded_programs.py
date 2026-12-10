"""Deterministic seeded C99 corpus generator for EvaGap_core (Part C).

Generates UB-free C99 programs spanning 4 EvaGap families:
  - ptr_bit: pointer offset arithmetic, alignment masks, bitwise ops, byte-level memcpy
  - split_unroll: split-return paths and bounded auto-loop-unroll accumulation
  - scope_inout: local-scope lifetimes and inout operational/sure writes
  - float_field: IEEE-754 double / FMA / rational interval guard patterns

Every generated program:
  1. Compiles cleanly under gcc/clang x -O0/-O2 with -std=c99 -Wall -Wextra -Werror -lm.
  2. Runs cleanly under gcc ASan+UBSan with zero sanitizer output.
  3. Prints a deterministic single-line concrete result `RESULT=<int>` when compiled
     with `-DEVAGAP_RUN_MAIN` and exposes `int entry(void)` for live Frama-C Eva analysis.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

FAMILIES: tuple[str, ...] = ("ptr_bit", "split_unroll", "scope_inout", "float_field")


def _gen_ptr_bit(rng: random.Random, idx: int) -> tuple[str, dict[str, Any]]:
    a = rng.randint(1, 255)
    b = rng.randint(1, 255)
    mask = rng.choice([0x0F, 0x3F, 0x7F, 0xFF])
    align = rng.choice([2, 4, 8])
    off = rng.randint(0, 7)
    aligned = off - (off % align)
    expected = ((a & mask) ^ (b & mask)) + aligned
    src = f"""#include <stdint.h>
#include <stdio.h>
#include <string.h>

int entry(void) {{
  unsigned char buf[16];
  memset(buf, 0, sizeof(buf));
  uint32_t w = (uint32_t)({a}u & {mask}u);
  uint32_t z = (uint32_t)({b}u & {mask}u);
  memcpy(buf + {aligned}, &w, 4);
  uint32_t rd = 0u;
  memcpy(&rd, buf + {aligned}, 4);
  uint32_t res = (rd ^ z) + (uint32_t){aligned}u;
  return (int)res;
}}
#ifdef EVAGAP_RUN_MAIN
int main(void) {{
  printf("RESULT=%d\\n", entry());
  return 0;
}}
#endif
"""
    meta = {
        "name": f"prog_{idx:03d}_ptr_bit",
        "family": "ptr_bit",
        "eva_flags": ["-eva", "-eva-domains", "cvalue"],
        "expected": expected,
    }
    return src, meta


def _gen_split_unroll(rng: random.Random, idx: int) -> tuple[str, dict[str, Any]]:
    bound = rng.randint(2, 10)
    sel = rng.choice([-2, 0, 3])
    step = rng.randint(1, 5)
    branch = -1 if sel < 0 else (0 if sel == 0 else 1)
    loop_sum = sum(i * step for i in range(bound))
    expected = loop_sum + (100 if branch == 0 else (20 if branch > 0 else 10))
    src = f"""#include <stdio.h>

static int classify(int x) {{
  if (x < 0) return -1;
  if (x == 0) return 0;
  return 1;
}}

int entry(void) {{
  int s = 0;
  for (int i = 0; i < {bound}; i++) {{
    s += i * {step};
  }}
  int c = classify({sel});
  if (c == 0) return s + 100;
  if (c > 0) return s + 20;
  return s + 10;
}}
#ifdef EVAGAP_RUN_MAIN
int main(void) {{
  printf("RESULT=%d\\n", entry());
  return 0;
}}
#endif
"""
    meta = {
        "name": f"prog_{idx:03d}_split_unroll",
        "family": "split_unroll",
        "eva_flags": ["-eva", "-eva-split-return", "auto", "-eva-auto-loop-unroll", "16"],
        "expected": expected,
    }
    return src, meta


def _gen_scope_inout(rng: random.Random, idx: int) -> tuple[str, dict[str, Any]]:
    v1 = rng.randint(1, 50)
    v2 = rng.randint(1, 50)
    v3 = rng.randint(1, 20)
    expected = (v1 + v2) + (v2 * 2 + v3)
    src = f"""#include <stdio.h>

static int helper(int a, int b) {{
  int tmp = a + b;
  return tmp;
}}

int entry(void) {{
  int acc = 0;
  {{
    int local_a = {v1};
    int local_b = {v2};
    acc += helper(local_a, local_b);
  }}
  {{
    int local_c = {v2} * 2;
    int local_d = {v3};
    acc += helper(local_c, local_d);
  }}
  return acc;
}}
#ifdef EVAGAP_RUN_MAIN
int main(void) {{
  printf("RESULT=%d\\n", entry());
  return 0;
}}
#endif
"""
    meta = {
        "name": f"prog_{idx:03d}_scope_inout",
        "family": "scope_inout",
        "eva_flags": ["-eva", "-eva-domains", "inout"],
        "expected": expected,
    }
    return src, meta


def _gen_float_field(rng: random.Random, idx: int) -> tuple[str, dict[str, Any]]:
    lo = rng.randint(1, 8)
    hi = lo + rng.randint(1, 8)
    den = rng.randint(2, 5)
    num = lo * den + hi
    expected = (num // den) + (hi - lo)
    src = f"""#include <math.h>
#include <stdio.h>

int entry(void) {{
  double a = (double){lo};
  double b = (double){den};
  double c = (double){hi};
  double f = fma(a, b, c);
  int q = (int)(f / b);
  return q + ({hi} - {lo});
}}
#ifdef EVAGAP_RUN_MAIN
int main(void) {{
  printf("RESULT=%d\\n", entry());
  return 0;
}}
#endif
"""
    meta = {
        "name": f"prog_{idx:03d}_float_field",
        "family": "float_field",
        "eva_flags": ["-eva", "-eva-slevel", "8"],
        "expected": expected,
    }
    return src, meta


def generate_corpus(out_dir: Path, count: int, seed: int) -> list[dict[str, Any]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    generators = {
        "ptr_bit": _gen_ptr_bit,
        "split_unroll": _gen_split_unroll,
        "scope_inout": _gen_scope_inout,
        "float_field": _gen_float_field,
    }
    records: list[dict[str, Any]] = []
    for idx in range(count):
        fam = FAMILIES[idx % len(FAMILIES)]
        src, meta = generators[fam](rng, idx)
        c_path = out_dir / f"{meta['name']}.c"
        c_path.write_text(src, encoding="utf-8", newline="\n")
        records.append(meta)
    (out_dir / "partc_meta.json").write_text(
        json.dumps(records, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return records


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate seeded EvaGap_core Part C corpus.")
    parser.add_argument("out_dir", type=Path)
    parser.add_argument("--count", type=int, default=32)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()
    records = generate_corpus(args.out_dir, args.count, args.seed)
    print(f"[diff-C] generated {len(records)} seeded programs (seed={args.seed}) in {args.out_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
