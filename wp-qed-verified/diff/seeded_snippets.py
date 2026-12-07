#!/usr/bin/env python3
"""Part C: Seeded UB-free C99 + ACSL snippet generator for WpQed_core.

Generates 44 deterministic (seed-driven) UB-free C programs across all four
subsystems:
  - Integer arithmetic (12 snippets)
  - Bitwise & shifts (12 snippets)
  - IEEE-754 floating-point (10 snippets)
  - Memory models: Typed, Typed+ref, Typed+cast (10 snippets)

Each snippet includes:
  - A target C function with a true-by-construction ACSL contract verified by
    `frama-c -wp -wp-prover qed,alt-ergo` (using the requested WP model).
  - A `main()` harness compiled and run natively with `gcc` verifying runtime
    agreement with the ACSL contract.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import List


@dataclass(frozen=True)
class SeededSnippet:
    name: str
    category: str
    wp_model: str
    wp_options: List[str]
    code: str
    expect_all_proved: bool = True


def _arith_snippets(rng: random.Random) -> List[SeededSnippet]:
    out: List[SeededSnippet] = []
    for i in range(12):
        kind = i % 4
        if kind == 0:
            a = rng.randint(-50, 50)
            b = rng.randint(-50, 50)
            s = a + b
            code = f"""#include <stdlib.h>
/*@ requires -1000 <= x <= 1000 && -1000 <= y <= 1000;
    ensures \\result == x + y;
*/
int f_{i}(int x, int y) {{
    return x + y;
}}
int main(void) {{
    return (f_{i}({a}, {b}) == {s}) ? 0 : 1;
}}
"""
        elif kind == 1:
            a = rng.randint(-100, 100)
            d = rng.choice([-7, -5, -3, -2, 2, 3, 5, 7])
            # C99 truncating division toward zero
            q = int(a / d)
            r = a - q * d
            code = f"""#include <stdlib.h>
/*@ requires x == {a};
    ensures \\result == {q};
*/
int f_{i}(int x) {{
    return x / ({d});
}}
/*@ requires x == {a};
    ensures \\result == {r};
*/
int g_{i}(int x) {{
    return x % ({d});
}}
int main(void) {{
    return (f_{i}({a}) == {q} && g_{i}({a}) == {r}) ? 0 : 1;
}}
"""
        elif kind == 2:
            v = rng.randint(-200, 200)
            av = abs(v)
            code = f"""#include <stdlib.h>
/*@ requires -1000 <= x <= 1000;
    ensures \\result >= 0;
    ensures (x >= 0 ==> \\result == x) && (x < 0 ==> \\result == -x);
*/
int f_{i}(int x) {{
    return (x < 0) ? -x : x;
}}
int main(void) {{
    return (f_{i}({v}) == {av}) ? 0 : 1;
}}
"""
        else:
            v = rng.randint(0, 500)
            u8 = v & 0xFF
            b = 1 if v != 0 else 0
            code = f"""#include <stdint.h>
/*@ requires 0 <= x <= 1000;
    ensures \\result == (x % 256);
*/
uint8_t f_{i}(int x) {{
    return (uint8_t)x;
}}
/*@ requires x == {v};
    ensures \\result == {b};
*/
int g_{i}(int x) {{
    _Bool b = (_Bool)x;
    return (int)b;
}}
int main(void) {{
    return (f_{i}({v}) == {u8}u && g_{i}({v}) == {b}) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"arith_{i:02d}",
            category="arith",
            wp_model="Typed",
            wp_options=[],
            code=code,
        ))
    return out


def _bitwise_snippets(rng: random.Random) -> List[SeededSnippet]:
    out: List[SeededSnippet] = []
    for i in range(12):
        kind = i % 4
        if kind == 0:
            x = rng.randint(0, 65535)
            mask = rng.choice([0xF, 0x3F, 0xFF, 0x3FF, 0xFFF])
            res = x & mask
            code = f"""#include <stdint.h>
/*@ ensures \\result <= {mask}u;
    ensures \\result == (x & {mask}u);
*/
uint32_t f_{i}(uint32_t x) {{
    return x & {mask}u;
}}
int main(void) {{
    return (f_{i}({x}u) == {res}u) ? 0 : 1;
}}
"""
        elif kind == 1:
            x = rng.randint(0, 65535)
            y = rng.randint(0, 65535)
            res = (x | y) ^ (x & y)
            code = f"""#include <stdint.h>
/*@ requires x == {x}u && y == {y}u;
    ensures \\result == {res}u;
    ensures \\result == (x ^ y);
*/
uint32_t f_{i}(uint32_t x, uint32_t y) {{
    return (x | y) ^ (x & y);
}}
int main(void) {{
    return (f_{i}({x}u, {y}u) == {res}u) ? 0 : 1;
}}
"""
        elif kind == 2:
            x = rng.randint(1, 255)
            sh = rng.randint(1, 6)
            res = x << sh
            code = f"""#include <stdint.h>
/*@ requires x == {x}u;
    ensures \\result == {res}u;
*/
uint32_t f_{i}(uint32_t x) {{
    return x << {sh}u;
}}
int main(void) {{
    return (f_{i}({x}u) == {res}u) ? 0 : 1;
}}
"""
        else:
            x = rng.randint(0, 65535)
            sh = rng.randint(1, 6)
            res = x >> sh
            code = f"""#include <stdint.h>
/*@ requires x <= 65535u;
    ensures \\result == (x >> {sh}u);
    ensures \\result <= x;
*/
uint32_t f_{i}(uint32_t x) {{
    return x >> {sh}u;
}}
int main(void) {{
    return (f_{i}({x}u) == {res}u) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"bitwise_{i:02d}",
            category="bitwise",
            wp_model="Typed",
            wp_options=[],
            code=code,
        ))
    return out


def _float_snippets(rng: random.Random) -> List[SeededSnippet]:
    out: List[SeededSnippet] = []
    for i in range(10):
        kind = i % 5
        if kind == 0:
            a = rng.randint(1, 32)
            b = rng.randint(1, 32)
            s = a + b
            code = f"""#include <math.h>
/*@ requires \\is_finite(x) && \\is_finite(y);
    requires 0.0f <= x <= 100.0f && 0.0f <= y <= 100.0f;
    ensures \\is_finite(\\result);
    ensures 0.0f <= \\result <= 200.0f;
*/
float f_{i}(float x, float y) {{
    return x + y;
}}
int main(void) {{
    float r = f_{i}({a}.0f, {b}.0f);
    return (isfinite(r) && r == {s}.0f) ? 0 : 1;
}}
"""
        elif kind == 1:
            a = rng.randint(1, 16)
            b = rng.randint(1, 16)
            p = a * b
            code = f"""#include <math.h>
/*@ requires \\is_finite(x) && \\is_finite(y);
    requires 1.0f <= x <= 16.0f && 1.0f <= y <= 16.0f;
    ensures \\is_finite(\\result);
    ensures 1.0f <= \\result <= 256.0f;
*/
float f_{i}(float x, float y) {{
    return x * y;
}}
int main(void) {{
    float r = f_{i}({a}.0f, {b}.0f);
    return (isfinite(r) && r == {p}.0f) ? 0 : 1;
}}
"""
        elif kind == 2:
            a = rng.randint(1, 64)
            code = f"""#include <math.h>
/*@ requires x == {a}.0f;
    ensures \\is_finite(\\result);
    ensures \\result == {a}.0;
*/
double f_{i}(float x) {{
    return (double)x;
}}
int main(void) {{
    double r = f_{i}({a}.0f);
    return (isfinite(r) && r == {a}.0) ? 0 : 1;
}}
"""
        elif kind == 3:
            a = rng.randint(1, 64)
            code = f"""#include <math.h>
/*@ requires \\is_finite(x) && 1.0f <= x <= 100.0f;
    ensures \\is_finite(\\result);
    ensures \\result >= 2.0f;
*/
float f_{i}(float x) {{
    return x + 1.0f;
}}
int main(void) {{
    float r = f_{i}({a}.0f);
    return (isfinite(r) && r == {a + 1}.0f) ? 0 : 1;
}}
"""
        else:
            a = rng.randint(1, 32)
            code = f"""#include <math.h>
/*@ requires \\is_finite(x) && 1.0f <= x <= 64.0f;
    ensures \\is_finite(\\result);
    ensures \\result == -x;
*/
float f_{i}(float x) {{
    return -x;
}}
int main(void) {{
    float r = f_{i}({a}.0f);
    return (isfinite(r) && r == -{a}.0f) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"float_{i:02d}",
            category="float",
            wp_model="Typed",
            wp_options=[],
            code=code,
        ))
    return out


def _memory_snippets(rng: random.Random) -> List[SeededSnippet]:
    out: List[SeededSnippet] = []
    # 4 Typed array/struct snippets
    for i in range(4):
        v0 = rng.randint(1, 50)
        v1 = rng.randint(1, 50)
        idx = i % 2
        if idx == 0:
            code = f"""struct Pair_{i} {{ int a; int b; }};
/*@ requires \\valid(p);
    assigns p->a, p->b;
    ensures p->a == {v0} && p->b == {v1};
    ensures \\result == {v0 + v1};
*/
int f_{i}(struct Pair_{i} *p) {{
    p->a = {v0};
    p->b = {v1};
    return p->a + p->b;
}}
int main(void) {{
    struct Pair_{i} s = {{0, 0}};
    return (f_{i}(&s) == {v0 + v1} && s.a == {v0} && s.b == {v1}) ? 0 : 1;
}}
"""
        else:
            code = f"""/*@ requires \\valid(a + (0..3));
    assigns a[0..3];
    ensures a[1] == {v0} && a[2] == {v1};
    ensures \\result == {v0 + v1};
*/
int f_{i}(int *a) {{
    a[0] = 0;
    a[1] = {v0};
    a[2] = {v1};
    a[3] = 0;
    return a[1] + a[2];
}}
int main(void) {{
    int arr[4] = {{0, 0, 0, 0}};
    return (f_{i}(arr) == {v0 + v1} && arr[1] == {v0}) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"mem_typed_{i:02d}",
            category="memory_typed",
            wp_model="Typed",
            wp_options=[],
            code=code,
        ))

    # 3 Typed+ref initialized-pointer snippets
    for i in range(3):
        v0 = rng.randint(1, 100)
        v1 = rng.randint(1, 100)
        code = f"""/*@ requires \\valid(p) && \\valid(q) && \\separated(p, q);
    requires *p == {v0} && *q == {v1};
    assigns *p, *q;
    ensures *p == {v1} && *q == {v0};
*/
void swap_{i}(int *p, int *q) {{
    int tmp = *p;
    *p = *q;
    *q = tmp;
}}
int main(void) {{
    int x = {v0}, y = {v1};
    swap_{i}(&x, &y);
    return (x == {v1} && y == {v0}) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"mem_ref_{i:02d}",
            category="memory_typed_ref",
            wp_model="Typed+ref",
            wp_options=["-wp-model", "Typed+ref"],
            code=code,
        ))

    # 3 Typed+cast same-type compatible pointer snippets
    for i in range(3):
        v0 = rng.randint(1, 100)
        v1 = rng.randint(1, 100)
        code = f"""/*@ requires \\valid(p);
    assigns *p;
    ensures *p == {v1};
    ensures \\result == {v0 + v1};
*/
int f_cast_{i}(int *p) {{
    int old_v = {v0};
    int *q = (int *)(void *)p;
    *q = {v1};
    return old_v + *p;
}}
int main(void) {{
    int x = {v0};
    int r = f_cast_{i}(&x);
    return (r == {v0 + v1} && x == {v1}) ? 0 : 1;
}}
"""
        out.append(SeededSnippet(
            name=f"mem_cast_{i:02d}",
            category="memory_typed_cast",
            wp_model="Typed+cast",
            wp_options=["-wp-model", "Typed+cast"],
            code=code,
        ))

    return out


def generate_snippets(seed: int = 42) -> List[SeededSnippet]:
    rng = random.Random(seed)
    return (
        _arith_snippets(rng)
        + _bitwise_snippets(rng)
        + _float_snippets(rng)
        + _memory_snippets(rng)
    )


if __name__ == "__main__":
    snips = generate_snippets(42)
    print(f"Generated {len(snips)} seeded snippets.")
