#!/usr/bin/env python3
"""Deterministic generator of the Part C programs (CilTransform_core).

    python3 seeded_programs.py OUT_DIR [--seed N] [--programs N]

Each program is UB-free C99 (plus GNU case ranges) with a fixed evaluation
order: no full expression contains two calls with side effects unless they
are sequenced by &&, ||, ?: or the comma operator.  It prints one line
``k<i>=<value>`` per fragment and a final ``sum=<checksum>``.  Fragments:

  cond      ?: in value contexts (operands, arguments, returns, compound
            assignments, initializers, same-type assignments)
  logic     && / || over calls with side effects, stored into int / _Bool
  casg      compound assignment on every integer kind, bit-fields, _Bool
  incdec    postfix / prefix ++ / -- on every integer kind and bit-fields
  switch    case ranges, fallthrough, default in the middle (first label)
  loops     for / while / do-while with break / continue, nested loops
  inline    non-recursive helpers with static locals (-inline-calls)

Shapes of the confirmed defects are kept out of the generator: no
`x = c ? a : b` with branch types differing from the result type, no
`_Bool = call()` of a non-_Bool call, no `case k: default:`, no goto, no
identifier containing `_unfold_`, no ACSL (so no requires of inlined
callees).  diff_driver.attribute_c() attributes any such shape anyway.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
from dataclasses import dataclass, field
from pathlib import Path

PROGRAMS = 60
SEED = 42

INT_KINDS = [
    ("_Bool", False, 1),
    ("char", True, 8),
    ("signed char", True, 8),
    ("unsigned char", False, 8),
    ("short", True, 16),
    ("unsigned short", False, 16),
    ("int", True, 32),
    ("unsigned int", False, 32),
    ("long", True, 64),
    ("unsigned long", False, 64),
    ("long long", True, 64),
    ("unsigned long long", False, 64),
]


@dataclass
class Program:
    name: str
    source: str
    helpers: list[str] = field(default_factory=list)
    fragments: list[str] = field(default_factory=list)


class Gen:
    def __init__(self, rng: random.Random, pid: int) -> None:
        self.r = rng
        self.pid = pid
        self.glob: list[str] = []
        self.funcs: list[str] = []
        self.helpers: list[str] = []
        self.kinds: list[str] = []
        self.n = 0

    def ri(self, lo: int, hi: int) -> int:
        return self.r.randint(lo, hi)

    def fresh(self, base: str) -> str:
        self.n += 1
        return f"{base}{self.n}"

    # -- fragments ----------------------------------------------------------
    def frag_cond(self, fn: str) -> str:
        a, b, n = self.ri(-50, 50), self.ri(-50, 50), self.ri(3, 8)
        u = self.ri(0, 100000)
        q = self.ri(-100000, 100000)
        h = self.fresh("pick")
        lt = self.r.choice(["long long", "unsigned int", "int", "unsigned long long", "short"])
        self.funcs.append(f"static long long {h}(long long v) {{ return v * 3 + 1; }}")
        rt = self.fresh("sel")
        self.funcs.append(f"static {lt} {rt}(int c, int a, unsigned b) {{ return c ? a : b; }}")
        return f"""static unsigned long long {fn}(void) {{
  int a = {a}, b = {b};
  unsigned u = {u}u;
  long long q = {q}LL;
  unsigned long long acc = 0;
  {lt} w;
  int i;
  for (i = 0; i < {n}; i++) {{
    int m = (a + i > b ? a + i : b) * 2;
    long long t = (i & 1 ? (long long)u : q) + (i < 2 ? -1 : 0u) + 0LL;
    long long init = i > {n // 2} ? -1 : 0u;
    q += i % 3 ? -1 : 0u;
    w = i & 2 ? ({lt})a : ({lt})b;
    acc = acc * 31u + (unsigned long long)m + (unsigned long long)t + (unsigned long long)init;
    acc += (unsigned long long){h}(i > 1 ? a : b);
    acc += (unsigned long long){rt}(i & 1, a - i, u + (unsigned)i);
    acc ^= (unsigned long long)w + (unsigned long long)(i == {n - 1} ? q : (long long)u);
  }}
  return acc;
}}"""

    def frag_logic(self, fn: str) -> str:
        cnt = self.fresh("cnt")
        f = self.fresh("side")
        self.glob.append(f"static unsigned {cnt};")
        k1, k2 = self.ri(1, 7), self.ri(1, 7)
        self.funcs.append(
            f"static int {f}(int v) {{ {cnt} = {cnt} * 3u + (unsigned)v; return (v % {k1}) > {k2 % 3}; }}"
        )
        n = self.ri(4, 9)
        return f"""static unsigned long long {fn}(void) {{
  unsigned long long acc = 0;
  int i;
  for (i = 0; i < {n}; i++) {{
    int z;
    _Bool bb;
    char ch;
    if (({f}(i) && {f}(i + 1)) || {f}(i + 2)) acc += 1;
    z = {f}(i + 3) || {f}(i + 4);
    bb = {f}(i) && !{f}(i + 5);
    ch = ({f}(i + 6) || {f}(i)) && {f}(i + 2);
    acc = acc * 7u + (unsigned long long)z + (unsigned long long)bb + (unsigned long long)ch + {cnt};
    acc += (unsigned long long)(i > 2 && {f}(i) ? {f}(i + 1) : !{f}(i + 3));
  }}
  return acc;
}}"""

    def frag_casg(self, fn: str) -> str:
        w1, w2, w3 = self.ri(1, 16), self.ri(1, 30), self.ri(17, 31)
        st = self.fresh("BF")
        self.glob.append(f"struct {st} {{ signed int a : {w1}; unsigned int b : {w2}; signed int c : {w3}; }};")
        n = self.ri(3, 9)
        decls = []
        body = []
        names = []
        for ty, sg, bits in INT_KINDS:
            v = self.fresh("v")
            init = self.ri(0, 100) if not sg else self.ri(-100, 100)
            if ty == "_Bool":
                init = self.ri(0, 1)
            decls.append(f"  {ty} {v} = {init};")
            names.append(v)
            ops = ["+=", "-=", "^=", "|=", "&="]
            if bits <= 16 or not sg and bits >= 32:
                ops.append("*=")
            if not sg and (bits >= 32 or bits <= 16):
                ops.append("<<=")
            ops += ["/=", "%=", ">>="]
            for _ in range(3):
                op = self.r.choice(ops)
                if op in ("/=", "%="):
                    rhs = str(self.ri(1, 9))
                elif op in ("<<=", ">>="):
                    rhs = "(i & 3)" if op == "<<=" else str(self.ri(0, 5))
                elif op == "*=":
                    rhs = str(self.ri(1, 3))
                else:
                    rhs = self.r.choice([f"(i + {self.ri(0, 9)})", str(self.ri(-9, 9)), "(unsigned)i", "(long long)i"])
                if op in ("<<=", "*=") and not sg and bits >= 32:
                    body.append(f"    {v} &= 0xffffu;")
                if op in ("+=", "-=") and sg and bits >= 32:
                    body.append(f"    {v} %= 100000;")
                body.append(f"    {v} {op} {rhs};")
        body.append(f"    s.a += i - {self.ri(0, 4)}; s.b ^= (unsigned)i * {self.ri(1, 99)}u; s.c -= {self.ri(1, 50)};")
        body.append(f"    s.a *= {self.ri(1, 3)}; s.b += 7u; s.b <<= 1; s.c >>= 1; s.c |= i; s.b %= {self.ri(1, 9)}u;")
        mix = " + ".join(f"(unsigned long long){v}" for v in names)
        return f"""static unsigned long long {fn}(void) {{
{chr(10).join(decls)}
  struct {st} s;
  unsigned long long acc = 0;
  int i;
  s.a = 0; s.b = {self.ri(0, 1)}u; s.c = {self.ri(-1000, 1000)};
  for (i = 0; i < {n}; i++) {{
{chr(10).join(body)}
    acc = acc * 1000003u + {mix};
    acc = acc * 31u + (unsigned long long)(long long)s.a + (unsigned long long)s.b + (unsigned long long)(long long)s.c;
  }}
  return acc;
}}"""

    def frag_incdec(self, fn: str) -> str:
        st = self.fresh("BI")
        w1, w2 = self.ri(1, 12), self.ri(1, 31)
        self.glob.append(f"struct {st} {{ signed int a : {w1}; unsigned int b : {w2}; }};")
        n = self.ri(3, 10)
        x = self.ri(-5, 5)
        return f"""static unsigned long long {fn}(void) {{
  int arr[16];
  int i = 0, j = {self.ri(10, 15)}, x = {x}, y = 0, z = {self.ri(0, 9)};
  _Bool bo = {self.ri(0, 1)};
  unsigned char uc = {self.ri(0, 3)};
  signed char sc = {self.ri(120, 127)};
  unsigned short us = {self.ri(0, 2)};
  long long ll = {self.ri(-3, 3)};
  unsigned long long acc = 0;
  struct {st} s;
  int k;
  s.a = 0; s.b = 0;
  for (k = 0; k < 16; k++) arr[k] = k;
  for (k = 0; k < {n}; k++) {{
    arr[i++ & 15] = j--;
    y += x++ * 2 + --z;
    acc += (unsigned long long)bo++;
    acc += (unsigned long long)--bo;
    acc += (unsigned long long)bo--;
    acc += uc--;
    acc += (unsigned long long)(long long)sc++;
    acc += ++us;
    acc += (unsigned long long)ll--;
    acc += (unsigned long long)(long long)s.a++;
    acc += (unsigned long long)--s.b;
    acc = acc * 131u + (unsigned long long)(long long)(y + arr[(k * 7) & 15]);
  }}
  return acc + (unsigned long long)(long long)(i + j + x + z) + (unsigned long long)(long long)sc + bo;
}}"""

    def frag_switch(self, fn: str) -> str:
        nblocks = self.ri(3, 6)
        vals = list(range(-2, 12))
        self.r.shuffle(vals)
        lines = []
        has_default = False
        for bi in range(nblocks):
            labs = []
            if not has_default and self.r.random() < 0.35:
                labs.append("default:")
                has_default = True
            for _ in range(self.ri(1, 2)):
                if len(vals) >= 3 and self.r.random() < 0.25:
                    lo = min(vals[0], vals[1], vals[2])
                    hi = lo + 2
                    rng = set(range(lo, hi + 1))
                    if rng.issubset(set(vals)):
                        for v in rng:
                            vals.remove(v)
                        labs.append(f"case {lo} ... {hi}:")
                        continue
                if vals:
                    labs.append(f"case {vals.pop()}:")
            if not labs:
                labs.append(f"case {100 + bi}:")
            brk = " break;" if self.r.random() < 0.6 else ""
            lines.append(f"    {' '.join(labs)} r = r * 5 + {self.ri(1, 9)};{brk}")
        return f"""static unsigned long long {fn}(void) {{
  unsigned long long acc = 0;
  int x;
  for (x = -3; x < 13; x++) {{
    int r = 1;
    switch (x) {{
{chr(10).join(lines)}
    }}
    acc = acc * 37u + (unsigned long long)r;
  }}
  return acc;
}}"""

    def frag_loops(self, fn: str) -> str:
        n, m = self.ri(3, 7), self.ri(2, 6)
        p, q, rr = self.ri(2, 4), self.ri(0, 1), self.ri(1, 4)
        n2 = self.ri(3, 8)
        return f"""static unsigned long long {fn}(void) {{
  unsigned long long acc = 0;
  int i, j, k = 0, w = 0;
  for (i = 0; i < {n}; i++) {{
    int t = i * 2;
    if (i % {p} == {q}) continue;
    for (j = 0; j < {m}; j++) {{
      int u = t + j;
      if (j == {rr}) break;
      acc = acc * 7u + (unsigned long long)(u * j + i);
    }}
  }}
  do {{
    k++;
    if (k == 3) continue;
    acc += (unsigned long long)k;
  }} while (k < {n2});
  while (1) {{
    w += 3;
    if (w > {self.ri(10, 30)}) break;
    if (w % 2) continue;
    acc ^= (unsigned long long)w << (w & 7);
  }}
  for (i = 0; i < 3; i++)
    for (j = i; j < 4; j++) {{
      int d = i - j;
      acc = acc * 3u + (unsigned long long)(d * d);
    }}
  return acc;
}}"""

    def frag_inline(self, fn: str) -> str:
        h1, h2, h3 = self.fresh("hstat"), self.fresh("hacc"), self.fresh("hret")
        s0 = self.ri(0, 9)
        self.funcs.append(
            f"static int {h1}(int a) {{ static int cnt = {s0}; cnt += a; if (cnt > 100) cnt -= 37; return cnt * 2 + a; }}"
        )
        self.funcs.append(
            f"static unsigned {h2}(unsigned v, int *p) {{ *p += (int)(v & 255u); return v * 3u + (unsigned)*p; }}"
        )
        self.funcs.append(
            f"static long long {h3}(int x) {{ static unsigned calls; calls++; if (x < 0) return -(long long)calls; "
            f"if (x == 0) return 0; return (long long)x * {self.ri(2, 9)} + calls; }}"
        )
        self.helpers += [h1, h2, h3]
        n = self.ri(3, 9)
        return f"""static unsigned long long {fn}(void) {{
  unsigned long long acc = 0;
  int acc2 = 0;
  int i;
  for (i = 0; i < {n}; i++) {{
    int r1 = {h1}(i - 2);
    unsigned r2 = {h2}((unsigned)i * 11u, &acc2);
    long long r3 = {h3}(i - {self.ri(1, 3)});
    acc = acc * 17u + (unsigned long long)r1 + r2 + (unsigned long long)r3;
  }}
  acc += (unsigned long long){h1}(5);
  return acc + (unsigned long long)acc2;
}}"""

    def build(self) -> Program:
        kinds = ["cond", "logic", "casg", "incdec", "switch", "loops", "inline"]
        chosen = [kinds[self.pid % len(kinds)]] + [self.r.choice(kinds) for _ in range(self.ri(3, 6))]
        frags = []
        for i, k in enumerate(chosen):
            frags.append(getattr(self, f"frag_{k}")(f"frag{i}"))
        main = ["int main(void) {", "  unsigned long long h = 1469598103934665603ULL;", "  unsigned long long v;"]
        for i in range(len(chosen)):
            main.append(f"  v = frag{i}();")
            main.append(f'  printf("k{i}=%llu\\n", v);')
            main.append("  h = (h ^ v) * 1099511628211ULL;")
        main += ['  printf("sum=%llu\\n", h);', "  return 0;", "}"]
        src = "\n".join(
            [f"/* Part C seeded program p{self.pid:03d}: {' '.join(chosen)} */", "#include <stdio.h>"]
            + self.glob
            + self.funcs
            + frags
            + main
        )
        return Program(f"p{self.pid:03d}", src + "\n", list(self.helpers), chosen)


def generate_programs(seed: int = SEED, n: int = PROGRAMS) -> list[Program]:
    out = []
    for pid in range(n):
        rng = random.Random(seed * 1000003 + pid)
        out.append(Gen(rng, pid).build())
    return out


def corpus_sha256(progs: list[Program]) -> str:
    h = hashlib.sha256()
    for p in progs:
        h.update(p.name.encode() + b"\0" + p.source.encode() + b"\0" + ",".join(p.helpers).encode() + b"\n")
    return h.hexdigest()


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=SEED)
    ap.add_argument("--programs", type=int, default=PROGRAMS)
    a = ap.parse_args(argv[1:])
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    progs = generate_programs(a.seed, a.programs)
    for p in progs:
        (out / f"{p.name}.c").write_text(p.source, encoding="utf-8", newline="\n")
    meta = {
        "seed": a.seed,
        "sha256": corpus_sha256(progs),
        "programs": [{"name": p.name, "helpers": p.helpers, "fragments": p.fragments} for p in progs],
    }
    (out / "corpus.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
