"""Part C corpus: seeded variations of the confirmed reproducer templates.

Six families, each a parametric version of a live reproducer (and of its
control where one exists):
  hex   (#305) float/double function returning a hexadecimal literal,
        `ensures \\result == 0.0`, -wp-model real;
  bhv   (#306) two behaviors with thresholds, `for A, B: assert x > T`;
  asm   (#308) asm goto to one of n labels (or a plain if/goto control),
        `assert \\false` under every label;
  spin  (#309) backward goto cycles of length m, with or without exit;
  ctor  (#310) a constructor writing g or another global, `check g == I`;
  over  (#301) one or two overloads of f and a user symbol f_k_ or h.
For every program the generator writes the C file (with a RUN main for the
execution ground truth), its metadata (ground truth computed exactly here,
the live command and what to read from its output) and the model inputs in
partc_corpus.ml for partc_model.ml.

Usage: seeded_programs.py OUT_DIR [--count N] [--seed S]
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

WP = ["frama-c", "-wp", "-wp-cache", "none", "-wp-timeout", "10"]


def hex_literal(rng: random.Random) -> tuple[str, str]:
    mant = rng.randint(1, 255)
    m = f"{mant:x}" if rng.random() < 0.5 else f"{mant:X}"
    if rng.random() < 0.15:
        m = ""
    frac = rng.choice(["", f".{rng.randint(1, 15):x}", f".{rng.randint(1, 15):X}"]) if m else f".{rng.randint(1, 15):x}"
    e = rng.randint(-3, 3)
    p = rng.choice(["p", "P"])
    sign = "-" if e < 0 else rng.choice(["", "+"])
    suffix = rng.choice(["f", "F", "f", ""])
    x = rng.choice(["x", "X"])
    return f"0{x}{m}{frac}{p}{sign}{abs(e)}{suffix}", ("float" if suffix else "double")


def gen_hex(rng: random.Random, i: int) -> dict[str, Any]:
    lit, ty = hex_literal(rng)
    name = f"prog_hex_{i:02d}"
    c = (
        "/*@ assigns \\nothing; ensures \\result == 0.0; */\n"
        f"{ty} g(void) {{ return {lit}; }}\n"
        "#ifdef RUN\n#include <stdio.h>\n"
        'int main(void) { printf("VAL %a\\n", (double)g()); return 0; }\n#endif\n'
    )
    return {
        "name": name,
        "family": "hex",
        "c": c,
        "lit": lit,
        "cmd": [*WP, "-wp-model", "real", "-wp-rte", "-wp-prover", "alt-ergo,z3", f"{name}.c"],
        "exec": True,
        "ml": f'CHex "{lit}"',
    }


def gen_bhv(rng: random.Random, i: int, fixed: tuple[int, int, int] | None = None) -> dict[str, Any]:
    a, b, t = fixed if fixed else (rng.randint(-4, 4), rng.randint(-6, 4), rng.randint(-4, 4))
    holds_a = a >= t
    holds_b = b >= a or b >= t
    name = f"prog_bhv_{i:02d}"
    c = (
        f"/*@ behavior A: assumes x > {a};\n"
        f"    behavior B: assumes {b} < x <= {a}; */\n"
        "int f(int x) {\n"
        f"  /*@ for A, B: assert pos: x > {t}; */\n"
        "  return x;\n}\n"
        "#ifdef RUN\n#include <stdio.h>\n"
        "int main(void) {\n  int bad = 0;\n  int x;\n"
        f"  for (x = -40; x <= 40; x++)\n    if ((x > {a} || ({b} < x && x <= {a})) && !(x > {t})) bad++;\n"
        '  printf("BAD %d\\n", bad);\n  return 0;\n}\n#endif\n'
    )
    return {
        "name": name,
        "family": "bhv",
        "c": c,
        "holds_a": holds_a,
        "holds_b": holds_b,
        "truth_holds": holds_a and holds_b,
        "cmd": [*WP, "-wp-prover", "alt-ergo", f"{name}.c", "-then", "-report"],
        "status_prop": "Assertion for 'A,B' 'pos'",
        "exec": True,
        "ml": f"CBhv ({str(holds_a).lower()}, {str(holds_b).lower()})",
    }


def gen_asm(rng: random.Random, i: int, control: bool) -> dict[str, Any]:
    n = rng.randint(1, 3)
    j = rng.randrange(n)
    labels = ", ".join(f"L{k}" for k in range(n))
    name = f"prog_asm_{i:02d}"
    jump = f"  if (x == 0) goto L{j};\n" if control else f'  __asm__ goto ("jmp %l{j}" : : : : {labels});\n'
    body = "".join(f"L{k}:\n  //@ assert A{k}: \\false;\n  return {2 + k};\n" for k in range(n))
    c = "int main(void) {\n  int x = 0;\n" + jump + "  x = 1;\n  return x;\n" + body + "}\n"
    node0 = (
        f"(KPlain, [1; {2 + j}])" if control else "(KAsmGoto [" + "; ".join(str(2 + k) for k in range(n)) + "], [1])"
    )
    graph = "[" + "; ".join([node0, "(KReturn, [])"] + ["(KReturn, [])"] * n) + "]"
    lab = "[" + "; ".join(str(2 + k) for k in range(n)) + "]"
    return {
        "name": name,
        "family": "asm",
        "c": c,
        "labels": n,
        "jump": j,
        "control": control,
        "cmd": [*WP, "-wp-prover", "alt-ergo,z3,cvc5", f"{name}.c", "-then", "-report"],
        "props": [f"Assertion 'A{k}'" for k in range(n)],
        "exec": True,
        "plain_main": True,
        "ml": f"CAsm ({graph}, {lab})",
    }


def gen_spin(rng: random.Random, i: int) -> dict[str, Any]:
    m = rng.randint(1, 3)
    exit_ = rng.random() < 0.4
    name = f"prog_spin_{i:02d}"
    lines = ["/*@ terminates \\true; */", "void spin(void) {", "  unsigned x = 0;", "L0:", "  x++;"]
    if exit_:
        lines.append("  if (x > 5) return;")
    lines.append(f"  goto L{1 % m};")
    for k in range(1, m):
        lines += [f"L{k}:", f"  goto L{(k + 1) % m};"]
    lines += ["}", "int main(void) { spin(); return 0; }"]
    # nodes: 0 init, 1 x++, [2 if], goto node, L1.., return
    nodes: list[str] = ["(KPlain, [1])"]
    idx_goto = 3 if exit_ else 2
    ret = idx_goto + 1 + (m - 1)
    nodes.append(f"(KPlain, [{2 if exit_ else idx_goto}])")
    if exit_:
        nodes.append(f"(KPlain, [{ret}; {idx_goto}])")
    lk = lambda k: 1 if k == 0 else idx_goto + k  # noqa: E731
    nodes.append(f"(KPlain, [{lk(1 % m)}])")
    for k in range(1, m):
        nodes.append(f"(KPlain, [{lk((k + 1) % m)}])")
    nodes.append("(KReturn, [])")
    src = f"{name}.c"
    cmd = [
        "bash",
        "-c",
        f"frama-c -wp -wp-cache none -wp-timeout 10 -wp-prover alt-ergo,z3,cvc5 -wp-fct spin {src} -save {name}.sav; "
        f"frama-c -load $(ls {name}.sav.error 2>/dev/null || echo {name}.sav) -report",
    ]
    return {
        "name": name,
        "family": "spin",
        "c": "\n".join(lines) + "\n",
        "cycle": m,
        "exit": exit_,
        "cmd": cmd,
        "status_prop": f'Termination-condition ("{src}", line 1)',
        "exec": True,
        "plain_main": True,
        "ml": "CSpin [" + "; ".join(nodes) + "]",
    }


def gen_ctor(rng: random.Random, i: int) -> dict[str, Any]:
    init = rng.randint(0, 9)
    val = rng.randint(10, 20)
    target = rng.choice(["g", "g", "h"])
    name = f"prog_ctor_{i:02d}"
    c = (
        f"int g = {init};\nint h = 0;\n"
        f"__attribute__((constructor)) static void ctor(void) {{ {target} = {val}; }}\n"
        "int main(void) {\n"
        f"  //@ check M_ctor: g == {init};\n"
        "  return g;\n}\n"
    )
    tid = 0 if target == "g" else 1
    return {
        "name": name,
        "family": "ctor",
        "c": c,
        "init": init,
        "val": val,
        "target": target,
        "truth_g": val if target == "g" else init,
        "cmd": [*WP, "-wp-prover", "alt-ergo,z3,cvc5", f"{name}.c", "-then", "-report"],
        "status_prop": "Check 'M_ctor'",
        "exec": True,
        "plain_main": True,
        "ml": f"CCtor ([0; 1], [[({tid}, {val})]], {init})",
    }


def gen_over(rng: random.Random, i: int, fixed: tuple[int, str] | None = None) -> dict[str, Any]:
    n, user = fixed if fixed else (rng.choice([1, 2]), rng.choice(["f_1_", "f_2_", "h", "f_1_"]))
    name = f"prog_over_{i:02d}"
    over = "logic integer f(integer x) = x;" + (" logic integer f(real x) = 0;" if n == 2 else "")
    c = (
        f"/*@ axiomatic A {{ {over} }} */\n"
        f"/*@ axiomatic B {{ logic integer {user}(integer x) = x + 1; }} */\n"
        "/*@ assigns \\nothing;\n"
        f"    ensures \\result == f(3) && \\result == {user}(3); */\n"
        "int g(void) { return 4; }\n"
    )
    db = ['("f", 0)'] + (['("f", 1)'] if n == 2 else []) + [f'("{user}", 2)']
    return {
        "name": name,
        "family": "over",
        "c": c,
        "overloads": n,
        "user": user,
        "cmd": [*WP, "-wp-prover", "alt-ergo,z3", f"{name}.c"],
        "exec": False,
        "ml": f'COver ([{"; ".join(db)}], "{user}")',
    }


ML_HEADER = """(* Generated by seeded_programs.py: model inputs of the Part C corpus. *)
open Wp_backend_core_rocq

type case =
  | CHex of string
  | CBhv of bool * bool
  | CAsm of (nkind * int list) list * int list
  | CSpin of (nkind * int list) list
  | CCtor of int list * (int * int) list list * int
  | COver of (string * int) list * string

let corpus : (string * case) list = [
"""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--count", type=int, default=32)
    ap.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    k = max(1, a.count // 8)
    progs: list[dict[str, Any]] = []
    progs += [gen_hex(rng, i) for i in range(2 * k + 2)]
    progs += [gen_bhv(rng, i) for i in range(k + 2)]
    progs += [gen_asm(rng, i, control=(i == 0)) for i in range(k + 1)]
    progs += [gen_spin(rng, i) for i in range(k + 1)]
    progs += [gen_ctor(rng, i) for i in range(k)]
    progs += [gen_over(rng, i) for i in range(k)]
    # fixed corner cases (no random draw): A fails while B holds (B empty),
    # the only way 'any valid goal' is reached from B; a user symbol that
    # clashes with the unused overload f(real)
    progs.append(gen_bhv(rng, k + 2, fixed=(0, 3, 2)))
    progs.append(gen_over(rng, k, fixed=(2, "f_2_")))
    for p in progs:
        (out / f"{p['name']}.c").write_text(p["c"], encoding="utf-8", newline="\n")
    meta = [{key: v for key, v in p.items() if key not in ("c", "ml")} for p in progs]
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="utf-8", newline="\n")
    ml = ML_HEADER + "".join(f'  ("{p["name"]}", {p["ml"]});\n' for p in progs) + "]\n"
    (out / "partc_corpus.ml").write_text(ml, encoding="utf-8", newline="\n")
    lits = [p["lit"] for p in progs if p["family"] == "hex"]
    (out / "seeded_lits.txt").write_text("".join(x + "\n" for x in lits), encoding="utf-8", newline="\n")
    print(f"[diff-C] generated {len(progs)} programs (seed {a.seed})")


if __name__ == "__main__":
    main()
