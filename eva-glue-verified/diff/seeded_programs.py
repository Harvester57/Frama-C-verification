#!/usr/bin/env python3
"""Seeded corpus for Part C of the eva-glue-verified differential suite.

Every program is a straight-line main() over void* pointer variables built
from six statement forms, each with an exact counterpart in the extracted
EvaGlue_core concrete model (EvaEqualityCoop.v, type stmt):

  x = &g;  x = malloc(4);              SAddr x b
  if (nd) x = A1; else x = A2;         SNondetAddr x b1 b2
  x = y;                               SCopy x y
  if (p != &g) free(p);                SFreeUnless p g
  if (nd) free(p);                     SFreeMaybe p
  end of the block declaring int l0    SLeave l0

followed by one designated read `r_out = x; /* READ */`. nd is a volatile
int, so both branches of every if are feasible. malloc is modelled as the
choice of a fresh live block (Part C runs Eva with
-eva-no-alloc-returns-null, so the analysed semantics matches).

The generator interprets each program over all its paths (an exact C99
collecting semantics, independent of the Rocq model) and records the ground
truth: whether some execution reads, at the READ line, a pointer whose
pointee's lifetime has ended (C99 6.2.4p2: the pointer value is
indeterminate; using it is undefined, J.2). Every statement before the READ
is checked to be defined on every path (no earlier use of an indeterminate
pointer, no free of a non-heap or already freed block), so the READ is the
only possible undefined behaviour.

Outputs, in <out dir>:
  progNN.c            the C programs
  partc_corpus.ml     the same programs as EvaGlue_core stmt lists
  partc_meta.json     per program: family, READ line, read variable,
                      ground truth (dangling reachable / on every path),
                      number of paths

Deterministic: the only source of randomness is random.Random(seed).
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from pathlib import Path

NVARS = 4
GLOBALS = ["g0", "g1"]
LOCAL = "l0"
# Model identifiers: variables 1..4, globals 10/11, the local block 20
# (SLeave v kills the variable and the block with the same identifier),
# heap blocks 30, 31, ...
VAR_ID = {f"p{i}": 1 + i for i in range(NVARS)}
BLOCK_ID = {"g0": 10, "g1": 11, LOCAL: 20}
HEAP_BASE = 30
MAX_HEAP = 4

CLASSES = ["joined", "joined", "always", "safe", "joined", "safe"]


def heap_name(k: int) -> str:
    return f"h{k}"


def block_id(b: str) -> int:
    if b.startswith("h"):
        return HEAP_BASE + int(b[1:])
    return BLOCK_ID[b]


class Path_:
    """One concrete execution state: variable -> block, live blocks."""

    __slots__ = ("vars", "live")

    def __init__(self, vars_: dict[str, str], live: frozenset[str]):
        self.vars = vars_
        self.live = live


def exec_stmt(st: tuple, paths: list[Path_]) -> list[Path_] | None:
    """C99 semantics of one statement on every path; None if some path
    would perform an undefined operation before the READ."""
    kind = st[0]
    out: list[Path_] = []
    for p in paths:
        if kind == "addr":
            _, x, b = st
            if b not in p.live:
                return None
            v = dict(p.vars)
            v[x] = b
            out.append(Path_(v, p.live))
        elif kind == "ndaddr":
            _, x, b1, b2 = st
            if b1 not in p.live or b2 not in p.live:
                return None
            for b in (b1, b2):
                v = dict(p.vars)
                v[x] = b
                out.append(Path_(v, p.live))
        elif kind == "copy":
            _, x, y = st
            if y not in p.vars or p.vars[y] not in p.live:
                return None  # reading an unset or indeterminate pointer
            v = dict(p.vars)
            v[x] = p.vars[y]
            out.append(Path_(v, p.live))
        elif kind == "freeunless":
            _, x, g = st
            if x not in p.vars or p.vars[x] not in p.live:
                return None  # the comparison p != &g reads p
            b = p.vars[x]
            if b == g:
                out.append(p)
            elif b.startswith("h"):
                out.append(Path_(p.vars, p.live - {b}))
            else:
                return None  # free of a non-heap object
        elif kind == "freemaybe":
            _, x = st
            if x not in p.vars or p.vars[x] not in p.live or not p.vars[x].startswith("h"):
                return None
            out.append(p)
            out.append(Path_(p.vars, p.live - {p.vars[x]}))
        elif kind == "leave":
            out.append(Path_(p.vars, p.live - {LOCAL}))
        else:
            raise ValueError(kind)
    return out


def possibly_dangling(paths: list[Path_], x: str) -> bool:
    return any(x in p.vars and p.vars[x] not in p.live for p in paths)


def gen_program(rng: random.Random, want: str, idx: int):
    """Rejection sampling of a statement list whose READ has class want."""
    for _attempt in range(4000):
        use_scope = rng.random() < 0.45
        n_heap = 0
        paths = [Path_({}, frozenset(GLOBALS + [LOCAL]))]
        stmts: list[tuple] = []
        scope_open = use_scope
        length = rng.randint(3, 7)
        ok = True
        for _ in range(length):
            choices = ["addr", "ndaddr", "ndaddr", "copy", "copy", "copy", "freeunless", "freemaybe"]
            if scope_open:
                choices.append("leave")
            k = rng.choice(choices)
            assigned = sorted({x for x in paths[0].vars} & set.intersection(*[set(p.vars) for p in paths]))
            vars_all = [f"p{i}" for i in range(NVARS)]

            def target_block(allow_local: bool) -> str | None:
                nonlocal n_heap
                opts = list(GLOBALS)
                if allow_local and scope_open:
                    opts += [LOCAL, LOCAL]
                if n_heap < MAX_HEAP:
                    opts += ["heap", "heap"]
                b = rng.choice(opts)
                if b == "heap":
                    b = heap_name(n_heap)
                    n_heap += 1
                    paths_live_add(b)
                return b

            def paths_live_add(b: str) -> None:
                for p in paths:
                    p.live = p.live | {b}

            if k == "addr":
                st = ("addr", rng.choice(vars_all), target_block(True))
            elif k == "ndaddr":
                b1 = target_block(True)
                b2 = target_block(True)
                if b1 == b2:
                    continue
                st = ("ndaddr", rng.choice(vars_all), b1, b2)
            elif k == "copy":
                if not assigned:
                    continue
                y = rng.choice(assigned)
                x = rng.choice([v for v in vars_all if v != y])
                st = ("copy", x, y)
            elif k == "freeunless":
                if not assigned:
                    continue
                st = ("freeunless", rng.choice(assigned), rng.choice(GLOBALS))
            elif k == "freemaybe":
                if not assigned:
                    continue
                st = ("freemaybe", rng.choice(assigned))
            else:
                st = ("leave",)
                scope_open = False
            nxt = exec_stmt(st, paths)
            if nxt is None:
                continue
            if len(nxt) > 64:
                ok = False
                break
            paths = nxt
            stmts.append(st)
        if not ok or len(stmts) < 3:
            continue
        common = set.intersection(*[set(p.vars) for p in paths])
        if not common:
            continue
        dang = sorted(x for x in common if possibly_dangling(paths, x))
        safe = sorted(x for x in common if not possibly_dangling(paths, x))
        if want == "safe":
            if not safe:
                continue
            x = rng.choice(safe)
        else:
            cands = []
            for x in dang:
                always = all(p.vars[x] not in p.live for p in paths)
                if (want == "always") == always:
                    cands.append(x)
            if not cands:
                continue
            x = rng.choice(cands)
        if not any(s[0] in ("copy",) for s in stmts) and rng.random() < 0.8:
            continue  # keep copies (the #198 shape) frequent
        n_dang = sum(1 for p in paths if p.vars[x] not in p.live)
        return stmts, use_scope, x, n_dang, len(paths), n_heap
    raise RuntimeError(f"program {idx}: no program of class {want} found")


def family(stmts: list[tuple], use_scope: bool) -> str:
    kinds = {s[0] for s in stmts}
    if "leave" in kinds and ({"freeunless", "freemaybe"} & kinds):
        return "free+scope"
    if "leave" in kinds:
        return "scope"
    if "freeunless" in kinds and "freemaybe" in kinds:
        return "free_unless+free_maybe"
    if "freeunless" in kinds:
        return "free_unless"
    if "freemaybe" in kinds:
        return "free_maybe"
    return "no_lifetime_end" if not use_scope else "scope_open"


def c_rhs(b: str) -> str:
    return "malloc(4)" if b.startswith("h") else f"&{b}"


def render_c(name: str, stmts: list[tuple], use_scope: bool, x: str, want: str) -> tuple[str, int]:
    lines = [
        f"/* {name}: seeded Part C program (class {want}). Generated by",
        "   seeded_programs.py; see that file for the C99 ground truth. */",
        "#include <stdlib.h>",
        "volatile int nd;",
        "int g0, g1;",
        "void *r_out;",
        "int main(void) {",
        "  void *p0, *p1, *p2, *p3;",
    ]
    ind = "  "
    closed = False
    if use_scope:
        lines.append("  {")
        lines.append(f"    int {LOCAL} = 0;")
        ind = "    "
    for st in stmts:
        k = st[0]
        if k == "addr":
            lines.append(f"{ind}{st[1]} = {c_rhs(st[2])};")
        elif k == "ndaddr":
            lines.append(f"{ind}if (nd) {st[1]} = {c_rhs(st[2])}; else {st[1]} = {c_rhs(st[3])};")
        elif k == "copy":
            lines.append(f"{ind}{st[1]} = {st[2]};")
        elif k == "freeunless":
            lines.append(f"{ind}if ({st[1]} != &{st[2]}) free({st[1]});")
        elif k == "freemaybe":
            lines.append(f"{ind}if (nd) free({st[1]});")
        elif k == "leave":
            lines.append("  }")
            ind = "  "
            closed = True
    lines.append(f"{ind}r_out = {x}; /* READ */")
    read_line = len(lines)
    if use_scope and not closed:
        lines.append("  }")
    lines.append("  return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n", read_line


def ml_stmt(st: tuple, heap_of: dict[str, int]) -> str:
    def b(n: str) -> str:
        return f"z {block_id(n)}"

    k = st[0]
    if k == "addr":
        return f"SAddr (z {VAR_ID[st[1]]}, {b(st[2])})"
    if k == "ndaddr":
        return f"SNondetAddr (z {VAR_ID[st[1]]}, {b(st[2])}, {b(st[3])})"
    if k == "copy":
        return f"SCopy (z {VAR_ID[st[1]]}, z {VAR_ID[st[2]]})"
    if k == "freeunless":
        return f"SFreeUnless (z {VAR_ID[st[1]]}, {b(st[2])})"
    if k == "freemaybe":
        return f"SFreeMaybe (z {VAR_ID[st[1]]})"
    return f"SLeave (z {BLOCK_ID[LOCAL]})"


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--count", type=int, default=48)
    ap.add_argument("--seed", type=int, default=42)
    a = ap.parse_args(argv)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(a.seed)
    meta = []
    ml = [
        "(* Generated by seeded_programs.py: Part C programs as EvaGlue_core stmt lists. *)",
        "let z = Z.of_int",
        "open Eva_glue_core_rocq",
        "let programs = [",
    ]
    for i in range(a.count):
        want = CLASSES[i % len(CLASSES)]
        name = f"prog{i:02d}"
        stmts, use_scope, x, n_dang, n_paths, n_heap = gen_program(rng, want, i)
        src, read_line = render_c(name, stmts, use_scope, x, want)
        (out / f"{name}.c").write_text(src, encoding="ascii", newline="\n")
        live0 = [10, 11, 20] + [HEAP_BASE + k for k in range(n_heap)]
        ml.append(
            f"  ({json.dumps(name)}, [ {'; '.join(ml_stmt(s, {}) for s in stmts)} ],\n"
            f"   [ {{ cvars = []; clive = [ {'; '.join(f'z {b}' for b in live0)} ] }} ], z {VAR_ID[x]});"
        )
        meta.append({
            "name": name,
            "class": want,
            "family": family(stmts, use_scope),
            "statements": len(stmts),
            "read_line": read_line,
            "read_var": x,
            "paths": n_paths,
            "dangling_paths": n_dang,
            "ub_reachable": n_dang > 0,
            "ub_on_every_path": n_dang == n_paths,
            "stmts": [list(s) for s in stmts],
        })
    ml.append("]")
    (out / "partc_corpus.ml").write_text("\n".join(ml) + "\n", encoding="ascii", newline="\n")
    (out / "partc_meta.json").write_text(json.dumps(meta, indent=1) + "\n", encoding="ascii", newline="\n")
    print(f"[seeded] {len(meta)} programs, seed {a.seed}: "
          f"{sum(m['ub_reachable'] for m in meta)} with a reachable dangling read, "
          f"{sum(m['ub_on_every_path'] for m in meta)} on every path")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
