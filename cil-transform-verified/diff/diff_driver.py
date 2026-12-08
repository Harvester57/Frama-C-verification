#!/usr/bin/env python3
"""Differential driver for CilTransform_core (run_diff.sh).

Subcommands (all offline, inside the Docker images named by run_diff.sh):

  live    --build DIR --live-dir DIR --oracle FILE --jobs N --seed N
          [framac-dropin-src:local] Part A truth check of the gcc oracle
          output, Part B live reproducers and controls, Part C seeded
          programs (4-way: native gcc / clang vs frama-c -print -ocode
          recompiled with gcc / clang; plus the probe corpus diff/probes/,
          expectations in PROBE_EXPECT), Part D live shapes (-print
          structure and recompiled values); writes DIR/live.json and the
          Part D shape list DIR/d_shapes.txt for the native harness.
  mutants --ml FILE --out DIR
          writes the Part E mutants of the extracted OCaml (mut_<name>.ml).
  report  --build DIR --out FILE [--e-out FILE --d-model FILE --mutants DIR]
          [cil-transform-rocq:local] compares the live data with the
          extracted models (Part D) and the harness records with the
          independent Python reference (Part E), writes diff_report.json.

Hook points: Part D live side = live_d() / gen_d(); Part D comparison =
part_d(); Part E reference = check_e_line() / part_e(); mutants = MUTANTS.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_c99_oracle import SWITCH_TABLES  # noqa: E402
from seeded_programs import corpus_sha256, generate_programs  # noqa: E402

FRAMAC_SRC = Path(os.environ.get("DIFF_FRAMAC_SRC", "/home/opam/frama-c"))
FRAMAC_COMMIT = "438c6df4c2"
PART_C_PROGRAMS = 60
WP = ["-wp-cache", "none", "-wp-timeout", "10", "-wp-par", "1"]
CABS2CIL = "src/kernel/internals/typing/cabs2cil.ml"
CFG = "src/kernel/internals/typing/cfg.ml"
UNFOLD = "src/kernel/internals/typing/unfold_loops.ml"
INLINE = "src/kernel/services/ast_transformations/inline.ml"
CSF = "src/kernel/services/ast_transformations/contract_special_float.ml"

Json = dict[str, Any]


# ---------------------------------------------------------------------------
# Part B: the live defect table (append new entries here)
# ---------------------------------------------------------------------------


def fc(file: str, opts: list[str], present: list[str] | None = None, absent: list[str] | None = None) -> Json:
    """A frama-c run (`frama-c FILE OPTS -then -report`) with expectations on
    its whitespace-flattened output."""
    return {"kind": "framac", "file": file, "opts": opts, "present": present or [], "absent": absent or []}


def rc(
    file: str,
    opts: list[str],
    native: str,
    printed: str | None,
    print_present: list[str] | None = None,
    present: list[str] | None = None,
    framac_rc: int = 0,
) -> Json:
    """A recompilation run: gcc / clang on FILE must print `native`;
    `frama-c FILE OPTS -print -ocode` recompiled with gcc / clang must print
    `printed` (None: the printed code does not compile)."""
    return {
        "kind": "recompile",
        "file": file,
        "opts": opts,
        "native": native,
        "printed": printed,
        "print_present": print_present or [],
        "present": present or [],
        "framac_rc": framac_rc,
    }


def B(stem: str) -> str:
    return f"bug_{stem}.c"


def C(stem: str) -> str:
    return f"ctl_{stem}.c"


VALID = r"\[\s*Valid\s*\]"
UNPROVED = r"\[\s*-\s*\]"
EVA_ASSERT_INVALID = r"Assertions\s+0 valid\s+0 unknown\s+1 invalid\s+1 total"
EVA_ASSERT_VALID = r"Assertions\s+1 valid\s+0 unknown\s+0 invalid\s+1 total"

LIVE_DEFECTS: list[Json] = [
    {
        "stem": "cond_assign_tresult",
        "issue": 243,
        "class": "soundness",
        "upstream_lines": [f"{CABS2CIL}:6214", f"{CABS2CIL}:7342-7365", f"{CABS2CIL}:5472-5490"],
        "signatures": [
            (CABS2CIL, 6210, 6218, r"doExp local_env CNoConst e2 \(ASet \(not needsTemp, tmplv,  r1, lvt\)\)"),
            (CABS2CIL, 7342, 7365, r"finishExp ~newWhat:\(ASet\(is_real,lv,r,lvt\)\)"),
            (CABS2CIL, 5472, 5490, r"let \(t'', e''\) = castTo t' lvt e' in"),
        ],
        "observed": "x = c ? -1 : 0u with long long x: frama-c -print recompiles to -1 (native 4294967295); "
        "Eva reports the true assertion x == 4294967295 invalid",
        "expected": "C99 6.5.15p5: the conditional has type unsigned int, x == 4294967295 (Eva: unknown, c volatile)",
        "bug": [
            rc(B("cond_assign_tresult"), [], r"^4294967295 4294967295\.0$", r"^-1 -1\.0$"),
            fc(B("cond_assign_tresult"), ["-eva"], [EVA_ASSERT_INVALID]),
        ],
        "ctl": [
            rc(C("cond_assign_tresult"), [], r"^4294967295 4294967295\.0$", r"^4294967295 4294967295\.0$"),
            fc(
                C("cond_assign_tresult"),
                ["-eva"],
                [r"Assertions\s+0 valid\s+1 unknown\s+0 invalid"],
                ["got status invalid"],
            ),
        ],
    },
    {
        "stem": "bool_call_collapse",
        "issue": 244,
        "class": "soundness",
        "upstream_lines": [f"{CABS2CIL}:3366-3378", f"{CABS2CIL}:7105-7113"],
        "signatures": [
            (CABS2CIL, 3366, 3378, r"Cil\.bitsSizeOfBitfield tlv = Cil\.bitsSizeOf tf"),
            (CABS2CIL, 7105, 7113, r"when \(allow_return_collapse ~tf:resType' ~tlv:vtype\)"),
        ],
        "observed": "b1 = g() (_Bool b1, g returns unsigned char 2) is collapsed: Eva stores 2 and reports the "
        "true assertion b1 == 1 invalid",
        "expected": "C99 6.3.1.2: b1 == 1 (valid)",
        "bug": [
            fc(B("bool_call_collapse"), ["-eva"], [EVA_ASSERT_INVALID]),
            rc(B("bool_call_collapse"), [], r"^1$", r"^1$", [r"b1 = \(_Bool\)g\(\);"]),
        ],
        "ctl": [
            fc(C("bool_call_collapse"), ["-eva", "-no-collapse-call-cast"], [EVA_ASSERT_VALID]),
            rc(C("bool_call_collapse"), ["-no-collapse-call-cast"], r"^1$", r"^1$", [r"tmp = g\(\);"]),
        ],
    },
    {
        "stem": "simplify_cfg_default",
        "issue": 245,
        "class": "soundness",
        "upstream_lines": [f"{CFG}:547-551", f"{CFG}:559-590"],
        "signatures": [
            (CFG, 547, 551, r"\| \(Default\(_\) :: _\), _ -> 1"),
            (CFG, 559, 590, r"\| Default\(dl\) :: lab_tl ->"),
        ],
        "observed": "-simplify-cfg on case 1: default: ... case 2: dispatches f(2) to default (recompiled 10, "
        "native 20); Eva validates the false assertion r == 10 and misses the division by zero",
        "expected": "C99 6.8.4.2: f(2) == 20; Eva: assertion invalid, division by zero alarm",
        "bug": [
            rc(B("simplify_cfg_default"), ["-simplify-cfg"], r"^10 20 10 0$", r"^10 10 10 0$"),
            fc(B("simplify_cfg_default"), ["-simplify-cfg", "-eva"], [EVA_ASSERT_VALID, r"0 alarms generated"]),
        ],
        "ctl": [
            rc(C("simplify_cfg_default"), ["-simplify-cfg"], r"^10 20 10 0$", r"^10 20 10 0$"),
            fc(C("simplify_cfg_default"), ["-simplify-cfg", "-eva"], [r"division by zero", r"1 alarm generated"]),
            rc(B("simplify_cfg_default"), [], r"^10 20 10 0$", r"^10 20 10 0$"),
            fc(B("simplify_cfg_default"), ["-eva"], [r"division by zero", r"1 alarm generated"]),
        ],
    },
    {
        "stem": "ulevel_residual_loopentry",
        "issue": 246,
        "class": "soundness",
        "upstream_lines": [f"{UNFOLD}:259-272", f"{UNFOLD}:645-648"],
        "signatures": [
            (UNFOLD, 259, 272, r"BuiltinLabel LoopEntry -> Cil\.ChangeTo \(StmtLabel \(ref loop_entry\)\)"),
            (UNFOLD, 645, 648, r"List\.iter \(update_loop_entry"),
        ],
        "observed": "-ulevel 2 -wp proves assert \\at(x, LoopEntry) == 2 (false at x == 2, LoopEntry x == 0)",
        "expected": "the assertion is not provable (WP without -ulevel leaves it unproved)",
        "bug": [
            fc(
                B("ulevel_residual_loopentry"),
                ["-ulevel", "2", "-wp", *WP],
                [VALID + r" Assertion 'entry'"],
                [UNPROVED + r" Assertion 'entry'"],
            ),
        ],
        "ctl": [
            fc(
                C("ulevel_residual_loopentry"),
                ["-wp", *WP],
                [UNPROVED + r" Assertion 'entry'"],
                [VALID + r" Assertion 'entry'"],
            ),
        ],
    },
    {
        "stem": "inline_pre_label",
        "issue": 247,
        "class": "soundness",
        "upstream_lines": [f"{INLINE}:56-158"],
        "signatures": [(INLINE, 56, 158, r"let spec' = Visitor\.visitFramacFunspec self spec in")],
        "observed": "-inline-calls f -eva validates assert \\at(g, Pre) == 0 inside f (g == 5 at the call)",
        "expected": "\\at(g, Pre) denotes the pre-state of f: the assertion is invalid",
        "bug": [
            fc(B("inline_pre_label"), ["-inline-calls", "f", "-eva"], [VALID + r" Assertion 'pre'", EVA_ASSERT_VALID])
        ],
        "ctl": [fc(C("inline_pre_label"), ["-eva"], [r"assertion 'pre' got status invalid"])],
    },
    {
        "stem": "special_float_negated_requires",
        "issue": 248,
        "class": "soundness",
        "upstream_lines": [f"{CSF}:42-49", f"{CSF}:93-102"],
        "signatures": [
            (CSF, 42, 49, r"\(bhv\.b_requires @ bhv\.b_assumes\)"),
            (CSF, 93, 102, r"List\.map negate_behavior_preconds disabled"),
        ],
        "observed": "default -warn-special-float: the call f(-20.0) violating requires x > -10 of behavior nan "
        "gets the valid precondition not_nan",
        "expected": "the removed behavior becomes requires !(x < 0): the precondition is invalid",
        "bug": [
            fc(
                B("special_float_negated_requires"),
                ["-eva"],
                [r"Preconditions\s+1 valid\s+0 unknown\s+0 invalid", VALID + r" Pre-condition 'not_nan'"],
            ),
        ],
        "ctl": [
            fc(
                C("special_float_negated_requires"),
                ["-warn-special-float", "none", "-eva"],
                [r"behavior nan: precondition got status invalid"],
            ),
        ],
    },
    {
        "stem": "special_float_merge_assigns",
        "issue": 249,
        "class": "soundness",
        "upstream_lines": [f"{CSF}:80-88"],
        "signatures": [(CSF, 80, 88, r"then default\.b_assigns <- bhv\.b_assigns")],
        "observed": "default -warn-special-float: WP proves f (6 / 6) although f writes g for x >= 0 under "
        "default assigns \\nothing",
        "expected": "the assigns \\nothing of the default behavior is not provable",
        "bug": [fc(B("special_float_merge_assigns"), ["-wp", *WP], [r"Proved goals:\s+6 / 6", VALID + r" Assigns \("])],
        "ctl": [
            fc(
                C("special_float_merge_assigns"),
                ["-warn-special-float", "none", "-wp", *WP],
                [UNPROVED + r" Assigns nothing"],
                [VALID + r" Assigns nothing"],
            ),
        ],
    },
    {
        "stem": "ulevel_invariant_residual_only",
        "issue": 250,
        "class": "soundness",
        "upstream_lines": [f"{UNFOLD}:603-609"],
        "signatures": [(UNFOLD, 603, 609, r"loop annotations are kept into the remaining loops")],
        "observed": "-ulevel 2 -eva validates loop invariant x >= 2, false at loop entry",
        "expected": "the invariant is invalid at loop entry (x == 0)",
        "bug": [
            fc(
                B("ulevel_invariant_residual_only"),
                ["-ulevel", "2", "-eva"],
                [VALID + r" Invariant 'inv'"],
                [r"got status invalid"],
            )
        ],
        "ctl": [fc(C("ulevel_invariant_residual_only"), ["-eva"], [r"loop invariant 'inv' got status invalid"])],
    },
    {
        "stem": "ulevel_copy_name_capture",
        "issue": 251,
        "class": "printed code",
        "upstream_lines": [f"{UNFOLD}:87-100"],
        "signatures": [(UNFOLD, 87, 100, r"let name = vi\.vname \^ \"_unfold_\" \^")],
        "observed": "-ulevel 3 -print renames the loop local x to x_unfold_k, capturing user variables: "
        "recompiled 5905, native 6303",
        "expected": "fresh copy names: the printed code prints 6303",
        "bug": [rc(B("ulevel_copy_name_capture"), ["-ulevel", "3"], r"^6303$", r"^5905$", [r"\bx_unfold_\d+ = i;"])],
        "ctl": [rc(C("ulevel_copy_name_capture"), [], r"^6303$", r"^6303$")],
    },
    {
        "stem": "ulevel_goto_loop_label",
        "issue": 252,
        "class": "printed code",
        "upstream_lines": [f"{UNFOLD}:376", f"{UNFOLD}:529-552", f"{UNFOLD}:653-657"],
        "signatures": [
            (UNFOLD, 376, 376, r"\| Goto \(stmt_ref, loc\) -> Goto \(ref !stmt_ref, loc\)"),
            (UNFOLD, 529, 552, r"Cil_datatype\.Stmt\.Hashtbl\.find moved_labels !sref"),
            (UNFOLD, 653, 657, r"Cil_datatype\.Stmt\.Hashtbl\.add moved_labels sloop snew"),
        ],
        "observed": "-ulevel 3 -print copies goto L (L labels the loop) with a dangling target: internal error "
        "(exit 4), printed goto __invalid_label, the printed code does not compile",
        "expected": "the copied gotos target the moved label: the printed code prints 5 7",
        "bug": [
            rc(
                B("ulevel_goto_loop_label"),
                ["-ulevel", "3"],
                r"^5 7$",
                None,
                [r"goto __invalid_label;"],
                [r"Cannot find label for target of goto"],
                framac_rc=4,
            ),
        ],
        "ctl": [rc(C("ulevel_goto_loop_label"), [], r"^5 7$", r"^5 7$")],
    },
    {
        "stem": "inline_requires_dropped",
        "issue": 253,
        "class": "soundness",
        "upstream_lines": [f"{INLINE}:113-116"],
        "signatures": [(INLINE, 113, 116, r"Logic_const\.new_code_annotation \(AStmtSpec\(\[\],spec'\)\)")],
        "observed": "-inline-calls dv drops the requires d != 0 of the inlined callee: Eva 0 preconditions and "
        "100% proven, WP 6 / 6, for the call dv(7, 0)",
        "expected": "the call dv(7, 0) violates requires d != 0 (Eva invalid precondition, WP unproved)",
        "bug": [
            fc(
                B("inline_requires_dropped"),
                ["-inline-calls", "dv", "-eva"],
                [
                    r"Preconditions\s+0 valid\s+0 unknown\s+0 invalid\s+0 total",
                    r"100% of the logical properties reached have been proven",
                ],
            ),
            fc(B("inline_requires_dropped"), ["-inline-calls", "dv", "-wp", *WP], [r"Proved goals:\s+6 / 6"]),
        ],
        "ctl": [
            fc(C("inline_requires_dropped"), ["-eva"], [r"function dv: precondition got status invalid"]),
            fc(
                C("inline_requires_dropped"),
                ["-wp", *WP],
                [r"\[Unknown\]\s+typed_main_call_dv_requires", r"Proved goals:\s+6 / 7"],
            ),
        ],
    },
]

# Part C option sets ({helpers}: the program's non-recursive helpers)
OPTSETS: list[tuple[str, list[str]]] = [
    ("base", []),
    ("ulevel1", ["-ulevel", "1"]),
    ("ulevel2", ["-ulevel", "2"]),
    ("ulevel3", ["-ulevel", "3"]),
    ("simplify_cfg", ["-simplify-cfg"]),
    ("inline", ["-inline-calls", "{helpers}"]),
    ("combined", ["-ulevel", "2", "-simplify-cfg", "-inline-calls", "{helpers}"]),
]


# ---------------------------------------------------------------------------
# Independent Python reference of the C99 integer semantics (x86_64, LP64)
# ---------------------------------------------------------------------------

KB: dict[str, tuple[int, bool, int]] = {
    "bool": (1, False, 0),
    "char": (8, True, 1),
    "uchar": (8, False, 1),
    "short": (16, True, 2),
    "ushort": (16, False, 2),
    "int": (32, True, 3),
    "uint": (32, False, 3),
    "long": (64, True, 4),
    "ulong": (64, False, 4),
}
ORACLE_NAMES = {"schar": "char", "llong": "long", "ullong": "ulong"}


def mk(name: str) -> str:
    """normalise an oracle / model kind name (bf_s7 -> bfs7, llong -> long)"""
    if name.startswith("bf_"):
        return "bf" + name[3:]
    return ORACLE_NAMES.get(name, name)


def kinfo(k: str) -> tuple[int, bool, int]:
    if k in KB:
        return KB[k]
    w = max(1, min(64, int(k[3:])))
    return (w, k[2] == "s", 3 if w <= 32 else 4)


def rng(k: str) -> tuple[int, int]:
    if k == "bool":
        return 0, 1
    w, s, _ = kinfo(k)
    return (-(2 ** (w - 1)), 2 ** (w - 1) - 1) if s else (0, 2**w - 1)


def conv(k: str, v: int) -> int:
    if k == "bool":
        return 0 if v == 0 else 1
    w, s, _ = kinfo(k)
    m = v % (2**w)
    return m - 2**w if s and m >= 2 ** (w - 1) else m


def promote(k: str) -> str:
    """integer promotions; bit-fields wider than int promote to their
    width-sized long type (gcc)"""
    w, s, r = kinfo(k)
    if k in KB:
        return "int" if r < 3 else k
    if w < 32:
        return "int"
    if w == 32:
        return "int" if s else "uint"
    return "long" if s else "ulong"


def uac(a: str, b: str) -> str:
    a, b = promote(a), promote(b)
    if a == b:
        return a
    (_, sa, ra), (_, sb, rb) = kinfo(a), kinfo(b)
    if sa == sb:
        return a if ra > rb else b
    u, s = (a, b) if not sa else (b, a)
    if kinfo(u)[2] >= kinfo(s)[2]:
        return u
    if kinfo(s)[0] > kinfo(u)[0]:
        return s
    return {"int": "uint", "long": "ulong"}[s]


def tdiv(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def fits(k: str, v: int) -> bool:
    lo, hi = rng(k)
    return lo <= v <= hi


CMP = {"lt", "le", "gt", "ge", "eq", "ne"}


def c_binop(o: str, k1: str, a: int, k2: str, b: int) -> tuple[int, str] | None:
    """C99 6.5.5-6.5.14 on values a : k1, b : k2 (None: undefined)"""
    r: Any
    if o in ("shl", "shr"):
        k = promote(k1)
        x = conv(k, a)
        b = conv(promote(k2), b)
        w, s, _ = kinfo(k)
        if b < 0 or b >= w:
            return None
        if o == "shr":
            return x >> b, k
        if s:
            if x < 0 or not fits(k, x << b):
                return None
            return x << b, k
        return conv(k, x << b), k
    k = uac(k1, k2)
    x, y = conv(k, a), conv(k, b)
    s = kinfo(k)[1]
    if o in CMP:
        r = {"lt": x < y, "le": x <= y, "gt": x > y, "ge": x >= y, "eq": x == y, "ne": x != y}[o]
        return int(r), "int"
    if o in ("div", "mod"):
        if y == 0:
            return None
        q = tdiv(x, y)
        if s and not fits(k, q):
            return None
        return (q if o == "div" else x - q * y), k
    if o in ("and", "or", "xor"):
        r = {"and": x & y, "or": x | y, "xor": x ^ y}[o]
        return conv(k, r), k
    r = {"add": x + y, "sub": x - y, "mul": x * y}[o]
    if s:
        return (r, k) if fits(k, r) else None
    return conv(k, r), k


# ---------------------------------------------------------------------------
# process helpers
# ---------------------------------------------------------------------------


def run_cmd(
    cmd: list[str], cwd: Path | None = None, timeout: int = 600, env: dict[str, str] | None = None
) -> tuple[int, str]:
    e = dict(os.environ)
    if env:
        e.update(env)
    try:
        p = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
            errors="replace",
            env=e,
        )
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def flat(s: str) -> str:
    return re.sub(r"\s+", " ", s)


def build_run(cc: str, src: Path, binp: Path, extra: list[str] | None = None, timeout: int = 30) -> tuple[bool, str]:
    """build src with cc -O0 -w and run it; (built, stdout + exit status)"""
    rcode, log = run_cmd([cc, "-O0", "-w", *(extra or []), str(src), "-o", str(binp), "-lm"], timeout=300)
    if rcode != 0:
        return False, "BUILD FAILED: " + log[-400:]
    rcode, out = run_cmd([str(binp)], timeout=timeout)
    return True, out + f"EXIT {rcode}"


def ubsan_clean(src: Path, binp: Path) -> bool:
    ok, out = build_run("gcc", src, binp, ["-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"], timeout=60)
    return ok and "runtime error" not in out and out.endswith("EXIT 0")


def framac_print(src: list[Path], opts: list[str], out_c: Path, timeout: int = 600) -> tuple[int, str]:
    return run_cmd(["frama-c", *map(str, src), *opts, "-print", "-no-unicode", "-ocode", str(out_c)], timeout=timeout)


def stdout_only(out: str) -> str:
    return out.rsplit("EXIT", 1)[0].strip()


# ---------------------------------------------------------------------------
# Part A: oracle records vs the Python reference
# ---------------------------------------------------------------------------


def sw_truth(table: list[tuple[list[tuple[object, ...]], int, bool]], x: int) -> int:
    start = None
    for i, (labels, _, _) in enumerate(table):
        for lab in labels:
            if (lab[0] == "case" and lab[1] == x) or (lab[0] == "range" and int(str(lab[1])) <= x <= int(str(lab[2]))):
                start = i
    if start is None:
        for i, (labels, _, _) in enumerate(table):
            if any(lab[0] == "default" for lab in labels):
                start = i
    r = 1
    if start is None:
        return r
    for _, delta, brk in table[start:]:
        r = r * 3 + delta
        if brk:
            break
    return r


CASG_OP = {
    "add": "add",
    "sub": "sub",
    "mul": "mul",
    "div": "div",
    "mod": "mod",
    "and": "and",
    "or": "or",
    "xor": "xor",
    "shl": "shl",
    "shr": "shr",
}


def oracle_truth(parts: list[str]) -> tuple[str, int | None, int]:
    """(record kind, expected value, printed value) of one oracle record"""
    tag = parts[0]
    if tag == "COND":
        lk, t2, t3 = mk(parts[1]), mk(parts[2]), mk(parts[3])
        c, v2, v3, r = (int(x) for x in parts[4:8])
        ct = uac(t2, t3)
        return tag, conv(lk, conv(ct, v2 if c else v3)), r
    if tag == "BOOL":
        return tag, conv("bool", int(parts[3])), int(parts[4])
    if tag == "CASG":
        k, rk, op = mk(parts[1]), mk(parts[2]), parts[3]
        x, v, r = int(parts[4]), int(parts[5]), int(parts[6])
        res = c_binop(CASG_OP[op], k, x, rk, v)
        return tag, None if res is None else conv(k, res[0]), r
    if tag == "INC":
        k, op = mk(parts[1]), parts[2]
        x, e, r = int(parts[3]), int(parts[4]), int(parts[5])
        d = 1 if op.endswith("inc") else -1
        res = c_binop("add", k, x, "int", d)
        nx = None if res is None else conv(k, res[0])
        if nx is None:
            return tag, None, r
        ev = x if op.startswith("post") else nx
        # e is printed as (unsigned long long) for 64-bit unsigned kinds, else (long long)
        w, s, _ = kinfo(k)
        exp_e = conv("ulong", ev) if (not s and w == 64) else ev
        if exp_e != e:
            return tag, None, r
        return tag, nx, r
    if tag == "SW":
        return tag, sw_truth(SWITCH_TABLES[int(parts[1])], int(parts[2])), int(parts[3])
    raise ValueError(tag)


def part_a(oracle: Path, byte_identical_4way: bool = False, sanitizer_clean: bool = False) -> Json:
    counts: dict[str, int] = {}
    bad: list[str] = []
    for line in oracle.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        tag, exp, got = oracle_truth(parts)
        counts[tag] = counts.get(tag, 0) + 1
        if exp is None or exp != got:
            bad.append(line)
    total = sum(counts.values())
    passed = (
        not bad
        and byte_identical_4way
        and sanitizer_clean
        and total >= 40000
        and all(counts.get(t, 0) > 0 for t in ("COND", "BOOL", "CASG", "INC", "SW"))
    )
    return {
        "part": "A_c99_oracle",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2", "gcc ASan+UBSan"],
        "byte_identical_4way": byte_identical_4way,
        "sanitizer_clean": sanitizer_clean,
        "records": total,
        "record_counts": dict(sorted(counts.items())),
        "python_truth_agrees": total - len(bad),
        "python_truth_mismatches": bad[:20],
    }


# ---------------------------------------------------------------------------
# Part B: live reproducers and controls
# ---------------------------------------------------------------------------


def check_signatures(sigs: list[tuple[str, int, int, str]]) -> list[Json]:
    out: list[Json] = []
    for rel, lo, hi, pat in sigs:
        f = FRAMAC_SRC / rel
        if not f.exists():
            out.append({"file": rel, "lines": f"{lo}-{hi}", "regex": pat, "found": None})
            continue
        lines = f.read_text(encoding="utf-8", errors="replace").splitlines()[lo - 1 : hi]
        out.append(
            {"file": rel, "lines": f"{lo}-{hi}", "regex": pat, "found": re.search(pat, "\n".join(lines)) is not None}
        )
    return out


def one_run(spec: Json, live_dir: Path, work: Path) -> Json:
    src = work / spec["file"]
    if not src.exists():
        shutil.copy(live_dir / spec["file"], src)
    tag = re.sub(r"[^A-Za-z0-9]+", "_", spec["file"] + "_" + "_".join(spec["opts"]))
    res: Json = {"kind": spec["kind"], "file": f"live/{spec['file']}", "options": spec["opts"]}
    checks: list[tuple[str, bool]] = []
    if spec["kind"] == "framac":
        code, out = run_cmd(["frama-c", str(src), *spec["opts"], "-then", "-report"], cwd=work, timeout=900)
        (work / f"{tag}.log").write_text(out, encoding="utf-8")
        text = flat(out)
        for p in spec["present"]:
            checks.append((f"present {p}", re.search(p, text) is not None))
        for p in spec["absent"]:
            checks.append((f"absent {p}", re.search(p, text) is None))
        res["framac_rc"] = code
        res["key_lines"] = [
            ln.strip()
            for ln in out.splitlines()
            if re.search(
                r"got (final )?status|Proved goals|Assertions\s|Preconditions\s|alarms? generated|"
                r"Assertion '|Invariant '|Assigns|Pre-condition|typed_\w+ \(|"
                r"Statement specifications not yet supported",
                ln,
            )
        ][:24]
        proved = re.search(r"Proved goals:\s+(\d+) / (\d+)", out)
        if proved:
            res["proved_goals"] = [int(proved.group(1)), int(proved.group(2))]
        exp_rc = spec.get("framac_rc", 0)
        checks.append((f"frama-c exit {exp_rc}", code == exp_rc))
    else:
        nat = {cc: build_run(cc, src, work / f"{tag}_n_{cc}") for cc in ("gcc", "clang")}
        res["native"] = {cc: stdout_only(o) for cc, (_, o) in nat.items()}
        for cc, (ok, o) in nat.items():
            checks.append(
                (f"native {cc} {spec['native']}", ok and re.search(spec["native"], stdout_only(o), re.M) is not None)
            )
        res["native_ubsan_clean"] = ubsan_clean(src, work / f"{tag}_ubsan")
        checks.append(("native gcc UBSan clean", res["native_ubsan_clean"]))
        out_c = work / f"{tag}_printed.c"
        code, log = framac_print([src], spec["opts"], out_c)
        res["framac_rc"] = code
        checks.append((f"frama-c exit {spec['framac_rc']}", code == spec["framac_rc"]))
        for p in spec["present"]:
            checks.append((f"frama-c output {p}", re.search(p, flat(log)) is not None))
        printed = out_c.read_text(encoding="utf-8", errors="replace") if out_c.exists() else ""
        for p in spec["print_present"]:
            checks.append((f"printed {p}", re.search(p, printed) is not None))
        rec = {cc: build_run(cc, out_c, work / f"{tag}_p_{cc}") for cc in ("gcc", "clang")} if printed else {}
        res["recompiled"] = {cc: (stdout_only(o) if ok else "BUILD FAILED") for cc, (ok, o) in rec.items()}
        for cc in ("gcc", "clang"):
            ok, o = rec.get(cc, (False, ""))
            if spec["printed"] is None:
                checks.append((f"printed code rejected by {cc}", bool(printed) and not ok))
            else:
                checks.append(
                    (
                        f"recompiled {cc} {spec['printed']}",
                        ok and re.search(spec["printed"], stdout_only(o), re.M) is not None,
                    )
                )
    res["checks"] = [{"check": c, "holds": h} for c, h in checks]
    res["holds"] = all(h for _, h in checks)
    return res


def live_b(live_dir: Path, build: Path, jobs: int) -> list[Json]:
    jobs_list: list[tuple[int, str, int, Json]] = []
    for di, d in enumerate(LIVE_DEFECTS):
        for role in ("bug", "ctl"):
            for ri, spec in enumerate(d[role]):
                jobs_list.append((di, role, ri, spec))

    def go(j: tuple[int, str, int, Json]) -> tuple[int, str, int, Json]:
        di, role, ri, spec = j
        work = build / "live" / LIVE_DEFECTS[di]["stem"] / f"{role}{ri}"
        work.mkdir(parents=True, exist_ok=True)
        return di, role, ri, one_run(spec, live_dir, work)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(go, jobs_list))
    out = []
    for di, d in enumerate(LIVE_DEFECTS):
        bug = [r for (i, role, _, r) in results if i == di and role == "bug"]
        ctl = [r for (i, role, _, r) in results if i == di and role == "ctl"]
        sigs = check_signatures(d["signatures"])
        out.append(
            {
                "id": f"bug_{d['stem']}",
                "stem": d["stem"],
                "issue": d["issue"],
                "github_issue": d["issue"],
                "class": d["class"],
                "upstream_lines": d["upstream_lines"],
                "upstream_signatures": sigs,
                "signatures_ok": all(s["found"] is True for s in sigs),
                "reproducers": sorted({f"live/{s['file']}" for s in d["bug"]}),
                "controls": sorted({f"live/{s['file']}" for s in d["ctl"]}),
                "options": {
                    "bug": [" ".join(s["opts"]) or "(default)" for s in d["bug"]],
                    "ctl": [" ".join(s["opts"]) or "(default)" for s in d["ctl"]],
                },
                "observed": d["observed"],
                "expected": d["expected"],
                "bug_runs": bug,
                "ctl_runs": ctl,
                "reproduced_live": bool(bug) and all(r["holds"] for r in bug),
                "control_agrees": bool(ctl) and all(r["holds"] for r in ctl),
            }
        )
    return out


def part_b(b: list[Json]) -> Json:
    passed = len(b) == len(LIVE_DEFECTS) and all(
        x["reproduced_live"] and x["control_agrees"] and x["signatures_ok"] for x in b
    )
    return {
        "part": "B_live_reproducers",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "defects": len(b),
        "reproducers": sum(len(x["bug_runs"]) for x in b),
        "reproducer_runs_confirmed": sum(1 for x in b for r in x["bug_runs"] if r["holds"]),
        "controls": sum(len(x["ctl_runs"]) for x in b),
        "control_runs_agree": sum(1 for x in b for r in x["ctl_runs"] if r["holds"]),
        "signatures_checked": sum(len(x["upstream_signatures"]) for x in b),
        "signatures_found": sum(1 for x in b for s in x["upstream_signatures"] if s["found"]),
    }


# ---------------------------------------------------------------------------
# Part C: seeded programs, 4-way
# ---------------------------------------------------------------------------


def attribute_c(source: str, optset: str, status: str) -> str | None:
    """Attribute a live Part C mismatch to a confirmed defect, or None."""
    if optset in ("ulevel1", "ulevel2", "ulevel3", "combined"):
        if "_unfold_" in source:
            return "bug_ulevel_copy_name_capture"
        if re.search(r"\bgoto\b", source):
            return "bug_ulevel_goto_loop_label"
    if optset in ("simplify_cfg", "combined") and re.search(r"case [^:;]+:\s*(?:\w+:\s*)*default:", source):
        return "bug_simplify_cfg_default"
    if optset in ("inline", "combined") and "/*@" in source:
        return "bug_inline_requires_dropped"
    return None


def live_c(corpus: Path, build: Path, seed: int, jobs: int) -> Json:
    progs = generate_programs(seed, PART_C_PROGRAMS)
    corpus.mkdir(parents=True, exist_ok=True)
    for p in progs:
        (corpus / f"{p.name}.c").write_text(p.source, encoding="utf-8", newline="\n")
    natives: dict[str, Json] = {}

    def nat(p: Any) -> tuple[str, Json]:
        work = build / "seeded" / p.name
        work.mkdir(parents=True, exist_ok=True)
        src = corpus / f"{p.name}.c"
        g = build_run("gcc", src, work / "n_gcc")
        c = build_run("clang", src, work / "n_clang")
        g2 = build_run("gcc", src, work / "n_gcc_o2", ["-O2"])
        return p.name, {
            "gcc": g[1],
            "clang": c[1],
            "gcc_O2": g2[1],
            "built": g[0] and c[0] and g2[0],
            "ubsan_clean": ubsan_clean(src, work / "ubsan"),
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        natives = dict(ex.map(nat, progs))
    tasks = [(p, name, opts) for p in progs for name, opts in OPTSETS]

    def one(t: tuple[Any, str, list[str]]) -> Json:
        p, name, opts = t
        work = build / "seeded" / p.name / name
        work.mkdir(parents=True, exist_ok=True)
        if "{helpers}" in opts and not p.helpers:
            if name == "inline":
                return {"program": p.name, "optset": name, "status": "skipped_no_helpers"}
            opts = [o for o in opts if o not in ("-inline-calls", "{helpers}")]
        opts = [o.replace("{helpers}", ",".join(p.helpers)) for o in opts]
        out_c = work / "printed.c"
        code, log = framac_print([corpus / f"{p.name}.c"], opts, out_c, timeout=900)
        n = natives[p.name]
        rec: Json = {"program": p.name, "optset": name, "options": opts, "framac_rc": code}
        if code != 0 or not out_c.exists():
            rec["status"] = "framac_failed"
            rec["detail"] = log[-600:]
            return rec
        g = build_run("gcc", out_c, work / "p_gcc")
        c = build_run("clang", out_c, work / "p_clang")
        if not (g[0] and c[0]):
            rec["status"] = "build_failed"
            rec["detail"] = (g[1] if not g[0] else c[1])[-600:]
            return rec
        same = g[1] == n["gcc"] and c[1] == n["gcc"]
        rec["status"] = "agree" if same else "differ"
        if not same:
            rec["native"] = n["gcc"].splitlines()
            rec["printed_gcc"] = g[1].splitlines()
            rec["printed_clang"] = c[1].splitlines()
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        runs = list(ex.map(one, tasks))
    return {
        "seed": seed,
        "corpus_sha256": corpus_sha256(progs),
        "natives": {
            k: {kk: vv for kk, vv in v.items() if kk in ("built", "ubsan_clean")}
            | {"agree": v["gcc"] == v["clang"] == v["gcc_O2"], "output": v["gcc"].splitlines()[-1:]}
            for k, v in natives.items()
        },
        "runs": runs,
        "sources": {p.name: p.source for p in progs},
        "fragments": {p.name: p.fragments for p in progs},
    }


def part_c(c: Json) -> Json:
    nat = c["natives"]
    explained: list[Json] = []
    unexplained: list[Json] = []
    agree = 0
    skipped = 0
    for r in c["runs"]:
        if r["status"] == "agree":
            agree += 1
            continue
        if r["status"].startswith("skipped"):
            skipped += 1
            continue
        d = attribute_c(c["sources"][r["program"]], r["optset"], r["status"])
        item = {
            k: v
            for k, v in r.items()
            if k
            in (
                "program",
                "optset",
                "options",
                "status",
                "framac_rc",
                "detail",
                "native",
                "printed_gcc",
                "printed_clang",
            )
        }
        if d is None:
            unexplained.append(item)
        else:
            explained.append(item | {"defect": d})
    native_ok = all(v["built"] and v["ubsan_clean"] and v["agree"] for v in nat.values())
    frag_counts: dict[str, int] = {}
    for fl in c["fragments"].values():
        for f in fl:
            frag_counts[f] = frag_counts.get(f, 0) + 1
    probes = part_c_probes(c.get("probes"))
    passed = (
        native_ok and not unexplained and len(nat) >= PART_C_PROGRAMS and agree > 0 and probes["unexplained_count"] == 0
    )
    return {
        "part": "C_seeded_four_way",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "seed": c["seed"],
        "corpus_sha256": c["corpus_sha256"],
        "programs": len(nat),
        "fragments": dict(sorted(frag_counts.items())),
        "option_sets": {n: o for n, o in OPTSETS},
        "runs": len(c["runs"]),
        "four_way_agree": agree,
        "skipped": skipped,
        "combined_with_inline": sum(
            1 for r in c["runs"] if r["optset"] == "combined" and "-inline-calls" in r.get("options", [])
        ),
        "combined_without_inline": sum(
            1 for r in c["runs"] if r["optset"] == "combined" and "-inline-calls" not in r.get("options", [])
        ),
        "native_gcc_clang_O2_agree_ubsan_clean": sum(
            1 for v in nat.values() if v["built"] and v["ubsan_clean"] and v["agree"]
        ),
        "live_mismatch_explained_by_confirmed_defect": explained,
        "unexplained": unexplained,
        "unexplained_count": len(unexplained),
        "excluded_shapes": [
            "x = c ? a : b with branch types differing from the result type (cond_assign_tresult)",
            "_Bool lvalue = call returning a 1-byte non-_Bool type (bool_call_collapse)",
            "case k: default: (default not first label; simplify_cfg_default)",
            "ACSL annotations (ulevel_residual_loopentry, inline_pre_label, special_float_*, "
            "ulevel_invariant_residual_only, inline_requires_dropped)",
            "identifiers containing _unfold_ (ulevel_copy_name_capture), goto (ulevel_goto_loop_label)",
        ],
        "probes": probes,
    }


# ---------------------------------------------------------------------------
# Part C probes: the committed hand-written probe corpus (diff/probes/)
# ---------------------------------------------------------------------------

PROBE_FAMILIES: dict[str, str] = {
    "f1": "short-circuit / elvis",
    "f2": "compound assignment / bit-fields",
    "f3": "compound literals",
    "f4": "VLA",
    "f5": "statement expressions / comma",
    "f6": "switch",
    "f7": "loops / goto (-ulevel)",
    "f8": "inline (-inline-calls)",
    "f10": "oneret / rmtmps",
    "f11": "floating-point constants and conversions",
    "f12": "const folding",
    "mf": "multi-TU linking (mergecil)",
}
REQUIRED_PROBE_FAMILIES = ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f10", "f11", "f12", "mf"]

# Named exclusions: the probe is outside the 4-way comparison for a documented
# reason. Each carries the run status it must have and a regex that must match
# the frama-c / recompilation log, so a changed behavior is never silently
# absorbed (a probe that starts to agree is reported as a stale expectation).
PROBE_EXCLUSIONS: dict[str, Json] = {
    "framac_unsupported_multidim_vla": {
        "status": "framac_failed",
        "regex": r"variable length is only supported on the first dimension",
        "reason": "frama-c aborts (unimplemented feature, exit 3) on a VLA in a non-first dimension; "
        "no printed program exists to compare",
    },
    "framac_rejects_side_effect_vla_size": {
        "status": "framac_failed",
        "regex": r"Call to \w+ in constant|Side-effects are not yet supported here",
        "reason": "frama-c rejects (user error) a non-first-dim VLA size or sizeof(VLA) operand with side "
        "effects (note: 1D declaration side-effect f4_vla_size_expr_side1d.c passes); parse rejected by design",
    },
    "framac_rejects_vla_typedef": {
        "status": "framac_failed",
        "regex": r"A type definition cannot be a variable-length array",
        "reason": "frama-c rejects (user error) a block-level VLA typedef; parse rejected by design",
    },
    "printed_va_list_not_recompilable": {
        "status": "build_failed",
        "regex": r"__va_params",
        "reason": "the printed program uses the Frama-C variadic translation (ap = __va_params), which "
        "is meant for the Frama-C libc and is not valid gcc / clang input; not a value mismatch",
    },
    "framac_rejects_multiple_external_definitions": {
        "status": "framac_failed",
        "regex": r"error encountered during linking",
        "reason": "a tentative definition in one TU and an initialized one in another are two external "
        "definitions (C99 6.9p5, undefined); frama-c links strictly and rejects, gcc -fcommon accepts",
    },
}
# probe -> exclusion id (PROBE_EXCLUSIONS) or confirmed live defect id (LIVE_DEFECTS)
PROBE_EXPECT: dict[str, str] = {
    "f4_vla_2d": "framac_unsupported_multidim_vla",
    "f4_vla_ptr_type": "framac_unsupported_multidim_vla",
    "f4_vla_sizeof_side": "framac_unsupported_multidim_vla",
    "f4_vla_sizeof_vla_expr": "framac_unsupported_multidim_vla",
    "f4_vla_size_expr_side": "framac_rejects_side_effect_vla_size",
    "f4_vla_sizeof_side1d": "framac_rejects_side_effect_vla_size",
    "f4_vla_typedef": "framac_rejects_vla_typedef",
    "f8_inl_variadic": "printed_va_list_not_recompilable",
    "f8_noinl_variadic": "printed_va_list_not_recompilable",
    "mf_tentative": "framac_rejects_multiple_external_definitions",
}


def probe_family(name: str) -> str:
    return "mf" if name.startswith("mf_") else name.split("_", 1)[0]


def probe_list(probes: Path) -> list[tuple[str, list[Path], list[list[str]], list[str]]]:
    """(name, sources, option sets, extra cflags) for every probe, sorted; one
    option set per line of NAME.opts (mf_*: DIR/opts), a blank line = no options"""
    out: list[tuple[str, list[Path], list[list[str]], list[str]]] = []
    for c in sorted(probes.glob("*.c")):
        o = c.with_suffix(".opts")
        sets = [ln.split() for ln in o.read_text(encoding="utf-8").splitlines()] if o.exists() else []
        out.append((c.stem, [c], sets or [[]], []))
    for d in sorted(x for x in probes.glob("mf_*") if x.is_dir()):
        o = d / "opts"
        sets = [ln.split() for ln in o.read_text(encoding="utf-8").splitlines()] if o.exists() else []
        out.append((d.name, sorted(d.glob("*.c")), sets or [[]], ["-fcommon"]))
    return out


def probes_sha256(probes: Path) -> str:
    h = hashlib.sha256()
    for f in sorted(x for x in probes.rglob("*") if x.is_file()):
        h.update(f.relative_to(probes).as_posix().encode() + b"\0" + f.read_bytes() + b"\0")
    return h.hexdigest()


def build_run_multi(cc: str, srcs: list[Path], binp: Path, extra: list[str]) -> tuple[bool, str]:
    rcode, log = run_cmd([cc, "-O0", "-w", *extra, *map(str, srcs), "-o", str(binp), "-lm"], timeout=300)
    if rcode != 0:
        return False, "BUILD FAILED: " + log[-1500:]
    rcode, out = run_cmd([str(binp)], timeout=30)
    return True, out + f"EXIT {rcode}"


def ubsan_clean_multi(srcs: list[Path], binp: Path, extra: list[str]) -> bool:
    ok, out = build_run_multi("gcc", srcs, binp, ["-g", "-fsanitize=undefined", "-fno-sanitize-recover=all", *extra])
    return ok and "runtime error" not in out and out.endswith("EXIT 0")


def live_probes(probes: Path, shim: Path, build: Path, jobs: int) -> Json:
    plist = probe_list(probes)
    tasks = [(n, srcs, i, opts, extra) for n, srcs, sets, extra in plist for i, opts in enumerate(sets, 1)]

    def one(t: tuple[str, list[Path], int, list[str], list[str]]) -> Json:
        name, srcs, i, opts, extra = t
        work = build / "probes" / name / f"v{i}"
        work.mkdir(parents=True, exist_ok=True)
        rec: Json = {"probe": name, "family": probe_family(name), "variant": i, "options": opts}
        ng = build_run_multi("gcc", srcs, work / "n_gcc", extra)
        nc = build_run_multi("clang", srcs, work / "n_clang", extra)
        ng2 = build_run_multi("gcc", srcs, work / "n_gcc_o2", ["-O2", *extra])
        rec["native"] = ng[1].splitlines()
        rec["native_o2_agree"] = ng[0] and ng2[0] and ng2[1] == ng[1]
        rec["native_ubsan_clean"] = ubsan_clean_multi(srcs, work / "n_ubsan", extra)
        if not (ng[0] and nc[0]):
            rec["status"] = "native_build_failed"
            rec["detail"] = (ng[1] if not ng[0] else nc[1])[-1500:]
            return rec
        if ng[1] != nc[1]:
            rec["status"] = "native_disagree"
            rec["native_clang"] = nc[1].splitlines()
            return rec
        out_c = work / "printed.c"
        code, log = framac_print(srcs, opts, out_c, timeout=300)
        rec["framac_rc"] = code
        if code != 0 or not out_c.exists():
            rec["status"] = "framac_failed"
            rec["detail"] = log[-1500:]
            return rec
        pg = build_run_multi("gcc", [out_c, shim], work / "p_gcc", extra)
        pc = build_run_multi("clang", [out_c, shim], work / "p_clang", extra)
        if not (pg[0] and pc[0]):
            rec["status"] = "build_failed"
            rec["detail"] = (pg[1] if not pg[0] else pc[1])[-1500:]
            return rec
        same = pg[1] == ng[1] and pc[1] == ng[1]
        rec["status"] = "agree" if same else "differ"
        if not same:
            rec["printed_gcc"] = pg[1].splitlines()
            rec["printed_clang"] = pc[1].splitlines()
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        runs = list(ex.map(one, tasks))
    return {"corpus_sha256": probes_sha256(probes), "programs": len(plist), "runs": runs}


def part_c_probes(pr: Json | None) -> Json:
    if not pr:
        return {"present": False, "unexplained_count": 1, "unexplained": ["no probe runs"], "families": {}}
    fams: dict[str, Json] = {
        f: {"description": d, "programs": 0, "runs": 0, "agree": 0, "excluded": 0, "attributed": 0, "unexplained": 0}
        for f, d in PROBE_FAMILIES.items()
    }
    seen: set[str] = set()
    explained: list[Json] = []
    unexplained: list[Json] = []
    for r in pr["runs"]:
        f = fams.setdefault(
            r["family"],
            {
                "description": "?",
                "programs": 0,
                "runs": 0,
                "agree": 0,
                "excluded": 0,
                "attributed": 0,
                "unexplained": 0,
            },
        )
        if r["probe"] not in seen:
            seen.add(r["probe"])
            f["programs"] += 1
        f["runs"] += 1
        exp = PROBE_EXPECT.get(r["probe"])
        item = {k: v for k, v in r.items() if k in ("probe", "variant", "options", "status", "framac_rc")}
        if not r.get("native_o2_agree", False) or not r.get("native_ubsan_clean", False):
            unexplained.append(
                item
                | {
                    "why": f"native_o2_agree={r.get('native_o2_agree')}, native_ubsan_clean={r.get('native_ubsan_clean')}"
                }
            )
            f["unexplained"] += 1
            continue
        if r["status"] == "agree":
            if exp is None:
                f["agree"] += 1
                continue
            unexplained.append(item | {"why": f"expected {exp} but the run now agrees (stale expectation)"})
            f["unexplained"] += 1
            continue
        item |= {
            k: v for k, v in r.items() if k in ("detail", "native", "native_clang", "printed_gcc", "printed_clang")
        }
        if exp in PROBE_EXCLUSIONS:
            ex = PROBE_EXCLUSIONS[exp]
            if r["status"] == ex["status"] and re.search(ex["regex"], r.get("detail", "")):
                explained.append(
                    {
                        "probe": r["probe"],
                        "variant": r["variant"],
                        "status": r["status"],
                        "exclusion": exp,
                        "detail": r.get("detail", "")[-300:],
                    }
                )
                f["excluded"] += 1
                continue
        elif exp is not None and r["status"] == "differ":
            explained.append({"probe": r["probe"], "variant": r["variant"], "status": r["status"], "defect": exp})
            f["attributed"] += 1
            continue
        unexplained.append(item | {"why": f"expected {exp or 'agree'}"})
        f["unexplained"] += 1
    missing = [f for f in REQUIRED_PROBE_FAMILIES if fams[f]["programs"] < 1]
    return {
        "present": True,
        "corpus": "diff/probes/",
        "corpus_sha256": pr["corpus_sha256"],
        "programs": pr["programs"],
        "runs": len(pr["runs"]),
        "agree": sum(1 for r in pr["runs"] if r["status"] == "agree"),
        "native_o2_agree": sum(1 for r in pr["runs"] if r.get("native_o2_agree", False)),
        "native_ubsan_clean": sum(1 for r in pr["runs"] if r.get("native_ubsan_clean", False)),
        "comparison": "native gcc -O0 / -O2 / UBSan / clang -O0 vs frama-c <opts> -print -ocode recompiled with "
        "gcc / clang (-fcommon for mf_*; printed code linked with diff/probe_shim.c)",
        "families": fams,
        "missing_families": missing,
        "exclusions": {k: v["reason"] for k, v in PROBE_EXCLUSIONS.items()},
        "expected": dict(sorted(PROBE_EXPECT.items())),
        "explained": explained,
        "unexplained": unexplained,
        "unexplained_count": len(unexplained) + len(missing),
    }


# ---------------------------------------------------------------------------
# Part D: structural upstream probe (live side)
# ---------------------------------------------------------------------------

DA_TYPES = [
    ("int", "int", ["-1", "2147483647"]),
    ("unsigned int", "uint", ["4294967295U", "1U"]),
    ("char", "char", ["-128", "1"]),
    ("unsigned char", "uchar", ["255", "1"]),
    ("short", "short", ["-1", "32767"]),
    ("long long", "long", ["-1LL", "9223372036854775807LL"]),
    ("unsigned long long", "ulong", ["18446744073709551615ULL", "1ULL"]),
    ("_Bool", "bool", ["1", "0"]),
]
DB_RET = [
    ("_Bool", "bool"),
    ("char", "char"),
    ("signed char", "char"),
    ("unsigned char", "uchar"),
    ("short", "short"),
    ("unsigned short", "ushort"),
    ("int", "int"),
    ("unsigned int", "uint"),
    ("long", "long"),
    ("unsigned long", "ulong"),
    ("long long", "long"),
    ("unsigned long long", "ulong"),
]
DB_BITFIELDS = [
    ("u8", "unsigned int", 8),
    ("s8", "signed int", 8),
    ("u1", "unsigned int", 1),
    ("s32", "signed int", 32),
    ("u16", "unsigned int", 16),
]
CTYPE_MODEL = {c: m for c, m in DB_RET} | {"signed int": "int", "unsigned int": "uint"}
DD_LOOPS = {
    "while": "  int x = 0;\n  /*@ loop invariant 0 <= x <= 10; loop assigns x; */\n"
    "  while (x < 10) { /*@ assert \\at(x, LoopEntry) <= x; */ x++; }\n  return x;",
    "for": "  int x = 3, i;\n  /*@ loop invariant 0 <= i <= 6; loop assigns i, x; */\n"
    "  for (i = 0; i < 6; i++) { /*@ assert \\at(x, LoopEntry) <= 3; */ x += i; }\n  return x;",
    "dowhile": "  int x = 5;\n  /*@ loop invariant x <= 5; loop assigns x; */\n"
    "  do { /*@ assert \\at(x, LoopEntry) == 5; */ x--; } while (x > 0);\n  return x;",
}
DE_XS = [-200, -50, -20, -5, -1, 0, 1, 5]


def lit_val(s: str) -> str:
    return re.sub(r"[UL]+$", "", s)


def gen_d(seed: int) -> tuple[dict[str, str], list[str], Json]:
    """C files of the Part D shapes, the shape lines for the harness and
    the metadata needed to parse the live output."""
    k: Any
    n: Any
    files: dict[str, str] = {}
    shapes: list[str] = []
    meta: Json = {"da": {}, "db": {}, "dc": {}, "de": {}, "df": {}}
    # (a) conditional assignments
    fn: list[str] = []
    calls: list[str] = []
    i = 0
    for lc, lm, _ in DA_TYPES:
        for t2c, t2m, v2s in DA_TYPES:
            for t3c, t3m, v3s in DA_TYPES:
                i += 1
                sgn = lm not in ("uint", "ulong", "uchar", "bool")
                f, cast = ("%lld", "(long long)") if sgn else ("%llu", "(unsigned long long)")
                fn.append(
                    f"void da_{i}(int c, {t2c} a, {t3c} b) {{ {lc} x; x = c ? a : b; "
                    f'printf("DA {i} %d {f}\\n", c, {cast}x); }}'
                )
                arr2 = ", ".join(v2s)
                arr3 = ", ".join(v3s)
                calls.append(
                    f"  {{ static const {t2c} A[] = {{{arr2}}}; static const {t3c} B[] = {{{arr3}}}; int c, p, q;\n"
                    f"    for (c = 0; c < 2; c++) for (p = 0; p < 2; p++) for (q = 0; q < 2; q++) da_{i}(c, A[p], B[q]); }}"
                )
                meta["da"][str(i)] = [lm, t2m, t3m, lc]
                for c in (0, 1):
                    for v2 in v2s:
                        for v3 in v3s:
                            shapes.append(f"DA {i} {lm} {t2m} {t3m} {c} {lit_val(v2)} {lit_val(v3)}")
    files["d_a.c"] = (
        "#include <stdio.h>\n" + "\n".join(fn) + "\nint main(void) {\n" + "\n".join(calls) + "\n  return 0;\n}\n"
    )
    # (b) call-result collapse
    fn = [f"static {rc_} g_{j}(void) {{ return 1; }}" for j, (rc_, _) in enumerate(DB_RET)]
    fn.append("struct BFD { " + " ".join(f"{t} {n} : {w};" for n, t, w in DB_BITFIELDS) + " };")
    calls = []
    i = 0
    lvs = [(c, m, None) for c, m in DB_RET] + [(t, f"bf{n[0]}{w}", n) for n, t, w in DB_BITFIELDS]
    for lc, lm, field in lvs:
        for j, (_, fm) in enumerate(DB_RET):
            i += 1
            if field is None:
                fn.append(f"void db_{i}(void) {{ {lc} x; x = g_{j}(); }}")
            else:
                fn.append(f"void db_{i}(void) {{ struct BFD s; s.{field} = g_{j}(); }}")
            calls.append(f"  db_{i}();")
            meta["db"][str(i)] = [lm, fm, lc == DB_RET[j][0] and field is None]
            shapes.append(f"DB {i} {lm} {fm}")
    files["d_b.c"] = "\n".join(fn) + "\nint main(void) {\n" + "\n".join(calls) + "\n  return 0;\n}\n"
    # (c) -simplify-cfg dispatch order
    r = random.Random(seed * 7 + 3)
    fn = []
    calls = []
    for i in range(1, 241):
        n = r.randint(2, 4)
        used: set[int] = set()
        has_d = False
        items = []
        for _ in range(n):
            labs: list[str] = []
            for _ in range(r.randint(0, 3)):
                k = r.randint(0, 3)
                if k == 0 and not has_d:
                    labs.append("d")
                    has_d = True
                elif k == 1:
                    labs.append(f"u{r.randint(1, 9)}")
                else:
                    v = r.randint(0, 3)
                    if v not in used:
                        used.add(v)
                        labs.append(f"c{v}")
            # user labels are unique per function in C
            items.append(labs)
        seen_u: set[str] = set()
        clean = []
        for labs in items:
            keep = []
            for lab in labs:
                if lab.startswith("u"):
                    if lab in seen_u:
                        continue
                    seen_u.add(lab)
                keep.append(lab)
            clean.append(keep)
        enc = ";".join(",".join(labs) if labs else "-" for labs in clean)
        body = []
        for idx, labs in enumerate(clean):
            ctext = " ".join(
                "default:" if lab == "d" else (f"case {lab[1:]}:" if lab[0] == "c" else f"L{lab[1:]}:") for lab in labs
            )
            body.append(f"    {ctext} r = {idx}; break;")
        fn.append(f"int dc_{i}(int v) {{\n  int r = -1;\n  switch (v) {{\n" + "\n".join(body) + "\n  }\n  return r;\n}")
        calls.append(f'  for (v = -1; v < 5; v++) printf("DC {i} %d %d\\n", v, dc_{i}(v));')
        meta["dc"][str(i)] = enc
        for v in range(-1, 5):
            shapes.append(f"DC {i} {enc} {v}")
    files["d_c.c"] = (
        "#include <stdio.h>\n"
        + "\n".join(fn)
        + "\nint main(void) {\n  int v;\n"
        + "\n".join(calls)
        + "\n  return 0;\n}\n"
    )
    # (d) -ulevel LoopEntry and invariants
    files["d_d.c"] = "\n".join(f"int dd_{k}(void) {{\n{body}\n}}" for k, body in DD_LOOPS.items()) + (
        "\nint main(void) { return dd_while() + dd_for() + dd_dowhile(); }\n"
    )
    for n in (1, 2, 3):
        for k in DD_LOOPS:
            shapes.append(f"DD {k}{n} {n} {n + 1}")
    # (e) special-float contracts
    fn = ["int g;"]
    calls = []
    i = 0
    for dreq in ("none", "-100"):
        for dasg in ("none", "nothing", "g"):
            for nreq in ("none", "-10"):
                for nasg in ("none", "nothing", "g"):
                    for oasg in ("none", "nothing", "g"):
                        for cd in ("0", "1"):
                            i += 1
                            cl = []
                            if dreq != "none":
                                cl.append(f"requires x > {dreq};")
                            if dasg != "none":
                                cl.append("assigns \\nothing;" if dasg == "nothing" else "assigns g;")
                            nb = "behavior nan: assumes x < 0;"
                            if nreq != "none":
                                nb += f" requires x > {nreq};"
                            nb += " ensures \\is_NaN(\\result);"
                            if nasg != "none":
                                nb += " assigns \\nothing;" if nasg == "nothing" else " assigns g;"
                            ob = "behavior ok: assumes x >= 0; ensures \\result == x;"
                            if oasg != "none":
                                ob += " assigns \\nothing;" if oasg == "nothing" else " assigns g;"
                            cl += [nb, ob]
                            if cd == "1":
                                cl.append("complete behaviors nan, ok; disjoint behaviors nan, ok;")
                            fn.append("/*@ " + "\n    ".join(cl) + " */\ndouble f_" + str(i) + "(double x);")
                            calls.append(f"  s += f_{i}(1.0);")
                            spec = ",".join([dreq, dasg, nreq, nasg, oasg, cd])
                            meta["de"][str(i)] = spec
                            shapes.append(f"DE {i} {spec}")
    files["d_e.c"] = (
        "\n".join(fn) + "\nint main(void) {\n  double s = 0;\n" + "\n".join(calls) + "\n  return s > 0;\n}\n"
    )
    # (f) multi-file linking (mergecil): two translation units
    r = random.Random(seed * 11 + 5)
    made = 0
    while made < 60:
        tus: list[list[str]] = [[], []]
        for x in (1, 2, 3):
            for t in (0, 1):
                k = r.choice(["si", "st", "xe", "xi", "xt", "-", "-"])
                if k != "-":
                    tus[t].append(f"{x}{k[0]}{'i' + str(r.randint(1, 9)) if k[1] == 'i' else k[1]}")
        ok = True
        for x in (1, 2, 3):
            ext = [d for u in tus for d in u if d.startswith(f"{x}x")]
            inits = [d for d in ext if d[2] == "i"]
            # one initialized definition and no tentative one, or tentative
            # definitions only: Frama-C rejects an initialized definition
            # next to a tentative one in another unit (C99 6.9p5; gcc
            # -fcommon accepts it, J.5.11)
            tents = [d for d in ext if d[2] == "t"]
            if len(inits) > 1 or (inits and tents) or (ext and not inits and not tents):
                ok = False
        if not ok or not any(tus):
            continue
        made += 1
        enc = "|".join(",".join(u) for u in tus)
        meta["df"][str(made)] = enc
        for t, u in enumerate(tus):
            lines = ["#include <stdio.h>"]
            for d in u:
                xn, kind, dv = d[0], d[1], d[2:]
                pre = "static " if kind == "s" else ("extern " if dv == "e" else "")
                init = f" = {dv[1:]}" if dv.startswith("i") else ""
                lines.append(f"{pre}int g{xn}{init};")
            shows = " ".join(f'printf("DF {made} {t} {dd_[0]} %d\\n", g{dd_[0]});' for dd_ in u)
            lines.append(f"void show_{t}(void) {{ {shows} }}")
            if t == 0:
                lines.append("void show_1(void);")
                lines.append("int main(void) { show_0(); show_1(); return 0; }")
            files[f"d_f/{made}/tu{t}.c"] = "\n".join(lines) + "\n"
            for d in u:
                shapes.append(f"DF {made} {enc} {t} {d[0]}")
    return files, shapes, meta


def func_bodies(printed: str, prefix: str) -> dict[str, str]:
    out = {}
    for m in re.finditer(r"^\w[\w ]*?\b(" + prefix + r"\w+)\((.*?)\)\n\{\n(.*?)\n\}", printed, re.M | re.S):
        out[m.group(1).split("_", 1)[1]] = m.group(3)
    return out


CAST_RE = re.compile(r"^\(((?:unsigned |signed )?(?:_Bool|char|short|int|long long|long))\)")


def cast_chain(expr: str) -> tuple[list[str], str]:
    chain = []
    e = expr.strip()
    while True:
        m = CAST_RE.match(e)
        if not m:
            break
        chain.append(m.group(1))
        e = e[m.end() :].strip()
        if e.startswith("(") and e.endswith(")"):
            e = e[1:-1].strip()
    return chain, e


def da_chain(rhs: str, lc: str, var: str, tm: str) -> list[str] | None:
    """casts applied to the branch variable `var` (model kind tm), excluding
    the store conversion to the lvalue type (C99 6.5.16.1; for _Bool:
    (_Bool)(e != 0), whose comparison promotes sub-int operands to int)"""
    e = rhs.strip()
    if lc == "_Bool":
        if e.startswith("(_Bool)"):
            e = e[len("(_Bool)") :].strip()
            if e.startswith("(") and e.endswith(")"):
                e = e[1:-1].strip()
        m = re.fullmatch(r"(.*?)\s*!=\s*(?:\([\w ]+\))?0[UL]*", e)
        if m:
            chain, rest = cast_chain(m.group(1))
            if chain and chain[0] == "int" and promote(tm) == "int" and tm != "int":
                chain = chain[1:]
        else:
            chain, rest = cast_chain(e)
    else:
        chain, rest = cast_chain(e)
        if chain and chain[0] == lc:
            chain = chain[1:]
    if rest != var:
        return None
    return [CTYPE_MODEL.get(c, c) for c in chain]


def parse_de(spec_text: str) -> Json:
    """global requires / assigns and behaviors of a printed contract"""
    clauses = [c.strip() for c in re.split(r";\s*", spec_text) if c.strip()]
    glob: Json = {"requires": [], "assigns": None}
    bhvs: list[Json] = []
    cur = glob
    for c in clauses:
        m = re.match(r"behavior (\w+):\s*(.*)$", c, re.S)
        if m:
            cur = {"name": m.group(1), "requires": [], "assigns": None, "assumes": []}
            bhvs.append(cur)
            c = m.group(2).strip()
            if not c:
                continue
        if c.startswith("requires"):
            cur["requires"].append(re.sub(r"^requires\s+(\w+:\s*)?", "", c))
        elif c.startswith("assumes"):
            cur["assumes"].append(c[len("assumes") :].strip())
        elif c.startswith("assigns"):
            tgt = c[len("assigns") :].strip()
            cur["assigns"] = [] if tgt == "\\nothing" else [t.strip() for t in tgt.split(",")]
    return {"requires": glob["requires"], "assigns": glob["assigns"], "behaviors": bhvs}


ACSL_OK = re.compile(r"^[x0-9\s().<>=!|&+\-]*$")


def acsl_eval(e: str, x: int) -> bool:
    if not ACSL_OK.match(e):
        raise ValueError(f"unexpected ACSL {e!r}")
    py = e.replace("||", " or ").replace("&&", " and ")
    py = re.sub(r"!(?!=)", " not ", py)
    return bool(eval(py, {"__builtins__": {}}, {"x": x}))  # noqa: S307 - whitelisted arithmetic only


def de_semantics(c: Json) -> tuple[str, str]:
    def allows(a: list[str] | None) -> bool:
        return a is None or "g" in a

    pre, alw = "", ""
    for x in DE_XS:
        p = all(acsl_eval(r, x) for r in c["requires"])
        a = allows(c["assigns"])
        for b in c["behaviors"]:
            if all(acsl_eval(s, x) for s in b["assumes"]):
                p = p and all(acsl_eval(r, x) for r in b["requires"])
                a = a and allows(b["assigns"])
        pre += "1" if p else "0"
        alw += "1" if a else "0"
    return pre, alw


def live_d(build: Path, seed: int) -> Json:
    work = build / "partd"
    work.mkdir(parents=True, exist_ok=True)
    files, shapes, meta = gen_d(seed)
    for name, text in files.items():
        (work / name).parent.mkdir(parents=True, exist_ok=True)
        (work / name).write_text(text, encoding="utf-8", newline="\n")
    res: Json = {"meta": meta, "errors": []}

    def values(lines: str, tag: str) -> dict[str, str]:
        out = {}
        for ln in lines.splitlines():
            p = ln.split()
            if p and p[0] == tag:
                out[" ".join(p[1:-1])] = p[-1]
        return out

    # (a)
    src = work / "d_a.c"
    ok_n, nat = build_run("gcc", src, work / "da_n")
    code, log = framac_print([src], [], work / "da_p.c")
    ok_p, prt = build_run("gcc", work / "da_p.c", work / "da_p") if code == 0 else (False, log[-500:])
    bodies = func_bodies((work / "da_p.c").read_text(encoding="utf-8") if code == 0 else "", "da_")
    chains = {}
    for i, (_, t2m, t3m, lc) in meta["da"].items():
        b = bodies.get(i, "")
        m = re.search(r"if \(c\) x = (.*?); else x = (.*?);", b)
        chains[i] = [da_chain(m.group(1), lc, "a", t2m), da_chain(m.group(2), lc, "b", t3m)] if m else None
    res["da"] = {
        "native_raw": [ln for ln in nat.splitlines() if ln.startswith("DA ")],
        "live_raw": [ln for ln in prt.splitlines() if ln.startswith("DA ")],
        "chains": chains,
        "ok": ok_n and ok_p,
    }
    # (b)
    src = work / "d_b.c"
    res["db"] = {}
    for mode, opts in (("default", []), ("no_collapse", ["-no-collapse-call-cast"])):
        code, log = framac_print([src], opts, work / f"db_{mode}.c")
        bodies = func_bodies((work / f"db_{mode}.c").read_text(encoding="utf-8") if code == 0 else "", "db_")
        res["db"][mode] = {
            i: (1 if re.search(r"(?:\bx|s\.\w+) = (?:\([\w ]+\))?g_\d+\(\);", b) else 0) for i, b in bodies.items()
        }
        if code != 0:
            res["errors"].append(f"db {mode}: {log[-300:]}")
    # (c)
    src = work / "d_c.c"
    ok_n, nat = build_run("gcc", src, work / "dc_n")
    code, log = framac_print([src], ["-simplify-cfg"], work / "dc_p.c")
    ok_p, prt = build_run("gcc", work / "dc_p.c", work / "dc_p") if code == 0 else (False, log[-500:])
    res["dc"] = {"native": values(nat, "DC"), "live": values(prt, "DC"), "ok": ok_n and ok_p}
    # label order of the CIL statements (the input of cfg.ml): cabs2cil
    # places user labels before case / default labels
    code, log = framac_print([src], [], work / "dc_cil.c")
    bodies = func_bodies((work / "dc_cil.c").read_text(encoding="utf-8") if code == 0 else "", "dc_")
    cil_enc: dict[str, str] = {}
    for i, enc in meta["dc"].items():
        n = len(enc.split(";"))
        items: list[list[str]] = [[] for _ in range(n)]
        for m in re.finditer(r"((?:(?:case -?\d+|default|L\d+):\s*)*)r = (\d+);", bodies.get(i, "")):
            labs = re.findall(r"case (-?\d+):|(default):|L(\d+):", m.group(1))
            items[int(m.group(2))] = ["c" + a if a else "d" if b else "u" + c for a, b, c in labs]
        cil_enc[i] = ";".join(",".join(x) if x else "-" for x in items)
    res["dc"]["cil_order"] = cil_enc
    if code != 0:
        res["errors"].append(f"dc: {log[-300:]}")
    shapes = [
        f"DC {ln.split()[1]} {cil_enc[ln.split()[1]]} {ln.split()[3]}" if ln.startswith("DC ") else ln for ln in shapes
    ]
    # (d)
    src = work / "d_d.c"
    res["dd"] = {}
    for n in (1, 2, 3):
        out_c = work / f"dd_{n}.c"
        code, log = framac_print([src], ["-ulevel", str(n)], out_c)
        if code != 0:
            res["errors"].append(f"dd {n}: {log[-300:]}")
        bodies = func_bodies(out_c.read_text(encoding="utf-8") if code == 0 else "", "dd_")
        for k in DD_LOOPS:
            b = bodies.get(k, "")
            loop_at = b.find("loop invariant")
            res["dd"][f"{k}{n}"] = {
                "loopentry": len(re.findall(r"\\at\(\w+,\s*LoopEntry\)", b)),
                "rebound": len(re.findall(r"\\at\(\w+,\s*unfolding_\d+_loop\)", b)),
                "invariants": len(re.findall(r"loop invariant", b)),
                "rebound_before_invariant": len(re.findall(r"\\at\(\w+,\s*unfolding_\d+_loop\)", b[: max(loop_at, 0)])),
            }
    # (e)
    src = work / "d_e.c"
    code, log = framac_print([src], [], work / "de_p.c")
    printed = (work / "de_p.c").read_text(encoding="utf-8") if code == 0 else ""
    res["de"] = {}
    for m in re.finditer(r"/\*@(.*?)\*/\s*double f_(\d+)\(double x\);", printed, re.S):
        try:
            c = parse_de(m.group(1))
            pre, alw = de_semantics(c)
            res["de"][m.group(2)] = {
                "nreq": len(c["requires"]),
                "assigns": c["assigns"],
                "nb": len(c["behaviors"]),
                "pre": pre,
                "alw": alw,
            }
        except ValueError as e:
            res["errors"].append(f"de {m.group(2)}: {e}")
    if code != 0:
        res["errors"].append(f"de: {log[-300:]}")
    # (f)
    res["df"] = {"native": {}, "live": {}, "failed": []}
    for i in meta["df"]:
        dd = work / "d_f" / i
        srcs = [dd / "tu0.c", dd / "tu1.c"]
        rcode, log = run_cmd(["gcc", "-O0", "-w", "-fcommon", *map(str, srcs), "-o", str(dd / "n")], timeout=120)
        nat_rc, nat = run_cmd([str(dd / "n")], timeout=30) if rcode == 0 else (1, "")
        code, log = framac_print(srcs, [], dd / "m.c")
        ok_p, prt = build_run("gcc", dd / "m.c", dd / "p") if code == 0 else (False, "")
        if rcode != 0 or nat_rc != 0 or not ok_p:
            res["df"]["failed"].append(i)
        res["df"]["native"].update(values(nat, "DF"))
        res["df"]["live"].update(values(prt, "DF"))
    (build / "d_shapes.txt").write_text("\n".join(shapes) + "\n", encoding="utf-8", newline="\n")
    return res


# ---------------------------------------------------------------------------
# live subcommand
# ---------------------------------------------------------------------------


def cmd_live(a: argparse.Namespace) -> int:
    build = Path(a.build)
    build.mkdir(parents=True, exist_ok=True)
    rcv, version = run_cmd(["frama-c", "-version"], timeout=60)
    print("[diff-A] checking the oracle records against the Python reference")
    pa = part_a(Path(a.oracle), a.byte_identical_4way, a.sanitizer_clean)
    print(f"[diff-A] {pa['records']} records, {pa['python_truth_agrees']} agree with the Python reference")
    print("[diff-B] running the live reproducers and controls")
    b = live_b(Path(a.live_dir), build, a.jobs)
    print(
        f"[diff-B] {sum(1 for x in b if x['reproduced_live'])}/{len(b)} reproduced, "
        f"{sum(1 for x in b if x['control_agrees'])}/{len(b)} controls agree"
    )
    print("[diff-C] running the seeded programs")
    c = live_c(build / "corpus", build, a.seed, a.jobs)
    print(f"[diff-C] {sum(1 for r in c['runs'] if r['status'] == 'agree')}/{len(c['runs'])} runs agree 4-way")
    here = Path(__file__).resolve().parent
    c["probes"] = live_probes(here / "probes", here / "probe_shim.c", build, a.jobs)
    pr = c["probes"]["runs"]
    print(f"[diff-C] probes: {sum(1 for r in pr if r['status'] == 'agree')}/{len(pr)} runs agree 4-way")
    print("[diff-D] running the structural shapes")
    d = live_d(build, a.seed)
    live = {
        "framac_version": version.strip() if rcv == 0 else "unknown",
        "framac_source_commit": FRAMAC_COMMIT,
        "seed": a.seed,
        "jobs": a.jobs,
        "A": pa,
        "B": b,
        "C": c,
        "D": d,
    }
    (build / "live.json").write_text(json.dumps(live) + "\n", encoding="utf-8")
    return 0


# ---------------------------------------------------------------------------
# Part D comparison (live vs the _upstream models)
# ---------------------------------------------------------------------------


def parse_model(path: Path | None) -> dict[str, list[list[str]]]:
    out: dict[str, list[list[str]]] = {}
    if path is None or not path.exists():
        return out
    for ln in path.read_text(encoding="utf-8").splitlines():
        p = ln.split()
        if p:
            out.setdefault(p[0], []).append(p[1:])
    return out


def kv(fields: list[str]) -> dict[str, str]:
    return dict(f.split("=", 1) for f in fields if "=" in f)


def part_d(d: Json | None, model: dict[str, list[list[str]]], present: bool) -> Json:
    up: Any
    ver: Any
    m: Any
    live: Any
    if not present or d is None:
        return {
            "part": "D_structural_upstream_probe",
            "status": "pending",
            "passed": False,
            "reason": "extracted model or live data absent",
        }
    sub: dict[str, Json] = {}
    unexplained: list[str] = []
    explained: list[Json] = []
    # (a)
    meta = d["meta"]
    cnt = {
        "records": 0,
        "live_eq_upstream": 0,
        "native_eq_verified": 0,
        "native_eq_src": 0,
        "divergence_iff": 0,
        "c99_differs": 0,
    }
    live_by = rebuild_da(d["da"]["live_raw"], meta["da"])
    native_by = rebuild_da(d["da"]["native_raw"], meta["da"])
    for f in model.get("DA", []):
        i, c, v2, v3 = f[0], f[1], f[2], f[3]
        m = kv(f[4:])
        cnt["records"] += 1
        lm = meta["da"][i][0]
        lv = live_by.get(f"{i} {c} {v2} {v3}")
        nv = native_by.get(f"{i} {c} {v2} {v3}")
        if lv is None or nv is None:
            unexplained.append(f"DA {i} {c} {v2} {v3}: no live value")
            continue
        lv_i, nv_i = conv(lm, int(lv)), conv(lm, int(nv))
        up, ver, src = (conv(lm, int(m[k])) if m[k] != "none" else None for k in ("up", "ver", "src"))
        cnt["live_eq_upstream"] += lv_i == up
        cnt["native_eq_verified"] += nv_i == ver
        cnt["native_eq_src"] += nv_i == src
        cnt["c99_differs"] += nv_i != lv_i
        cnt["divergence_iff"] += (nv_i != lv_i) == (ver != up)
        if not (lv_i == up and nv_i == ver == src and (nv_i != lv_i) == (ver != up)):
            unexplained.append(f"DA {i} {c} {v2} {v3}: live {lv_i} native {nv_i} model up {up} ver {ver} src {src}")
    chains = d["da"]["chains"]
    ch = {"shapes": 0, "structural_eq_upstream": 0, "structural_eq_verified": 0}
    seen: set[str] = set()
    for f in model.get("DA", []):
        i = f[0]
        if i in seen:
            continue
        seen.add(i)
        ch["shapes"] += 1
        m = kv(f[4:])
        up = [x.split(",") if x else [] for x in m["chu"].split("/")]
        ver = [x.split(",") if x else [] for x in m["chv"].split("/")]
        live = chains.get(i)
        if live is None:
            unexplained.append(f"DA {i}: printed assignment not parsed")
            continue
        ch["structural_eq_upstream"] += live == up
        ch["structural_eq_verified"] += live == ver
        if live != up:
            unexplained.append(f"DA {i}: printed casts {live} vs upstream {up}")
    sub["a_cond_assign"] = cnt | ch
    # (b)
    cb = {"pairs": 0, "live_eq_upstream": 0, "verified_differs": 0, "no_collapse_only_identical": 0}
    for f in model.get("DB", []):
        i = f[0]
        m = kv(f[1:])
        cb["pairs"] += 1
        live = d["db"]["default"].get(i)
        nc = d["db"]["no_collapse"].get(i)
        cb["live_eq_upstream"] += live == int(m["up"])
        cb["verified_differs"] += m["up"] != m["ver"]
        ident = meta["db"][i][2]
        cb["no_collapse_only_identical"] += nc == (1 if ident else 0)
        if live != int(m["up"]):
            unexplained.append(f"DB {i} {meta['db'][i][:2]}: live collapse {live} vs upstream {m['up']}")
        if nc != (1 if ident else 0):
            unexplained.append(f"DB {i}: -no-collapse-call-cast collapse {nc} (identical types {ident})")
    sub["b_call_collapse"] = cb
    # (c)
    cil_order = d["dc"].get("cil_order", {})
    cc: dict[str, Any] = {
        "records": 0,
        "live_eq_upstream": 0,
        "native_eq_verified": 0,
        "upstream_differs": 0,
        "layouts": len(meta["dc"]),
        "cil_label_order_differs_from_source": sum(1 for i, e in meta["dc"].items() if cil_order.get(i) != e),
        "source_default_first_misdispatch": 0,
        "source_default_first_examples": [],
    }
    for f in model.get("DC", []):
        i, v = f[0], f[1]
        m = kv(f[2:])
        cc["records"] += 1
        lv = d["dc"]["live"].get(f"{i} {v}")
        nv = d["dc"]["native"].get(f"{i} {v}")
        cc["live_eq_upstream"] += lv == m["up"]
        cc["native_eq_verified"] += nv == m["ver"]
        cc["upstream_differs"] += m["up"] != m["ver"]
        src_items = meta["dc"][i].split(";")
        if lv != nv and all(not it.startswith(("u", "c")) or "d" not in it.split(",") for it in src_items):
            # default is the first label of its statement in the source:
            # cabs2cil puts the user label first (`default: L:` -> `L: default:`)
            cc["source_default_first_misdispatch"] += 1
            if len(cc["source_default_first_examples"]) < 5:
                cc["source_default_first_examples"].append(f"{meta['dc'][i]} v={v}: live {lv} native {nv}")
        if lv != m["up"] or nv != m["ver"]:
            unexplained.append(f"DC {i} {meta['dc'][i]} v={v}: live {lv} native {nv} model up {m['up']} ver {m['ver']}")
    sub["c_simplify_cfg_dispatch"] = cc
    # (d)
    cdd = {"loops": 0, "agree": 0}
    for f in model.get("DD", []):
        i = f[0]
        m = kv(f[1:])
        live = d["dd"].get(i)
        cdd["loops"] += 1
        ok = (
            live is not None
            and live["rebound"] == int(m["rew"])
            and live["rebound_before_invariant"] == int(m["rew"])
            and live["loopentry"] == int(m["res"])
            and live["invariants"] == 1
            and int(m["invskip"]) == int(i[-1])
            and int(m["verrew"]) == int(i[-1]) + 1
        )
        cdd["agree"] += ok
        if not ok:
            unexplained.append(f"DD {i}: live {live} model {m}")
    sub["d_ulevel_loopentry"] = cdd
    # (e)
    ce = {
        "contracts": 0,
        "semantic_eq_upstream": 0,
        "structural_eq_upstream": 0,
        "verified_differs": 0,
    }
    for f in model.get("DE", []):
        i = f[0]
        m = kv(f[1:])
        live = d["de"].get(i)
        ce["contracts"] += 1
        if live is None:
            unexplained.append(f"DE {i}: contract not parsed")
            continue
        asg = "any" if live["assigns"] is None else "{" + ",".join("1" for _ in live["assigns"]) + "}"
        sem = live["pre"] == m["pre"] and live["alw"] == m["alw"]
        struct = live["nreq"] == int(m["nreq"]) and asg == m["asg"] and live["nb"] == int(m["nb"])
        ce["semantic_eq_upstream"] += sem
        ce["structural_eq_upstream"] += struct
        ce["verified_differs"] += m["pre"] != m["vpre"] or m["alw"] != m["valw"]
        if sem and struct:
            continue
        unexplained.append(f"DE {i} {meta['de'][i]}: live {live} model {m}")
    sub["e_special_float"] = ce
    # (f)
    cf = {"programs": len(meta.get("df", {})), "references": 0, "live_eq_model": 0, "native_eq_model": 0}
    df = d.get("df", {"native": {}, "live": {}, "failed": []})
    for f in model.get("DF", []):
        i, t, x = f[0], f[1], f[2]
        m = kv(f[3:])
        cf["references"] += 1
        key = f"{i} {t} {x}"
        lv, nv = df["live"].get(key), df["native"].get(key)
        cf["live_eq_model"] += lv == m["sep"]
        cf["native_eq_model"] += nv == m["sep"]
        if not (lv == m["sep"] == nv == m["merged"]):
            unexplained.append(f"DF {i} {meta['df'][i]} tu{t} g{x}: live {lv} native {nv} model {m}")
    for i in df["failed"]:
        unexplained.append(f"DF {i} {meta['df'][i]}: build or frama-c failure")
    sub["f_multi_tu_link"] = cf
    passed = (
        not unexplained
        and not d["errors"]
        and all(
            v for v in (cnt["records"], cb["pairs"], cc["records"], cdd["loops"], ce["contracts"], cf["references"])
        )
    )
    return {
        "part": "D_structural_upstream_probe",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "shapes": sub,
        "explained": explained,
        "unexplained": [
            u for k in ("DA", "DB", "DC", "DD", "DE", "DF") for u in [x for x in unexplained if x.startswith(k)][:15]
        ],
        "unexplained_count": len(unexplained),
        "errors": d["errors"],
    }


# ---------------------------------------------------------------------------
# Part E: harness records vs the independent Python reference
# ---------------------------------------------------------------------------


def sexp(s: str) -> Any:
    toks = re.findall(r"\(|\)|\[|\]|[^\s()\[\]]+", s)
    pos = 0

    def go() -> Any:
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t in ("(", "["):
            close = ")" if t == "(" else "]"
            lst = []
            while toks[pos] != close:
                lst.append(go())
            pos += 1
            return lst if t == "(" else ["list", *lst]
        return t

    return go()


def py_peval(e: Any, tenv: dict[str, str], mem: dict[str, int]) -> tuple[int, str] | None:
    tag = e[0]
    if tag == "c":
        return conv(e[2], int(e[1])), e[2]
    if tag == "v":
        return mem.get(e[1], 0), tenv.get(e[1], "int")
    if tag == "not":
        a = py_peval(e[1], tenv, mem)
        return None if a is None else (int(a[0] == 0), "int")
    if tag == "cast":
        a = py_peval(e[2], tenv, mem)
        return None if a is None else (conv(e[1], a[0]), e[1])
    a = py_peval(e[2], tenv, mem)
    b = py_peval(e[3], tenv, mem)
    if a is None or b is None:
        return None
    return c_binop(e[1], a[1], a[0], b[1], b[0])


def py_ptype(e: Any, tenv: dict[str, str]) -> str:
    tag = e[0]
    if tag == "c":
        return str(e[2])
    if tag == "v":
        return tenv.get(e[1], "int")
    if tag == "not":
        return "int"
    if tag == "cast":
        return str(e[1])
    o = e[1]
    if o in CMP:
        return "int"
    if o in ("shl", "shr"):
        return promote(py_ptype(e[2], tenv))
    return uac(py_ptype(e[2], tenv), py_ptype(e[3], tenv))


def py_rkind(r: Any, tenv: dict[str, str]) -> str:
    if r[0] == "pure":
        return py_ptype(r[1], tenv)
    if r[0] == "cond":
        return uac(py_rkind(r[2], tenv), py_rkind(r[3], tenv))
    if r[0] == "call":
        return str(r[2])
    return "int"


def py_reval(r: Any, tenv: dict[str, str], mem: dict[str, int], orc: list[int], tr: list[int]) -> int | None:
    """C99 evaluation of an assignment right-hand side (calls return the
    next oracle value, in range of their return type)"""
    v: Any
    c: Any
    tag = r[0]
    if tag == "pure":
        v = py_peval(r[1], tenv, mem)
        return None if v is None else v[0]
    if tag == "cond":
        c = py_peval(r[1], tenv, mem)
        if c is None:
            return None
        v = py_reval(r[2] if c[0] != 0 else r[3], tenv, mem, orc, tr)
        return None if v is None else conv(uac(py_rkind(r[2], tenv), py_rkind(r[3], tenv)), v)
    if tag == "call":
        for a in r[3][1:]:
            if py_peval(a, tenv, mem) is None:
                return None
        v = orc[len(tr)] if len(tr) < len(orc) else 0
        tr.append(1)
        return v
    c = py_peval(r[1], tenv, mem)
    if c is None:
        return None
    if tag == "and":
        if c[0] == 0:
            return 0
        v = py_reval(r[2], tenv, mem, orc, tr)
        return None if v is None else int(v != 0)
    if c[0] != 0:
        return 1
    v = py_reval(r[2], tenv, mem, orc, tr)
    return None if v is None else int(v != 0)


def py_app_ops(os_list: list[str], v: int, k: str) -> int:
    for op in os_list:
        if op == "ne0":
            res = c_binop("ne", k, v, "int", 0)
            assert res is not None
            v, k = res
        else:
            v, k = conv(op, v), op
    return v


def py_reval_up(
    r: Any, tenv: dict[str, str], mem: dict[str, int], orc: list[int], tr: list[int], lx: str, os_list: list[str]
) -> int | None:
    """Independent Python reference of upstream CtLower.low_up."""
    tag = r[0]
    if tag == "pure":
        ev = py_peval(r[1], tenv, mem)
        return None if ev is None else conv(lx, py_app_ops(os_list, ev[0], ev[1]))
    if tag == "cond":
        cv = py_peval(r[1], tenv, mem)
        if cv is None:
            return None
        branch = r[2] if cv[0] != 0 else r[3]
        if not os_list:
            return py_reval_up(branch, tenv, mem, orc, tr, lx, [])
        k = uac(py_rkind(r[2], tenv), py_rkind(r[3], tenv))
        return py_reval_up(branch, tenv, mem, orc, tr, lx, [k, *os_list])
    if tag == "call":
        for a in r[3][1:]:
            if py_peval(a, tenv, mem) is None:
                return None
        v = orc[len(tr)] if len(tr) < len(orc) else 0
        tr.append(1)
        rk = str(r[2])
        if not os_list:
            sz_lx = 8 if lx == "bool" else kinfo(lx)[0]
            sz_rk = 8 if rk == "bool" else kinfo(rk)[0]
            if kinfo(lx)[1] == kinfo(rk)[1] and sz_lx == sz_rk:
                return int(v)
            return conv(lx, v)
        return conv(lx, py_app_ops(os_list, v, rk))
    av = py_peval(r[1], tenv, mem)
    if av is None:
        return None
    if tag == "and":
        if av[0] != 0:
            return py_reval_up(r[2], tenv, mem, orc, tr, lx, ["ne0", *os_list])
        return conv(lx, py_app_ops(os_list, 0, "int"))
    if av[0] != 0:
        return conv(lx, py_app_ops(os_list, 1, "int"))
    return py_reval_up(r[2], tenv, mem, orc, tr, lx, ["ne0", *os_list])


def py_sim_unroll(x0: int, lim: int, step: int, brk_v: int, cont_v: int, blk_cont_v: int) -> str:
    """Independent Python simulator for mk_loop_body in diff_probe_extracted.ml."""
    x = x0
    y = 0
    for _ in range(400):
        if x >= lim:
            break
        x = conv("int", x + step)
        if x == brk_v:
            break
        if x == cont_v:
            continue
        if x == blk_cont_v:
            continue
        y = conv("uint", y * 3 + x)
        y = conv("uint", y * 3 + x)
    return f"normal:[{x},{y}]:0"


def py_sim_oneret(s: Any, x0: int) -> int | None:
    """Independent Python simulator for ps_ret S-expressions in diff_probe_extracted.ml."""
    mem: dict[str, int] = {"4": x0}

    def go(node: Any, fuel: int) -> tuple[str, int | None]:
        if fuel <= 0:
            return ("none", None)
        tag = node[0]
        if tag == "skip":
            return ("normal", None)
        if tag == "brk":
            return ("break", None)
        if tag == "inc":
            res = c_binop("add", "int", mem.get(node[1], 0), "int", int(node[2]))
            if res is None:
                return ("none", None)
            mem[node[1]] = res[0]
            return ("normal", None)
        if tag == "retc":
            return ("ret", conv("int", int(node[1])))
        if tag == "retv":
            return ("ret", mem.get(node[1], 0))
        if tag == "if":
            res = c_binop(node[1], "int", mem.get(node[2], 0), "int", int(node[3]))
            if res is None:
                return ("none", None)
            return go(node[4] if res[0] != 0 else node[5], fuel - 1)
        if tag == "blk":
            for child in node[1:]:
                out = go(child, fuel - 1)
                if out[0] != "normal":
                    return out
            return ("normal", None)
        if tag == "loop":
            for _ in range(200):
                for child in node[1:]:
                    out = go(child, fuel - 1)
                    if out[0] == "break":
                        return ("normal", None)
                    if out[0] != "normal":
                        return out
            return ("none", None)
        return ("none", None)

    out, val = go(s, 200)
    return val if out == "ret" else None


def parse_env(s: str) -> dict[str, str]:
    return dict(p.split(":") for p in s.split(",") if p)


def parse_list(s: str) -> list[int]:
    s = s.strip("[]")
    return [int(x) for x in s.split(",") if x]


def py_dispatch_c99(items: list[list[str]], v: int) -> int:
    for i, labs in enumerate(items):
        if f"c{v}" in labs:
            return i
    for i, labs in enumerate(items):
        if "d" in labs:
            return i
    return -1


def py_dispatch_cfg(items: list[list[str]], v: int) -> int:
    """cfg.ml:545-592: stable sort of the statements whose first label is
    default to the end, then the label walk (case: compare, default: goto)"""
    order = [i for i, labs in enumerate(items) if not (labs and labs[0] == "d")]
    order += [i for i, labs in enumerate(items) if labs and labs[0] == "d"]
    for i in order:
        for lab in items[i]:
            if lab == f"c{v}" or lab == "d":
                return i
    return -1


def parse_items(s: str) -> list[list[str]]:
    return [[] if it == "-" else it.split(",") for it in s.split(";")] if s else []


def env_val(lab: str, x: int) -> int:
    lc = 1 if lab == "pre" else 2 if lab == "here" else 3 + int(lab[3:])
    return (x * 7 + lc * 3) % 11


def eval_t(t: Any, env: Any) -> int:
    if t[0] == "c":
        return int(t[1])
    if t[0] == "at":
        return int(env(t[2], int(t[1])))
    return eval_t(t[1], env) + eval_t(t[2], env)


def eval_p(p: Any, env: Any) -> bool:
    if p == "T":
        return True
    if p[0] == "eq":
        return eval_t(p[1], env) == eval_t(p[2], env)
    if p[0] == "le":
        return eval_t(p[1], env) <= eval_t(p[2], env)
    if p[0] == "and":
        return eval_p(p[1], env) and eval_p(p[2], env)
    return not eval_p(p[1], env)


def rebind(p: Any, lab: str) -> Any:
    if isinstance(p, list):
        if p and p[0] == "at":
            return ["at", p[1], lab if p[2] == "pre" else p[2]]
        return [rebind(q, lab) for q in p]
    return p


def atom(a: str) -> Any:
    m = re.fullmatch(r"(lt|ge|gt)(-?\d+)", a)
    assert m
    n = int(m.group(2))
    return {"lt": lambda x: x < n, "ge": lambda x: x >= n, "gt": lambda x: x > n}[m.group(1)]


SF_XS = [-25, -12, -10, -6, -3, -1, 0, 1, 2, 4, 7]


def parse_assigns(s: str) -> list[int] | None:
    return None if s == "any" else [int(x) for x in s.strip("{}").split(",") if x]


def sf_parse(spec: str) -> Json:
    creqs, cassg, bhvs, cd = spec.split("|")
    bl = []
    for b in [x for x in bhvs.split("&") if x]:
        a, r, s, g = b.split("/")
        bl.append(
            {
                "assumes": atom(a),
                "reqs": [atom(t) for t in r.split("+") if t],
                "special": s == "1",
                "assigns": parse_assigns(g),
            }
        )
    return {
        "reqs": [atom(t) for t in creqs.split("+") if t],
        "assigns": parse_assigns(cassg),
        "bhvs": bl,
        "cd": cd == "1",
    }


def sf_pre(c: Json, x: int) -> bool:
    return all(r(x) for r in c["reqs"]) and all(not b["assumes"](x) or all(r(x) for r in b["reqs"]) for b in c["bhvs"])


def sf_allowed(c: Json, x: int, y: int) -> bool:
    def al(a: list[int] | None) -> bool:
        return a is None or y in a

    return al(c["assigns"]) and all(not b["assumes"](x) or al(b["assigns"]) for b in c["bhvs"])


def sf_upstream_py(c: Json) -> tuple[Json, bool]:
    """contract_special_float.ml:26-105 (merge replaces the default assigns
    by the kept behavior's, unless that one is WritesAny, lines 82-83);
    second component: the merged behavior is WritesAny and the default
    assigns clause is kept"""
    kept = [b for b in c["bhvs"] if not b["special"]]
    removed = [b for b in c["bhvs"] if b["special"]]
    if len(kept) == 1 and c["cd"]:
        b = kept[0]
        return (
            {
                "reqs": c["reqs"] + b["reqs"] + [b["assumes"]],
                "assigns": c["assigns"] if b["assigns"] is None else b["assigns"],
                "bhvs": [],
                "cd": True,
            },
            b["assigns"] is None and c["assigns"] is not None,
        )

    def neg(d: Json) -> Any:
        return lambda x: (not all(r(x) for r in d["reqs"])) or not d["assumes"](x)

    return {"reqs": c["reqs"] + [neg(d) for d in removed], "assigns": c["assigns"], "bhvs": kept, "cd": c["cd"]}, False


def intersect_assigns_py(a1: list[int] | None, a2: list[int] | None) -> list[int] | None:
    if a1 is None:
        return a2
    if a2 is None:
        return a1
    return [y for y in a1 if y in a2]


def sf_fixed_py(c: Json) -> Json:
    """Independent Python reference of CtSpecialFloat.sf_fixed."""
    kept = [b for b in c["bhvs"] if not b["special"]]
    removed = [b for b in c["bhvs"] if b["special"]]
    if len(kept) == 1 and c["cd"]:
        b = kept[0]
        return {
            "reqs": c["reqs"] + b["reqs"] + [b["assumes"]],
            "assigns": intersect_assigns_py(c["assigns"], b["assigns"]),
            "bhvs": [],
            "cd": True,
        }

    def neg_assumes(d: Json) -> Any:
        return lambda x: not d["assumes"](x)

    return {
        "reqs": c["reqs"] + [neg_assumes(d) for d in removed],
        "assigns": c["assigns"],
        "bhvs": kept,
        "cd": False,
    }


def check_e_line(p: list[str], line: str) -> tuple[str, bool, str]:
    """(operation family, record agrees with the Python reference, detail)"""
    m: Any
    r: Any
    ok: Any
    v: Any
    got: Any
    exp: Any
    up: Any
    ver: Any
    c: Any
    lab: Any
    pr: Any
    u: Any
    d: Any
    tl: Any
    init: Any
    res: Any
    o: Any
    e: Any
    reqs: Any
    base: Any
    k: Any
    n: Any
    g: Any
    roots: Any
    seen: Any
    todo: Any
    s0: Any
    op = p[1]
    if op == "tmp":
        return op, int(p[3]) >= 1000000, ""
    if op == "conv":
        return op, conv(p[2], int(p[3])) == int(p[4]), ""
    if op == "uac":
        return op, uac(p[2], p[3]) == p[4], f"py {uac(p[2], p[3])}"
    if op == "binop_eval":
        r = c_binop(p[2], p[3], int(p[4]), p[5], int(p[6]))
        got = None if p[7] == "none" else (int(p[7]), p[8])
        return op, r == got, f"py {r}"
    if op == "asg":
        _, tl, init, orc, rhs, res = [x.strip() for x in line.split("|")]
        tenv = parse_env(tl)
        mem = {k: int(v) for k, v in parse_env(init).items()}
        r = sexp(rhs)
        orc_l = parse_list(orc)
        tr: list[int] = []
        v = py_reval(r, tenv, mem, orc_l, tr)
        lx = tenv.get("1", "int")
        exp = "none" if v is None else f"[{conv(lx, v)}]:{len(tr)}"
        tr_u: list[int] = []
        upv = py_reval_up(r, tenv, mem, orc_l, tr_u, lx, [])
        exp_up = "none" if upv is None else f"normal:[{upv}]:{len(tr_u)}"
        m = kv(res.split())
        ok_ver = m["ver"] == f"normal:{exp}" if v is not None else True
        return op, m["src"] == exp and ok_ver and m["up"] == exp_up and m["ok"] == "1", f"py {exp} up {exp_up}"
    if op == "asgop":
        _, tl, init, oe, res = [x.strip() for x in line.split("|")]
        tenv = parse_env(tl)
        mem = {k: int(v) for k, v in parse_env(init).items()}
        o, e = oe.split(" ", 1)
        ev = py_peval(sexp(e), tenv, mem)
        kx = tenv.get("1", "int")
        r = None if ev is None else c_binop(o, kx, mem.get("1", 0), ev[1], ev[0])
        exp = "none" if r is None else f"[{conv(kx, r[0])}]"
        m = kv(res.split())
        return op, m["src"] == exp and m["ok"] == "1", f"py {exp}"
    if op == "postinc":
        _, tl, init, d, res = [x.strip() for x in line.split("|")]
        tenv = parse_env(tl)
        mem = {k: int(v) for k, v in parse_env(init).items()}
        kx = tenv.get("1", "int")
        old = mem.get("1", 0)
        r = c_binop("add", kx, old, "int", int(d))
        exp = "none" if r is None else f"[{conv(kx, r[0])},{conv(tenv.get('2', 'int'), old)}]"
        m = kv(res.split())
        return op, m["src"] == exp and m["ok"] == "1", f"py {exp}"
    if op == "unroll":
        x0, lim, step, brk_v, cont_v, blk_cont_v = (int(x) for x in p[3:9])
        m = kv(p[9:])
        exp = py_sim_unroll(x0, lim, step, brk_v, cont_v, blk_cont_v)
        ok = m["loop"] == exp and m["unr"] == exp and m["depth"] == "1" and m["ok"] == "1"
        return op, ok, f"py {exp}"
    if op == "entry":
        a, b, n, k = (int(x) for x in p[2:6])
        return op, int(p[6]) == a and int(p[7]) == (a if k < n else a + b * n), ""
    if op == "inv":
        a, b, n, ln, thr = (int(x) for x in p[2:7])
        ver = all(a + b * k >= thr for k in range(ln))
        up = all(k < n or a + b * k >= thr for k in range(ln))
        return op, p[7] == str(int(ver)) and p[8] == str(int(up)), ""
    if op == "copy_name":
        if len(p) == 6:
            p = [p[0], p[1], "", *p[2:]]
        scope = {s for s in p[2].split(",") if s}
        base, k = p[3], int(p[4])
        vb, vs = p[5].split(":")
        ub, us = p[6].split(":")
        ok_up = ub == base and us == str(k)
        ok_ver = vb == base and f"{vb}:{vs}" not in scope and vs != "-" and int(vs) >= k
        return op, ok_up and ok_ver, ""
    if op == "retarget":
        m = re.match(r"E retarget (\S*) (\d+) (\d+) (\S+) => (\S*) => (\S*) labelled (\d) (\d) (\d)$", line)
        if not m:
            return op, False, "unparsed"

        def st(s: str) -> tuple[list[tuple[int, list[int]]], list[int]]:
            labs, gotos = s.split("|")
            ls = []
            for it in [x for x in labs.split(";") if x]:
                i, l_ = it.split(":")
                ls.append((int(i), parse_list(l_)))
            return ls, parse_list(gotos)

        s0 = st(m.group(1))
        lid, bid, copies = int(m.group(2)), int(m.group(3)), parse_list(m.group(4))
        labs_of = dict(s0[0])
        moved = [(bid, labs_of.get(lid, []))] + [((i, []) if i == lid else (i, l_)) for i, l_ in s0[0]]
        up = (moved, s0[1] + copies)
        ver = (moved, [bid if t == lid else t for t in s0[1] + copies])

        def labelled(s: tuple[list[tuple[int, list[int]]], list[int]]) -> bool:
            d_: dict[int, list[int]] = {}
            for i, l_ in s[0]:
                d_.setdefault(i, l_)
            return all(d_.get(t, []) for t in s[1])

        ok = st(m.group(5)) == ver and st(m.group(6)) == up
        ok = ok and m.group(7) == str(int(labelled(s0))) and m.group(8) == str(int(labelled(ver)))
        ok = ok and m.group(9) == str(int(labelled(up)))
        return op, ok, ""
    if op == "dispatch":
        items = parse_items(p[2])
        v = int(p[3])
        return op, int(p[4]) == py_dispatch_c99(items, v) and int(p[5]) == py_dispatch_cfg(items, v), ""
    if op == "inline":
        m = re.match(r"E inline (\d+) (.*) => (.*) => (.*) eval (\d) (\d) (\d)$", line)
        if not m:
            return op, False, "unparsed"
        lab = "lab" + m.group(1)
        pr, v, u = sexp(m.group(2)), sexp(m.group(3)), sexp(m.group(4))
        ok = v == rebind(pr, lab) and u == pr
        ok = ok and [m.group(5), m.group(6), m.group(7)] == [str(int(eval_p(q, env_val))) for q in (pr, v, u)]
        # semantic: the rebound predicate under the caller (lab = callee Pre)
        # equals the original under the callee environment
        callee = lambda la, x: env_val(lab if la == "pre" else la, x)  # noqa: E731
        ok = ok and eval_p(v, env_val) == eval_p(pr, callee)
        return op, ok, ""
    if op == "inline_req":
        m = re.match(r"E inline_req (\d+) \[(.*)\] => \[(.*)\] => \[(.*)\]$", line)
        if not m:
            return op, False, "unparsed"
        lab = "lab" + m.group(1)

        def pl(s: str) -> list[Any]:
            return [sexp(x.strip()) for x in s.split(" ; ") if x.strip()]

        reqs, v, u = pl(m.group(2)), pl(m.group(3)), pl(m.group(4))
        return op, v == [rebind(q, lab) for q in reqs] and u == [], ""
    if op == "sf":
        m = re.match(
            r"E sf (\S*) pre=(\S+),(\S+),(\S+) ns=(\S+) al1=(\S+),(\S+),(\S+) al2=(\S+),(\S+),(\S+) "
            r"shape=(\d+),(\S+),(\d+),(\d);(\d+),(\S+),(\d+),(\d)$",
            line,
        )
        if not m:
            return op, False, "unparsed"
        c = sf_parse(m.group(1))
        up, writesany = sf_upstream_py(c)
        ver = sf_fixed_py(c)
        vec = lambda f: "".join(str(int(f(x))) for x in SF_XS)  # noqa: E731
        ok = m.group(2) == vec(lambda x: sf_pre(c, x))
        ok = ok and m.group(5) == vec(lambda x: all(not (b["special"] and b["assumes"](x)) for b in c["bhvs"]))
        ok = ok and m.group(3) == vec(lambda x: sf_pre(ver, x))
        ok = ok and m.group(4) == vec(lambda x: sf_pre(up, x))
        ok = (
            ok and m.group(6) == vec(lambda x: sf_allowed(c, x, 1)) and m.group(9) == vec(lambda x: sf_allowed(c, x, 2))
        )
        ok = (
            ok
            and m.group(7) == vec(lambda x: sf_allowed(ver, x, 1))
            and m.group(10) == vec(lambda x: sf_allowed(ver, x, 2))
        )
        ok = (
            ok
            and m.group(8) == vec(lambda x: sf_allowed(up, x, 1))
            and m.group(11) == vec(lambda x: sf_allowed(up, x, 2))
        )
        # verified: two-sided sf_spec (pre(t) <-> pre(c) /\ no_special(c), and allowed(t) <= allowed(c))
        for x_i in range(len(SF_XS)):
            want_pre = m.group(2)[x_i] == "1" and m.group(5)[x_i] == "1"
            ok = ok and ((m.group(3)[x_i] == "1") == want_pre)
            if m.group(3)[x_i] == "1":
                ok = ok and (m.group(7)[x_i] <= m.group(6)[x_i]) and (m.group(10)[x_i] <= m.group(9)[x_i])
        ok = (
            ok
            and int(m.group(12)) == len(ver["reqs"])
            and parse_assigns(m.group(13)) == ver["assigns"]
            and int(m.group(14)) == len(ver["bhvs"])
            and m.group(15) == str(int(ver["cd"]))
            and int(m.group(16)) == len(up["reqs"])
            and parse_assigns(m.group(17)) == up["assigns"]
            and int(m.group(18)) == len(up["bhvs"])
            and m.group(19) == str(int(up["cd"]))
        )
        return op, ok, "writesany" if writesany else ""
    if op == "collapse":
        lv, f = p[2], p[3]
        size = lambda k: 8 if k == "bool" else kinfo(k)[0]  # noqa: E731
        up = kinfo(lv)[1] == kinfo(f)[1] and size(lv) == size(f)
        ver_ok = up and ((lv == "bool") == (f == "bool"))
        lo, hi = rng(f)
        sound = all(conv(lv, v) == v for v in {lo, min(lo + 1, hi), max(hi - 1, lo), hi})
        return op, p[5] == str(int(up)) and p[4] == str(int(ver_ok)) and (not ver_ok or sound), ""
    if op == "oneret":
        _, rk, x0s, sexp_s, o, t = [x.strip() for x in line.split("|")]
        val = py_sim_oneret(sexp(sexp_s), int(x0s))
        if val is None:
            return op, False, "py sim returned none"
        return op, o == f"ret:{val}" and t == f"ret:{conv(rk, val)}", f"py ret:{val}"
    if op == "merge":
        m = re.match(r"E merge (\S+) => (.*)$", line)
        if not m:
            return op, False, "unparsed"
        tus = [] if m.group(1) == "-" else [[d for d in u.split(",") if d] for u in m.group(1).split("|")]
        ok = True
        for cell in m.group(2).split():
            ij, vals = cell.split("=")
            i, x = (int(t) for t in ij.split("."))
            sep, mv = vals.split("/")
            exp = c_link(tus, i, x)
            ok = ok and sep == exp and mv == exp
        return op, ok, ""
    if op == "keep":
        g = {}
        for it in p[2].split(";"):
            n, l_ = it.split(":")
            g[int(n)] = parse_list(l_)
        roots = parse_list(p[3])
        seen = set(roots)
        todo = list(roots)
        while todo:
            n = todo.pop()
            for y in g.get(n, []):
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        got = None if p[4] == "none" else set(parse_list(p[4]))
        return op, got == seen, ""
    return op, False, "unknown record"


def c_link(tus: list[list[str]], i: int, x: int) -> str:
    """value of identifier x referenced from translation unit i after
    linking (C99 6.2.2, 6.9.2): own static first (intra-TU tentative + init
    resolves to the unique initializer), then the external definition."""
    if 0 <= i < len(tus):
        s_inits: list[str] = []
        s_tent = False
        has_static = False
        for d in tus[i]:
            m = re.fullmatch(r"(\d+)([sx])(i\d+|t|e)", d)
            assert m
            if int(m.group(1)) == x and m.group(2) == "s":
                has_static = True
                if m.group(3).startswith("i"):
                    s_inits.append(m.group(3)[1:])
                elif m.group(3) == "t":
                    s_tent = True
        if has_static:
            if len(s_inits) == 1:
                return s_inits[0]
            if not s_inits and s_tent:
                return "0"
            return "none"
    inits, tent = [], False
    for u in tus:
        for d in u:
            m = re.fullmatch(r"(\d+)([sx])(i\d+|t|e)", d)
            assert m
            if int(m.group(1)) == x and m.group(2) == "x":
                if m.group(3).startswith("i"):
                    inits.append(m.group(3)[1:])
                elif m.group(3) == "t":
                    tent = True
    if len(inits) == 1:
        return inits[0]
    if not inits:
        return "0" if tent else "none"
    return "none"


def check_e(path: Path) -> Json:
    fam: dict[str, list[int]] = {}
    ops: dict[str, int] = {}
    failures: list[str] = []
    writesany = 0
    tmp_ids: dict[str, int] = {}
    tmp_dup = False
    for line in path.read_text(encoding="utf-8").splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] == "OPS":
            ops[p[1]] = int(p[2])
            continue
        if p[0] != "E":
            continue
        if p[1] == "tmp" and len(p) >= 4:
            k_name, tid = p[2], int(p[3])
            if k_name in tmp_ids and tmp_ids[k_name] != tid:
                tmp_dup = True
            elif k_name not in tmp_ids and tid in tmp_ids.values():
                tmp_dup = True
            tmp_ids[k_name] = tid
        try:
            op, ok, det = check_e_line(p, line)
        except (ValueError, KeyError, IndexError, AssertionError) as e:
            op, ok, det = p[1], False, f"exception {e!r}"
        writesany += det == "writesany"
        fam.setdefault(op, [0, 0])
        fam[op][0] += 1
        fam[op][1] += ok
        if not ok and len(failures) < 30:
            failures.append(line[:300] + (f"  ({det})" if det else ""))
    if tmp_dup:
        failures.append("E tmp: duplicate temporary id across distinct ikind")
    return {
        "families": fam,
        "ops": ops,
        "failures": failures,
        "failed": sum(v[0] - v[1] for v in fam.values()) + (1 if tmp_dup else 0),
        "sf_writesany_cases": writesany,
        "tmp_injective": not tmp_dup and len(tmp_ids) > 0,
    }


# mutants of the extracted code: (name, exact old text, replacement)
MUTANTS: list[tuple[str, str, str]] = [
    ("low_cond_drops_tresult", "SIf (c, (low tenv tmp x ((CCv k) :: os) r2),", "SIf (c, (low tenv tmp x os r2),"),
    ("collapse_ignores_bool", "(&&) (collapse_up lv f) (eqb (is_bool lv) (is_bool f))", "collapse_up lv f"),
    (
        "dispatch_sorts_head_default",
        "let verified_order =\n  order_by has_default",
        "let verified_order =\n  order_by head_default",
    ),
    (
        "entry_uses_residual_state",
        "unroll_annot_fixed Zarith_shim.z_zero n0 (dummy_la :: []) []",
        "unroll_annot_upstream Zarith_shim.z_zero n0 (dummy_la :: []) []",
    ),
    (
        "uac_uint_long_unsigned",
        "     | KLong -> KLong\n     | KULong -> KULong\n     | _ -> KUInt)",
        "     | KLong -> KULong\n     | KULong -> KULong\n     | _ -> KUInt)",
    ),
    ("rebind_keeps_pre", "| APre -> ALab l\n", "| APre -> APre\n"),
    (
        "sf_fixed_drops_negation",
        "(app c.c_requires (map (fun d x -> negb (d.b_assumes x)) (removed c)));",
        "c.c_requires;",
    ),
    ("unroll_continue_to_break", "| SContinue -> SGoto lc", "| SContinue -> SGoto lb"),
    ("retarget_keeps_goto", "(map (fun t -> if Zarith_shim.z_eqb t lid then bid else t)", "(map (fun t -> t)"),
    (
        "wrap_s_boundary",
        "  if Zarith_shim.z_leb\n       (Zarith_shim.z_pow (Zarith_shim.z_2p Zarith_shim.z_one)\n         (Zarith_shim.z_sub n0",
        "  if Zarith_shim.z_ltb\n       (Zarith_shim.z_pow (Zarith_shim.z_2p Zarith_shim.z_one)\n         (Zarith_shim.z_sub n0",
    ),
    (
        "copy_name_no_fresh",
        "    (Zarith_shim.z_max k\n      (Zarith_shim.z_add (max_suffix scope base) Zarith_shim.z_one))))",
        "    (k)))",
    ),
    (
        "inv_uses_upstream",
        "unroll_annot_fixed Zarith_shim.z_zero n0 [] (i :: [])",
        "unroll_annot_upstream Zarith_shim.z_zero n0 [] (i :: [])",
    ),
    (
        "sf_intersect_replaces",
        "| Some l2 -> Some (filter (fun y -> existsb (Zarith_shim.z_eqb y) l2) l1)",
        "| Some l2 -> Some l2",
    ),
    (
        "low_asgop_skips_op",
        "SSet (x, zero_off, (PBin (o, (pVar x), e)))",
        "SSet (x, zero_off, e)",
    ),
    (
        "low_postinc_skips_tmp",
        "SSet\n    (y, zero_off, (pVar (tmp (tenv x))))",
        "SSet\n    (y, zero_off, (pVar x))",
    ),
    (
        "inline_req_drops_annot",
        "IA_Assert (inline_fixed l p)",
        "IA_StmtContract (inline_fixed l p)",
    ),
    (
        "oneret_skips_assign",
        "SBlock (([], (SSet (r, zero_off, e))) :: (([], (SGoto lret)) :: []))",
        "SGoto lret",
    ),
    (
        "merge_tent_overrides_init",
        "| MTent -> MInit v",
        "| MTent -> MTent",
    ),
    (
        "rmtmps_skips_step",
        "app k (filter (fun y -> negb (mem y k)) (concat (map (refs_of g) k)))",
        "k",
    ),
]


def cmd_mutants(a: argparse.Namespace) -> int:
    src = Path(a.ml).read_text(encoding="utf-8")
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    names = []
    bad = 0
    for name, old, new in MUTANTS:
        if src.count(old) != 1:
            print(f"[diff-E] mutant {name}: pattern found {src.count(old)} times", file=sys.stderr)
            bad += 1
            continue
        (out / f"mut_{name}.ml").write_text(src.replace(old, new), encoding="utf-8", newline="\n")
        names.append(name)
    (out / "mutants.txt").write_text("\n".join(names) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-E] {len(names)}/{len(MUTANTS)} mutants written")
    return 1 if bad else 0


def part_e(e_out: Path | None, mutants_dir: Path | None, present: bool, declared: int) -> Json:
    if not present or e_out is None or not e_out.exists():
        return {
            "part": "E_extracted_differential",
            "status": "pending",
            "passed": False,
            "reason": "extracted OCaml or harness output absent",
        }
    res = check_e(e_out)
    muts = []
    if mutants_dir and (mutants_dir / "mutants.txt").exists():
        for name in (mutants_dir / "mutants.txt").read_text(encoding="utf-8").split():
            f = mutants_dir / f"e_{name}.txt"
            if not f.exists():
                muts.append({"mutant": name, "built": False, "caught": False})
                continue
            r = check_e(f)
            muts.append(
                {
                    "mutant": name,
                    "built": True,
                    "failed_records": r["failed"],
                    "caught": r["failed"] > 0,
                    "first_failure": r["failures"][:1],
                }
            )
    ops = res["ops"]
    checks = sum(v[0] for v in res["families"].values())
    passed = (
        res["failed"] == 0
        and res["tmp_injective"]
        and len(ops) == declared
        and all(n > 0 for n in ops.values())
        and checks >= 5000
        and len(muts) == len(MUTANTS)
        and all(m["caught"] for m in muts)
    )
    return {
        "part": "E_extracted_differential",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "checks": checks,
        "failed_checks": res["failed"],
        "failures": res["failures"],
        "record_families": {k: {"records": v[0], "agree": v[1]} for k, v in sorted(res["families"].items())},
        "ops_declared": declared,
        "ops_exercised": len(ops),
        "op_calls": dict(sorted(ops.items())),
        "sf_upstream_writesany_cases": res["sf_writesany_cases"],
        "tmp_injective": res["tmp_injective"],
        "mutants": muts,
        "mutants_caught": sum(1 for m in muts if m["caught"]),
    }


# ---------------------------------------------------------------------------
# report subcommand
# ---------------------------------------------------------------------------


def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def merge_a_extracted(pa: Json, path: Path | None) -> Json:
    out = dict(pa)
    if path is None or not path.exists():
        return out
    total = 0
    agree = 0
    bad: list[str] = []
    for ln in path.read_text(encoding="utf-8").splitlines():
        if ln.startswith("TOTAL "):
            total = int(ln.split()[1])
        elif ln.startswith("AGREE "):
            agree = int(ln.split()[1])
        elif ln.startswith("BAD "):
            bad.append(ln[4:])
    out["extracted_records"] = total
    out["extracted_agrees"] = agree
    out["extracted_mismatches"] = bad[:20]
    passed = bool(out.get("passed")) and total == out["records"] and agree == out["records"] and not bad
    out["passed"] = passed
    out["status"] = "passed" if passed else "failed"
    return out


def cmd_report(a: argparse.Namespace) -> int:
    build = Path(a.build)
    live = json.loads((build / "live.json").read_text(encoding="utf-8"))
    rocq = Path(a.rocq)
    ml = rocq / "extracted" / "cil_transform_core_rocq.ml"
    mli = rocq / "extracted" / "cil_transform_core_rocq.mli"
    present = ml.exists() and mli.exists()
    declared = len(re.findall(r"^val\s+api_\w+\s*:", mli.read_text(encoding="utf-8"), re.M)) if present else 0
    pa = merge_a_extracted(live["A"], Path(a.a_extracted) if a.a_extracted else None)
    lb = live["B"]
    pb = part_b(lb)
    pc = part_c(live["C"])
    d_live = live.get("D")
    model = parse_model(Path(a.d_model) if a.d_model else None)
    pd = part_d(d_live, model, present and bool(model))
    pe = part_e(Path(a.e_out) if a.e_out else None, Path(a.mutants) if a.mutants else None, present, declared)
    parts = {"A": pa, "B": pb, "C": pc, "D": pd, "E": pe}
    if any(p["status"] == "failed" for p in parts.values()):
        status = "failed"
    elif all(p["status"] == "passed" for p in parts.values()):
        status = "passed"
    else:
        status = "pending"
    report = {
        "tool": "Frama-C kernel AST lowering and transformations (cabs2cil, unfold_loops, cfg, inline, "
        "contract_special_float, oneret, mergecil, rmtmps)",
        "framac_version": live["framac_version"],
        "framac_source_commit": live["framac_source_commit"],
        "image": "framac-dropin-src:local",
        "rocq_image": "cil-transform-rocq:local",
        "network": "none",
        "seed": live["seed"],
        "jobs": live["jobs"],
        "extracted_sha256": {
            "extracted/cil_transform_core_rocq.ml": sha256(ml),
            "extracted/cil_transform_core_rocq.mli": sha256(mli),
        }
        if present
        else {},
        "status": status,
        "parts_passed": sum(1 for p in parts.values() if p["status"] == "passed"),
        "parts_pending": sum(1 for p in parts.values() if p["status"] == "pending"),
        "parts": parts,
        "live_defects": lb,
        "summary": {
            "live_defects": len(lb),
            "live_defects_reproduced": sum(1 for x in lb if x["reproduced_live"]),
            "controls_agree": sum(1 for x in lb if x["control_agrees"]),
            "github_issues": sorted(x["issue"] for x in lb),
            "oracle_records": pa["records"],
            "seeded_programs": pc["programs"],
            "seeded_runs": pc["runs"],
            "seeded_unexplained": pc["unexplained_count"],
            "structural_unexplained": pd.get("unexplained_count"),
            "extracted_checks": pe.get("checks", 0),
            "mutants_caught": pe.get("mutants_caught", 0),
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8", newline="\n")
    for k, p in parts.items():
        print(f"[diff-{k}] {p['status']}")
    print(f"[diff] status {status}: {report['parts_passed']}/5 parts passed, {report['parts_pending']} pending")
    return 0 if status in ("passed", "pending") else 1


def rebuild_da(raw: list[str], meta: dict[str, list[str]]) -> dict[str, str]:
    """map "i c v2 v3" -> printed x: the program prints "DA i c x" for the
    arguments (c, A[p], B[q]) in loop order"""
    vals = {t[1]: [lit_val(v) for v in t[2]] for t in DA_TYPES}
    out: dict[str, str] = {}
    counters: dict[str, int] = {}
    for ln in raw:
        p = ln.split()
        if len(p) != 4 or p[0] != "DA":
            continue
        i, c, x = p[1], p[2], p[3]
        n = counters.get(i, 0)
        counters[i] = n + 1
        _, t2, t3, _ = meta[i]
        pq = n % 4
        v2 = vals[t2][pq // 2]
        v3 = vals[t3][pq % 2]
        out[f"{i} {c} {v2} {v3}"] = x
    return out


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="command", required=True)
    lv = sub.add_parser("live")
    lv.add_argument("--build", required=True)
    lv.add_argument("--live-dir", required=True)
    lv.add_argument("--oracle", required=True)
    lv.add_argument("--jobs", type=int, default=4)
    lv.add_argument("--seed", type=int, default=42)
    lv.add_argument("--byte-identical-4way", action="store_true")
    lv.add_argument("--sanitizer-clean", action="store_true")
    mu = sub.add_parser("mutants")
    mu.add_argument("--ml", required=True)
    mu.add_argument("--out", required=True)
    rp = sub.add_parser("report")
    rp.add_argument("--build", required=True)
    rp.add_argument("--rocq", required=True)
    rp.add_argument("--out", required=True)
    rp.add_argument("--a-extracted", default="")
    rp.add_argument("--e-out", default="")
    rp.add_argument("--d-model", default="")
    rp.add_argument("--mutants", default="")
    a = ap.parse_args(argv[1:])
    if a.command == "live":
        return cmd_live(a)
    if a.command == "mutants":
        return cmd_mutants(a)
    return cmd_report(a)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
