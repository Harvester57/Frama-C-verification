#!/usr/bin/env python3
"""Part B live Frama-C 35.0~~dev differential defect runner for
SpecializedPlugins_core (Stage 46, SP-01 .. SP-36).

Usage:
  python3 -I partb_runner.py <live_dir> <out_partb_json>
  python3 -I partb_runner.py <live_dir> <probe_cmxs> <out_partb_json>

Runs all 36 live defect reproducers and paired controls in isolated temporary
directories (never mutating <live_dir>), verifies concrete stdout/stderr/exit
and gcc runtime assertions, and writes the structured JSON report.
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple


DEFAULT_TIMEOUT = 30
HANG_TIMEOUT = 4
WP_TIMEOUT = 25


def run_cmd(
    cmd: List[str],
    cwd: Path,
    timeout: int = DEFAULT_TIMEOUT,
    env_extra: Optional[Dict[str, str]] = None,
) -> Tuple[Optional[int], str, str, bool]:
    """Run subprocess with timeout. Returns (rc_or_None, stdout, stderr, timed_out)."""
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr, False
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return None, out, err, True


def compile_and_run_c(
    c_file: Path,
    work_dir: Path,
    exe_name: str,
    extra_flags: Optional[List[str]] = None,
) -> Tuple[int, str, str]:
    """Compile C file with gcc -O0 and execute it. Returns (exit_code, stdout, stderr)."""
    exe = work_dir / exe_name
    cc_cmd = ["gcc", "-O0"] + (extra_flags or []) + [str(c_file), "-o", str(exe)]
    rc, out, err, to = run_cmd(cc_cmd, work_dir, timeout=DEFAULT_TIMEOUT)
    if to or rc != 0:
        raise RuntimeError(f"gcc failed (rc={rc}, to={to}) on {c_file.name}: {err or out}")
    rc2, out2, err2, to2 = run_cmd([str(exe)], work_dir, timeout=DEFAULT_TIMEOUT)
    if to2 or rc2 is None:
        raise RuntimeError(f"executable {exe_name} timed out")
    return rc2, out2, err2


def compile_probe(live_dir: Path, build_dir: Path, fallback_cmxs: Optional[Path]) -> Path:
    probe_ml = live_dir / "partb_probe.ml"
    if not probe_ml.is_file():
        if fallback_cmxs and fallback_cmxs.is_file():
            return fallback_cmxs
        raise RuntimeError(f"partb_probe.ml not found in {live_dir}")
    probe_copy = build_dir / "partb_probe.ml"
    shutil.copy2(probe_ml, probe_copy)
    cmxs = build_dir / "partb_probe.cmxs"
    cmd = [
        "ocamlfind",
        "ocamlopt",
        "-package",
        "frama-c.kernel,frama-c-eva.core,frama-c-callgraph.core,frama-c-security_slicing.core",
        "-w",
        "+a-4-9-26-27-32..42-44-45-69-70",
        "-shared",
        str(probe_copy),
        "-o",
        str(cmxs),
    ]
    rc, out, err, to = run_cmd(cmd, build_dir, timeout=60)
    if to or rc != 0 or not cmxs.is_file():
        raise RuntimeError(f"Failed to compile partb_probe.ml (rc={rc}, to={to}):\n{out}\n{err}")
    return cmxs


def wp_all_proved(output: str) -> Tuple[bool, int, int]:
    """Parse WP summary 'Proved goals: X / Y'."""
    m = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", output)
    if not m:
        return False, 0, 0
    proved, total = int(m.group(1)), int(m.group(2))
    return (total > 0 and proved == total), proved, total


def extract_section(text: str, start_marker: str, end_markers: List[str]) -> str:
    idx = text.find(start_marker)
    if idx < 0:
        return ""
    sub = text[idx:]
    end = len(sub)
    for em in end_markers:
        pos = sub.find(em, len(start_marker))
        if pos != -1 and pos < end:
            end = pos
    return sub[:end]


def copy_files(live_dir: Path, work_dir: Path, names: List[str]) -> None:
    for name in names:
        shutil.copy2(live_dir / name, work_dir / name)


# ---------------------------------------------------------------------------
# Per-defect runners: return (reproduced_live, control_passed, bug_summary, ctl_summary)
# ---------------------------------------------------------------------------

def run_sp01(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp01.c", "bug_sp01.ya", "ctl_sp01.c", "ctl_sp01.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp01.ya", "bug_sp01.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    enum_b = extract_section(out_b, "enum aorai_States", ["};"])
    bug_ok = (not to_b and rc_b == 0 and "S1" in enum_b and "S2" not in enum_b)
    bug_sum = f"rc={rc_b}; S2 deleted from enum aorai_States" if bug_ok else f"FAIL rc={rc_b} to={to_b} enum={enum_b!r} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp01.ya", "ctl_sp01.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    enum_c = extract_section(out_c, "enum aorai_States", ["};"])
    ctl_ok = (not to_c and rc_c == 0 and "S2" in enum_c)
    ctl_sum = f"rc={rc_c}; S2 preserved in enum aorai_States" if ctl_ok else f"FAIL rc={rc_c} to={to_c} enum={enum_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp02(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp02.c", "bug_sp02.ya", "ctl_sp02.c", "ctl_sp02.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp02.ya", "bug_sp02.c",
         "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0
              and "assumes aorai_CurStates == S1;" in out_b
              and "x == 0 && y == 0" not in out_b)
    bug_sum = f"rc={rc_b}; XNOR guard collapsed to unconditional S1->S2" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp02.ya", "ctl_sp02.c",
         "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "x == 0 && y == 0" in out_c
              and "x != 0 && y == 1" in out_c)
    ctl_sum = f"rc={rc_c}; non-XNOR guard preserved in f_pre_func" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp03(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp03.c", "bug_sp03.ya", "ctl_sp03.c", "ctl_sp03.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp03.ya", "bug_sp03.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "S3" not in out_b and "S2" in out_b)
    bug_sum = f"rc={rc_b}; valid other-branch state S3 deleted from AST" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp03.ya", "ctl_sp03.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0 and "S3" in out_c and "1 == S3" in out_c)
    ctl_sum = f"rc={rc_c}; state S3 preserved with acceptance ensures 1 == S3" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp04(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp04.c", "bug_sp04.ya", "ctl_sp04.c", "ctl_sp04.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp04.ya", "bug_sp04.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "ensures \\false;" in out_b and "x >= y" in out_b)
    bug_sum = f"rc={rc_b}; x < y inverted at init, pruning S1 to ensures \\false" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp04.ya", "ctl_sp04.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0 and "ensures aorai_CurStates == S1;" in out_c and "ensures \\false;" not in out_c)
    ctl_sum = f"rc={rc_c}; x != y keeps S1 reachable and accepted" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp05(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp05.c", "bug_sp05.ya", "ctl_sp05.c", "ctl_sp05.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp05.ya", "bug_sp05.c",
         "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "3 <= aorai_counter" in out_b)
    bug_sum = f"rc={rc_b}; join kept unsound 3 <= aorai_counter instead of 1 <=" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp05.ya", "ctl_sp05.c",
         "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0 and "1 <= aorai_counter" in out_c and "3 <= aorai_counter" not in out_c)
    ctl_sum = f"rc={rc_c}; swapped branches yield sound 1 <= aorai_counter" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp06(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp06.c", "bug_sp06.ya", "ctl_sp06.c", "ctl_sp06.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp06.ya", "bug_sp06.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "requires \\false;" in out_b)
    bug_sum = f"rc={rc_b}; nested loop early return corrupted main contract to requires \\false" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp06.ya", "ctl_sp06.c",
         "-aorai-acceptance", "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "requires aorai_CurStates == S0;" in out_c
              and "requires \\false;" not in out_c)
    ctl_sum = f"rc={rc_c}; single loop early return preserves requires aorai_CurStates == S0" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp07(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp07.c", "bug_sp07.ya", "ctl_sp07.c", "ctl_sp07.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp07.ya", "bug_sp07.c",
         "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0
              and "ensures aorai_CurStates == S3 ==> aorai_m == 0;" in out_b
              and "aorai_m == \\at(1,Pre)" in out_b)
    bug_sum = f"rc={rc_b}; f contract contradicts aorai_m == 0 with aorai_m == 1" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp07.ya", "ctl_sp07.c",
         "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "ensures aorai_CurStates == S3 ==> aorai_m == 0;" in out_c
              and "aorai_m == \\at(1,Pre)" not in out_c)
    ctl_sum = f"rc={rc_c}; unmutated guard generates consistent postcondition" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp08(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp08.c", "bug_sp08.ya", "ctl_sp08.c", "ctl_sp08.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp08.ya", "bug_sp08.c",
         "-then-on", "aorai", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "aorai_m = 42;" not in out_b)
    bug_sum = f"rc={rc_b}; action aorai_m = 42 silently dropped from other transition" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp08.ya", "ctl_sp08.c",
         "-then-on", "aorai", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0 and "aorai_m = 42;" in out_c)
    ctl_sum = f"rc={rc_c}; explicit complement guard preserves aorai_m = 42" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp09(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp09.c", "bug_sp09.ya", "ctl_sp09.c", "ctl_sp09.ya"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "bug_sp09.ya", "bug_sp09.c",
         "-aorai-spec-off", "-then-on", "aorai", "-print"], work
    )
    main_pre_b = extract_section(out_b, "void main_pre_func", ["return;"])
    bug_ok = (not to_b and rc_b == 0
              and "aorai_CurStates = aorai_reject;" in main_pre_b
              and "aorai_CurStates = S1;" not in main_pre_b)
    bug_sum = f"rc={rc_b}; -aorai-spec-off unconditionally sets aorai_CurStates = aorai_reject" if bug_ok else f"FAIL rc={rc_b} to={to_b} body={main_pre_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-aorai-automata", "ctl_sp09.ya", "ctl_sp09.c",
         "-then-on", "aorai", "-print"], work
    )
    main_pre_c = extract_section(out_c, "void main_pre_func", ["return;"])
    ctl_ok = (not to_c and rc_c == 0 and "aorai_CurStates = S1;" in main_pre_c)
    ctl_sum = f"rc={rc_c}; default mode transitions main_pre_func to S1" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp10(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp10.c", "ctl_sp10.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_memmove",
         "-wp-prover", "alt-ergo", "-wp-timeout", "5", "bug_sp10.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_b, p_b, t_b = wp_all_proved(out_b)
    gcc_rc_b, _, _ = compile_and_run_c(work / "bug_sp10.c", work, "sp10_bug")
    bug_ok = (not to_b and rc_b == 0 and proved_b and gcc_rc_b == 2)
    bug_sum = f"WP proved {p_b}/{t_b} (false assert a[2]==1), gcc runtime a[2]={gcc_rc_b}" if bug_ok else f"FAIL rc={rc_b} wp={p_b}/{t_b} gcc={gcc_rc_b} err={err_b[:120]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_memmove",
         "-wp-prover", "alt-ergo", "-wp-timeout", "5", "ctl_sp10.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_c, p_c, t_c = wp_all_proved(out_c)
    gcc_rc_c, _, _ = compile_and_run_c(work / "ctl_sp10.c", work, "sp10_ctl")
    ctl_ok = (not to_c and rc_c == 0 and proved_c and gcc_rc_c == 2)
    ctl_sum = f"non-overlapping WP proved {p_c}/{t_c}, gcc agrees a[3]={gcc_rc_c}" if ctl_ok else f"FAIL rc={rc_c} wp={p_c}/{t_c} gcc={gcc_rc_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp11(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp11.c", "ctl_sp11.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_memset_arr",
         "-wp-prover", "alt-ergo", "-wp-timeout", "5", "bug_sp11.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_b, p_b, t_b = wp_all_proved(out_b)
    gcc_rc_b, _, _ = compile_and_run_c(work / "bug_sp11.c", work, "sp11_bug")
    bug_ok = (not to_b and rc_b == 0 and proved_b and gcc_rc_b == 1)
    bug_sum = f"WP proved {p_b}/{t_b} (false assert a[1][0]==0), gcc runtime a[1][0]={gcc_rc_b}" if bug_ok else f"FAIL rc={rc_b} wp={p_b}/{t_b} gcc={gcc_rc_b}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_memset_int",
         "-wp-prover", "alt-ergo", "-wp-timeout", "3", "ctl_sp11.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_c, p_c, t_c = wp_all_proved(out_c)
    ctl_ok = (not to_c and rc_c == 0 and not proved_c and "aligned_end" in out_c)
    ctl_sum = f"int[2] memset(6) rejected aligned_end ({p_c}/{t_c} proved)" if ctl_ok else f"FAIL rc={rc_c} wp={p_c}/{t_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp12(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp12.c", "ctl_sp12.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_float",
         "-wp-prover", "alt-ergo", "-wp-timeout", "5", "bug_sp12.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_b, p_b, t_b = wp_all_proved(out_b)
    gcc_rc_b, _, _ = compile_and_run_c(work / "bug_sp12.c", work, "sp12_bug")
    bug_ok = (not to_b and rc_b == 0 and proved_b and gcc_rc_b == 1)
    bug_sum = f"WP proved {p_b}/{t_b} (false memcmp(+0.0,-0.0)==0), gcc returned non-zero (rc={gcc_rc_b})" if bug_ok else f"FAIL rc={rc_b} wp={p_b}/{t_b} gcc={gcc_rc_b}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-wp", "-wp-fct", "test_float",
         "-wp-prover", "alt-ergo", "-wp-timeout", "2", "ctl_sp12.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_c, p_c, t_c = wp_all_proved(out_c)
    ctl_ok = (not to_c and rc_c == 0 and not proved_c and p_c < t_c)
    ctl_sum = f"without -instantiate, WP did not prove false assert ({p_c}/{t_c} proved)" if ctl_ok else f"FAIL rc={rc_c} wp={p_c}/{t_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp13(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp13.c", "ctl_sp13.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-print", "bug_sp13.c"], work
    )
    bug_ok = (not to_b and rc_b == 0
              and "0 <= j0 < num ==> *(\\result + j0) == 0" in out_b
              and "i < 0 && i >" in out_b)
    bug_sum = f"rc={rc_b}; calloc quantifies 0 <= j0 < num and never_allocable uses &&" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-print", "ctl_sp13.c"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "\\let __fc_flexlen = (size - 4) / 4;" in out_c
              and "0 <= j1 < __fc_flexlen" in out_c
              and "i < 0 && i >" not in out_c)
    ctl_sum = f"rc={rc_c}; stdlib.h avoids && axiom and FAM divides (size - 4) / 4" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp14(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp14.c", "ctl_sp14.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-instantiate", "-wp", "-wp-fct", "test_memcpy",
         "-wp-prover", "alt-ergo", "-wp-timeout", "5", "bug_sp14.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_b, p_b, t_b = wp_all_proved(out_b)
    gcc_rc_b, _, _ = compile_and_run_c(work / "bug_sp14.c", work, "sp14_bug", extra_flags=["-fno-builtin"])
    bug_ok = (not to_b and rc_b == 0 and proved_b and gcc_rc_b == 1)
    bug_sum = f"WP proved {p_b}/{t_b} (false my_flag==0 on hijacked memcpy), gcc returned {gcc_rc_b}" if bug_ok else f"FAIL rc={rc_b} wp={p_b}/{t_b} gcc={gcc_rc_b}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-wp", "-wp-fct", "test_memcpy",
         "-wp-prover", "alt-ergo", "-wp-timeout", "2", "ctl_sp14.c"],
        work, timeout=WP_TIMEOUT
    )
    proved_c, p_c, t_c = wp_all_proved(out_c)
    gcc_rc_c, _, _ = compile_and_run_c(work / "ctl_sp14.c", work, "sp14_ctl", extra_flags=["-fno-builtin"])
    ctl_ok = (not to_c and rc_c == 0 and not proved_c and p_c < t_c and gcc_rc_c == 1)
    ctl_sum = f"without -instantiate, WP did not prove false assert ({p_c}/{t_c} proved), gcc returned {gcc_rc_c}" if ctl_ok else f"FAIL rc={rc_c} wp={p_c}/{t_c} gcc={gcc_rc_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp15(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp15.c", "ctl_sp15.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-acsl-import-unroll-loop-conditions", "-eva", "bug_sp15.c"], work
    )
    gcc_rc_b, _, _ = compile_and_run_c(work / "bug_sp15.c", work, "sp15_bug")
    bug_ok = (not to_b and rc_b == 0 and "NON TERMINATING FUNCTION" in out_b and gcc_rc_b == 40)
    bug_sum = f"rc={rc_b}; unroll-loop-conditions caused NON TERMINATING FUNCTION, gcc returned {gcc_rc_b}" if bug_ok else f"FAIL rc={rc_b} gcc={gcc_rc_b} err={err_b[:120]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-eva", "ctl_sp15.c"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "NON TERMINATING FUNCTION" not in out_c
              and "40" in out_c)
    ctl_sum = f"rc={rc_c}; plain -eva terminates with sum == 40" if ctl_ok else f"FAIL rc={rc_c} to={to_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp16(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp16.c", "bug_sp16.acsl", "ctl_sp16.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-acsl-import", "bug_sp16.acsl", "-check", "-print", "bug_sp16.c"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "\\at(x_0,Pre) == 10" in out_b)
    bug_sum = f"rc={rc_b}; \\at(x, Pre) bound shadowing local x_0" if bug_ok else f"FAIL rc={rc_b} to={to_b} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp16.c"], work
    )
    combined_c = out_c + err_c
    ctl_ok = (not to_c and rc_c == 1 and ("unbound logic variable x" in combined_c or "annot-error" in combined_c))
    ctl_sum = f"rc={rc_c}; inline ACSL properly rejected shadowing local at Pre" if ctl_ok else f"FAIL rc={rc_c} out={combined_c[:160]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp17(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp17.c", "bug_sp17.acsl", "ctl_sp17.c", "ctl_sp17.acsl", "ctl_sp17_inc.acsl"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-acsl-import", "bug_sp17.acsl", "-print", "bug_sp17.c"],
        work, timeout=HANG_TIMEOUT
    )
    bug_ok = to_b or (rc_b not in (0, None) and "Stack overflow" in (out_b + err_b))
    bug_sum = f"cyclic include hung past {HANG_TIMEOUT}s timeout" if to_b else (
        f"cyclic include crashed rc={rc_b}" if bug_ok else f"FAIL rc={rc_b} to={to_b}"
    )

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-acsl-import", "ctl_sp17.acsl", "-print", "ctl_sp17.c"],
        work, timeout=DEFAULT_TIMEOUT
    )
    ctl_ok = (not to_c and rc_c == 0 and "assigns \\nothing;" in out_c)
    ctl_sum = f"rc={rc_c}; acyclic include imported cleanly" if ctl_ok else f"FAIL rc={rc_c} to={to_c} err={err_c[:160]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp18(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp18.c", "ctl_sp18.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-inout", "bug_sp18.c"], work)
    sec_b = extract_section(out_b, "InOut (internal) for function main:", ["[inout]"])
    op_in_b = extract_section(sec_b, "Operational inputs:", ["Operational inputs on termination:", "Sure outputs:"])
    bug_ok = (not to_b and rc_b == 0 and "c" in op_in_b and re.search(r"\bg\b", op_in_b) is None)
    bug_sum = f"rc={rc_b}; main Operational inputs dropped g ({op_in_b.strip()!r})" if bug_ok else f"FAIL rc={rc_b} op_in={op_in_b!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-inout", "ctl_sp18.c"], work)
    sec_c = extract_section(out_c, "InOut (internal) for function main:", ["[inout]"])
    op_in_c = extract_section(sec_c, "Operational inputs:", ["Operational inputs on termination:", "Sure outputs:"])
    ctl_ok = (not to_c and rc_c == 0 and re.search(r"\bg\b", op_in_c) is not None and re.search(r"\bc\b", op_in_c) is not None)
    ctl_sum = f"rc={rc_c}; terminating callee preserves g and c in Operational inputs" if ctl_ok else f"FAIL rc={rc_c} op_in={op_in_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp19(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp19.c", "ctl_sp19.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-inout", "bug_sp19.c"], work)
    sec_b = extract_section(out_b, "InOut (internal) for function f:", ["InOut (internal)", "[inout]"])
    term_b = extract_section(sec_b, "Operational inputs on termination:", ["Sure outputs:"])
    bug_ok = (not to_b and rc_b == 0 and "\\nothing" in term_b and re.search(r"\bg\b", term_b) is None)
    bug_sum = f"rc={rc_b}; scalar array init dropped g from Operational inputs on termination" if bug_ok else f"FAIL rc={rc_b} term={term_b!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-inout", "ctl_sp19.c"], work)
    sec_c = extract_section(out_c, "InOut (internal) for function f:", ["InOut (internal)", "[inout]"])
    term_c = extract_section(sec_c, "Operational inputs on termination:", ["Sure outputs:"])
    ctl_ok = (not to_c and rc_c == 0 and re.search(r"\bg\b", term_c) is not None)
    ctl_sum = f"rc={rc_c}; struct CompoundInit preserves g in Operational inputs on termination" if ctl_ok else f"FAIL rc={rc_c} term={term_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp20(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp20.c", "ctl_sp20.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-inout", "-input", "bug_sp20.c"], work)
    sec_b = extract_section(out_b, "InOut (internal) for function main:", ["[inout]"])
    op_in_b = extract_section(sec_b, "Operational inputs:", ["Operational inputs on termination:"])
    sure_b = extract_section(sec_b, "Sure outputs:", ["[inout]"])
    bug_ok = (not to_b and rc_b == 0 and "\\nothing" in op_in_b and re.search(r"\bv\b", sure_b) is not None)
    bug_sum = f"rc={rc_b}; volatile write put v in Sure outputs and erased v from Operational inputs" if bug_ok else f"FAIL rc={rc_b} op_in={op_in_b!r} sure={sure_b!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-inout", "-input", "ctl_sp20.c"], work)
    sec_c = extract_section(out_c, "InOut (internal) for function main:", ["[inout]"])
    op_in_c = extract_section(sec_c, "Operational inputs:", ["Operational inputs on termination:"])
    ctl_ok = (not to_c and rc_c == 0 and re.search(r"\bv\b", op_in_c) is not None)
    ctl_sum = f"rc={rc_c}; read-only volatile v reported in Operational inputs" if ctl_ok else f"FAIL rc={rc_c} op_in={op_in_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp21(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp21.c", "ctl_sp21.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-deref", "bug_sp21.c"], work)
    sec_b = extract_section(out_b, "Derefs for function main:", ["[inout]"])
    bug_ok = (not to_b and rc_b == 0 and "s.a" in sec_b and "s.b" not in sec_b)
    bug_sum = f"rc={rc_b}; p->b deref misreported as s.a instead of s.b" if bug_ok else f"FAIL rc={rc_b} sec={sec_b!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-deref", "ctl_sp21.c"], work)
    sec_c = extract_section(out_c, "Derefs for function main:", ["[inout]"])
    ctl_ok = (not to_c and rc_c == 0 and "s.b" in sec_c)
    ctl_sum = f"rc={rc_c}; direct pointer *(&s.b) accurately reported s.b" if ctl_ok else f"FAIL rc={rc_c} sec={sec_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp22(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp22.c", "ctl_sp22.c"])
    dot_b = work / "bug_sp22.dot"
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-cg-no-services", "-cg-roots", "leaf", "-cg", str(dot_b), "bug_sp22.c"], work
    )
    txt_b = dot_b.read_text(encoding="utf-8", errors="replace") if dot_b.is_file() else ""
    bug_ok = (not to_b and rc_b == 0 and dot_b.is_file() and "leaf" not in txt_b)
    bug_sum = f"rc={rc_b}; -cg-roots leaf emitted empty subgraph omitting leaf" if bug_ok else f"FAIL rc={rc_b} dot={txt_b!r}"

    dot_c = work / "ctl_sp22.dot"
    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-cg-no-services", "-cg-roots", "main", "-cg", str(dot_c), "ctl_sp22.c"], work
    )
    txt_c = dot_c.read_text(encoding="utf-8", errors="replace") if dot_c.is_file() else ""
    ctl_ok = (not to_c and rc_c == 0 and dot_c.is_file() and "main" in txt_c and "leaf" in txt_c)
    ctl_sum = f"rc={rc_c}; -cg-roots main emitted both main and leaf" if ctl_ok else f"FAIL rc={rc_c} dot={txt_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp23(live: Path, work: Path, probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp23.c", "ctl_sp23.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "bug_sp23.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP23_nb_calls"}
    )
    bug_ok = (not to_b and rc_b == 0 and "SP23_NB_EDGES=1" in out_b and "SP23_NB_CALLS=0" in out_b)
    bug_sum = f"rc={rc_b}; Cg.G.nb_edges=1 but Uses.nb_calls()=0 (divided by 2)" if bug_ok else f"FAIL rc={rc_b} out={out_b!r} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp23.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP23_nb_calls"}
    )
    ctl_ok = (not to_c and rc_c == 0 and "SP23_NB_EDGES=0" in out_c and "SP23_NB_CALLS=0" in out_c)
    ctl_sum = f"rc={rc_c}; 0 edges yields nb_edges=0 and nb_calls=0" if ctl_ok else f"FAIL rc={rc_c} out={out_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp24(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp24.c", "ctl_sp24.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-loop", "bug_sp24.c"], work)
    bug_ok = (not to_b and rc_b == 0 and re.search(r":\s*10\b", out_b) is not None and re.search(r":\s*11\b", out_b) is None)
    bug_sum = f"rc={rc_b}; while(1) if(i>10) break under-reported as 10 (actual 11)" if bug_ok else f"FAIL rc={rc_b} out={out_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-loop", "ctl_sp24.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and re.search(r":\s*11\b", out_c) is not None)
    ctl_sum = f"rc={rc_c}; for(i=0; i<=10; i++) accurately reported 11" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp25(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp25.c", "ctl_sp25.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-loop", "bug_sp25.c"], work)
    bug_ok = (not to_b and rc_b == 0 and re.search(r":\s*10\b", out_b) is not None)
    bug_sum = f"rc={rc_b}; infinite loop with i=reset() falsely bounded at 10" if bug_ok else f"FAIL rc={rc_b} out={out_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-loop", "ctl_sp25.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and re.search(r":\s*10\b", out_c) is None)
    ctl_sum = f"rc={rc_c}; address-taken &i counter cleanly refused finite bound" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp26(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp26.c", "ctl_sp26.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-loop", "bug_sp26.c"], work)
    bug_ok = (not to_b and rc_b == 0 and re.search(r":\s*5\b", out_b) is not None and re.search(r":\s*15\b", out_b) is None)
    bug_sum = f"rc={rc_b}; descending i+5>0 under-reported as 5 (actual 15)" if bug_ok else f"FAIL rc={rc_b} out={out_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-loop", "ctl_sp26.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and re.search(r":\s*15\b", out_c) is not None)
    ctl_sum = f"rc={rc_c}; ascending i+5<20 accurately reported 15" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp27(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp27.c", "ctl_sp27.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-loop", "bug_sp27.c"], work, timeout=HANG_TIMEOUT
    )
    bug_ok = to_b or (rc_b == 125 and "Stack overflow" in (out_b + err_b))
    bug_sum = f"unreachable loop hung past {HANG_TIMEOUT}s timeout" if to_b else (
        f"unreachable loop stack-overflowed rc={rc_b}" if bug_ok else f"FAIL rc={rc_b} to={to_b}"
    )

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-loop", "ctl_sp27.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and re.search(r":\s*10\b", out_c) is not None)
    ctl_sum = f"rc={rc_c}; without unreachable loop, -loop terminates and reports 10" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp28(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp28.c", "ctl_sp28.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-eva", "-nonterm", "bug_sp28.c"], work)
    bug_ok = (not to_b and rc_b == 0 and "non-terminating" not in out_b and "[nonterm:stmt]" not in out_b)
    bug_sum = f"rc={rc_b}; goto infinite loop produced zero nonterm warnings" if bug_ok else f"FAIL rc={rc_b} out={out_b[-240:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-eva", "-nonterm", "ctl_sp28.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and "non-terminating loop" in out_c)
    ctl_sum = f"rc={rc_c}; while(1) infinite loop emitted non-terminating loop warning" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-240:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp29(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp29.c", "ctl_sp29.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-eva", "-nonterm", "bug_sp29.c"], work)
    bug_ok = (not to_b and rc_b == 0 and "non-terminating" not in out_b)
    bug_sum = f"rc={rc_b}; terminates \\false spec produced zero nonterm warnings" if bug_ok else f"FAIL rc={rc_b} out={out_b[-240:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-eva", "-nonterm", "ctl_sp29.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and "non-terminating function call" in out_c)
    ctl_sum = f"rc={rc_c}; ensures \\false spec emitted non-terminating function call warning" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-240:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp30(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp30.c", "ctl_sp30.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "bug_sp30.c", "-volatile", "-then-on", "Volatile", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0 and "rd_int((int volatile *)(& p))" in out_b)
    bug_sum = f"rc={rc_b}; *p hook wrongly injected onto pointer read &p" if bug_ok else f"FAIL rc={rc_b} out={out_b[-240:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp30.c", "-volatile", "-then-on", "Volatile", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0 and "rd_int((int volatile *)(& p))" not in out_c and "int volatile *q = p;" in out_c)
    ctl_sum = f"rc={rc_c}; non-volatile pointer read q = p preserved untouched" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-240:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp31(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp31.c", "ctl_sp31.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "bug_sp31.c", "-volatile", "-volatile-binding", "wr_int",
         "-then-on", "Volatile", "-print"], work
    )
    bug_ok = (not to_b and rc_b == 0
              and "int volatile x = 42;" in out_b
              and "wr_int(& x,99);" in out_b
              and "wr_int(& x,42);" not in out_b)
    bug_sum = f"rc={rc_b}; Local_init x = 42 left unhooked while x = 99 was hooked" if bug_ok else f"FAIL rc={rc_b} out={out_b[-240:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp31.c", "-volatile", "-volatile-binding", "wr_int",
         "-then-on", "Volatile", "-print"], work
    )
    ctl_ok = (not to_c and rc_c == 0
              and "wr_int(& x,42);" in out_c
              and "wr_int(& x,99);" in out_c)
    ctl_sum = f"rc={rc_c}; separate Set x = 42 and x = 99 both hooked" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-240:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp32(live: Path, work: Path, probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp32.c", "ctl_sp32.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "bug_sp32.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP32_sec_addr"}
    )
    m_imp = re.search(r"SP32_IMPACT_COUNT=(\d+)", out_b)
    imp_n = int(m_imp.group(1)) if m_imp else -1
    bug_ok = (not to_b and rc_b == 0 and "SP32_FORWARD_COUNT=0" in out_b and imp_n >= 3)
    bug_sum = f"rc={rc_b}; get_forward_component=0 (missed arr[secret] leak) vs impact={imp_n}" if bug_ok else f"FAIL rc={rc_b} out={out_b!r} err={err_b[:160]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp32.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP32_sec_addr"}
    )
    m_fwd_c = re.search(r"SP32_FORWARD_COUNT=(\d+)", out_c)
    fwd_c = int(m_fwd_c.group(1)) if m_fwd_c else -1
    ctl_ok = (not to_c and rc_c == 0 and fwd_c >= 2)
    ctl_sum = f"rc={rc_c}; direct data flow detected by get_forward_component={fwd_c}" if ctl_ok else f"FAIL rc={rc_c} out={out_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp33(live: Path, work: Path, probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp33.c", "ctl_sp33.c"])
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "-no-variadic-translation", "bug_sp33.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP33_sec_top_crash"}
    )
    combined_b = out_b + err_b
    bug_ok = (not to_b and rc_b == 125 and "Top" in combined_b)
    bug_sum = f"rc={rc_b}; impact_analysis crashed with uncaught Pdg.Top" if bug_ok else f"FAIL rc={rc_b} out={combined_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "-no-variadic-translation", "ctl_sp33.c", "-load-module", str(probe)],
        work, env_extra={"SP_PROBE_MODE": "SP33_sec_top_crash"}
    )
    ctl_ok = (not to_c and rc_c == 0 and "SP33_IMPACT_OK=true" in out_c)
    ctl_sum = f"rc={rc_c}; non-variadic impact_analysis succeeded cleanly" if ctl_ok else f"FAIL rc={rc_c} out={out_c!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp34(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp34.c", "ctl_sp34.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-scf", "bug_sp34.c"], work)
    bug_ok = (not to_b and rc_b == 0 and "int x = 0;" in out_b and "v * 0" not in out_b)
    bug_sum = f"rc={rc_b}; -scf folded volatile v * 0 to constant int x = 0" if bug_ok else f"FAIL rc={rc_b} out={out_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-scf", "ctl_sp34.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and "int x = v;" in out_c)
    ctl_sum = f"rc={rc_c}; direct volatile read int x = v preserved" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp35(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp35.c", "ctl_sp35.c"])
    out_b_c = work / "bug_sp35_folded.c"
    rc_b, out_b, err_b, to_b = run_cmd(
        ["frama-c", "-no-unicode", "bug_sp35.c", "-scf", "-then-on", "propagated",
         "-ocode", str(out_b_c), "-print"], work
    )
    orig_rc_b, _, _ = compile_and_run_c(work / "bug_sp35.c", work, "sp35_orig")
    fold_rc_b = -1
    if out_b_c.is_file():
        fold_rc_b, _, _ = compile_and_run_c(out_b_c, work, "sp35_fold")
    folded_txt_b = out_b_c.read_text(encoding="utf-8", errors="replace") if out_b_c.is_file() else ""
    bug_ok = (not to_b and rc_b == 0 and "0.333333333333" in folded_txt_b and orig_rc_b == 1 and fold_rc_b == 0)
    bug_sum = f"rc={rc_b}; double 1.0/3.0 truncated to 0.333333333333, flipping gcc exit {orig_rc_b}->{fold_rc_b}" if bug_ok else f"FAIL rc={rc_b} orig={orig_rc_b} fold={fold_rc_b}"

    out_c_c = work / "ctl_sp35_folded.c"
    rc_c, out_c, err_c, to_c = run_cmd(
        ["frama-c", "-no-unicode", "ctl_sp35.c", "-scf", "-then-on", "propagated",
         "-ocode", str(out_c_c), "-print"], work
    )
    orig_rc_c, _, _ = compile_and_run_c(work / "ctl_sp35.c", work, "sp35_ctl_orig")
    fold_rc_c = -1
    if out_c_c.is_file():
        fold_rc_c, _, _ = compile_and_run_c(out_c_c, work, "sp35_ctl_fold")
    ctl_ok = (not to_c and rc_c == 0 and orig_rc_c == 1 and fold_rc_c == 1)
    ctl_sum = f"rc={rc_c}; exact dyadic 0.5 preserves gcc exit {orig_rc_c}->{fold_rc_c}" if ctl_ok else f"FAIL rc={rc_c} orig={orig_rc_c} fold={fold_rc_c}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


def run_sp36(live: Path, work: Path, _probe: Path) -> Tuple[bool, bool, str, str]:
    copy_files(live, work, ["bug_sp36.c", "ctl_sp36.c"])
    rc_b, out_b, err_b, to_b = run_cmd(["frama-c", "-no-unicode", "-scf", "bug_sp36.c"], work)
    bug_ok = (not to_b and rc_b == 0 and "int y = 10;" in out_b and "10 / x" not in out_b)
    bug_sum = f"rc={rc_b}; -scf folded faulting 10 / x to constant int y = 10" if bug_ok else f"FAIL rc={rc_b} out={out_b[-200:]!r}"

    rc_c, out_c, err_c, to_c = run_cmd(["frama-c", "-no-unicode", "-scf", "ctl_sp36.c"], work)
    ctl_ok = (not to_c and rc_c == 0 and "10 / x" in out_c)
    ctl_sum = f"rc={rc_c}; non-singleton UB-free 10 / x preserved" if ctl_ok else f"FAIL rc={rc_c} out={out_c[-200:]!r}"
    return bug_ok, ctl_ok, bug_sum, ctl_sum


RUNNERS: Dict[str, Callable[[Path, Path, Path], Tuple[bool, bool, str, str]]] = {
    "SP-01": run_sp01, "SP-02": run_sp02, "SP-03": run_sp03, "SP-04": run_sp04,
    "SP-05": run_sp05, "SP-06": run_sp06, "SP-07": run_sp07, "SP-08": run_sp08,
    "SP-09": run_sp09, "SP-10": run_sp10, "SP-11": run_sp11, "SP-12": run_sp12,
    "SP-13": run_sp13, "SP-14": run_sp14, "SP-15": run_sp15, "SP-16": run_sp16,
    "SP-17": run_sp17, "SP-18": run_sp18, "SP-19": run_sp19, "SP-20": run_sp20,
    "SP-21": run_sp21, "SP-22": run_sp22, "SP-23": run_sp23, "SP-24": run_sp24,
    "SP-25": run_sp25, "SP-26": run_sp26, "SP-27": run_sp27, "SP-28": run_sp28,
    "SP-29": run_sp29, "SP-30": run_sp30, "SP-31": run_sp31, "SP-32": run_sp32,
    "SP-33": run_sp33, "SP-34": run_sp34, "SP-35": run_sp35, "SP-36": run_sp36,
}


def run_one_defect(entry: dict, live_dir: Path, root_tmp: Path, probe_cmxs: Path) -> dict:
    sp_id = entry["id"]
    work = root_tmp / sp_id.lower().replace("-", "_")
    work.mkdir(parents=True, exist_ok=True)
    fn = RUNNERS[sp_id]
    try:
        reproduced, ctl_ok, bug_sum, ctl_sum = fn(live_dir, work, probe_cmxs)
    except Exception as exc:
        reproduced, ctl_ok = False, False
        bug_sum = f"EXCEPTION: {exc}"
        ctl_sum = f"EXCEPTION: {exc}"
    return {
        "id": sp_id,
        "plugin": entry["plugin"],
        "stem": entry["stem"],
        "github_issue": entry["github_issue"],
        "failure_class": entry["failure_class"],
        "reproduced_live": bool(reproduced),
        "control_passed": bool(ctl_ok),
        "bug_summary": bug_sum,
        "control_summary": ctl_sum,
    }


def main(argv: List[str]) -> int:
    if len(argv) == 3:
        live_dir = Path(argv[1]).resolve()
        probe_arg: Optional[Path] = None
        out_json = Path(argv[2]).resolve()
    elif len(argv) == 4:
        live_dir = Path(argv[1]).resolve()
        probe_arg = Path(argv[2]).resolve()
        out_json = Path(argv[3]).resolve()
    else:
        print(
            "Usage: python3 -I partb_runner.py <live_dir> [<probe_cmxs>] <out_partb_json>",
            file=sys.stderr,
        )
        return 2

    manifest_path = live_dir / "manifest.json"
    if not manifest_path.is_file():
        print(f"[partb] manifest.json not found in {live_dir}", file=sys.stderr)
        return 2

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    defects = manifest["defects"]
    t0 = time.monotonic()

    workers = max(1, int(os.environ.get("DIFF_JOBS", "4")))
    with tempfile.TemporaryDirectory(prefix="sp_partb_") as tmp_str:
        tmp_dir = Path(tmp_str)
        probe_build = tmp_dir / "probe_build"
        probe_build.mkdir(parents=True, exist_ok=True)
        probe_cmxs = compile_probe(live_dir, probe_build, probe_arg)

        results_by_id: Dict[str, dict] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {
                pool.submit(run_one_defect, entry, live_dir, tmp_dir, probe_cmxs): entry["id"]
                for entry in defects
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                results_by_id[res["id"]] = res

    ordered = [results_by_id[entry["id"]] for entry in defects]
    reproduced_count = sum(1 for r in ordered if r["reproduced_live"])
    control_count = sum(1 for r in ordered if r["control_passed"])
    total = len(ordered)
    all_ok = (total == 36 and reproduced_count == 36 and control_count == 36)

    report = {
        "status": "passed" if all_ok else "failed",
        "defects_total": total,
        "defects_reproduced": reproduced_count,
        "controls_passed": control_count,
        "live_defects": ordered,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    elapsed = time.monotonic() - t0
    print(
        f"[partb] status={report['status']} reproduced={reproduced_count}/{total} "
        f"controls={control_count}/{total} elapsed={elapsed:.1f}s"
    )
    if not all_ok:
        for r in ordered:
            if not (r["reproduced_live"] and r["control_passed"]):
                print(
                    f"[partb] FAIL {r['id']} ({r['stem']}): "
                    f"reproduced={r['reproduced_live']} ({r['bug_summary']}) | "
                    f"control={r['control_passed']} ({r['control_summary']})",
                    file=sys.stderr,
                )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
