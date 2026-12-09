"""Deterministic Part C corpus generator for Stage 47 (KernelStdlibAux_core).

Generates ``--count`` (default 60) seeded, strictly UB-free C99 + ACSL programs
balanced across all 6 Stage 47 families (10 per family at ``--count 60``):
  0. ``variadic``   - scanf scansets/%Nc/mutable fmt/single-%c/snprintf/va_start
  1. ``analysis``   - VLA switch default:goto/bitfield volatile/sequenced struct
  2. ``printing``   - dangling-else loop/real vs int div/C99 escapes & exprs
  3. ``libc-core``  - strcasecmp/isblank/nrand48/strtod/memset/strcmp/imaxdiv
  4. ``libc-math``  - frexp(neg/pos)/isfinite(DBL_MAX)/fmod/sqrt exact squares
  5. ``libc-posix`` - strftime/clock_gettime/pipe+dup/socketpair+recv/msgrcv

Each generated ``prog_NN.c`` contains a single labelled ACSL assertion
``/*@ assert A: ...; */`` (for Frama-C Eva/WP/Print) and a ``#ifdef RUN``
``main()`` harness that evaluates the exact C99/POSIX/IEEE-754 ground truth at
run time and prints ``TRUTH 0|1`` followed by ``DONE``.

Outputs:
  - ``prog_00.c`` .. ``prog_{count-1:02d}.c``
  - ``partc_corpus.json`` (machine-readable manifest with family, pattern,
    expected_truth, tracked_defect, frama_c_mode, compile_flags, assertion)
  - ``partc_corpus.txt``  (line-oriented tokens for the extracted Rocq model)
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

FAMILIES: tuple[str, ...] = (
    "variadic",
    "analysis",
    "printing",
    "libc-core",
    "libc-math",
    "libc-posix",
)


def make_variadic_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded variadic C99 + ACSL program."""
    if slot < 3:
        # Defect probe KSA_VAR_01: %[a-z] scanset overwrites buf[1], but Frama-C
        # only assigns *param0 and proves buf[1] == sentinel valid.
        sentinel = chr(ord("A") + (slot % 10))
        words = ["hello", "world", "alpha", "gamma", "delta", "omega"]
        word = rng.choice(words)
        acsl = f"buf[1] == '{sentinel}'"
        src = (
            "#include <stdio.h>\n"
            "int f(void) {\n"
            f"  char buf[8] = \"{sentinel * 7}\";\n"
            f"  sscanf(\"{word}\", \"%[a-z]\", buf);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return buf[1] == '{sentinel}';\n"
            "}\n"
            "#ifdef RUN\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "variadic",
            "pattern": "var_scanset_underassign",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_VAR_01",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"VAR_SCANSET {word} {ord(sentinel)}",
            "c_src": src,
        }
    if slot < 5:
        # Defect probe KSA_VAR_02: mutable global format array mutated to "%d".
        init_val = rng.randint(1, 9)
        target_val = rng.randint(20, 99)
        acsl = f"x == {init_val}"
        src = (
            "#include <stdio.h>\n"
            'static char g_fmt[8] = "abcd";\n'
            "int f(void) {\n"
            f"  int x = {init_val};\n"
            "  g_fmt[0] = '%';\n"
            "  g_fmt[1] = 'd';\n"
            "  g_fmt[2] = '\\0';\n"
            f'  sscanf("{target_val}", g_fmt, &x);\n'
            f"  /*@ assert A: {acsl}; */\n"
            f"  return x == {init_val};\n"
            "}\n"
            "#ifdef RUN\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "variadic",
            "pattern": "var_mutable_global_fmt",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_VAR_02",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"VAR_MUTFMT {init_val} {target_val}",
            "c_src": src,
        }
    if slot < 8:
        # Clean %c single-char scan leaves buf[1] untouched.
        want_true = (slot % 2) == 1
        sentinel = chr(ord("M") + (slot % 6))
        expected = sentinel if want_true else "Z"
        acsl = f"buf[1] == '{expected}'"
        src = (
            "#include <stdio.h>\n"
            "int f(void) {\n"
            f'  char buf[8] = "{sentinel * 7}";\n'
            '  sscanf("hello", "%c", buf);\n'
            f"  /*@ assert A: {acsl}; */\n"
            f"  return buf[1] == '{expected}';\n"
            "}\n"
            "#ifdef RUN\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "variadic",
            "pattern": "var_single_char_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"VAR_SINGLE_C {ord(sentinel)} {ord(expected)}",
            "c_src": src,
        }
    # Clean va_start / va_arg integer promotion sum
    a = rng.randint(1, 30)
    b = rng.randint(1, 30)
    want_true = (slot % 2) == 0
    rhs = (a + b) if want_true else (a + b + 1)
    acsl = f"r == {rhs}"
    src = (
        "#include <stdarg.h>\n"
        "static int sum2(int n, ...) {\n"
        "  va_list ap;\n"
        "  va_start(ap, n);\n"
        "  int x = va_arg(ap, int);\n"
        "  int y = va_arg(ap, int);\n"
        "  va_end(ap);\n"
        "  return (n >= 2) ? (x + y) : 0;\n"
        "}\n"
        "int f(void) {\n"
        f"  signed char c1 = {a};\n"
        f"  unsigned char c2 = {b};\n"
        "  int r = sum2(2, c1, c2);\n"
        f"  /*@ assert A: {acsl}; */\n"
        f"  return r == {rhs};\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "variadic",
        "pattern": "var_vastart_promo_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "eva",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
        "corpus_rhs": f"VAR_VASTART {a} {b} {rhs}",
        "c_src": src,
    }


def make_analysis_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded analysis C99 + ACSL program."""
    if slot < 3:
        # Defect probe KSA_ANA_01: VLA inside switch with default: goto out.
        base = rng.randint(0, 10)
        delta = rng.randint(1, 5)
        n_vla = rng.randint(2, 6)
        acsl = f"res == {base + delta}"
        src = (
            "static int vla_sw(int n, int x) {\n"
            f"  int r = {base};\n"
            "  {\n"
            "    int vla[n];\n"
            "    vla[0] = 42;\n"
            "    switch (x) {\n"
            "      case 1: r = vla[0]; break;\n"
            "      default: goto out;\n"
            "    }\n"
            f"    r += {delta};\n"
            "  }\n"
            "out:\n"
            "  return r;\n"
            "}\n"
            "int f(void) {\n"
            f"  int res = vla_sw({n_vla}, 0);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return res == {base + delta};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "analysis",
            "pattern": "ana_vla_switch_default",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_ANA_01",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"ANA_VLA_SWITCH {n_vla} {base} {delta}",
            "c_src": src,
        }
    if slot < 5:
        # Clean non-VLA switch control (same structure, fixed array)
        base = rng.randint(0, 10)
        delta = rng.randint(1, 5)
        want_true = (slot % 2) == 1
        rhs = base if want_true else (base + delta)
        acsl = f"res == {rhs}"
        src = (
            "static int arr_sw(int x) {\n"
            f"  int r = {base};\n"
            "  {\n"
            "    int arr[4];\n"
            "    arr[0] = 42;\n"
            "    switch (x) {\n"
            "      case 1: r = arr[0]; break;\n"
            "      default: goto out;\n"
            "    }\n"
            f"    r += {delta};\n"
            "  }\n"
            "out:\n"
            "  return r;\n"
            "}\n"
            "int f(void) {\n"
            "  int res = arr_sw(0);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return res == {rhs};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "analysis",
            "pattern": "ana_fixed_switch_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"ANA_ARR_SWITCH {base} {delta} {rhs}",
            "c_src": src,
        }
    if slot < 8:
        # Clean sequenced struct field aliasing (UB-free control for KSA_ANA_02)
        k1 = rng.randint(1, 20)
        k2 = rng.randint(1, 20)
        want_true = (slot % 2) == 0
        rhs = (k1 + k2) if want_true else (k1 + k2 + 1)
        acsl = f"(a + b) == {rhs}"
        src = (
            "struct S { int x; int y; };\n"
            "int f(void) {\n"
            "  struct S s = {0, 0};\n"
            "  int *p = &s.x;\n"
            f"  int a = (s.x = {k1});\n"
            f"  int b = (*p = {k2});\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return (a + b) == {rhs};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "analysis",
            "pattern": "ana_sequenced_field_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"ANA_SEQ_FIELD {k1} {k2} {rhs}",
            "c_src": src,
        }
    # Clean struct alignment / offsetof check
    want_true = (slot % 2) == 0
    rhs = 4 if want_true else 2
    acsl = f"off == {rhs}"
    src = (
        "#include <stddef.h>\n"
        "struct Pad { char a; int b; };\n"
        "int f(void) {\n"
        "  int off = (int)offsetof(struct Pad, b);\n"
        f"  /*@ assert A: {acsl}; */\n"
        f"  return off == {rhs};\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "analysis",
        "pattern": "ana_struct_align_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "eva",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
        "corpus_rhs": f"ANA_STRUCT_ALIGN {rhs}",
        "c_src": src,
    }


def make_printing_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded printing/round-trip C99 + ACSL program."""
    if slot < 4:
        # Dangling-else structure exercising KSA_PRINT_01 (clean runtime & Eva,
        # misprinted by -print when braces around while are dropped).
        k = rng.randint(2, 15)
        want_true = (slot % 2) == 0
        rhs = k if want_true else 0
        acsl = f"res == {rhs}"
        src = (
            f"static int classify(int a, int n, int d) {{\n"
            "  int x = 0;\n"
            "  if (a) {\n"
            "    while (n > 0)\n"
            "      if (d) break;\n"
            "  } else {\n"
            f"    x = {k};\n"
            "  }\n"
            "  return x;\n"
            "}\n"
            "int f(void) {\n"
            "  int res = classify(0, 1, 0);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return res == {rhs};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "printing",
            "pattern": "print_dangling_else_loop",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": "KSA_PRINT_01" if want_true else None,
            "frama_c_mode": "print",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"PRINT_DANGLING {k} {rhs}",
            "c_src": src,
        }
    if slot < 7:
        # C99 byte escape round-trip values (KSA_PRINT_04 reference)
        byte_vals = [0x0B, 0x1B, 0x07, 0x09, 0x1C, 0x41]
        b = byte_vals[slot % len(byte_vals)]
        want_true = (slot % 2) == 0
        rhs = b if want_true else (b + 1)
        acsl = f"v == {rhs}"
        src = (
            "int f(void) {\n"
            f"  int v = (int)(unsigned char)'\\x{b:02x}';\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return v == {rhs};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "printing",
            "pattern": "print_byte_escape_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"PRINT_BYTE_ESC {b} {rhs}",
            "c_src": src,
        }
    # Real vs integer division (KSA_PRINT_02 reference)
    num = rng.choice([3, 5, 7, 9])
    want_true = (slot % 2) == 1
    expected_real = f"{num / 2.0:.1f}"
    rhs_str = expected_real if want_true else f"{num // 2}.0"
    acsl = f"((real)a) / 2.0 == {rhs_str}"
    src = (
        "int f(void) {\n"
        f"  int a = {num};\n"
        f"  /*@ assert A: {acsl}; */\n"
        f"  double r = ((double)a) / 2.0;\n"
        f"  return r == {rhs_str};\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "printing",
        "pattern": "print_real_div_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "wp",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
        "corpus_rhs": f"PRINT_REAL_DIV {num} {1 if want_true else 0}",
        "c_src": src,
    }


def make_libc_core_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded libc-core C99 + ACSL program."""
    if slot < 3:
        # Defect probe KSA_LIBC_CORE_07: strcasecmp sign inversion in string.c
        c1 = chr(ord("a") + slot)
        c2 = chr(ord("d") + slot)
        acsl = "cmp > 0"
        src = (
            "#define _POSIX_C_SOURCE 200809L\n"
            "#include <strings.h>\n"
            "int f(void) {\n"
            f'  int cmp = strcasecmp("{c1}", "{c2}");\n'
            f"  /*@ assert A: {acsl}; */\n"
            "  return cmp > 0;\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-core",
            "pattern": "core_strcasecmp_sign",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_LIBC_CORE_07",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"CORE_STRCASECMP {ord(c1)} {ord(c2)}",
            "c_src": src,
        }
    if slot < 5:
        # Defect probe KSA_LIBC_CORE_07: isblank('\n') / isblank('\r')
        ch = "\\n" if slot == 3 else "\\r"
        code = 10 if slot == 3 else 13
        acsl = "b != 0"
        src = (
            "#include <ctype.h>\n"
            "int f(void) {\n"
            f"  int b = isblank('{ch}');\n"
            f"  /*@ assert A: {acsl}; */\n"
            "  return b != 0;\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-core",
            "pattern": "core_isblank_ws",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_LIBC_CORE_07",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"CORE_ISBLANK {code}",
            "c_src": src,
        }
    if slot < 8:
        # Clean memset + memchr within ASCII [0x20..0x7F]
        byte_v = rng.randint(0x21, 0x7E)
        want_true = (slot % 2) == 1
        rhs = byte_v if want_true else (byte_v - 1)
        acsl = f"buf[0] == {rhs}"
        src = (
            "#include <string.h>\n"
            "int f(void) {\n"
            "  char buf[4] = {0, 0, 0, 0};\n"
            f"  memset(buf, {byte_v}, 4);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return (int)buf[0] == {rhs};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-core",
            "pattern": "core_memset_ascii_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"CORE_MEMSET_ASCII {byte_v} {rhs}",
            "c_src": src,
        }
    # Clean imaxdiv on non-overflowing operands (denom > 0)
    num = rng.randint(10, 80)
    den = rng.randint(2, 9)
    want_true = (slot % 2) == 0
    q = num // den
    rhs = q if want_true else (q + 1)
    acsl = f"d.quot == {rhs}"
    src = (
        "#include <inttypes.h>\n"
        "int f(void) {\n"
        f"  imaxdiv_t d = imaxdiv({num}, {den});\n"
        f"  /*@ assert A: {acsl}; */\n"
        f"  return d.quot == {rhs};\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "libc-core",
        "pattern": "core_imaxdiv_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "eva",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
        "corpus_rhs": f"CORE_IMAXDIV {num} {den} {rhs}",
        "c_src": src,
    }


def make_libc_math_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded libc-math C99 + ACSL program."""
    if slot < 3:
        # Defect probe KSA_MATH_01: frexp(-2^k, &e) >= 0.5 is FALSE at runtime
        p = 2.0 ** (slot + 1)
        acsl = "r >= 0.5"
        src = (
            "#include <math.h>\n"
            "int f(void) {\n"
            "  int e = 0;\n"
            f"  double r = frexp(-{p:.1f}, &e);\n"
            f"  /*@ assert A: {acsl}; */\n"
            "  return r >= 0.5;\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-math",
            "pattern": "math_frexp_neg",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_MATH_01",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror", "-lm"],
            "corpus_rhs": f"MATH_FREXP_NEG {slot + 1}",
            "c_src": src,
        }
    if slot < 5:
        # Defect probe KSA_MATH_05: isfinite(DBL_MAX) == 0
        acsl = "ok == 0"
        src = (
            "#include <float.h>\n"
            "#include <math.h>\n"
            "int f(void) {\n"
            "  int ok = isfinite(DBL_MAX);\n"
            f"  /*@ assert A: {acsl}; */\n"
            "  return ok == 0;\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-math",
            "pattern": "math_finite_dbl_max",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_MATH_05",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror", "-lm"],
            "corpus_rhs": "MATH_FINITE_DBLMAX",
            "c_src": src,
        }
    if slot < 8:
        # Clean positive frexp(2^k, &e) in [0.5, 1.0)
        k = rng.randint(1, 6)
        p = 2.0 ** k
        want_true = (slot % 2) == 1
        acsl = "r >= 0.5 && r < 1.0" if want_true else "r >= 1.0"
        c_cond = "(r >= 0.5 && r < 1.0)" if want_true else "(r >= 1.0)"
        src = (
            "#include <math.h>\n"
            "int f(void) {\n"
            "  int e = 0;\n"
            f"  double r = frexp({p:.1f}, &e);\n"
            f"  /*@ assert A: {acsl}; */\n"
            f"  return {c_cond};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-math",
            "pattern": "math_frexp_pos_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror", "-lm"],
            "corpus_rhs": f"MATH_FREXP_POS {k} {1 if want_true else 0}",
            "c_src": src,
        }
    # Clean exact-square sqrt(k*k) == k
    k = rng.choice([2, 3, 4, 5, 6])
    want_true = (slot % 2) == 0
    rhs = k if want_true else (k + 1)
    acsl = f"r == {rhs}.0"
    src = (
        "#include <math.h>\n"
        "int f(void) {\n"
        f"  double r = sqrt({k * k}.0);\n"
        f"  /*@ assert A: {acsl}; */\n"
        f"  return r == {rhs}.0;\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "libc-math",
        "pattern": "math_sqrt_exact_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "eva",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror", "-lm"],
        "corpus_rhs": f"MATH_SQRT_EXACT {k} {rhs}",
        "c_src": src,
    }


def make_libc_posix_case(rng: random.Random, slot: int) -> dict[str, Any]:
    """Generate a seeded libc-posix C99 + ACSL program."""
    if slot < 3:
        # Defect probe KSA_POSIX_02: recv(..., MSG_TRUNC) returns actual datagram len > 4
        payload_len = 8 + slot * 4
        payload = "a" * payload_len
        acsl = "n == -1 || n <= 4"
        src = (
            "#define _POSIX_C_SOURCE 200809L\n"
            "#include <sys/socket.h>\n"
            "#include <unistd.h>\n"
            "int f(void) {\n"
            "  int sv[2];\n"
            "  if (socketpair(AF_UNIX, SOCK_DGRAM, 0, sv) != 0) return 0;\n"
            f'  (void)send(sv[0], "{payload}", {payload_len}, 0);\n'
            "  char buf[4];\n"
            "  ssize_t n = recv(sv[1], buf, sizeof buf, MSG_TRUNC);\n"
            f"  /*@ assert A: {acsl}; */\n"
            "  close(sv[0]);\n"
            "  close(sv[1]);\n"
            "  return (n == -1 || n <= 4);\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-posix",
            "pattern": "posix_recv_msg_trunc",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_POSIX_02",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"POSIX_RECV_TRUNC {payload_len} 4",
            "c_src": src,
        }
    if slot < 5:
        # Defect probe KSA_POSIX_01: clock_gettime invalid id returns -1, not EINVAL
        bad_id = 9000 + slot * 100
        acsl = "r == EINVAL"
        src = (
            "#define _POSIX_C_SOURCE 200809L\n"
            "#include <errno.h>\n"
            "#include <time.h>\n"
            "int f(void) {\n"
            "  struct timespec ts;\n"
            f"  int r = clock_gettime((clockid_t){bad_id}, &ts);\n"
            f"  /*@ assert A: {acsl}; */\n"
            "  return r == EINVAL;\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-posix",
            "pattern": "posix_clock_gettime_err",
            "assertion": acsl,
            "expected_truth": False,
            "tracked_defect": "KSA_POSIX_01",
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"POSIX_CLOCK_BAD {bad_id}",
            "c_src": src,
        }
    if slot < 8:
        # Clean strftime with max = sizeof(buf) > 0
        yr_off = rng.randint(120, 129)
        want_true = (slot % 2) == 1
        acsl = "n < sizeof(buf)" if want_true else "n >= sizeof(buf)"
        c_cond = "(n < sizeof(buf))" if want_true else "(n >= sizeof(buf))"
        src = (
            "#define _POSIX_C_SOURCE 200809L\n"
            "#include <string.h>\n"
            "#include <time.h>\n"
            "int f(void) {\n"
            "  struct tm t;\n"
            "  memset(&t, 0, sizeof t);\n"
            f"  t.tm_year = {yr_off};\n"
            "  t.tm_mday = 1;\n"
            "  char buf[16] = {0};\n"
            '  size_t n = strftime(buf, sizeof buf, "%Y", &t);\n'
            f"  /*@ assert A: {acsl}; */\n"
            f"  return {c_cond};\n"
            "}\n"
            "#ifdef RUN\n"
            "#include <stdio.h>\n"
            "int main(void) {\n"
            "  int r = f();\n"
            '  printf("TRUTH %d\\n", r != 0);\n'
            '  printf("DONE\\n");\n'
            "  return 0;\n"
            "}\n"
            "#endif\n"
        )
        return {
            "family": "libc-posix",
            "pattern": "posix_strftime_clean",
            "assertion": acsl,
            "expected_truth": want_true,
            "tracked_defect": None,
            "frama_c_mode": "eva",
            "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
            "corpus_rhs": f"POSIX_STRFTIME {1900 + yr_off} {1 if want_true else 0}",
            "c_src": src,
        }
    # Clean socketpair normal recv (flags == 0) bounded by buffer length
    buf_sz = 8
    pay_len = rng.randint(2, 6)
    payload = "b" * pay_len
    want_true = (slot % 2) == 0
    acsl = f"n == -1 || (0 <= n && n <= {buf_sz})" if want_true else f"n > {buf_sz}"
    c_cond = (
        f"(n == -1 || (0 <= n && n <= {buf_sz}))" if want_true else f"(n > {buf_sz})"
    )
    src = (
        "#define _POSIX_C_SOURCE 200809L\n"
        "#include <sys/socket.h>\n"
        "#include <unistd.h>\n"
        "int f(void) {\n"
        "  int sv[2];\n"
        "  if (socketpair(AF_UNIX, SOCK_DGRAM, 0, sv) != 0) return 0;\n"
        f'  (void)send(sv[0], "{payload}", {pay_len}, 0);\n'
        f"  char buf[{buf_sz}];\n"
        "  ssize_t n = recv(sv[1], buf, sizeof buf, 0);\n"
        f"  /*@ assert A: {acsl}; */\n"
        "  close(sv[0]);\n"
        "  close(sv[1]);\n"
        f"  return {c_cond};\n"
        "}\n"
        "#ifdef RUN\n"
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "  int r = f();\n"
        '  printf("TRUTH %d\\n", r != 0);\n'
        '  printf("DONE\\n");\n'
        "  return 0;\n"
        "}\n"
        "#endif\n"
    )
    return {
        "family": "libc-posix",
        "pattern": "posix_recv_normal_clean",
        "assertion": acsl,
        "expected_truth": want_true,
        "tracked_defect": None,
        "frama_c_mode": "eva",
        "compile_flags": ["-std=c99", "-Wall", "-Wextra", "-Werror"],
        "corpus_rhs": f"POSIX_RECV_NORM {pay_len} {buf_sz} {1 if want_true else 0}",
        "c_src": src,
    }


def generate_corpus(out_dir: Path, count: int, seed: int) -> list[dict[str, Any]]:
    """Generate ``count`` balanced C99+ACSL programs and manifests in ``out_dir``."""
    out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    builders = (
        make_variadic_case,
        make_analysis_case,
        make_printing_case,
        make_libc_core_case,
        make_libc_math_case,
        make_libc_posix_case,
    )

    meta: list[dict[str, Any]] = []
    corpus_lines: list[str] = []
    for idx in range(count):
        fam_idx = idx % len(builders)
        slot = idx // len(builders)
        item = builders[fam_idx](rng, slot)
        name = f"prog_{idx:02d}"
        file_name = f"{name}.c"
        (out_dir / file_name).write_text(
            item["c_src"], encoding="utf-8", newline="\n"
        )
        corpus_lines.append(f"{name} {item['corpus_rhs']}")
        meta.append(
            {
                "name": name,
                "file": file_name,
                "family": item["family"],
                "pattern": item["pattern"],
                "assertion": item["assertion"],
                "expected_truth": item["expected_truth"],
                "tracked_defect": item["tracked_defect"],
                "frama_c_mode": item["frama_c_mode"],
                "compile_flags": item["compile_flags"],
                "corpus_rhs": item["corpus_rhs"],
            }
        )

    (out_dir / "partc_corpus.txt").write_text(
        "\n".join(corpus_lines) + "\n", encoding="utf-8", newline="\n"
    )
    (out_dir / "partc_corpus.json").write_text(
        json.dumps(
            {"seed": seed, "count": count, "families": list(FAMILIES), "programs": meta},
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return meta


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Generate seeded Part C C99+ACSL programs for Stage 47."
    )
    ap.add_argument(
        "outdir",
        nargs="?",
        default=None,
        help="Output directory for generated .c files and manifests",
    )
    ap.add_argument(
        "--outdir",
        dest="outdir_opt",
        default=None,
        help="Optional named output directory (alternative to positional outdir)",
    )
    ap.add_argument("--count", type=int, default=60, help="Number of programs to generate")
    ap.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed")
    args = ap.parse_args()

    target = args.outdir_opt or args.outdir or "."
    meta = generate_corpus(Path(target), args.count, args.seed)
    counts: dict[str, int] = {fam: 0 for fam in FAMILIES}
    for row in meta:
        counts[row["family"]] += 1
    summary = ", ".join(f"{k}={v}" for k, v in counts.items())
    print(f"[diff-C] generated {len(meta)} programs (seed {args.seed}): {summary}")


if __name__ == "__main__":
    main()
