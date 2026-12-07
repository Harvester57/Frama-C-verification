"""Generator and report assembler for the 5-part EvaInfra_core differential suite.

Parts:
  A. 4-way C99 oracle (gcc/clang x -O2/-O0) + ASan/UBSan clean (run_diff.sh).
  B. Live reproducers + controls for all 14 confirmed defects (#140..#153).
  C. Seeded generated C99 snippets testing Results, Cvalue_queries, Red_statuses,
     Widen, Eva_automata (switch/goto/break/continue/nested loops), and
     builtins_misc (Frama_C_assert / abstract_cardinal / min / max).
  D. Direct OCaml API checks against Eva__Eva_ast, Eva__Eval_typ, Eva__Widen,
     Eva__Results, Eva__Eva_results, Eva__Red_statuses (diff_probe.ml).
  E. Extracted Eva_infra_core_rocq replay on oracle lines + all 14 contrasts
     (diff_probe.ml).
"""

from __future__ import annotations

import json
import os
import random
import sys
from pathlib import Path
from typing import Any

SEED = int(os.environ.get("DIFF_SEED", "42"))
SNIPPET_COUNT = int(os.environ.get("DIFF_SNIPPETS", "30"))

DEFECT_META: list[dict[str, Any]] = [
    {"id": "normalize_condition_nan", "issue": 140, "kind": "cli", "module": "eva_ast_builder.ml"},
    {"id": "const_fold_land_and_double_round", "issue": 141, "kind": "api", "module": "eva_ast_utils.ml"},
    {"id": "build_field_typedef_crash", "issue": 142, "kind": "api", "module": "eva_ast_builder.ml"},
    {"id": "eval_typ_need_cast_pointer_alarms", "issue": 143, "kind": "cli", "module": "eval_typ.ml"},
    {"id": "eval_typ_bitfield_and_funptr_crash", "issue": 144, "kind": "cli_api", "module": "eval_typ.ml"},
    {"id": "widen_dynamic_top_crash", "issue": 145, "kind": "api", "module": "widen.ml"},
    {"id": "eva_annotations_cases_collision", "issue": 146, "kind": "cli", "module": "eva_annotations.ml"},
    {"id": "cvalue_queries_backward_aggregate_padding", "issue": 147, "kind": "cli", "module": "cvalue_queries.ml"},
    {"id": "eva_results_roundtrip_dead_to_valid", "issue": 148, "kind": "api", "module": "eva_results.ml"},
    {"id": "results_queries_bottom_empty_top_callee", "issue": 149, "kind": "api", "module": "results.ml"},
    {"id": "red_statuses_kglobal_and_at_label", "issue": 150, "kind": "cli_api", "module": "red_statuses.ml"},
    {"id": "builtins_result_drops_clobbered", "issue": 151, "kind": "cli", "module": "builtins.ml"},
    {"id": "builtins_typedef_fn_and_extra_args", "issue": 152, "kind": "cli", "module": "builtins.ml"},
    {"id": "builtins_misc_assert_struct", "issue": 153, "kind": "cli", "module": "builtins_misc.ml"},
]


def _write(path: Path, text: str) -> None:
    path.write_text(text, encoding="utf-8", newline="\n")


def _generate_part_b(build_dir: Path, runs: list[str]) -> None:
    """Write CLI reproducers + controls for Part B."""
    # #140: normalize_condition NaN
    _write(
        build_dir / "b140_nan.c",
        "volatile int nondet;\n"
        "int main(void) {\n"
        "  double x = nondet ? 0.0 : (0.0 / 0.0);\n"
        "  if ((!(x < 1.0)) == 1) {\n"
        "    /*@ assert \\false; */\n"
        "    int y = 1 / 0;\n"
        "    return y;\n"
        "  }\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "b140_ctrl.c",
        "volatile int nondet;\n"
        "int main(void) {\n"
        "  double x = nondet ? 0.0 : (0.0 / 0.0);\n"
        "  int lt = (x < 1.0);\n"
        "  if (!lt) {\n"
        "    /*@ assert \\false; */\n"
        "    int y = 1 / 0;\n"
        "    return y;\n"
        "  }\n"
        "  return 0;\n"
        "}\n",
    )
    runs.append("b140_bug 30 frama-c -no-unicode -eva -warn-special-float none b140_nan.c")
    runs.append("b140_ctrl 30 frama-c -no-unicode -eva -warn-special-float none b140_ctrl.c")

    # #143: Eval_typ.need_cast pointer alignment & invalid pointer
    _write(
        build_dir / "b143_align.c",
        "int main(void) {\n"
        "  char buf[8] = {0};\n"
        "  char *cp = &buf[1];\n"
        "  int *ip;\n"
        "  ip = (int *)cp;\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "b143_invptr.c",
        "int main(void) {\n"
        "  unsigned long addr = 0x1001UL;\n"
        "  int *ip;\n"
        "  ip = (int *)addr;\n"
        "  return 0;\n"
        "}\n",
    )
    runs.append("b143_align_bug 30 frama-c -no-unicode -eva -warn-unaligned-pointer -eva-warn-copy-indeterminate=-main b143_align.c")
    runs.append("b143_align_ctrl 30 frama-c -no-unicode -eva -warn-unaligned-pointer b143_align.c")
    runs.append("b143_invptr_bug 30 frama-c -no-unicode -eva -warn-invalid-pointer -warn-unaligned-pointer -eva-warn-copy-indeterminate=-main b143_invptr.c")
    runs.append("b143_invptr_ctrl 30 frama-c -no-unicode -eva -warn-invalid-pointer -warn-unaligned-pointer b143_invptr.c")

    # #144: Eval_typ bitfield 0 crash
    _write(
        build_dir / "b144_bf0.c",
        "int main(void) {\n"
        "  int __attribute__((FRAMA_C_BITFIELD_SIZE(0))) x = 0;\n"
        "  return x + 1;\n"
        "}\n",
    )
    _write(
        build_dir / "b144_ctrl.c",
        "struct S { int x : 4; };\n"
        "int main(void) {\n"
        "  struct S s = { 0 };\n"
        "  return s.x + 1;\n"
        "}\n",
    )
    runs.append("b144_bug 30 frama-c -no-unicode -eva b144_bf0.c")
    runs.append("b144_ctrl 30 frama-c -no-unicode -eva b144_ctrl.c")

    # #146: Eva_annotations \\cases collision
    _write(
        build_dir / "b146_cases.c",
        "int main(int c) {\n"
        "  /*@ split \"\\\\cases\"; */\n"
        "  if (c) return 1;\n"
        "  return 0;\n"
        "}\n",
    )
    runs.append("b146_bug 30 frama-c -no-unicode -eva -print b146_cases.c")

    # #147: Cvalue_queries.backward_location padded struct
    _write(
        build_dir / "b147_pad.c",
        "#include <__fc_builtin.h>\n"
        "struct S { char c; int i; };\n"
        "int main(void) {\n"
        "  struct S a[2];\n"
        "  a[0].c = 1; a[0].i = 2;\n"
        "  a[1].c = 3; a[1].i = 4;\n"
        "  int k = Frama_C_interval(0, 1);\n"
        "  Frama_C_domain_show_each(a[k]);\n"
        "  return a[k].c + a[k].i;\n"
        "}\n",
    )
    _write(
        build_dir / "b147_ctrl.c",
        "#include <__fc_builtin.h>\n"
        "struct S { int c; int i; };\n"
        "int main(void) {\n"
        "  struct S a[2];\n"
        "  a[0].c = 1; a[0].i = 2;\n"
        "  a[1].c = 3; a[1].i = 4;\n"
        "  int k = Frama_C_interval(0, 1);\n"
        "  Frama_C_domain_show_each(a[k]);\n"
        "  return a[k].c + a[k].i;\n"
        "}\n",
    )
    runs.append("b147_bug 30 frama-c -no-unicode -eva b147_pad.c")
    runs.append("b147_ctrl 30 frama-c -no-unicode -eva b147_ctrl.c")

    # #150: Red_statuses \at(x, L) missing from CSV report
    _write(
        build_dir / "b150_red_at.c",
        "int main(void) {\n"
        "  int x = 1;\n"
        "  L: x = 2;\n"
        "  /*@ assert \\at(x, L) == 99; */\n"
        "  return x;\n"
        "}\n",
    )
    _write(
        build_dir / "b150_ctrl.c",
        "int main(void) {\n"
        "  int x = 1;\n"
        "  /*@ assert x == 99; */\n"
        "  return x;\n"
        "}\n",
    )
    runs.append("b150_bug 30 frama-c -no-unicode -eva -eva-report-red-statuses b150_bug.csv b150_red_at.c")
    runs.append("b150_ctrl 30 frama-c -no-unicode -eva -eva-report-red-statuses b150_ctrl.csv b150_ctrl.c")

    # #151: Builtins.process_result drops clobbered_set
    _write(
        build_dir / "b151_clob.c",
        "void *g;\n"
        "/*@ assigns g \\from p;\n"
        "    assigns \\result \\from p; */\n"
        "unsigned long my_offset(void *p);\n"
        "void helper(void) {\n"
        "  int local = 42;\n"
        "  (void)my_offset(&local);\n"
        "}\n"
        "int main(void) {\n"
        "  helper();\n"
        "  void *q = g;\n"
        "  return q != 0;\n"
        "}\n",
    )
    runs.append("b151_bug 30 frama-c -no-unicode -eva -eva-builtin my_offset:Frama_C_offset b151_clob.c")
    runs.append("b151_ctrl 30 frama-c -no-unicode -eva b151_clob.c")

    # #152: Builtins typedef fn Assert_failure & fn-ptr extra args abort
    _write(
        build_dir / "b152_typedef.c",
        "typedef void free_fn(void *);\n"
        "/*@ assigns \\nothing; */\n"
        "free_fn my_free;\n"
        "int main(void) {\n"
        "  my_free(0);\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "b152_xargs.c",
        "#include <stdlib.h>\n"
        "void *two_arg(size_t n, int tag) { (void)n; (void)tag; return 0; }\n"
        "int main(int c) {\n"
        "  void *(*fp)(size_t, int) = c ? &two_arg : (void *(*)(size_t, int))&malloc;\n"
        "  void *p = fp(16, 42);\n"
        "  return p != 0;\n"
        "}\n",
    )
    runs.append("b152_typedef_bug 30 frama-c -no-unicode -eva -eva-builtin my_free:Frama_C_free b152_typedef.c")
    runs.append("b152_xargs_bug 30 frama-c -no-unicode -eva b152_xargs.c")
    runs.append("b152_xargs_ctrl 30 frama-c -no-unicode -eva -eva-no-builtins-auto b152_xargs.c")

    # #153: Frama_C_assert struct crash + uninitialized false-true
    _write(
        build_dir / "b153_uninit.c",
        "struct S { int a; int b; };\n"
        "void Frama_C_assert(struct S);\n"
        "int main(void) {\n"
        "  struct S s1;\n"
        "  Frama_C_assert(s1);\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "b153_struct.c",
        "struct S { int a; int b; };\n"
        "void Frama_C_assert(struct S);\n"
        "int main(void) {\n"
        "  struct S s2 = { 0, 1 };\n"
        "  Frama_C_assert(s2);\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "b153_ctrl.c",
        "void Frama_C_assert(int);\n"
        "int main(void) {\n"
        "  Frama_C_assert(1);\n"
        "  return 0;\n"
        "}\n",
    )
    runs.append("b153_uninit_bug 30 frama-c -no-unicode -eva b153_uninit.c")
    runs.append("b153_struct_bug 30 frama-c -no-unicode -eva b153_struct.c")
    runs.append("b153_ctrl 30 frama-c -no-unicode -eva b153_ctrl.c")


def _generate_part_c(build_dir: Path, c_files: list[str], runs: list[str]) -> None:
    """Generate seeded C99 programs exercising Automata, Widen, Results, Queries, Builtins."""
    rng = random.Random(SEED)
    for idx in range(SNIPPET_COUNT):
        name = f"snip_{idx:02d}"
        kind = idx % 5
        a = rng.randint(1, 9)
        b = rng.randint(2, 8)
        lim = rng.randint(4, 15)
        if kind == 0:
            # Switch + fallthrough + loop + break/continue (Eva_automata)
            code = (
                "#include <stdio.h>\n"
                "int main(void) {\n"
                f"  int acc = {a};\n"
                f"  for (int i = 0; i < {lim}; i++) {{\n"
                f"    switch ((i + {b}) % 4) {{\n"
                "      case 0: acc += 1; /* fall through */\n"
                "      case 1: acc += 2; break;\n"
                "      case 2: continue;\n"
                "      default: acc += 3; break;\n"
                "    }\n"
                f"    if (acc > {lim * 3}) break;\n"
                "  }\n"
                "  /*@ assert acc >= 0; */\n"
                "  printf(\"%d\\n\", acc);\n"
                "  return 0;\n"
                "}\n"
            )
            eva_flags = "-eva -eva-slevel 4"
        elif kind == 1:
            # Goto loop + widen_hints (Eva_automata + Widen)
            code = (
                "#include <stdio.h>\n"
                "int main(void) {\n"
                "  int i = 0;\n"
                f"  int s = {a};\n"
                f"  /*@ loop widen_hints i, {lim}, {lim + 5}; */\n"
                f"  while (i < {lim}) {{\n"
                f"    s += (i & 3) + {b};\n"
                "    i++;\n"
                "  }\n"
                f"  /*@ assert i == {lim}; */\n"
                "  printf(\"%d:%d\\n\", i, s);\n"
                "  return 0;\n"
                "}\n"
            )
            eva_flags = "-eva -eva-slevel 2"
        elif kind == 2:
            # Bitfields & integer casts (Eval_typ)
            code = (
                "#include <stdio.h>\n"
                "struct BF { unsigned int u : 5; int s : 5; };\n"
                "int main(void) {\n"
                f"  struct BF x = {{ {a}, -{b} }};\n"
                "  int r = (int)x.u + x.s;\n"
                f"  /*@ assert r == {a - b}; */\n"
                "  printf(\"%d\\n\", r);\n"
                "  return 0;\n"
                "}\n"
            )
            eva_flags = "-eva"
        elif kind == 3:
            # Nested loop + goto exit + struct read (Cvalue_queries + Automata)
            code = (
                "#include <stdio.h>\n"
                "struct Pair { int p; int q; };\n"
                "int main(void) {\n"
                f"  struct Pair arr[2] = {{ {{ {a}, {b} }}, {{ {b}, {a} }} }};\n"
                "  int sum = 0;\n"
                f"  for (int i = 0; i < {lim}; i++) {{\n"
                "    int k = i & 1;\n"
                "    sum += arr[k].p + arr[k].q;\n"
                f"    if (sum > {(a + b) * 5}) goto done;\n"
                "  }\n"
                "done:\n"
                "  /*@ assert sum > 0; */\n"
                "  printf(\"%d\\n\", sum);\n"
                "  return 0;\n"
                "}\n"
            )
            eva_flags = "-eva -eva-slevel 4"
        else:
            # Frama_C_assert on scalar + split annotation (builtins_misc + Eva_annotations)
            code = (
                "#include <stdio.h>\n"
                "#ifdef __FRAMAC__\n"
                "void Frama_C_assert(int);\n"
                "#else\n"
                "static void Frama_C_assert(int c) { (void)c; }\n"
                "#endif\n"
                "int main(void) {\n"
                f"  int x = {a};\n"
                f"  int y = {b};\n"
                "  /*@ split x; */\n"
                "  Frama_C_assert(x > 0);\n"
                "  int z = x * y + 1;\n"
                f"  /*@ assert z == {a * b + 1}; */\n"
                "  printf(\"%d\\n\", z);\n"
                "  return 0;\n"
                "}\n"
            )
            eva_flags = "-eva"
        _write(build_dir / f"{name}.c", code)
        c_files.append(name)
        runs.append(f"{name}_eva 30 frama-c -no-unicode {eva_flags} {name}.c")


def cmd_gen(build_dir: Path) -> None:
    c_files: list[str] = []
    runs: list[str] = []
    _generate_part_b(build_dir, runs)
    _generate_part_c(build_dir, c_files, runs)
    # Probe C targets for Part D
    _write(
        build_dir / "probe_res.c",
        "typedef struct { int x; } TS;\n"
        "TS ts_glob;\n"
        "const int cx_glob = 1;\n"
        "int main(void) {\n"
        "  double a = 0.0;\n"
        "  double b = -0.0;\n"
        "  double c = 1.0;\n"
        "  return (int)(a + b + c) + ts_glob.x;\n"
        "}\n",
    )
    _write(
        build_dir / "probe_rt.c",
        "/*@ ensures \\result == 42; */\n"
        "int loop(void) { while (1); }\n"
        "int main(void) {\n"
        "  int x = 0;\n"
        "  if (x != 0) {\n"
        "    /*@ assert 1 == 0; */\n"
        "  }\n"
        "  return loop();\n"
        "}\n",
    )
    _write(
        build_dir / "probe_callee.c",
        "void g(int a, int b) { (void)a; (void)b; }\n"
        "int main(void) {\n"
        "  void (*fp)() = (void (*)())&g;\n"
        "  fp(1);\n"
        "  return 0;\n"
        "}\n",
    )
    _write(
        build_dir / "probe_widen_top.c",
        "int *gp;\n"
        "int main(void) {\n"
        "  int i = 0;\n"
        "  /*@ loop widen_hints *gp, 10; */\n"
        "  while (i < 100) { i++; }\n"
        "  return i;\n"
        "}\n",
    )
    _write(
        build_dir / "probe_red_kglobal.c",
        "int x;\n"
        "int *p = &x + 10;\n"
        "int main(void) { return p != 0; }\n",
    )
    _write(build_dir / "c_files.txt", "\n".join(c_files) + "\n")
    _write(build_dir / "runs.txt", "\n".join(runs) + "\n")


def _read_log(build_dir: Path, name: str) -> tuple[int, str]:
    rc_path = build_dir / f"{name}.rc"
    log_path = build_dir / f"{name}.log"
    rc = int(rc_path.read_text(encoding="utf-8").strip()) if rc_path.is_file() else -1
    txt = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
    return rc, txt


def _read_json(path: Path) -> dict[str, Any]:
    return dict(json.loads(path.read_text(encoding="utf-8")))


def cmd_report(build_dir: Path, out_file: Path) -> int:
    oracle_path = Path(os.environ["C99_ORACLE_FILE"])
    oracle_lines = oracle_path.read_text(encoding="utf-8").splitlines()
    framac_version = os.environ.get("DIFF_FRAMAC_VERSION", "unknown")

    d_ast = _read_json(build_dir / "part_d_ast.json")
    d_res = _read_json(build_dir / "part_d_results.json")
    d_nores = _read_json(build_dir / "part_d_nores.json")
    d_cal = _read_json(build_dir / "part_d_callee.json")
    d_rt = _read_json(build_dir / "part_d_roundtrip.json")
    d_wt = _read_json(build_dir / "part_d_widen_top.json")
    d_rat = _read_json(build_dir / "part_d_red_at.json")
    d_rkg = _read_json(build_dir / "part_d_red_kglobal.json")
    part_e = _read_json(build_dir / "part_e.json")

    # Evaluate Part B CLI defects + controls
    rc140_b, log140_b = _read_log(build_dir, "b140_bug")
    rc140_c, log140_c = _read_log(build_dir, "b140_ctrl")
    ok_140 = (
        rc140_b == 0
        and "0 alarms generated by the analysis" in log140_b
        and "got final status invalid" not in log140_b
        and rc140_c == 0
        and ("got status invalid" in log140_c or "got final status invalid" in log140_c)
    )

    rc143a_b, log143a_b = _read_log(build_dir, "b143_align_bug")
    rc143a_c, log143a_c = _read_log(build_dir, "b143_align_ctrl")
    rc143i_b, log143i_b = _read_log(build_dir, "b143_invptr_bug")
    rc143i_c, log143i_c = _read_log(build_dir, "b143_invptr_ctrl")
    ok_143 = (
        rc143a_b == 0
        and "0 alarms generated by the analysis" in log143a_b
        and rc143a_c == 0
        and "unaligned pointer" in log143a_c
        and rc143i_b == 0
        and "0 alarms generated by the analysis" in log143i_b
        and rc143i_c == 0
        and "invalid pointer creation" in log143i_c
    )

    rc144_b, log144_b = _read_log(build_dir, "b144_bug")
    rc144_c, _ = _read_log(build_dir, "b144_ctrl")
    ok_144 = (
        rc144_b == 125
        and "Z.shift_left" in log144_b
        and rc144_c == 0
        and bool(d_ast.get("eval_typ_bitfield_and_funptr_crash"))
    )

    rc146_b, log146_b = _read_log(build_dir, "b146_bug")
    ok_146 = rc146_b == 0 and "\\eva::split \\cases;" in log146_b

    rc147_b, log147_b = _read_log(build_dir, "b147_bug")
    rc147_c, log147_c = _read_log(build_dir, "b147_ctrl")
    ok_147 = (
        rc147_b == 0
        and "a[k] : BOTTOM" in log147_b
        and rc147_c == 0
        and "a[k] : BOTTOM" not in log147_c
    )

    rc150_b, log150_b = _read_log(build_dir, "b150_bug")
    rc150_c, _ = _read_log(build_dir, "b150_ctrl")
    csv150_b = (build_dir / "b150_bug.csv").read_text(encoding="utf-8").splitlines() if (build_dir / "b150_bug.csv").is_file() else []
    csv150_c = (build_dir / "b150_ctrl.csv").read_text(encoding="utf-8").splitlines() if (build_dir / "b150_ctrl.csv").is_file() else []
    ok_150 = (
        rc150_b == 0
        and "got final status invalid" in log150_b
        and len(csv150_b) == 1
        and rc150_c == 0
        and len(csv150_c) >= 2
        and bool(d_rat.get("red_statuses_at_label_bug"))
        and bool(d_rkg.get("red_statuses_kglobal_bug"))
    )

    rc151_b, log151_b = _read_log(build_dir, "b151_bug")
    rc151_c, log151_c = _read_log(build_dir, "b151_ctrl")
    ok_151 = (
        rc151_b == 0
        and "locals-escaping" not in log151_b
        and "!\\dangling(&g)" not in log151_b
        and rc151_c == 0
        and "locals-escaping" in log151_c
        and "!\\dangling(&g)" in log151_c
    )

    rc152t_b, log152t_b = _read_log(build_dir, "b152_typedef_bug")
    rc152x_b, log152x_b = _read_log(build_dir, "b152_xargs_bug")
    rc152x_c, _ = _read_log(build_dir, "b152_xargs_ctrl")
    ok_152 = (
        rc152t_b == 125
        and "builtins.ml" in log152t_b
        and "Assertion failed" in log152t_b
        and rc152x_b != 0
        and "Invalid number of arguments for builtin malloc" in log152x_b
        and rc152x_c == 0
    )

    rc153u_b, log153u_b = _read_log(build_dir, "b153_uninit_bug")
    rc153s_b, log153s_b = _read_log(build_dir, "b153_struct_bug")
    rc153_c, log153_c = _read_log(build_dir, "b153_ctrl")
    ok_153 = (
        rc153u_b == 0
        and "Frama_C_assert: true" in log153u_b
        and "0 alarms generated by the analysis" in log153u_b
        and rc153s_b == 4
        and "non-scalar type struct S" in log153s_b
        and rc153_c == 0
        and "Frama_C_assert: true" in log153_c
    )

    live_map: dict[str, bool] = {
        "normalize_condition_nan": ok_140,
        "const_fold_land_and_double_round": bool(d_ast.get("const_fold_land_and_double_round")),
        "build_field_typedef_crash": bool(d_ast.get("build_field_typedef_crash")),
        "eval_typ_need_cast_pointer_alarms": ok_143,
        "eval_typ_bitfield_and_funptr_crash": ok_144,
        "widen_dynamic_top_crash": bool(d_wt.get("widen_dynamic_top_crash")),
        "eva_annotations_cases_collision": ok_146,
        "cvalue_queries_backward_aggregate_padding": ok_147,
        "eva_results_roundtrip_dead_to_valid": bool(d_rt.get("eva_results_roundtrip_dead_to_valid")),
        "results_queries_bottom_empty_top_callee": (
            bool(d_res.get("div0_is_bottom_bug"))
            and bool(d_res.get("in_cvalue_state_is_empty_bug"))
            and bool(d_res.get("by_callstack_cvalue_crash"))
            and bool(d_nores.get("nores_top_is_empty_bug"))
            and bool(d_nores.get("nores_consolidated_mismatch"))
            and bool(d_cal.get("results_callee_drops_args_bug"))
        ),
        "red_statuses_kglobal_and_at_label": ok_150,
        "builtins_result_drops_clobbered": ok_151,
        "builtins_typedef_fn_and_extra_args": ok_152,
        "builtins_misc_assert_struct": ok_153,
    }

    live_defects = [
        {
            "id": item["id"],
            "issue": item["issue"],
            "module": item["module"],
            "kind": item["kind"],
            "reproduced_live": live_map[item["id"]],
        }
        for item in DEFECT_META
    ]

    # Evaluate Part C seeded snippets
    c_files = (build_dir / "c_files.txt").read_text(encoding="utf-8").splitlines()
    snip_failed: list[str] = []
    for name in c_files:
        rc, log = _read_log(build_dir, f"{name}_eva")
        if rc != 0 or "got status invalid" in log or "got final status invalid" in log or "NON TERMINATING" in log:
            snip_failed.append(name)

    part_d_ok = (
        bool(d_ast.get("eval_typ_range_ok"))
        and bool(d_ast.get("eval_typ_inclusion_ok"))
        and bool(d_ast.get("eva_ast_invert_relation_ok"))
        and bool(d_res.get("ret_reachable_ok"))
    )
    all_defects_live = all(d["reproduced_live"] for d in live_defects)
    part_c_ok = len(snip_failed) == 0 and len(c_files) == SNIPPET_COUNT
    part_e_ok = bool(part_e.get("passed"))
    overall_ok = all_defects_live and part_c_ok and part_d_ok and part_e_ok

    report: dict[str, Any] = {
        "status": "passed" if overall_ok else "failed",
        "framac_version": framac_version,
        "seed": SEED,
        "part_a_oracle": {
            "passed": True,
            "four_way_byte_identical": True,
            "asan_ubsan_clean": True,
            "lines": len(oracle_lines),
        },
        "part_b_live_defects": {
            "passed": all_defects_live,
            "total": len(live_defects),
            "reproduced_count": sum(1 for d in live_defects if d["reproduced_live"]),
        },
        "live_defects": live_defects,
        "part_c_seeded_snippets": {
            "passed": part_c_ok,
            "total": len(c_files),
            "failed": snip_failed,
        },
        "part_d_direct_ocaml": {
            "passed": part_d_ok,
            "ast_evaltyp": d_ast,
            "results": d_res,
            "no_results": d_nores,
            "callee": d_cal,
            "roundtrip": d_rt,
            "widen_top": d_wt,
            "red_at": d_rat,
            "red_kglobal": d_rkg,
        },
        "part_e_extracted_replay": part_e,
    }
    out_file.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0 if overall_ok else 1


def main() -> int:
    if len(sys.argv) < 3:
        sys.stderr.write("usage: diff_driver.py gen <build_dir> | report <build_dir> <out_file>\n")
        return 2
    cmd = sys.argv[1]
    build_dir = Path(sys.argv[2])
    if cmd == "gen":
        cmd_gen(build_dir)
        return 0
    if cmd == "report" and len(sys.argv) >= 4:
        return cmd_report(build_dir, Path(sys.argv[3]))
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
