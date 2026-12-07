"""Parts A, B and C of the LogicEvalExt_core differential suite, and the report.

Runs inside framac-analysis:latest (frama-c, gcc, clang, python3), called by
run_diff.sh after the C99 oracle and the OCaml probe have run:

- Part A: the facts printed by the C99 oracle (four compiler configurations
  and ASan/UBSan, checked by run_diff.sh) against the expectations of the
  model and against the extracted classification of the same doubles;
- Part B: every live reproducer, its control and its variants on the
  installed Frama-C, each also compiled and run natively when it has a body;
- Part C: seeded ACSL snippets (floats and reals, lifetime and indeterminate
  memory, loops and labels, behaviors and contracts), true by construction
  and checked at run time, analyzed in two configurations.

Writes diff_report.json; exit code 0 when the report passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import random
import re
import subprocess
import sys
from typing import Any

CFLAGS = ["-std=c99", "-Wall", "-Wextra", "-Werror"]
SAN = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
FC_BASE = ["frama-c", "-no-unicode", "-eva", "-eva-verbose", "0"]

# ---------------------------------------------------------------------------
# Part B: live reproducers
# ---------------------------------------------------------------------------

DEFECTS: list[dict[str, Any]] = [
    {
        "stem": "freeable_ignores_free",
        "issue": 127,
        "class": "soundness",
        "repro": (
            "repro_freeable_ignores_free.c",
            [],
            [r"postcondition 'not_freeable' got status invalid", r"\[\s*Alarm\s*\] Post-condition 'not_freeable'"],
        ),
        "control": ("ctrl_freeable_ignores_free.c", [], [r"\[\s*Valid\s*\] Post-condition 'still_freeable'"]),
        "variants": [
            (
                "var_freeable_ignores_free_at_pre.c",
                [],
                [r"\[\s*Valid\s*\] Check 'fr'", r"\[\s*Valid\s*\] Check 'fr_here'"],
            )
        ],
        "native": {
            "repro_freeable_ignores_free.c": 1,
            "ctrl_freeable_ignores_free.c": 1,
            "var_freeable_ignores_free_at_pre.c": 0,
        },
    },
    {
        "stem": "extremum_real_empty_range_crash",
        "issue": 128,
        "class": "crash",
        "repro": ("repro_extremum_real_empty_range_crash.c", [], [r"Unexpected error .*ival\.ml.*Assertion failed"]),
        "control": (
            "ctrl_extremum_real_empty_range_crash.c",
            [],
            [r"\[\s*Valid\s*\] Check 'n3'", r"\[\s*Valid\s*\] Check 'n9'"],
        ),
        "variants": [("var_extremum_real_empty_range_crash_imprecise.c", [], [r"\[\s*Valid\s*\] Check 's1'"])],
        "native": {"repro_extremum_real_empty_range_crash.c": 0, "ctrl_extremum_real_empty_range_crash.c": 0},
    },
    {
        "stem": "offsm_under_interval_misaligned",
        "issue": 129,
        "class": "soundness",
        "repro": ("repro_offsm_under_interval_misaligned.c", [], [r"\[\s*Valid\s*\] Check 'p1'"]),
        "control": ("ctrl_offsm_under_interval_misaligned.c", [], [r"\[\s*Alarm\s*\] Check 'q1'"]),
        "variants": [("var_offsm_under_interval_misaligned_stride.c", [], [r"\[\s*Valid\s*\] Check 'k1'"])],
        "native": {"repro_offsm_under_interval_misaligned.c": 0, "ctrl_offsm_under_interval_misaligned.c": 0},
    },
    {
        "stem": "from_verify_under_assigns_zone",
        "issue": 123,
        "class": "soundness",
        "repro": ("repro_from_verify_under_assigns_zone.c", ["-from-verify-assigns"], [r"\[\s*Valid\s*\] Froms"]),
        "control": (
            "ctrl_from_verify_under_assigns_zone.c",
            ["-from-verify-assigns"],
            [r"cannot validate direct and indirect dependencies"],
        ),
        "variants": [
            ("var_from_verify_under_assigns_zone_array.c", ["-from-verify-assigns"], [r"\[\s*Valid\s*\] Froms"])
        ],
        "native": {"repro_from_verify_under_assigns_zone.c": 0, "ctrl_from_verify_under_assigns_zone.c": 0},
    },
    {
        "stem": "use_spec_post_valid_without_hyps",
        "issue": 124,
        "class": "soundness",
        "repro": (
            "repro_use_spec_post_valid_without_hyps.c",
            ["-eva-use-spec", "f"],
            [r"\[\s*Valid\s*\] Post-condition"],
        ),
        "control": ("repro_use_spec_post_valid_without_hyps.c", [], [r"postcondition got status invalid"]),
        "variants": [],
        "native": {"repro_use_spec_post_valid_without_hyps.c": 1},
    },
    {
        "stem": "per_behavior_unknown_assumes_active",
        "issue": 125,
        "class": "soundness",
        "repro": (
            "repro_per_behavior_unknown_assumes_active.c",
            [],
            [r"behavior never: precondition got status invalid"],
        ),
        "control": ("ctrl_per_behavior_unknown_assumes_active.c", [], [r"\[\s*Valid\s*\] Pre-condition for 'never'"]),
        "variants": [
            (
                "var_per_behavior_unknown_assumes_active_ens.c",
                ["-eva-use-spec", "f"],
                [r"\[\s*Alarm\s*\] Post-condition for 'never'"],
            ),
            (
                "var_per_behavior_unknown_assumes_active_ens_ctrl.c",
                ["-eva-use-spec", "f"],
                [r"\[\s*Valid\s*\] Post-condition for 'never'"],
            ),
        ],
        "native": {
            "var_per_behavior_unknown_assumes_active_ens.c": 0,
            "var_per_behavior_unknown_assumes_active_ens_ctrl.c": 0,
        },
    },
    {
        "stem": "for_behavior_annot_raw_status",
        "issue": 126,
        "class": "soundness",
        "repro": ("repro_for_behavior_annot_raw_status.c", [], [r"\[\s*Alarm\s*\] Assertion for 'never'"]),
        "control": ("ctrl_for_behavior_annot_raw_status.c", [], [r"\[\s*-\s*\] Assertion"]),
        "variants": [],
        "native": {"repro_for_behavior_annot_raw_status.c": 0, "ctrl_for_behavior_annot_raw_status.c": 0},
    },
]


def run(cmd: list[str], cwd: pathlib.Path, timeout: int = 180) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, errors="replace")
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def frama_c(src: pathlib.Path, opts: list[str], extra: list[str] | None = None) -> tuple[int, str]:
    cmd = FC_BASE + (extra or []) + opts + [src.name, "-then", "-report", "-report-print-properties"]
    return run(cmd, src.parent)


def native(src: pathlib.Path, build: pathlib.Path) -> dict[str, Any]:
    """gcc -O0, clang -O2 and clang ASan/UBSan: exit codes and sanitizer output."""
    out: dict[str, Any] = {}
    for tag, cc, flags in (("gcc_O0", "gcc", ["-O0"]), ("clang_O2", "clang", ["-O2"]), ("clang_san", "clang", SAN)):
        exe = build / f"{src.stem}.{tag}"
        rc, log = run([cc, *CFLAGS, *flags, str(src), "-o", str(exe), "-lm"], build)
        if rc != 0:
            out[tag] = {"build_ok": False, "log": log[-400:]}
            continue
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
        p = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30, env=env)
        out[tag] = {
            "build_ok": True,
            "rc": p.returncode,
            "sanitizer": bool(re.search(r"runtime error|AddressSanitizer", p.stderr)),
        }
    return out


def part_b(repro_dir: pathlib.Path, build: pathlib.Path, jobs: int) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    jobs_list: list[tuple[str, str, list[str]]] = []
    for d in DEFECTS:
        for f, opts, _ in [d["repro"], d["control"], *d["variants"]]:
            jobs_list.append((d["stem"], f, opts))
    results: dict[tuple[str, tuple[str, ...]], tuple[int, str]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(frama_c, repro_dir / f, opts): (f, tuple(opts)) for _, f, opts in jobs_list}
        for fut, key in futs.items():
            results[key] = fut.result()
    defects = []
    natives_total = 0
    natives_ok = 0
    for d in DEFECTS:

        def judge(entry: tuple[str, list[str], list[str]]) -> dict[str, Any]:
            f, opts, pats = entry
            rc, log = results[(f, tuple(opts))]
            matched = [bool(re.search(p, log)) for p in pats]
            lines = [m.group(0) for p in pats for m in [re.search(p, log)] if m]
            return {
                "file": f,
                "options": opts,
                "exit_code": rc,
                "all_patterns_matched": all(matched),
                "matched": lines[:4],
            }

        rep = judge(d["repro"])
        ctl = judge(d["control"])
        var = [judge(v) for v in d["variants"]]
        nat = {}
        for f, expected_rc in d["native"].items():
            r = native(repro_dir / f, build)
            ok = all(v.get("build_ok") and v.get("rc") == expected_rc and not v.get("sanitizer") for v in r.values())
            nat[f] = {"expected_exit_code": expected_rc, "ok": ok, "runs": r}
            natives_total += 1
            natives_ok += int(ok)
        reproduced = (
            rep["all_patterns_matched"] and ctl["all_patterns_matched"] and all(v["all_patterns_matched"] for v in var)
        )
        defects.append(
            {
                "id": f"live_{d['stem']}",
                "stem": d["stem"],
                "github_issue": d["issue"],
                "failure_class": d["class"],
                "reproduced_on_live_frama_c": bool(reproduced and all(n["ok"] for n in nat.values())),
                "reproducer": rep,
                "control": ctl,
                "variants": var,
                "native_runs": nat,
            }
        )
    return defects, {"programs": natives_total, "ok": natives_ok}


# ---------------------------------------------------------------------------
# Part C: seeded snippets
# ---------------------------------------------------------------------------

EXACT = ["0.0", "-0.0", "1.0", "-1.0", "0.5", "-2.5", "3.0", "1024.0", "-0.25", "65536.0"]


def snip_float(rng: random.Random, k: int) -> tuple[str, int]:
    a = rng.choice(EXACT)
    b = rng.choice(EXACT)
    m = rng.choice(["2.0", "0.5", "-4.0"])
    big = rng.choice(["1e308", "1.5e308"])
    checks = [
        ("\\is_finite(x)", "isfinite(x)"),
        ("!\\is_NaN(x)", "!isnan(x)"),
        ("\\is_finite(y)", "isfinite(y)"),
        (f"y == x * {m}", f"y == x * {m}"),
        ("\\abs(x) >= 0.0", "fabs(x) >= 0.0"),
        ("\\max(x, z) >= x", "fmax(x, z) >= x"),
        ("\\min(x, z) <= z", "fmin(x, z) <= z"),
        ("\\is_plus_infinity(w) || \\is_minus_infinity(w)", "isinf(w)"),
        ("!\\is_finite(w)", "!isfinite(w)"),
        ("-0.0 == 0.0", "-0.0 == 0.0"),
    ]
    acsl = "\n".join(f"  /*@ check c{i}: {c}; */" for i, (c, _) in enumerate(checks))
    rt = "\n".join(f"  if (!({c})) return {i + 10};" for i, (_, c) in enumerate(checks))
    src = f"""#include <math.h>
#include <stdio.h>
double va = {a};
double vb = {b};
double vbig = {big};
int main(void) {{
  double x = va;
  double z = vb;
  double y = x * {m};
  double w = vbig * 4.0;
{acsl}
{rt}
  printf("%d\\n", {k});
  return 0;
}}
"""
    return src, len(checks)


def snip_memory(rng: random.Random, k: int) -> tuple[str, int]:
    v = rng.randint(-50, 50)
    bits = rng.randint(1, 7)
    src = f"""#include <stdio.h>
#include <stdlib.h>
struct S {{ unsigned int a : {bits}; unsigned int b : 3; int c; }};
union U {{ int i; char c; }};
int g = {v};
int main(void) {{
  struct S s;
  union U u;
  int *p;
  int *q = &g;
  int *h = malloc(sizeof(int));
  if (h == NULL) return 0;
  {{
    int l = {v};
    p = &l;
    if (*p != {v}) return 9;
  }}
  s.c = {v};
  s.a = 1;
  u.i = {v};
  *h = {v};
  /*@ check m0: \\initialized(&s.c); */
  /*@ check m1: \\initialized(&u.i); */
  /*@ check m2: \\dangling(&p); */
  /*@ check m3: !\\dangling(&q); */
  /*@ check m4: \\initialized(h); */
  /*@ check m5: \\freeable(h); */
  /*@ check m6: s.c == {v}; */
  if (s.c != {v} || u.i != {v} || *h != {v} || *q != {v}) return 10;
  free(h);
  printf("%d %d\\n", {k}, (int)s.a);
  return 0;
}}
"""
    return src, 7


def snip_loop(rng: random.Random, k: int) -> tuple[str, int]:
    n = rng.randint(1, 12)
    step = rng.randint(-3, 5)
    s0 = rng.randint(-20, 20)
    src = f"""#include <stdio.h>
int vn = {n};
int main(void) {{
  int n = vn;
  int s = {s0};
  int i;
  //@ assert n == {n};
  /*@ loop invariant 0 <= i <= n;
      loop invariant s == \\at(s, LoopEntry) + i * {step};
      loop assigns i, s; */
  for (i = 0; i < n; i++) {{
    s += {step};
  }}
  /*@ check l0: s == {s0} + n * {step}; */
  /*@ check l2: i == n; */
  if (s != {s0} + n * {step}) return 10;
  printf("%d %d\\n", {k}, s);
  return 0;
}}
"""
    return src, 4


def snip_spec(rng: random.Random, k: int) -> tuple[str, int]:
    lo = rng.randint(-5, 0)
    hi = rng.randint(1, 6)
    src = f"""#include <stdio.h>
volatile int vx;
/*@ assigns \\nothing;
    behavior pos:
      assumes x > 0;
      ensures \\result == x;
    behavior neg:
      assumes x <= 0;
      ensures \\result == -x;
    complete behaviors;
    disjoint behaviors; */
int my_abs(int x) {{
  if (x > 0) {{
    //@ for pos: assert x > 0;
    return x;
  }}
  return -x;
}}
/*@ requires \\valid(p);
    assigns *p;
    ensures *p == \\old(*p) + 1; */
void incr(int *p) {{
  *p = *p + 1;
}}
int main(void) {{
  int x = vx;
  int r;
  int c = {lo};
  if (x < {lo} || x > {hi}) x = {lo};
  r = my_abs(x);
  incr(&c);
  /*@ check s0: r >= 0; */
  /*@ check s1: c == {lo} + 1; */
  if (r < 0 || c != {lo} + 1) return 10;
  printf("%d %d\\n", {k}, r);
  return 0;
}}
"""
    return src, 2


FAMILIES = [("float", snip_float), ("memory", snip_memory), ("loop", snip_loop), ("spec", snip_spec)]
CONFIGS = [("default", []), ("precise", ["-eva-precision", "3"])]
# Float snippets compute infinities on purpose: by default Eva treats a
# non-finite result as an alarm and continues with finite values only.
FAMILY_OPTS: dict[str, list[str]] = {"float": ["-warn-special-float", "none"]}
# Invalid statuses that a snippet reaches through an already tracked
# defect are attributed to it instead of being counted as new.
KNOWN_SIGNATURES: list[tuple[str, int, str]] = [
    (r"Behavior may be inactive, no reduction performed", 93, r"\[\s*Alarm\s*\] (?:Post|Pre)-condition for '"),
]


def concrete_ok(src: pathlib.Path, build: pathlib.Path) -> bool:
    outs: list[str] = []
    for cc, flags in (("gcc", ["-O2"]), ("gcc", ["-O0"]), ("clang", ["-O2"]), ("clang", ["-O0"]), ("clang", SAN)):
        exe = build / f"{src.stem}.{cc}{len(outs)}"
        rc, _ = run([cc, *CFLAGS, *flags, str(src), "-o", str(exe), "-lm"], build)
        if rc != 0:
            return False
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
        p = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30, env=env)
        if p.returncode != 0 or re.search(r"runtime error|AddressSanitizer", p.stderr):
            return False
        outs.append(p.stdout)
        exe.unlink()
    return all(o == outs[0] for o in outs)


def eva_verdict(log: str, rc: int) -> dict[str, Any]:
    invalid = re.findall(r"got status invalid[^\n]*", log) + re.findall(
        r"\[\s*Alarm\s*\] (?:Check|Assertion(?! 'Eva,)|Post-condition|Pre-condition|Loop invariant)[^\n]*", log
    )
    attributed: list[int] = []
    for sig, issue, report_line in KNOWN_SIGNATURES:
        if re.search(sig, log):
            kept = [x for x in invalid if not re.search(sig, x) and not re.match(report_line, x)]
            if len(kept) < len(invalid):
                attributed.append(issue)
            invalid = kept
    crash = rc != 0 or "Unexpected error" in log
    dead = "NON TERMINATING" in log or bool(re.search(r"\[\s*Dead\s*\]", log))
    valid = len(re.findall(r"\[\s*Valid\s*\] (?:Check|Assertion|Loop invariant)", log))
    return {
        "sound": not invalid and not crash and not dead,
        "attributed_to_issues": attributed,
        "invalid": invalid[:3],
        "crash": crash,
        "dead": dead,
        "valid": valid,
    }


def part_c(build: pathlib.Path, seed: int, per_family: int, jobs: int) -> dict[str, Any]:
    rng = random.Random(seed)
    snippets: list[tuple[str, pathlib.Path, int]] = []
    for fam, gen in FAMILIES:
        for i in range(per_family):
            k = len(snippets)
            text, n_checks = gen(rng, k)
            path = build / f"snip_{fam}_{i}.c"
            path.write_text(text, encoding="utf-8", newline="\n")
            snippets.append((fam, path, n_checks))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        concrete = list(ex.map(lambda s: concrete_ok(s[1], build), snippets))
        runs = {
            (s[1].name, cfg): ex.submit(frama_c, s[1], FAMILY_OPTS.get(s[0], []) + opts)
            for s in snippets
            for cfg, opts in CONFIGS
        }
        verdicts = {key: eva_verdict(f.result()[1], f.result()[0]) for key, f in runs.items()}
    by_family: dict[str, dict[str, int]] = {}
    unsound = []
    attributed: list[dict[str, Any]] = []
    checks = 0
    for (fam, path, n), ok in zip(snippets, concrete, strict=True):
        b = by_family.setdefault(fam, {"snippets": 0, "checks": 0, "valid": 0, "unsound": 0, "concrete_failures": 0})
        b["snippets"] += 1
        b["checks"] += n * len(CONFIGS)
        checks += n * len(CONFIGS)
        if not ok:
            b["concrete_failures"] += 1
        for cfg, _ in CONFIGS:
            v = verdicts[(path.name, cfg)]
            b["valid"] += v["valid"]
            for issue in v["attributed_to_issues"]:
                attributed.append({"snippet": path.name, "config": cfg, "issue": issue})
            if not v["sound"]:
                b["unsound"] += 1
                unsound.append({"snippet": path.name, "config": cfg, **{k: v[k] for k in ("invalid", "crash", "dead")}})
    return {
        "snippets": len(snippets),
        "checks": checks,
        "configurations": [c for c, _ in CONFIGS],
        "concrete_runs_ok": sum(concrete),
        "by_family": by_family,
        "family_options": FAMILY_OPTS,
        "unsound": unsound,
        "attributed_to_known_issues": attributed,
        "status": "passed" if not unsound and all(concrete) else "failed",
    }


# ---------------------------------------------------------------------------
# Part A: C99 oracle facts
# ---------------------------------------------------------------------------


def part_a(oracle: pathlib.Path, classes: dict[str, str]) -> dict[str, Any]:
    lines = dict(line.split(" ", 1) for line in oracle.read_text(encoding="utf-8").splitlines() if " " in line)
    facts: list[tuple[str, bool]] = [
        ("signed_zeros_equal", lines.get("zero_eq") == "1" and lines.get("zero_le") == "1 1"),
        ("signed_zeros_distinct_sign", lines.get("zero_sign") == "0 1"),
        ("extremum_witness_max_is_19_over_2", lines.get("max_half_twice") == "19"),
        ("under_partial_ia1_is_65543", lines.get("under_partial_ia_1") == "65543"),
        ("under_partial_no_7_in_1_to_9", all(lines.get(f"under_partial_ia_{k}") != "7" for k in range(1, 10))),
        ("under_stride_no_7_in_1_to_9", all(lines.get(f"under_stride_{k}") != "7" for k in range(1, 10))),
        ("assumes_ne_never_holds", lines.get("assumes_ne_never") == "1"),
        ("use_spec_postcondition_false", lines.get("use_spec_post") == "0"),
        ("malloc_then_free_runs", lines.get("freed") == "1"),
    ]
    mismatches = []
    compared = 0
    for key, cls in classes.items():
        row = lines.get(key)
        if row is None:
            mismatches.append(f"{key}: missing oracle line")
            continue
        conc = dict(kv.split("=") for kv in row.split())
        expected = [conc["finite"], conc["nan"], conc["inf"], conc["posinf"], conc["neginf"]]
        for name, a, c in zip(("finite", "nan", "inf", "posinf", "neginf"), cls.split(), expected, strict=True):
            compared += 1
            if a != "u" and a != c:
                mismatches.append(f"{key}.{name}: extracted {a}, C99 {c}")
    return {
        "oracle_lines": len(lines),
        "facts": {n: ok for n, ok in facts},
        "singleton_classification_comparisons": compared,
        "singleton_classification_mismatches": mismatches,
        "status": "passed" if all(ok for _, ok in facts) and not mismatches else "failed",
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--oracle", required=True)
    ap.add_argument("--probe", required=True)
    ap.add_argument("--repro-dir", required=True)
    ap.add_argument("--build", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--per-family", type=int, default=15)
    args = ap.parse_args()
    build = pathlib.Path(args.build)
    probe = json.loads(pathlib.Path(args.probe).read_text(encoding="utf-8"))
    a = part_a(pathlib.Path(args.oracle), probe["singleton_classes"])
    print(
        f"[diff] Part A: {a['oracle_lines']} oracle lines, {a['singleton_classification_comparisons']} "
        f"classification comparisons, status {a['status']}"
    )
    defects, natives = part_b(pathlib.Path(args.repro_dir), build, args.jobs)
    confirmed = [d["id"] for d in defects if d["reproduced_on_live_frama_c"]]
    print(
        f"[diff] Part B: {len(confirmed)}/{len(defects)} live defects reproduced with controls and variants; "
        f"{natives['ok']}/{natives['programs']} native runs as expected"
    )
    c = part_c(build, args.seed, args.per_family, args.jobs)
    print(
        f"[diff] Part C: {c['snippets']} snippets, {c['checks']} checks, {len(c['unsound'])} unsound, status {c['status']}"
    )
    d = probe["part_d_direct_ocaml"]
    e = probe["part_e_extracted_core"]
    print(f"[diff] Part D: status {d['status']}; Part E: {e['checks_total']} checks, status {e['status']}")
    version = subprocess.run(["frama-c", "-version"], capture_output=True, text=True).stdout.strip()
    ok = (
        a["status"] == "passed"
        and len(confirmed) == len(defects)
        and natives["ok"] == natives["programs"]
        and c["status"] == "passed"
        and d["status"] == "passed"
        and e["status"] == "passed"
    )
    report = {
        "stage": "logic-eval-ext-verified",
        "frama_c_version": version,
        "seed": args.seed,
        "status": "passed" if ok else "failed",
        "oracle_programs": 1 + natives["programs"] + c["snippets"],
        "part_a_c99_oracle": a,
        "part_b_live_defects_summary": {"defects": len(defects), "reproduced": len(confirmed), "native_runs": natives},
        "live_defects": defects,
        "part_c_snippets": c,
        "part_d_direct_ocaml": d,
        "part_e_extracted_core": e,
    }
    pathlib.Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
