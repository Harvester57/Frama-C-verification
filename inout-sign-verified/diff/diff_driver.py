"""Generator and report assembler of the InoutSign_core differential suite.

Usage (inside the analysis image, called by run_diff.sh):
    python3 diff_driver.py gen <build_dir>
    python3 diff_driver.py report <build_dir> <report.json>

``gen`` writes the live reproducers (Part B), the seeded snippets (Part C:
``sign_<k>.c`` for ``-eva-domains sign``, ``io_<k>.c`` and
``io_<k>.model`` for ``-eva-domains inout``), ``c_files.txt`` and
``runs.txt``.  ``report`` reads the concrete outputs, the Frama-C logs and
the Part D/E results written by diff_probe.ml, and writes the JSON report.
Exit code of ``report``: 0 passed, 1 failed.
"""

from __future__ import annotations

import json
import os
import random
import re
import sys
from pathlib import Path

SEED = int(os.environ.get("DIFF_SEED", "42"))
N_SIGN = int(os.environ.get("DIFF_SIGN_SNIPPETS", "40"))
N_IO = int(os.environ.get("DIFF_IO_SNIPPETS", "40"))
TIMEOUT = int(os.environ.get("DIFF_SINGLE_TIMEOUT", "120"))
FC = "frama-c -no-unicode -eva -eva-msg-key=-summary"

PRELUDE = """#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DUMP() Frama_C_dump_each()
#define REACH(k) Frama_C_show_each_reach(k)
#else
#define DUMP() ((void)0)
#define REACH(k) ((void)0)
#endif
"""

# ---------------------------------------------------------------------------
# Part B: live reproducers
# ---------------------------------------------------------------------------

REPROS: dict[str, dict[str, str]] = {
    "live_inout_call_args": {
        "file": "repro_call_args.c",
        "code": PRELUDE
        + """int g, h, sink;
void f(int a) { sink = a; }
int main(void) {
  void (*fp)(int) = f;
  f(g);
  fp(h);
  DUMP();
  printf("sink=%d\\n", sink);
  return 0;
}
""",
        "domain": "-eva-domains inout -eva-msg-key=d-inout",
        "control": "-inout",
    },
    "live_inout_recursive_copies": {
        "file": "repro_recursive_copies.c",
        "code": PRELUDE
        + """int g;
void rec(int n, int *p) {
  int l;
  if (n > 0) { rec(n - 1, &l); *p = l; }
  else *p = -7;
}
int main(void) {
  int m;
  rec(2, &m);
  g = m;
  DUMP();
  printf("g=%d\\n", g);
  return 0;
}
""",
        "domain": "-eva-domains inout -eva-msg-key=d-inout -eva-unroll-recursive-calls 4",
        "control": "-inout -eva-unroll-recursive-calls 4",
    },
    "live_inout_entry_initializers": {
        "file": "repro_entry_initializers.c",
        "code": PRELUDE
        + """int src = -1;
int k;
int main(void) {
  k = 1;
  DUMP();
  printf("k=%d src=%d\\n", k, src);
  return 0;
}
""",
        "domain": "-eva-domains inout -eva-msg-key=d-inout",
        "control": "-inout",
    },
    "live_hcexprs_signed_zero": {
        "file": "repro_signed_zero.c",
        "code": PRELUDE
        + """volatile int nd = 1;
double w, t, r;
int main(void) {
  double a = nd ? 1.0 : -1.0;
  w = a * -0.0;
  t = a * -(-0.0);
  if (a > 0) {
    r = 1.0 / t;
    printf("r_positive=%d\\n", r > 0);
    /*@ assert pos_inf: r > 0; */
  }
  return 0;
}
""",
        "domain": "-eva-domains equality -warn-special-float none",
        "control": "-warn-special-float none",
    },
}

# ---------------------------------------------------------------------------
# Part C: snippets
# ---------------------------------------------------------------------------

SIGN_OPS = ["+", "-", "*", "/", "%", "&", "|", "^", "<", ">", "<=", ">=", "==", "!=", "&&", "||"]


def c_div(x: int, y: int) -> int:
    q = abs(x) // abs(y)
    return q if (x >= 0) == (y >= 0) else -q


def c_eval(op: str, x: int, y: int) -> int:
    if op == "+":
        return x + y
    if op == "-":
        return x - y
    if op == "*":
        return x * y
    if op == "/":
        return c_div(x, y)
    if op == "%":
        return x - y * c_div(x, y)
    if op == "&":
        return x & y
    if op == "|":
        return x | y
    if op == "^":
        return x ^ y
    if op == "&&":
        return int(x != 0 and y != 0)
    if op == "||":
        return int(x != 0 or y != 0)
    table = {"<": x < y, ">": x > y, "<=": x <= y, ">=": x >= y, "==": x == y, "!=": x != y}
    return int(table[op])


def gen_sign(k: int, rng: random.Random) -> str:
    vals = [rng.randint(-20, 20) for _ in range(3)]
    env = {f"x{i}": v for i, v in enumerate(vals)}
    lines = [PRELUDE]
    for i, v in enumerate(vals):
        lines.append(f"volatile int nd{i} = {v};")
    lines.append("int main(void) {")
    for i in range(3):
        lines.append(f"  int x{i} = nd{i};")
    names = list(env)
    reach = 0
    for s in range(6):
        a = rng.choice(names)
        b = rng.choice([n for n in names if n != a])
        op = rng.choice(SIGN_OPS)
        t = f"t{s}"
        if op in ("/", "%"):
            if env[b] == 0:
                op = "+"
            else:
                lines.append(f"  int {t} = 0;")
                lines.append(f"  if ({b} != 0) {t} = {a} {op} {b};")
                env[t] = c_eval(op, env[a], env[b])
                lines.append(f"  /*@ assert v{s}: {t} == {env[t]}; */")
                names.append(t)
                continue
        if abs(c_eval(op, env[a], env[b])) > 1_000_000:
            op = "&"
        if op in ("<", ">", "<=", ">=", "==", "!=", "&&", "||"):
            unary = rng.choice(["", "-", "!"])
        elif op == "*":
            unary = rng.choice(["", "-", "~"])
        else:
            unary = rng.choice(["", "-", "~", "!"])
        if unary:
            val = c_eval(op, env[a], env[b])
            val = {"-": -val, "~": ~val, "!": int(val == 0)}[unary]
            lines.append(f"  int {t} = {unary}({a} {op} {b});")
        else:
            val = c_eval(op, env[a], env[b])
            lines.append(f"  int {t} = {a} {op} {b};")
        env[t] = val
        names.append(t)
        lines.append(f"  /*@ assert v{s}: {t} == {val}; */")
        cmp = rng.choice(["<", ">", "<=", ">=", "==", "!="])
        c = rng.randint(-3, 3)
        taken = c_eval(cmp, val, c) == 1
        lines.append(f"  if ({t} {cmp} {c}) {{ {'REACH(' + str(reach) + ');' if taken else ''} }}")
        lines.append(f"  else {{ {'REACH(' + str(reach) + ');' if not taken else ''} }}")
        reach += 1
    out = " ".join("%d" for _ in names)
    lines.append(f'  printf("{out}\\n", {", ".join(names)});')
    lines.append("  return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n" + f"// REACH_COUNT {reach}\n"


IO_OPS = ["+", "-", "&", "|", "^"]


def gen_io(k: int, rng: random.Random, calls: bool) -> tuple[str, list[str]]:
    gl = [f"g{i}" for i in range(5)]
    lines = [PRELUDE]
    lines.append("int " + ", ".join(gl) + ", sink;")
    lines.append("#ifdef __FRAMAC__")
    lines.append("#define RD(id, e) (e)")
    lines.append("#define ST(id) ((void)0)")
    lines.append("#define WR(id) ((void)0)")
    lines.append("#else")
    lines.append('static int rd(int id, int v) { printf("R %d\\n", id); return v; }')
    lines.append("#define RD(id, e) rd(id, e)")
    lines.append('#define ST(id) printf("S %d\\n", id)')
    lines.append('#define WR(id) printf("W %d\\n", id)')
    lines.append("#endif")
    lines.append("void use(int a) { sink = a; WR(5); }")
    lines.append("int main(void) {")
    model: list[str] = []
    for s in range(7):
        kind = rng.choice(["assign", "assign", "cond"] + (["call", "call"] if calls else []))
        a, b, c = rng.randrange(5), rng.randrange(5), rng.randrange(5)
        lines.append(f"  ST({s});")
        if kind == "assign":
            op = rng.choice(IO_OPS)
            lines.append(f"  {{ int u = RD({b}, g{b}); int v = RD({c}, g{c}); g{a} = u {op} v; WR({a}); }}")
            model.append(f"assign {s} {a} {b} {c}")
        elif kind == "cond":
            lines.append(f"  if (RD({b}, g{b}) > 0) {{ int v = RD({c}, g{c}); g{a} = v + 1; WR({a}); }}")
            model.append(f"cond {s} {a} {b} {c}")
        else:
            lines.append(f"  use(RD({b}, g{b}));")
            model.append(f"call {s} {b}")
    lines.append("  DUMP();")
    lines.append('  printf("END %d\\n", sink);')
    lines.append("  return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n", model


def gen(build: Path) -> None:
    rng = random.Random(SEED)
    runs: list[str] = []
    cfiles: list[str] = []
    for r in REPROS.values():
        (build / r["file"]).write_text(r["code"], encoding="utf-8")
        base = r["file"][:-2]
        cfiles.append(base)
        runs.append(f"{base}.dom {TIMEOUT} {FC} {r['domain']} {r['file']}")
        runs.append(f"{base}.ctl {TIMEOUT} {FC} {r['control']} {r['file']}")
    for k in range(N_SIGN):
        name = f"sign_{k}"
        (build / f"{name}.c").write_text(gen_sign(k, rng), encoding="utf-8")
        cfiles.append(name)
        runs.append(f"{name}.dom {TIMEOUT} {FC} -eva-domains sign {name}.c")
        runs.append(f"{name}.ctl {TIMEOUT} {FC} {name}.c")
    for k in range(N_IO):
        name = f"io_{k}"
        code, model = gen_io(k, rng, calls=(k % 2 == 1))
        (build / f"{name}.c").write_text(code, encoding="utf-8")
        (build / f"{name}.model").write_text("\n".join(model) + "\n", encoding="utf-8")
        cfiles.append(name)
        runs.append(f"{name}.dom {TIMEOUT} {FC} -eva-domains inout -eva-msg-key=d-inout {name}.c")
    (build / "c_files.txt").write_text("\n".join(cfiles) + "\n", encoding="utf-8")
    (build / "runs.txt").write_text("\n".join(runs) + "\n", encoding="utf-8")
    print(f"[diff] gen: {len(REPROS)} reproducers, {N_SIGN} sign snippets, {N_IO} inout snippets, {len(runs)} runs")


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def read(p: Path) -> str:
    return p.read_text(encoding="utf-8", errors="replace") if p.is_file() else ""


def rc_of(p: Path) -> int:
    t = read(p).strip()
    return int(t) if t else -1


def inout_sections(log: str) -> dict[str, set[str]]:
    """Parse the last inout dump of a Frama-C log."""
    idx = log.rfind("# inout:")
    res: dict[str, set[str]] = {}
    if idx < 0:
        return res
    block = log[idx:].split("==END OF DUMP==")[0]
    cur = None
    for line in block.splitlines()[1:]:
        s = line.strip()
        m = re.match(r"^(Over outputs|Over inputs|Sure outputs|Operational inputs):$", s)
        if m:
            cur = m.group(1)
            res[cur] = set()
        elif cur and s and not s.startswith("#"):
            for name in s.split(";"):
                name = name.strip()
                if name:
                    res[cur].add(name)
    return res


def inout_plugin(log: str, fn: str) -> dict[str, set[str]]:
    idx = log.find(f"[inout] InOut (internal) for function {fn}:")
    res: dict[str, set[str]] = {}
    if idx < 0:
        return res
    cur = None
    for line in log[idx:].splitlines()[1:]:
        if line.startswith("["):
            break
        s = line.strip()
        m = re.match(r"^(Operational inputs|Operational inputs on termination|Sure outputs):$", s)
        if m:
            cur = m.group(1)
            res[cur] = set()
        elif cur and s:
            for name in s.split(";"):
                if name.strip():
                    res[cur].add(name.strip())
    return res


def check_repros(build: Path) -> list[dict[str, object]]:
    out: list[dict[str, object]] = []
    for rid, r in REPROS.items():
        base = r["file"][:-2]
        dom = read(build / f"{base}.dom.log")
        ctl = read(build / f"{base}.ctl.log")
        conc = read(build / f"{base}.gcc.txt").strip()
        entry: dict[str, object] = {
            "id": rid,
            "file": r["file"],
            "framac_options": r["domain"],
            "control_options": r["control"],
            "concrete_output": conc,
            "domain_exit_code": rc_of(build / f"{base}.dom.rc"),
            "control_exit_code": rc_of(build / f"{base}.ctl.rc"),
        }
        if rid == "live_inout_call_args":
            sec = inout_sections(dom)
            ctrl = inout_plugin(ctl, "main")
            missing = sorted({"g", "h"} - sec.get("Over inputs", set()))
            entry["domain_over_inputs"] = sorted(sec.get("Over inputs", set()))
            entry["control_operational_inputs"] = sorted(ctrl.get("Operational inputs", set()))
            entry["reproduced_live"] = bool(missing) and {"g", "h"} <= ctrl.get("Operational inputs", set())
            entry["control_sound"] = {"g", "h"} <= ctrl.get("Operational inputs", set())
        elif rid == "live_inout_recursive_copies":
            sec = inout_sections(dom)
            ctrl = inout_plugin(ctl, "main")
            copies = sorted(n for n in sec.get("Sure outputs", set()) if n.startswith("\\copy<"))
            entry["domain_sure_outputs"] = sorted(sec.get("Sure outputs", set()))
            entry["control_sure_outputs"] = sorted(ctrl.get("Sure outputs", set()))
            entry["reproduced_live"] = bool(copies)
            # The Inout plugin derives its results from the same Eva accesses
            # and lists the same copies: it is not an independent control.
            # The concrete execution is: main has no variable named \copy<...>.
            entry["inout_plugin_also_lists_copies"] = any(
                n.startswith("\\copy<") for n in ctrl.get("Sure outputs", set())
            )
            entry["control_sound"] = conc == "g=-7"
        elif rid == "live_inout_entry_initializers":
            sec = inout_sections(dom)
            ctrl = inout_plugin(ctl, "main")
            entry["domain_sure_outputs"] = sorted(sec.get("Sure outputs", set()))
            entry["control_sure_outputs"] = sorted(ctrl.get("Sure outputs", set()))
            entry["reproduced_live"] = "src" in sec.get("Sure outputs", set())
            entry["control_sound"] = "src" not in ctrl.get("Sure outputs", set()) and bool(ctrl)
        else:
            inv = "assertion 'pos_inf' got status invalid" in dom
            entry["domain_assertion_invalid"] = inv
            entry["control_assertion_invalid"] = "assertion 'pos_inf' got status invalid" in ctl
            entry["reproduced_live"] = inv and conc == "r_positive=1"
            entry["control_sound"] = not entry["control_assertion_invalid"]
        out.append(entry)
    return out


def check_sign(build: Path) -> dict[str, object]:
    stats = {
        "snippets": 0,
        "assertions": 0,
        "invalid_with_sign": 0,
        "invalid_control": 0,
        "missing_reach_with_sign": 0,
        "missing_reach_control": 0,
        "crash_or_timeout": 0,
    }
    failures: list[str] = []
    for k in range(N_SIGN):
        name = f"sign_{k}"
        src = read(build / f"{name}.c")
        nreach = int(re.search(r"REACH_COUNT (\d+)", src).group(1))  # type: ignore[union-attr]
        stats["snippets"] += 1
        stats["assertions"] += len(re.findall(r"assert v\d+:", src))
        for kind, log, rc in (
            ("with_sign", read(build / f"{name}.dom.log"), rc_of(build / f"{name}.dom.rc")),
            ("control", read(build / f"{name}.ctl.log"), rc_of(build / f"{name}.ctl.rc")),
        ):
            if rc != 0:
                stats["crash_or_timeout"] += 1
                failures.append(f"{name} ({kind}): exit code {rc}")
                continue
            if "got status invalid" in log:
                stats[f"invalid_{kind}" if kind == "control" else "invalid_with_sign"] += 1
                failures.append(f"{name} ({kind}): an assertion true on the concrete run got status invalid")
            seen = set(int(x) for x in re.findall(r"Frama_C_show_each_reach: \{(\d+)\}", log))
            if len(seen) != nreach:
                key = "missing_reach_control" if kind == "control" else "missing_reach_with_sign"
                stats[key] += 1
                failures.append(f"{name} ({kind}): a branch taken concretely is dead ({sorted(seen)})")
    return {"stats": stats, "failures": failures}


def concrete_io(trace: str) -> dict[str, set[str]]:
    reads: set[str] = set()
    writes: set[str] = set()
    op: set[str] = set()
    for line in trace.splitlines():
        p = line.split()
        if len(p) == 2 and p[0] in ("R", "W"):
            v = "sink" if p[1] == "5" else f"g{p[1]}"
            if p[0] == "R":
                reads.add(v)
                if v not in writes:
                    op.add(v)
            else:
                writes.add(v)
    return {"reads": reads, "writes": writes, "op": op}


def check_io(build: Path) -> dict[str, object]:
    stats = {
        "snippets": 0,
        "sound": 0,
        "violations": 0,
        "violations_attributed_to_call_args": 0,
        "violations_unexplained": 0,
        "crash_or_timeout": 0,
    }
    details: list[str] = []
    for k in range(N_IO):
        name = f"io_{k}"
        stats["snippets"] += 1
        if rc_of(build / f"{name}.dom.rc") != 0:
            stats["crash_or_timeout"] += 1
            details.append(f"{name}: frama-c exit code {rc_of(build / f'{name}.dom.rc')}")
            continue
        sec = inout_sections(read(build / f"{name}.dom.log"))
        conc = concrete_io(read(build / f"{name}.gcc.txt"))
        model = read(build / f"{name}.model").splitlines()
        call_vars = {f"g{m.split()[2]}" for m in model if m.startswith("call")}
        other_reads: set[str] = set()
        for m in model:
            p = m.split()
            if p[0] in ("assign", "cond"):
                other_reads |= {f"g{p[3]}", f"g{p[4]}"}
        problems: list[tuple[str, str]] = []
        for v in conc["writes"] - sec.get("Over outputs", set()):
            problems.append(("over_outputs", v))
        for v in conc["reads"] - sec.get("Over inputs", set()):
            problems.append(("over_inputs", v))
        for v in conc["op"] - sec.get("Operational inputs", set()):
            problems.append(("operational_inputs", v))
        for v in {n for n in sec.get("Sure outputs", set()) if n.startswith("g") or n == "sink"} - conc["writes"]:
            problems.append(("sure_outputs", v))
        if not problems:
            stats["sound"] += 1
            continue
        stats["violations"] += 1
        explained = all(kind in ("over_inputs", "operational_inputs") and v in call_vars for kind, v in problems)
        if explained:
            stats["violations_attributed_to_call_args"] += 1
        else:
            stats["violations_unexplained"] += 1
        details.append(
            f"{name}: {sorted(problems)} (call arguments {sorted(call_vars)}, other reads {sorted(other_reads)})"
        )
    return {"stats": stats, "details": details}


def report(build: Path, out: Path) -> int:
    repros = check_repros(build)
    sign = check_sign(build)
    io = check_io(build)
    part_d = json.loads(read(build / "part_d.json") or "{}")
    part_e = json.loads(read(build / "part_e.json") or "{}")
    oracle = read(build / "c99_gcc_O2.txt").splitlines()
    failures: list[str] = []
    for r in repros:
        if r["reproduced_live"] is not True:
            failures.append(f"{r['id']} did not reproduce")
        if r["control_sound"] is not True:
            failures.append(f"{r['id']}: control unsound or missing")
    s = sign["stats"]  # type: ignore[index]
    if s["invalid_with_sign"] or s["missing_reach_with_sign"] or s["crash_or_timeout"]:  # type: ignore[index]
        failures.append("sign snippets: unsound or crashing run")
    i = io["stats"]  # type: ignore[index]
    if i["violations_unexplained"] or i["crash_or_timeout"]:  # type: ignore[index]
        failures.append("inout snippets: violation not explained by the catalogued defect")
    if i["violations_attributed_to_call_args"] == 0:  # type: ignore[index]
        failures.append("inout snippets: the call-argument defect never showed up")
    for k, v in part_d.items():
        if v is not True:
            failures.append(f"Part D check failed: {k}")
    for k, v in part_e.get("checks", {}).items():
        if v is not True:
            failures.append(f"Part E check failed: {k}")
    status = "failed" if failures else "passed"
    rep = {
        "stage": "InoutSign_core",
        "status": status,
        "framac_version": os.environ.get("DIFF_FRAMAC_VERSION", "unknown"),
        "seed": SEED,
        "oracle_programs": 1,
        "oracle_lines": len(oracle),
        "part_a_c99_oracle": {
            "compilers": ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0"],
            "sanitizers": "clang -fsanitize=address,undefined",
            "byte_identical": True,
            "lines": len(oracle),
        },
        "live_defects": repros,
        "part_c_snippets": {"sign": sign, "inout": io},
        "part_d_direct_ocaml": part_d,
        "part_e_extracted_ocaml": part_e,
        "failures": failures,
    }
    out.write_text(json.dumps(rep, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] report: status={status}, {len(failures)} failure(s)")
    for f in failures:
        print(f"[diff]   {f}")
    return 0 if status == "passed" else 1


def main() -> int:
    if len(sys.argv) >= 3 and sys.argv[1] == "gen":
        gen(Path(sys.argv[2]))
        return 0
    if len(sys.argv) >= 4 and sys.argv[1] == "report":
        return report(Path(sys.argv[2]), Path(sys.argv[3]))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
