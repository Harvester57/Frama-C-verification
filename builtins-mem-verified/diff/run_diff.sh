#!/usr/bin/env bash
# Differential probe for BuiltinsMem_core: live Frama-C 34.0~beta Eva builtins
# (builtins_memory.ml, builtins_string.ml, builtins_malloc.ml) versus real C99
# executions, plus the verified Rocq extraction when present (Part E).
#
# Runs inside framac-analysis:latest, offline (--network=none). Writes DIFF_OUT
# (default diff/diff_report.json) and LIVE_SUMMARY_OUT (default
# diff/live/live_bugs_summary.json); exits 1 when the report is not "passed".
#
# Parts:
#   C99 oracle   c99_builtins_mem_oracle.c built 6-way (gcc/clang x -O0/-O2,
#                plus gcc/clang -fsanitize=address,undefined), bit-identical.
#   A-D, E       diff_probe.ml loaded into Frama-C (see its header).
#   CLI          random C programs (memset/memcpy/memmove/strlen/strchr/memchr,
#                exact and imprecise sizes) run under gcc+ASan/UBSan, then
#                re-analysed by `frama-c -eva -eva-builtins-auto` with every
#                concrete result asserted: an invalid or unreached assertion
#                is a Frama-C soundness failure.
#   Live         live/run_live_reproducers.sh (BMEM-01..08, issues #49..#56).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
ROCQ_EXTRACTED_DIR="${BUILTINS_MEM_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ROCQ_ML="${ROCQ_EXTRACTED_DIR}/builtins_mem_core_rocq.ml"
ROCQ_MLI="${ROCQ_EXTRACTED_DIR}/builtins_mem_core_rocq.mli"
PART_E_ML="${SCRIPT_DIR}/part_e_rocq.ml"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_builtins_mem_oracle.c"
LIVE_SH="${SCRIPT_DIR}/live/run_live_reproducers.sh"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
LIVE_OUT="${LIVE_SUMMARY_OUT:-${SCRIPT_DIR}/live/live_bugs_summary.json}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-400}"
CLI_PROGRAMS="${DIFF_CLI_PROGRAMS:-24}"

for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${LIVE_SH}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/builtins_mem_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

# ---------------------------------------------------------------------------
# C99 oracle, 6-way
# ---------------------------------------------------------------------------
echo "[diff] Building & running the C99 oracle (gcc/clang x -O0/-O2 + ASan/UBSan)..."
for cc in gcc clang; do
  for opt in O0 O2; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt"
  done
  "${cc}" -std=c99 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
    -fno-sanitize-recover=all -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_san"
  "${BUILD_DIR}/c99_${cc}_san" > "${BUILD_DIR}/c99_${cc}_san.txt"
done
for other in gcc_O2 clang_O0 clang_O2 gcc_san clang_san; do
  cmp "${BUILD_DIR}/c99_gcc_O0.txt" "${BUILD_DIR}/c99_${other}.txt"
done
ORACLE_LINES="$(wc -l < "${BUILD_DIR}/c99_gcc_O0.txt")"
echo "[diff] C99 oracle: 6 builds agree bit-for-bit on ${ORACLE_LINES} lines (ASan/UBSan clean)."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O0.txt"

# ---------------------------------------------------------------------------
# Part E hook (verified extraction)
# ---------------------------------------------------------------------------
HOOK_ML="${BUILD_DIR}/part_e_hook.ml"
EXTRA_CMX=()
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
EVA_CORE_DIR="$(ocamlfind query frama-c-eva.core)"
if [[ -f "${ROCQ_ML}" && -f "${ROCQ_MLI}" && -f "${ROCQ_ZARITH_SHIM_ML}" ]]; then
  API_OPS="$(grep -cE '^val api_[A-Za-z0-9_]+' "${ROCQ_MLI}" || true)"
  echo "[diff] Part E: extraction found (${API_OPS} api_* values); compiling it."
  cp "${ROCQ_ZARITH_SHIM_ML}" "${BUILD_DIR}/zarith_shim.ml"
  cp "${ROCQ_ML}" "${BUILD_DIR}/builtins_mem_core_rocq.ml"
  cp "${ROCQ_MLI}" "${BUILD_DIR}/builtins_mem_core_rocq.mli"
  ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/zarith_shim.ml"
  ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/builtins_mem_core_rocq.mli"
  ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/builtins_mem_core_rocq.ml"
  EXTRA_CMX=("${BUILD_DIR}/zarith_shim.cmx" "${BUILD_DIR}/builtins_mem_core_rocq.cmx")
  if [[ -f "${PART_E_ML}" ]]; then
    # Phase 3: per-operation differential, must define
    #   val run : unit -> string * bool   (JSON object, passed)
    cp "${PART_E_ML}" "${HOOK_ML}"
  else
    cat > "${HOOK_ML}" << EOF
module R = Builtins_mem_core_rocq
let run () =
  ({|{"enabled":true,"status":"extraction compiled and linked; per-operation differential pending (add diff/part_e_rocq.ml)","api_ops":${API_OPS}}|}, true)
EOF
  fi
else
  echo "[diff] Part E: no extraction at ${ROCQ_EXTRACTED_DIR} (Phase 3 hook stubbed)."
  cat > "${HOOK_ML}" << 'EOF'
let run () =
  ({|{"enabled":false,"status":"extraction builtins_mem_core_rocq.{ml,mli} not found; hook stubbed"}|}, true)
EOF
fi

# ---------------------------------------------------------------------------
# Probe plugin (Parts A-E)
# ---------------------------------------------------------------------------
cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
echo "[diff] Compiling diff_probe.ml against OCaml $(ocamlopt -version)..."
ocamlfind ocamlopt -package "${PKGS}" -I "${BUILD_DIR}" -I "${EVA_CORE_DIR}" -c "${HOOK_ML}"
ocamlfind ocamlopt -package "${PKGS}" -I "${BUILD_DIR}" -I "${EVA_CORE_DIR}" -c "${BUILD_DIR}/diff_probe.ml"
ocamlfind ocamlopt -package "${PKGS}" -shared \
  "${EXTRA_CMX[@]}" "${BUILD_DIR}/part_e_hook.cmx" "${BUILD_DIR}/diff_probe.cmx" \
  -o "${BUILD_DIR}/diff_probe.cmxs"

printf 'int builtins_mem_diff_dummy(void) { return 0; }\n' > "${BUILD_DIR}/dummy.c"
echo "[diff] Running the probe inside Frama-C ($(frama-c -version))..."
probe_rc=0
DIFF_OUT="${BUILD_DIR}/probe_report.json" \
  frama-c -machdep x86_64 -load-module "${BUILD_DIR}/diff_probe.cmxs" "${BUILD_DIR}/dummy.c" || probe_rc=$?
echo "[diff] Probe exit code ${probe_rc}"

# ---------------------------------------------------------------------------
# CLI differential: random C programs vs frama-c -eva -eva-builtins-auto
# ---------------------------------------------------------------------------
echo "[diff] CLI differential on ${CLI_PROGRAMS} random C programs..."
mkdir -p "${BUILD_DIR}/cli"
cat > "${BUILD_DIR}/cli_diff.py" << 'PYEOF'
import json, os, random, re, subprocess, sys

out_dir = sys.argv[1]
n_programs = int(sys.argv[2])
seed = int(sys.argv[3])
out_json = sys.argv[4]
rng = random.Random(seed)
N = 16

HEADER = r'''#include <string.h>
#include <stdio.h>
#ifdef __FRAMAC__
#include <__fc_builtin.h>
#define NI(lo, hi, conc) Frama_C_size_t_interval((lo), (hi))
#else
#define NI(lo, hi, conc) ((size_t)(conc))
#endif
unsigned char g0[16];
unsigned char g1[16];
'''

def gen(idx):
    mem = {"g0": [0] * N, "g1": [0] * N}
    body, results, tags = [], [], set()
    for name in ("g0", "g1"):
        for i in range(N):
            v = 0 if rng.random() < 0.2 else rng.randint(1, 255)
            mem[name][i] = v
            body.append(f"  {name}[{i}] = {v};")
    for name in ("g0", "g1"):
        mem[name][N - 1] = 0
        body.append(f"  {name}[{N - 1}] = 0;")
    for _ in range(rng.randint(6, 12)):
        kind = rng.choice(["memset", "memset_imp", "memcpy", "memcpy_imp", "memmove", "memmove_imp",
                           "strlen", "strchr", "memchr"])
        g = rng.choice(["g0", "g1"])
        o = "g1" if g == "g0" else "g0"
        if kind in ("memset", "memset_imp"):
            off = rng.randint(0, N)
            conc = rng.randint(0, N - off)
            c = rng.choice([0, 0x42, 0xff, -1, 0x1ff, rng.randint(-300, 600)])
            if kind == "memset":
                body.append(f"  memset({g} + {off}, {c}, {conc});")
            else:
                lo = rng.randint(0, conc)
                hi = conc + rng.randint(0, 6)
                if off + hi > N:
                    tags.add("imprecise_memset_tail_oob")
                body.append(f"  memset({g} + {off}, {c}, NI({lo}, {hi}, {conc}));")
            for k in range(conc):
                mem[g][off + k] = c & 0xff
        elif kind in ("memcpy", "memcpy_imp"):
            doff, soff = rng.randint(0, N), rng.randint(0, N)
            conc = rng.randint(0, min(N - doff, N - soff))
            if kind == "memcpy":
                body.append(f"  memcpy({g} + {doff}, {o} + {soff}, {conc});")
            else:
                lo = rng.randint(0, conc)
                hi = conc + rng.randint(0, 6)
                body.append(f"  memcpy({g} + {doff}, {o} + {soff}, NI({lo}, {hi}, {conc}));")
            mem[g][doff:doff + conc] = mem[o][soff:soff + conc]
        elif kind in ("memmove", "memmove_imp"):
            doff, soff = rng.randint(0, N), rng.randint(0, N)
            conc = rng.randint(0, min(N - doff, N - soff))
            if kind == "memmove":
                body.append(f"  memmove({g} + {doff}, {g} + {soff}, {conc});")
            else:
                lo = rng.randint(0, conc)
                hi = conc + rng.randint(0, 6)
                body.append(f"  memmove({g} + {doff}, {g} + {soff}, NI({lo}, {hi}, {conc}));")
            tmp = mem[g][soff:soff + conc]
            mem[g][doff:doff + conc] = tmp
        else:
            off = rng.randint(0, N - 1)
            if 0 not in mem[g][off:]:
                continue
            r = len(results)
            if kind == "strlen":
                val = mem[g][off:].index(0)
                body.append(f"  r[{r}] = (long)strlen((const char *){g} + {off});")
            elif kind == "strchr":
                c = rng.choice([0, mem[g][rng.randint(0, N - 1)], rng.randint(0, 255), rng.randint(-300, 600)])
                c8 = c & 0xff
                val = -1
                for i in range(off, N):
                    if mem[g][i] == c8:
                        val = i
                        break
                    if mem[g][i] == 0:
                        break
                body.append(f"  {{ const char *p = strchr((const char *){g} + {off}, {c}); "
                            f"r[{r}] = p ? (long)((const unsigned char *)p - {g}) : -1L; }}")
            else:
                n = rng.randint(0, N - off)
                c = rng.choice([0, mem[g][rng.randint(0, N - 1)], rng.randint(0, 255), rng.randint(-300, 600)])
                c8 = c & 0xff
                val = -1
                for i in range(off, off + n):
                    if mem[g][i] == c8:
                        val = i
                        break
                body.append(f"  {{ const void *p = memchr({g} + {off}, {c}, {n}); "
                            f"r[{r}] = p ? (long)((const unsigned char *)p - {g}) : -1L; }}")
            results.append(val)
    nr = max(1, len(results))
    asserts = [f"  //@ assert r[{i}] == {v};" for i, v in enumerate(results)]
    for name in ("g0", "g1"):
        asserts += [f"  //@ assert {name}[{i}] == {mem[name][i]};" for i in range(N)]
    prints = ["#ifndef __FRAMAC__"]
    prints += [f'  printf("r {i} %ld\\n", r[{i}]);' for i in range(len(results))]
    prints += [f'  printf("{name} {i} %u\\n", (unsigned){name}[{i}]);' for name in ("g0", "g1") for i in range(N)]
    prints.append("#endif")
    src = HEADER + f"long r[{nr}];\nint main(void) {{\n" + "\n".join(body + prints + asserts) + "\n  return 0;\n}\n"
    expected = [f"r {i} {v}" for i, v in enumerate(results)]
    expected += [f"{name} {i} {mem[name][i]}" for name in ("g0", "g1") for i in range(N)]
    return src, expected, len(asserts), sorted(tags)

summary = {"programs": 0, "harness_mismatches": 0, "framac_crashes": 0, "framac_soundness_failures": 0,
           "assertions_total": 0, "assertions_valid": 0, "assertions_unknown": 0, "attribution": {},
           "failure_samples": []}
re_ass = re.compile(r"Assertions\s+(\d+) valid\s+(\d+) unknown\s+(\d+) invalid\s+(\d+) total")
for idx in range(n_programs):
    src, expected, n_asserts, tags = gen(idx)
    path = os.path.join(out_dir, f"prog_{idx:03d}.c")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(src)
    exe = path[:-2]
    subprocess.run(["gcc", "-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wall", "-Wno-unused-variable", "-Wno-memset-transposed-args", path, "-o", exe],
                   check=True)
    run = subprocess.run([exe], capture_output=True, text=True, check=True)
    summary["programs"] += 1
    if run.stdout.split("\n")[:-1] != expected:
        summary["harness_mismatches"] += 1
        continue
    fc = subprocess.run(["frama-c", "-machdep", "x86_64", "-eva", "-eva-builtins-auto", path],
                        capture_output=True, text=True)
    log = fc.stdout + fc.stderr
    m = re_ass.search(log)
    failure = None
    if fc.returncode != 0 or m is None:
        summary["framac_crashes"] += 1
        failure = f"exit {fc.returncode}"
    else:
        valid, unknown, invalid, total = map(int, m.groups())
        summary["assertions_total"] += n_asserts
        summary["assertions_valid"] += valid
        summary["assertions_unknown"] += unknown
        if invalid > 0 or total < n_asserts:
            summary["framac_soundness_failures"] += 1
            failure = f"invalid={invalid} reached={total}/{n_asserts}"
    if failure is not None:
        key = "bug_memset_imprecise_extra_oob_bottom" if "imprecise_memset_tail_oob" in tags else "unexplained"
        summary["attribution"][key] = summary["attribution"].get(key, 0) + 1
        if len(summary["failure_samples"]) < 5:
            summary["failure_samples"].append({"program": os.path.basename(path), "attr": key,
                                               "failure": failure, "source": src[-1500:]})
with open(out_json, "w", encoding="utf-8") as fh:
    json.dump(summary, fh, indent=2)
print(f"[cli] programs={summary['programs']} harness_mismatches={summary['harness_mismatches']} "
      f"framac_crashes={summary['framac_crashes']} framac_soundness_failures={summary['framac_soundness_failures']} "
      f"attribution={summary['attribution']}")
PYEOF
cli_rc=0
python3 "${BUILD_DIR}/cli_diff.py" "${BUILD_DIR}/cli" "${CLI_PROGRAMS}" "${DIFF_SEED}" "${BUILD_DIR}/cli_report.json" || cli_rc=$?

# ---------------------------------------------------------------------------
# Live reproducers of the confirmed defects
# ---------------------------------------------------------------------------
echo "[diff] Re-running the live reproducers (BMEM-01..08)..."
live_rc=0
LIVE_SUMMARY_OUT="${LIVE_OUT}" bash "${LIVE_SH}" || live_rc=$?

# ---------------------------------------------------------------------------
# Merge
# ---------------------------------------------------------------------------
mkdir -p "$(dirname "${OUT_FILE}")"
rc=0
python3 - "${BUILD_DIR}/probe_report.json" "${BUILD_DIR}/cli_report.json" "${LIVE_OUT}" "${OUT_FILE}" \
  "${probe_rc}" "${cli_rc}" "${live_rc}" "${ORACLE_LINES}" << 'PYEOF' || rc=$?
import json, sys
probe_p, cli_p, live_p, out_p = sys.argv[1:5]
probe_rc, cli_rc, live_rc, oracle_lines = map(int, sys.argv[5:9])
def load(p):
    try:
        with open(p, encoding="utf-8") as fh:
            return json.load(fh)
    except Exception as e:
        return {"load_error": str(e)}
probe, cli, live = load(probe_p), load(cli_p), load(live_p)
cli_ok = cli_rc == 0 and cli.get("harness_mismatches", 1) == 0 and cli.get("programs", 0) > 0
passed = (probe_rc == 0 and probe.get("passed") is True and cli_ok
          and live_rc == 0 and live.get("all_reproduced") is True)
report = dict(probe)
report["passed"] = passed
report["c99_oracle_build"] = {"builds": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2",
                                         "gcc ASan+UBSan", "clang ASan+UBSan"],
                              "bit_identical": True, "trace_lines": oracle_lines}
report["cli_differential"] = cli
report["live_reproducers"] = live
report["exit_codes"] = {"probe": probe_rc, "cli": cli_rc, "live": live_rc}
with open(out_p, "w", encoding="utf-8") as fh:
    json.dump(report, fh, separators=(",", ":"))
    fh.write("\n")
print(f"[diff] Report written to {out_p}: passed={passed}")
sys.exit(0 if passed else 1)
PYEOF
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
