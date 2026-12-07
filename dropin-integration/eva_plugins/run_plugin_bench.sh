#!/usr/bin/env bash
# Track 1 end to end, offline, inside framac-analysis:latest (Frama-C
# 34.0~beta, OCaml 5.5.2, gcc, clang, python3):
#
#   run_plugin_bench.sh <Frama-C-Verification root> <output dir>
#
#   1. build.sh: the four verified adapters, the common library and the GC
#      profiling hook, from the read-only extracted cores;
#   2. checks that every verified domain is registered (-eva-domains help);
#   3. replays every reproducers/<domain>/cases.json, native and verified;
#   4. benchmarks the C99 corpus (benchmarks/corpus) under cvalue, each
#      native domain, its verified drop-in, the verified drop-in with
#      DROPIN_FAST_PATH=1, and the sign+equality+symbolic-locations
#      combination (median of BENCH_RUNS runs after one warm-up);
#   5. the generated scaling series (benchmarks/scaling, N = 8..512 tracked
#      globals), same configurations, to expose per-operation costs;
#   6. plugin_report.py writes plugin_bench_report.json in <output dir>.
#
# Exit code: 0 when every reproducer expectation holds and the verified
# domains miss no concrete value; 1 otherwise; 2 on harness failure.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
DI="${ROOT}/dropin-integration"
PLUG="${OUT}/plugins"
BENCH_RUNS="${BENCH_RUNS:-5}"
BENCH_JOBS="${BENCH_JOBS:-4}"

fail() { echo "[plugins] HARNESS FAILURE: $*" >&2; exit 2; }

bash "${DI}/eva_plugins/build.sh" "${ROOT}" "${PLUG}" > "${OUT}/build.log" 2>&1 || fail "plugin build (see build.log)"

frama-c -load-module "${PLUG}/dropin_common.cmxs,${PLUG}/verified_sign.cmxs,${PLUG}/verified_equality.cmxs,${PLUG}/verified_taint.cmxs,${PLUG}/verified_symbolic_locs.cmxs" \
  -eva-domains help > "${OUT}/domains.txt" 2>&1 || fail "plugins do not load"
for d in verified-sign verified-equality verified-taint verified-symbolic-locs; do
  grep -q "^  ${d} " "${OUT}/domains.txt" || fail "${d} is not registered"
done

python3 - > "${OUT}/environment.json" <<'PY'
import json, os, platform, subprocess
def sh(c):
    return subprocess.run(c, shell=True, capture_output=True, text=True).stdout.strip()
print(json.dumps({
    "frama_c": sh("frama-c -version"),
    "ocaml": sh("ocamlfind ocamlopt -version"),
    "zarith": sh("ocamlfind query -format %v zarith"),
    "gcc": sh("gcc -dumpfullversion"),
    "clang": sh("clang -dumpversion"),
    "cpus": os.cpu_count(),
    "machine": platform.machine(),
    "kernel": platform.release(),
    "bench_runs": int(os.environ.get("BENCH_RUNS", "5")),
    "bench_jobs": int(os.environ.get("BENCH_JOBS", "4")),
}, indent=2))
PY

python3 "${DI}/eva_plugins/plugin_bench.py" replay --plugins "${PLUG}" \
  --cases "${DI}/reproducers" --out "${OUT}/replay.json" 2>&1 | tee "${OUT}/replay.log"

python3 "${DI}/eva_plugins/plugin_bench.py" bench --plugins "${PLUG}" \
  --corpus "${DI}/benchmarks/corpus" --out "${OUT}/bench.json" \
  --runs "${BENCH_RUNS}" --jobs "${BENCH_JOBS}" > "${OUT}/bench.log" 2>&1 \
  || fail "benchmark driver failed (see bench.log)"

python3 "${DI}/eva_plugins/plugin_bench.py" bench --plugins "${PLUG}" \
  --corpus "${DI}/benchmarks/scaling" --out "${OUT}/scaling.json" \
  --runs "${BENCH_RUNS}" --jobs "${BENCH_JOBS}" > "${OUT}/scaling.log" 2>&1 \
  || fail "scaling benchmark failed (see scaling.log)"

python3 "${DI}/eva_plugins/plugin_report.py" "${OUT}/replay.json" "${OUT}/bench.json" \
  "${OUT}/scaling.json" "${OUT}/environment.json" "${OUT}/plugin_bench_report.json"
