#!/usr/bin/env bash
# Track 2 end to end, offline, inside a fresh framac-dropin-src:local
# container (Frama-C master built from source in /home/opam/frama-c):
#
#   run_kernel_dropin.sh <Frama-C-Verification root> <output dir>
#
#   1. native phase: the installed, unpatched Frama-C runs the kernel probe
#      (issues #1-#4, #106), the Eva-level reproducers, Frama-C's own Eva
#      suites (plugins/eva/tests/{value,float,builtins}) with their result
#      files archived, PTESTS_REPS forced timing runs of those suites, and
#      the C99 benchmark corpus (median of BENCH_RUNS runs, GC counters);
#   2. apply_kernel_patch.sh, dune build @install, dune install --release;
#   3. verified phase: the same steps on the verified kernel;
#   4. kernel_report.py writes kernel_dropin_report.json in <output dir>.
#
# Never touches the network. Exit code: 0 when the report has no unexpected
# regression, 1 otherwise, 2 on harness failure.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
HERE="${ROOT}/dropin-integration/kernel_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
SUITES=(plugins/eva/tests/value plugins/eva/tests/float plugins/eva/tests/builtins)
PTESTS_REPS="${PTESTS_REPS:-3}"
BENCH_RUNS="${BENCH_RUNS:-5}"
BENCH_JOBS="${BENCH_JOBS:-4}"
CORPUS="${ROOT}/dropin-integration/benchmarks/corpus"

fail() { echo "[kernel] HARNESS FAILURE: $*" >&2; exit 2; }

phase() {
  local label="$1" dir="${OUT}/$1"
  mkdir -p "${dir}/plugins"
  echo "[kernel] === ${label}: $(frama-c -version)"
  frama-c -version > "${dir}/version.txt"
  git -C "${SRC}" log -1 --format=%H > "${dir}/commit.txt"

  local b; b="$(mktemp -d /tmp/kprobe.XXXXXX)"
  cp "${HERE}/reproducers/kernel_probe.ml" "${ROOT}/dropin-integration/eva_plugins/common/dropin_profile.ml" "${b}/"
  (cd "${b}" \
     && ocamlfind ocamlopt -package frama-c.kernel -shared kernel_probe.ml -o kernel_probe.cmxs \
     && ocamlfind ocamlopt -shared dropin_profile.ml -o "${dir}/plugins/dropin_profile.cmxs") \
    > "${dir}/probe-build.log" 2>&1 || fail "probe build (${label})"
  echo "int main(void) { return 0; }" > "${b}/d.c"
  KPROBE_OUT="${dir}/probe.jsonl" frama-c -load-module "${b}/kernel_probe.cmxs" "${b}/d.c" \
    > "${dir}/probe.log" 2>&1 || fail "probe run (${label})"

  for c in "${HERE}"/reproducers/k*.c; do
    local n; n="$(basename "${c}" .c)"
    (cd "$(dirname "${c}")" && frama-c -no-unicode "$(basename "${c}")" -eva -warn-special-float none \
       -then -report-csv "${dir}/${n}.csv") > "${dir}/${n}.log" 2>&1
  done

  tr -d '\r' < "${HERE}/ptests_run.sh" > "${b}/ptests_run.sh"
  PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}" bash "${b}/ptests_run.sh" "${label}" "${SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"

  : > "${dir}/ptests_times.txt"
  for _ in $(seq 1 "${PTESTS_REPS}"); do
    local s e
    s=$(date +%s.%N)
    (cd "${SRC}" && ./dev/test.sh -f "${SUITES[@]}" -- -j "${PTESTS_JOBS:-$(nproc)}" > /dev/null 2>&1)
    e=$(date +%s.%N)
    python3 -c "print(round(${e} - ${s}, 3))" >> "${dir}/ptests_times.txt"
  done

  if [ -f "${CORPUS}/manifest.json" ]; then
    python3 "${ROOT}/dropin-integration/eva_plugins/plugin_bench.py" bench --baseline-only \
      --plugins "${dir}/plugins" --corpus "${CORPUS}" --out "${dir}/corpus_bench.json" \
      --runs "${BENCH_RUNS}" --jobs "${BENCH_JOBS}" > "${dir}/corpus_bench.log" 2>&1 \
      || echo "[kernel] corpus bench reported a failure (${label}), see corpus_bench.log"
  fi
  rm -rf "${b}"
}

phase native

echo "[kernel] applying the verified-kernel patch"
tr -d '\r' < "${HERE}/apply_kernel_patch.sh" > /tmp/apply_kernel_patch.sh
bash /tmp/apply_kernel_patch.sh "${ROOT}" "${SRC}" > "${OUT}/apply.log" 2>&1 || fail "patch does not apply"
git -C "${SRC}" diff --stat > "${OUT}/patch_stat.txt"
s=$(date +%s.%N)
(cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 || fail "patched build failed"
(cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/install.log" 2>&1 \
  || fail "patched install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"

phase verified

python3 "${HERE}/kernel_report.py" "${OUT}" "${HERE}/ptests_classification.json" "${OUT}/kernel_dropin_report.json"
