#!/usr/bin/env bash
# Engine drop-in end to end, offline, inside a fresh framac-dropin-src:local
# container (Frama-C master built from source in /home/opam/frama-c):
#
#   run_engine_dropin.sh <Frama-C-Verification root> <output dir>
#
#   1. native phase: the installed, unpatched Frama-C replays every Track 1
#      taint case and every engine case with native taint and with the
#      verified-taint plugin, runs Frama-C's own taint and value suites
#      (plugins/eva/tests/secure_flow, plugins/eva/tests/value) with their
#      result files archived, PTESTS_REPS forced timing runs of secure_flow,
#      and the C99 corpus with -eva-domains cvalue and cvalue,taint (median of
#      BENCH_RUNS runs, GC counters, oracle containment);
#   2. apply_engine_patch.sh, dune build @install, dune install --release;
#   3. verified phase: the same steps on the patched engine, plus the
#      verified-taint plugin built with the engine-hook overlay
#      (build_overlay_plugin.sh) replaying every case;
#   4. engine_report.py writes engine_dropin_report.json in <output dir>.
#
# Never touches the network. Exit code: 0 when every case meets its
# expectation and no upstream test differs without classification, 1
# otherwise, 2 on harness failure.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
HERE="${ROOT}/dropin-integration/engine_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
SUITES=(plugins/eva/tests/secure_flow plugins/eva/tests/value)
TIMING_SUITE=plugins/eva/tests/secure_flow
PTESTS_REPS="${PTESTS_REPS:-3}"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"
BENCH_RUNS="${BENCH_RUNS:-5}"
BENCH_JOBS="${BENCH_JOBS:-4}"
REPORT="${HERE}/engine_report.py"

fail() { echo "[engine] HARNESS FAILURE: $*" >&2; exit 2; }

ptests() {
  local label="$1"
  local s e status dirs=()
  s=$(date +%s.%N)
  (cd "${SRC}" && ./dev/test.sh -p "${SUITES[@]}" -- -j "${PTESTS_JOBS}") > "/tmp/${label}-ptests.log" 2>&1
  status=$?
  e=$(date +%s.%N)
  echo "{\"label\": \"${label}\", \"exit\": ${status}, \"seconds\": $(python3 -c "print(round(${e} - ${s}, 3))")}" \
    > "/tmp/${label}-ptests.json"
  for suite in "${SUITES[@]}"; do
    for r in "${SRC}/_build/default/${suite}/result" "${SRC}/_build/default/${suite}"/result_*; do
      [ -d "${r}" ] && dirs+=("${r#"${SRC}"/}")
    done
  done
  (cd "${SRC}" && tar czf "/tmp/${label}-results.tgz" "${dirs[@]}") 2> /dev/null || true
  echo "[engine] ${label}: upstream suites exit ${status}, ${#dirs[@]} result directories archived"
}

phase() {
  local label="$1" dir="${OUT}/$1"
  mkdir -p "${dir}/prof" "${dir}/plug"
  echo "[engine] === ${label}: $(frama-c -version)"
  frama-c -version > "${dir}/version.txt"
  git -C "${SRC}" log -1 --format=%H > "${dir}/commit.txt"

  # GC profile module alone (prof/, native taint runs) and with the
  # verified-taint adapter (plug/, plugin runs), built against the installed
  # Frama-C by eva_plugins/build.sh (read-only reuse).
  DROPIN_ADAPTERS=verified_taint bash "${ROOT}/dropin-integration/eva_plugins/build.sh" "${ROOT}" "${dir}/plug" \
    > "${dir}/plugin-build.log" 2>&1 || fail "verified-taint plugin build (${label})"
  cp "${dir}/plug/dropin_profile.cmxs" "${dir}/prof/"

  python3 "${REPORT}" replay "${ROOT}" "${dir}/prof" taint "${dir}/replay_taint.json" \
    > "${dir}/replay_taint.log" 2>&1 || fail "taint replay (${label})"
  python3 "${REPORT}" replay "${ROOT}" "${dir}/plug" verified-taint "${dir}/replay_verified_taint.json" \
    > "${dir}/replay_verified_taint.log" 2>&1 || fail "verified-taint replay (${label})"

  # Patched engine only: verified-taint with the engine-hook overlay
  # (oplug/), which calls the patched engine's Eva__Engine_taint_hooks.
  if [ "${label}" = "verified" ]; then
    mkdir -p "${dir}/oplug"
    bash "${HERE}/build_overlay_plugin.sh" "${ROOT}" "${dir}/oplug" \
      > "${dir}/overlay-build.log" 2>&1 || fail "verified-taint overlay build"
    python3 "${REPORT}" replay "${ROOT}" "${dir}/oplug" verified-taint "${dir}/replay_verified_taint_overlay.json" \
      > "${dir}/replay_verified_taint_overlay.log" 2>&1 || fail "verified-taint overlay replay"
  fi

  ptests "${label}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"

  : > "${dir}/ptests_times.txt"
  for _ in $(seq 1 "${PTESTS_REPS}"); do
    local s e
    s=$(date +%s.%N)
    (cd "${SRC}" && ./dev/test.sh -f "${TIMING_SUITE}" -- -j "${PTESTS_JOBS}" > /dev/null 2>&1)
    e=$(date +%s.%N)
    python3 -c "print(round(${e} - ${s}, 3))" >> "${dir}/ptests_times.txt"
  done

  python3 "${REPORT}" bench "${ROOT}" "${dir}/prof" "${BENCH_RUNS}" "${BENCH_JOBS}" "${dir}/corpus_bench.json" \
    > "${dir}/corpus_bench.log" 2>&1 || fail "corpus bench (${label})"
}

phase native

echo "[engine] applying the verified-engine patch"
bash "${HERE}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply.log" 2>&1 || fail "patch does not apply"
(cd "${SRC}" && git add -N plugins/eva/src/utils/engine_taint_hooks.ml plugins/eva/src/utils/engine_taint_hooks.mli \
   && git diff --stat -- plugins) > "${OUT}/patch_stat.txt"
s=$(date +%s.%N)
(cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 || fail "patched build failed"
(cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/install.log" 2>&1 \
  || fail "patched install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"

phase verified

python3 "${REPORT}" report "${OUT}" "${OUT}/engine_dropin_report.json"
