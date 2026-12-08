#!/usr/bin/env bash
# Unified drop-in validation (Track 2 kernel + Engine hooks + Track 1 overlaid
# Eva plugins) end to end, offline, inside a fresh framac-dropin-src:local
# container (Frama-C master 438c6df4c2 / 35.0~~dev in /home/opam/frama-c):
#
#   run_unified_dropin.sh <Frama-C-Verification root> <output dir>
#
#   1. Composition pre-check: verify kernel_patch and engine_patch touch
#      strictly disjoint upstream files and use distinct library names.
#   2. Native baseline phase (before patching):
#      - kernel_probe (#1-#4, #106) and Track 2 Eva reproducers;
#      - Track 1 plugins built against native Frama-C (confirm 35.0~~dev
#        compatibility);
#      - all 54 Track 1 cases (native domains + base_only) and all 16 engine
#        cases (native taint + native verified-taint);
#      - upstream plugins/eva/tests/{value,float,builtins,secure_flow}
#        (archived result files + PTESTS_REPS forced timing runs);
#      - 20-program C99 corpus (cvalue; cvalue,taint; full 4-domain native).
#   3. Unified patch + single rebuild:
#      - apply_kernel_patch.sh + apply_engine_patch.sh on the same source tree;
#      - single dune build @install + dune install --release;
#      - build all 4 Track 1 plugins (verified-sign, verified-equality,
#        verified-symbolic-locs via eva_plugins/build.sh, and verified-taint
#        with verified-taint-overlay.patch via engine_patch/build_overlay_plugin.sh)
#        into a single plugin directory and verify all 4 register together.
#   4. Unified verification phase:
#      - kernel_probe + Track 2 Eva reproducers (default + full verified stack);
#      - all 54 Track 1 cases + all 16 engine cases (unified native taint +
#        overlaid verified-taint, with all 4 overlaid plugins loaded together);
#      - cross-layer simultaneous full-stack replay across all 73 cases;
#      - upstream plugins/eva/tests/{value,float,builtins,secure_flow}
#        (archived result files + PTESTS_REPS forced timing runs);
#      - 20-program C99 corpus (cvalue; cvalue,taint native; cvalue,verified-taint
#        overlaid; full 4-domain verified stack).
#   5. unified_report.py emits unified_dropin_report.json in <output dir>.
#
# Never touches the network. Read-only reuse of kernel_patch/, engine_patch/,
# eva_plugins/, reproducers/, and benchmarks/.
# Exit code: 0 on full pass, 1 on verification failure, 2 on harness failure.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/unified_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/unified_report.py"

SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
)
PTESTS_REPS="${PTESTS_REPS:-3}"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"
BENCH_RUNS="${BENCH_RUNS:-5}"
BENCH_JOBS="${BENCH_JOBS:-4}"

fail() { echo "[unified] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition check (strictly disjoint patches and library names)
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "patch/library composition check failed"
echo "[unified] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/uptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"

  : > "${dir}/ptests_times.txt"
  for _ in $(seq 1 "${PTESTS_REPS}"); do
    local s e
    s=$(date +%s.%N)
    (cd "${SRC}" && ./dev/test.sh -f "${SUITES[@]}" -- -j "${PTESTS_JOBS}" > /dev/null 2>&1)
    e=$(date +%s.%N)
    python3 -c "print(round(${e} - ${s}, 3))" >> "${dir}/ptests_times.txt"
  done
}

run_kernel_probe_and_eva() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/ukprobe.XXXXXX)"
  cp "${KERNEL_DIR}/reproducers/kernel_probe.ml" "${b}/"
  (cd "${b}" && ocamlfind ocamlopt -package frama-c.kernel -shared kernel_probe.ml -o kernel_probe.cmxs) \
    > "${dir}/probe-build.log" 2>&1 || fail "kernel probe build (${label})"
  echo "int main(void) { return 0; }" > "${b}/d.c"
  KPROBE_OUT="${dir}/probe.jsonl" frama-c -load-module "${b}/kernel_probe.cmxs" "${b}/d.c" \
    > "${dir}/probe.log" 2>&1 || fail "kernel probe run (${label})"
  rm -rf "${b}"

  for c in "${KERNEL_DIR}"/reproducers/k*.c; do
    local n; n="$(basename "${c}" .c)"
    (cd "$(dirname "${c}")" && frama-c -no-unicode "$(basename "${c}")" -eva -warn-special-float none \
       -then -report-csv "${dir}/${n}.csv") > "${dir}/${n}.log" 2>&1
  done
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}/prof" "${NAT}/plug"
echo "[unified] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

run_kernel_probe_and_eva native "${NAT}"

bash "${EVA_DIR}/build.sh" "${ROOT}" "${NAT}/plug" \
  > "${NAT}/plugin-build.log" 2>&1 || fail "native Track 1 plugin build failed"
cp "${NAT}/plug/dropin_profile.cmxs" "${NAT}/prof/"

python3 "${REPORT}" replay-native "${ROOT}" "${NAT}/plug" "${NAT}/replay_native.json" \
  > "${NAT}/replay_native.log" 2>&1 || fail "native replay failed"

run_ptests native "${NAT}"

python3 "${REPORT}" bench-native "${ROOT}" "${NAT}/prof" "${BENCH_RUNS}" "${BENCH_JOBS}" "${NAT}/corpus_bench.json" \
  > "${NAT}/corpus_bench.log" 2>&1 || fail "native corpus bench failed"

# ---------------------------------------------------------------------------
# 3. Unified patch + single rebuild + overlaid 4-plugin build
# ---------------------------------------------------------------------------
echo "[unified] applying kernel_patch and engine_patch to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"

(cd "${SRC}" \
  && git add -N plugins/eva/src/utils/engine_taint_hooks.ml plugins/eva/src/utils/engine_taint_hooks.mli \
  && git diff --stat -- src plugins) > "${OUT}/patch_stat.txt"

echo "[unified] rebuilding and installing unified Frama-C once"
s=$(date +%s.%N)
(cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 || fail "unified dune build failed"
(cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/install.log" 2>&1 \
  || fail "unified dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[unified] rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Unified verification phase
# ---------------------------------------------------------------------------
UNI="${OUT}/unified"
mkdir -p "${UNI}/prof" "${UNI}/oplug"
echo "[unified] === unified phase: $(frama-c -version)"
frama-c -version > "${UNI}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${UNI}/commit.txt"

run_kernel_probe_and_eva unified "${UNI}"

# Build the five non-overlaid adapters, then verified-taint with the overlay
# via engine_patch/build_overlay_plugin.sh into the same plugin directory.
DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges" \
  bash "${EVA_DIR}/build.sh" "${ROOT}" "${UNI}/oplug" \
  > "${UNI}/plugin-build.log" 2>&1 || fail "unified non-overlay plugins build failed"
bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${UNI}/oplug" \
  > "${UNI}/overlay-build.log" 2>&1 || fail "unified overlay plugin build failed"
cp "${UNI}/oplug/dropin_profile.cmxs" "${UNI}/prof/"

# Verify all 6 plugins dynlink cleanly together and register their domains.
frama-c -no-unicode -load-module \
  "${UNI}/oplug/dropin_profile.cmxs,${UNI}/oplug/dropin_common.cmxs,${UNI}/oplug/verified_sign.cmxs,${UNI}/oplug/verified_equality.cmxs,${UNI}/oplug/verified_taint.cmxs,${UNI}/oplug/verified_symbolic_locs.cmxs,${UNI}/oplug/verified_octagon.cmxs,${UNI}/oplug/verified_gauges.cmxs" \
  -eva-domains help > "${UNI}/domains_help.txt" 2>&1 || fail "unified 6-plugin dynlink check failed"
for d in verified-sign verified-equality verified-taint verified-symbolic-locs verified-octagon verified-gauges; do
  grep -q "${d}" "${UNI}/domains_help.txt" || fail "domain ${d} not registered"
done
echo "[unified] all 6 verified plugins dynlinked and registered together"

python3 "${REPORT}" replay-unified "${ROOT}" "${UNI}/oplug" "${UNI}/replay_unified.json" \
  > "${UNI}/replay_unified.log" 2>&1 || fail "unified replay failed"

python3 "${REPORT}" upstream-domains "${SRC}" "${UNI}/oplug" "${UNI}/upstream_domain_tests.json" \
  > "${UNI}/upstream_domain_tests.log" 2>&1 || fail "upstream octagon/gauges domain tests failed"

run_ptests unified "${UNI}"

python3 "${REPORT}" bench-unified "${ROOT}" "${UNI}/prof" "${UNI}/oplug" "${BENCH_RUNS}" "${BENCH_JOBS}" "${UNI}/corpus_bench.json" \
  > "${UNI}/corpus_bench.log" 2>&1 || fail "unified corpus bench failed"

# ---------------------------------------------------------------------------
# 5. Emit unified report
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/unified_dropin_report.json"
