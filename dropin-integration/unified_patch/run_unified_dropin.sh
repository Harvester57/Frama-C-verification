#!/usr/bin/env bash
# Unified v4 drop-in validation (Track 2 kernel + Engine hooks + Non-Eva
# verified subsystems + v4 verified subsystems [Parser, KernelSpec, WpBackend,
# From/PDG/Slicing/Sparecode/Impact/Scope] + Track 1 8 overlaid Eva plugins)
# end to end, offline, inside a fresh framac-dropin-src:local container
# (Frama-C 35.0~~dev in /home/opam/frama-c):
#
#   run_unified_dropin.sh <Frama-C-Verification root> <output dir>
#
#   1. Composition pre-check: verify kernel_patch, engine_patch, and
#      non_eva_patch touch strictly disjoint upstream files and use pairwise
#      distinct OCaml library names.
#   2. Native baseline phase (before patching):
#      - kernel_probe (23 probes) and Track 2 Eva reproducers;
#      - all 8 Track 1 plugins built against native Frama-C;
#      - all Track 1 cases (8 domains), all 16 engine cases, and all Non-Eva
#        reproducer/control cases (RTE, ACSL, CIL/CilTransform, WP/Qed/Why3);
#      - upstream plugins/eva/tests/{value,float,builtins,secure_flow},
#        plugins/rte/tests/{basic,manual}, and
#        plugins/wp/tests/{wp_acsl,wp_bytes,wp_typed,wp_tip,wp_bts}
#        (archived result files + PTESTS_REPS forced Eva timing runs);
#      - 20-program C99 corpus (cvalue; cvalue,taint; cvalue,octagon;
#        cvalue,gauges; cvalue,bitwise; full 7-domain native stack).
#   3. Unified patch + single rebuild:
#      - apply_kernel_patch.sh + apply_engine_patch.sh + apply_non_eva_patch.sh
#        read-only on the same source tree;
#      - single dune build @install + dune install --release;
#      - build all 8 Track 1 plugins (7 non-overlaid via eva_plugins/build.sh
#        plus overlaid verified-taint via engine_patch/build_overlay_plugin.sh)
#        into a single plugin directory and verify all 8 register together.
#   4. Unified verification phase:
#      - kernel_probe + Track 2 Eva reproducers (default + 8-domain full stack);
#      - all Track 1 cases + all 16 engine cases + simultaneous 8-domain
#        cross-layer replay across every Eva case;
#      - all Non-Eva reproducer/control cases on the same unified binary;
#      - upstream domain tests (octagon, gauges, bitwise, multidim);
#      - all 11 upstream Eva + RTE + WP ptests suites + Eva forced timing runs;
#      - 20-program C99 corpus (cvalue; cvalue,taint native & overlaid;
#        verified-octagon; verified-gauges; verified-bitwise; verified-multidim;
#        full 8-domain verified stack).
#   5. unified_report.py emits unified_dropin_report.json in <output dir>.
#
# Never touches the network. Read-only reuse of kernel_patch/, engine_patch/,
# non_eva_patch/, eva_plugins/, reproducers/, and benchmarks/.
# Exit code: 0 on full pass, 1 on verification failure, 2 on harness failure.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/unified_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/unified_report.py"

EVA_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
)
ALL_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
  plugins/rte/tests/basic
  plugins/rte/tests/manual
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_bts
  plugins/report/tests/report
  plugins/pdg/tests/pdg
  plugins/slicing/tests/slicing
  plugins/sparecode/tests/sparecode
  plugins/impact/tests/impact
  plugins/scope/tests/scope
  tests/syntax
  tests/spec
)
PTESTS_REPS="${PTESTS_REPS:-3}"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"
BENCH_RUNS="${BENCH_RUNS:-5}"
BENCH_JOBS="${BENCH_JOBS:-4}"

fail() { echo "[unified] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition check (4-layer patches & 4 distinct OCaml libraries)
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "patch/library composition check failed"
echo "[unified] 4-layer composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/uptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${ALL_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"

  : > "${dir}/ptests_times.txt"
  for _ in $(seq 1 "${PTESTS_REPS}"); do
    local s e
    s=$(date +%s.%N)
    (cd "${SRC}" && ./dev/test.sh -f "${EVA_SUITES[@]}" -- -j "${PTESTS_JOBS}" > /dev/null 2>&1)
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

python3 "${NON_EVA_DIR}/non_eva_report.py" replay "${ROOT}" "${NAT}/non_eva_replay.json" \
  > "${NAT}/non_eva_replay.log" 2>&1 || fail "native non-Eva replay failed"

python3 "${V4_DIR}/v4_report.py" replay "${ROOT}" "${NAT}/v4_replay.json" \
  > "${NAT}/v4_replay.log" 2>&1 || fail "native v4 replay failed"

run_ptests native "${NAT}"

python3 "${REPORT}" bench-native "${ROOT}" "${NAT}/prof" "${BENCH_RUNS}" "${BENCH_JOBS}" "${NAT}/corpus_bench.json" \
  > "${NAT}/corpus_bench.log" 2>&1 || fail "native corpus bench failed"

# ---------------------------------------------------------------------------
# 3. Unified 4-layer patch composition + single rebuild + overlaid 8-plugin build
# ---------------------------------------------------------------------------
echo "[unified] applying kernel_patch, engine_patch, non_eva_patch, and v4_patch to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"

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

# Build the seven non-overlaid adapters, then verified-taint with the overlay
# via engine_patch/build_overlay_plugin.sh into the same plugin directory.
DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
  bash "${EVA_DIR}/build.sh" "${ROOT}" "${UNI}/oplug" \
  > "${UNI}/plugin-build.log" 2>&1 || fail "unified non-overlay plugins build failed"
bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${UNI}/oplug" \
  > "${UNI}/overlay-build.log" 2>&1 || fail "unified overlay plugin build failed"
cp "${UNI}/oplug/dropin_profile.cmxs" "${UNI}/prof/"

# Verify all 8 plugins dynlink cleanly together and register their domains.
frama-c -no-unicode -load-module \
  "${UNI}/oplug/dropin_profile.cmxs,${UNI}/oplug/dropin_common.cmxs,${UNI}/oplug/verified_sign.cmxs,${UNI}/oplug/verified_equality.cmxs,${UNI}/oplug/verified_taint.cmxs,${UNI}/oplug/verified_symbolic_locs.cmxs,${UNI}/oplug/verified_octagon.cmxs,${UNI}/oplug/verified_gauges.cmxs,${UNI}/oplug/verified_bitwise.cmxs,${UNI}/oplug/verified_multidim.cmxs" \
  -eva-domains help > "${UNI}/domains_help.txt" 2>&1 || fail "unified 8-plugin dynlink check failed"
for d in verified-sign verified-equality verified-taint verified-symbolic-locs verified-octagon verified-gauges verified-bitwise verified-multidim; do
  grep -q "${d}" "${UNI}/domains_help.txt" || fail "domain ${d} not registered"
done
echo "[unified] all 8 verified plugins dynlinked and registered together"

python3 "${REPORT}" replay-unified "${ROOT}" "${UNI}/oplug" "${UNI}/replay_unified.json" \
  > "${UNI}/replay_unified.log" 2>&1 || fail "unified replay failed"

python3 "${NON_EVA_DIR}/non_eva_report.py" replay "${ROOT}" "${UNI}/non_eva_replay.json" \
  > "${UNI}/non_eva_replay.log" 2>&1 || fail "unified non-Eva replay failed"

python3 "${V4_DIR}/v4_report.py" replay "${ROOT}" "${UNI}/v4_replay.json" \
  > "${UNI}/v4_replay.log" 2>&1 || fail "unified v4 replay failed"

python3 "${REPORT}" upstream-domains "${SRC}" "${UNI}/oplug" "${UNI}/upstream_domain_tests.json" \
  > "${UNI}/upstream_domain_tests.log" 2>&1 || fail "upstream domain tests failed"

run_ptests unified "${UNI}"

python3 "${REPORT}" bench-unified "${ROOT}" "${UNI}/prof" "${UNI}/oplug" "${BENCH_RUNS}" "${BENCH_JOBS}" "${UNI}/corpus_bench.json" \
  > "${UNI}/corpus_bench.log" 2>&1 || fail "unified corpus bench failed"

# ---------------------------------------------------------------------------
# 5. Emit unified report
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/unified_dropin_report.json"
