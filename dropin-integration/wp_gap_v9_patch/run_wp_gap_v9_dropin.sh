#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/wp_gap_v9_patch/
# (Drop-In v9a: wiring all 9 Stage 49 live defects from WpGap_core additively
# on top of the 11-layer 46-core Frama-C 35.0~~dev stack) inside a fresh
# framac-dropin-src:local container (--network=none):
#
#   run_wp_gap_v9_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/wp_gap_v9_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
HPT_DIR="${ROOT}/dropin-integration/hptmap_kernel_patch"
V6_DIR="${ROOT}/dropin-integration/v6_patch"
EVA_EXT_DIR="${ROOT}/dropin-integration/eva_ext_patch"
EVA_V7_DIR="${ROOT}/dropin-integration/eva_core_v7_patch"
WP_V8_DIR="${ROOT}/dropin-integration/wp_full_v8_patch"
CIL_V8_DIR="${ROOT}/dropin-integration/cil_acsl_full_v8_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/wp_gap_v9_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

WP_V9_SUITES=(
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bts
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_eva
  plugins/wp/tests/wp_gallery
  plugins/wp/tests/wp_hoare
  plugins/wp/tests/wp_manual
  plugins/wp/tests/wp_plugin
  plugins/wp/tests/wp_region
  plugins/wp/tests/wp_store
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_usage
  plugins/region/tests/code
  plugins/region/tests/datamodels
  plugins/region/tests/guards
  plugins/region/tests/region
  plugins/region/tests/units
)

fail() { echo "[wp_gap_v9_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[wp_gap_v9_dropin] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/wpv9ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 1200 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${WP_V9_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[wp_gap_v9_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/wp_gap_v9_replay.json" \
  > "${NAT}/wp_gap_v9_replay.log" 2>&1 || echo "[wp_gap_v9_dropin] NOTE: native replay exited non-zero (check log)"
if [ "${SKIP_PTESTS:-0}" != "1" ]; then
  run_ptests native "${NAT}"
fi

# ---------------------------------------------------------------------------
# 3. Apply all 12 layers (11-layer 46-core stack + wp_gap_v9_patch) & build
# ---------------------------------------------------------------------------
echo "[wp_gap_v9_dropin] applying 12-layer stack to ${SRC}"
for s in \
  kernel_patch/apply_kernel_patch.sh \
  engine_patch/apply_engine_patch.sh \
  non_eva_patch/apply_non_eva_patch.sh \
  v4_patch/apply_v4_patch.sh \
  v5_patch/apply_v5_patch.sh \
  hptmap_kernel_patch/apply_hptmap_kernel_patch.sh \
  v6_patch/apply_v6_patch.sh \
  eva_ext_patch/apply_eva_ext_patch.sh \
  eva_core_v7_patch/apply_eva_core_v7_patch.sh \
  wp_full_v8_patch/apply_wp_full_v8_patch.sh \
  cil_acsl_full_v8_patch/apply_cil_acsl_full_v8_patch.sh \
  wp_gap_v9_patch/apply_wp_gap_v9_patch.sh
do
  tag="$(echo "${s}" | cut -d/ -f1)"
  sed -i 's/\r$//' "${ROOT}/dropin-integration/${s}" 2>/dev/null || true
  bash "${ROOT}/dropin-integration/${s}" "${ROOT}" "${SRC}" > "${OUT}/apply_${tag}.log" 2>&1 \
    || fail "${s} failed"
done

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "12-layer dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "12-layer dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[wp_gap_v9_dropin] 12-layer rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (9/9 v9a replay + wp_full_v8 & non_eva WP
#    non-regression + ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}"
echo "[wp_gap_v9_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/wp_gap_v9_replay.json" \
  > "${PAT}/wp_gap_v9_replay.log" 2>&1 || echo "[wp_gap_v9_dropin] NOTE: patched v9a replay exited non-zero (check log)"

# Non-regression on wp_full_v8_patch (45/45 WP/Qed/Region/Alias cases)
timeout 900 python3 "${WP_V8_DIR}/wp_full_v8_report.py" replay "${ROOT}" patched "${PAT}/wp_v8_replay.json" \
  > "${PAT}/wp_v8_replay.log" 2>&1 || echo "[wp_gap_v9_dropin] NOTE: wp_v8 replay exited non-zero (check log)"

# Non-regression on non_eva_patch WP cases (#162/#164, #165, #221, #231-#233, #235, #282)
timeout 600 python3 "${NON_EVA_DIR}/non_eva_report.py" replay "${ROOT}" "${PAT}/non_eva_wp_replay.json" \
  > "${PAT}/non_eva_wp_replay.log" 2>&1 || echo "[wp_gap_v9_dropin] NOTE: non_eva replay exited non-zero (check log)"

if [ "${SKIP_PTESTS:-0}" != "1" ]; then
  run_ptests patched "${PAT}"
fi

# ---------------------------------------------------------------------------
# 5. Generate final wp_gap_v9_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/wp_gap_v9_dropin_report.json"
