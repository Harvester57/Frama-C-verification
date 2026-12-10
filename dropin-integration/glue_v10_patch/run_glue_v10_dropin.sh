#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/glue_v10_patch/
# (Layer v10b: upgrading the 13 remaining non_eva_patch structural fixes to
# direct live-data Rocq calls, fixing kernel crash #180, and upgrading v4/v6/
# engine glue on top of the 14-layer 50-core stack in Frama-C 35.0~~dev)
# inside a fresh framac-dropin-src:local container (--network=none):
#
#   run_glue_v10_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/glue_v10_patch"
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
WP_V9_DIR="${ROOT}/dropin-integration/wp_gap_v9_patch"
EVA_V9_DIR="${ROOT}/dropin-integration/eva_gap_v9_patch"
EVA_V10_DIR="${ROOT}/dropin-integration/eva_tail_v10_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/glue_v10_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

GLUE_V10_SUITES=(
  plugins/rte/tests/basic
  plugins/rte/tests/manual
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_bts
  tests/cil
  tests/spec
  tests/syntax
  tests/variadic/declared
  tests/variadic/defined
  tests/variadic/erroneous
  tests/variadic/known
  plugins/pdg/tests/pdg
  plugins/report/tests/report
  plugins/eva/tests/secure_flow
)

fail() { echo "[glue_v10] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & anti-dummy-glue pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[glue_v10] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/gluev10ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 1200 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${GLUE_V10_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[glue_v10] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/glue_v10_replay.json" \
  > "${NAT}/glue_v10_replay.log" 2>&1 || echo "[glue_v10] NOTE: native replay exited non-zero (check log)"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 14 layers + glue_v10_patch (50-core unified stack + Layer v10b)
# ---------------------------------------------------------------------------
echo "[glue_v10] applying 14-layer 50-core stack + glue_v10_patch to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HPT_DIR}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_hptmap_kernel.log" 2>&1 || fail "apply_hptmap_kernel_patch.sh failed"
bash "${V6_DIR}/apply_v6_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v6.log" 2>&1 || fail "apply_v6_patch.sh failed"
bash "${EVA_EXT_DIR}/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_ext.log" 2>&1 || fail "apply_eva_ext_patch.sh failed"
bash "${EVA_V7_DIR}/apply_eva_core_v7_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_v7.log" 2>&1 || fail "apply_eva_core_v7_patch.sh failed"
bash "${WP_V8_DIR}/apply_wp_full_v8_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_wp_v8.log" 2>&1 || fail "apply_wp_full_v8_patch.sh failed"
bash "${CIL_V8_DIR}/apply_cil_acsl_full_v8_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_cil_v8.log" 2>&1 || fail "apply_cil_acsl_full_v8_patch.sh failed"
bash "${WP_V9_DIR}/apply_wp_gap_v9_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_wp_gap_v9.log" 2>&1 || fail "apply_wp_gap_v9_patch.sh failed"
bash "${EVA_V9_DIR}/apply_eva_gap_v9_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_gap_v9.log" 2>&1 || fail "apply_eva_gap_v9_patch.sh failed"
bash "${EVA_V10_DIR}/apply_eva_tail_v10_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_tail_v10.log" 2>&1 || fail "apply_eva_tail_v10_patch.sh failed"
bash "${HERE}/apply_glue_v10_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_glue_v10.log" 2>&1 || fail "apply_glue_v10_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 600 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "50-core + glue_v10 dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "50-core + glue_v10 dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[glue_v10] 50-core + glue_v10 rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase:
#    - Layer v10b glue_v10 replay (CLI reproducers + compiled OCaml probes)
#    - Non-regression: non_eva_patch (29/29), v4_patch, v6_patch,
#      engine_patch, eva_tail_v10_patch
#    - Full ptests across RTE, WP, CIL, spec, syntax, variadic/*, PDG,
#      Report, and Eva secure_flow
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}/engine_prof" "${PAT}/engine_plug"
echo "[glue_v10] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/glue_v10_replay.json" \
  > "${PAT}/glue_v10_replay.log" 2>&1 || echo "[glue_v10] NOTE: patched glue_v10 replay exited non-zero (check log)"

# Non-regression: non_eva_patch (all 29 issues / 36 cases)
timeout 600 python3 "${NON_EVA_DIR}/non_eva_report.py" replay "${ROOT}" "${PAT}/non_eva_replay.json" \
  > "${PAT}/non_eva_replay.log" 2>&1 || echo "[glue_v10] NOTE: non_eva_patch replay exited non-zero (check log)"

# Non-regression: v4_patch (all 52 issues)
timeout 600 python3 "${V4_DIR}/v4_report.py" replay "${ROOT}" "${PAT}/v4_replay.json" \
  > "${PAT}/v4_replay.log" 2>&1 || echo "[glue_v10] NOTE: v4_patch replay exited non-zero (check log)"

# Non-regression: v6_patch (all 38 issues + printer roundtrips + scanf %n)
timeout 900 python3 "${V6_DIR}/v6_report.py" replay "${ROOT}" "${PAT}/v6_replay.json" \
  > "${PAT}/v6_replay.log" 2>&1 || echo "[glue_v10] NOTE: v6_patch replay exited non-zero (check log)"

# Non-regression: engine_patch (47 taint/engine cases on patched engine)
DROPIN_ADAPTERS=verified_taint bash "${ROOT}/dropin-integration/eva_plugins/build.sh" "${ROOT}" "${PAT}/engine_plug" \
  > "${PAT}/engine_plugin_build.log" 2>&1 || fail "verified-taint profile plugin build failed"
cp "${PAT}/engine_plug/dropin_profile.cmxs" "${PAT}/engine_prof/"
timeout 600 python3 "${ENGINE_DIR}/engine_report.py" replay "${ROOT}" "${PAT}/engine_prof" taint "${PAT}/engine_replay.json" \
  > "${PAT}/engine_replay.log" 2>&1 || echo "[glue_v10] NOTE: engine_patch replay exited non-zero (check log)"

# Non-regression: eva_tail_v10_patch (12/12 + 1/1 bitwise smoke)
timeout 600 python3 "${EVA_V10_DIR}/eva_tail_v10_report.py" replay "${ROOT}" patched "${PAT}/eva_tail_v10_replay.json" \
  > "${PAT}/eva_tail_v10_replay.log" 2>&1 || echo "[glue_v10] NOTE: eva_tail_v10 replay exited non-zero (check log)"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final glue_v10_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/glue_v10_dropin_report.json"
