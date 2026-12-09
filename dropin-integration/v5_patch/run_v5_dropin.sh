#!/usr/bin/env bash
# End-to-end offline validation for Unified Drop-In v5 (Eacsl_core +
# EacslExt_core + SpecializedPlugins_core layered cleanly on top of
# kernel_patch + engine_patch + non_eva_patch + v4_patch -> 28-core unified
# Frama-C 35.0~~dev) inside a fresh framac-dropin-src:local container:
#
#   run_v5_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/v5_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/v5_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

V5_SUITES=(
  plugins/e-acsl/tests/acsl-rte
  plugins/e-acsl/tests/arith
  plugins/e-acsl/tests/bts
  plugins/e-acsl/tests/builtin
  plugins/e-acsl/tests/concurrency
  plugins/e-acsl/tests/constructs
  plugins/e-acsl/tests/examples
  plugins/e-acsl/tests/format
  plugins/e-acsl/tests/full-mtracking
  plugins/e-acsl/tests/gmp-only
  plugins/e-acsl/tests/inductive
  plugins/e-acsl/tests/libc
  plugins/e-acsl/tests/memory
  plugins/e-acsl/tests/special
  plugins/e-acsl/tests/temporal
  plugins/aorai/tests/ya
  plugins/acsl-importer/tests/basic
  plugins/instantiate/tests/api
  plugins/instantiate/tests/options
  plugins/instantiate/tests/plugin
  plugins/instantiate/tests/stdlib
  plugins/instantiate/tests/string
  plugins/volatile/tests/basic
  plugins/loop_analysis/tests/loop_analysis
  plugins/callgraph/tests/callgraph
  plugins/constant_propagation/tests/constant_propagation
  plugins/nonterm/tests/nonterm
)

fail() { echo "[v5_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & disjointness pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "5-layer composition check failed"
echo "[v5_dropin] 5-layer composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/v5ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 600 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${V5_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[v5_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" "${NAT}/v5_replay.json" \
  > "${NAT}/v5_replay.log" 2>&1 || fail "native v5 replay failed"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 5 layers (kernel + engine + non_eva + v4 + v5) and build once
# ---------------------------------------------------------------------------
echo "[v5_dropin] applying kernel_patch + engine_patch + non_eva_patch + v4_patch + v5_patch to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${HERE}/apply_v5_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "v5 28-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "v5 28-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[v5_dropin] 28-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (v5 replay + v4 compat smoke + upstream ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}"
echo "[v5_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" "${PAT}/v5_replay.json" \
  > "${PAT}/v5_replay.log" 2>&1 || fail "patched v5 replay failed"

echo "[v5_dropin] running v4 4-subsystem compatibility smoke verification on 28-core binary"
timeout 600 python3 "${V4_DIR}/v4_report.py" replay "${ROOT}" "${PAT}/v4_compat_replay.json" \
  > "${PAT}/v4_compat_replay.log" 2>&1 || fail "v4 compatibility smoke replay failed"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final v5_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/v5_dropin_report.json"
