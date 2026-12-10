#!/usr/bin/env bash
# End-to-end offline validation for Unified Drop-In v6 (KernelStdlibAux_core,
# Stage 48, layered cleanly on top of kernel_patch + engine_patch +
# non_eva_patch + v4_patch + v5_patch -> 29-core unified Frama-C 35.0~~dev)
# inside a fresh framac-dropin-src:local container:
#
#   run_v6_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/v6_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/v6_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

V6_SUITES=(
  tests/libc
  tests/variadic/declared
  tests/variadic/defined
  tests/variadic/erroneous
  tests/variadic/known
  tests/pretty_printing
  tests/syntax
  tests/spec
  plugins/eva/tests/builtins
  plugins/eva/tests/float
  plugins/wp/tests/wp_acsl
  plugins/e-acsl/tests/libc
  plugins/e-acsl/tests/format
)

fail() { echo "[v6_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static 6-layer composition & disjointness pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "6-layer composition check failed"
echo "[v6_dropin] 6-layer composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/v6ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 900 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${V6_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[v6_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" "${NAT}/v6_replay.json" \
  > "${NAT}/v6_replay.log" 2>&1 || fail "native v6 replay failed"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 6 layers (kernel + engine + non_eva + v4 + v5 + v6) and build once
# ---------------------------------------------------------------------------
echo "[v6_dropin] applying kernel + engine + non_eva + v4 + v5 + v6 patches to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HERE}/apply_v6_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v6.log" 2>&1 || fail "apply_v6_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "v6 29-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "v6 29-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[v6_dropin] 29-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (v6 replay + libc Eva/WP/E-ACSL sanity + ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}"
echo "[v6_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" "${PAT}/v6_replay.json" \
  > "${PAT}/v6_replay.log" 2>&1 || fail "patched v6 replay failed"

timeout 300 python3 "${REPORT}" libc-sanity "${ROOT}" "${PAT}/libc_sanity.json" \
  > "${PAT}/libc_sanity.log" 2>&1 || fail "patched libc sanity check failed"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final v6_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/v6_dropin_report.json"
