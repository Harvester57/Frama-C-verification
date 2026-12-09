#!/usr/bin/env bash
# Standalone offline validation for Unified Drop-In v4 layer
# (Parser_core + KernelSpec_core + WpBackend_core + FromPdgSlicing_core,
# applied cleanly on top of non_eva_patch) inside a fresh framac-dropin-src:local
# container (Frama-C 35.0~~dev in /home/opam/frama-c):
#
#   run_v4_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/v4_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/v4_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

V4_SUITES=(
  tests/syntax
  tests/spec
  plugins/report/tests/report
  plugins/pdg/tests/pdg
  plugins/slicing/tests/slicing
  plugins/sparecode/tests/sparecode
  plugins/impact/tests/impact
  plugins/scope/tests/scope
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_bts
)

fail() { echo "[v4_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/v4ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${V4_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[v4_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

python3 "${REPORT}" replay "${ROOT}" "${NAT}/v4_replay.json" \
  > "${NAT}/v4_replay.log" 2>&1 || fail "native v4 replay failed"
run_ptests native "${NAT}"

echo "[v4_dropin] applying non_eva_patch and v4_patch to ${SRC}"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${HERE}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 || fail "v4 dune build failed"
(cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/install.log" 2>&1 \
  || fail "v4 dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[v4_dropin] rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

PAT="${OUT}/patched"
mkdir -p "${PAT}"
echo "[v4_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

python3 "${REPORT}" replay "${ROOT}" "${PAT}/v4_replay.json" \
  > "${PAT}/v4_replay.log" 2>&1 || fail "patched v4 replay failed"
run_ptests patched "${PAT}"

python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/v4_dropin_report.json"
