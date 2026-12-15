#!/usr/bin/env bash
# End-to-end offline validation for the Kernel-Wide Hptmap_core Drop-In inside
# a fresh framac-dropin-src:local container:
#
#   run_hptmap_kernel_dropin.sh <Frama-C-Verification root> <output dir>
#
# Phases:
#   1. Static composition & extraction hygiene pre-check.
#   2. Native vanilla Frama-C 35.0~~dev baseline (suite + Eva bench + ptests).
#   3. Standalone Hptmap_core drop-in rebuild + dune runtest src/lib + suite
#      + Eva bench + upstream kernel/Eva/WP ptests.
#   4. Clean reset & full 6-layer composition on top of Unified Drop-In v5
#      (kernel + engine + non_eva + v4 + v5 + hptmap_kernel) rebuild +
#      dune runtest src/lib + suite verification.
#   5. Report assembly -> <output dir>/hptmap_kernel_report.json.
#
# The gates of phases 2 and 3 are also written, before phase 4 runs, to
# <output dir>/hptmap_kernel_standalone_report.json.
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/hptmap_kernel_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/hptmap_kernel_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

PTEST_SUITES=(
  tests/saveload
  tests/misc
  tests/syntax
  tests/spec
  tests/libc
  plugins/eva/tests/value
  plugins/eva/tests/builtins
  plugins/eva/tests/float
  plugins/eva/tests/traces
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_eva
)

fail() { echo "[hptmap_kernel_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

run_ocaml_suite() {
  local out_json="$1"
  rm -rf /tmp/hptmap_suite_build
  mkdir -p /tmp/hptmap_suite_build
  printf '(lang dune 3.8)\n' > /tmp/hptmap_suite_build/dune-project
  cp "${HERE}/reproducers/dune" \
     "${HERE}/reproducers/hptmap_kernel_suite.ml" \
     /tmp/hptmap_suite_build/
  (cd /tmp/hptmap_suite_build && opam exec -- dune build ./hptmap_kernel_suite.exe) \
    || fail "building hptmap_kernel_suite.exe failed"
  HPTMAP_SUITE_OUT="${out_json}" /tmp/hptmap_suite_build/_build/default/hptmap_kernel_suite.exe \
    || fail "running hptmap_kernel_suite.exe failed"
  rm -rf /tmp/hptmap_suite_build
}

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/hptptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 900 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${PTEST_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[hptmap_kernel_dropin] composition & hygiene pre-check passed"

# ---------------------------------------------------------------------------
# 2. Native baseline phase
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[hptmap_kernel_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

run_ocaml_suite "${NAT}/suite.json"
python3 "${REPORT}" eva-bench native "${ROOT}" "${NAT}/eva_bench.json" \
  || fail "native eva-bench failed"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Standalone patched phase (vanilla + hptmap_kernel_patch)
# ---------------------------------------------------------------------------
echo "[hptmap_kernel_dropin] === standalone patched phase"
bash "${HERE}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_standalone.log" 2>&1 || fail "standalone apply failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) \
  > "${OUT}/build_standalone.log" 2>&1 || fail "standalone dune build failed"
(cd "${SRC}" && timeout 120 opam exec -- dune runtest src/lib) \
  > "${OUT}/runtest_lib_standalone.log" 2>&1 || fail "standalone dune runtest src/lib failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install_standalone.log" 2>&1 || fail "standalone dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_standalone_seconds.txt"
echo "[hptmap_kernel_dropin] standalone rebuild + runtest + install took $(cat "${OUT}/build_standalone_seconds.txt")s"

PAT="${OUT}/patched"
mkdir -p "${PAT}"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

run_ocaml_suite "${PAT}/suite.json"
python3 "${REPORT}" eva-bench patched "${ROOT}" "${PAT}/eva_bench.json" \
  || fail "patched eva-bench failed"
run_ptests patched "${PAT}"

# The gates of the native and standalone phases, written before the composed phase runs.
python3 "${REPORT}" standalone "${ROOT}" "${OUT}" "${OUT}/hptmap_kernel_standalone_report.json" \
  || fail "standalone gates failed"

# ---------------------------------------------------------------------------
# 4. Composed 6-layer phase (Unified v5 + hptmap_kernel_patch)
# ---------------------------------------------------------------------------
echo "[hptmap_kernel_dropin] === composed Unified v5 + hptmap_kernel_patch phase"
git -C "${SRC}" checkout -- .
git -C "${SRC}" clean -fd

bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_kernel.log" 2>&1 || fail "apply_kernel_patch failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_engine.log" 2>&1 || fail "apply_engine_patch failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_non_eva.log" 2>&1 || fail "apply_non_eva_patch failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_v4.log" 2>&1 || fail "apply_v4_patch failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_v5.log" 2>&1 || fail "apply_v5_patch failed"
bash "${HERE}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" \
  > "${OUT}/apply_v5_hptmap.log" 2>&1 || fail "apply_hptmap_kernel_patch on v5 failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) \
  > "${OUT}/build_v5.log" 2>&1 || fail "v5+hptmap dune build failed"
(cd "${SRC}" && timeout 120 opam exec -- dune runtest src/lib) \
  > "${OUT}/runtest_lib_v5.log" 2>&1 || fail "v5+hptmap dune runtest src/lib failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install_v5.log" 2>&1 || fail "v5+hptmap dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_v5_seconds.txt"
echo "[hptmap_kernel_dropin] v5+hptmap rebuild + runtest + install took $(cat "${OUT}/build_v5_seconds.txt")s"

V5OUT="${OUT}/v5_composed"
mkdir -p "${V5OUT}"
run_ocaml_suite "${V5OUT}/suite.json"

# ---------------------------------------------------------------------------
# 5. Assemble final report
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/hptmap_kernel_report.json"
