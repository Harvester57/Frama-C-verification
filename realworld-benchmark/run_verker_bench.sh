#!/usr/bin/env bash
# Offline head-to-head benchmark comparing vanilla Frama-C 35.0~~dev against
# frama-c-verified on the pinned evdenis/verker Linux kernel library corpus
# inside framac-verker-corpus:local (--network=none).
#
# Usage (inside container):
#   run_verker_bench.sh <realworld-benchmark dir> <output dir>
#
# Environment overrides:
#   VERKER_DIR="/home/opam/corpus/verker"
#   BENCH_JOBS=4
#   WP_TIMEOUT=15
#   FRAMAC_VERIFIED_SRC=""     Optional frama-c-verified tree to build & install (--release)
#   VERIFIED_FC_BIN=""         Optional pre-installed verified binary (e.g. frama-c-verified)
#   VANILLA_COMMIT=""
#   VERIFIED_COMMIT=""
set -euo pipefail

BENCH_DIR="$(cd "${1:?realworld-benchmark dir}" && pwd)"
OUT_DIR="$(mkdir -p "${2:?output dir}" && cd "${2}" && pwd)"

VERKER_DIR="${VERKER_DIR:-/home/opam/corpus/verker}"
BENCH_JOBS="${BENCH_JOBS:-4}"
WP_TIMEOUT="${WP_TIMEOUT:-15}"
FRAMAC_VERIFIED_SRC="${FRAMAC_VERIFIED_SRC:-}"
VERIFIED_FC_BIN="${VERIFIED_FC_BIN:-}"
VANILLA_COMMIT="${VANILLA_COMMIT:-unknown}"
VERIFIED_COMMIT="${VERIFIED_COMMIT:-unknown}"

MANIFEST="${BENCH_DIR}/verker_manifest.json"
ANALYZER="${BENCH_DIR}/analyze_verker_bench.py"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

[ -d "${VERKER_DIR}/src" ] || { echo "[verker-bench] missing ${VERKER_DIR}/src" >&2; exit 2; }
[ -f "${MANIFEST}" ] || { echo "[verker-bench] missing ${MANIFEST}" >&2; exit 2; }

echo "[verker-bench] === Phase 1: Vanilla Frama-C ($(frama-c -version | head -1)) ==="
python3 "${ANALYZER}" run-phase vanilla "${MANIFEST}" "${VERKER_DIR}" "${OUT_DIR}/vanilla.json" \
  --fc-bin frama-c --jobs "${BENCH_JOBS}" --wp-timeout "${WP_TIMEOUT}"

if [ -n "${FRAMAC_VERIFIED_SRC}" ]; then
  echo "[verker-bench] === Building frama-c-verified from ${FRAMAC_VERIFIED_SRC} ==="
  (cd "${FRAMAC_VERIFIED_SRC}" && opam exec -- dune build --release @install) > "${OUT_DIR}/verified_build.log" 2>&1
  (cd "${FRAMAC_VERIFIED_SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT_DIR}/verified_install.log" 2>&1
  VERIFIED_FC_BIN="frama-c"
elif [ -z "${VERIFIED_FC_BIN}" ]; then
  if command -v frama-c-verified >/dev/null 2>&1; then
    VERIFIED_FC_BIN="frama-c-verified"
  else
    echo "[verker-bench] ERROR: provide FRAMAC_VERIFIED_SRC or pre-installed VERIFIED_FC_BIN" >&2
    exit 2
  fi
fi

echo "[verker-bench] === Phase 2: Verified Frama-C (${VERIFIED_FC_BIN}: $(${VERIFIED_FC_BIN} -version | head -1)) ==="
python3 "${ANALYZER}" run-phase verified "${MANIFEST}" "${VERKER_DIR}" "${OUT_DIR}/verified.json" \
  --fc-bin "${VERIFIED_FC_BIN}" --jobs "${BENCH_JOBS}" --wp-timeout "${WP_TIMEOUT}"

echo "[verker-bench] === Phase 3: Head-to-Head Comparison ==="
python3 "${ANALYZER}" compare "${MANIFEST}" "${OUT_DIR}/vanilla.json" "${OUT_DIR}/verified.json" \
  "${OUT_DIR}/verker_bench_report.json" \
  --vanilla-commit "${VANILLA_COMMIT}" \
  --verified-commit "${VERIFIED_COMMIT}"

echo "[verker-bench] COMPLETE: ${OUT_DIR}/verker_bench_report.json"
