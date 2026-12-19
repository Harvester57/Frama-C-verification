#!/usr/bin/env bash
# Offline VerKer external VC proof-checking stress runner inside framac-certc:local (--network=none).
# Usage:
#   run_verker_stress.sh <verker_dir> [report_out]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
VERKER_DIR="${1:?path to external evdenis/verker directory}"
REPORT_OUT="${2:-${PROJECT_ROOT}/reports/verker_stress_report.json}"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

export PYTHONIOENCODING="utf-8"
export PYTHONPATH="${PROJECT_ROOT}${PYTHONPATH:+:${PYTHONPATH}}"

FC_BIN="${FRAMA_C_BIN:-frama-c}"

EXTRA_ARGS=()
if [ -n "${VERKER_MAX_VCS_PER_FILE:-}" ]; then
  EXTRA_ARGS+=(--max-vcs-per-file "${VERKER_MAX_VCS_PER_FILE}")
fi
if [ -n "${VERKER_LIMIT:-}" ]; then
  EXTRA_ARGS+=(--limit "${VERKER_LIMIT}")
fi

echo "=== [wp-why3-proofcheck/verker_stress] Offline VerKer External VC Certification ==="
echo "Project root: ${PROJECT_ROOT}"
echo "VerKer dir  : ${VERKER_DIR}"
echo "Frama-C bin : ${FC_BIN}"
echo "Report out  : ${REPORT_OUT}"

timeout -k 10 "${VERKER_OVERALL_TIMEOUT:-3600}" python3 -u -m verker_stress.runner \
  --verker-dir "${VERKER_DIR}" \
  --report "${REPORT_OUT}" \
  --fc-bin "${FC_BIN}" \
  --wp-timeout "${VERKER_WP_TIMEOUT:-10}" \
  --coqc-timeout "${VERKER_COQC_TIMEOUT:-10}" \
  --smt-timeout "${VERKER_SMT_TIMEOUT:-10}" \
  --jobs "${VERKER_JOBS:-8}" \
  "${EXTRA_ARGS[@]}"
