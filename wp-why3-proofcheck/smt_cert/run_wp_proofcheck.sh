#!/usr/bin/env bash
set -euo pipefail

# Offline Proof-Checked Frama-C WP VC Certification Runner.
# Intended to run inside `framac-certc:local` with `--network=none` after copying
# `wp-why3-proofcheck/` into a writable container path (e.g. `/tmp/work/wp-why3-proofcheck`).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPORT_OUT="${1:-${PROJECT_ROOT}/reports/wp_proofcheck_report.json}"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

export PYTHONIOENCODING="utf-8"
export PYTHONPATH="${PROJECT_ROOT}${PYTHONPATH:+:${PYTHONPATH}}"

echo "=== [wp-why3-proofcheck] Running full offline proof-checked WP VC certification ==="
echo "Project root : ${PROJECT_ROOT}"
echo "Report output: ${REPORT_OUT}"

timeout 600 python3 -m smt_cert.cli certify \
  --root "${PROJECT_ROOT}" \
  --report "${REPORT_OUT}"
