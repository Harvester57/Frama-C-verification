#!/usr/bin/env bash
set -euo pipefail

# Offline External Corpus Stress-Test Runner (e.g., AutoRocq-bench verker/svcomp).
# Intended to run inside `framac-certc:local` with `--network=none` after copying
# `wp-why3-proofcheck/` and the external corpus into writable `/tmp/work` paths.
#
# Usage:
#   bash run_external_stress.sh <corpus_dir> <report_out.json> [extra cli args...]

if [ "$#" -lt 2 ]; then
  echo "Usage: $0 <corpus_dir> <report_out.json> [extra smt_cert stress-external args...]" >&2
  exit 2
fi

CORPUS_DIR="$1"
REPORT_OUT="$2"
shift 2

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

export PYTHONIOENCODING="utf-8"
export PYTHONPATH="${PROJECT_ROOT}${PYTHONPATH:+:${PYTHONPATH}}"

echo "=== [wp-why3-proofcheck] Running offline external corpus stress test ==="
echo "Project root : ${PROJECT_ROOT}"
echo "Corpus dir   : ${CORPUS_DIR}"
echo "Report output: ${REPORT_OUT}"

timeout 600 python3 -m smt_cert.cli stress-external \
  --root "${PROJECT_ROOT}" \
  --corpus-dir "${CORPUS_DIR}" \
  --report "${REPORT_OUT}" \
  "$@"
