#!/usr/bin/env bash
# Thin shim delegating offline Rocq 9.2 verification to tools/verify/run_verify.py.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
exec python3 "${REPO_ROOT}/tools/verify/run_verify.py" --config "${SCRIPT_DIR}/stage.toml" "$@"
