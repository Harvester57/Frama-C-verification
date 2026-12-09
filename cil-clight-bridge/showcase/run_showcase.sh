#!/usr/bin/env bash
# Offline runner for cil-clight-bridge flagship showcase & adversarial suite.
# Runs inside framac-certc:local (--network=none).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

chmod +x "${ROOT_DIR}/fc_certc/build_tools.sh" "${ROOT_DIR}/fc_certc/fc-certc"
"${ROOT_DIR}/fc_certc/build_tools.sh" "${ROOT_DIR}/rocq" "${ROOT_DIR}/fc_certc/_bin"
exec python3 "${SCRIPT_DIR}/run_showcase.py"
