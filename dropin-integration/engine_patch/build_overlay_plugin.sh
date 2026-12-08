#!/usr/bin/env bash
# Builds the Track 1 verified-taint plugin with the engine-hook overlay,
# against a Frama-C patched by apply_engine_patch.sh. Runs inside the
# container, offline.
#
#   build_overlay_plugin.sh <Frama-C-Verification root> <output dir>
#
# dropin-integration/eva_plugins/ is never modified: it is copied to a
# temporary directory, verified-taint-overlay.patch is applied to the copy of
# verified_taint.ml (git apply --check first), and the copy's build.sh builds
# dropin_profile.cmxs, dropin_common.cmxs and verified_taint.cmxs into
# <output dir>. The overlay adds two calls to the patched engine's
# Eva__Engine_taint_hooks (it does not build against an unpatched Frama-C):
#   - the "taint" extension records the bases it writes (#34, Mem_exec);
#   - the domain registers its tainted assume statements (#48, partitioning).
set -euo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
T="$(mktemp -d /tmp/overlay.XXXXXX)"

cp -r "${ROOT}/dropin-integration/eva_plugins" "${T}/"
tr -d '\r' < "${HERE}/verified-taint-overlay.patch" > "${T}/overlay.patch"
(cd "${T}/eva_plugins/verified_taint" \
   && git apply --check "${T}/overlay.patch" \
   && git apply "${T}/overlay.patch")
DROPIN_ADAPTERS=verified_taint bash "${T}/eva_plugins/build.sh" "${ROOT}" "${OUT}"
rm -rf "${T}"
echo "[engine_patch] verified-taint built with the engine-hook overlay in ${OUT}"
