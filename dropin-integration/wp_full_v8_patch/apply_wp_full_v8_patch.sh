#!/usr/bin/env bash
# Applies Drop-In v8a (wp_full_v8_patch) to a Frama-C 35.0~~dev source tree
# additively on top of the 46-core stack (kernel_patch + engine_patch +
# non_eva_patch + v4_patch + v5_patch + hptmap_kernel_patch + v6_patch +
# eva_ext_patch + eva_core_v7_patch).
#
#   apply_wp_full_v8_patch.sh [--only <wp_qed_full|wp_vc_full|wp_region_memval|alias_full>] \
#                             <Frama-C-Verification root> <Frama-C source tree>
#
# Reuses Wp_qed_core_rocq, Wp_vc_core_rocq, and Wp_region_why3_core_rocq
# already compiled and exported via frama-c.verified_non_eva_cores.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [ ! -d "${SRC}/src/verified_non_eva_cores" ]; then
  echo "[wp_full_v8_patch] missing ${SRC}/src/verified_non_eva_cores (apply non_eva_patch first)" >&2
  exit 1
fi

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[wp_full_v8_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[wp_full_v8_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/wp_full_v8_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[wp_full_v8_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in wp_qed_full wp_vc_full wp_region_memval alias_full; do
    apply_one "${sub}"
  done
fi

echo "[wp_full_v8_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
