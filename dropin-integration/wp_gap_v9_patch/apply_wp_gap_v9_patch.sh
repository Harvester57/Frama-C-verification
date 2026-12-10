#!/usr/bin/env bash
# Applies Drop-In v9a (wp_gap_v9_patch) to a Frama-C 35.0~~dev source tree
# additively on top of the 11-layer 46-core stack (kernel_patch + engine_patch +
# non_eva_patch + v4_patch + v5_patch + hptmap_kernel_patch + v6_patch +
# eva_ext_patch + eva_core_v7_patch + wp_full_v8_patch + cil_acsl_full_v8_patch).
#
#   apply_wp_gap_v9_patch.sh [--only <wp_gap_dune|wp_gap_memory|wp_gap_logic|wp_gap_import_driver>] \
#                            <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_wp_gap_cores/ with wp_gap_core_rocq.{ml,mli} copied
#    read-only from wp-gap-verified/rocq/extracted/, shared zarith_shim.ml from
#    fval-verified/rocq/, and verified_wp_gap_cores.dune (public library
#    frama-c.verified_wp_gap_cores).
# 2. Applies patches/wp_gap_dune.patch and the disjoint WP sub-patches under
#    plugins/wp/src/ ONLY (zero overlap with src/lib/dune, src/lib/arithmetic/,
#    src/kernel/, or plugins/eva/).
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_wp_gap_cores"

mkdir -p "${DST}"
cp "${ROOT}/wp-gap-verified/rocq/extracted/wp_gap_core_rocq.ml" \
   "${ROOT}/wp-gap-verified/rocq/extracted/wp_gap_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_wp_gap_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[wp_gap_v9_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[wp_gap_v9_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/wp_gap_v9_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[wp_gap_v9_patch] applied patches/${name}.patch"
}

apply_one "wp_gap_dune"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "wp_gap_dune" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in wp_gap_memory wp_gap_logic wp_gap_import_driver; do
    apply_one "${sub}"
  done
fi

echo "[wp_gap_v9_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
