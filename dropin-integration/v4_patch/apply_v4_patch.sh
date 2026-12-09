#!/usr/bin/env bash
# Applies the Unified Drop-In v4 verified subsystem patch layer to a Frama-C
# 35.0~~dev source tree on top of non_eva_patch (zero file overlap with
# kernel_patch/ and engine_patch/, and 4 pairwise file-disjoint domain
# sub-patches).
#
#   apply_v4_patch.sh [--only <parser|kernelspec|wpbackend|fps|lib_reexport>] \
#                     <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_v4_cores/ with the 4 extracted v4 cores copied
#    read-only from their verified stage directories (parser-verified,
#    kernel-spec-verified, wp-backend-verified, from-pdg-slicing-verified),
#    one shared zarith_shim.ml, and verified_v4_cores.dune (public library
#    frama-c.verified_v4_cores).
# 2. Applies patches/lib_reexport.patch (re-exporting frama-c.verified_v4_cores
#    from frama-c.fclib alongside frama-c.verified_non_eva_cores) and the
#    requested domain sub-patches in patches/{parser,kernelspec,wpbackend,fps}.patch.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_v4_cores"

mkdir -p "${DST}"
cp "${ROOT}/parser-verified/rocq/extracted/parser_core_rocq.ml" \
   "${ROOT}/parser-verified/rocq/extracted/parser_core_rocq.mli" \
   "${ROOT}/kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.ml" \
   "${ROOT}/kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq.mli" \
   "${ROOT}/wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml" \
   "${ROOT}/wp-backend-verified/rocq/extracted/wp_backend_core_rocq.mli" \
   "${ROOT}/from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.ml" \
   "${ROOT}/from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_v4_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[v4_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[v4_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/v4_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[v4_patch] applied patches/${name}.patch"
}

apply_one "lib_reexport"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "lib_reexport" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in parser kernelspec wpbackend fps; do
    apply_one "${sub}"
  done
fi

echo "[v4_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
