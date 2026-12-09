#!/usr/bin/env bash
# Applies the Unified Drop-In v5 verified subsystem patch layer to a Frama-C
# 35.0~~dev source tree on top of kernel_patch + engine_patch + non_eva_patch
# + v4_patch (zero file overlap among the 4 v5 plugin/runtime sub-patches, and
# clean sequential composition on src/lib/dune).
#
#   apply_v5_patch.sh [--only <eacsl_ocaml|eacsl_runtime|specialized_aorai_inst_imp|specialized_analysis|lib_reexport>] \
#                     <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_v5_cores/ with the 3 extracted v5 cores copied
#    read-only from their verified stage directories (eacsl-verified,
#    eacsl-ext-verified, specialized-plugins-verified), one shared
#    zarith_shim.ml, and verified_v5_cores.dune (public library
#    frama-c.verified_v5_cores).
# 2. Applies patches/lib_reexport.patch (re-exporting frama-c.verified_v5_cores
#    from frama-c.fclib alongside frama-c.verified_non_eva_cores and
#    frama-c.verified_v4_cores) and the requested v5 sub-patches in
#    patches/{eacsl_ocaml,eacsl_runtime,specialized_aorai_inst_imp,specialized_analysis}.patch.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_v5_cores"

mkdir -p "${DST}"
cp "${ROOT}/eacsl-verified/rocq/extracted/eacsl_core_rocq.ml" \
   "${ROOT}/eacsl-verified/rocq/extracted/eacsl_core_rocq.mli" \
   "${ROOT}/eacsl-ext-verified/rocq/extracted/eacsl_ext_core_rocq.ml" \
   "${ROOT}/eacsl-ext-verified/rocq/extracted/eacsl_ext_core_rocq.mli" \
   "${ROOT}/specialized-plugins-verified/rocq/extracted/specialized_plugins_core_rocq.ml" \
   "${ROOT}/specialized-plugins-verified/rocq/extracted/specialized_plugins_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_v5_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[v5_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[v5_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/v5_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[v5_patch] applied patches/${name}.patch"
}

apply_one "lib_reexport"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "lib_reexport" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in eacsl_ocaml eacsl_runtime specialized_aorai_inst_imp specialized_analysis; do
    apply_one "${sub}"
  done
fi

echo "[v5_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
