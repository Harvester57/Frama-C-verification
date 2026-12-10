#!/usr/bin/env bash
# Applies the Kernel-Wide Hptmap_core Drop-In patch layer to a Frama-C
# 35.0~~dev source tree, either standalone on vanilla Frama-C or layered
# cleanly on top of Unified Drop-In v5 (kernel_patch + engine_patch +
# non_eva_patch + v4_patch + v5_patch).
#
#   apply_hptmap_kernel_patch.sh <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/lib/utils/verified_hptmap_kernel/ with byte-identical read-only
#    copies of hptmap_core_rocq.ml{,i} and zarith_shim.ml from hptmap-verified/
#    plus verified_hptmap_kernel.dune (public library frama-c.verified_hptmap_kernel).
# 2. Wires frama-c.verified_hptmap_kernel into src/lib/dune (clean unified diff
#    lib_dune_vanilla.patch on vanilla Frama-C, lib_dune_v5.patch on Unified v5,
#    or safe insertion before frama-c.fc_internal_z on composed stacks).
# 3. Applies patches/hptmap_kernel.patch (src/lib/utils/hptmap.ml and
#    src/lib/utils/hptset.ml).
set -euo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/lib/utils/verified_hptmap_kernel"

mkdir -p "${DST}"
cp "${ROOT}/hptmap-verified/rocq/extracted/hptmap_core_rocq.ml" \
   "${ROOT}/hptmap-verified/rocq/extracted/hptmap_core_rocq.mli" \
   "${ROOT}/hptmap-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_hptmap_kernel.dune" > "${DST}/dune"

apply_patch() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  local tmp_patch="/tmp/hptmap_kern_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[hptmap_kernel_patch] applied patches/${name}.patch"
}

# Wire frama-c.verified_hptmap_kernel into src/lib/dune
if grep -q "frama-c.verified_hptmap_kernel" "${SRC}/src/lib/dune"; then
  echo "[hptmap_kernel_patch] src/lib/dune already references frama-c.verified_hptmap_kernel"
else
  tmp_v5="/tmp/hptmap_kern_lib_v5.patch"
  tmp_van="/tmp/hptmap_kern_lib_van.patch"
  tr -d '\r' < "${HERE}/patches/lib_dune_v5.patch" > "${tmp_v5}"
  tr -d '\r' < "${HERE}/patches/lib_dune_vanilla.patch" > "${tmp_van}"
  if git -C "${SRC}" apply --check "${tmp_v5}" 2>/dev/null; then
    git -C "${SRC}" apply "${tmp_v5}"
    echo "[hptmap_kernel_patch] applied patches/lib_dune_v5.patch"
  elif git -C "${SRC}" apply --check "${tmp_van}" 2>/dev/null; then
    git -C "${SRC}" apply "${tmp_van}"
    echo "[hptmap_kernel_patch] applied patches/lib_dune_vanilla.patch"
  else
    python3 -c '
import sys
p = sys.argv[1]
txt = open(p, "r", encoding="utf-8").read()
needle = "frama-c.fc_internal_z)"
assert needle in txt, "unexpected src/lib/dune libraries stanza"
txt = txt.replace(needle, "frama-c.verified_hptmap_kernel " + needle, 1)
open(p, "w", encoding="utf-8", newline="\n").write(txt)
' "${SRC}/src/lib/dune"
    echo "[hptmap_kernel_patch] wired frama-c.verified_hptmap_kernel into composed src/lib/dune"
  fi
  rm -f "${tmp_v5}" "${tmp_van}"
fi

apply_patch "hptmap_kernel"

echo "[hptmap_kernel_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
