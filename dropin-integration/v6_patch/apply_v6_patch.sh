#!/usr/bin/env bash
# Applies the Unified Drop-In v6 verified subsystem patch layer
# (KernelStdlibAux_core, Stage 48) to a Frama-C 35.0~~dev source tree on top
# of kernel_patch + engine_patch + non_eva_patch + v4_patch + v5_patch
# (zero file overlap among the 4 v6 domain sub-patches, and clean sequential
# composition on src/lib/dune).
#
#   apply_v6_patch.sh [--only <variadic|analysis|printing|libc|lib_reexport>] \
#                     <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_v6_cores/ with kernel_stdlib_aux_core_rocq.ml{,i}
#    copied read-only from kernel-stdlib-aux-verified/rocq/extracted/, shared
#    zarith_shim.ml, and verified_v6_cores.dune (public library
#    frama-c.verified_v6_cores).
# 2. Applies patches/lib_reexport.patch (re-exporting frama-c.verified_v6_cores
#    from frama-c.fclib alongside earlier verified core libraries) and the
#    requested v6 sub-patches in patches/{variadic,analysis,printing,libc}.patch.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_v6_cores"

mkdir -p "${DST}"
cp "${ROOT}/kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq.ml" \
   "${ROOT}/kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_v6_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[v6_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[v6_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/v6_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[v6_patch] applied patches/${name}.patch"
}

apply_lib_reexport() {
  local dune_file="${SRC}/src/lib/dune"
  if grep -q 'frama-c\.verified_v6_cores' "${dune_file}"; then
    echo "[v6_patch] frama-c.verified_v6_cores already present in src/lib/dune"
    return 0
  fi
  local patch_file="${HERE}/patches/lib_reexport.patch"
  local tmp_patch="/tmp/v6_lib_reexport.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  if git -C "${SRC}" apply --check "${tmp_patch}" 2>/dev/null; then
    git -C "${SRC}" apply "${tmp_patch}"
    rm -f "${tmp_patch}"
    echo "[v6_patch] applied patches/lib_reexport.patch"
    return 0
  fi
  rm -f "${tmp_patch}"
  # Order-independent composed fallback (e.g. when hptmap_kernel_patch was
  # applied to src/lib/dune before v6_patch).
  python3 - "${dune_file}" <<'PY'
import re
import sys
from pathlib import Path

p = Path(sys.argv[1])
txt = p.read_text(encoding="utf-8")
if "frama-c.verified_v6_cores" in txt:
    sys.exit(0)
# Prefer inserting immediately after the last existing verified core re_export form
# (handles both inline single-line and multi-line (libraries ...) stanzas).
matches = list(re.finditer(r"\(re_export frama-c\.verified_[^\n)]+\)", txt))
if matches:
    pos = matches[-1].end()
    new_txt = txt[:pos] + " (re_export frama-c.verified_v6_cores)" + txt[pos:]
else:
    # Balanced-paren fallback: insert before the closing ')' of (libraries ...).
    m2 = re.search(r"\(libraries\b", txt)
    if not m2:
        sys.stderr.write("[v6_patch] cannot locate (libraries ...) stanza in src/lib/dune\n")
        sys.exit(1)
    depth = 0
    close_idx = -1
    for i in range(m2.start(), len(txt)):
        ch = txt[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                close_idx = i
                break
    if close_idx < 0:
        sys.stderr.write("[v6_patch] unbalanced (libraries ...) stanza in src/lib/dune\n")
        sys.exit(1)
    new_txt = txt[:close_idx] + " (re_export frama-c.verified_v6_cores)" + txt[close_idx:]
p.write_text(new_txt, encoding="utf-8", newline="\n")
PY
  echo "[v6_patch] composed frama-c.verified_v6_cores into src/lib/dune (order-independent fallback)"
}

apply_lib_reexport
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "lib_reexport" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in variadic analysis printing libc; do
    apply_one "${sub}"
  done
fi

echo "[v6_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
