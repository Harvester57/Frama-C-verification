#!/usr/bin/env bash
# Applies Layer v9b (eva_gap_v9_patch: Stage 50 EvaGap_core -> 10 live defects
# #430--#439 + 24 Section 3B structural glue upgrades) to a Frama-C 35.0~~dev
# source tree additively on top of the 11-layer 46-core stack (kernel_patch +
# engine_patch + non_eva_patch + v4_patch + v5_patch + hptmap_kernel_patch +
# v6_patch + eva_ext_patch + eva_core_v7_patch + wp_full_v8_patch +
# cil_acsl_full_v8_patch).
#
#   apply_eva_gap_v9_patch.sh [--only <lib_reexport|rational_numerors|abstract_interp|eva_domains_engine|mthread_v9|glue_builtins_part|glue_traces_logic>] \
#                             <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_eva_gap_cores/ with eva_gap_core_rocq.ml{,i} copied
#    read-only from eva-gap-verified/rocq/extracted/, shared zarith_shim.ml
#    copied read-only from fval-verified/rocq/, and verified_eva_gap_cores.dune
#    (public library frama-c.verified_eva_gap_cores, (libraries zarith)).
# 2. Composes (re_export frama-c.verified_eva_gap_cores) into src/lib/dune
#    (order-independently over v6_patch / wp_gap_v9_patch) and applies the
#    disjoint sub-patches under src/lib/arithmetic/,
#    src/kernel/services/abstract_interp/, plugins/eva/share/eva/, and
#    plugins/eva/src/.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_eva_gap_cores"

mkdir -p "${DST}"
cp "${ROOT}/eva-gap-verified/rocq/extracted/eva_gap_core_rocq.ml" \
   "${ROOT}/eva-gap-verified/rocq/extracted/eva_gap_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_eva_gap_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[eva_gap_v9_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[eva_gap_v9_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/eva_gap_v9_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[eva_gap_v9_patch] applied patches/${name}.patch"
}

apply_lib_reexport() {
  local dune_file="${SRC}/src/lib/dune"
  if grep -q 'frama-c\.verified_eva_gap_cores' "${dune_file}"; then
    echo "[eva_gap_v9_patch] frama-c.verified_eva_gap_cores already present in src/lib/dune"
    return 0
  fi
  local patch_file="${HERE}/patches/lib_reexport.patch"
  local tmp_patch="/tmp/eva_gap_v9_lib_reexport.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  if git -C "${SRC}" apply --check "${tmp_patch}" 2>/dev/null; then
    git -C "${SRC}" apply "${tmp_patch}"
    rm -f "${tmp_patch}"
    echo "[eva_gap_v9_patch] applied patches/lib_reexport.patch"
    return 0
  fi
  rm -f "${tmp_patch}"
  # Order-independent composed fallback (e.g. when wp_gap_v9_patch was applied
  # to src/lib/dune before eva_gap_v9_patch).
  python3 - "${dune_file}" <<'PY'
import re
import sys
from pathlib import Path

p = Path(sys.argv[1])
txt = p.read_text(encoding="utf-8")
if "frama-c.verified_eva_gap_cores" in txt:
    sys.exit(0)
matches = list(re.finditer(r"\(re_export frama-c\.verified_[^\n)]+\)", txt))
if matches:
    pos = matches[-1].end()
    new_txt = txt[:pos] + " (re_export frama-c.verified_eva_gap_cores)" + txt[pos:]
else:
    m2 = re.search(r"\(libraries\b", txt)
    if not m2:
        sys.stderr.write("[eva_gap_v9_patch] cannot locate (libraries ...) stanza in src/lib/dune\n")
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
        sys.stderr.write("[eva_gap_v9_patch] unbalanced (libraries ...) stanza in src/lib/dune\n")
        sys.exit(1)
    new_txt = txt[:close_idx] + " (re_export frama-c.verified_eva_gap_cores)" + txt[close_idx:]
p.write_text(new_txt, encoding="utf-8", newline="\n")
PY
  echo "[eva_gap_v9_patch] composed frama-c.verified_eva_gap_cores into src/lib/dune (order-independent fallback)"
}

apply_lib_reexport
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "lib_reexport" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in rational_numerors abstract_interp eva_domains_engine mthread_v9 glue_builtins_part glue_traces_logic; do
    apply_one "${sub}"
  done
fi

echo "[eva_gap_v9_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
