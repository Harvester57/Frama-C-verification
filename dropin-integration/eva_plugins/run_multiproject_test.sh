#!/usr/bin/env bash
# Offline multi-project, Project.copy, Project.clear, and Project.save/load
# regression test runner for all 8 verified Eva domain plugins and Dropin_bridge.
#
# Usage (inside framac-dropin-src:local with --network=none):
#   run_multiproject_test.sh <repo root> <built plugins dir>
set -euo pipefail

ROOT="$(cd "${1:?repo root}" && pwd)"
OUT="$(cd "${2:?plugins dir}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK="$(mktemp -d /tmp/mp-test.XXXXXX)"
trap 'rm -rf "${WORK}"' EXIT

PKGS="frama-c.kernel,frama-c-eva.core,zarith"
WARN="+a-4-9-40-41-42-44-45-70"

# Compile test_dropin_bridge.cmxs and test_multiproject.cmxs against dropin_common
cp "${HERE}/common/dropin_glue.ml" "${HERE}/common/dropin_bridge.ml" \
   "${HERE}/test_dropin_bridge.ml" "${HERE}/test_multiproject.ml" "${WORK}/"
cd "${WORK}"
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c dropin_glue.ml
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c dropin_bridge.ml
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c test_dropin_bridge.ml
ocamlfind ocamlopt -shared -o "${WORK}/test_dropin_bridge.cmxs" test_dropin_bridge.cmx
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c test_multiproject.ml
ocamlfind ocamlopt -shared -o "${WORK}/test_multiproject.cmxs" test_multiproject.cmx

ALL_PLUGINS="${OUT}/dropin_common.cmxs,${OUT}/verified_sign.cmxs,${OUT}/verified_equality.cmxs,${OUT}/verified_taint.cmxs,${OUT}/verified_symbolic_locs.cmxs,${OUT}/verified_octagon.cmxs,${OUT}/verified_gauges.cmxs,${OUT}/verified_bitwise.cmxs,${OUT}/verified_multidim.cmxs"
ALL_DOMAINS="verified-sign,verified-equality,verified-taint,verified-symbolic-locs,verified-octagon,verified-gauges,verified-bitwise,verified-multidim"

# 1. Run Dropin_bridge boundary + multi-project/copy/clear/save/load unit tests
echo "=== [1/3] Running test_dropin_bridge ==="
frama-c -load-module "${OUT}/dropin_common.cmxs,${WORK}/test_dropin_bridge.cmxs"

# 2. Generate two completely distinct C programs exercising all 8 verified domains
cat > "${WORK}/proj_a.c" <<'EOF'
struct S_A {
  int a_fld;
  short a_short;
};

volatile int pa_vol;
int pa_g;
int pa_arr[8];
struct S_A pa_s;
int pa_diff;
int pa_res_arr;
unsigned int pa_masked;

int main(void) {
  int pa_x = pa_vol;
  if (pa_x < 0 || pa_x > 1000) pa_x = 10;
  int pa_y = pa_x;
  /*@ taint ns_a: pa_g; */
  pa_g = pa_x + 1;
  /*@ taint ns_a: pa_g; */
  pa_diff = pa_x - pa_y;
  for (int i = 0; i < 8; i++) {
    pa_arr[i] = i * 2;
  }
  int *pa_p = &pa_arr[2];
  pa_res_arr = *pa_p;
  pa_s.a_fld = 42;
  pa_s.a_short = 7;
  pa_masked = ((unsigned int)pa_x) & 0xFFu;
  return pa_s.a_fld + pa_diff + pa_res_arr;
}
EOF

cat > "${WORK}/proj_b.c" <<'EOF'
struct S_B {
  double b_dbl;
  long b_long;
  int b_arr[4];
};

volatile int pb_vol;
int pb_g;
struct S_B pb_s;
int pb_diff;
int pb_res_arr;
unsigned int pb_masked;

int main(void) {
  int pb_u = pb_vol;
  if (pb_u < -100 || pb_u > 100) pb_u = 10;
  int pb_w = pb_u;
  /*@ taint ns_b: pb_g; */
  pb_g = pb_u - 5;
  /*@ taint ns_b: pb_g; */
  pb_diff = pb_u - pb_w;
  for (int j = 0; j < 4; j++) {
    pb_s.b_arr[j] = j + 10;
  }
  int *pb_p = &pb_s.b_arr[3];
  pb_res_arr = *pb_p;
  pb_s.b_dbl = 1.5;
  pb_s.b_long = 99L;
  pb_masked = ((unsigned int)pb_u) & 0xFu;
  return (int)pb_s.b_long + pb_diff + pb_res_arr;
}
EOF

# 3a. Analyze Project A (default) and Project B (-then-on proj_b) in one Frama-C
#     invocation with ALL 8 verified Eva domains active, check isolation/copy/clear,
#     and save both projects to disk.
echo "=== [2/3] Running multi-project (-then-on) + copy + clear + save (all 8 domains) ==="
MP_TEST_MODE=check_and_save MP_SAV_A="${WORK}/mp_proj_a.sav" MP_SAV_B="${WORK}/mp_proj_b.sav" \
  frama-c -load-module "${ALL_PLUGINS},${WORK}/test_multiproject.cmxs" \
    "${WORK}/proj_a.c" -eva -eva-slevel 16 -eva-domains "${ALL_DOMAINS}" -eva-no-show-progress \
    -then-on proj_b \
    "${WORK}/proj_b.c" -eva -eva-slevel 16 -eva-domains "${ALL_DOMAINS}" -eva-no-show-progress

# 3b. Brand-new Frama-C process: load BOTH saved projects with empty Weak.Make
#     hash-consing tables, verify rehash, isolation, Eva.Results, and recompute.
echo "=== [3/3] Running fresh-process Project.load + rehash + recompute (all 8 domains) ==="
MP_TEST_MODE=verify_reloaded MP_SAV_A="${WORK}/mp_proj_a.sav" MP_SAV_B="${WORK}/mp_proj_b.sav" \
  frama-c -load-module "${ALL_PLUGINS},${WORK}/test_multiproject.cmxs"

echo "=== ALL MULTI-PROJECT & SAVE/LOAD REGRESSION CHECKS PASSED ==="
