#!/usr/bin/env bash
# One E-ACSL test of the ptests suites, run directly on a built tree, with the options of its
# ptests configuration. Prints one line: wall and user+system seconds and the maximum resident set
# size of the frama-c process (GNU time), the OCaml GC counters at exit (OCAMLRUNPARAM=v=0x400),
# and the md5 of its two outputs, so runs on two trees can be checked for identical results.
#
#   single_test_ab.sh TREE LABEL {printf|quantif|fibo|functions|contrived}
set -uo pipefail
SRC=$1; label=$2; which=$3
cd "$SRC" || exit 2
dune build -j 4 plugins/e-acsl/tests/E_ACSL_test.cmxs > "/tmp/cmxs_$label.log" 2>&1 || { echo cmxs-build-failed; exit 1; }
case $which in
  printf) sub=format; file=printf.c; extra="-no-variadic-translation -e-acsl-validate-format-strings"; tail_opt="-eva-precision=1";;
  quantif) sub=constructs; file=quantif.i; extra=""; tail_opt="-eva-min-loop-unroll=15";;
  fibo) sub=inductive; file=fibo.c; extra=""; tail_opt="-eva-unroll-recursive-calls 9";;
  functions) sub=constructs; file=functions.c; extra=""; tail_opt="";;
  contrived) sub=inductive; file=contrived.c; extra=""; tail_opt="";;
  *) echo "unknown test $which"; exit 2;;
esac
D=/tmp/ab_${label}_$which; rm -rf "$D"; mkdir -p "$D/result"
cp -r "plugins/e-acsl/tests/$sub/." "$D/"
cp _build/default/plugins/e-acsl/tests/E_ACSL_test.cmxs "$D/E_ACSL_test.cmxs"
cd "$D/result" || exit 2
cp "../$file" .
cp -r "$SRC/plugins/e-acsl/tests/utils" .
common="-check -no-autoload-plugins -load-plugin=e-acsl,eva,scope,inout,rtegen -load-module=../E_ACSL_test.cmxs $file $extra -machdep gcc_x86_64 -keep-unused-functions none -verbose 0 -no-unicode -constfold -e-acsl -e-acsl-verbose 1 -e-acsl-debug 1 -e-acsl-interlang -e-acsl-msg-key analysis:inductive"
args="$common -then-last -eva -eva-no-alloc-returns-null -eva-no-results -eva-warn-key libc:unsupported-spec=inactive,loop-unroll:auto=inactive,assigns:missing=warning -print -ocode ./gen.c $tail_opt"
# shellcheck disable=SC2086
OCAMLRUNPARAM=v=0x400 timeout 1500 dune exec --root "$SRC" --no-build -- \
  /usr/bin/time -f "%e %U %S %M" -o ../time.txt frama-c $args > res.log 2> err.log
rc=$?
read -r wall usr sys rss < ../time.txt
gc=$(grep -E "^(minor_words|major_words|major_collections|top_heap_words):" err.log | tail -4 | awk '{printf "%s=%s ", $1, $2}')
md5=$(md5sum res.log gen.c 2> /dev/null | awk '{print substr($1,1,8)}' | tr '\n' ' ')
echo "AB $label $which rc=$rc wall=$wall cpu=$(python3 -c "print(round($usr+$sys,2))") maxrss_kb=$rss ${gc}md5=$md5"
