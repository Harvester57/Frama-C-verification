#!/usr/bin/env bash
# ptests of the same suites on two built Frama-C trees, one after the other, each with -j 4 and a
# dune trace. Run offline inside framac-dropin-src:local.
#
#   ptests_ab.sh SUITES_FILE OUT_DIR LABEL_A=TREE_A LABEL_B=TREE_B
#
# SUITES_FILE lists one ptests suite directory per line. Each tree is built with
# `dune build -j 4 @install` first. OUT_DIR receives build_<label>.log, ptests_<label>.log,
# trace_<label>.json and summary.txt (exit code and wall seconds of each run); compare them with
#   python3 compare_traces.py OUT/trace_A.json OUT/trace_B.json --log-a OUT/ptests_A.log ...
set -uo pipefail
SUITES_FILE=$1; OUT=$2; shift 2
mkdir -p "$OUT"
read -r -a SUITES < <(tr '\n' ' ' < "$SUITES_FILE")
for spec in "$@"; do
  label=${spec%%=*}; tree=${spec#*=}
  cd "$tree" || exit 2
  timeout 3000 opam exec -- dune build -j 4 @install > "$OUT/build_$label.log" 2>&1
  echo "$label build rc=$?" >> "$OUT/summary.txt"
  s=$(date +%s.%N)
  timeout 5400 opam exec -- ./dev/test.sh -p "${SUITES[@]}" -- -j 4 --trace-file "$OUT/trace_$label.json" \
    > "$OUT/ptests_$label.log" 2>&1
  rc=$?; e=$(date +%s.%N)
  echo "$label ptests rc=$rc secs=$(python3 -c "print(round($e - $s, 1))")" >> "$OUT/summary.txt"
done
echo done >> "$OUT/summary.txt"
