#!/bin/bash
# GH #204: count the loads of the volatile `hw` in the assembly of read_hw, for the source and for the
# program `frama-c -constfold -print` wrote (printed.c), with gcc and clang at -O0 and -O2.
for f in 204-volatile-driver.c printed.c; do
  for cc in gcc clang; do
    for o in -O0 -O2; do
      if "$cc" "$o" -w -S "$f" -o x.s; then
        n=$(awk '/^read_hw:/ {p = 1} p && /hw\(%rip\)/ {n++} p && /^[[:space:]]*ret/ {p = 0} END {print n + 0}' x.s)
        echo "$f $cc $o loads=$n"
      else
        echo "$f $cc $o build failed"
      fi
    done
  done
done
