#!/usr/bin/env bash
# Establishes the ground truth of the benchmark corpus. Runs inside the
# framac-analysis image (Frama-C, gcc, clang, python3, ocamlfind).
#
# For every program of corpus/manifest.json:
#   1. builds it with gcc and clang at -O0 and -O2
#      (-std=c99 -Wall -Wextra -Werror), runs all four binaries and requires
#      exit status 0, an empty stderr and byte-identical stdout made only of
#      the manifest's ORACLE lines;
#   2. builds a clang ASan+UBSan binary and requires a clean run with the
#      same stdout;
#   3. runs frama-c -eva -eva-domains cvalue with the manifest's eva_args and
#      requires no Frama-C error, every function analysed, every statement
#      reached (whole program and main), no Invalid assertion, and every
#      ORACLE value contained in Eva's final value of the global in main.
# Writes ground_truth.json next to this script and exits non-zero on any
# failure.
#
# Usage: bash verify_corpus.sh [ID...]
#   With ids, only those programs are verified and the record is written to
#   the work directory instead of ground_truth.json.

set -u

HERE=$(cd "$(dirname "$0")" && pwd)
CORPUS="$HERE/corpus"
MANIFEST="$CORPUS/manifest.json"
WORK=$(mktemp -d /tmp/dropin-bench.XXXXXX)
CHECK=(python3 "$HERE/tools/corpus_check.py")
CFLAGS=(-std=c99 -Wall -Wextra -Werror -I"$CORPUS")
SANFLAGS=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all)
RUN_TIMEOUT=30
EVA_TIMEOUT=300

export ASAN_OPTIONS=detect_leaks=1:abort_on_error=0:exitcode=86
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1:exitcode=87

now() { date +%s.%N; }
elapsed() { python3 -c "import sys; print(f'{float(sys.argv[2]) - float(sys.argv[1]):.2f}')" "$1" "$2"; }

T_START=$(now)
echo "work directory: $WORK"

if grep -l $'\r' "$CORPUS"/*.c "$CORPUS"/*.h "$MANIFEST" "$HERE"/tools/* 2>/dev/null; then
  echo "FATAL: CRLF line endings in the files above" >&2
  exit 2
fi

# Coverage reporter loaded into Frama-C.
mkdir -p "$WORK/cov"
cp "$HERE/tools/eva_coverage.ml" "$WORK/cov/"
if ! (cd "$WORK/cov" && ocamlfind ocamlopt -shared \
        -package frama-c.kernel,frama-c-eva.core \
        -o eva_coverage.cmxs eva_coverage.ml) > "$WORK/cov/build.log" 2>&1; then
  echo "FATAL: cannot build the Eva coverage module" >&2
  cat "$WORK/cov/build.log" >&2
  exit 2
fi
COVMOD="$WORK/cov/eva_coverage.cmxs"

if [ $# -gt 0 ]; then
  IDS=("$@")
  OUT="$WORK/ground_truth.json"
  PARTIAL=partial
else
  mapfile -t IDS < <("${CHECK[@]}" ids "$MANIFEST")
  OUT="$HERE/ground_truth.json"
  PARTIAL=full
fi

FAILED=()

# run_bin BIN OUTPREFIX: runs a binary, leaves OUTPREFIX.{out,err,rc}.
run_bin() {
  timeout "$RUN_TIMEOUT" "$1" > "$2.out" 2> "$2.err"
  echo $? > "$2.rc"
}

for id in "${IDS[@]}"; do
  echo "=== $id"
  R="$WORK/results/$id"
  mkdir -p "$R"
  file=$("${CHECK[@]}" field "$MANIFEST" "$id" file)
  src="$CORPUS/$file"
  nfail=()

  ref=""
  agree=true
  for cc in gcc clang; do
    for opt in O0 O2; do
      exe="$R/$cc-$opt"
      if ! "$cc" "${CFLAGS[@]}" "-$opt" -o "$exe" "$src" > "$exe.build" 2>&1; then
        nfail+=("$cc -$opt build failed")
        agree=false
        cat "$exe.build" >&2
        continue
      fi
      run_bin "$exe" "$exe"
      if [ "$(cat "$exe.rc")" != 0 ] || [ -s "$exe.err" ]; then
        nfail+=("$cc -$opt run: exit $(cat "$exe.rc"), stderr $(wc -c < "$exe.err") bytes")
        agree=false
        head -5 "$exe.err" >&2
      fi
      if [ -z "$ref" ]; then
        ref="$exe.out"
      elif ! cmp -s "$ref" "$exe.out"; then
        nfail+=("$cc -$opt stdout differs from gcc -O0")
        agree=false
      fi
    done
  done

  san=true
  sexe="$R/clang-san"
  if ! clang "${CFLAGS[@]}" "${SANFLAGS[@]}" -o "$sexe" "$src" > "$sexe.build" 2>&1; then
    nfail+=("sanitizer build failed")
    san=false
    cat "$sexe.build" >&2
  else
    run_bin "$sexe" "$sexe"
    if [ "$(cat "$sexe.rc")" != 0 ] || [ -s "$sexe.err" ]; then
      nfail+=("sanitizer run: exit $(cat "$sexe.rc")")
      san=false
      head -20 "$sexe.err" >&2
    elif [ -n "$ref" ] && ! cmp -s "$ref" "$sexe.out"; then
      nfail+=("sanitizer stdout differs")
      san=false
    fi
  fi

  oracle_ok=false
  if [ -n "$ref" ] && "${CHECK[@]}" oracle "$MANIFEST" "$id" "$ref" > "$R/oracles.txt"; then
    oracle_ok=true
  else
    nfail+=("ORACLE lines do not match the manifest")
    agree=false
    : > "$R/oracles.txt"
  fi

  {
    printf '{\n  "four_way_agreement": %s,\n  "sanitizer_clean": %s,\n' "$agree" "$san"
    printf '  "oracle_lines": ['
    sep=""
    while read -r name value; do
      printf '%s"ORACLE %s %s"' "$sep" "$name" "$value"
      sep=", "
    done < "$R/oracles.txt"
    printf '],\n  "native_failures": ['
    sep=""
    for f in "${nfail[@]+"${nfail[@]}"}"; do
      printf '%s"%s"' "$sep" "$f"
      sep=", "
    done
    printf ']\n}\n'
  } > "$R/native.json"
  for f in "${nfail[@]+"${nfail[@]}"}"; do echo "$id: $f" >&2; done

  mapfile -t EVA_ARGS < <("${CHECK[@]}" field "$MANIFEST" "$id" eva_args)
  t0=$(now)
  ( cd "$CORPUS" && timeout "$EVA_TIMEOUT" frama-c -eva -eva-domains cvalue \
      "${EVA_ARGS[@]}" -load-module "$COVMOD" "$file" ) > "$R/eva.log" 2>&1
  erc=$?
  t1=$(now)
  secs=$(elapsed "$t0" "$t1")
  if "${CHECK[@]}" eva "$MANIFEST" "$id" "$R/eva.log" "$R/oracles.txt" \
       "$erc" "$secs" "$R/eva.json" && [ ${#nfail[@]} -eq 0 ] && $oracle_ok; then
    echo "$id: OK (eva ${secs}s)"
  else
    echo "$id: FAILED (eva ${secs}s)"
    FAILED+=("$id")
  fi
done

"${CHECK[@]}" assemble "$MANIFEST" "$WORK/results" "$OUT" "$PARTIAL" "${IDS[@]}"
arc=$?
T_END=$(now)
echo "ground truth: $OUT"
echo "total time: $(elapsed "$T_START" "$T_END")s"
if [ ${#FAILED[@]} -gt 0 ] || [ $arc -ne 0 ]; then
  echo "FAILED: ${FAILED[*]-}" >&2
  exit 1
fi
echo "all ${#IDS[@]} programs verified"
exit 0
