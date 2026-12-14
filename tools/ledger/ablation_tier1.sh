#!/usr/bin/env bash
# Step 7 Tier 1 (docs/ALIGNMENT_PLAN.md Phase 3), inside one offline container of the Frama-C source
# image: the image's tree is moved to the fork's upstream base (overlay.tar), then steps 0..N
# (steps/stepNN.tar, built by `ablation.py stage`) are unpacked one after the other. Each step: tree
# hash checked against steps.json, dune build @install, Frama-C's ptests on the suites of suites.txt,
# and the result logs (.res.log, .err.log) kept. A line per step goes to /tmp/out/steps.jsonl as soon as
# the step ends.
set -uo pipefail
W=/tmp/work; OUT=/tmp/out; SRC=/home/opam/frama-c
mkdir -p "$OUT"
cd "$SRC"
git rev-parse HEAD > "$OUT/image_commit.txt"; nproc > "$OUT/nproc.txt"
git status --porcelain > "$OUT/image_tree_status.txt"
read -r -a SUITES < <(tr '\n' ' ' < "$W/suites.txt")
now() { date +%s.%N; }
secs() { python3 -c "print(round($2 - $1, 1))"; }
line() { echo "$1" >> "$OUT/steps.jsonl"; }
field() { python3 -c "import json; s = json.load(open('$W/steps.json')); print($1)"; }

run_step() {
  local k=$1 name=$2 expect=$3 t s e brc bsec prc psec
  git add -A > /dev/null 2>&1
  t=$(git write-tree)
  if [ "$t" != "$expect" ]; then
    line "{\"step\": $k, \"name\": \"$name\", \"status\": \"tree-mismatch\", \"tree\": \"$t\", \"expected\": \"$expect\"}"
    return 3
  fi
  s=$(now); dune build @install > "$OUT/build$k.log" 2>&1; brc=$?; e=$(now); bsec=$(secs "$s" "$e")
  if [ "$brc" != 0 ]; then
    line "{\"step\": $k, \"name\": \"$name\", \"status\": \"build-failed\", \"tree\": \"$t\", \"build_rc\": $brc, \"build_seconds\": $bsec}"
    return 4
  fi
  s=$(now); ./dev/test.sh -p "${SUITES[@]}" -- -j "$(nproc)" > "$OUT/ptests$k.log" 2>&1; prc=$?; e=$(now); psec=$(secs "$s" "$e")
  local dirs=()
  for su in "${SUITES[@]}"; do
    for r in "_build/default/$su/result" "_build/default/$su"/result_*; do
      [ -d "$r" ] && dirs+=("$r")
    done
  done
  find "${dirs[@]}" -maxdepth 1 -type f \( -name '*.res.log' -o -name '*.err.log' \) -print0 \
    | tar czf "$OUT/logs$k.tgz" --null -T -
  line "{\"step\": $k, \"name\": \"$name\", \"status\": \"ran\", \"tree\": \"$t\", \"build_seconds\": $bsec, \"ptests_exit\": $prc, \"ptests_seconds\": $psec, \"result_dirs\": ${#dirs[@]}}"
  return 0
}

# Files the build or the tests wrote into the source tree after a step's check (dune `promote` rules,
# such as plugins/wp/share/why3/frama_c_wp/membytes_{be,le}.mlw once non_eva_patch changes their
# generator): kept under /tmp/out/promoted/<k>/, listed in promoted<k>.txt, then set back to the state
# that was checked, so that the next step's tree is checked alone. Dune promotes them again when it builds.
restore_promoted() {
  local k=$1 p
  git status --porcelain --untracked-files=all > "$OUT/promoted$k.txt"
  [ -s "$OUT/promoted$k.txt" ] || { rm -f "$OUT/promoted$k.txt"; return 0; }
  while IFS= read -r p; do
    p=${p:3}
    mkdir -p "$OUT/promoted/$k/$(dirname "$p")"
    cp -p "$p" "$OUT/promoted/$k/$p" 2> /dev/null || true
  done < "$OUT/promoted$k.txt"
  git checkout -q -- . && git clean -q -f -- . > /dev/null
}

tar xf "$W/overlay.tar" -C "$SRC"
run_step 0 "$(field "s['base_name']")" "$(field "s['base_tree']")" || { echo stopped-at-0 > "$OUT/status.txt"; exit 0; }
n=$(field "len(s['steps'])")
for k in $(seq 1 "$n"); do
  restore_promoted "$((k - 1))"
  tar xf "$W/steps/step$(printf %02d "$k").tar" -C "$SRC"
  run_step "$k" "$(field "s['steps'][$k - 1]['name']")" "$(field "s['steps'][$k - 1]['tree']")"
  if [ "$?" = 3 ]; then echo "stopped-at-$k" > "$OUT/status.txt"; exit 0; fi
done
restore_promoted "$n"
echo done > "$OUT/status.txt"
