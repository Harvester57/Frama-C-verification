#!/usr/bin/env bash
# Step 7 Tier 2 (docs/ALIGNMENT_PLAN.md Phase 3), inside one offline container of the Frama-C source
# image. The image's tree is moved to the fork's upstream base (overlay.tar) and the Tier 1 steps are
# unpacked in order (steps/stepNN.tar), which gives the last step's tree (checked by hash), committed in
# the container's clone. Variant 0 is that tree (the control); variant v unpacks variants/vNN.tar (one
# issue's hunks reverted, by `ablation_tier2.py stage`). Each variant: tree hash checked, dune build
# @install, ptests on its suites, result logs kept; then the clone is reset to the committed tree.
# Archives are unpacked with --touch and the installed plug-ins listed per variant, as in
# ablation_tier1.sh (variant archives written in the same second carry the same time).
set -uo pipefail
W=/tmp/work; OUT=/tmp/out; SRC=/home/opam/frama-c
mkdir -p "$OUT"
cd "$SRC"
git rev-parse HEAD > "$OUT/image_commit.txt"; nproc > "$OUT/nproc.txt"
now() { date +%s.%N; }
secs() { python3 -c "print(round($2 - $1, 1))"; }
line() { echo "$1" >> "$OUT/variants.jsonl"; }
field() { python3 -c "import json; s = json.load(open('$W/tier2.json')); print($1)"; }

run_variant() {
  local v=$1 expect=$2 t s e brc bsec prc psec
  local -a suites
  read -r -a suites <<< "$3"
  git add -A > /dev/null 2>&1
  t=$(git write-tree)
  if [ "$t" != "$expect" ]; then
    line "{\"variant\": $v, \"status\": \"tree-mismatch\", \"tree\": \"$t\", \"expected\": \"$expect\"}"
    return 3
  fi
  s=$(now); dune build @install > "$OUT/build_v$v.log" 2>&1; brc=$?; e=$(now); bsec=$(secs "$s" "$e")
  if [ "$brc" != 0 ]; then
    line "{\"variant\": $v, \"status\": \"build-failed\", \"tree\": \"$t\", \"build_rc\": $brc, \"build_seconds\": $bsec}"
    return 4
  fi
  ls _build/install/default/lib/frama-c/plugins > "$OUT/plugins_v$v.txt" 2> /dev/null
  s=$(now); ./dev/test.sh -p "${suites[@]}" -- -j "$(nproc)" > "$OUT/ptests_v$v.log" 2>&1; prc=$?; e=$(now); psec=$(secs "$s" "$e")
  local dirs=()
  for su in "${suites[@]}"; do
    for r in "_build/default/$su/result" "_build/default/$su"/result_*; do
      [ -d "$r" ] && dirs+=("$r")
    done
  done
  generated "$v" "${suites[@]}"
  { find "${dirs[@]}" -maxdepth 1 -type f \( -name '*.res.log' -o -name '*.err.log' \) -print0; cat "$OUT/generated_v$v.lst"; } \
    | tar czf "$OUT/logs_v$(printf %02d "$v").tgz" --null -T -
  line "{\"variant\": $v, \"status\": \"ran\", \"tree\": \"$t\", \"build_seconds\": $bsec, \"ptests_exit\": $prc, \"ptests_seconds\": $psec, \"result_dirs\": ${#dirs[@]}}"
  return 0
}

# Generated outputs, as in ablation_tier1.sh: the result file of each oracle that is not a log's.
generated() {
  local v=$1 su od rd f b
  shift
  : > "$OUT/generated_v$v.lst"; : > "$OUT/absent_v$v.txt"
  for su in "$@"; do
    for od in "$su"/oracle "$su"/oracle_*; do
      [ -d "$od" ] || continue
      rd="_build/default/$su/result${od##*/oracle}"
      for f in "$od"/*; do
        [ -f "$f" ] || continue
        b=${f##*/}
        case "$b" in *.res.oracle|*.err.oracle|*.res.log|*.err.log) continue ;; esac
        if [ -f "$rd/$b" ]; then printf '%s\0' "$rd/$b" >> "$OUT/generated_v$v.lst"; else echo "$rd/$b" >> "$OUT/absent_v$v.txt"; fi
      done
    done
  done
}

tar xmf "$W/overlay.tar" -C "$SRC"
for f in "$W"/steps/step*.tar; do tar xmf "$f" -C "$SRC"; done
git add -A > /dev/null 2>&1
if [ "$(git write-tree)" != "$(field "s['final_tree']")" ]; then echo final-tree-mismatch > "$OUT/status.txt"; exit 0; fi
git -c user.name=ablation -c user.email=ablation@invalid commit -q --no-verify -m "last Tier 1 step"
run_variant 0 "$(field "s['final_tree']")" "$(field "' '.join(s['control_suites'])")"
[ "$?" = 3 ] && { echo stopped-at-control > "$OUT/status.txt"; exit 0; }
n=$(field "len(s['variants'])")
for i in $(seq 1 "$n"); do
  git reset -q --hard && git clean -q -f -- . > /dev/null
  tar xmf "$W/variants/v$(printf %02d "$i").tar" -C "$SRC"
  run_variant "$i" "$(field "s['variants'][$i - 1]['tree']")" "$(field "' '.join(s['variants'][$i - 1]['suites'])")"
done
git reset -q --hard
echo done > "$OUT/status.txt"
