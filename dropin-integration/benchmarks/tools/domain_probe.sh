#!/usr/bin/env bash
# Measures, for every corpus program, what each additional native Eva domain
# changes relative to -eva-domains cvalue: the number of alarms and the
# number of valid ACSL assertions. Prints one Markdown table row per program
# ("alarms/valid assertions" per configuration). Informational only: the
# ground truth is established by verify_corpus.sh.
#
# Usage (inside the framac-analysis image): bash tools/domain_probe.sh [ID...]

set -u
HERE=$(cd "$(dirname "$0")/.." && pwd)
CHECK=(python3 "$HERE/tools/corpus_check.py")
MANIFEST="$HERE/corpus/manifest.json"
CONFIGS=(cvalue cvalue,sign cvalue,equality cvalue,symbolic-locations cvalue,taint)

ids=("$@")
if [ ${#ids[@]} -eq 0 ]; then
  mapfile -t ids < <("${CHECK[@]}" ids "$MANIFEST")
fi

printf '| program |'
for d in "${CONFIGS[@]}"; do printf ' %s |' "$d"; done
printf '\n|---|'
for d in "${CONFIGS[@]}"; do printf -- '---|'; done
printf '\n'

cd "$HERE/corpus" || exit 1
for id in "${ids[@]}"; do
  file=$("${CHECK[@]}" field "$MANIFEST" "$id" file)
  mapfile -t A < <("${CHECK[@]}" field "$MANIFEST" "$id" eva_args)
  printf '| %s |' "$id"
  for d in "${CONFIGS[@]}"; do
    out=$(timeout 300 frama-c -eva -eva-domains "$d" "${A[@]}" "$file" 2>&1)
    alarms=$(echo "$out" | grep -oE '^  [0-9]+ alarms? generated' | grep -oE '[0-9]+')
    if [ -z "$alarms" ] && echo "$out" | grep -q 'No alarms\|0 alarms'; then alarms=0; fi
    valid=$(echo "$out" | grep -E '^    Assertions' | grep -oE '[0-9]+ valid' | grep -oE '[0-9]+')
    printf ' %s/%s |' "${alarms:-0}" "${valid:-0}"
  done
  printf '\n'
done
