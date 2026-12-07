#!/usr/bin/env bash
# Runs Frama-C's own Eva regression suites in the source tree of
# framac-dropin-src:local and archives every produced result file, so that the
# native and the verified-kernel runs can be compared test by test.
#
#   ptests_run.sh <label> [suite dir]...
#
# Writes /tmp/<label>-ptests.log (dune output) and /tmp/<label>-results.tgz
# (the result/ directories of every suite under _build/default).
set -uo pipefail

LABEL="${1:?label}"; shift
SUITES=("$@")
if [ "${#SUITES[@]}" -eq 0 ]; then
  SUITES=(plugins/eva/tests/value plugins/eva/tests/float plugins/eva/tests/builtins)
fi
JOBS="${PTESTS_JOBS:-$(nproc)}"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
cd "${SRC}"

start=$(date +%s.%N)
./dev/test.sh -p "${SUITES[@]}" -- -j "${JOBS}" > "/tmp/${LABEL}-ptests.log" 2>&1
status=$?
end=$(date +%s.%N)
echo "{\"label\": \"${LABEL}\", \"exit\": ${status}, \"seconds\": $(python3 -c "print(round(${end} - ${start}, 3))")}" \
  > "/tmp/${LABEL}-ptests.json"

dirs=()
for s in "${SUITES[@]}"; do
  for r in "_build/default/${s}/result" "_build/default/${s}"/result_*; do
    [ -d "${r}" ] && dirs+=("${r}")
  done
done
tar czf "/tmp/${LABEL}-results.tgz" "${dirs[@]}" 2> /dev/null || true
echo "[ptests] ${LABEL}: exit ${status}, ${#dirs[@]} result directories archived"
