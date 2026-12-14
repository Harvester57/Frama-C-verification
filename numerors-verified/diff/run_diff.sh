#!/usr/bin/env bash
# Differential suite for Numerors_core: live Frama-C 34.0~beta Eva Numerors
# behaviour versus real C99 executions, an MPFR oracle and the verified Rocq
# extraction.
#
# Runs inside framac-analysis:latest, offline (--network=none).  Writes
# DIFF_OUT (default diff/diff_report.json); exits 1 when the report is not
# "passed".
#
# Parts:
#   A  Oracle       c99_numerors_oracle.c built 4 ways (gcc/clang x -O0/-O2,
#                   -lmpfr -lm, -ffp-contract=off), outputs byte-identical:
#                   exact rounding errors by error-free transformations and
#                   by MPFR at 256 bits (they must agree), and the C
#                   premises of the negative witnesses.
#   B  Live         live/check_live.py: the reproducers of #130-#139 with
#                   their controls (the master-only #139 must stay sound on
#                   34.0~beta; run_offline.sh live-master checks master).
#   C  Snippets     seeded_snippets.py: seeded straight-line binary64
#                   programs under -eva-domains numerors, every variable
#                   checked against exact rational arithmetic.
#   D  Direct       diff_probe.ml loaded into Frama-C: Rational,
#                   Field_interval.Make and IEEE754.Make with the Numerors
#                   model, on random cases and on the witnesses.
#   E  Extraction   the same cases on extracted/numerors_core_rocq.ml.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${ROOT_DIR}/rocq"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-3000}"
SNIPPETS="${DIFF_SNIPPETS:-40}"

# #139 is a regression of Frama-C master: the live case and the D5 check of the probe expect it there
# and expect it absent on 34.0~beta. Without LIVE_TARGET the target follows the Frama-C that is run.
FRAMAC_VERSION_LINE="$(frama-c -version 2>/dev/null | head -n 1)"
if [ "${LIVE_TARGET:-}" != "beta" ] && [ "${LIVE_TARGET:-}" != "master" ]; then
  case "${FRAMAC_VERSION_LINE}" in
    34.0~beta*) LIVE_TARGET=beta ;;
    *) LIVE_TARGET=master ;;
  esac
fi
export LIVE_TARGET
echo "[diff] Target ${LIVE_TARGET} (Frama-C ${FRAMAC_VERSION_LINE})."

for required in "${SCRIPT_DIR}/c99_numerors_oracle.c" "${SCRIPT_DIR}/diff_probe.ml" \
  "${SCRIPT_DIR}/seeded_snippets.py" "${SCRIPT_DIR}/live/check_live.py" \
  "${ROCQ_DIR}/extracted/numerors_core_rocq.ml" "${ROCQ_DIR}/extracted/numerors_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/numerors_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

# ---------------------------------------------------------------------------
# Part A: C99 + MPFR oracle, 4 builds
# ---------------------------------------------------------------------------
echo "[diff] Part A: C99 + MPFR oracle (gcc/clang x -O0/-O2)..."
ORACLE_C="${SCRIPT_DIR}/c99_numerors_oracle.c"
oracle_rc=0
for cc in gcc clang; do
  for opt in O0 O2; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror -ffp-contract=off "${ORACLE_C}" \
      -lmpfr -lgmp -lm -o "${BUILD_DIR}/oracle_${cc}_${opt}"
    "${BUILD_DIR}/oracle_${cc}_${opt}" > "${BUILD_DIR}/oracle_${cc}_${opt}.txt" || oracle_rc=$?
  done
done
for other in gcc_O2 clang_O0 clang_O2; do
  cmp "${BUILD_DIR}/oracle_gcc_O0.txt" "${BUILD_DIR}/oracle_${other}.txt"
done
ORACLE_LINES="$(wc -l < "${BUILD_DIR}/oracle_gcc_O0.txt")"
echo "[diff] Oracle: 4 builds agree byte for byte on ${ORACLE_LINES} lines (exit ${oracle_rc})."

# ---------------------------------------------------------------------------
# Part B: live reproducers
# ---------------------------------------------------------------------------
echo "[diff] Part B: live reproducers of #130-#139..."
live_rc=0
python3 "${SCRIPT_DIR}/live/check_live.py" "${SCRIPT_DIR}/live" "${BUILD_DIR}/live" "${BUILD_DIR}/live.json" \
  || live_rc=$?

# ---------------------------------------------------------------------------
# Part C: seeded snippets
# ---------------------------------------------------------------------------
echo "[diff] Part C: ${SNIPPETS} seeded C snippets..."
snip_rc=0
python3 "${SCRIPT_DIR}/seeded_snippets.py" "${BUILD_DIR}/snippets" "${SNIPPETS}" "${DIFF_SEED}" \
  "${BUILD_DIR}/snippets.json" || snip_rc=$?

# ---------------------------------------------------------------------------
# Parts D and E: probe plugin linked with the verified extraction
# ---------------------------------------------------------------------------
echo "[diff] Parts D-E: compiling diff_probe.ml with the extraction and the Zarith shim..."
cp "${ROCQ_DIR}/zarith_shim.ml" "${BUILD_DIR}/"
cp "${ROCQ_DIR}/extracted/numerors_core_rocq.ml" "${ROCQ_DIR}/extracted/numerors_core_rocq.mli" "${BUILD_DIR}/"
cp "${SCRIPT_DIR}/diff_probe.ml" "${BUILD_DIR}/diff_probe.ml"
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
(
  cd "${BUILD_DIR}"
  for f in zarith_shim.ml numerors_core_rocq.mli numerors_core_rocq.ml diff_probe.ml; do
    ocamlfind ocamlopt -package "${PKGS}" -I . -c "$f"
  done
  ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx numerors_core_rocq.cmx diff_probe.cmx \
    -o diff_probe.cmxs
  echo 'int numerors_diff_dummy(void) { return 0; }' > dummy.c
)
probe_rc=0
DIFF_OUT="${BUILD_DIR}/probe.json" \
  timeout 1200 frama-c -machdep x86_64 -load-module "${BUILD_DIR}/diff_probe.cmxs" "${BUILD_DIR}/dummy.c" \
  || probe_rc=$?

# ---------------------------------------------------------------------------
# Merge
# ---------------------------------------------------------------------------
mkdir -p "$(dirname "${OUT_FILE}")"
rc=0
python3 - "${BUILD_DIR}/probe.json" "${BUILD_DIR}/live.json" "${BUILD_DIR}/snippets.json" "${OUT_FILE}" \
  "${probe_rc}" "${live_rc}" "${snip_rc}" "${oracle_rc}" "${ORACLE_LINES}" "${BUILD_DIR}/oracle_gcc_O0.txt" << 'PYEOF' || rc=$?
import json, subprocess, sys
probe_p, live_p, snip_p, out_p = sys.argv[1:5]
probe_rc, live_rc, snip_rc, oracle_rc, oracle_lines = map(int, sys.argv[5:10])
oracle_file = sys.argv[10]
def load(p):
    try:
        with open(p, encoding="utf-8") as fh:
            return json.load(fh)
    except Exception as e:
        return {"load_error": str(e)}
probe, live, snip = load(probe_p), load(live_p), load(snip_p)
premises = {}
results = 0
true_errors = {}
with open(oracle_file, encoding="utf-8") as fh:
    for line in fh:
        parts = line.split()
        if parts and parts[0] == "P":
            premises[parts[1]] = int(parts[2])
        elif parts and parts[0] in ("R", "R32"):
            results += 1
        elif parts and parts[0] == "E":
            true_errors[parts[1]] = parts[3]
oracle_ok = oracle_rc == 0 and bool(premises) and all(v == 0 for v in premises.values())
snip_ok = snip_rc == 0 and snip.get("programs", 0) > 0 and snip.get("framac_crashes", 1) == 0 \
    and snip.get("framac_soundness_failures", 1) == 0
passed = (probe_rc == 0 and probe.get("passed") is True and live_rc == 0
          and live.get("all_reproduced") is True and snip_ok and oracle_ok)
version = subprocess.run(["frama-c", "-version"], capture_output=True, text=True, check=False).stdout.strip()
report = {
    "schema_version": 1,
    "passed": passed,
    "frama_c_version": version,
    "part_a_c99_mpfr_oracle": {
        "builds": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2"],
        "flags": "-std=c99 -Wall -Wextra -Werror -ffp-contract=off -lmpfr -lgmp -lm",
        "byte_identical": True, "lines": oracle_lines, "concrete_results": results,
        "witness_premises": premises, "premises_hold": oracle_ok,
        "true_errors": true_errors,
    },
    "part_b_live_reproducers": live,
    "part_c_seeded_snippets": snip,
    "part_d_e_direct_and_extraction": probe,
    "exit_codes": {"probe": probe_rc, "live": live_rc, "snippets": snip_rc, "oracle": oracle_rc},
}
with open(out_p, "w", encoding="utf-8") as fh:
    json.dump(report, fh, indent=1, sort_keys=True)
    fh.write(chr(10))
print(f"[diff] Report written to {out_p}: passed={passed}")
sys.exit(0 if passed else 1)
PYEOF
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
