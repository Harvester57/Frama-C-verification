#!/usr/bin/env bash
# Differential suite for BuiltinsFloat_core: live Frama-C 34.0~beta Eva float,
# split, watchpoint and Numerors behaviour versus real C99 executions and the
# verified Rocq extraction.
#
# Runs inside framac-analysis:latest, offline (--network=none).  Writes
# DIFF_OUT (default diff/diff_report.json); exits 1 when the report is not
# "passed".
#
# Parts:
#   A  C99 oracle    c99_builtins_float_oracle.c built 6 ways (gcc/clang x
#                    -O0/-O2 with -lm, plus gcc/clang ASan+UBSan), outputs
#                    byte-identical; it prints the libm results on the edge
#                    points (signed zeros, subnormals, infinities, NaN) and
#                    checks the Annex F premises of the Rocq theorems.
#   B  Live          live/check_live.py: the reproducers of #106-#110.
#   C  Snippets      seeded_snippets.py: random C programs calling the float
#                    builtins on Frama_C_{double,float}_interval inputs,
#                    analysed by Frama-C and run concretely at sample points.
#   D  Direct        diff_probe.ml loaded into Frama-C: the live Fval
#                    transformers on random binary64 intervals and on the
#                    oracle's binary32 / binary64 points.
#   E  Extraction    the same cases on extracted/builtins_float_core_rocq.ml
#                    (soundness and precision against the live transformers).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${ROOT_DIR}/rocq"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-4000}"
SNIPPETS="${DIFF_SNIPPETS:-40}"

for required in "${SCRIPT_DIR}/c99_builtins_float_oracle.c" "${SCRIPT_DIR}/diff_probe.ml" \
  "${SCRIPT_DIR}/seeded_snippets.py" "${SCRIPT_DIR}/live/check_live.py" \
  "${ROCQ_DIR}/extracted/builtins_float_core_rocq.ml" "${ROCQ_DIR}/extracted/builtins_float_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/builtins_float_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 6 builds
# ---------------------------------------------------------------------------
echo "[diff] Part A: C99 oracle (gcc/clang x -O0/-O2 -lm + ASan/UBSan)..."
ORACLE_C="${SCRIPT_DIR}/c99_builtins_float_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${ORACLE_C}" -lm -o "${BUILD_DIR}/c99_${cc}_${opt}"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt"
  done
  "${cc}" -std=c99 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
    -fno-sanitize-recover=all -Wall -Wextra -Werror "${ORACLE_C}" -lm -o "${BUILD_DIR}/c99_${cc}_san"
  "${BUILD_DIR}/c99_${cc}_san" > "${BUILD_DIR}/c99_${cc}_san.txt"
done
for other in gcc_O2 clang_O0 clang_O2 gcc_san clang_san; do
  cmp "${BUILD_DIR}/c99_gcc_O0.txt" "${BUILD_DIR}/c99_${other}.txt"
done
ORACLE_LINES="$(wc -l < "${BUILD_DIR}/c99_gcc_O0.txt")"
echo "[diff] C99 oracle: 6 builds agree byte for byte on ${ORACLE_LINES} lines (ASan/UBSan clean)."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O0.txt"

# ---------------------------------------------------------------------------
# Part B: live reproducers
# ---------------------------------------------------------------------------
echo "[diff] Part B: live reproducers of #106-#110..."
live_rc=0
python3 "${SCRIPT_DIR}/live/check_live.py" "${SCRIPT_DIR}/live" "${BUILD_DIR}/live" "${BUILD_DIR}/live.json" || live_rc=$?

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
echo "[diff] Parts D-E: compiling diff_probe.ml with the extraction and shims..."
cp "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/float_shim.ml" "${ROCQ_DIR}/float_shim_stubs.c" "${BUILD_DIR}/"
cp "${ROCQ_DIR}/extracted/builtins_float_core_rocq.ml" "${ROCQ_DIR}/extracted/builtins_float_core_rocq.mli" "${BUILD_DIR}/"
cp "${SCRIPT_DIR}/diff_probe.ml" "${BUILD_DIR}/diff_probe.ml"
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
(
  cd "${BUILD_DIR}"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror -I "$(ocamlc -where)" \
    -c float_shim_stubs.c -o float_shim_stubs.o
  for f in zarith_shim.ml float_shim.ml builtins_float_core_rocq.mli builtins_float_core_rocq.ml diff_probe.ml; do
    ocamlfind ocamlopt -package "${PKGS}" -I . -c "$f"
  done
  ocamlfind ocamlopt -package "${PKGS}" -shared \
    zarith_shim.cmx float_shim.cmx builtins_float_core_rocq.cmx diff_probe.cmx float_shim_stubs.o \
    -o diff_probe.cmxs
  echo 'int builtins_float_diff_dummy(void) { return 0; }' > dummy.c
)
probe_rc=0
DIFF_OUT="${BUILD_DIR}/probe.json" \
  frama-c -machdep x86_64 -load-module "${BUILD_DIR}/diff_probe.cmxs" "${BUILD_DIR}/dummy.c" || probe_rc=$?

# ---------------------------------------------------------------------------
# Merge
# ---------------------------------------------------------------------------
mkdir -p "$(dirname "${OUT_FILE}")"
python3 - "${BUILD_DIR}/probe.json" "${BUILD_DIR}/live.json" "${BUILD_DIR}/snippets.json" "${OUT_FILE}" \
  "${probe_rc}" "${live_rc}" "${snip_rc}" "${ORACLE_LINES}" "${C99_ORACLE_FILE}" << 'PYEOF'
import json, sys
probe_p, live_p, snip_p, out_p = sys.argv[1:5]
probe_rc, live_rc, snip_rc, oracle_lines = map(int, sys.argv[5:9])
oracle_file = sys.argv[9]
def load(p):
    try:
        with open(p, encoding="utf-8") as fh:
            return json.load(fh)
    except Exception as e:
        return {"load_error": str(e)}
probe, live, snip = load(probe_p), load(live_p), load(snip_p)
premises = {}
results = 0
with open(oracle_file, encoding="utf-8") as fh:
    for line in fh:
        parts = line.split()
        if parts and parts[0] == "P":
            premises[parts[1]] = int(parts[2])
        elif parts and parts[0] == "R":
            results += 1
oracle_ok = bool(premises) and all(v == 0 for v in premises.values())
snip_ok = snip_rc == 0 and snip.get("programs", 0) > 0 and snip.get("framac_crashes", 1) == 0 \
    and snip.get("framac_soundness_failures", 1) == 0
passed = (probe_rc == 0 and probe.get("passed") is True and live_rc == 0
          and live.get("all_reproduced") is True and snip_ok and oracle_ok)
report = {
    "schema_version": 1,
    "passed": passed,
    "part_a_c99_oracle": {
        "builds": ["gcc -O0 -lm", "gcc -O2 -lm", "clang -O0 -lm", "clang -O2 -lm",
                   "gcc ASan+UBSan -lm", "clang ASan+UBSan -lm"],
        "byte_identical": True, "lines": oracle_lines, "concrete_results": results,
        "annex_f_premises": premises, "premises_hold": oracle_ok,
    },
    "part_b_live_reproducers": live,
    "part_c_seeded_snippets": snip,
    "part_d_e_direct_and_extraction": probe,
    "exit_codes": {"probe": probe_rc, "live": live_rc, "snippets": snip_rc},
}
# The live reproducers once more, in the names of the defect ledger (tools/ledger/fragment.py,
# ledger/schema/defect_fragment.json): the ledger reads this list and no other part of the report.
live_rows = live.get("reproducers") if isinstance(live.get("reproducers"), dict) else {}
report["ledger_defects"] = [
    {"id": name, "issue": row["github_issue"], "reproduced": row["reproduced"]}
    for name, row in sorted(live_rows.items())
]
with open(out_p, "w", encoding="utf-8") as fh:
    json.dump(report, fh, indent=1, sort_keys=True)
    fh.write(chr(10))
print(f"[diff] Report written to {out_p}: passed={passed}")
sys.exit(0 if passed else 1)
PYEOF
