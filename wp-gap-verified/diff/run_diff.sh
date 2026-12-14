#!/usr/bin/env bash
# Five-part offline differential validation suite for WpGap_core (Stage 49):
#   Part A: UB-free C99 ground-truth oracle (c99_wg_oracle.c) compiled 4 ways
#           (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror), byte-identical
#           output, plus gcc ASan+UBSan clean.
#   Part B: live vanilla Frama-C 35.0~~dev reproducers and paired controls
#           (diff/live/manifest.json) for #422-#429 + #288 Typed root cause,
#           plus C99 execution witnesses (gcc ASan+UBSan and clang -O2).
#   Part C: 40 seeded C99+ACSL programs across Areas 1-4 (seeded_programs.py):
#           gcc ASan+UBSan ground truth vs extracted model (partc_model.ml) vs
#           live frama-c -wp.
#   Part D: in-process OCaml probe loaded into live Frama-C
#           (diff_probe_upstream.ml): exercises WP/Region/Qed internals directly.
#   Part E: native harness over extracted Wp_gap_core_rocq
#           (diff_probe_extracted.ml): oracle replay, direct extracted defect
#           witnesses, seeded sweeps, 15 mutant kills, 48/48 API coverage.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${WG_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/wg-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-40}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
PARTS="${DIFF_PARTS:-ABCDE}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_wg_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O0 clang_O2; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "4-way oracle disagreement (gcc_O2 vs ${other})"
done
# shellcheck disable=SC2086
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { cat "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/c99_san.err" ]]; then
  cat "${BUILD_DIR}/c99_san.err" >&2
  harness_failure "oracle produced sanitizer output"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Part B: live reproducers and controls on a scratch copy of diff/live
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *B* ]]; then
  rm -rf "${BUILD_DIR}/live"
  cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
    || harness_failure "Part B driver failed"
fi

# ---------------------------------------------------------------------------
# Extracted model, Part C model side, Part D upstream probe, Part E harness
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/live" "${PC}/san"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C generation failed"
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/wp_gap_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/wp_gap_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${PC}/corpus/partc_corpus.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c wp_gap_core_rocq.mli wp_gap_core_rocq.ml \
    || harness_failure "wp_gap_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx wp_gap_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D: live in-process WP/Region/Qed probe
  ocamlfind ocamlopt -package frama-c.kernel,frama-c-wp.core,frama-c-region.core,qed,yojson \
    -w "${OCAML_WARN}" -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs \
    || harness_failure "diff_probe_upstream.cmxs failed to build"
  DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    timeout 120 frama-c -load-module "${BUILD_DIR}/diff_probe_upstream.cmxs" \
    > "${BUILD_DIR}/probe_d.log" 2>&1 || { cat "${BUILD_DIR}/probe_d.log" >&2; harness_failure "Part D probe failed"; }

  # Part E: extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx wp_gap_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  rm -f "${BUILD_DIR}/probe_e.json"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_d.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_d.log" >&2; harness_failure "Part D wrote no probe_d.json"; }
[[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }
if [[ "${PARTS}" != *C* ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: stopping after Parts A/D/E."
  exit 0
fi

# ---------------------------------------------------------------------------
# Part C: live frama-c -wp and gcc ASan+UBSan on every seeded program
# ---------------------------------------------------------------------------
python3 -I - "${PC}/corpus" "${PC}/live" "${PC}/san" "${JOBS}" <<'PY'
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

corpus = Path(sys.argv[1])
live_dir = Path(sys.argv[2])
san_dir = Path(sys.argv[3])
jobs = int(sys.argv[4])
meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))

def run_one(p):
    name = p["name"]
    cfile = corpus / f"{name}.c"
    res = subprocess.run(p["cmd"], cwd=corpus, capture_output=True, text=True, timeout=120, errors="replace")
    (live_dir / f"{name}.txt").write_text(res.stdout + res.stderr, encoding="utf-8")
    exe = san_dir / f"bin_{name}"
    cc = subprocess.run(
        ["gcc", "-std=c99", "-O0", "-g", "-DRUN", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
         str(cfile), "-o", str(exe)],
        capture_output=True, text=True, timeout=60, errors="replace"
    )
    if cc.returncode != 0:
        (san_dir / f"{name}.txt").write_text("build failed\n" + cc.stderr, encoding="utf-8")
        return
    rr = subprocess.run([str(exe)], capture_output=True, text=True, timeout=60, errors="replace",
                        env={"ASAN_OPTIONS": "detect_leaks=0", "PATH": "/usr/bin:/bin"})
    (san_dir / f"{name}.txt").write_text(rr.stdout + rr.stderr, encoding="utf-8")

with ThreadPoolExecutor(max_workers=jobs) as pool:
    list(pool.map(run_one, meta))
PY

rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/live" "${PC}/san" "${PC}/model.jsonl" \
  "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"
python3 -I "${SCRIPT_DIR}/diff_driver.py" partd "${BUILD_DIR}/probe_d.json" "${BUILD_DIR}/partd.json" \
  || harness_failure "Part D driver failed"
if [[ "${PARTS}" != *B* ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: no Part B, no report."
  exit 0
fi

# ---------------------------------------------------------------------------
# diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partb "${BUILD_DIR}/partb.json" --partc "${BUILD_DIR}/partc.json" \
  --partd "${BUILD_DIR}/partd.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --image "${IMAGE}" --seed "${SEED}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
