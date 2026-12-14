#!/usr/bin/env bash
# Five-part differential validation suite for KernelStdlibAux_core (Stage 47):
#   Part A: UB-free C99 + POSIX.1-2008 ground-truth oracle (c99_ksa_oracle.c)
#           compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra
#           -Werror -lm), byte-identical 49-line output, plus a gcc ASan+UBSan
#           build with zero sanitizer errors.
#   Part B: all 38 live Frama-C defect reproducers, paired controls, and C99/
#           POSIX execution witnesses (diff/live/manifest.json, #378..#415) on
#           a scratch copy of diff/live.
#   Part C: 60 seeded C99/POSIX + ACSL programs (seeded_programs.py):
#           gcc ASan+UBSan ground truth vs extracted model (partc_model.ml)
#           vs live frama-c (-eva/-wp/-print) three-way; every live soundness
#           disagreement must be attributed to a tracked defect.
#   Part D: in-process OCaml probe loaded into the live Frama-C kernel
#           (diff_probe_upstream.ml) covering Variadic/Format_parser/typer,
#           Undefined_sequence, Bit_utils, Exn_flow, Dominators, Filecheck,
#           Logic_deps, Printer, and parsed share/libc funspecs across all 6
#           pillars vs Kernel_stdlib_aux_core_rocq _upstream (must agree) and
#           verified (must diverge strictly on defect cases).
#   Part E: native OCaml harness over extracted Kernel_stdlib_aux_core_rocq
#           (diff_probe_extracted.ml): 49-line oracle replay, all 38 defect
#           model witnesses, >= 5,000 seeded property sweeps (0 verified
#           refutations), 24 mutants (100% kill), 201/201 api_* coverage.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${KSA_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/ksa-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-60}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3 timeout; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 + POSIX oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_ksa_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -lm -o "${BUILD_DIR}/c99_${cc}_${opt}" \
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
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -lm -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { cat "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/c99_san.err" ]]; then
  cat "${BUILD_DIR}/c99_san.err" >&2
  harness_failure "oracle produced sanitizer output"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"
echo "[diff-A] 4-way C99/POSIX oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Part B: all 38 live reproducers, controls, and exec witnesses
# ---------------------------------------------------------------------------
rm -rf "${BUILD_DIR}/live"
cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
  || harness_failure "Part B driver failed"

# ---------------------------------------------------------------------------
# Extracted model, Part C model side, Part D probe, Part E harness
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/logs" "${PC}/print" "${PC}/san"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C corpus generation failed"
python3 -I "${SCRIPT_DIR}/diff_driver.py" partd-cases "${BUILD_DIR}/partd_cases.txt" \
  || harness_failure "Part D case generation failed"

cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/kernel_stdlib_aux_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/kernel_stdlib_aux_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c kernel_stdlib_aux_core_rocq.mli kernel_stdlib_aux_core_rocq.ml \
    || harness_failure "kernel_stdlib_aux_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx kernel_stdlib_aux_core_rocq.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model "${PC}/corpus/partc_corpus.txt" > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D: live in-process Frama-C kernel probe
  ocamlfind ocamlopt -package frama-c.kernel,zarith -w "${OCAML_WARN}" \
    -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs \
    || harness_failure "diff_probe_upstream.cmxs failed to build"
  echo 'int main(void) { return 0; }' > probe_d_main.c
  DIFF_PARTD_IN="${BUILD_DIR}/partd_cases.txt" DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    timeout 600 frama-c -no-unicode -load-module ./diff_probe_upstream.cmxs probe_d_main.c > probe_d.log 2>&1 \
    || { tail -n 40 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
  grep '^\[diff-D\]' probe_d.log || true

  # Part E: extracted native harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx kernel_stdlib_aux_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_PARTD_IN="${BUILD_DIR}/partd_cases.txt" \
    DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" timeout 900 ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log | head -n 25 || true
)
[[ -s "${BUILD_DIR}/probe_d.json" ]] || harness_failure "Part D wrote no probe_d.json"
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"

# ---------------------------------------------------------------------------
# Part C: live frama-c (-eva/-wp/-print) and gcc ASan+UBSan on all 60 programs
# ---------------------------------------------------------------------------
FC_SHARE="$(frama-c -print-share-path)"
export PC FC_SHARE
python3 - "${PC}/corpus/partc_corpus.json" "${JOBS}" << 'PY'
import concurrent.futures
import json
import os
import subprocess
import sys
from pathlib import Path

meta = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))["programs"]
jobs = int(sys.argv[2])
pc = Path(os.environ["PC"])
share = os.environ["FC_SHARE"]


def run_one(p: dict) -> None:
    name = p["name"]
    c_path = pc / "corpus" / p["file"]
    mode = p["frama_c_mode"]
    pat = p["pattern"]
    extra_c = []
    if pat == "core_strcasecmp_sign":
        extra_c = [f"{share}/libc/string.c"]
    elif pat == "core_isblank_ws":
        extra_c = [f"{share}/libc/ctype.c"]
    elif pat == "math_finite_dbl_max":
        extra_c = [f"{share}/libc/math.c"]

    # Always capture -print output for inspection / round-trip
    pr = subprocess.run(
        ["frama-c", "-no-unicode", str(c_path), "-print"],
        capture_output=True,
        text=True,
        timeout=120,
    )
    (pc / "print" / f"{name}.txt").write_text(pr.stdout + pr.stderr, encoding="utf-8")

    # Run mode-specific live analysis
    if mode == "print":
        rt_c = pc / "print" / f"{name}_rt.c"
        subprocess.run(
            ["frama-c", "-no-unicode", str(c_path), "-print", "-ocode", str(rt_c)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        cmd = ["frama-c", "-main", "f", str(rt_c), "-eva", "-then", "-report"]
    elif mode == "wp":
        sess = pc / f"sess_{name}"
        cmd = [
            "frama-c",
            "-main",
            "f",
            str(c_path),
            "-wp",
            "-wp-prover",
            "qed,alt-ergo",
            "-wp-timeout",
            "8",
            "-wp-par",
            "1",
            "-wp-cache",
            "none",
            "-wp-session",
            str(sess),
            "-then",
            "-report",
        ]
    else:
        cmd = ["frama-c", "-main", "f", str(c_path), *extra_c, "-eva", "-then", "-report"]
    ar = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    (pc / "logs" / f"{name}.txt").write_text(ar.stdout + ar.stderr, encoding="utf-8")

    # Ground truth: gcc ASan+UBSan
    cflags = [f for f in p["compile_flags"] if not f.startswith("-l") and f != "-pthread"]
    lflags = [f for f in p["compile_flags"] if f.startswith("-l") or f == "-pthread"]
    exe = pc / f"bin_{name}"
    br = subprocess.run(
        [
            "gcc",
            *cflags,
            "-O0",
            "-g",
            "-DRUN",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            str(c_path),
            "-o",
            str(exe),
            *lflags,
        ],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if br.returncode == 0:
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
        er = subprocess.run([str(exe)], capture_output=True, text=True, timeout=60, env=env)
        (pc / "san" / f"{name}.txt").write_text(er.stdout + er.stderr, encoding="utf-8")
    else:
        (pc / "san" / f"{name}.txt").write_text("build failed\n" + br.stderr, encoding="utf-8")


with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    list(ex.map(run_one, meta))
PY

rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/logs" "${PC}/print" "${PC}/san" \
  "${PC}/model.jsonl" "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"

# ---------------------------------------------------------------------------
# Assemble diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" \
  --partb "${BUILD_DIR}/partb.json" \
  --partc "${BUILD_DIR}/partc.json" \
  --probe-d "${BUILD_DIR}/probe_d.json" \
  --probe-e "${BUILD_DIR}/probe_e.json" \
  --ml "${BUILD_DIR}/kernel_stdlib_aux_core_rocq.ml" \
  --mli "${BUILD_DIR}/kernel_stdlib_aux_core_rocq.mli" \
  --image "${IMAGE}" \
  --seed "${SEED}" \
  --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
