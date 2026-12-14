#!/usr/bin/env bash
# Five-part offline differential validation suite for SpecializedPlugins_core (Stage 46):
#   Part A: UB-free C99 ground-truth oracle (c99_sp_oracle.c) compiled 4 ways
#           (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror), byte-identical,
#           plus gcc ASan+UBSan clean (>= 25 KEY=VALUE lines).
#   Part B: All 36 live Frama-C 35.0~~dev reproducers + paired controls
#           (diff/live/partb_runner.py, SP-01 .. SP-36, GitHub #342 .. #377).
#   Part C: 36 seeded C99 programs (seed=42) across 6 families run through
#           -aorai-automata, -instantiate, -inout, -volatile, -loop, -cg,
#           -eva -nonterm, and -scf, with 4-way (gcc/clang x -O0/-O2 + ASan/UBSan)
#           execution comparing original vs -scf vs -instantiate vs -aorai
#           binaries and the extracted Rocq model (partc_model.ml).
#   Part D: In-process Frama-C OCaml API probe (diff_probe_upstream.cmxs)
#           querying Inout, Callgraph, LoopAnalysis, Constant_Propagation, and
#           Security_slicing APIs on all 36 seeded programs.
#   Part E: Native OCaml harness over Specialized_plugins_core_rocq
#           (diff_probe_extracted.ml): Part A oracle replay, all 36 negative
#           witnesses, 100% coverage of all 116 api_* ops, 480 seeded property
#           sweeps, and 16 injected mutants (100% caught).
#
# Runs offline (--network=none) inside framac-dropin-src:local.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${SP_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/sp-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-36}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
SKIP_PARTB="${DIFF_SKIP_PARTB:-0}"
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
ORACLE_C="${SCRIPT_DIR}/c99_sp_oracle.c"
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
ORACLE_LINES="$(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt" | tr -d ' ')"
if [[ "${ORACLE_LINES}" -lt 25 ]]; then
  harness_failure "oracle emitted fewer than 25 lines (${ORACLE_LINES})"
fi
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical (${ORACLE_LINES} KEY=VALUE lines)."

# ---------------------------------------------------------------------------
# Compile extracted OCaml model, Part C model side, Part D plugin, Part E
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/exec" "${PC}/probe"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C corpus generation failed"

cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/specialized_plugins_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/specialized_plugins_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${PC}/corpus/partc_corpus.ml" \
   "${BUILD_DIR}/"

(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c specialized_plugins_core_rocq.mli specialized_plugins_core_rocq.ml \
    || harness_failure "specialized_plugins_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx specialized_plugins_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D in-process Frama-C OCaml API plugin
  ocamlfind ocamlopt \
    -package str,frama-c.kernel,frama-c-eva.core,frama-c-inout.core,frama-c-callgraph.core,frama-c-loop-analysis.core,frama-c-constant_propagation.core,frama-c-security_slicing.core \
    -w "${OCAML_WARN}" -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs \
    || harness_failure "diff_probe_upstream.cmxs failed to build"

  # Part E extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx specialized_plugins_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  rm -f "${BUILD_DIR}/probe_e.json"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log || true
)
[[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }

# ---------------------------------------------------------------------------
# Part B: 36 live Frama-C reproducers + paired controls (diff/live/partb_runner.py)
# ---------------------------------------------------------------------------
if [[ "${SKIP_PARTB}" == "1" ]]; then
  echo "[diff-B] DIFF_SKIP_PARTB=1 set: skipping Part B (standalone pre-merge mode only)."
  cat > "${BUILD_DIR}/partb.json" <<'JSON'
{
  "status": "skipped",
  "defects_total": 0,
  "defects_reproduced": 0,
  "controls_passed": 0,
  "live_defects": []
}
JSON
else
  [[ -f "${SCRIPT_DIR}/live/partb_runner.py" ]] || harness_failure "missing ${SCRIPT_DIR}/live/partb_runner.py"
  rm -rf "${BUILD_DIR}/live"
  cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
  rc_b=0
  python3 -I "${SCRIPT_DIR}/live/partb_runner.py" "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" || rc_b=$?
  [[ -s "${BUILD_DIR}/partb.json" ]] || harness_failure "Part B wrote no partb.json (rc=${rc_b})"
fi

# ---------------------------------------------------------------------------
# Part C & D: 36 seeded programs through Frama-C plugins + 4-way execution +
#             in-process OCaml API probe
# ---------------------------------------------------------------------------
partcd_one() {
  local c="$1" n work scf_c inst_c aorai_c
  n="$(basename "${c}" .c)"
  work="${PC}/exec/${n}_work"
  mkdir -p "${work}"
  cp "${c}" "${work}/${n}.c"
  cp "${PC}/corpus/${n}.ya" "${work}/${n}.ya"
  scf_c="${work}/${n}_scf.c"
  inst_c="${work}/${n}_inst.c"
  aorai_c="${work}/${n}_aorai.c"

  local analysis_ok=0 vol_ok=0 scf_ok=0 inst_ok=0 aorai_ok=0
  (cd "${work}" && timeout 120 frama-c "${n}.c" -inout -eva -nonterm -loop -cg "${work}/${n}.dot") \
    > "${work}/analysis.log" 2>&1 && analysis_ok=1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -volatile) \
    > "${work}/vol.log" 2>&1 && vol_ok=1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -scf -then-last -print -ocode "${scf_c}") \
    > "${work}/scf.log" 2>&1 && scf_ok=1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -instantiate -print -ocode "${inst_c}") \
    > "${work}/inst.log" 2>&1 && inst_ok=1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -aorai-automata "${n}.ya" -then-on aorai -print -ocode "${aorai_c}") \
    > "${work}/aorai.log" 2>&1 && aorai_ok=1 || true

  # Check -nonterm produced 0 non-termination warnings on these terminating programs
  local nonterm_clean=0
  if [[ "${analysis_ok}" == "1" ]] && ! grep -q "non-terminating" "${work}/analysis.log"; then
    nonterm_clean=1
  fi

  # Part D in-process OCaml API probe
  (cd "${work}" && SP_PROBE_MODE=PARTD_SEEDED DIFF_D_NAME="${n}" DIFF_D_OUT="${PC}/probe/${n}.jsonl" \
     timeout 120 frama-c "${n}.c" -load-module "${BUILD_DIR}/diff_probe_upstream.cmxs") \
     > "${PC}/probe/${n}.log" 2>&1 || true

  # 4-way compile + execute original, -scf, -instantiate, and -aorai C files
  python3 - "${work}" "${n}" "${PC}/exec/${n}.json" \
    "${analysis_ok}" "${vol_ok}" "${scf_ok}" "${inst_ok}" "${aorai_ok}" "${nonterm_clean}" <<'PY'
import json, pathlib, subprocess, sys

work = pathlib.Path(sys.argv[1])
name = sys.argv[2]
out_json = pathlib.Path(sys.argv[3])
analysis_ok = bool(int(sys.argv[4]))
vol_ok = bool(int(sys.argv[5]))
scf_ok = bool(int(sys.argv[6]))
inst_ok = bool(int(sys.argv[7]))
aorai_ok = bool(int(sys.argv[8]))
nonterm_clean = bool(int(sys.argv[9]))

def compile_and_run_4way(c_path: pathlib.Path, tag: str) -> tuple[dict[str, int], bool]:
    vals: dict[str, int] = {}
    if not c_path.is_file():
        return vals, False
    src = c_path.read_text(encoding="utf-8", errors="replace")
    wrapped = work / f"wrap_{tag}.c"
    wrapped.write_text(
        "#include <stdio.h>\n"
        + src.replace("int main(void)", "int target_main(void)").replace("int main()", "int target_main(void)")
        + '\nint main(void) { printf("%d\\n", target_main()); return 0; }\n',
        encoding="utf-8",
    )
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O2"):
            b = work / f"bin_{tag}_{cc}_{opt}"
            p = subprocess.run(
                [cc, "-std=c99", f"-{opt}", "-Wno-unused-variable", "-Wno-unused-parameter",
                 str(wrapped), "-o", str(b)],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            if p.returncode != 0:
                continue
            r = subprocess.run([str(b)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=10)
            if r.returncode == 0 and r.stdout.strip():
                try:
                    vals[f"{cc}_{opt}"] = int(r.stdout.strip().splitlines()[-1])
                except ValueError:
                    pass
    bsan = work / f"bin_{tag}_san"
    ps = subprocess.run(
        ["gcc", "-std=c99", "-O1", "-g", "-fsanitize=address,undefined",
         "-fno-sanitize-recover=all", "-Wno-unused-variable", "-Wno-unused-parameter",
         str(wrapped), "-o", str(bsan)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    san_ok = False
    if ps.returncode == 0:
        rs = subprocess.run(
            [str(bsan)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            env={"ASAN_OPTIONS": "detect_leaks=0"}, timeout=10,
        )
        if rs.returncode == 0 and rs.stderr == "" and rs.stdout.strip():
            try:
                v = int(rs.stdout.strip().splitlines()[-1])
                san_ok = all(v == ov for ov in vals.values()) and len(vals) == 4
            except ValueError:
                pass
    return vals, san_ok

orig_v, orig_san = compile_and_run_4way(work / f"{name}.c", "orig")
scf_v, scf_san = compile_and_run_4way(work / f"{name}_scf.c", "scf")
inst_v, inst_san = compile_and_run_4way(work / f"{name}_inst.c", "inst")
aorai_v, aorai_san = compile_and_run_4way(work / f"{name}_aorai.c", "aorai")

out_json.write_text(json.dumps({
    "name": name,
    "orig_4way": orig_v,
    "scf_4way": scf_v,
    "inst_4way": inst_v,
    "aorai_4way": aorai_v,
    "san_ok": orig_san and scf_san and inst_san and aorai_san,
    "analysis_ok": analysis_ok,
    "vol_ok": vol_ok,
    "scf_ok": scf_ok,
    "inst_ok": inst_ok,
    "aorai_ok": aorai_ok,
    "nonterm_clean": nonterm_clean,
}) + "\n", encoding="utf-8")
PY
}
export -f partcd_one
export PC BUILD_DIR
find "${PC}/corpus" -maxdepth 1 -name 'prog_[0-9][0-9].c' -print0 | xargs -0 -n 1 -P "${JOBS}" bash -c 'partcd_one "$0"'
cat "${PC}"/probe/*.jsonl > "${PC}/probe/probe_d.jsonl" 2> /dev/null || true

# ---------------------------------------------------------------------------
# Aggregate Parts A, B, C, D, E into diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 - "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/partb.json" "${PC}/corpus" \
  "${PC}/exec" "${PC}/model.jsonl" "${PC}/probe/probe_d.jsonl" \
  "${BUILD_DIR}/probe_e.json" "${IMAGE}" "${SEED}" "${SKIP_PARTB}" "${OUT_FILE}" <<'PY' || rc=$?
import json, pathlib, subprocess, sys

oracle_path = pathlib.Path(sys.argv[1])
partb_path = pathlib.Path(sys.argv[2])
corpus_dir = pathlib.Path(sys.argv[3])
exec_dir = pathlib.Path(sys.argv[4])
model_jsonl = pathlib.Path(sys.argv[5])
probe_d_jsonl = pathlib.Path(sys.argv[6])
probe_e_path = pathlib.Path(sys.argv[7])
image = sys.argv[8]
seed = int(sys.argv[9])
skip_partb = bool(int(sys.argv[10]))
out_path = pathlib.Path(sys.argv[11])

oracle_lines = [l for l in oracle_path.read_text(encoding="utf-8").splitlines() if l.strip()]
partb = json.loads(partb_path.read_text(encoding="utf-8"))
meta = json.loads((corpus_dir / "meta.json").read_text(encoding="utf-8"))
probe_e = json.loads(probe_e_path.read_text(encoding="utf-8"))

model_by_name = {}
for line in model_jsonl.read_text(encoding="utf-8").splitlines():
    if line.strip():
        rec = json.loads(line)
        model_by_name[rec["name"]] = rec

probe_by_name = {}
if probe_d_jsonl.is_file():
    for line in probe_d_jsonl.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rec = json.loads(line)
            probe_by_name[rec["name"]] = rec

# Part C check
c_rows = []
c_disagreements = 0
for p in meta["programs"]:
    name = p["name"]
    expected = p["expected"]
    rec_path = exec_dir / f"{name}.json"
    if not rec_path.is_file():
        c_disagreements += 1
        c_rows.append({"name": name, "family": p["family"], "ok": False, "error": "missing exec json"})
        continue
    ex = json.loads(rec_path.read_text(encoding="utf-8"))
    m = model_by_name.get(name)
    if m is None:
        c_disagreements += 1
        c_rows.append({"name": name, "family": p["family"], "ok": False, "error": "missing model record"})
        continue
    orig_ok = len(ex["orig_4way"]) == 4 and all(v == expected for v in ex["orig_4way"].values())
    scf_ok = len(ex["scf_4way"]) == 4 and all(v == expected for v in ex["scf_4way"].values())
    inst_ok = len(ex["inst_4way"]) == 4 and all(v == expected for v in ex["inst_4way"].values())
    aorai_ok = len(ex["aorai_4way"]) == 4 and all(v == expected for v in ex["aorai_4way"].values())
    model_ok = (
        m["expected"] == expected
        and m["loop_bound"] == p["n_iters"]
        and m["aorai_ok"]
        and m["inst_ok"]
        and m["inout_ok"]
        and m["cg_ok"]
        and m["loop_ok"]
        and m["nonterm_ok"]
        and m["cp_ok"]
    )
    ok = (
        orig_ok and scf_ok and inst_ok and aorai_ok
        and ex["san_ok"] and ex["analysis_ok"] and ex["vol_ok"]
        and ex["nonterm_clean"] and model_ok
    )
    if not ok:
        c_disagreements += 1
    c_rows.append({
        "name": name,
        "family": p["family"],
        "expected": expected,
        "ok": ok,
        "orig_ok": orig_ok,
        "scf_ok": scf_ok,
        "inst_ok": inst_ok,
        "aorai_ok": aorai_ok,
        "san_ok": ex["san_ok"],
        "analysis_ok": ex["analysis_ok"],
        "vol_ok": ex["vol_ok"],
        "nonterm_clean": ex["nonterm_clean"],
        "model_ok": model_ok,
    })

partc = {
    "status": "passed" if c_disagreements == 0 and len(c_rows) > 0 else "failed",
    "seed": meta["seed"],
    "programs_total": len(c_rows),
    "programs_passed": sum(1 for r in c_rows if r["ok"]),
    "unexplained_disagreements": c_disagreements,
    "families": sorted({p["family"] for p in meta["programs"]}),
}
print(f"[diff-C] status={partc['status']} programs={partc['programs_passed']}/{partc['programs_total']} disagreements={c_disagreements}")

# Part D check
d_checked = 0
d_matched = 0
d_mismatches = []
for p in meta["programs"]:
    name = p["name"]
    d_checked += 1
    rec = probe_by_name.get(name)
    m = model_by_name.get(name)
    if rec is None or m is None:
        d_mismatches.append(f"{name}: missing Part D or model record")
        continue
    # Cross-check live Frama-C OCaml APIs against extracted verified & _upstream models:
    # - Inout: g_in, a in inputs; g_out in outputs; dead c not in inputs
    # - Callgraph: live Uses.nb_calls() == cg_edges // 2 (SP-23 upstream model match!)
    # - LoopAnalysis: live max_bound == model loop_bound == n_iters
    # - Constant_Propagation: API returns valid project
    # - Security_slicing: direct component non-empty
    ok = (
        rec["inout_g_in"] is True
        and rec["inout_g_out"] is True
        and rec["inout_a_in"] is True
        and rec["inout_c_in"] is False
        and rec["cg_edges"] >= 2
        and rec["cg_nb_calls"] == (rec["cg_edges"] // 2)
        and rec["loop_max_bound"] == m["loop_bound"]
        and rec["cp_api_ok"] is True
        and rec["sec_comp_len"] >= 1
    )
    if ok:
        d_matched += 1
    else:
        d_mismatches.append(f"{name}: probe={rec} expected_loop={m['loop_bound']}")

partd = {
    "status": "passed" if d_matched == d_checked and d_checked > 0 else "failed",
    "programs_probed": d_checked,
    "programs_matched": d_matched,
    "mismatches": d_mismatches,
}
print(f"[diff-D] status={partd['status']} probed={d_matched}/{d_checked}")
if d_mismatches:
    for mm in d_mismatches[:5]:
        print("  [diff-D mismatch]", mm)

acde_ok = (
    len(oracle_lines) >= 25
    and partc["status"] == "passed"
    and partd["status"] == "passed"
    and probe_e["status"] == "passed"
)
all_passed = acde_ok and (partb["status"] == "passed")
if skip_partb:
    overall_status = "partial_skip_partb" if acde_ok else "failed"
else:
    overall_status = "passed" if all_passed else "failed"

fc_ver = subprocess.check_output(["frama-c", "-version"], text=True).strip()
report = {
    "stage": "SpecializedPlugins_core",
    "status": overall_status,
    "frama_c_version": fc_ver,
    "docker_image": image,
    "seed": seed,
    "part_a": {
        "status": "passed",
        "oracle_lines": len(oracle_lines),
        "four_way_compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2"],
        "asan_ubsan_clean": True,
    },
    "part_b": {
        "status": partb["status"],
        "defects_total": partb.get("defects_total", 0),
        "defects_reproduced": partb.get("defects_reproduced", 0),
        "controls_passed": partb.get("controls_passed", 0),
    },
    "live_defects": partb.get("live_defects", []),
    "part_c": partc,
    "part_d": partd,
    "part_e": probe_e,
}
out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
print(
    f"[diff] OVERALL status={overall_status} (A={len(oracle_lines)} lines, "
    f"B={report['part_b']['defects_reproduced']}/{report['part_b']['defects_total']}, "
    f"C={partc['programs_passed']}/{partc['programs_total']}, "
    f"D={partd['programs_matched']}/{partd['programs_probed']}, "
    f"E=api {probe_e['api_covered']}/{probe_e['api_total']}, "
    f"mutants {probe_e['mutants_caught']}/{probe_e['mutants_total']})"
)
sys.exit(0 if (acde_ok if skip_partb else all_passed) else 1)
PY
[[ -s "${OUT_FILE}" ]] || harness_failure "run_diff.sh wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
