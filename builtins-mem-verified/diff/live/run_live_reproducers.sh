#!/usr/bin/env bash
# Runs all 8 confirmed live Frama-C 34.0~beta reproducers (BMEM-01..BMEM-08,
# GitHub issues #49..#56) inside framac-analysis:latest (offline) and writes
# live_bugs_summary.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${LIVE_SUMMARY_OUT:-${SCRIPT_DIR}/live_bugs_summary.json}"
WORK_DIR="$(mktemp -d /tmp/bmem_live_repro.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

FC_VER="$(frama-c -version | head -n 1)"

run_cap() {
  local name="$1"
  shift
  local log="${WORK_DIR}/${name}.log"
  local rc=0
  "$@" > "${log}" 2>&1 || rc=$?
  echo "${rc}" > "${WORK_DIR}/${name}.rc"
}

# BMEM-01 (#49): frama_c_memset_imprecise OOB tail collapses to Bottom/dead code
run_cap bmem01 frama-c -eva -eva-builtins-auto \
  "${SCRIPT_DIR}/repro_bmem01_memset_imprecise_oob.c"

# BMEM-02 (#50): Frama_C_is_base_aligned(&x, 0) crashes with Division_by_zero
run_cap bmem02 frama-c -eva -eva-builtins-auto \
  "${SCRIPT_DIR}/repro_bmem02_is_base_aligned_div0.c"

# BMEM-03 (#51): read_exact_char truncates offset <= max(from)
run_cap bmem03 frama-c -eva -eva-builtins-auto -eva-ilevel 2 \
  "${SCRIPT_DIR}/repro_bmem03_read_exact_char_truncate.c"

# BMEM-04 (#52): return_pointer overwrites Base.null via V.add
run_cap bmem04 frama-c -eva -eva-builtins-auto -absolute-valid-range 0x100-0x2ff \
  "${SCRIPT_DIR}/repro_bmem04_return_pointer_null_overwrite.c"

# BMEM-05 (#53): return_top crashes with Error_Top on Cvalue.V.top
EVA_CORE_DIR="$(ocamlfind query frama-c-eva.core)"
ocamlfind ocamlopt -package frama-c.kernel,frama-c-eva.core,zarith \
  -I "${EVA_CORE_DIR}" -shared \
  "${SCRIPT_DIR}/repro_bmem05_return_top_crash.ml" \
  -o "${WORK_DIR}/repro_bmem05.cmxs"
printf 'int main(void) { return 0; }\n' > "${WORK_DIR}/dummy.c"
run_cap bmem05 frama-c -load-module "${WORK_DIR}/repro_bmem05.cmxs" \
  "${WORK_DIR}/dummy.c"

# BMEM-06 (#54): frama_c_vla_free strongly frees weak VLA base
run_cap bmem06 frama-c -eva -eva-builtins-auto -eva-alloc-builtin imprecise \
  "${SCRIPT_DIR}/repro_bmem06_vla_free_strong_on_weak.c"

# BMEM-07 (#55): realloc_imprecise_weakest ignores old bases, loses data
run_cap bmem07 frama-c -eva -eva-builtins-auto \
  "${SCRIPT_DIR}/repro_bmem07_realloc_imprecise_loses_data.c"

# BMEM-08 (#56): calloc/reallocarray off-by-one max_byte_size (64-bit crash + 32-bit soundness)
run_cap bmem08_64 frama-c -eva -eva-builtins-auto \
  "${SCRIPT_DIR}/repro_bmem08_calloc_reallocarray_max_bytes.c"
run_cap bmem08_32 frama-c -machdep x86_32 -eva -eva-builtins-auto \
  -eva-no-alloc-returns-null \
  "${SCRIPT_DIR}/repro_bmem08_calloc_reallocarray_max_bytes.c"

python3 - "${WORK_DIR}" "${OUT_JSON}" "${FC_VER}" << 'PYEOF'
import json, pathlib, re, sys

work = pathlib.Path(sys.argv[1])
out_json = pathlib.Path(sys.argv[2])
fc_ver = sys.argv[3]

def final_value(log, var):
    """Value printed for [var] in the final states of main, or None."""
    tail = log.split("Values at end of function main:")[-1]
    m = re.search(r"^\s*" + re.escape(var) + r" \S+ (.*)$", tail, re.M)
    return m.group(1).strip() if m else None

def read(name):
    rc = int((work / f"{name}.rc").read_text().strip())
    log = (work / f"{name}.log").read_text(encoding="utf-8", errors="replace")
    return rc, log

results = []

rc, log = read("bmem01")
repro = (rc == 0) and ("NON TERMINATING FUNCTION" in log) and ("3 statements reached (out of 6)" in log)
results.append({
    "defect_id": "BMEM-01",
    "bug_id": "bug_memset_imprecise_extra_oob_bottom",
    "github_issue": 49,
    "category": "soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_memory.ml:290-296",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "NON TERMINATING FUNCTION; 3/6 statements reached (50% coverage) when n=2 is valid C99"
})

rc, log = read("bmem02")
repro = (rc == 125) and ("Division_by_zero" in log)
results.append({
    "defect_id": "BMEM-02",
    "bug_id": "bug_is_base_aligned_div_by_zero",
    "github_issue": 50,
    "category": "crash",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_memory.ml:584-585",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "exit 125, Unexpected error (Division_by_zero) in is_aligned_by"
})

rc, log = read("bmem03")
repro = (rc == 0) and ("res_strlen" in log) and ("{0}" in log) and ("&a[2]" in log) and ("&a[3]" not in log)
results.append({
    "defect_id": "BMEM-03",
    "bug_id": "bug_string_read_exact_char_truncate",
    "github_issue": 51,
    "category": "soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_string.ml:66-68",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "res_strlen={0}, res_strnlen={0}, res_strchr={&a[2]}, res_memchr={&a[2]}; drops len=3 and &a[3]"
})

rc, log = read("bmem04")
repro = (rc == 0) and final_value(log, "res_strchr") == "{0}" and final_value(log, "res_memchr") == "{0}" and final_value(log, "__retres") == "{0}"
results.append({
    "defect_id": "BMEM-04",
    "bug_id": "bug_string_return_pointer_null_overwrite",
    "github_issue": 52,
    "category": "soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_string.ml:298",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "res_strchr={0}, res_memchr={0}, __retres={0} with 0 alarms; erases 0x100 (256)"
})

rc, log = read("bmem05")
repro = ("strchr_v_top: CRASH" in log) and ("Error_Top" in log) and ("wcschr_v_top: CRASH" in log)
results.append({
    "defect_id": "BMEM-05",
    "bug_id": "bug_string_return_top_crash",
    "github_issue": 53,
    "category": "crash",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_string.ml:302-305,382-383",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "strchr_v_top and wcschr_v_top raise uncaught Abstract_interp.Error_Top in return_top"
})

rc, log = read("bmem06")
repro = (rc == 0) and ("dangling_pointer" in log) and ("invalid" in log) and ("ESCAPINGADDR" in log)
results.append({
    "defect_id": "BMEM-06",
    "bug_id": "bug_vla_free_strong_on_weak_base",
    "github_issue": 54,
    "category": "soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_malloc.ml:665",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "v in ESCAPINGADDR, false invalid dangling_pointer alarm, dead code after helper(n)"
})

rc, log = read("bmem07")
repro = (rc == 0) and ("13 statements reached (out of 15)" in log) and final_value(log, "res") == "{0}"
results.append({
    "defect_id": "BMEM-07",
    "bug_id": "bug_realloc_imprecise_loses_data",
    "github_issue": 55,
    "category": "soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_malloc.ml:806-810",
    "exit_code": rc,
    "reproduced": repro,
    "observed": "res={0}, __retres={0}, 13/15 statements reached (post-realloc success branch is dead code)"
})

rc64, log64 = read("bmem08_64")
rc32, log32 = read("bmem08_32")
repro = (rc64 == 125) and ("Not_representable" in log64) and (rc32 == 0) and ("is_null" in log32) and ("{0}" in log32)
results.append({
    "defect_id": "BMEM-08",
    "bug_id": "bug_calloc_reallocarray_off_by_one_max_bytes",
    "github_issue": 56,
    "category": "crash_and_soundness",
    "upstream_location": "src/plugins/eva/domains/cvalue/builtins_malloc.ml:502-503",
    "exit_code": rc64,
    "exit_code_32": rc32,
    "reproduced": repro,
    "observed": "x86_64 exit 125 Cil.Not_representable; x86_32 -eva-no-alloc-returns-null yields is_null={0} with 0 warnings"
})

all_reproduced = all(r["reproduced"] for r in results)
summary = {
    "schema_version": 1,
    "frama_c_version": fc_ver,
    "total_defects": len(results),
    "reproduced_count": sum(1 for r in results if r["reproduced"]),
    "all_reproduced": all_reproduced,
    "defects": results
}
out_json.parent.mkdir(parents=True, exist_ok=True)
out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print(f"[live] {summary['reproduced_count']}/{summary['total_defects']} defects reproduced live on Frama-C {fc_ver}")
for r in results:
    status = "REPRODUCED" if r["reproduced"] else "FAILED"
    print(f"  {r['defect_id']} (#{r['github_issue']}, {r['category']}): {status}")
sys.exit(0 if all_reproduced else 1)
PYEOF
