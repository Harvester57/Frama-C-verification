#!/usr/bin/env bash
# Offline end-to-end validation of fix_198_and_adapters.patch (issue #198:
# verified-equality coop_eval returned Alarmset.none). Runs INSIDE a fresh
# framac-dropin-src:local container (Frama-C 35.0~~dev, git 438c6df4c2),
# started with --network=none:
#
#   validate_patch.sh <repo root copy> <out dir> [main|unified|all]
#
# <repo root copy> holds dropin-integration/, the *-verified/rocq/ cores used
# by build.sh and the kernel/engine patches, and eva-glue-verified/patches/.
# The unified harness (unified_patch/ of the unified-dropin worktree) is taken
# from <root>/dropin-integration/unified_patch or, if absent, from
# <root>/unified_patch_src; its committed baseline report is looked up at
# <root>/unified_dropin_report.baseline.json.
#
# Modes:
#   main     (default) a. BASELINE: copy of the unpatched tree, the 4 Track 1
#            plugins built by build.sh, the 54 Track 1 cases replayed;
#            b. PATCHED: patch applied to a second copy (git apply, else
#            patch -p1; must apply cleanly), plugins rebuilt, cases replayed;
#            c. witnesses/controls/live candidates N1, R4/N2 (witnesses/*.c)
#            and the upstream plugins/eva/tests using the equality domain,
#            baseline versus patched plugins.
#   unified  N3 on the stock kernel, then the unified 73-case harness
#            (run_unified_dropin.sh, PTESTS_REPS/BENCH_RUNS default 1) on the
#            PATCHED tree, which patches and reinstalls Frama-C in the
#            container, then N3 on the patched kernel. Run it in its own
#            container (it modifies the installed Frama-C).
#   all      main, then unified, in the same container.
# Every mode ends with validate_patch.py assemble, which writes
# <out dir>/patch_validation_report.json from the JSON files present.
#
# Exit code: 0 when the report status is "passed", 1 otherwise, 2 on harness
# failure.
set -uo pipefail

ROOT_IN="$(cd "${1:?repo root copy}" && pwd)"
OUT="${2:?out dir}"
MODE="${3:-main}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
eval "$(opam env 2>/dev/null)" || true

W=/tmp/vp
HELPER="${ROOT_IN}/eva-glue-verified/patches/validate_patch.py"
WITNESSES="${ROOT_IN}/eva-glue-verified/patches/witnesses"
PATCH_REL=eva-glue-verified/patches/fix_198_and_adapters.patch
ADAPTER_REL=dropin-integration/eva_plugins/verified_equality/verified_equality.ml
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"

fail() { echo "[validate] HARNESS FAILURE: $*" >&2; exit 2; }
log() { echo "[validate] $*"; }
t0=$(date +%s)
stamp() { echo "$1 $(( $(date +%s) - t0 ))" >> "${OUT}/${MODE}_times.txt"; }

# ---------------------------------------------------------------------------
# Writable copies: baseline (untouched) and patched
# ---------------------------------------------------------------------------
rm -rf "${W}"
mkdir -p "${W}"
cp -r "${ROOT_IN}" "${W}/base" || fail "copy baseline"
cp -r "${ROOT_IN}" "${W}/patched" || fail "copy patched"
rm -rf "${W}/base/.git" "${W}/patched/.git"

tool=none
check_log="${OUT}/${MODE}_apply_check.log"
if (cd "${W}/patched" && git apply --check -v "${PATCH_REL}") > "${check_log}" 2>&1; then
  (cd "${W}/patched" && git apply "${PATCH_REL}") >> "${check_log}" 2>&1 && tool=git-apply
elif (cd "${W}/patched" && patch -p1 --dry-run -s < "${PATCH_REL}") >> "${check_log}" 2>&1; then
  (cd "${W}/patched" && patch -p1 -s < "${PATCH_REL}") >> "${check_log}" 2>&1 && tool=patch-p1
fi
clean=false
[ "${tool}" != none ] && ! grep -qiE "rej|fuzz|offset|warning" "${check_log}" && clean=true
has_all=false
sed -n '/let coop_eval/,/let extract_expr/p' "${W}/patched/${ADAPTER_REL}" | grep -q "v, Alarmset.all" \
  && ! sed -n '/let coop_eval/,/let extract_expr/p' "${W}/patched/${ADAPTER_REL}" | grep -q "Alarmset.none" \
  && has_all=true
base_none=false
sed -n '/let coop_eval/,/let extract_expr/p' "${W}/base/${ADAPTER_REL}" | grep -q "v, Alarmset.none" && base_none=true
log "patch applied with ${tool}, clean=${clean}, patched coop_eval Alarmset.all=${has_all}, baseline Alarmset.none=${base_none}"
[ "${tool}" = none ] && fail "patch does not apply (see ${check_log})"

python3 - "${OUT}/${MODE}_environment.json" "${SRC}" <<'PY'
import json, subprocess, sys
def sh(c):
    return subprocess.run(c, shell=True, capture_output=True, text=True).stdout.strip()
json.dump({"version": sh("frama-c -version"), "git": sh("git -C %s log -1 --format=%%H" % sys.argv[2]),
           "binary": sh("command -v frama-c"), "ocaml": sh("ocamlfind ocamlopt -version")},
          open(sys.argv[1], "w"), indent=2)
PY
stamp setup

# ---------------------------------------------------------------------------
# main: baseline / patched builds, Track 1 replay, probes, upstream tests
# ---------------------------------------------------------------------------
run_main() {
  local side
  for side in base patched; do
    bash "${W}/${side}/dropin-integration/eva_plugins/build.sh" "${W}/${side}" "${W}/plug_${side}" \
      > "${OUT}/build_${side}.log" 2>&1 || fail "plugin build (${side}), see build_${side}.log"
    frama-c -load-module "${W}/plug_${side}/dropin_common.cmxs,${W}/plug_${side}/verified_sign.cmxs,${W}/plug_${side}/verified_equality.cmxs,${W}/plug_${side}/verified_taint.cmxs,${W}/plug_${side}/verified_symbolic_locs.cmxs" \
      -eva-domains help > "${OUT}/domains_${side}.txt" 2>&1 || fail "plugins do not load (${side})"
    for d in verified-sign verified-equality verified-taint verified-symbolic-locs; do
      grep -q "${d}" "${OUT}/domains_${side}.txt" || fail "${d} not registered (${side})"
    done
  done
  stamp builds
  local hb hp
  hb=$(sha256sum "${W}/plug_base/verified_equality.cmxs" | cut -d' ' -f1)
  hp=$(sha256sum "${W}/plug_patched/verified_equality.cmxs" | cut -d' ' -f1)
  [ "${hb}" = "${hp}" ] && fail "verified_equality.cmxs identical in baseline and patched builds"
  python3 - "${OUT}/apply.json" "${tool}" "${clean}" "${has_all}" "${base_none}" "${hb}" "${hp}" <<'PY'
import json, sys
o, tool, clean, has_all, base_none, hb, hp = sys.argv[1:]
json.dump({"tool": tool, "applies_cleanly": clean == "true", "patched_file_has_alarmset_all": has_all == "true",
           "baseline_file_has_alarmset_none": base_none == "true",
           "verified_equality_cmxs_sha256": {"baseline": hb, "patched": hp}}, open(o, "w"), indent=2)
PY
  cp "${OUT}/${MODE}_environment.json" "${OUT}/environment.json"

  for side in base patched; do
    local tag=baseline; [ "${side}" = patched ] && tag=patched
    timeout 3600 python3 "${W}/${side}/dropin-integration/eva_plugins/plugin_bench.py" replay \
      --plugins "${W}/plug_${side}" --cases "${W}/${side}/dropin-integration/reproducers" \
      --out "${OUT}/track1_${tag}.json" > "${OUT}/track1_${tag}.log" 2>&1
    log "track1 ${tag}: exit $? ($(grep -c 'verified ok' "${OUT}/track1_${tag}.log") verified ok lines)"
  done
  stamp track1

  mkdir -p "${W}/wit"
  cp "${WITNESSES}"/*.c "${W}/wit/"
  timeout 3600 python3 "${HELPER}" probes --plug-base "${W}/plug_base" --plug-patched "${W}/plug_patched" \
    --dir "${W}/wit" --out "${OUT}/probes.json" > "${OUT}/probes.log" 2>&1 || fail "probes (see probes.log)"
  stamp probes
  timeout 3600 python3 "${HELPER}" upstream --plug-base "${W}/plug_base" --plug-patched "${W}/plug_patched" \
    --src "${SRC}" --out "${OUT}/upstream.json" > "${OUT}/upstream.log" 2>&1 || fail "upstream tests (see upstream.log)"
  stamp upstream
}

# ---------------------------------------------------------------------------
# unified: N3 (stock kernel), unified harness on the patched tree, N3 again
# ---------------------------------------------------------------------------
run_unified() {
  local U="${W}/patched/dropin-integration/unified_patch"
  if [ ! -d "${U}" ]; then
    [ -d "${ROOT_IN}/unified_patch_src" ] || fail "no unified_patch/ available"
    cp -r "${ROOT_IN}/unified_patch_src" "${U}"
  fi
  rm -rf "${U}/__pycache__"
  # tool/clean info when run alone
  python3 - "${OUT}/uni_apply.json" "${tool}" "${clean}" "${has_all}" <<'PY'
import json, sys
o, tool, clean, has_all = sys.argv[1:]
json.dump({"tool": tool, "applies_cleanly": clean == "true", "patched_file_has_alarmset_all": has_all == "true"},
          open(o, "w"), indent=2)
PY
  cp "${OUT}/${MODE}_environment.json" "${OUT}/uni_environment.json"
  mkdir -p "${W}/wit3" "${W}/noplug"
  cp "${WITNESSES}"/live_n3*.c "${W}/wit3/"
  python3 "${HELPER}" probes --plug-base "${W}/noplug" --plug-patched "${W}/noplug" --only live_n3 \
    --dir "${W}/wit3" --out "${OUT}/n3_native.json" > "${OUT}/n3_native.log" 2>&1 || fail "N3 native"
  log "unified harness: start (PTESTS_REPS=${PTESTS_REPS:-1} BENCH_RUNS=${BENCH_RUNS:-1})"
  PTESTS_REPS="${PTESTS_REPS:-1}" BENCH_RUNS="${BENCH_RUNS:-1}" timeout "${UNIFIED_TIMEOUT:-5400}" \
    bash "${U}/run_unified_dropin.sh" "${W}/patched" "${OUT}/unified_run" > "${OUT}/unified_run.log" 2>&1
  local rc=$?
  echo "{\"exit\": ${rc}}" > "${OUT}/unified_exit.json"
  log "unified harness: exit ${rc}"
  stamp unified
  python3 "${HELPER}" probes --plug-base "${W}/noplug" --plug-patched "${W}/noplug" --only live_n3 \
    --dir "${W}/wit3" --out "${OUT}/n3_patched_kernel.json" > "${OUT}/n3_patched.log" 2>&1 || log "N3 patched kernel run failed"
  # keep the outputs light: the archived ptests results are not needed
  find "${OUT}/unified_run" -name '*-results.tgz' -delete 2>/dev/null || true
}

case "${MODE}" in
  main) run_main ;;
  unified) run_unified ;;
  all) run_main; run_unified ;;
  *) fail "unknown mode ${MODE}" ;;
esac

BASELINE_UNI="${ROOT_IN}/unified_dropin_report.baseline.json"
python3 "${HELPER}" assemble --out-dir "${OUT}" --baseline-unified "${BASELINE_UNI}" \
  --patch "${ROOT_IN}/${PATCH_REL}" --report "${OUT}/patch_validation_report.json" \
  --generated "${VALIDATE_GENERATED:-}"
rc=$?
stamp done
exit "${rc}"
