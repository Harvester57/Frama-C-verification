#!/usr/bin/env bash
# Reproducible offline real-world C benchmark campaign comparing vanilla
# Frama-C 35.0~~dev against frama-c-verified (Unified Drop-in v4 overlay or
# Unified Drop-in v5 + Stage B/C fork with built-in Eva domains) inside
# framac-realworld-corpus:local (--network=none).
#
# Usage (inside container):
#   run_realworld_bench.sh <Frama-C-Verification root> <output dir>
#
# Environment overrides:
#   BENCH_JOBS=2              Parallel workers during timed runs (default 2 on 32-core host)
#   BENCH_REPS=""             Optional explicit repetition count override (default: 3, or 2 if >60s)
#   BENCH_SKIP_ABLATION=0     Set to 1 to skip per-domain hotspot ablations
#   FRAMAC_VANILLA_SRC=""     Optional vanilla Frama-C source tree to build (--release) before vanilla phase
#   FRAMAC_VERIFIED_SRC=""    Optional frama-c-verified fork source tree (Unified v5 + Stage B/C built-in Eva)
#   BENCH_VANILLA_COMMIT=""   Optional explicit vanilla commit SHA for report metadata
#   BENCH_VERIFIED_COMMIT=""  Optional explicit verified commit SHA for report metadata
#   BENCH_VERIFIED_DROPIN=""  Optional explicit verified description for report metadata
#   BENCH_REPORT_NAME="realworld_bench_report.json"  Output JSON filename inside <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="$(mkdir -p "${2:?output dir}" && cd "${2}" && pwd)"

BENCH_DIR="${ROOT}/realworld-benchmark"
MANIFEST="${BENCH_DIR}/corpus_manifest.json"
ANALYZER="${BENCH_DIR}/analyze_bench.py"

KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"

BENCH_JOBS="${BENCH_JOBS:-2}"
BENCH_REPS="${BENCH_REPS:-}"
BENCH_SKIP_ABLATION="${BENCH_SKIP_ABLATION:-0}"
FRAMAC_VANILLA_SRC="${FRAMAC_VANILLA_SRC:-}"
FRAMAC_VERIFIED_SRC="${FRAMAC_VERIFIED_SRC:-}"
BENCH_VANILLA_COMMIT="${BENCH_VANILLA_COMMIT:-}"
BENCH_VERIFIED_COMMIT="${BENCH_VERIFIED_COMMIT:-}"
BENCH_VERIFIED_DROPIN="${BENCH_VERIFIED_DROPIN:-}"
BENCH_REPORT_NAME="${BENCH_REPORT_NAME:-realworld_bench_report.json}"

fail() { echo "[realworld-bench] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 0. Verify corpus integrity & generate deterministic SQLite 3.47.2 core slice
# ---------------------------------------------------------------------------
[ -d /home/opam/corpus/oscs ] || fail "missing /home/opam/corpus (must run inside framac-realworld-corpus:local)"
mkdir -p /tmp/sqlite_gen
python3 "${BENCH_DIR}/harnesses/sqlite/build_sqlite_slice.py" \
  /home/opam/corpus/sqlite/sqlite3.c /tmp/sqlite_gen/sqlite_core_slice.c \
  || fail "failed to build SQLite core slice"

# Build common CLI flags for analyze_bench.py
EXTRA_ARGS=(--jobs "${BENCH_JOBS}")
if [ -n "${BENCH_REPS}" ]; then
  EXTRA_ARGS+=(--reps "${BENCH_REPS}")
fi
if [ "${BENCH_SKIP_ABLATION}" != "1" ]; then
  EXTRA_ARGS+=(--with-ablation)
fi

# ---------------------------------------------------------------------------
# 1. Vanilla Frama-C 35.0~~dev phase
# ---------------------------------------------------------------------------
VAN="${OUT}/vanilla"
mkdir -p "${VAN}/plug"
if [ -n "${FRAMAC_VANILLA_SRC}" ]; then
  echo "[realworld-bench] building and installing vanilla Frama-C from ${FRAMAC_VANILLA_SRC}"
  sv=$(date +%s.%N)
  (cd "${FRAMAC_VANILLA_SRC}" && opam exec -- dune build --release @install) > "${OUT}/vanilla_build.log" 2>&1 \
    || fail "vanilla dune build failed"
  (cd "${FRAMAC_VANILLA_SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    > "${OUT}/vanilla_install.log" 2>&1 || fail "vanilla dune install failed"
  ev=$(date +%s.%N)
  python3 -c "print(round(${ev} - ${sv}, 3))" > "${OUT}/vanilla_build_seconds.txt"
  echo "[realworld-bench] vanilla build + install took $(cat "${OUT}/vanilla_build_seconds.txt")s"
fi
echo "[realworld-bench] === VANILLA PHASE: $(frama-c -version) ==="
frama-c -version > "${VAN}/version.txt"
if [ -n "${BENCH_VANILLA_COMMIT}" ]; then
  echo "${BENCH_VANILLA_COMMIT}" > "${VAN}/commit.txt"
elif [ -d "${SRC}/.git" ]; then
  git -C "${SRC}" log -1 --format=%H > "${VAN}/commit.txt"
fi

# Build dropin_profile.cmxs symmetrically against vanilla Frama-C
(
  tmp_p="$(mktemp -d /tmp/van_prof.XXXXXX)"
  cp "${EVA_DIR}/common/dropin_profile.ml" "${tmp_p}/"
  cd "${tmp_p}"
  ocamlfind ocamlopt -package frama-c.kernel -shared dropin_profile.ml -o "${VAN}/plug/dropin_profile.cmxs"
  rm -rf "${tmp_p}"
) > "${VAN}/profile-build.log" 2>&1 || fail "vanilla dropin_profile.cmxs build failed"

# Collect exact CIL metrics for all corpus targets
python3 "${ANALYZER}" metrics "${MANIFEST}" "${BENCH_DIR}" "${OUT}/corpus_metrics.json" \
  || fail "corpus metrics collection failed"

python3 "${ANALYZER}" run-phase vanilla "${MANIFEST}" "${BENCH_DIR}" "${VAN}/plug" "${VAN}" \
  "${EXTRA_ARGS[@]}" \
  || fail "vanilla benchmark phase failed"

# ---------------------------------------------------------------------------
# 2. Build & Install Verified Frama-C (fork v5+Stage B/C or legacy v4 overlay)
# ---------------------------------------------------------------------------
VER="${OUT}/verified"
mkdir -p "${VER}/oplug"
VER_PHASE_ARGS=("${EXTRA_ARGS[@]}")

if [ -n "${FRAMAC_VERIFIED_SRC}" ]; then
  echo "[realworld-bench] === BUILDING VERIFIED FORK (UNIFIED V5 + STAGE B/C) ==="
  s=$(date +%s.%N)
  (cd "${FRAMAC_VERIFIED_SRC}" && opam exec -- dune build --release @install) > "${OUT}/build.log" 2>&1 \
    || fail "verified fork dune build failed"
  (cd "${FRAMAC_VERIFIED_SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    > "${OUT}/install.log" 2>&1 || fail "verified fork dune install failed"
  e=$(date +%s.%N)
  python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
  echo "[realworld-bench] verified fork build + install took $(cat "${OUT}/build_seconds.txt")s"

  echo "[realworld-bench] === VERIFIED FORK PHASE: $(frama-c -version) ==="
  frama-c -version > "${VER}/version.txt"
  if [ -n "${BENCH_VERIFIED_COMMIT}" ]; then
    echo "${BENCH_VERIFIED_COMMIT}" > "${VER}/commit.txt"
  fi

  # Build dropin_profile.cmxs symmetrically against verified Frama-C
  (
    tmp_p="$(mktemp -d /tmp/ver_prof.XXXXXX)"
    cp "${EVA_DIR}/common/dropin_profile.ml" "${tmp_p}/"
    cd "${tmp_p}"
    ocamlfind ocamlopt -package frama-c.kernel -shared dropin_profile.ml -o "${VER}/oplug/dropin_profile.cmxs"
    rm -rf "${tmp_p}"
  ) > "${VER}/profile-build.log" 2>&1 || fail "verified dropin_profile.cmxs build failed"

  # Sanity-check all 8 built-in verified Eva domains register without -load-module
  frama-c -no-unicode -eva-domains help > "${VER}/domains_help.txt" 2>&1 \
    || fail "verified built-in 8-domain check failed"
  for d in verified-sign verified-equality verified-taint verified-symbolic-locs verified-octagon verified-gauges verified-bitwise verified-multidim; do
    grep -q "${d}" "${VER}/domains_help.txt" || fail "built-in domain ${d} not registered"
  done
  echo "[realworld-bench] all 8 built-in verified Eva domains registered cleanly"
  VER_PHASE_ARGS+=(--builtin-eva-domains)
else
  echo "[realworld-bench] === APPLYING UNIFIED DROP-IN V4 ==="
  bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
    > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
  bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
    > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
  bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
    > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
  bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
    > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"

  echo "[realworld-bench] rebuilding and installing Unified Drop-in v4"
  s=$(date +%s.%N)
  (cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
    || fail "unified v4 dune build failed"
  (cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    > "${OUT}/install.log" 2>&1 || fail "unified v4 dune install failed"
  e=$(date +%s.%N)
  python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
  echo "[realworld-bench] rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

  echo "[realworld-bench] === VERIFIED V4 PHASE: $(frama-c -version) ==="
  frama-c -version > "${VER}/version.txt"
  git -C "${SRC}" log -1 --format=%H > "${VER}/commit.txt"

  DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
    bash "${EVA_DIR}/build.sh" "${ROOT}" "${VER}/oplug" \
    > "${VER}/plugin-build.log" 2>&1 || fail "verified non-overlay plugins build failed"
  bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${VER}/oplug" \
    > "${VER}/overlay-build.log" 2>&1 || fail "verified overlay plugin build failed"

  # Sanity-check all 8 verified Eva domains register together
  frama-c -no-unicode -load-module \
    "${VER}/oplug/dropin_profile.cmxs,${VER}/oplug/dropin_common.cmxs,${VER}/oplug/verified_sign.cmxs,${VER}/oplug/verified_equality.cmxs,${VER}/oplug/verified_taint.cmxs,${VER}/oplug/verified_symbolic_locs.cmxs,${VER}/oplug/verified_octagon.cmxs,${VER}/oplug/verified_gauges.cmxs,${VER}/oplug/verified_bitwise.cmxs,${VER}/oplug/verified_multidim.cmxs" \
    -eva-domains help > "${VER}/domains_help.txt" 2>&1 || fail "verified 8-plugin dynlink check failed"
  for d in verified-sign verified-equality verified-taint verified-symbolic-locs verified-octagon verified-gauges verified-bitwise verified-multidim; do
    grep -q "${d}" "${VER}/domains_help.txt" || fail "domain ${d} not registered"
  done
  echo "[realworld-bench] all 8 verified Eva plugins dynlinked cleanly"
fi

# ---------------------------------------------------------------------------
# 3. Verified benchmark phase
# ---------------------------------------------------------------------------
python3 "${ANALYZER}" run-phase verified "${MANIFEST}" "${BENCH_DIR}" "${VER}/oplug" "${VER}" \
  "${VER_PHASE_ARGS[@]}" \
  || fail "verified benchmark phase failed"

# ---------------------------------------------------------------------------
# 4. Head-to-head comparison & structured report emission
# ---------------------------------------------------------------------------
COMPARE_ARGS=(
  --metrics-json "${OUT}/corpus_metrics.json"
  --build-seconds-file "${OUT}/build_seconds.txt"
)
if [ -n "${BENCH_VANILLA_COMMIT}" ]; then
  COMPARE_ARGS+=(--framac-commit "${BENCH_VANILLA_COMMIT}")
fi
if [ -n "${BENCH_VERIFIED_COMMIT}" ]; then
  COMPARE_ARGS+=(--verified-commit "${BENCH_VERIFIED_COMMIT}")
fi
if [ -n "${BENCH_VERIFIED_DROPIN}" ]; then
  COMPARE_ARGS+=(--verified-dropin "${BENCH_VERIFIED_DROPIN}")
fi

python3 "${ANALYZER}" compare \
  "${MANIFEST}" "${VAN}" "${VER}" "${OUT}/${BENCH_REPORT_NAME}" \
  "${COMPARE_ARGS[@]}" \
  || fail "compare phase failed"

echo "[realworld-bench] COMPLETE: ${OUT}/${BENCH_REPORT_NAME}"
