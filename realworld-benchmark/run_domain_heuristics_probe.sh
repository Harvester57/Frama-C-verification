#!/usr/bin/env bash
# Offline probe reproducing Heurix Table 4 multidim failures on OSCS (gnugo, stmr)
# and executing a cost-aware decremental domain sweep + anomaly check on a fast
# representative OSCS subset inside framac-realworld-corpus:local (--network=none).
#
# Usage (inside container):
#   run_domain_heuristics_probe.sh <realworld-benchmark dir> <output json path>
set -uo pipefail

BENCH_DIR="$(cd "${1:?realworld-benchmark dir}" && pwd)"
OUT_JSON="${2:?output json path}"
WORK_DIR="$(mktemp -d /tmp/heurix_probe.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

MANIFEST="${BENCH_DIR}/corpus_manifest.json"
ANALYZER="${BENCH_DIR}/analyze_bench.py"
SHARE_PATH="$(frama-c -print-share-path)"
FC_VERSION="$(frama-c -version | head -n 1)"
FC_COMMIT=""
if [ -d /home/opam/frama-c/.git ]; then
  FC_COMMIT="$(git -C /home/opam/frama-c log -1 --format=%H)"
fi

echo "[probe] Frama-C version: ${FC_VERSION} (commit: ${FC_COMMIT:-unknown})"

# ---------------------------------------------------------------------------
# 1. Build temporary probe manifest for OSCS gnugo and stmr (Heurix Table 4)
# ---------------------------------------------------------------------------
PROBE_MANIFEST="${WORK_DIR}/gnugo_stmr_manifest.json"
python3 - "${PROBE_MANIFEST}" "${SHARE_PATH}" <<'PYEOF'
import json
import pathlib
import sys

out_path = pathlib.Path(sys.argv[1])
share = sys.argv[2]

manifest = {
    "schema_version": "1.0",
    "docker_image": "framac-realworld-corpus:local",
    "targets": [
        {
            "id": "oscs_gnugo",
            "family": "oscs",
            "workdir": "/home/opam/corpus/oscs/gnugo/.frama-c",
            "machdep": "x86_64",
            "cpp_extra_args": "-include __fc_stubs.h",
            "fc_flags": [
                "-add-symbolic-path=..:.",
                "-kernel-warn-key",
                "annot:missing-spec=abort",
                "-kernel-warn-key",
                "typing:implicit-function-declaration=abort",
                "-eva-warn-key",
                "builtins:missing-spec=abort",
            ],
            "sources_files": [
                f"{share}/libc/string.c",
                "../count.c",
                "../countlib.c",
                "../endgame.c",
                "../eval.c",
                "../exambord.c",
                "../findcolr.c",
                "../findnext.c",
                "../findopen.c",
                "../findpatn.c",
                "../findsavr.c",
                "../findwinr.c",
                "../fioe.c",
                "../genmove.c",
                "../getij.c",
                "../getmove.c",
                "../initmark.c",
                "../main.c",
                "../matchpat.c",
                "../opening.c",
                "../openregn.c",
                "../sethand.c",
                "../showbord.c",
                "../showinst.c",
                "../suicide.c",
            ],
            "timeout_seconds": 90,
        },
        {
            "id": "oscs_stmr",
            "family": "oscs",
            "workdir": "/home/opam/corpus/oscs/stmr/.frama-c",
            "machdep": "x86_64",
            "cpp_extra_args": "",
            "fc_flags": [
                "-add-symbolic-path=..:.",
                "-kernel-warn-key",
                "annot:missing-spec=abort",
                "-kernel-warn-key",
                "typing:implicit-function-declaration=abort",
                "-eva-warn-key",
                "builtins:missing-spec=abort",
            ],
            "sources_files": [
                "../stmr.c",
                "../test.c",
                f"{share}/libc/stdio.c",
                f"{share}/libc/string.c",
            ],
            "timeout_seconds": 90,
        },
    ],
}
out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
PYEOF

echo "[probe] Running Heurix Table 4 multidim reproduction on gnugo and stmr..."
GNUGO_STMR_JSON="${WORK_DIR}/gnugo_stmr_probe.json"
python3 - "${BENCH_DIR}" "${PROBE_MANIFEST}" "${WORK_DIR}/gs_work" "${GNUGO_STMR_JSON}" <<'PYEOF'
import json
import pathlib
import sys

bench_dir = pathlib.Path(sys.argv[1])
manifest_path = pathlib.Path(sys.argv[2])
work_dir = pathlib.Path(sys.argv[3])
out_path = pathlib.Path(sys.argv[4])

sys.path.insert(0, str(bench_dir))
import analyze_bench  # noqa: E402
from domain_heuristics import analyze_domain_sweep_anomalies  # noqa: E402

manifest = analyze_bench.load_manifest(manifest_path)
domain_configs = [
    ("cvalue",),
    ("cvalue", "multidim"),
    ("cvalue", "equality", "octagon", "gauges", "multidim"),
]

results = []
for tgt in manifest["targets"]:
    tid = str(tgt["id"])
    evals = []
    for doms in domain_configs:
        rec = analyze_bench.evaluate_domain_subset(
            "vanilla",
            tgt,
            doms,
            str(bench_dir),
            "",
            work_dir,
            timeout_s=int(tgt["timeout_seconds"]),
        )
        evals.append(rec)
        print(
            f"[gnugo-stmr] {tid:12s} {','.join(rec.domains):42s} "
            f"rc={rec.exit_code:3d} wall={rec.wall_s:6.2f}s alarms={rec.alarms_total:4d} "
            f"stmts={str(rec.statements_reached):6s} exc={rec.exception_class or '-'}",
            flush=True,
        )
        if rec.backtrace_top:
            for frame in rec.backtrace_top[:6]:
                print(f"    BT: {frame}", flush=True)
    anomalies = analyze_domain_sweep_anomalies(evals[0], evals[1:])
    results.append(
        {
            "target_id": tid,
            "evaluations": [r.to_dict() for r in evals],
            "anomalies": [a.to_dict() for a in anomalies],
        }
    )

out_path.write_text(json.dumps({"targets": results}, indent=2) + "\n", encoding="utf-8")
PYEOF

# ---------------------------------------------------------------------------
# 2. Cost-aware decremental domain sweep + anomaly check on fast OSCS subset
# ---------------------------------------------------------------------------
SWEEP_JSON="${WORK_DIR}/oscs_sweep.json"
echo "[probe] Running cost-aware decremental domain-sweep on representative OSCS targets..."
python3 "${ANALYZER}" domain-sweep vanilla "${MANIFEST}" "${BENCH_DIR}" "" "${SWEEP_JSON}" \
  --targets oscs_2048 oscs_khash oscs_genann oscs_qlz oscs_jsmn tweetnacl_crypto \
  --domains sign equality symbolic-locs taint octagon gauges bitwise multidim \
  --search-mode decremental \
  --timeout-s 60 \
  --cost-weight 0.1 \
  --with-singletons

# ---------------------------------------------------------------------------
# 3. Combine into unified probe report JSON
# ---------------------------------------------------------------------------
mkdir -p "$(dirname "${OUT_JSON}")"
python3 - "${GNUGO_STMR_JSON}" "${SWEEP_JSON}" "${OUT_JSON}" "${FC_VERSION}" "${FC_COMMIT}" <<'PYEOF'
import json
import pathlib
import sys

gs = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
sw = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
out_path = pathlib.Path(sys.argv[3])
fc_version = sys.argv[4]
fc_commit = sys.argv[5]

report = {
    "schema_version": "1.0",
    "kind": "domain_heuristics_probe_report",
    "metadata": {
        "docker_image": "framac-realworld-corpus:local",
        "framac_version": fc_version,
        "framac_commit": fc_commit,
        "mode": "vanilla",
        "network_mode": "none",
    },
    "heurix_table4_multidim_probe": gs,
    "representative_domain_sweep": sw,
}
out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print(f"[probe] wrote combined report to {out_path}", flush=True)
PYEOF
