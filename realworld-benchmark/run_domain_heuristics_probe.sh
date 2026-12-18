#!/usr/bin/env bash
# Offline probe runner for Frama-C/Eva verified-domain & partitioning heuristics
# inside --network=none containers (framac-realworld-corpus:local,
# framac-verker-corpus:local, or framac-dropin-src:local).
#
# Usage (inside container):
#   run_domain_heuristics_probe.sh <realworld-benchmark dir> <output json path> [mode]
#
# Modes:
#   standard            (default) Heurix Table 4 multidim reproduction (gnugo, stmr)
#                       + cost-aware decremental domain sweep on 6 OSCS targets.
#   verker-sparse       VerKer bitwise/mem/string sparse-label + partitioning probe
#                       inside framac-verker-corpus:local (project_id="verker_linux").
#   repo-sparse         Crypto case studies (aes128, sha3_kdf, mlkem1024, ecgdsa, p384),
#                       bitwise/sign oracles, and taint-annotation-aware live probes.
#   partitioning-probe  Joint domain-conditioned partitioning (slevel/unroll/split)
#                       probe on representative corpus targets.
#
# Optional environment overrides:
#   REPO_ROOT           Repository root for repo-sparse mode (default: parent of BENCH_DIR)
#   VERKER_DIR          VerKer root inside container (default: /home/opam/corpus/verker)
#   DOMAIN_MODE         "verified" (default for sparse/partitioning) or "vanilla"
#   COST_WEIGHT         Cost penalty alarms/sec (default: 0.1)
#   DUMP_GRAPH          "1" to pass -verified-heuristic-dump-graph (default: "0")
#   MAX_WALL_S          Per-probe wall-time budget in seconds (default: 60)
set -uo pipefail

BENCH_DIR="$(cd "${1:?realworld-benchmark dir}" && pwd)"
OUT_JSON="${2:?output json path}"
PROBE_MODE="${3:-standard}"
if [ "${PROBE_MODE}" = "--mode" ]; then
  PROBE_MODE="${4:-standard}"
fi

WORK_DIR="$(mktemp -d /tmp/heurix_probe.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

MANIFEST="${BENCH_DIR}/corpus_manifest.json"
VERKER_MANIFEST="${BENCH_DIR}/verker_manifest.json"
ANALYZER="${BENCH_DIR}/analyze_bench.py"
REPO_ROOT="${REPO_ROOT:-$(cd "${BENCH_DIR}/.." && pwd)}"
VERKER_DIR="${VERKER_DIR:-/home/opam/corpus/verker}"
DOMAIN_MODE="${DOMAIN_MODE:-verified}"
COST_WEIGHT="${COST_WEIGHT:-0.1}"
DUMP_GRAPH="${DUMP_GRAPH:-0}"
MAX_WALL_S="${MAX_WALL_S:-60}"

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

SHARE_PATH="$(frama-c -print-share-path)"
FC_VERSION="$(frama-c -version | head -n 1)"
FC_COMMIT=""
if [ -d /home/opam/frama-c/.git ]; then
  FC_COMMIT="$(git -C /home/opam/frama-c log -1 --format=%H)"
fi

echo "[probe] mode=${PROBE_MODE} Frama-C=${FC_VERSION} (commit: ${FC_COMMIT:-unknown})"

if [ "${PROBE_MODE}" = "verker-sparse" ] || [ "${PROBE_MODE}" = "repo-sparse" ] || [ "${PROBE_MODE}" = "partitioning-probe" ]; then
  mkdir -p "$(dirname "${OUT_JSON}")"
  python3 - \
    "${PROBE_MODE}" \
    "${BENCH_DIR}" \
    "${REPO_ROOT}" \
    "${VERKER_MANIFEST}" \
    "${VERKER_DIR}" \
    "${MANIFEST}" \
    "${WORK_DIR}" \
    "${OUT_JSON}" \
    "${DOMAIN_MODE}" \
    "${COST_WEIGHT}" \
    "${DUMP_GRAPH}" \
    "${MAX_WALL_S}" \
    "${FC_VERSION}" \
    "${FC_COMMIT}" <<'PYEOF'
import json
import pathlib
import subprocess
import sys
import time

(
    probe_mode,
    bench_dir_s,
    repo_root_s,
    verker_manifest_s,
    verker_dir_s,
    corpus_manifest_s,
    work_dir_s,
    out_json_s,
    domain_mode,
    cost_weight_s,
    dump_graph_s,
    max_wall_s_s,
    fc_version,
    fc_commit,
) = sys.argv[1:]

bench_dir = pathlib.Path(bench_dir_s)
repo_root = pathlib.Path(repo_root_s)
work_dir = pathlib.Path(work_dir_s)
out_path = pathlib.Path(out_json_s)
cost_weight = float(cost_weight_s)
dump_graph = dump_graph_s == "1"
max_wall_s = float(max_wall_s_s)

sys.path.insert(0, str(bench_dir))
import analyze_bench  # noqa: E402
from domain_heuristics import (  # noqa: E402
    CANDIDATE_DOMAINS,
    DomainEvalRecord,
    FunctionDomainLabel,
    PartitioningAction,
    PerFunctionLabelingResult,
    build_feature_dump_command,
    build_sparse_label_expansion_manifest,
    build_training_dataset,
    build_verker_sparse_label_manifest,
    canonical_domain_subset,
    canonical_project_id,
    export_training_dataset,
    format_eva_domains_flag,
    format_eva_domains_function_flag,
    format_eva_partitioning_flags,
    has_taint_annotations,
    label_target_per_function,
    parse_eva_alarms_by_function,
    parse_taint_report_statuses,
    should_accept_taint_activation,
)


def _run_fc(cmd: list[str], cwd: str, timeout_s: int) -> tuple[int, str, str, float, bool]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
        return proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0, False
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return 124, out, err, time.monotonic() - t0, True


def _resolve_target_cmd(tgt: dict, root: pathlib.Path) -> tuple[list[str], str]:
    workdir_raw = str(tgt["workdir"])
    cwd_path = pathlib.Path(workdir_raw)
    if not cwd_path.is_absolute():
        cwd_path = (root / cwd_path).resolve()
    args = ["frama-c", "-no-unicode", "-machdep", str(tgt.get("machdep", "x86_64"))]
    cpp_extra = str(tgt.get("cpp_extra_args", "")).strip()
    if cpp_extra:
        args.append(f"-cpp-extra-args={cpp_extra}")
    for flag in tgt.get("fc_flags", ()):
        args.append(str(flag))
    for src in tgt.get("sources_files", ()):
        sp = pathlib.Path(str(src))
        if not sp.is_absolute():
            sp = (root / sp).resolve()
        args.append(str(sp))
    return args, str(cwd_path)


def _eval_eva_cmd(
    base_cmd: list[str],
    cwd: str,
    domains_arg: str,
    extra_eva_flags: list[str],
    timeout_s: int,
    canon_domains: tuple[str, ...],
) -> tuple[DomainEvalRecord, str]:
    cmd = [*base_cmd, "-eva", "-eva-domains", domains_arg, *extra_eva_flags]
    rc, out, err, wall_s, timed_out = _run_fc(cmd, cwd, timeout_s)
    combined = out + "\n" + err
    alarms = combined.count("[eva:alarm]")
    stmts_reached = None
    stmts_total = None
    for line in combined.splitlines():
        if "statements analyzed" in line:
            parts = line.replace("(", " ").replace(")", " ").replace("/", " ").split()
            nums = [int(p) for p in parts if p.isdigit()]
            if len(nums) >= 2:
                stmts_reached, stmts_total = nums[0], nums[1]
    exc_cls, exc_excerpt = analyze_bench.classify_exception(out, err, rc)
    rec = DomainEvalRecord(
        domains=canon_domains,
        exit_code=rc,
        timed_out=timed_out,
        wall_s=wall_s,
        rss_mib=None,
        alarms_total=alarms,
        sure_alarms=0,
        statements_reached=stmts_reached,
        statements_total=stmts_total,
        exception_class=exc_cls,
        exception_excerpt=exc_excerpt,
    )
    return rec, combined


if probe_mode == "verker-sparse":
    manifest = build_verker_sparse_label_manifest(
        verker_manifest_s,
        verker_dir=verker_dir_s,
        include_wp_hard=True,
        timeout_seconds=int(max_wall_s),
    )
    targets = manifest["targets"]
    resolve_root = pathlib.Path(verker_dir_s)
elif probe_mode == "repo-sparse":
    manifest = build_sparse_label_expansion_manifest(
        repo_root,
        include_verker=False,
        include_case_studies=True,
        include_probes=True,
        timeout_seconds=int(max_wall_s),
    )
    targets = manifest["targets"]
    resolve_root = repo_root
else:
    raw_corpus = analyze_bench.load_manifest(pathlib.Path(corpus_manifest_s))
    want = {"oscs_2048", "oscs_khash", "oscs_qlz", "oscs_jsmn", "musl_string", "tweetnacl_crypto"}
    targets = [t for t in raw_corpus["targets"] if str(t["id"]) in want]
    resolve_root = bench_dir

feature_payloads: dict[str, dict] = {}
labeling_results: dict[str, PerFunctionLabelingResult] = {}
probe_summaries: list[dict] = []

for tgt in targets:
    tid = str(tgt["id"])
    pid = canonical_project_id(
        tid,
        family=str(tgt.get("family", "")),
        explicit_project_id=str(tgt.get("project_id", "")) or None,
    )
    timeout_s = int(min(int(tgt.get("timeout_seconds", 60)), max_wall_s))
    if probe_mode == "partitioning-probe":
        base_args, cwd = analyze_bench.build_base_args(tgt, str(bench_dir))
        base_cmd = ["frama-c", *base_args]
    else:
        base_cmd, cwd = _resolve_target_cmd(tgt, resolve_root)

    feat_json = work_dir / f"{tid}_features.json"
    dump_cmd = build_feature_dump_command(base_cmd, feat_json, include_graph=dump_graph)
    d_rc, _, d_err, _, _ = _run_fc(dump_cmd, cwd, timeout_s)
    if d_rc != 0 or not feat_json.is_file():
        probe_summaries.append({"target_id": tid, "project_id": pid, "status": "feature_dump_failed", "rc": d_rc, "stderr_tail": d_err[-240:]})
        continue

    feat_payload = json.loads(feat_json.read_text(encoding="utf-8"))
    feature_payloads[tid] = feat_payload

    if str(tgt.get("labeling_mode", "rte_alarms")) == "taint_assertion":
        src_texts = []
        for src in tgt.get("sources_files", ()):
            sp = pathlib.Path(str(src))
            if not sp.is_absolute():
                sp = (resolve_root / sp).resolve()
            if sp.is_file():
                src_texts.append(sp.read_text(encoding="utf-8", errors="replace"))
        has_annot = any(has_taint_annotations(txt) for txt in src_texts)
        base_rec, base_log = _eval_eva_cmd(base_cmd, cwd, "cvalue", ["-then", "-report"], timeout_s, ("cvalue",))
        taint_dom = format_eva_domains_flag(("taint",), domain_mode)
        taint_rec, taint_log = _eval_eva_cmd(
            base_cmd, cwd, taint_dom, ["-then", "-report"], timeout_s, ("cvalue", "taint")
        )
        c_stat = parse_taint_report_statuses(base_log)
        t_stat = parse_taint_report_statuses(taint_log)
        accepted, reason = should_accept_taint_activation(
            c_stat,
            t_stat,
            has_taint_annot=has_annot,
            trial_succeeded=taint_rec.succeeded,
            trial_wall_s=taint_rec.wall_s,
            max_wall_s=max_wall_s,
        )
        fn_labels = []
        for fn in feat_payload.get("functions", ()):
            fname = str(fn.get("name", ""))
            if not fname:
                continue
            sel = ("taint",) if (accepted and bool(fn.get("is_entry_point", False))) else ()
            fn_labels.append(
                FunctionDomainLabel(
                    target_id=tid,
                    project_id=pid,
                    function_name=fname,
                    selected_domains=sel,
                    domain_labels={d: (1 if d in sel else 0) for d in CANDIDATE_DOMAINS},
                    baseline_alarms=base_rec.alarms_total,
                    final_alarms=taint_rec.alarms_total if sel else base_rec.alarms_total,
                    baseline_wall_s=base_rec.wall_s,
                    final_wall_s=taint_rec.wall_s if sel else base_rec.wall_s,
                    callgraph_hop=0,
                )
            )
        labeling_results[tid] = PerFunctionLabelingResult(
            target_id=tid,
            project_id=pid,
            baseline_record=base_rec,
            final_record=taint_rec if accepted else base_rec,
            selected_assignments={fl.function_name: fl.selected_domains for fl in fn_labels if fl.selected_domains},
            function_labels=tuple(fn_labels),
            anomalies=(),
            eva_domains_function_flag=format_eva_domains_function_flag(
                {fl.function_name: fl.selected_domains for fl in fn_labels if fl.selected_domains}, mode=domain_mode
            ),
        )
        probe_summaries.append(
            {
                "target_id": tid,
                "project_id": pid,
                "labeling_mode": "taint_assertion",
                "taint_accepted": accepted,
                "reason": reason,
                "cvalue_statuses": c_stat,
                "taint_statuses": t_stat,
            }
        )
        continue

    base_rec, base_log = _eval_eva_cmd(base_cmd, cwd, "cvalue", [], timeout_s, ("cvalue",))
    if not base_rec.succeeded:
        probe_summaries.append({"target_id": tid, "project_id": pid, "status": "baseline_failed", "rc": base_rec.exit_code})
        continue

    alarms_by_fn = parse_eva_alarms_by_function(base_log)

    def _eval_assign(assign: dict[str, tuple[str, ...]]) -> DomainEvalRecord:
        if not assign:
            return base_rec
        flag = format_eva_domains_function_flag(assign, mode=domain_mode)
        extra = ["-eva-domains-function", flag] if flag else []
        doms = canonical_domain_subset([d for ds in assign.values() for d in ds])
        rec, _ = _eval_eva_cmd(base_cmd, cwd, "cvalue", extra, timeout_s, doms)
        return rec

    def _eval_part(assign: dict[str, tuple[str, ...]], parts: dict[str, PartitioningAction]) -> DomainEvalRecord:
        flag = format_eva_domains_function_flag(assign, mode=domain_mode)
        extra: list[str] = ["-eva-domains-function", flag] if flag else []
        slevel_map = {fn: act.slevel_value for fn, act in parts.items() if act.slevel_value > 0}
        max_unroll = max((act.unroll_value for act in parts.values()), default=0)
        any_split = any(act.split_enabled == 1 for act in parts.values())
        extra.extend(
            format_eva_partitioning_flags(
                slevel_map,
                auto_loop_unroll=(max_unroll if max_unroll > 0 else None),
                split_return_auto=any_split,
            )
        )
        doms = canonical_domain_subset([d for ds in assign.values() for d in ds])
        rec, _ = _eval_eva_cmd(base_cmd, cwd, "cvalue", extra, timeout_s, doms)
        return rec

    cand_hints = tuple(tgt.get("sparse_domain_hints", ()))
    cands = cand_hints if (probe_mode in ("verker-sparse", "repo-sparse") and cand_hints) else CANDIDATE_DOMAINS
    res = label_target_per_function(
        target_id=tid,
        project_id=pid,
        feature_payload=feat_payload,
        baseline_alarms_by_func=alarms_by_fn,
        eval_assignment_fn=_eval_assign,
        candidates=cands,
        mode=domain_mode,
        max_wall_s=max_wall_s,
        cost_weight=cost_weight,
        guard_coverage=True,
        max_functions=12,
        eval_partitioning_fn=_eval_part,
    )
    labeling_results[tid] = res
    probe_summaries.append(
        {
            "target_id": tid,
            "project_id": pid,
            "status": "ok",
            "baseline_alarms": res.baseline_record.alarms_total,
            "final_alarms": res.final_record.alarms_total,
            "selected_assignments": {k: list(v) for k, v in res.selected_assignments.items()},
            "selected_partitioning": {k: v.to_dict() for k, v in res.selected_partitioning.items()},
        }
    )

dataset = build_training_dataset(feature_payloads, labeling_results)
dataset["metadata"] = {
    "probe_mode": probe_mode,
    "framac_version": fc_version,
    "framac_commit": fc_commit,
    "domain_mode": domain_mode,
    "network_mode": "none",
    "target_count": len(targets),
    "probe_summaries": probe_summaries,
}
export_training_dataset(dataset, out_path)
print(f"[probe] wrote {probe_mode} v2.0 dataset ({dataset['sample_count']} samples) to {out_path}", flush=True)
PYEOF
  exit 0
fi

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
