"""Host unit tests and offline Docker integration tests for traces-verified/."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_TRACES_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "traces_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "traces_core_rocq.mli"

CORE_V_FILES: tuple[str, ...] = (
    "TracesTypes.v",
    "TracesGraph.v",
    "TracesDomain.v",
    "TracesApi.v",
    "TracesCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

REQUIRED_TRACES_OPS: tuple[str, ...] = (
    # Constants and constructors (32)
    "api_node_start",
    "api_node_dumb",
    "api_msg_join",
    "api_msg_enter_loop",
    "api_msg_leave_loop",
    "api_msg_start_call",
    "api_msg_finalize_call",
    "api_msg_init_var",
    "api_msg_init_var_type",
    "api_msg_logic_assign",
    "api_msg_builtin",
    "api_msg_spec",
    "api_ev_assign",
    "api_ev_assume",
    "api_ev_enter_scope",
    "api_ev_leave_scope",
    "api_ev_call_declared",
    "api_ev_msg",
    "api_sk_global",
    "api_sk_formal",
    "api_sk_local",
    "api_sk_result",
    "api_tr_event",
    "api_tr_eps",
    "api_tr_loop",
    "api_lbase",
    "api_lopen_loop",
    "api_lunroll_loop",
    "api_mk_graph_state",
    "api_bs_bottom",
    "api_bs_fin",
    "api_bs_top",
    # Equality and state inspection (14)
    "api_event_eqb",
    "api_transition_eqb",
    "api_edge_eqb",
    "api_loops_eqb",
    "api_state_eqb",
    "api_is_bottom",
    "api_is_top",
    "api_is_declared_call",
    "api_state_start",
    "api_state_loops",
    "api_state_globals",
    "api_state_main_formals",
    "api_loops_current_node",
    "api_loops_current_graph",
    # Graph operations and executable trace acceptance (17)
    "api_graph_empty",
    "api_graph_singleton",
    "api_graph_add_edge",
    "api_graph_join",
    "api_graph_diff",
    "api_graph_is_included",
    "api_graph_succs",
    "api_graph_is_empty",
    "api_graph_max_node",
    "api_graph_shift",
    "api_graph_epsilon_path",
    "api_graph_reachable_nodes",
    "api_graph_prune",
    "api_join_path",
    "api_accepts_graph",
    "api_accepts_loops",
    "api_accepts_trace",
    # Verified lattice and Eva domain transfer functions (26)
    "api_bottom",
    "api_top",
    "api_empty",
    "api_is_included",
    "api_join",
    "api_widen",
    "api_narrow",
    "api_add_event",
    "api_assign",
    "api_assume",
    "api_enter_scope",
    "api_leave_scope",
    "api_logic_assign",
    "api_init_var",
    "api_init_var_type",
    "api_builtin",
    "api_spec",
    "api_start_call",
    "api_finalize_call",
    "api_enter_loop",
    "api_incr_loop_counter",
    "api_leave_loop",
    "api_relate",
    "api_filter",
    "api_reuse",
    "api_overwrite",
    # Faithful _upstream defect models and safe companions (22)
    "api_graph_epsilon_path_upstream",
    "api_loops_is_included_upstream",
    "api_is_included_upstream",
    "api_loops_join_upstream",
    "api_join_upstream",
    "api_widen_upstream",
    "api_narrow_upstream",
    "api_incr_loop_counter_upstream",
    "api_leave_loop_upstream",
    "api_enter_loop_upstream",
    "api_reuse_upstream",
    "api_state_loop_depth",
    "api_widen_bounded",
    "api_widen_unify_upstream",
    "api_start_call_safe",
    "api_start_call_upstream",
    "api_post_analysis",
    "api_post_analysis_upstream",
    "api_assume_opt",
    "api_assume_upstream",
    "api_overwrite_join",
    "api_overwrite_upstream",
)

CONFIRMED_LIVE_DEFECTS: tuple[tuple[str, int], ...] = (
    ("traces_base_is_included_drops_branch", 72),
    ("traces_is_included_top_false", 73),
    ("traces_unroll_open_join_corrupts_trace", 74),
    ("traces_join_not_same_origin_crash", 75),
    ("traces_unify_loop_rec_divergence", 76),
    ("traces_rec_call_scope_shadowing", 77),
    ("traces_copy_edges_empty_exit_not_found", 78),
    ("traces_top_loop_ops_crash", 79),
    ("traces_post_analysis_bottom_top_crash", 80),
    ("traces_backward_epsilon_path", 81),
)

WITNESS_CATALOGUE: dict[str, tuple[str, str | None]] = {
    "traces_base_is_included_drops_branch": ("bug", "traces_base_is_included_drops_branch"),
    "traces_is_included_top_false": ("bug", "traces_is_included_top_false"),
    "traces_unroll_open_join_corrupts_trace": ("bug", "traces_unroll_open_join_corrupts_trace"),
    "traces_join_not_same_origin_crash": ("bug", "traces_join_not_same_origin_crash"),
    "traces_unify_loop_rec_divergence": ("bug", "traces_unify_loop_rec_divergence"),
    "traces_rec_call_scope_shadowing": ("bug", "traces_rec_call_scope_shadowing"),
    "traces_copy_edges_empty_exit_not_found": ("bug", "traces_copy_edges_empty_exit_not_found"),
    "traces_top_loop_ops_crash": ("bug", "traces_top_loop_ops_crash"),
    "traces_post_analysis_bottom_top_crash": ("bug", "traces_post_analysis_bottom_top_crash"),
    "traces_backward_epsilon_path": ("bug", "traces_backward_epsilon_path"),
    "traces_join_openloop_diff_start": ("design", None),
    "traces_assume_none_pos": ("design", None),
    "traces_overwrite_ignores_by": ("design", None),
    "traces_join_call_declared_fatal": ("design", None),
    "traces_incr_loop_counter_missing_backedge": ("design", None),
    "traces_narrow_grows_above_first_arg": ("design", None),
    "traces_epsilon_path_msg_conflation": ("design", None),
}

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ROCQ_IMAGE = os.environ.get("TRACES_ROCQ_IMAGE", "traces-rocq:local")
DIFF_RUN_TIMEOUT = 300
ROCQ_VERIFY_TIMEOUT = 300


def _strip_ocaml_comments(src: str) -> str:
    """Remove nested (* ... *) comments from Rocq or OCaml source."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if i + 1 < n and src[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "*)":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_diff_report() -> dict[str, Any]:
    path = DIFF_DIR / "diff_report.json"
    assert path.is_file(), f"Missing {path}"
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _load_rocq_report() -> dict[str, Any]:
    path = ROCQ_DIR / "rocq_report.json"
    assert path.is_file(), f"Missing {path}"
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _extract_pre_label_dockerfile(path: Path) -> bytes:
    raw = path.read_bytes()
    assert b"LABEL" in raw, f"Missing LABEL in {path}"
    return raw.split(b"LABEL", 1)[0]


@pytest.mark.unit
def test_required_files_exist() -> None:
    expected = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "zarith_shim.ml",
        EXTRACTED_ML,
        EXTRACTED_MLI,
        DIFF_DIR / "c99_traces_oracle.c",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        PLAN_DOC,
    ]
    for name in CORE_V_FILES:
        expected.append(ROCQ_DIR / name)
    for path in expected:
        assert path.is_file(), f"Missing required file: {path}"
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(CORE_V_FILES), f"Unexpected .v file set: {on_disk}"


@pytest.mark.unit
def test_no_solver_cache_or_build_files() -> None:
    bad_suffixes = (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".aux")
    ocaml_suffixes = (".cmi", ".cmx", ".cmo", ".o", ".cmxs")
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith(bad_suffixes + ocaml_suffixes)) or (p.is_dir() and p.name == "_build")
    ]
    assert stray == [], f"Unexpected solver cache or build files: {stray}"


@pytest.mark.unit
def test_lf_line_endings_ascii_and_no_emojis() -> None:
    exts = {".v", ".ml", ".mli", ".sh", ".c", ".py", ".md", ".json"}
    files: list[Path] = [PROTO_ROOT / "docker" / "Dockerfile.rocq", PLAN_DOC]
    for path in PROTO_ROOT.rglob("*"):
        if path.is_file() and path.suffix in exts:
            files.append(path)
    for path in files:
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CRLF detected in {path}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {path}"
        if path.suffix == ".v":
            assert b"\t" not in raw, f"TAB detected in {path}"
            assert all(b <= 127 for b in raw), f"Non-ASCII byte in {path}"


@pytest.mark.unit
def test_markdown_relative_links() -> None:
    for doc in MARKDOWN_DOCS:
        text = doc.read_text(encoding="utf-8")
        for match in MD_LINK_RE.finditer(text):
            target = match.group(1).strip()
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in {doc}"
            rel_path = target.split("#", 1)[0]
            resolved = (doc.parent / rel_path).resolve()
            assert resolved.exists(), f"Broken relative link '{target}' in {doc} -> {resolved}"


@pytest.mark.unit
def test_dockerfile_and_shim_parity() -> None:
    traces_df = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    fval_df = REPO_ROOT / "fval-verified" / "docker" / "Dockerfile.rocq"
    assert _extract_pre_label_dockerfile(traces_df) == _extract_pre_label_dockerfile(fval_df)

    traces_shim = ROCQ_DIR / "zarith_shim.ml"
    fval_shim = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert traces_shim.read_bytes() == fval_shim.read_bytes()
    assert _load_rocq_report()["shim_sha256"] == {"zarith_shim.ml": _sha256(traces_shim)}


@pytest.mark.unit
def test_rocq_source_hygiene_and_compcert_imports() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for v_path in sorted(ROCQ_DIR.glob("*.v")):
        stripped = _strip_ocaml_comments(v_path.read_text(encoding="utf-8"))
        m = forbidden.search(stripped)
        assert m is None, f"Forbidden keyword '{m.group(0)}' in {v_path.name}"

    bridge_src = (ROCQ_DIR / "TracesCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert." in bridge_src, "TracesCompCertBridge.v must import upstream compcert directly"
    assert "ClightBigstep" in bridge_src, "TracesCompCertBridge.v must bridge ClightBigstep"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name TracesVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src


@pytest.mark.unit
def test_extraction_hygiene_and_api_ops() -> None:
    ml_stripped = _strip_ocaml_comments(EXTRACTED_ML.read_text(encoding="utf-8"))
    mli_text = EXTRACTED_MLI.read_text(encoding="utf-8")

    assert "Obj.magic" not in ml_stripped
    assert "assert false" not in ml_stripped
    assert "==" not in ml_stripped
    assert "ref " not in ml_stripped
    assert ":=" not in ml_stripped
    assert "mutable " not in ml_stripped

    exported = set(re.findall(r"^val (api_[A-Za-z0-9_]+)\b", mli_text, flags=re.MULTILINE))
    expected = set(REQUIRED_TRACES_OPS)
    assert exported == expected, f"Mismatch: missing={expected - exported}, extra={exported - expected}"


@pytest.mark.unit
def test_c99_oracle_structure() -> None:
    src = (DIFF_DIR / "c99_traces_oracle.c").read_text(encoding="utf-8")
    assert "/* HELPERS-BEGIN */" in src
    assert "/* HELPERS-END */" in src
    begins = re.findall(r"/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) category=([a-z]+) \*/", src)
    ends = re.findall(r"/\* PROG-END id=(\d+) \*/", src)
    assert len(begins) == 40
    assert len(ends) == 40
    assert [int(x[0]) for x in begins] == list(range(1, 41))
    assert [int(x) for x in ends] == list(range(1, 41))


@pytest.mark.unit
def test_diff_report_parts_a_through_e() -> None:
    rep = _load_diff_report()
    assert rep["schema_version"] == 1
    assert rep["domain"] == "traces"
    assert rep["status"] == "passed"
    assert rep["passed"] is True
    assert "34.0~beta" in rep["frama_c_version"]
    assert rep["oracle_programs"] == 40
    assert rep["oracle_traces"] == 180
    assert rep["api_exported_ops"] == len(REQUIRED_TRACES_OPS)
    assert rep["ops_tested"] == len(REQUIRED_TRACES_OPS)
    assert rep["api_ops_missing"] == []
    assert rep["api_ops_unexpected"] == []

    # Part A
    part_a = rep["part_a_oracle"]
    assert part_a["status"] == "passed"
    assert part_a["programs"] == 40
    assert part_a["concrete_traces"] == 180
    assert part_a["builds"] == ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0"]
    assert part_a["four_way_identical"] is True
    assert part_a["asan_ubsan_clean"] is True
    assert len(part_a["live_runs"]) == 4
    for entry in part_a["live_runs"]:
        assert entry["traces"] > 0
        assert entry["accepted"] == entry["traces"]
        assert entry["rejected"] == 0
        assert entry["errors"] == 0
    assert part_a["rocq_core"] == {"traces": 180, "accepted": 180, "rejected": 0}

    # Part B
    part_b = rep["part_b_live_defects"]
    assert part_b["status"] == "passed"
    assert part_b["confirmed_count"] == len(CONFIRMED_LIVE_DEFECTS)
    assert part_b["all_reproduced_live"] is True
    assert part_b["all_contrasted_and_fixed"] is True
    live = rep["live_defects"]
    assert [(d["id"], d["github_issue"]) for d in live] == list(CONFIRMED_LIVE_DEFECTS)
    for defect in live:
        assert defect["reproduced_with_traces"] is True, defect["id"]
        assert defect["control_ok"] is True, defect["id"]
        assert defect["upstream_model_reproduces"] is True, defect["id"]
        assert defect["verified_core_fixes"] is True, defect["id"]

    # Part C
    part_c = rep["part_c_snippets"]
    assert part_c["status"] == "passed"
    assert part_c["snippet_count"] == 40
    assert part_c["concrete_traces"] >= 100
    assert part_c["four_way_identical"] is True
    assert part_c["asan_ubsan_clean"] is True
    for run in part_c["live_runs"]:
        assert run["accepted"] == run["traces"] == part_c["concrete_traces"]
        assert run["rejected"] == 0
        assert run["errors"] == 0
    assert part_c["rocq_core"]["accepted"] == part_c["concrete_traces"]
    assert part_c["rocq_core"]["rejected"] == 0

    # Part D
    part_d = rep["part_d_lattice_and_transfers"]
    assert part_d["status"] == "passed"
    assert part_d["api_ops_expected"] == len(REQUIRED_TRACES_OPS)
    assert part_d["api_ops_exercised"] == len(REQUIRED_TRACES_OPS)
    assert part_d["randomized_law_checks"] >= 3000
    assert part_d["randomized_law_failures"] == 0
    assert part_d["direct_eva_checks"] >= 10
    assert part_d["direct_eva_failures"] == 0

    # Part E
    part_e = rep["part_e_cross_and_stress"]
    assert part_e["status"] == "passed"
    assert part_e["dot_exports_passed"] == 5
    assert part_e["dot_exports_failed"] == 0
    assert part_e["project_regens_passed"] == 3
    assert part_e["project_regens_failed"] == 0
    assert part_e["stress_and_edge_checks"] >= 15
    assert part_e["stress_and_edge_failures"] == 0
    assert part_e["negative_mutant_caught"] is True


@pytest.mark.unit
def test_rocq_report_passes_six_gates_and_witness_linkage() -> None:
    rep = _load_rocq_report()
    assert rep["track"] == "B"
    assert rep["status"] == "passed"
    assert rep["gates"] == list(GATE_NAMES)
    assert rep["gates_passed"] == 6
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["zero_compcert_parameters_core"] is True
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["shims_identical_to_fval"] is True
    assert rep["extraction_identical_to_committed"] is True
    assert rep["exported_operations_count"] == len(REQUIRED_TRACES_OPS)
    assert rep["unexpected_axioms"] == []
    assert rep["assumptions_checked"] == rep["theorem_count"]
    assert rep["total_proved_statements"] == rep["theorem_count"] + rep["lemma_count"]
    assert rep["theorem_count"] >= 140
    assert rep["notes"] == []

    witnesses = rep["negative_witnesses"]
    assert rep["negative_witness_count"] == len(witnesses) == len(WITNESS_CATALOGUE)
    for entry in witnesses:
        stem = entry["stem"]
        cls, diff_id = WITNESS_CATALOGUE[stem]
        assert entry["classification"] == cls
        assert entry["id"] == f"{cls}_{stem}"
        assert entry["diff_report_id"] == diff_id
        assert entry["refutations"], f"{stem}: missing refutation theorem"
        assert entry["fixed_theorems"], f"{stem}: missing fixed-spec theorem"
        if cls == "bug":
            assert entry["live_status"] == "confirmed_live", f"{stem}: not confirmed live"
        else:
            assert entry["live_status"] == "no_diff_report_entry"

    diff_summary = rep["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed"
    assert diff_summary["oracle_programs"] == 40
    assert diff_summary["confirmed_live_ids"] == sorted(d[0] for d in CONFIRMED_LIVE_DEFECTS)

    cc_bridge = rep["compcert_bridge"]
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert cc_bridge["zero_custom_axioms"] is True
    assert cc_bridge["bridge_theorem_count"] >= 10

    composition = rep["composition"]
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker diff suite")
def test_offline_docker_diff_suite(tmp_path: Path) -> None:
    script = (
        "set -euo pipefail; rm -rf /tmp/work; mkdir -p /tmp/work/traces-verified; "
        "cp -r /tmp/src/* /tmp/work/traces-verified/; "
        "chmod +x /tmp/work/traces-verified/diff/run_diff.sh; "
        "cd /tmp/work/traces-verified; bash diff/run_diff.sh"
    )
    cid = subprocess.check_output(
        ["docker", "create", "--network=none", FRAMAC_IMAGE, script],
        text=True,
    ).strip()
    try:
        subprocess.run(["docker", "cp", str(PROTO_ROOT), f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], timeout=DIFF_RUN_TIMEOUT, check=False)
        assert res.returncode == 0
        out_json = tmp_path / "diff_report.json"
        subprocess.run(
            ["docker", "cp", f"{cid}:/tmp/work/traces-verified/diff/diff_report.json", str(out_json)],
            check=True,
        )
        rep = json.loads(out_json.read_text(encoding="utf-8"))
        assert rep["passed"] is True
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker Rocq verify")
def test_offline_docker_rocq_verify(tmp_path: Path) -> None:
    siblings = (
        "ival-verified",
        "fval-verified",
        "offsetmap-verified",
        "cvalue-verified",
        "model-verified",
    )
    script = (
        "set -euo pipefail; rm -rf /tmp/work; mkdir -p /tmp/work; "
        "cp -r /tmp/*-verified /tmp/work/; "
        "chmod +x /tmp/work/traces-verified/rocq/verify.sh; "
        "cd /tmp/work/traces-verified/rocq; bash verify.sh"
    )
    cid = subprocess.check_output(
        ["docker", "create", "--network=none", ROCQ_IMAGE, "bash", "-lc", script],
        text=True,
    ).strip()
    try:
        subprocess.run(["docker", "cp", str(PROTO_ROOT), f"{cid}:/tmp/traces-verified"], check=True)
        for sib in siblings:
            subprocess.run(["docker", "cp", str(REPO_ROOT / sib), f"{cid}:/tmp/{sib}"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], timeout=ROCQ_VERIFY_TIMEOUT, check=False)
        assert res.returncode == 0
        out_json = tmp_path / "rocq_report.json"
        subprocess.run(
            ["docker", "cp", f"{cid}:/tmp/work/traces-verified/rocq/rocq_report.json", str(out_json)],
            check=True,
        )
        rep = json.loads(out_json.read_text(encoding="utf-8"))
        assert rep["status"] == "passed"
        assert rep["gates_passed"] == 6
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
