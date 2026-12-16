"""Host unit tests and Docker integration tests for partitioning-verified/."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import uuid
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_PARTITIONING_VERIFIED.md"

PARTITIONING_V_FILES: tuple[str, ...] = (
    "PartitionTypes.v",
    "PartitionStore.v",
    "WtoIterator.v",
    "LoopUnroll.v",
    "PartitionApi.v",
    "PartitionCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

FRAMAC_FACING_PARTITIONING_OPS: tuple[str, ...] = (
    "api_p_auto_loop_unroll",
    "api_p_compute_trip_count",
    "api_p_no_wraparound",
    "api_p_should_widen",
    "loop_marker_compare",
    "take_n",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
    "engine-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
    "EngineVerified",
)

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

REQUIRED_PARTITIONING_OPS: tuple[str, ...] = (
    # Configuration, context, sanitization, and constructors (10)
    "api_p_policy",
    "api_p_actx",
    "api_p_sanitize_flow",
    "api_p_sanitize_store",
    "api_p_init_flow",
    "api_p_init_store",
    "api_p_flow_empty",
    "api_p_flow_top",
    "api_p_store_empty",
    "api_p_store_top",
    # Store operations (9)
    "api_p_store_add",
    "api_p_store_join",
    "api_p_store_widen",
    "api_p_store_narrow",
    "api_p_store_is_included",
    "api_p_store_collapse",
    "api_p_store_enforce_slevel",
    "api_p_store_card",
    "api_p_store_is_empty",
    # Flow operations and conversions (18)
    "api_p_flow_add",
    "api_p_flow_union",
    "api_p_flow_widen",
    "api_p_flow_narrow",
    "api_p_flow_is_included",
    "api_p_flow_collapse",
    "api_p_flow_enforce_slevel",
    "api_p_flow_ration",
    "api_p_flow_split_branch",
    "api_p_flow_split_on_expr",
    "api_p_flow_merge_split",
    "api_p_flow_merge_all",
    "api_p_flow_merge_after_loop",
    "api_p_flow_tag_return",
    "api_p_flow_card",
    "api_p_flow_is_empty",
    "api_p_flow_to_store",
    "api_p_store_to_flow",
    # Automatic loop unrolling and Bourdoncle WTO iterator (6)
    "api_p_auto_loop_unroll",
    "api_p_compute_trip_count",
    "api_p_no_wraparound",
    "api_p_should_widen",
    "api_p_wto_fixpoint_flow",
    "api_p_wto_eval",
    # End-to-end partitioned statement analysis (3)
    "api_p_transfer_stmt",
    "api_p_analyze",
    "api_p_analyze_part",
    # Outcome, observation, and alarm queries (14)
    "api_p_out_normal",
    "api_p_out_break",
    "api_p_out_continue",
    "api_p_out_return",
    "api_p_out_alarms",
    "api_p_obs_flow_temp",
    "api_p_obs_flow_buckets_temp",
    "api_p_obs_flow_cell",
    "api_p_key_empty",
    "api_p_as_is_empty",
    "api_p_as_only_true",
    "api_p_as_find",
    "api_p_alarm_key",
    "api_p_alarm_list",
)

CONFIRMED_BUG_IDS: tuple[str, ...] = (
    "bug_hierarchical_convergence_stale_index",
    "bug_skip_annot_loop_head_never_widens",
    "bug_find_next_branches_cycle_diverge",
    "bug_widen_hint_non_c_lval_crash",
)

GATING_CATEGORIES: frozenset[str] = frozenset({"soundness", "crash", "non_termination", "precision_defect"})

REALS_ONLY_THEOREMS: frozenset[str] = frozenset(
    {
        "PartitionApi.pflow_branch_split_sound",
        "PartitionApi.ptransfer_stmt_g_wf",
        "PartitionApi.ptransfer_stmt_wf",
        "PartitionApi.panalyze_stmt_wf",
        "PartitionApi.ptransfer_part_stmt_wf",
        "PartitionApi.api_p_analyze_wf",
        "PartitionApi.api_p_analyze_part_wf",
        "PartitionCompCertBridge.pflow_branch_split_clight_sound",
        "PartitionCompCertBridge.ptransfer_stmt_only_true_alarm_free",
        "PartitionCompCertBridge.partitioned_Sset_no_alarm_defined",
        "PartitionCompCertBridge.partitioned_Sassign_no_alarm_progress",
    }
)

COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "PartitionCompCertBridge.exec_loop_unroll_clight_sound",
        "PartitionCompCertBridge.exec_loop_auto_unroll_clight_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_transfer_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_normal_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_break_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_continue_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_return_sound",
        "PartitionCompCertBridge.exec_stmt_partitioned_bottom_unreachable",
        "PartitionCompCertBridge.api_p_analyze_clight_sound",
        "PartitionCompCertBridge.wto_loop_head_clight_sound",
        "PartitionCompCertBridge.partitioned_zero_alarm_safety",
        "PartitionCompCertBridge.partitioned_zero_alarm_safety_none",
        "PartitionCompCertBridge.partitioned_clight_loop_nonvacuity_witness",
    }
)

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "PartitionCompCertBridge.exec_stmt_partitioned_sound",
        "PartitionCompCertBridge.exec_loop_unroll_clight_sound",
        "PartitionCompCertBridge.exec_loop_auto_unroll_clight_sound",
        "PartitionCompCertBridge.wto_loop_head_clight_sound",
        "PartitionCompCertBridge.partitioned_zero_alarm_safety",
        "PartitionCompCertBridge.partitioned_clight_loop_nonvacuity_witness",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# The float conversions are those of Engine_core: bit patterns through Stdlib.Int32 / Stdlib.Int64.
ALLOWED_DIRECT_RUNTIME_REFS: frozenset[str] = frozenset(
    {
        "Stdlib.max",
        "Stdlib.succ",
        "Stdlib.Int32.shift_left",
        "Stdlib.Int32.logor",
        "Stdlib.Int32.float_of_bits",
        "Stdlib.Int64.shift_left",
        "Stdlib.Int64.logor",
        "Stdlib.Int64.float_of_bits",
    }
)

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile(
    "["
    + f"{chr(0x1F300)}-{chr(0x1FAFF)}"
    + f"{chr(0x2600)}-{chr(0x27BF)}"
    + f"{chr(0x1F1E0)}-{chr(0x1F1FF)}"
    + chr(0xFE0F)
    + "]"
)

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
PARTITIONING_ROCQ_IMAGE = "partitioning-rocq:local"
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 1800

STAGING_IGNORE = shutil.ignore_patterns(
    "_build",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    "*.lia.cache",
    "*.nia.cache",
    "*.nra.cache",
)


def _strip_comments(src: str) -> str:
    """Remove (* ... *) nested comments from OCaml or Rocq source."""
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


def _rocq_source(name: str) -> str:
    return _strip_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _load_json(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _decode_extracted_positive(expr: str) -> int:
    """Evaluate a Zarith_shim binary-positive literal (z_2p / z_2p1 / z_one nesting)."""
    tokens = re.findall(r"Zarith_shim\.(z_2p1|z_2p|z_one|z_zero)\b", expr)
    assert tokens, f"No Zarith_shim literal found in {expr!r}"
    assert tokens[-1] in ("z_one", "z_zero"), f"Literal must end with z_one/z_zero: {tokens}"
    value = 1 if tokens[-1] == "z_one" else 0
    for tok in reversed(tokens[:-1]):
        value = 2 * value + (1 if tok == "z_2p1" else 0)
    return value


def _extracted_api_p_exported_ops() -> int:
    ml = (ROCQ_DIR / "extracted" / "partitioning_diff_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let api_p_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "partitioning_diff_rocq.ml does not define api_p_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _oracle_program_names() -> list[str]:
    src = (DIFF_DIR / "c99_partitioning_oracle.c").read_text(encoding="utf-8")
    begins = re.findall(r"^/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) \*/$", src, re.M)
    ends = re.findall(r"^/\* PROG-END id=(\d+) \*/$", src, re.M)
    assert [b[0] for b in begins] == ends, "PROG-BEGIN / PROG-END markers of the oracle do not pair up"
    assert [int(b[0]) for b in begins] == list(range(1, len(begins) + 1)), "program ids must be consecutive from 1"
    return [b[1] for b in begins]


def _run_offline_docker_job(
    image: str,
    command: list[str],
    copy_src: Path,
    container_src: str,
    container_out: str,
    host_out: Path,
    *,
    name_prefix: str,
    entrypoint: str | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_cmd = ["docker", "create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_cmd.extend(["--entrypoint", entrypoint])
    if env:
        for key, val in env.items():
            create_cmd.extend(["-e", f"{key}={val}"])
    create_cmd.append(image)
    create_cmd.extend(command)

    created = subprocess.run(create_cmd, capture_output=True, text=True, encoding="utf-8", check=True, timeout=60)
    cid = created.stdout.strip()
    try:
        subprocess.run(
            ["docker", "cp", str(copy_src), f"{cid}:{container_src}"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=300,
        )
        proc = subprocess.run(
            ["docker", "start", "-a", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
        if proc.returncode == 0:
            subprocess.run(
                ["docker", "cp", f"{cid}:{container_out}", str(host_out)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
                timeout=60,
            )
        return proc
    finally:
        subprocess.run(
            ["docker", "rm", "-f", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=60,
        )


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of partitioning-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["status"] == "passed"
    assert rdata["gates_passed"] == len(rdata["gates"]) == 6
    assert rdata["ocaml_version"] == "5.5.2"
    assert "9.2" in rdata["rocq_version"]
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["extraction_identical_to_committed"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["exported_operations_count"] == len(REQUIRED_PARTITIONING_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(PARTITIONING_V_FILES)
    assert sorted(lemmas_by_file) == sorted(PARTITIONING_V_FILES)

    theorem_count = rdata["theorem_count"]
    lemma_count = rdata["lemma_count"]
    total = rdata["total_proved_statements"]
    checked = rdata["assumptions_checked"]
    closed = rdata["closed_under_global_context_count"]
    reals = rdata["stdlib_reals_only_count"]
    reals_compcert = rdata["stdlib_reals_and_compcert_count"]
    for value in (theorem_count, lemma_count, total, checked, closed, reals, reals_compcert):
        assert isinstance(value, int)
    assert theorem_count == sum(theorems_by_file.values())
    assert lemma_count == sum(lemmas_by_file.values())
    assert total == theorem_count + lemma_count
    assert checked == theorem_count, "every Theorem must be under Print Assumptions"
    assert closed + reals + reals_compcert == checked

    closed_names = rdata["closed_under_global_context_theorems"]
    reals_names = rdata["stdlib_reals_only_theorems"]
    reals_compcert_names = rdata["stdlib_reals_and_compcert_theorems"]
    assert len(closed_names) == closed and len(set(closed_names)) == closed
    assert set(reals_names) == REALS_ONLY_THEOREMS and len(reals_names) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & (REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS))

    for closed_file in ("PartitionTypes", "PartitionStore", "WtoIterator", "LoopUnroll", "NegativeWitnesses"):
        in_file = [t for t in closed_names if t.startswith(f"{closed_file}.")]
        assert len(in_file) == theorems_by_file[f"{closed_file}.v"], f"{closed_file}.v has non-closed theorems"

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, dict)
    assert sorted(witnesses) == sorted(CONFIRMED_BUG_IDS)
    for name, status in witnesses.items():
        assert status == "refuted", f"Negative witness {name} was not refuted (status={status!r})"

    details = rdata["negative_witness_details"]
    assert isinstance(details, dict) and sorted(details) == sorted(witnesses)
    for name, entry in details.items():
        assert entry["diff_report_id"] == name
        assert entry["refutations"], f"{name}: no refutation theorem"
        assert entry["fixed_theorems"], f"{name}: no fixed-spec theorem"

    diff_summary = rdata["diff_report"]
    assert diff_summary["status"] == "passed"
    assert diff_summary["frama_c_version"] == "35.0~~dev"
    assert sorted(diff_summary["known_bug_ids"]) == sorted(CONFIRMED_BUG_IDS)

    cc_bridge = rdata["clight_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["PartitionCompCertBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["PartitionCompCertBridge.v"]
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]
    assert sorted(rdata["extracted_files"]) == sorted(
        [
            "extracted/partitioning_core_rocq.ml",
            "extracted/partitioning_core_rocq.mli",
            "extracted/partitioning_diff_rocq.ml",
            "extracted/partitioning_diff_rocq.mli",
            *SHARED_SHIM_FILES,
        ]
    )


def _assert_catalog_entries(
    entries: list[dict[str, Any]], prefix: str, classes: set[str], categories: set[str]
) -> None:
    ids = [entry["bug_id"] for entry in entries]
    assert len(set(ids)) == len(ids), f"Duplicate catalog ids: {ids}"
    for entry in entries:
        bug_id = entry["bug_id"]
        assert bug_id.startswith(prefix), f"{bug_id} must start with {prefix!r}"
        assert entry["class"] in classes, f"{bug_id} has class {entry['class']}"
        assert entry["category"] in categories, f"{bug_id} has category {entry['category']}"
        assert entry["part"] in {"A", "B", "C", "D"}, f"{bug_id} has part {entry['part']}"
        assert entry["partitioning_core_sound"] is True, f"{bug_id}: Partitioning_core not sound"
        assert entry["reproduced_live"] is True, f"{bug_id}: not reproduced live"
        assert isinstance(entry["attributed_events"], int) and entry["attributed_events"] >= 0
        for key in ("location", "description", "reproducer", "framac_out", "expected", "partitioning_core_out"):
            assert isinstance(entry[key], str) and entry[key], f"{bug_id}: empty {key}"


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of partitioning-verified/diff/diff_report.json."""
    assert data["schema_version"] == 1
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"] == "35.0~~dev"
    assert data["ocaml_version"] == "5.5.2"
    assert data["partitioning_core_failure_samples"] == []
    assert data["framac_unexplained_samples"] == []

    config = data["config"]
    assert int(config["partitioning_core"]["api_exported_ops"]) == len(REQUIRED_PARTITIONING_OPS)
    assert config["eva_analyses"] == 2 * len(config["eva_configurations"])
    assert "ubsan+asan" in config["snippet_sanitizers"]

    oracle = data["oracle"]
    part_a = data["part_a_partitioning_api"]
    part_b = data["part_b_oracle_programs"]
    part_c = data["part_c_snippets"]
    part_d = data["part_d_reproducers"]
    for section in (oracle, part_a, part_b, part_c, part_d):
        assert isinstance(section, dict)

    assert part_a["cases"] >= 10000
    assert part_a["partitioning_core"]["soundness_failures"] == 0
    assert part_a["partitioning_core"]["crashes"] == 0

    oracle_names = _oracle_program_names()
    assert oracle["programs"] == len(oracle_names) == part_b["programs"]
    assert oracle["records"] == part_b["records"]
    assert part_b["framac"]["checks"] > 0
    assert part_b["framac"]["soundness_failures"] == 0
    assert part_b["framac"]["crashes"] == 0
    by_cfg = part_b["by_config"]
    assert len(by_cfg) == len(config["eva_configurations"])
    assert any(entry["tighter_than_baseline"] > 0 for entry in by_cfg)
    assert all(entry["wider_than_baseline"] == 0 for entry in by_cfg)

    assert part_c["snippets"] == oracle["snippets"] == data["random_cases"]
    assert part_c["runs"] == oracle["snippet_records"]
    assert part_c["framac"]["checks"] > 0
    assert part_c["framac"]["soundness_failures"] == 0
    assert part_c["framac"]["crashes"] == 0

    for key in (
        "part_01_reproduced_live",
        "part_02_reproduced_live",
        "part_03_reproduced_live",
        "part_04_reproduced_live",
    ):
        assert part_d[key] is True, f"Part D reproducer failed: {key}"

    known_bugs = data["known_bugs"]
    _assert_catalog_entries(known_bugs, "bug_", {"known_bug"}, set(GATING_CATEGORIES))
    _assert_catalog_entries(data["design_assumptions"], "design_", {"design"}, {"design"})
    _assert_catalog_entries(data["documented_preconditions"], "precond_", {"precondition"}, {"precondition"})
    _assert_catalog_entries(data["rejected_candidates"], "cand_", {"rejected"}, {"rejected"})
    assert {entry["bug_id"] for entry in known_bugs} == set(CONFIRMED_BUG_IDS)


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in PARTITIONING_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/partitioning_core_rocq.ml",
        "rocq/extracted/partitioning_core_rocq.mli",
        "rocq/extracted/partitioning_diff_rocq.ml",
        "rocq/extracted/partitioning_diff_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_partitioning_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_partitioning_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_PARTITIONING_VERIFIED.md"
    assert "COMPLETED" in PLAN_DOC.read_text(encoding="utf-8")

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(PARTITIONING_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name PartitioningVerified)" in dune_src
    assert " ".join(SIBLING_THEORIES) in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob")))
        or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under partitioning-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge_src = _rocq_source("PartitionCompCertBridge.v")
    assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", bridge_src)
    assert re.search(r"From compcert\.common Require Import[^.]*\bMemory\b", bridge_src)
    assert "From compcert.lib Require Import" in bridge_src
    redefined_re = re.compile(
        r"^\s*(?:Inductive|CoInductive)\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome)\b",
        re.M,
    )
    for name in PARTITIONING_V_FILES:
        redefined = redefined_re.findall(_rocq_source(name))
        assert not redefined, f"{name} redefines Clight notions: {redefined}"


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing partitioning-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: partitioning-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"Partitioning_core must only ship the three shared shims: {shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    part_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in part_df and b"LABEL" in engine_df
    assert part_df.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "partitioning-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )


@pytest.mark.unit
def test_source_and_script_files_use_lf_and_zero_emojis() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    checked_names = {"dune", "dune-project"}
    paths = [
        p
        for p in sorted(PROTO_ROOT.rglob("*"))
        if p.is_file()
        and "__pycache__" not in p.parts
        and (p.suffix in checked_suffixes or p.name in checked_names or p.name.startswith("Dockerfile"))
    ]
    paths.append(PLAN_DOC)
    assert any(p.name == "Dockerfile.rocq" for p in paths)
    assert any(p.name == "dune" for p in paths)
    crlf_files: list[str] = []
    emoji_files: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
    assert not crlf_files, f"Files with CR/CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"


@pytest.mark.unit
def test_rocq_sources_and_docs_are_ascii_without_tabs() -> None:
    paths = [ROCQ_DIR / name for name in PARTITIONING_V_FILES] + list(MARKDOWN_DOCS)
    bad: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        if b"\t" in raw:
            bad.append(f"{path.name}: TAB")
        if any(c > 127 for c in raw):
            bad.append(f"{path.name}: non-ASCII")
    assert not bad, f"Encoding hygiene violations: {bad}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    violations: list[str] = []
    for name in PARTITIONING_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in PARTITIONING_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in PARTITIONING_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert REALS_ONLY_THEOREMS <= theorems
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert not (REALS_ONLY_THEOREMS & COMPCERT_PARAM_THEOREMS)
    assert HEADLINE_THEOREMS <= theorems
    axiom_classes = REALS_ONLY_THEOREMS | COMPCERT_PARAM_THEOREMS
    for closed_file in ("PartitionTypes", "PartitionStore", "WtoIterator", "LoopUnroll", "NegativeWitnesses"):
        leaked = sorted(t for t in axiom_classes if t.startswith(f"{closed_file}."))
        assert not leaked, f"{closed_file} theorems must be closed: {leaked}"


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    core_ml = ROCQ_DIR / "extracted" / "partitioning_core_rocq.ml"
    core_mli = ROCQ_DIR / "extracted" / "partitioning_core_rocq.mli"
    diff_ml = ROCQ_DIR / "extracted" / "partitioning_diff_rocq.ml"
    diff_mli = ROCQ_DIR / "extracted" / "partitioning_diff_rocq.mli"
    for path in (core_ml, core_mli, diff_ml, diff_mli):
        code = _strip_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
    for ml_path in (core_ml, diff_ml):
        ml_code = _strip_comments(ml_path.read_text(encoding="utf-8"))
        unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes)\.", ml_code)))
        assert not unsafe, f"{ml_path.name} references runtime modules outside the pure core: {unsafe}"
        assert "Zarith_shim." in ml_code
    ml_code = _strip_comments(diff_ml.read_text(encoding="utf-8"))
    assert "Float_shim." in ml_code
    direct = set(re.findall(r"\b(?:Stdlib|Q)\.[A-Za-z0-9_.]+", ml_code))
    assert direct == ALLOWED_DIRECT_RUNTIME_REFS, f"Unexpected direct runtime references: {sorted(direct)}"
    assert "Stdlib.ldexp" not in ml_code
    assert "fun _ _ _ _ _ -> Float_shim.f_nan" not in ml_code


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_PARTITIONING_OPS) == 60
    assert len(set(REQUIRED_PARTITIONING_OPS)) == len(REQUIRED_PARTITIONING_OPS)
    mli = (ROCQ_DIR / "extracted" / "partitioning_diff_rocq.mli").read_text(encoding="utf-8")
    mli_ops = sorted(
        op for op in re.findall(r"^val (api_p_[A-Za-z0-9_]+)\s*:", mli, re.M) if op != "api_p_exported_ops"
    )
    assert mli_ops == sorted(REQUIRED_PARTITIONING_OPS)

    core_mli = (ROCQ_DIR / "extracted" / "partitioning_core_rocq.mli").read_text(encoding="utf-8")
    for op in FRAMAC_FACING_PARTITIONING_OPS:
        assert re.search(rf"^val {op}\s*:", core_mli, re.M), f"missing {op} in partitioning_core_rocq.mli"

    exported = _extracted_api_p_exported_ops()
    assert exported == len(REQUIRED_PARTITIONING_OPS)

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "partitioning_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for partitioning_core_rocq.ml"
    listed_core = re.findall(r"\b(?:PartitionApi|PartitionTypes)\.([A-Za-z0-9_]+)", extraction.group(1))
    assert sorted(listed_core) == sorted(FRAMAC_FACING_PARTITIONING_OPS)

    extract_diff_src = _rocq_source("ExtractDiff.v")
    extraction_diff = re.search(r'Extraction "partitioning_diff_rocq\.ml"(.*?)\.\s*\Z', extract_diff_src, re.S)
    assert extraction_diff, "ExtractDiff.v has no Extraction command for partitioning_diff_rocq.ml"
    listed = re.findall(r"\bPartitionApi\.(api_p_[A-Za-z0-9_]+)", extraction_diff.group(1))
    assert sorted(listed) == sorted((*REQUIRED_PARTITIONING_OPS, "api_p_exported_ops"))

    api_src = _rocq_source("PartitionApi.v")
    m = re.search(r"Definition api_p_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported

    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert rdata["exported_operations_count"] == exported
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    assert int(ddata["config"]["partitioning_core"]["api_exported_ops"]) == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    _assert_rocq_report_valid(rdata)

    for name in PARTITIONING_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    audited = (
        rdata["closed_under_global_context_theorems"]
        + rdata["stdlib_reals_only_theorems"]
        + rdata["stdlib_reals_and_compcert_theorems"]
    )
    theorems = {f"{name[:-2]}.{thm}" for name in PARTITIONING_V_FILES for thm in _theorem_names(name)}
    assert set(audited) == theorems and len(audited) == len(theorems)


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_json(DIFF_DIR / "diff_report.json")
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 120
    assert data["oracle"]["programs"] == 40
    assert data["part_a_partitioning_api"]["cases"] >= 16000
    assert data["part_b_oracle_programs"]["framac"]["checks"] >= 7000
    assert data["part_c_snippets"]["framac"]["checks"] >= 8000


@pytest.mark.unit
def test_oracle_covers_all_partitioning_groups() -> None:
    names = _oracle_program_names()
    assert len(names) == 40
    assert len(set(names)) == 40
    for prefix in ("slevel_", "unroll_", "hazard_", "split_ret_", "wto_", "multi_"):
        assert any(name.startswith(prefix) for name in names), f"no {prefix}* oracle program"
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    for word in ("-std=c99 -ffp-contract=off -Wall -Wextra -Werror", "-fsanitize=", "run_reproducers.sh", "cmp "):
        assert word in run_diff, f"run_diff.sh does not mention {word!r}"


@pytest.mark.unit
def test_negative_witnesses_match_diff_report() -> None:
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"]}
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert set(witness_lines) == bug_ids == set(CONFIRMED_BUG_IDS)
    assert set(witness_lines.values()) == bug_ids
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert bug_ids == set(rdata["negative_witnesses"])
    assert sorted(rdata["diff_report"]["known_bug_ids"]) == sorted(bug_ids)


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_path in MARKDOWN_DOCS:
        assert md_path.is_file(), f"Missing {md_path}"
        text = md_path.read_text(encoding="utf-8")
        assert not EMOJI_RE.search(text), f"{md_path.name} must not contain emojis"
        targets = link_re.findall(text)
        assert targets, f"{md_path.name} has no links"
        for target in targets:
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_path.name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_path.name} broken relative link: {target} -> {resolved}"


@pytest.mark.unit
def test_readme_figures_match_the_reports() -> None:
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    figures = (
        f"`{rdata['theorem_count']}` Theorems",
        f"`{rdata['lemma_count']}` Lemmas",
        f"`{rdata['total_proved_statements']}` proved statements",
        f"`{rdata['rocq_loc_total']:,}` LoC",
        f"`{rdata['closed_under_global_context_count']}` `Closed under the global context`",
        f"`{ddata['part_a_partitioning_api']['cases']:,}` API cases",
        f"`{ddata['part_b_oracle_programs']['framac']['checks']:,}` Frama-C checks",
        f"`{ddata['part_c_snippets']['framac']['checks']:,}` Frama-C checks",
    )
    missing = [figure for figure in figures if figure not in readme]
    assert not missing, f"README.md figures out of date with the reports: {missing}"


def _stage_rocq_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "partitioning-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_rocq_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=PARTITIONING_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/partitioning-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/partitioning-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="partitioning-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = _load_json(out_file)
    _assert_rocq_report_valid(rep)

    checked_in = _load_json(ROCQ_DIR / "rocq_report.json")
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "work"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/src",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="partitioning-verified-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = _load_json(out_file)
    _assert_diff_report_valid(data)

    checked_in = _load_json(DIFF_DIR / "diff_report.json")
    volatile = {"elapsed_seconds"}
    drift = sorted(k for k in set(data) | set(checked_in) if k not in volatile and data.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated diff_report.json differs from the checked-in report on: {drift}"
