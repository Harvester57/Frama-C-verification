"""Host unit tests and optional Docker integration tests for eva-infra-verified/."""

from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import subprocess
import uuid
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EVA_INFRA_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "eva_infra_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "eva_infra_core_rocq.mli"

V_FILES: tuple[str, ...] = (
    "EvaAstSpec.v",
    "EvaAutomata.v",
    "EvalTypWiden.v",
    "ResultsQueries.v",
    "BuiltinsDispatch.v",
    "EvaInfraApi.v",
    "EvaInfraCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)
BRIDGE_FILE = "EvaInfraCompCertBridge.v"
SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)
LIVE_DEFECTS: dict[str, int] = {
    "normalize_condition_nan": 140,
    "const_fold_land_and_double_round": 141,
    "build_field_typedef_crash": 142,
    "eval_typ_need_cast_pointer_alarms": 143,
    "eval_typ_bitfield_and_funptr_crash": 144,
    "widen_dynamic_top_crash": 145,
    "eva_annotations_cases_collision": 146,
    "cvalue_queries_backward_aggregate_padding": 147,
    "eva_results_roundtrip_dead_to_valid": 148,
    "results_queries_bottom_empty_top_callee": 149,
    "red_statuses_kglobal_and_at_label": 150,
    "builtins_result_drops_clobbered": 151,
    "builtins_typedef_fn_and_extra_args": 152,
    "builtins_misc_assert_struct": 153,
}
REQUIRED_FILES: tuple[str, ...] = (
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/eva_infra_core_rocq.ml",
    "rocq/extracted/eva_infra_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/diff_probe.ml",
    "diff/c99_eva_infra_oracle.c",
    "diff/diff_report.json",
    "tests/test_eva_infra_verified.py",
)
EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ROCQ_IMAGE = "eva-infra-rocq:local"


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorems(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _rocq_report() -> dict[str, Any]:
    return _load_json(ROCQ_DIR / "rocq_report.json")


def _diff_report() -> dict[str, Any]:
    return _load_json(DIFF_DIR / "diff_report.json")


def _witness_lines() -> list[tuple[str, str, str]]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    return re.findall(
        r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=\S+\s+diff=(\S+)\s*$",
        raw,
        re.M,
    )


def _load_driver() -> ModuleType:
    spec = importlib.util.spec_from_file_location("eva_infra_diff_driver", DIFF_DIR / "diff_driver.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_required_files_and_plan_exist() -> None:
    for rel in REQUIRED_FILES:
        assert (PROTO_ROOT / rel).is_file(), f"missing {rel}"
    for v in V_FILES:
        assert (ROCQ_DIR / v).is_file(), f"missing rocq/{v}"
    assert PLAN_DOC.is_file(), f"missing {PLAN_DOC}"


def test_source_hygiene_lf_ascii_no_emoji_no_caches() -> None:
    for v in V_FILES:
        raw = (ROCQ_DIR / v).read_bytes()
        assert b"\r" not in raw, f"CR in {v}"
        assert b"\t" not in raw, f"TAB in {v}"
        assert all(b < 128 for b in raw), f"non-ASCII in {v}"
        lines = raw.decode("utf-8").splitlines()
        assert len(lines) <= 1500, f"{v} exceeds 1,500 LoC ({len(lines)})"
        text = _strip_rocq_comments("\n".join(lines))
        forbidden = re.findall(
            r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
            r"Hypothesis|Hypotheses|Context|Abort)\b",
            text,
        )
        assert not forbidden, f"forbidden declarations in {v}: {forbidden}"
    caches = (
        list(PROTO_ROOT.rglob("*.lia.cache"))
        + list(PROTO_ROOT.rglob("*.nia.cache"))
        + list(PROTO_ROOT.rglob("*.nra.cache"))
    )
    assert not caches, f"solver caches found: {caches}"
    for md in (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC):
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR in {md}"
        txt = raw.decode("utf-8")
        assert not EMOJI_RE.search(txt), f"emoji in {md}"
        # Verify explicit relative markdown links (no bare repo-root file links)
        for target in re.findall(r"\]\(([^)]+)\)", txt):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"


def test_shim_and_dockerfile_parity() -> None:
    mine = (ROCQ_DIR / "zarith_shim.ml").read_bytes()
    ref = (REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    assert mine == ref, "zarith_shim.ml must be byte-identical to fval-verified"

    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    prefix_mine = df_mine.split("LABEL ", 1)[0]
    prefix_ref = df_ref.split("LABEL ", 1)[0]
    assert prefix_mine == prefix_ref, "Dockerfile.rocq RUN layers before LABEL must match model-verified"


def test_dune_composes_read_only_siblings() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name EvaInfraVerified)" in dune_text
    for sib in SIBLING_THEORIES:
        assert sib in dune_text
    assert "compcert" in dune_text
    assert "Flocq" in dune_text


def test_extracted_ocaml_hygiene() -> None:
    ml = EXTRACTED_ML.read_text(encoding="utf-8")
    mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    assert b"\r" not in EXTRACTED_ML.read_bytes()
    assert b"\r" not in EXTRACTED_MLI.read_bytes()
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_defs = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", _rocq_source("EvaInfraApi.v"), re.M)
    mli_vals = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 63


def test_rocq_report_gates_and_assumptions() -> None:
    rep = _rocq_report()
    assert rep["status"] == "passed"
    assert rep["gates_passed"] == 6
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["zero_compcert_parameters_core"] is True
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["shim_identical_to_fval"] is True
    assert rep["extraction_identical_to_committed"] is True
    assert rep["exported_operations_count"] == 63
    total_thms = sum(len(_theorems(v)) for v in V_FILES if v != "Extract.v")
    assert rep["theorem_count"] == total_thms
    assert rep["assumptions_checked"] == total_thms
    assert rep["unexpected_axioms"] == []
    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE))
    assert len(rep["compcert_bridge"]["theorems_naming_exec_stmt_in_statement"]) >= 2
    assert rep["compcert_bridge"]["theorems_naming_eval_expr_in_statement_count"] >= 3


def test_negative_witnesses_match_live_defects() -> None:
    rep = _rocq_report()
    diff = _diff_report()
    entries = _witness_lines()
    assert len(entries) == len(LIVE_DEFECTS)
    stems = {stem for stem, _cls, _diff in entries}
    assert stems == set(LIVE_DEFECTS.keys())
    for w in rep["negative_witnesses"]:
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live"
        assert w["refutations"]
        assert w["fixed_theorems"]
    diff_live = {d["id"]: d for d in diff["live_defects"]}
    assert set(diff_live.keys()) == set(LIVE_DEFECTS.keys())
    for defect_id, issue_num in LIVE_DEFECTS.items():
        assert diff_live[defect_id]["reproduced_live"] is True
        assert diff_live[defect_id]["issue"] == issue_num


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed"
    assert diff["part_a_oracle"]["passed"] is True
    assert diff["part_a_oracle"]["four_way_byte_identical"] is True
    assert diff["part_a_oracle"]["asan_ubsan_clean"] is True
    assert diff["part_a_oracle"]["lines"] >= 30
    assert diff["part_b_live_defects"]["passed"] is True
    assert diff["part_b_live_defects"]["reproduced_count"] == 14
    assert diff["part_c_seeded_snippets"]["passed"] is True
    assert diff["part_c_seeded_snippets"]["total"] == 30
    assert diff["part_c_seeded_snippets"]["failed"] == []
    assert diff["part_d_direct_ocaml"]["passed"] is True
    assert diff["part_e_extracted_replay"]["passed"] is True
    assert diff["part_e_extracted_replay"]["failures_count"] == 0


def test_diff_driver_generates_expected_inputs(tmp_path: Path) -> None:
    driver = _load_driver()
    driver.cmd_gen(tmp_path)
    c_files = (tmp_path / "c_files.txt").read_text(encoding="utf-8").splitlines()
    runs = (tmp_path / "runs.txt").read_text(encoding="utf-8").splitlines()
    assert len(c_files) == 30
    assert len(runs) >= 50
    for name in c_files:
        assert (tmp_path / f"{name}.c").is_file()


@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    # 1. Offline Rocq verify.sh
    stage_rocq = tmp_path / "rocq_stage"
    for d in (
        "ival-verified",
        "fval-verified",
        "offsetmap-verified",
        "cvalue-verified",
        "model-verified",
        "eva-infra-verified",
    ):
        shutil.copytree(REPO_ROOT / d / "rocq", stage_rocq / d / "rocq")
    shutil.copytree(DIFF_DIR, stage_rocq / "eva-infra-verified" / "diff")
    cid = f"evainfra-test-rocq-{uuid.uuid4().hex[:8]}"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                cid,
                ROCQ_IMAGE,
                "bash",
                "-c",
                "cp -r /tmp/src /tmp/work && cd /tmp/work/eva-infra-verified/rocq && bash ./verify.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{stage_rocq}/.", f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
        assert res.returncode == 0, res.stderr[-1000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)

    # 2. Offline 5-part differential suite
    stage_diff = tmp_path / "diff_stage" / "eva-infra-verified"
    shutil.copytree(DIFF_DIR, stage_diff / "diff")
    shutil.copytree(ROCQ_DIR, stage_diff / "rocq")
    cid2 = f"evainfra-test-diff-{uuid.uuid4().hex[:8]}"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                cid2,
                FRAMAC_IMAGE,
                "cp -r /tmp/src /tmp/work && cd /tmp/work/eva-infra-verified/diff && bash ./run_diff.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{tmp_path / 'diff_stage'}/.", f"{cid2}:/tmp/src"], check=True)
        res2 = subprocess.run(["docker", "start", "-a", cid2], check=False, capture_output=True, text=True)
        assert res2.returncode == 0, res2.stderr[-1000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid2], check=False, capture_output=True)
