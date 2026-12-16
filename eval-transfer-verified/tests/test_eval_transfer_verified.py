"""Host unit tests and Docker integration tests for eval-transfer-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EVAL_TRANSFER_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "eval_transfer_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "eval_transfer_core_rocq.mli"

V_FILES: tuple[str, ...] = (
    "ValuationTypes.v",
    "ForwardEval.v",
    "BackwardEval.v",
    "TransferStmt.v",
    "EvalTransferApi.v",
    "EvalTransferCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

MAX_V_FILE_LINES = 1500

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

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# Stem of each confirmed live defect and its issue on Harvester57/Frama-C-verification.
LIVE_DEFECTS: tuple[tuple[str, int], ...] = (
    ("eq_bitfield_trunc", 111),
    ("asm_written_formal", 112),
    ("f2u128_overflow", 113),
)

TRAPS: tuple[str, ...] = (
    "trap_volatile_record_reduction",
    "trap_narrow_cast_backward",
    "trap_unconverted_case",
)

API_VALUES: tuple[str, ...] = tuple(
    """
et_env et_state et_cell_range et_cell_const et_top_cell et_cell et_mem_member
et_obs_cell et_is_bottom et_alarm_code et_eval et_eval_member et_valuation et_record
et_reduce_valuation et_assume et_assume_alarms et_assign et_assign_alarms et_copy_struct
et_copy_struct_alarms et_switch_cases et_switch_default et_case_conv et_havoc_callee
et_call et_exec reductness_code et_exported_ops
""".split()
)

SHIMS: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EXPECTED_SNIPPETS = 56
EXPECTED_ORACLE_LINES = 213

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
ROCQ_IMAGE = os.environ.get("EVAL_TRANSFER_ROCQ_IMAGE", "eval-transfer-rocq:local")
FRAMAC_IMAGE = os.environ.get("FRAMAC_ANALYSIS_IMAGE", "framac-analysis:latest")
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 3600
STAGING_IGNORE = shutil.ignore_patterns("_build", "__pycache__", "*.vo", "*.vok", "*.vos", "*.glob", ".*.aux")


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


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


def _theorems(fname: str) -> list[str]:
    text = _strip_rocq_comments(_read(ROCQ_DIR / fname))
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", text, re.M)


def _load_rocq_report() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(_read(ROCQ_DIR / "rocq_report.json"))
    return data


def _load_diff_report() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(_read(DIFF_DIR / "diff_report.json"))
    return data


def _assert_rocq_report_valid(rep: dict[str, Any]) -> None:
    assert rep["status"] == "passed"
    assert rep["gates"] == list(GATE_NAMES)
    assert rep["gates_passed"] == 6
    assert rep["admitted_count"] == 0
    for flag in (
        "zero_custom_axioms",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rep[flag] is True, flag
    assert rep["unexpected_axioms"] == []
    assert set(rep["allowed_stdlib_reals_axioms"]) == set(ALLOWED_REALS_AXIOMS)
    assert rep["stdlib_reals_and_compcert_count"] == 0
    assert rep["composition"]["sibling_theories"] == list(SIBLING_THEORIES)


def _assert_diff_report_valid(rep: dict[str, Any]) -> None:
    assert rep["status"] == "passed" and rep["passed"] is True
    assert rep["failures"] == []
    assert rep["frama_c_version"].startswith("35.0~~dev")
    parts = rep["parts"]
    assert parts["A_c99_oracle"]["lines"] == EXPECTED_ORACLE_LINES
    assert parts["A_c99_oracle"]["byte_identical"] is True
    assert parts["C_seeded_snippets"]["snippets"] == EXPECTED_SNIPPETS
    assert parts["C_seeded_snippets"]["eva_sound_on_all_runs"] == EXPECTED_SNIPPETS
    # most guards must hold on some concrete input (the others are vacuous)
    assert parts["C_seeded_snippets"]["nonempty_snippets"] >= EXPECTED_SNIPPETS - 8
    assert parts["D_direct_checks"]["checks"] == parts["D_direct_checks"]["passed"]
    part_e = parts["E_extracted_ocaml"]
    assert part_e["oracle_lines_ok"] == part_e["oracle_lines_replayed"] == EXPECTED_ORACLE_LINES
    assert part_e["snippets_ok"] == part_e["snippets_checked"] == EXPECTED_SNIPPETS
    ids = [b["bug_id"] for b in rep["known_bugs"]]
    assert ids == [f"bug_{stem}" for stem, _ in LIVE_DEFECTS]
    for bug, (_, issue) in zip(rep["known_bugs"], LIVE_DEFECTS, strict=True):
        assert bug["github_issue"] == issue
        assert bug["reproduced_live"] is True
        assert bug["eval_transfer_core_sound"] is True


def _run_offline_docker_job(
    *,
    image: str,
    command: list[str],
    copy_src: Path,
    container_out: str,
    host_out: Path,
    name_prefix: str,
    timeout: int,
) -> subprocess.CompletedProcess[str]:
    name = f"{name_prefix}-{uuid.uuid4().hex[:8]}"
    create = ["docker", "create", "--network=none", "--name", name, "--entrypoint", "bash", image, *command]
    subprocess.run(create, check=True, capture_output=True, text=True)
    try:
        subprocess.run(["docker", "cp", f"{copy_src}{os.sep}.", f"{name}:/tmp/src"], check=True, capture_output=True)
        proc = subprocess.run(["docker", "start", "-a", name], capture_output=True, text=True, timeout=timeout)
        subprocess.run(["docker", "cp", f"{name}:{container_out}", str(host_out)], capture_output=True)
        return proc
    finally:
        subprocess.run(["docker", "rm", "-f", name], capture_output=True)


# ----------------------------------------------------------------------------
# Layout and hygiene
# ----------------------------------------------------------------------------


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    for fname in V_FILES:
        assert (ROCQ_DIR / fname).is_file(), fname
    for rel in (
        "rocq/dune",
        "rocq/dune-project",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "rocq/extracted/eval_transfer_core_rocq.ml",
        "rocq/extracted/eval_transfer_core_rocq.mli",
        "docker/Dockerfile.rocq",
        "diff/run_diff.sh",
        "diff/diff_check.py",
        "diff/diff_probe.ml",
        "diff/c99_eval_transfer_oracle.c",
        "diff/diff_report.json",
        "diff/repro/bug_eq_bitfield_trunc.c",
        "diff/repro/bug_asm_written_formal.c",
        "diff/repro/control_asm_assign.c",
        "diff/repro/bug_f2u128_overflow.c",
        "README.md",
        "TCB_AUDIT.md",
    ):
        assert (PROTO_ROOT / rel).is_file(), rel
    assert PLAN_DOC.is_file()
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(V_FILES)


@pytest.mark.unit
def test_rocq_modules_stay_small() -> None:
    for fname in V_FILES:
        n = len(_read(ROCQ_DIR / fname).splitlines())
        assert n < MAX_V_FILE_LINES, f"{fname} has {n} lines"


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    for path in PROTO_ROOT.rglob("*"):
        assert not path.name.endswith((".lia.cache", ".nia.cache", ".nra.cache")), path
        assert path.suffix not in {".vo", ".vok", ".vos", ".glob"}, path
        assert "_build" not in path.parts, path


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    dune = _read(ROCQ_DIR / "dune")
    m = re.search(r"\(theories\s+([^)]*)\)", dune)
    assert m is not None
    theories = m.group(1).split()
    assert theories == ["Stdlib", "Flocq", "compcert", *SIBLING_THEORIES]
    assert "(name EvalTransferVerified)" in dune
    used = "\n".join(_read(ROCQ_DIR / f) for f in V_FILES)
    for theory in ("IvalVerified", "EngineVerified"):
        assert f"From {theory} Require" in used, theory


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    bridge = _read(ROCQ_DIR / "EvalTransferCompCertBridge.v")
    assert "From compcert.cfrontend Require Import Ctypes Cop Clight." in bridge
    assert "From compcert.lib Require Import" in bridge
    for fname in V_FILES:
        text = _strip_rocq_comments(_read(ROCQ_DIR / fname))
        assert not re.search(r"^\s*(Module|Inductive)\s+(Int|Int64|Ptrofs|Mem|Clight)\b", text, re.M), fname


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    for shim in SHIMS:
        ours = (ROCQ_DIR / shim).read_bytes()
        theirs = (REPO_ROOT / "fval-verified" / "rocq" / shim).read_bytes()
        assert ours == theirs, shim


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_model() -> None:
    def head(path: Path) -> str:
        text = _read(path)
        return text[: text.index("LABEL")]

    ours = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    model = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert head(ours) == head(model)
    assert "EvalTransfer_core" in _read(ours)


@pytest.mark.unit
def test_text_files_use_lf_ascii_no_tabs_no_emojis() -> None:
    suffixes = {".v", ".ml", ".mli", ".c", ".sh", ".py", ".md", ".json"}
    files = [p for p in PROTO_ROOT.rglob("*") if p.is_file() and p.suffix in suffixes]
    files.append(PLAN_DOC)
    for path in files:
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CR in {path}"
        if path.suffix in {".v", ".sh", ".py", ".md"}:
            assert all(b < 128 for b in raw), f"non-ASCII byte in {path}"
        if path.suffix in {".v", ".md", ".py"}:
            assert b"\t" not in raw, f"TAB in {path}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    pat = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort|admit)\b"
    )
    for fname in V_FILES:
        text = _strip_rocq_comments(_read(ROCQ_DIR / fname))
        assert not pat.search(text), fname


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract = _strip_rocq_comments(_read(ROCQ_DIR / "Extract.v"))
    directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract, re.M)
    theorems = [f"{f[:-2]}.{t}" for f in V_FILES if f != "Extract.v" for t in _theorems(f)]
    assert sorted(directives) == sorted(theorems)
    assert len(set(directives)) == len(directives)


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    ml = _read(EXTRACTED_ML)
    mli = _read(EXTRACTED_MLI)
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    api = _read(ROCQ_DIR / "EvalTransferApi.v")
    mli_names = set(re.findall(r"^val\s+(\w+)\s*:", _read(EXTRACTED_MLI), re.M))
    for name in API_VALUES:
        assert re.search(rf"^Definition\s+{name}\b", api, re.M), name
        assert name in mli_names, name
    m = re.search(r"^Definition et_exported_ops : Z := (\d+)\.", api, re.M)
    assert m is not None
    assert int(m.group(1)) == len(API_VALUES) - 1
    extract = _read(ROCQ_DIR / "Extract.v")
    assert f"(* EVAL_TRANSFER_CORE: {len(API_VALUES)} values. *)" in extract
    assert _load_rocq_report()["exported_operations_count"] == len(API_VALUES) - 1


@pytest.mark.unit
def test_verify_script_has_six_gates() -> None:
    import tomllib

    script = _read(ROCQ_DIR / "verify.sh")
    assert "tools/verify/run_verify.py" in script
    runner = _read(REPO_ROOT / "tools" / "verify" / "run_verify.py")
    for i in range(1, 7):
        assert f"[{i}/6]" in runner
    assert "VERIFY PASSED:" in runner
    cfg = tomllib.loads(_read(ROCQ_DIR / "stage.toml"))
    assert tuple(cfg["stage"]["rocq_files"]) == V_FILES
    dep_dirs = " ".join(d["dir"] for d in cfg["build"]["deps"])
    for domain in SIBLING_DOMAINS:
        assert domain in dep_dirs, domain


# ----------------------------------------------------------------------------
# Reports
# ----------------------------------------------------------------------------


@pytest.mark.unit
def test_rocq_report_green() -> None:
    _assert_rocq_report_valid(_load_rocq_report())


@pytest.mark.unit
def test_rocq_report_matches_sources() -> None:
    rep = _load_rocq_report()
    by_file = {f: len(_theorems(f)) for f in V_FILES}
    assert rep["theorems_by_file"] == by_file
    assert rep["theorem_count"] == sum(by_file.values()) == rep["assumptions_checked"]
    assert rep["rocq_loc_by_file"] == {f: len(_read(ROCQ_DIR / f).splitlines()) for f in V_FILES}
    assert rep["closed_under_global_context_count"] + rep["stdlib_reals_only_count"] == rep["theorem_count"]


@pytest.mark.unit
def test_diff_report_green() -> None:
    _assert_diff_report_valid(_load_diff_report())


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    nw_raw = _read(ROCQ_DIR / "NegativeWitnesses.v")
    witnesses = re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M)
    assert [w[0] for w in witnesses] == [f"bug_{stem}" for stem, _ in LIVE_DEFECTS]
    assert all(a == b for a, b in witnesses)
    theorems = _theorems("NegativeWitnesses.v")
    for stem, _ in LIVE_DEFECTS:
        assert f"refute_buggy_{stem}" in theorems, stem
        assert f"fixed_{stem}" in theorems, stem
    assert sorted(t for t in theorems if t.startswith("trap_")) == sorted(TRAPS)
    documented = re.findall(r"^\s*-\s+\[(trap_[A-Za-z0-9_']+)\]:", nw_raw, re.M)
    assert sorted(documented) == sorted(TRAPS)
    report = _load_rocq_report()
    assert sorted(report["negative_witnesses"]) == [f"bug_{stem}" for stem, _ in sorted(LIVE_DEFECTS)]


@pytest.mark.unit
def test_reproducers_are_embedded_in_the_diff_suite() -> None:
    run_diff = _read(DIFF_DIR / "run_diff.sh")
    for stem, _ in LIVE_DEFECTS:
        assert f"bug_{stem}" in run_diff, stem
    assert "--network" not in run_diff  # the caller provides isolation
    check = _read(DIFF_DIR / "diff_check.py")
    for stem, issue in LIVE_DEFECTS:
        assert f'"bug_id": "bug_{stem}"' in check, stem
        assert f'"github_issue": {issue}' in check, stem


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rep = _load_rocq_report()
    diff = _load_diff_report()
    readme = _read(PROTO_ROOT / "README.md")
    plan = _read(PLAN_DOC)
    figures = [
        f"{rep['theorem_count']} theorems",
        f"{rep['lemma_count']} lemmas",
        f"{rep['exported_operations_count']} operations",
        f"{diff['parts']['A_c99_oracle']['lines']} oracle lines",
        f"{len(LIVE_DEFECTS)} live defects",
        f"{diff['parts']['C_seeded_snippets']['snippets']} snippets",
    ]
    for figure in figures:
        assert figure in readme, f"README.md does not state: {figure}"
        assert figure in plan, f"plan does not state: {figure}"
    assert f"{rep['rocq_loc_total']} lines" in readme
    assert f"{rep['rocq_loc_total']} lines" in plan
    assert f"{diff['parts']['C_seeded_snippets']['concrete_runs']} concrete runs" in readme
    for stem, issue in LIVE_DEFECTS:
        link = f"https://github.com/Harvester57/Frama-C-verification/issues/{issue}"
        assert link in readme and link in plan, stem
        assert f"`bug_{stem}`" in readme and f"`bug_{stem}`" in plan, stem
    assert "no upstream bug report is created in this repository" in readme
    tcb = _read(PROTO_ROOT / "TCB_AUDIT.md")
    for needle in ("zarith_shim.ml", "Classical_Prop.classic", "IvalCompCertBridge", "rich-engine-rocq"):
        assert needle in tcb or needle in readme, needle


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = _read(PLAN_DOC)
    assert "Status: COMPLETED" in plan
    assert "claude/eval-transfer-verified" in plan
    assert "Deviations" in plan


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_path in MARKDOWN_DOCS:
        text = _read(md_path)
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


# ----------------------------------------------------------------------------
# Docker integration (offline)
# ----------------------------------------------------------------------------


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    shutil.copytree(PROTO_ROOT, stage_repo / "eval-transfer-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=ROCQ_IMAGE,
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/eval-transfer-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_out="/tmp/work/eval-transfer-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="eval-transfer-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert "VERIFY PASSED: 6/6 gates." in proc.stdout
    rep = json.loads(_read(out_file))
    _assert_rocq_report_valid(rep)
    checked_in = _load_rocq_report()
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "eval-transfer-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"],
        copy_src=stage,
        container_out="/tmp/work/diff/diff_report.json",
        host_out=out_file,
        name_prefix="eval-transfer-verified-diff",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"diff/run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    rep = json.loads(_read(out_file))
    _assert_diff_report_valid(rep)
    assert rep == _load_diff_report(), "Regenerated diff_report.json differs from the checked-in report"
