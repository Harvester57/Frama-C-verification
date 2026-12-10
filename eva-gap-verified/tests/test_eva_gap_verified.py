"""Host unit tests and offline Docker checks for eva-gap-verified (Stage 50)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import uuid
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
LIVE_DIR = DIFF_DIR / "live"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EVA_GAP_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "eva_gap_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "eva_gap_core_rocq.mli"

V_FILES: tuple[str, ...] = (
    "EvaGapPointerMem.v",
    "EvaGapOffsmValue.v",
    "EvaGapMthreadExt.v",
    "EvaGapEngineDomains.v",
    "EvaGapPartitionWto.v",
    "EvaGapGlueReplacements.v",
    "EvaGapAdapterInvariants.v",
    "EvaGapFloatField.v",
    "EvaGapApi.v",
    "EvaGapCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

LIVE_DEFECT_ISSUES: dict[str, int] = {
    "bug_base_alignof_abs_bits": 430,
    "bug_final_empty_struct_nested_and_union": 431,
    "bug_convert_abs_adjacent_oob": 432,
    "bug_int_set_complement_under_unclamped": 433,
    "bug_mthread_trylock_and_join": 434,
    "bug_recursion_check_spec_skips_unknown_requires": 435,
    "bug_inout_domain_volatile_and_overwrite": 436,
    "bug_simple_memory_remove_top_crash": 437,
    "bug_domain_mode_missing_pretty_crash": 438,
    "bug_rational_of_string_hex_and_zero_exp": 439,
}

GLUE_FIX_ISSUES: tuple[int, ...] = (
    49,
    55,
    68,
    69,
    70,
    71,
    72,
    73,
    74,
    75,
    77,
    78,
    79,
    83,
    87,
    88,
    90,
    94,
    95,
    96,
    100,
    101,
    103,
    124,
)

SEEDED_FAMILIES: set[str] = {"ptr_bit", "split_unroll", "scope_inout", "float_field"}
EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("EVA_GAP_ROCQ_IMAGE", "eva-gap-rocq:local")


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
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


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


@pytest.mark.unit
def test_scaffolding_and_required_files_exist() -> None:
    required = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "zarith_shim.ml",
        ROCQ_DIR / "rocq_report.json",
        EXTRACTED_ML,
        EXTRACTED_MLI,
        DIFF_DIR / "c99_eva_gap_oracle.c",
        DIFF_DIR / "seeded_programs.py",
        DIFF_DIR / "diff_probe_upstream.ml",
        DIFF_DIR / "diff_probe_extracted.ml",
        DIFF_DIR / "diff_driver.py",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        LIVE_DIR / "manifest.json",
        LIVE_DIR / "eg_api_repro.ml",
    ]
    for path in required:
        assert path.is_file(), f"Missing required file: {path}"


@pytest.mark.unit
def test_dockerfile_and_shim_parity() -> None:
    my_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    taint_df = (REPO_ROOT / "taint-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert my_df.split("LABEL ", 1)[0] == taint_df.split("LABEL ", 1)[0], "Dockerfile RUN layers differ from Track B"
    assert "EvaGap_core" in my_df

    my_shim = ROCQ_DIR / "zarith_shim.ml"
    ref_shim = REPO_ROOT / "taint-verified" / "rocq" / "zarith_shim.ml"
    assert _sha256(my_shim) == _sha256(ref_shim), "zarith_shim.ml differs from taint-verified"
    assert not (ROCQ_DIR / "float_shim.ml").exists(), "No float shim expected when floats are not extracted"


@pytest.mark.unit
def test_no_solver_cache_files() -> None:
    caches = [p for pat in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in PROTO_ROOT.rglob(pat)]
    assert caches == [], f"Solver cache files found: {caches}"


@pytest.mark.unit
def test_lf_line_endings_ascii_and_no_emojis() -> None:
    exts = {".v", ".ml", ".mli", ".sh", ".c", ".py", ".md", ".json"}
    files: list[Path] = [PROTO_ROOT / "docker" / "Dockerfile.rocq"]
    for path in PROTO_ROOT.rglob("*"):
        if (
            path.is_file()
            and "__pycache__" not in path.parts
            and (path.suffix in exts or path.name in ("dune", "dune-project"))
        ):
            files.append(path)
    assert files
    for path in files:
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CRLF detected in {path}"
        assert all(b < 128 for b in raw), f"Non-ASCII byte in {path}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {path}"


@pytest.mark.unit
def test_markdown_relative_links_and_citations() -> None:
    docs = [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md"]
    if PLAN_DOC.is_file():
        docs.append(PLAN_DOC)
    for doc in docs:
        assert doc.is_file(), f"Missing doc: {doc}"
        text = doc.read_text(encoding="utf-8")
        for match in MD_LINK_RE.finditer(text):
            target = match.group(1).strip()
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in {doc}"
            rel = target.split("#", 1)[0]
            resolved = (doc.parent / rel).resolve()
            if rel == "../docs/PLAN_EVA_GAP_VERIFIED.md" and not PLAN_DOC.is_file():
                continue
            assert resolved.exists(), f"Broken relative link '{target}' in {doc} -> {resolved}"

    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    rrep = _load_json(ROCQ_DIR / "rocq_report.json")
    drep = _load_json(DIFF_DIR / "diff_report.json")
    assert f"{rrep['theorem_count']} theorems, {rrep['lemma_count']} lemmas" in readme
    assert f"{rrep['total_proved_statements']} proved statements" in readme
    assert f"{rrep['total_proved_statements']} proved statements" in tcb
    assert f"{drep['parts']['E']['mutants_caught']}/{drep['parts']['E']['mutants_total']}" in readme
    for issue in LIVE_DEFECT_ISSUES.values():
        assert f"#{issue}" in readme, f"README.md missing issue #{issue}"
    for glue_id in GLUE_FIX_ISSUES:
        assert f"api_glue_fix_{glue_id}" in readme, f"README.md missing api_glue_fix_{glue_id}"
    for v_name in V_FILES:
        assert v_name in readme, f"README.md missing module {v_name}"


@pytest.mark.unit
def test_rocq_source_and_extracted_hygiene() -> None:
    forbidden = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b")
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(V_FILES), f".v file list mismatch: {on_disk}"
    for v_name in V_FILES:
        stripped = _strip_rocq_comments((ROCQ_DIR / v_name).read_text(encoding="utf-8"))
        m = forbidden.search(stripped)
        assert m is None, f"Forbidden token {m.group(0)!r} in {v_name}"

    bridge = _strip_rocq_comments((ROCQ_DIR / "EvaGapCompCertBridge.v").read_text(encoding="utf-8"))
    assert re.search(r"From\s+compcert\.", bridge), "EvaGapCompCertBridge.v must import upstream compcert directly"

    ml = _strip_rocq_comments(EXTRACTED_ML.read_text(encoding="utf-8"))
    mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    for bad in ("Obj.magic", "Rdefinitions", "Classical"):
        assert bad not in ml and bad not in mli, f"Forbidden {bad} in extracted OCaml"
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)

    mli_ops = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli, re.M)
    assert len(mli_ops) == 148
    for glue_id in GLUE_FIX_ISSUES:
        assert f"api_glue_fix_{glue_id}" in mli_ops, f"Missing api_glue_fix_{glue_id} in .mli"


@pytest.mark.unit
def test_rocq_report_passes_six_gates() -> None:
    rep = _load_json(ROCQ_DIR / "rocq_report.json")
    assert rep["track"] == "B"
    assert rep["tool"] == "rocq"
    assert rep["status"] == "passed"
    assert rep["gates_passed"] == 6
    assert rep["eva_gap_build_warning_count"] == 0
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["zero_compcert_parameters_core"] is True
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["zero_rdefinitions_extracted"] is True
    assert rep["zero_classical_extracted"] is True
    assert rep["extraction_identical_to_committed"] is True
    assert rep["unexpected_axioms"] == []
    assert rep["assumptions_checked"] == rep["theorem_count"] == 295
    assert rep["closed_under_global_context_count"] == 291
    assert rep["stdlib_reals_only_count"] == 4
    assert rep["stdlib_reals_and_compcert_count"] == 0
    assert rep["exported_operations_count"] == 148
    assert rep["verified_operations_count"] == 135
    assert rep["upstream_operations_count"] == 13
    assert rep["negative_witness_count"] == len(LIVE_DEFECT_ISSUES)
    assert all(w["live_status"] == "confirmed_live" for w in rep["negative_witnesses"])
    assert rep["extracted_sha256"]["extracted/eva_gap_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/eva_gap_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    assert rep["shim_sha256"]["zarith_shim.ml"] == _sha256(ROCQ_DIR / "zarith_shim.ml")


@pytest.mark.unit
def test_diff_report_five_parts_passed() -> None:
    diff = _load_json(DIFF_DIR / "diff_report.json")
    assert diff["status"] == "passed"
    assert diff["passed"] is True
    assert diff["parts_passed"] == 5
    assert diff["network"] == "none"
    parts = diff["parts"]
    assert all(parts[p]["passed"] for p in "ABCDE")
    assert parts["A"]["four_way_identical"] is True
    assert parts["A"]["asan_ubsan_clean"] is True
    assert parts["A"]["oracle_lines"] == 167
    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES)
    assert parts["B"]["reproduced_count"] == len(LIVE_DEFECT_ISSUES)
    assert parts["C"]["programs"] == 32
    assert parts["C"]["four_way_identical"] is True
    assert parts["C"]["asan_ubsan_clean"] is True
    assert parts["C"]["soundness_disagreements"] == 0
    assert parts["C"]["harness_failures"] == 0
    assert parts["D"]["checks"] >= 25
    assert parts["D"]["failures"] == []
    assert parts["E"]["failures"] == []
    assert parts["E"]["oracle_disagreements"] == 0
    assert parts["E"]["api_ops_exercised"] == parts["E"]["api_ops_total"] == 148
    assert parts["E"]["api_ops_missing"] == []
    assert parts["E"]["mutants_caught"] == parts["E"]["mutants_total"] == 13
    assert parts["E"]["property_checks"] >= 3500

    live_map = {d["id"]: d for d in diff["live_defects"]}
    assert set(live_map) == set(LIVE_DEFECT_ISSUES)
    for did, issue in LIVE_DEFECT_ISSUES.items():
        d = live_map[did]
        assert d["github_issue"] == issue
        assert d["reproduced_live"] is True
        assert d["controls_ok"] is True
        assert d["exec_ok"] is True
        assert d["model_witness_ok"] is True


@pytest.mark.unit
def test_live_manifest_files_exist() -> None:
    man = _load_json(LIVE_DIR / "manifest.json")
    assert {d["id"] for d in man["defects"]} == set(LIVE_DEFECT_ISSUES)
    for d in man["defects"]:
        assert d["github_issue"] == LIVE_DEFECT_ISSUES[d["id"]]
        assert d["reproducers"] and d["controls"]
        for run in d["reproducers"] + d["controls"]:
            sources = re.findall(r"[A-Za-z0-9_]+\.c\b", " ".join(run["cmd"]))
            for s in sources:
                assert (LIVE_DIR / run["cwd"] / s).is_file(), f"Missing live source {s}"
        for ex in d["exec"]:
            assert (LIVE_DIR / ex["file"]).is_file(), f"Missing exec file {ex['file']}"


@pytest.mark.unit
def test_seeded_corpus_deterministic(tmp_path: Path) -> None:
    dir1 = tmp_path / "run1"
    dir2 = tmp_path / "run2"
    for out_dir in (dir1, dir2):
        res = subprocess.run(
            [sys.executable, str(DIFF_DIR / "seeded_programs.py"), str(out_dir), "--count", "16", "--seed", "42"],
            check=True,
            capture_output=True,
            text=True,
        )
        assert "generated 16" in res.stdout
    meta1 = json.loads((dir1 / "partc_meta.json").read_text(encoding="utf-8"))
    assert {r["family"] for r in meta1} == SEEDED_FAMILIES
    assert (dir1 / "partc_meta.json").read_bytes() == (dir2 / "partc_meta.json").read_bytes()


@pytest.mark.integration
@pytest.mark.skipif(
    not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker integration tests"
)
def test_offline_docker_diff_and_verify(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    for sib in ("ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified"):
        shutil.copytree(REPO_ROOT / sib / "rocq", stage / sib / "rocq")
    shutil.copytree(PROTO_ROOT, stage / "eva-gap-verified", ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "eva-gap-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
        (ROCQ_IMAGE, "eva-gap-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"evagap-test-{uuid.uuid4().hex[:8]}"
        try:
            subprocess.run(
                [
                    "docker",
                    "create",
                    "--network=none",
                    "--name",
                    cid,
                    image,
                    "bash",
                    "-lc",
                    f"cp -r /tmp/src /tmp/work && cd /tmp/work/{workdir} && bash {script}",
                ],
                check=True,
            )
            subprocess.run(["docker", "cp", f"{stage}/.", f"{cid}:/tmp/src"], check=True)
            res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
            assert res.returncode == 0, (res.stdout + res.stderr)[-2000:]
            assert marker in res.stdout + res.stderr, (res.stdout + res.stderr)[-2000:]
        finally:
            subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)
