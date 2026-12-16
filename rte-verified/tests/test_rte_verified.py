"""Host QA suite for rte-verified (Rte_core, Stage 35)."""

from __future__ import annotations

import hashlib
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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_RTE_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "rte_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "rte_core_rocq.mli"

V_FILES = [
    "RteTypes.v",
    "RteFloat.v",
    "RteSem.v",
    "RteAlarms.v",
    "RteGen.v",
    "RteStmt.v",
    "RteApi.v",
    "RteSoundBase.v",
    "RteSound.v",
    "RteSoundStmt.v",
    "RteMono.v",
    "RteCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
BRIDGE_FILE = "RteCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/extracted/rte_core_rocq.ml",
    "rocq/extracted/rte_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_rte_oracle.c",
    "diff/probe_cases.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
]

LIVE_DEFECT_ISSUES = {
    "bug_f2i_typedef_dst": 192,
    "bug_f2i_enum_dst": 193,
    "bug_f2i_real_arith_pred": 194,
    "bug_zero_length_var_unguarded": 195,
    "bug_shift_trivial_false_invalid": 196,
    "bug_shift_trivial_zoverflow_crash": 197,
}
SOUNDNESS_DEFECTS = {
    "bug_f2i_typedef_dst",
    "bug_f2i_enum_dst",
    "bug_f2i_real_arith_pred",
    "bug_zero_length_var_unguarded",
}

# Theorems the documentation and the issues cite: they must exist.
CITED_THEOREMS = {
    "RteSound.v": ["rte_exp_sound", "rte_lval_sound", "rte_exp_sound_all", "rte_expr_sound"],
    "RteSoundStmt.v": ["rte_instr_sound", "annotate_sound", "annotate_land_ok", "land_eager_fails"],
    "RteMono.v": [
        "rte_exp_mono",
        "rte_instr_mono",
        "rte_exp_trivial_subset",
        "rte_instr_trivial_subset",
        "shift_invalid_alarm_false",
    ],
    "RteAlarms.v": [
        "div_pred_exact",
        "index_pred_exact",
        "shift_pred_exact",
        "overflow_pred_exact",
        "f2i_pred_exact",
        "f2i_pred_exact32",
        "finite_pred_exact64",
        "finite_pred_exact32",
        "nan_pred_exact64",
        "nan_pred_exact32",
        "pointer_value_pred_exact",
        "bool_pred_exact",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("RTE_ROCQ_IMAGE", "rte-rocq:local")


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


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorems(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemmas(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _rocq_report() -> dict[str, Any]:
    return _load_json(ROCQ_DIR / "rocq_report.json")


def _diff_report() -> dict[str, Any]:
    return _load_json(DIFF_DIR / "diff_report.json")


def test_required_files_and_plan_exist() -> None:
    for rel in REQUIRED_FILES:
        assert (PROTO_ROOT / rel).is_file(), f"missing {rel}"
    on_disk_v = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk_v == sorted(V_FILES), f"unexpected .v files: {on_disk_v}"
    assert PLAN_DOC.is_file(), f"missing {PLAN_DOC}"


def test_rocq_source_hygiene_and_no_caches() -> None:
    for v in V_FILES:
        raw = (ROCQ_DIR / v).read_bytes()
        assert b"\r" not in raw, f"CR line ending in {v}"
        assert b"\t" not in raw, f"TAB character in {v}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {v}"
        lines = raw.decode("utf-8").splitlines()
        assert len(lines) <= 1500, f"{v} exceeds 1,500 LoC ({len(lines)})"
        text = _strip_rocq_comments("\n".join(lines))
        forbidden = re.findall(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b", text)
        assert not forbidden, f"forbidden declarations in {v}: {forbidden}"
        # Variable / Hypothesis only inside a Section (discharged at End)
        depth = 0
        for line in text.splitlines():
            if re.match(r"^\s*Section\s+\w+\s*\.", line):
                depth += 1
            if re.match(r"^\s*End\s+\w+\s*\.", line):
                depth -= 1
            if re.search(r"\b(Variable|Variables|Hypothesis|Hypotheses|Context)\b", line):
                assert depth > 0, f"top-level section declaration in {v}: {line.strip()}"
        assert depth == 0, f"unbalanced Section/End in {v}"
    caches = [p for pat in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in PROTO_ROOT.rglob(pat)]
    assert not caches, f"solver caches found: {caches}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("wp-qed-verified", "eacsl-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "Rte_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name RteVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    header = bridge.split("Import ListNotations")[0]
    for mod in ("Integers", "Floats", "Values", "Memory", "Ctypes", "Cop", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{mod}\b", header), f"bridge does not import {mod}"


def test_cited_theorems_exist() -> None:
    for fname, names in CITED_THEOREMS.items():
        thms = set(_theorems(fname))
        for n in names:
            assert n in thms, f"{fname} lacks Theorem {n}"
    gen = _rocq_source("RteGen.v")
    for alias in ("rte_expr", "rte_lval", "shift_overflow_trivial"):
        assert re.search(rf"^Definition {alias}\b", gen, re.M), alias
    assert re.search(r"^Definition f2i_pred\b", _rocq_source("RteAlarms.v"), re.M)
    assert re.search(r"^Definition invalid_implies_false\b", _rocq_source("RteMono.v"), re.M)
    sound_src = _rocq_source("RteSound.v")
    for circular in ("finite_alarm_self", "pointer_value_self", "float_self", "bool_self"):
        assert circular not in sound_src, f"circular helper {circular} reintroduced in RteSound.v"


def test_extracted_ocaml_hygiene_and_exports() -> None:
    ml_bytes = EXTRACTED_ML.read_bytes()
    mli_bytes = EXTRACTED_MLI.read_bytes()
    for raw, label in ((ml_bytes, ".ml"), (mli_bytes, ".mli")):
        assert b"\r" not in raw, f"CR in extracted {label}"
        assert all(b < 128 for b in raw), f"non-ASCII in extracted {label}"
        text = raw.decode("utf-8")
        for bad in ("Obj.magic", "Rdefinitions", "Classical"):
            assert bad not in text, f"{bad} found in extracted {label}"
    ml = ml_bytes.decode("utf-8")
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_defs = re.findall(
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "RteApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 45
    assert len([op for op in mli_vals if op.endswith("_upstream")]) == 10
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert f'"{op}"' in harness, f"{op} not listed in the Part E harness"


def test_rocq_report_gates_counts_and_hashes() -> None:
    rep = _rocq_report()
    assert rep["track"] == "B" and rep["tool"] == "rocq" and rep["status"] == "passed"
    assert rep["gates_passed"] == 6 and len(rep["gates"]) == 6
    assert rep["admitted_count"] == 0
    for key in (
        "zero_custom_axioms",
        "zero_compcert_parameters_core",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "zero_rdefinitions_extracted",
        "zero_classical_extracted",
        "shim_identical_to_fval",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rep[key] is True, key
    assert rep["rocq_version"].startswith("The Rocq Prover, version 9.2")
    assert rep["ocaml_version"] == "5.5.2"

    total_thms = sum(len(_theorems(v)) for v in V_FILES if v != "Extract.v")
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v != "Extract.v")
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 80
    assert total_lems == rep["lemma_count"] == 192
    assert rep["total_proved_statements"] == 272
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 19
    assert rep["stdlib_reals_only_count"] == 57
    assert rep["stdlib_reals_and_compcert_count"] == 4
    assert all(t.startswith("RteCompCertBridge.") for t in rep["stdlib_reals_and_compcert_theorems"])

    assert rep["exported_operations_count"] == 45
    assert rep["verified_operations_count"] == 35
    assert rep["upstream_operations_count"] == 10

    assert rep["extracted_sha256"]["extracted/rte_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/rte_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 21
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    assert rep["notes"] == []
    assert rep["negative_witness_count"] == len(LIVE_DEFECT_ISSUES)
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES)
    thms = set(_theorems("NegativeWitnesses.v"))
    for defect, w in by_id.items():
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live", defect
        assert w["diff_report_id"] == defect
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms
        assert w["refutations"] and w["fixed_theorems"]
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    parts = diff["parts"]

    a = parts["A"]
    assert a["passed"] and a["byte_identical_4way"] and a["sanitizer_clean"]
    assert a["lines"] == 2609 and a["facts_total"] == a["facts_true"] == 11
    assert a["record_counts"]["ARITH"] == 2268

    b = parts["B"]
    assert b["passed"]
    assert b["reproducers"] == b["reproducers_confirmed"] == 8
    assert b["controls"] == b["controls_ok"] == 6
    for case in b["cases"]:
        assert (DIFF_DIR / case["file"]).is_file()
        assert case["expectations_hold"] and case["sanitizer_agrees"], case["file"]

    c = parts["C"]
    assert c["passed"] and c["programs"] == 40 and c["statements"] == 1000
    assert c["live_vs_upstream_model_agree"] == c["live_vs_verified_model_agree"] == 1000
    assert c["invalid_status_mismatch"] == 0 and c["live_crashes"] == 0
    assert c["verified_unsound"] == [] and c["false_alarms"] == [] and c["mismatch_count"] == 0
    assert c["runs"] == 320
    assert c["runs_with_ub"] == c["verified_guard_fails_at_ub_statement"] == 248
    assert c["ub_free_runs_without_failing_guard"] == 72
    assert c["ub_free_runs_without_failing_guard"] >= c["min_ub_free_share"] * c["runs"]

    d = parts["D"]
    assert d["passed"] and d["cases"] == d["cases_agree"] == 19
    assert d["structural_ok"] == len(d["structural_signatures"]) == 6
    for case in ("pc_f2i_typedef", "pc_f2i_enum", "pc_zero_len", "pc_shift_max", "pc_shift_huge"):
        assert case in d["verified_differs_on"], case

    e = parts["E"]
    assert e["passed"] and e["failures"] == []
    assert e["ops_exercised"] == e["ops_declared"] == 45
    assert e["checks"] == 2643 and e["oracle_records_checked"] == 2598
    assert e["sweeps"]["sum_verified_unsound"] == 0 and e["sweeps"]["sum_upstream_unsound"] > 0
    assert len(e["mutants"]) == 5 and all(m["caught"] for m in e["mutants"])

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert live[defect]["reproduced_live"] is True and live[defect]["controls_ok"] is True
        assert live[defect]["github_issue"] == issue
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())


def test_live_reproducer_headers() -> None:
    companion = {
        "ctrl_f2i_real_arith_pred_wp.c",
        "exec_f2i_real_arith_pred.c",
        "repro_f2i_real_arith_pred_wp.c",
    }
    all_files = sorted((DIFF_DIR / "live").glob("*.c"))
    files = [f for f in all_files if f.name not in companion]
    assert {f.name for f in all_files if f.name in companion} == companion
    assert len(files) == 14
    defects = set()
    for f in files:
        txt = f.read_text(encoding="utf-8")
        m = re.search(r"^// DEFECT: (bug_[a-z0-9_]+)$", txt, re.M)
        assert m, f
        defects.add(m.group(1))
        role = re.search(r"^// ROLE: (bug|ctrl)$", txt, re.M)
        assert role, f
        assert f.name.startswith("bug_" if role.group(1) == "bug" else "ctrl_")
        assert re.search(r"^// UB: (yes|no|na)$", txt, re.M), f
        assert re.search(r"^// EXPECT: (present|absent|crash) ", txt, re.M), f
        assert re.search(r"^// OBSERVED: .+$", txt, re.M), f
    assert defects == set(LIVE_DEFECT_ISSUES)


def test_markdown_hygiene_and_link_resolution() -> None:
    for md in (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC):
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {md}"
        txt = raw.decode("utf-8")
        assert not EMOJI_RE.search(txt), f"emoji found in {md}"
        for target in re.findall(r"\]\(([^)]+)\)", txt):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"
            resolved = (md.parent / target.split("#", 1)[0]).resolve()
            assert resolved.exists(), f"broken markdown link {target!r} in {md}"
        assert "35.0~~dev (Bromine)" in txt, f"Frama-C version not stated in {md}"
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
        assert defect in readme and defect in plan, defect
    assert "framac-analysis:latest" in readme


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "rocq_stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage / "rte-verified" / "rocq")
    shutil.copytree(DIFF_DIR, stage / "rte-verified" / "diff")
    for image, workdir, script, marker in (
        (ROCQ_IMAGE, "rte-verified/rocq", "./verify.sh", "VERIFY PASSED: 6/6 gates."),
        (FRAMAC_IMAGE, "rte-verified/diff", "./run_diff.sh", "status passed: 5/5 parts passed"),
    ):
        cid = f"rte-test-{uuid.uuid4().hex[:8]}"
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
