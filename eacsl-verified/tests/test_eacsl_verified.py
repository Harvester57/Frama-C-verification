"""Host QA suite for eacsl-verified (Eacsl_core, Stage 33)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EACSL_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "eacsl_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "eacsl_core_rocq.mli"

V_FILES = [
    "EacslTypes.v",
    "EacslTyping.v",
    "EacslMemory.v",
    "EacslTranslate.v",
    "EacslFloat.v",
    "EacslApi.v",
    "EacslCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
BRIDGE_FILE = "EacslCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/extracted/eacsl_core_rocq.ml",
    "rocq/extracted/eacsl_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_snippets.py",
    "diff/c99_eacsl_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
]

LIVE_DEFECT_ISSUES = {
    "bug_float_literal_trunc": 182,
    "bug_initialized_empty_range": 183,
    "bug_tif_register_unguarded": 184,
    "bug_range_size_stale_n2": 185,
    "bug_quantif_guard_stale_bound": 186,
    "bug_real_cast_arith_crash": 187,
    "bug_ull_bitfield_gmp_crash": 188,
    "bug_rem_int_min_overflow": 189,
    "bug_runtime_shadow_misaligned": 190,
    "bug_exists_conjunct_dropped": 191,
}
SOUNDNESS_DEFECTS = {"bug_float_literal_trunc", "bug_initialized_empty_range", "bug_exists_conjunct_dropped"}
V18_DROPIN_WITNESSES = {
    "bug_real_const_notation": "dropin_real_const_notation",
    "bug_rational_cast_double_rounding": "dropin_rational_cast_double_rounding",
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("EACSL_ROCQ_IMAGE", "eacsl-rocq:local")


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
        assert len(lines) <= 1200, f"{v} exceeds 1,200 LoC ({len(lines)})"
        text = _strip_rocq_comments("\n".join(lines))
        forbidden = re.findall(
            r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
            r"Hypothesis|Hypotheses|Context|Abort)\b",
            text,
        )
        assert not forbidden, f"forbidden declarations in {v}: {forbidden}"
    caches = [p for pat in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in PROTO_ROOT.rglob(pat)]
    assert not caches, f"solver caches found: {caches}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("wp-qed-verified", "model-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "Eacsl_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name EacslVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    for mod in ("Integers", "Floats", "Values", "Memdata", "Memory", "Cop", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{mod}\b", bridge.split("Import ListNotations")[0]), f"bridge does not import {mod}"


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "EacslApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 74
    assert len([op for op in mli_vals if op.endswith("_upstream")]) == 16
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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 184
    assert total_lems == rep["lemma_count"] == 96
    assert rep["total_proved_statements"] == 280
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 146
    assert rep["stdlib_reals_only_count"] == 32
    assert rep["stdlib_reals_and_compcert_count"] == 6
    assert all(t.startswith("EacslCompCertBridge.") for t in rep["stdlib_reals_and_compcert_theorems"])

    assert rep["exported_operations_count"] == 74
    assert rep["verified_operations_count"] == 58
    assert rep["upstream_operations_count"] == 16

    assert rep["extracted_sha256"]["extracted/eacsl_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/eacsl_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 43
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    assert rep["notes"] == []
    assert rep["negative_witness_count"] == len(LIVE_DEFECT_ISSUES) + len(V18_DROPIN_WITNESSES)
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES) | set(V18_DROPIN_WITNESSES)
    thms = set(_theorems("NegativeWitnesses.v"))
    for defect in LIVE_DEFECT_ISSUES:
        w = by_id[defect]
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live", defect
        assert w["diff_report_id"] == defect
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms
        assert w["refutations"] and w["fixed_theorems"]
    for defect, diff_id in V18_DROPIN_WITNESSES.items():
        w = by_id[defect]
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live_dropin", defect
        assert w["diff_report_id"] == diff_id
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
    assert a["lines"] == 1125 and a["facts_total"] == a["facts_true"] == 19
    assert a["record_counts"]["ARITH"] == 1034

    b = parts["B"]
    assert b["passed"]
    assert b["reproducers"] == b["reproducers_confirmed"] == 18
    assert b["controls"] == b["controls_ok"] == 10
    for case in b["cases"]:
        assert (DIFF_DIR / case["file"]).is_file()
        assert case["matches"], case["file"]

    c = parts["C"]
    assert c["passed"] and c["programs"] == 40 and c["checks"] == 1000
    assert c["live_agree_with_truth"] == 1000 and c["mismatches"] == [] and c["crashes"] == []
    assert c["true_checks"] > 0 and c["false_checks"] > 0

    d = parts["D"]
    assert d["passed"] and d["structural_ok"] == len(d["structural_signatures"]) == 13
    probe = d["direct_probe"]
    assert probe["g12_model_agree"] == probe["g12_total"] == 2009
    assert probe["rem_model_agree"] == probe["rem_total"] == 1502
    assert probe["g12_failures"] == [] and probe["rem_failures"] == []

    e = parts["E"]
    assert e["passed"] and e["failures"] == []
    assert e["ops_exercised"] == e["ops_declared"] == 74
    assert e["checks"] == 38132
    assert e["seeded_model_agree"] == e["seeded_cases"] == 1000
    assert len(e["mutants"]) == 4 and all(m["caught"] for m in e["mutants"])
    assert e["live_model_agreement"] and all(x["agrees"] for x in e["live_model_agreement"])
    defects_with_control = {x["defect"] for x in e["live_model_agreement"] if x["case"].startswith("control")}
    assert defects_with_control == set(LIVE_DEFECT_ISSUES)

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert live[defect]["reproduced_live"] is True and live[defect]["controls_ok"] is True
        assert live[defect]["github_issue"] == issue
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())


def test_live_reproducer_headers() -> None:
    files = sorted((DIFF_DIR / "live").glob("*.c"))
    assert len(files) == 28
    for f in files:
        txt = f.read_text(encoding="utf-8")
        assert re.search(r"^// DEFECT: bug_[a-z0-9_]+$", txt, re.M), f
        role = re.search(r"^// ROLE: (bug|control)$", txt, re.M)
        assert role, f
        assert f.name.startswith("bug_" if role.group(1) == "bug" else "ctrl_")
        assert re.search(r"^// ACSL: (pass|fail)$", txt, re.M), f
        assert re.search(r"^// OBSERVED: (pass|fail|ub|ubsan|crash|miscompile)$", txt, re.M), f


def test_typed_translation_ast_exists_and_memory_refinement_regressions() -> None:
    tr_src = _rocq_source("EacslTranslate.v")
    tr_thms = set(_theorems("EacslTranslate.v"))
    for sym in ("AMMachine", "AMGmpz", "tr_term_mode", "tr_pred_typed", "rac_exec_typed", "extract_exists_ast"):
        assert re.search(rf"\b{sym}\b", tr_src), f"missing {sym} in EacslTranslate.v"
    for thm in (
        "tr_typed_correct",
        "tr_term_typed_no_overflow",
        "rac_typed_sound",
        "rac_typed_no_ub",
        "machine_overflow_ub_vs_typed",
        "extract_exists_ast_equiv",
        "tr_exists_ast_sound",
    ):
        assert thm in tr_thms, f"missing theorem {thm} in EacslTranslate.v"

    br_src = _rocq_source(BRIDGE_FILE)
    br_thms = set(_theorems(BRIDGE_FILE))
    for sym in ("blk_refines", "mem_refines", "cop_arith_op", "s_forall_range_loop"):
        assert re.search(rf"\b{sym}\b", br_src), f"missing {sym} in {BRIDGE_FILE}"
    for thm in (
        "bridge_mem_refines_empty",
        "bridge_mem_refines_queries",
        "bridge_mem_refines_load_valid",
        "bridge_mem_refines_alloc",
        "bridge_mem_refines_free",
        "bridge_mem_refines_store_load",
        "bridge_machine_eval_cop_int32",
        "bridge_machine_eval_cop_int64",
        "bridge_type_of_term_cop",
        "bridge_exec_nonempty_quantifier_loop",
    ):
        assert thm in br_thms, f"missing theorem {thm} in {BRIDGE_FILE}"


def test_markdown_hygiene_and_link_resolution() -> None:
    md_files = sorted(PROTO_ROOT.rglob("*.md")) + [PLAN_DOC]
    for md in md_files:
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
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
        assert defect in readme and defect in plan, defect
    assert "35.0~~dev" in readme and "35.0~~dev" in plan


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "rocq_stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage / "eacsl-verified" / "rocq")
    shutil.copytree(DIFF_DIR, stage / "eacsl-verified" / "diff")
    for image, workdir, script, src, marker in (
        (ROCQ_IMAGE, "eacsl-verified/rocq", "./verify.sh", stage, "VERIFY PASSED: 6/6 gates."),
        (FRAMAC_IMAGE, "eacsl-verified/diff", "./run_diff.sh", stage, "status passed: 5/5 parts passed"),
    ):
        cid = f"eacsl-test-{uuid.uuid4().hex[:8]}"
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
            subprocess.run(["docker", "cp", f"{src}/.", f"{cid}:/tmp/src"], check=True)
            res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
            assert res.returncode == 0, (res.stdout + res.stderr)[-2000:]
            assert marker in res.stdout + res.stderr, (res.stdout + res.stderr)[-2000:]
        finally:
            subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)
