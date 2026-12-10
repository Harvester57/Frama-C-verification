"""Host QA suite for cil-verified (Cil_core, Stage 34)."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import uuid
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_CIL_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "cil_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "cil_core_rocq.mli"
FRAMAC_COMMIT = "438c6df4c2"

V_FILES = [
    "CilTypes.v",
    "CilConstFold.v",
    "CilFloatFold.v",
    "CilLayout.v",
    "CilInit.v",
    "CilApi.v",
    "CilCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
BRIDGE_FILE = "CilCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/extracted/cil_core_rocq.ml",
    "rocq/extracted/cil_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/gen_c99_oracle.py",
    "diff/c99_cil_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "diff/live/show.h",
]

LIVE_DEFECT_ISSUES = {
    "bug_constfold_overflow_wrap": 199,
    "bug_constfold_absorb_ub": 200,
    "bug_constfold_int_to_float_double_round": 201,
    "bug_hexfloat_single_double_round": 202,
    "bug_const_subst_zero_fallback": 203,
    "bug_const_subst_volatile": 204,
    "bug_desig_brace_reinit_stale": 205,
    "bug_union_multi_designator_rejected": 206,
    "bug_sizeof_vla_call_rejected": 207,
    "bug_constexpr_lnot_logic_rejected": 208,
    "bug_packed_zero_width_bitfield_layout": 209,
    "bug_constfold_logical_unnormalized": 210,
}
NON_SOUNDNESS_DEFECTS = {
    "bug_union_multi_designator_rejected",
    "bug_sizeof_vla_call_rejected",
    "bug_constexpr_lnot_logic_rejected",
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("CIL_ROCQ_IMAGE", "cil-rocq:local")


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


def _witness_lines() -> dict[str, str]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    return dict(re.findall(r"WITNESS stem=([a-z0-9_]+) class=bug lines=(\S+) diff=bug_", raw))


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


def test_text_files_lf_and_ascii() -> None:
    patterns = ("*.py", "*.ml", "*.mli", "*.c", "*.h", "*.sh", "*.v", "*.md", "*.json")
    files = [p for pat in patterns for p in PROTO_ROOT.rglob(pat) if "_build" not in p.parts]
    assert files
    for f in files:
        raw = f.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {f}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {f}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("wp-qed-verified", "eacsl-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "Cil_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    head = bridge.split("Import ListNotations")[0]
    for mod in ("Integers", "Floats", "Values", "Ctypes", "Cop", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{mod}\b", head), f"bridge does not import {mod}"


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "CilApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 47
    assert len([op for op in mli_vals if op.endswith("_upstream")]) == 11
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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 121
    assert total_lems == rep["lemma_count"] == 109
    assert rep["total_proved_statements"] == 230
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 86
    assert rep["stdlib_reals_only_count"] == 32
    assert rep["stdlib_reals_and_compcert_count"] == 3
    assert all(t.startswith("CilCompCertBridge.") for t in rep["stdlib_reals_and_compcert_theorems"])

    assert rep["exported_operations_count"] == 47
    assert rep["verified_operations_count"] == 36
    assert rep["upstream_operations_count"] == 11

    assert rep["extracted_sha256"]["extracted/cil_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/cil_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())

    bridge_thms = _theorems(BRIDGE_FILE)
    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(bridge_thms) == 24
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True
    for expected in (
        "bridge_fold_arith",
        "bridge_fold_div",
        "bridge_fold_mod",
        "bridge_fold_shl",
        "bridge_fold_shr",
        "bridge_fold_bitwise",
        "bridge_fold_cmp",
        "bridge_fold_binop",
        "bridge_const_fold_cop",
        "bridge_need_cast",
    ):
        assert expected in bridge_thms, expected
    assert "bridge_need_cast_short_int" not in bridge_thms
    assert "EACSL_CORE" not in (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    assert rep["notes"] == []
    assert rep["diff_report"]["present"] is True and rep["diff_report"]["status"] == "passed"
    assert rep["negative_witness_count"] == len(LIVE_DEFECT_ISSUES)
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES)
    thms = set(_theorems("NegativeWitnesses.v"))
    witness_lines = _witness_lines()
    assert set(f"bug_{s}" for s in witness_lines) == set(LIVE_DEFECT_ISSUES)
    for defect, w in by_id.items():
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["live_status"] == "confirmed_live", defect
        assert w["diff_report_id"] == defect
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms
        assert any(t.startswith(f"companion_{stem}_") for t in thms), defect
        assert w["companions"], defect
        for ref in witness_lines[stem].split(","):
            assert re.fullmatch(r"src/[a-z0-9_/]+\.ml:\d+(-\d+)?", ref), ref
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["framac_source_commit"] == FRAMAC_COMMIT
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    parts = diff["parts"]

    a = parts["A"]
    assert a["passed"] and a["byte_identical"] and len(a["builds"]) == 5
    assert a["lines"] == 666 == sum(a["families"].values())

    b = parts["B"]
    assert b["passed"]
    assert b["reproducers"] == b["reproducers_confirmed"] == 12
    assert b["controls"] == b["controls_ok"] == 12
    assert b["evidence_runs"] == b["evidence_ok"] == 5

    c = parts["C"]
    assert c["passed"] and c["programs"] == 48 and c["observations"] == 1713
    assert c["unexplained"] == [] and c["ground_truth_and_model_agree"] == 48
    explained = c["live_mismatch_explained_by_confirmed_defect"]
    assert c["three_way_agree"] + len(explained) == 48
    assert {x["defect"] for x in explained} <= set(LIVE_DEFECT_ISSUES)
    for case in c["cases"]:
        assert case["compilers_agree"] and case["ubsan_clean"]
        assert case["python_truth_agrees"] and case["model_agrees"], case["program"]

    d = parts["D"]
    assert d["passed"] and sorted(d["machdeps"]) == ["x86_32", "x86_64"]
    assert d["structural_ok"] == len(d["structural_signatures"]) == 33
    assert d["unexplained"] == 0 and d["upstream_model_agree"] == d["cases"] == 12754
    assert d["verified_model_agree"] + d["verified_disagree_explained"] == d["cases"]
    assert d["live_signatures"] and all(s["ok"] for s in d["live_signatures"])
    for name, fam in d["families"].items():
        assert fam["agree"] == fam["cases"] > 0, name

    e = parts["E"]
    assert e["passed"] and e["failures"] == []
    assert e["ops_exercised"] == e["ops_declared"] == 47
    assert e["checks"] == 31791
    assert e["oracle_agree"] == e["oracle_records"] == 666
    assert e["seeded_cases"] == 48 and e["seeded_predictions"] == 1713
    assert len(e["mutants"]) == 7 and all(m["caught"] for m in e["mutants"])

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        rec = live[defect]
        assert rec["reproduced_live"] is True and rec["controls_ok"] is True, defect
        assert rec["status"] == "confirmed_live" and rec["github_issue"] == issue
        assert rec["model_agreement"]["agrees"] is True, defect
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())
    assert diff["summary"]["mutants_caught"] >= 4 and diff["summary"]["seeded_programs"] >= 40


def test_live_reproducer_headers() -> None:
    files = sorted((DIFF_DIR / "live").glob("*.c"))
    bugs = [f for f in files if f.name.startswith("bug_")]
    ctrls = [f for f in files if f.name.startswith("ctrl_")]
    evs = [f for f in files if f.name.startswith("ev_")]
    assert len(bugs) == len(ctrls) == len(LIVE_DEFECT_ISSUES) and len(evs) == 4
    assert len(files) == len(bugs) + len(ctrls) + len(evs)
    for f in bugs:
        assert f.stem in LIVE_DEFECT_ISSUES
        assert f.read_text(encoding="utf-8").startswith(f"/* {f.stem}:"), f
    for f in ctrls:
        defect = "bug_" + f.stem[len("ctrl_") :]
        assert defect in LIVE_DEFECT_ISSUES
        assert f.read_text(encoding="utf-8").startswith(f"/* Control of {defect}:"), f
    for f in evs:
        assert f.read_text(encoding="utf-8").startswith("/* Evidence for bug_"), f


def _load_diff_module(name: str) -> ModuleType:
    mod_name = f"_cil_verified_diff_{name}"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    spec = importlib.util.spec_from_file_location(mod_name, DIFF_DIR / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        sys.modules.pop(mod_name, None)
        raise
    return module


def test_oracle_is_regenerated_from_generator() -> None:
    gen = _load_diff_module("gen_c99_oracle")
    assert gen.gen() == (DIFF_DIR / "c99_cil_oracle.c").read_text(encoding="utf-8")


def test_seeded_programs_are_deterministic() -> None:
    seeded = _load_diff_module("seeded_programs")
    first = seeded.generate_programs(42, 48)
    second = seeded.generate_programs(42, 48)
    assert len(first) == 48
    assert [p.source for p in first] == [p.source for p in second]
    assert sum(len(p.truth) for p in first) > 1000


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
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
        assert defect in readme and defect in plan, defect
    assert "issues/211" in readme and "#211" in plan
    for doc in (readme, plan):
        assert "35.0~~dev" in doc and FRAMAC_COMMIT in doc


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage / "cil-verified" / "rocq", ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(DIFF_DIR, stage / "cil-verified" / "diff")
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "cil-verified/diff", "./run_diff.sh", "status passed: 5/5 parts passed"),
        (ROCQ_IMAGE, "cil-verified/rocq", "./verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"cil-test-{uuid.uuid4().hex[:8]}"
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
                    f"cp -r /tmp/src /tmp/work && cd /tmp/work/{workdir} && timeout 3000 bash {script}",
                ],
                check=True,
            )
            subprocess.run(["docker", "cp", f"{stage}/.", f"{cid}:/tmp/src"], check=True)
            res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
            assert res.returncode == 0, (res.stdout + res.stderr)[-2000:]
            assert marker in res.stdout + res.stderr, (res.stdout + res.stderr)[-2000:]
        finally:
            subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)
