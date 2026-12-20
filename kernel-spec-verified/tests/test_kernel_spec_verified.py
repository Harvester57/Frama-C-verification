"""Host QA suite for kernel-spec-verified (KernelSpec_core, Stage 37)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_KERNEL_SPEC_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "kernel_spec_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "kernel_spec_core_rocq.mli"
FRAMAC_VERSION = "35.0~~dev (Bromine)"

V_FILES = [
    "KernelSpecTypes.v",
    "PropertyConsolidation.v",
    "GhostNonInterference.v",
    "SpecPopulate.v",
    "ReducValue2Acsl.v",
    "KernelSpecApi.v",
    "KernelSpecCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
DEAD_SHIM_FILES = ("float_shim.ml", "float_shim_stubs.c")
BRIDGE_FILE = "KernelSpecCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/extracted/kernel_spec_core_rocq.ml",
    "rocq/extracted/kernel_spec_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_report.json",
]

# Live defects: witness id -> GitHub issue on Harvester57/Frama-C-verification.
LIVE_DEFECT_ISSUES = {
    "bug_cycle_memo_order": 212,
    "bug_classify_invalid_under_hyp": 213,
    "bug_callsite_fptr_proxy": 214,
    "bug_false_reachable_dead": 215,
    "bug_ghost_builtin_write": 222,
    "bug_ghost_nonterm_call": 223,
    "bug_reduc_nan_false": 224,
    "bug_reduc_float_bound_inward": 225,
    "bug_reduc_congruence_negative": 226,
}
DESIGN_WITNESSES = {
    "design_infer_assigns_ptr_to_ptr",
    "design_asm_memory_clobber",
    "design_allocates_nothing",
}

# Theorems the brief, the documentation and the issues cite: they must exist.
CITED_THEOREMS = {
    "PropertyConsolidation.v": [
        "consolidation_sound",
        "justified_consolidated_valid",
        "false_reachable_reported",
        "consolidation_iter_sound",
        "justified_iter_valid",
        "false_reachable_iter_reported",
        "classify_sound",
        "dump_valid_exact",
        "merge_dead_requires_invalid_hyp",
        "conflict_valid_not_dead",
        "callsite_proxy_sound",
        "proxy_empty_conservative",
        "proxy_direct_agree",
    ],
    "GhostNonInterference.v": [
        "ghost_check_sound",
        "ghost_terminates",
        "ghost_erasure_sound",
        "ghost_check_refines_upstream",
        "ghost_term_frame",
        "ghost_term_terminates",
        "ghost_erasure_term_sound",
        "ghost_check_implies_term",
    ],
    "SpecPopulate.v": [
        "inferred_assigns_sound",
        "populate_assigns_sound",
        "allocates_sound",
        "asm_contract_sound",
        "asm_no_clobber_agree",
    ],
    "ReducValue2Acsl.v": [
        "b2q_exact",
        "value2acsl_sound",
        "congruence_pred_sound",
        "float_bound_exact",
        "reduc_inject_sound",
        "reduc_inject_acyclic",
    ],
    "KernelSpecCompCertBridge.v": ["bridge_ghost_erasure_sound", "bridge_consolidation_clight"],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("KERNEL_SPEC_ROCQ_IMAGE", "kernel-spec-rocq:local")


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
    for ref in ("rte-verified", "wp-qed-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "KernelSpec_core" in df_mine


def test_no_dead_float_shims() -> None:
    for dead in DEAD_SHIM_FILES:
        assert not (ROCQ_DIR / dead).exists(), f"dead float shim still present: {dead}"
    for path in (
        ROCQ_DIR / "Extract.v",
        PROTO_ROOT / "TCB_AUDIT.md",
        EXTRACTED_ML,
        EXTRACTED_MLI,
    ):
        txt = path.read_text(encoding="utf-8")
        assert "float_shim" not in txt and "Float_shim" not in txt, f"stale float shim ref in {path}"
    rep = _rocq_report()
    for dead in DEAD_SHIM_FILES:
        assert dead not in rep["extracted_files"], f"dead shim listed in rocq_report extracted_files: {dead}"
        assert dead not in rep["shim_sha256"], f"dead shim listed in rocq_report shim_sha256: {dead}"


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name KernelSpecVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    header = bridge.split("Import ListNotations")[0]
    for mod in ("Integers", "Floats", "Values", "Memory", "Ctypes", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{mod}\b", header), f"bridge does not import {mod}"
    reduc_header = (ROCQ_DIR / "ReducValue2Acsl.v").read_text(encoding="utf-8").split("Open Scope")[0]
    for mod in ("Flocq", "Binary", "Floats"):
        assert re.search(rf"\b{mod}\b", reduc_header), f"ReducValue2Acsl does not import {mod}"


def test_cited_theorems_exist() -> None:
    for fname, names in CITED_THEOREMS.items():
        thms = set(_theorems(fname))
        for n in names:
            assert n in thms, f"{fname} lacks Theorem {n}"
    bridge = _rocq_source(BRIDGE_FILE)
    assert "ClightBigstep" in (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    assert "exec_stmt function_entry2" in bridge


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "KernelSpecApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 35
    assert len([op for op in mli_vals if op.endswith("_upstream")]) == 10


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
    assert rep["kernel_spec_build_warning_count"] <= 1

    total_thms = sum(len(_theorems(v)) for v in V_FILES if v != "Extract.v")
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v != "Extract.v")
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 85
    assert total_lems == rep["lemma_count"] == 116
    assert rep["total_proved_statements"] == 201
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 56
    assert rep["stdlib_reals_only_count"] == 27
    assert rep["stdlib_reals_and_compcert_count"] == 2
    assert all(t.startswith("KernelSpecCompCertBridge.") for t in rep["stdlib_reals_and_compcert_theorems"])
    closed = set(rep["closed_under_global_context_theorems"])
    for fname in ("PropertyConsolidation.v", "GhostNonInterference.v", "SpecPopulate.v"):
        for name in CITED_THEOREMS[fname]:
            assert f"{Path(fname).stem}.{name}" in closed, f"{name} is not closed under the global context"

    assert rep["exported_operations_count"] == 35
    assert rep["verified_operations_count"] == 25
    assert rep["upstream_operations_count"] == 10

    assert rep["extracted_sha256"]["extracted/kernel_spec_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/kernel_spec_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 12
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    assert rep["notes"] == []
    assert rep["diff_report"]["present"] is True
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES) | DESIGN_WITNESSES
    assert rep["negative_witness_count"] == len(by_id) == 12
    thms = set(_theorems("NegativeWitnesses.v"))
    for wid, w in by_id.items():
        stem = w["stem"]
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms, wid
        assert w["refutations"] and w["fixed_theorems"]
        if wid in LIVE_DEFECT_ISSUES:
            assert w["classification"] == "bug"
            assert w["live_status"] == "confirmed_live", wid
            assert w["diff_report_id"] == wid
        else:
            assert w["classification"] == "design"
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert FRAMAC_VERSION in diff["framac_version"]
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    assert diff["extracted_sha256"]["extracted/kernel_spec_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert diff["extracted_sha256"]["extracted/kernel_spec_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    parts = diff["parts"]
    for key in ("A", "B", "C", "D", "E"):
        assert parts[key]["passed"] is True, key

    a = parts["A"]
    assert a["byte_identical_4way"] and a["sanitizer_clean"]
    assert a["facts_total"] == a["facts_true"] > 0
    assert a["ghost_legal_agree_illegal_differ"] is True

    b = parts["B"]
    assert b["reproducers"] == b["reproducers_confirmed"] == 12
    assert b["controls"] == b["controls_ok"] == 11
    for case in b["cases"]:
        assert (DIFF_DIR / case["file"]).is_file(), case["file"]

    c = parts["C"]
    assert c["mismatch_count"] == 0 and c["mismatches"] == [] and c["live_crashes"] == 0
    assert c["gcc_clang_disagree"] == 0
    assert c["cons_live_eq_upstream"] == c["cons_queries"] > 0
    assert c["cons_verified_valid_observed_false"] == 0
    assert c["ghost_live_eq_upstream"] == c["ghost_programs"]
    assert c["ghost_exec_eq_model"] == c["ghost_programs"]
    assert c["ghost_accepted_verified"] > 0
    assert c["ghost_verified_accepted_ng_disagree"] == 0
    assert c["spec_live_eq_upstream"] == c["spec_cases"]
    assert c["spec_verified_missed"] == 0 and c["asm_verified_missed"] == 0
    assert c["spec_upstream_missed"] > 0
    assert c["reduc_predicates"] == c["reduc_live_eq_upstream_model"] == 225
    assert c["reduc_unmatched_model"] == 0
    assert c["reduc_verified_violations"] == 0 and c["reduc_upstream_violations"] > 0

    d = parts["D"]
    assert d["mismatch_count"] == 0
    assert d["consolidation_live_eq_upstream"] == d["consolidation_queries"] > 0
    assert d["query_order_dependent_answers"] > 0
    assert d["literals_live_eq_q12"] == d["literals"] > 0
    assert d["spec_live_eq_upstream"] == d["spec_cases"]
    assert d["ghost_sweep_live_eq_upstream"] == d["ghost_sweep_programs"] and d["ghost_sweep_errors"] == 0
    assert d["structural_ok"] == len(d["structural_signatures"]) > 0

    e = parts["E"]
    assert e["failures"] == [] and e["checks"] > 0
    assert e["ops_exercised"] == e["ops_declared"] == 35
    assert e["op_calls"]["api_ghost_eval"] >= 500
    assert e["op_calls"]["api_dump"] >= 100
    assert e["op_calls"]["api_classify"] >= 100
    assert len(e["mutants"]) >= 10 and all(m["caught"] for m in e["mutants"])
    scale = e["scale_regression"]
    assert scale["nodes"] == 50
    assert scale["cyclic_status"] == "CValidUnderHyp"
    assert scale["acyclic_status"] == "CValid"
    assert scale["elapsed_ms"] < 50.0
    assert scale["passed"] is True

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES) | (DESIGN_WITNESSES - {"design_allocates_nothing"})
    for defect, x in live.items():
        assert x["reproduced_live"] is True and x["controls_ok"] is True, defect
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert live[defect]["github_issue"] == issue
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())
    assert diff["summary"]["model_vs_live_mismatches"] == 0


def test_cyclic_diamond_50_regression() -> None:
    src = _rocq_source("PropertyConsolidation.v")
    for ident in (
        "pos_of_Z",
        "dedup_db",
        "cstatus_eqb",
        "env_get",
        "step_entry",
        "step_all",
        "iter_fix",
        "consolidate_iter",
    ):
        assert re.search(rf"\b{ident}\b", src), f"missing {ident} in PropertyConsolidation.v"
    assert "Definition consolidate (db : pdb) (p : Z) : cstatus := consolidate_iter db p." in src
    scale = _diff_report()["parts"]["E"]["scale_regression"]
    assert scale["nodes"] == 50
    assert scale["cyclic_status"] == "CValidUnderHyp"
    assert scale["acyclic_status"] == "CValid"
    assert scale["elapsed_ms"] < 50.0
    assert scale["passed"] is True


def test_live_reproducers_cover_every_defect() -> None:
    files = sorted((DIFF_DIR / "live").glob("*.c"))
    assert len(files) == 23
    seen: dict[str, set[str]] = {}
    for f in files:
        txt = f.read_text(encoding="utf-8")
        m = re.search(r"^// DEFECT: ((?:bug|design)_[a-z0-9_]+)$", txt, re.M)
        assert m, f
        role = re.search(r"^// ROLE: (bug|ctrl)$", txt, re.M)
        assert role, f
        assert f.name.startswith("bug_" if role.group(1) == "bug" else "ctrl_"), f
        assert re.search(r"^// RUN: (?:[A-Z_]+=\S+ )*frama-c ", txt, re.M), f
        assert re.search(r"^// EXPECT: (present|absent) ", txt, re.M), f
        seen.setdefault(m.group(1), set()).add(role.group(1))
        issue = re.search(r"^// ISSUE: (\d+)$", txt, re.M)
        if m.group(1) in LIVE_DEFECT_ISSUES:
            assert issue and int(issue.group(1)) == LIVE_DEFECT_ISSUES[m.group(1)], f
    for defect in LIVE_DEFECT_ISSUES:
        assert seen.get(defect) == {"bug", "ctrl"}, f"reproducer or control missing for {defect}"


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
        assert "35.0~~dev" in txt, f"Frama-C version not stated in {md}"
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        stem = defect[len("bug_") :]
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
        assert f"issues/{issue}" in plan, f"missing issue #{issue} in the plan"
        assert stem in readme and stem in plan, defect


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage / "kernel-spec-verified" / "rocq")
    shutil.copytree(DIFF_DIR, stage / "kernel-spec-verified" / "diff")
    for image, workdir, script, marker in (
        (ROCQ_IMAGE, "kernel-spec-verified/rocq", "./verify.sh", "VERIFY PASSED: 6/6 gates."),
        (FRAMAC_IMAGE, "kernel-spec-verified/diff", "./run_diff.sh", "5/5 parts passed"),
    ):
        cid = f"ks-test-{uuid.uuid4().hex[:8]}"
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
