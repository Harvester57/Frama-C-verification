"""Host QA suite for eva-glue-verified (EvaGlue_core, Stage 36)."""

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
PATCH_DIR = PROTO_ROOT / "patches"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_EVA_GLUE_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "eva_glue_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "eva_glue_core_rocq.mli"
PATCH_FILE = PATCH_DIR / "fix_198_and_adapters.patch"

V_FILES = [
    "EvaGlueTypes.v",
    "EvaAlarmset.v",
    "EvaEvalMonad.v",
    "EvaEqualityCoop.v",
    "EvaParameters.v",
    "DropinAdapters.v",
    "EvaGlueApi.v",
    "EvaGlueCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "EvaGlueCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/extracted/eva_glue_core_rocq.ml",
    "rocq/extracted/eva_glue_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/run_diff.ps1",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_eva_glue_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "patches/fix_198_and_adapters.patch",
    "patches/validate_patch.sh",
    "patches/validate_patch.py",
    "patches/run_validation.ps1",
    "patches/patch_validation_report.json",
]

LIVE_DEFECT_ISSUES = {
    "bug_eq_free": 198,
    "bug_eq_scope": 198,
    "bug_59_free_dangling": 198,
    "bug_eq_inconsistent_bottom": 198,
    "bug_precision3": 198,
    "bug_precision_then_override": 216,
    "bug_shift_lhs_message_direction": 217,
    "bug_help_unknown_option": 218,
}
# Rocq witness stem (NegativeWitnesses.v) -> differential id
WITNESS_DIFF = {
    "eq_coop_eval": "bug_eq_free",
    "eq_coop_scope": "bug_eq_scope",
    "eq_coop_free_maybe": "bug_59_free_dangling",
    "eq_coop_inconsistent_bottom": "bug_eq_inconsistent_bottom",
    "precision_enables_equality": "bug_precision3",
    "precision_overrides_user_option": "bug_precision_then_override",
    "shift_lhs_message_direction": "bug_shift_lhs_message_direction",
    "help_unknown_option": "bug_help_unknown_option",
}
DESIGN_STEMS = {"eq_coop_compound_atom", "hull_zero_test"}

# Theorems the documentation and the issues cite: they must exist.
CITED_THEOREMS = {
    "EvaAlarmset.v": [
        "union_sound",
        "inter_sound",
        "combine_sound",
        "inter_consistent",
        "combine_consistent",
        "inter_none_absorbs",
        "inter_none_false_inconsistent",
        "find_union",
        "find_inter",
    ],
    "EvaEvalMonad.v": ["product_sound", "emitted_expr_sound", "emitted_lval_sound", "indeterminate_copy_sound"],
    "EvaEqualityCoop.v": [
        "eq_coop_fixed_sound",
        "eq_coop_upstream_suppresses",
        "eq_coop_upstream_unsound",
        "cv_lval_sound",
    ],
    "EvaParameters.v": [
        "prec_set_user_kept_iff",
        "precision_enables_equality_domain",
        "precision_disjoint_from_correctness",
    ],
    "DropinAdapters.v": [
        "view_of_bits_sound",
        "intern_injective",
        "float_key_injective",
        "float_key_signed_zero",
        "bit_to_byte_sound",
        "bitfield_bytes_covered",
        "over_sound",
        "under_sound",
        "covers_base_requirements",
        "fast_incl_sound",
        "fast_join_sound",
        "int_itv_bijection",
        "fval_bijection",
        "hull_sound",
        "stub_restores_mode",
    ],
    "EvaGlueCompCertBridge.v": [
        "bridge_free_invalidates",
        "bridge_cmp_dangling_undefined",
        "bridge_exec_cmp_live",
        "bridge_exec_cmp_dangling_stuck",
        "bridge_free_list_invalidates",
        "bridge_alloc_step_matches",
        "bridge_free_step_matches",
        "bridge_freed_block_dangling",
        "bridge_eq_coop_fixed_preserves_freed_alarm",
        "bridge_eq_coop_upstream_suppresses_freed_alarm",
        "bridge_free_list_preserves_freed_alarm",
        "bridge_witness_free_states",
    ],
    "NegativeWitnesses.v": [
        "refute_buggy_eq_coop_eval_alarmset_none",
        "fixed_eq_coop_eval_preserves_alarms",
        "fixed_eq_coop_eval_satisfies_spec",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
ROCQ_IMAGE = os.environ.get("EVA_GLUE_ROCQ_IMAGE", "eva-glue-rocq:local")
DIFF_IMAGE = os.environ.get("EVA_GLUE_DIFF_IMAGE", "framac-dropin-src:local")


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
    return re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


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


def _patch_report() -> dict[str, Any]:
    return _load_json(PATCH_DIR / "patch_validation_report.json")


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
    builds = [p for pat in ("*.vo", "*.vos", "*.vok", "*.glob") for p in ROCQ_DIR.rglob(pat)]
    assert not builds, f"build outputs found: {builds}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    for absent in ("float_shim.ml", "float_shim_stubs.c"):
        assert not (ROCQ_DIR / absent).exists(), f"{absent} shipped although floats are not extracted"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("rte-verified", "eacsl-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "EvaGlue_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name EvaGlueVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")
    header = bridge.split("Import ListNotations")[0]
    for mod in ("Integers", "Values", "Memory", "Ctypes", "Cop", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{mod}\b", header), f"bridge does not import {mod}"


def test_cited_theorems_exist() -> None:
    for fname, names in CITED_THEOREMS.items():
        thms = set(_theorems(fname))
        for n in names:
            assert n in thms, f"{fname} lacks Theorem {n}"


def test_extracted_ocaml_hygiene_and_exports() -> None:
    ml_bytes = EXTRACTED_ML.read_bytes()
    mli_bytes = EXTRACTED_MLI.read_bytes()
    for raw, label in ((ml_bytes, ".ml"), (mli_bytes, ".mli")):
        assert b"\r" not in raw, f"CR in extracted {label}"
        assert all(b < 128 for b in raw), f"non-ASCII in extracted {label}"
        text = raw.decode("utf-8")
        for bad in ("Obj.magic", "Rdefinitions", "Classical", "Float_shim"):
            assert bad not in text, f"{bad} found in extracted {label}"
    ml = ml_bytes.decode("utf-8")
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_defs = re.findall(
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "EvaGlueApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 54
    assert len([op for op in mli_vals if op.endswith("_upstream")]) == 6
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert op in harness, f"{op} not exercised by the Part E harness"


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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 95
    assert total_lems == rep["lemma_count"] == 60
    assert rep["total_proved_statements"] == 155
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 82
    assert rep["stdlib_reals_only_count"] == 11
    assert rep["stdlib_reals_and_compcert_count"] == 2
    assert all(t.startswith("EvaGlueCompCertBridge.") for t in rep["stdlib_reals_and_compcert_theorems"])

    assert rep["exported_operations_count"] == 54
    assert rep["verified_operations_count"] == 48
    assert rep["upstream_operations_count"] == 6

    assert rep["extracted_sha256"]["extracted/eva_glue_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/eva_glue_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())
    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 14
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    assert rep["notes"] == []
    by_stem = {w["stem"]: w for w in rep["negative_witnesses"]}
    assert set(by_stem) == set(WITNESS_DIFF) | DESIGN_STEMS
    thms = set(_theorems("NegativeWitnesses.v"))
    for stem, diff_id in WITNESS_DIFF.items():
        w = by_stem[stem]
        assert w["classification"] == "bug", stem
        assert w["live_status"] == "confirmed_live", stem
        assert w["diff_report_id"] == diff_id
        assert w["refutations"] and w["fixed_theorems"], stem
        assert any(t.startswith(f"refute_buggy_{stem}") for t in thms)
    for stem in DESIGN_STEMS:
        assert by_stem[stem]["classification"] == "design"
        assert by_stem[stem]["refutations"] and by_stem[stem]["fixed_theorems"]
    assert "fixed_eq_coop_eval_preserves_alarms" in by_stem["eq_coop_eval"]["fixed_theorems"]
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    parts = diff["parts"]

    a = parts["A"]
    assert a["passed"] and a["byte_identical_4way"] and a["harness_errors"] == []
    assert a["controls"] == a["controls_clean"] == 15
    assert a["ub_variants_flagged_by_asan"] == 4

    b = parts["B"]
    assert b["passed"]
    assert b["reproducers"] == b["reproducers_confirmed"] == len(LIVE_DEFECT_ISSUES)
    assert b["controls"] == b["controls_ok"] == len(LIVE_DEFECT_ISSUES)
    for case in b["cases"]:
        assert (DIFF_DIR / case["file"]).is_file()
        assert case["expectations_hold"], case["file"]

    c = parts["C"]
    assert c["passed"] and c["programs"] == 48 and c["frama_c_runs"] == 384 and c["frama_c_crashes"] == []
    assert c["ground_truth_vs_model_cv_status_agree"] == 48
    summary = diff["summary"]
    assert summary["seeded_model_verified_soundness_misses"] == 0
    assert summary["seeded_native_eq_soundness_misses"] > 0

    d = parts["D"]
    assert d["passed"] and d["lines_agree"] == d["lines_total"] == 58968
    assert d["find_disagreements"] == 0 and d["is_empty_disagreements"] == 0
    assert d["structural_ok"] == len(d["structural_signatures"]) == 19
    assert d["witness_range_mismatches"] == []

    e = parts["E"]
    assert e["passed"] and e["failures"] == []
    assert e["ops_exercised"] == e["ops_declared"] == 54
    assert e["mutants_total"] == e["mutants_killed"] == len(e["mutants"]) == 30

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect in LIVE_DEFECT_ISSUES:
        assert live[defect]["reproduced_live"] is True and live[defect]["controls_ok"] is True
    assert summary["github_issues"] == sorted(set(LIVE_DEFECT_ISSUES.values()))


def test_live_reproducer_headers() -> None:
    files = sorted(p for p in (DIFF_DIR / "live").iterdir() if p.suffix in (".c", ".sh"))
    assert len(files) == 2 * len(LIVE_DEFECT_ISSUES)
    defects = set()
    for f in files:
        raw = f.read_bytes()
        assert b"\r" not in raw and all(b < 128 for b in raw), f
        txt = raw.decode("ascii")
        m = re.search(r"^(?://|#) DEFECT: (bug_[a-z0-9_]+)$", txt, re.M)
        assert m, f
        defects.add(m.group(1))
        role = re.search(r"^(?://|#) ROLE: (bug|ctrl)$", txt, re.M)
        assert role, f
        assert f.name.startswith("bug_" if role.group(1) == "bug" else "ctrl_")
        issue = re.search(r"^(?://|#) ISSUE: (\d+)$", txt, re.M)
        assert issue and int(issue.group(1)) == LIVE_DEFECT_ISSUES[m.group(1)], f
        assert re.search(r"^(?://|#) EXPECT: ", txt, re.M), f
        assert re.search(r"^(?://|#) OBSERVED: .+$", txt, re.M), f
    assert defects == set(LIVE_DEFECT_ISSUES)


def test_patch_and_validation_report() -> None:
    raw = PATCH_FILE.read_bytes()
    assert b"\r" not in raw and all(b < 128 for b in raw)
    text = raw.decode("ascii")
    touched = re.findall(r"^diff --git a/(\S+) b/", text, re.M)
    assert touched == [
        "dropin-integration/eva_plugins/verified_equality/NOTES.md",
        "dropin-integration/eva_plugins/verified_equality/verified_equality.ml",
    ]
    assert "-        v, Alarmset.none" in text and "+        v, Alarmset.all" in text
    rep = _patch_report()
    assert rep["patch"]["sha256"] == _sha256(PATCH_FILE)
    assert rep["patch"]["applies_cleanly"] is True
    s = rep["summary"]
    assert s["status"] == "passed" and s["issue_198_fixed"] is True
    assert s["regressions"] == 0 and s["unified_run"] is True
    # The Alarmset.all fix restores 3 cvalue false alarms on upstream equality.c
    # (weak-update reads that native equality legitimately proves initialized).
    assert s["precision_regressions"] == 3
    eq = rep["upstream_equality_tests"]["value/equality.c#1"]
    assert eq["precision_regressions"] == 3 and eq["true_positives"] == 0 and eq["unexpected"] == 0
    added = sorted(d["alarm"] for d in eq["differences"] if d["kind"] == "alarm_added")
    assert added == ["74: \\initialized(p)", "78: \\initialized(p)", "97: \\initialized(p)"]
    assert all(d["classification"] == "precision regression" for d in eq["differences"])
    others = [t for name, t in rep["upstream_equality_tests"].items() if name != "value/equality.c#1"]
    assert all(t["precision_regressions"] == 0 and t["unexpected"] == 0 for t in others)
    assert rep["track1"]["cases"] == rep["track1"]["baseline_pass"] == rep["track1"]["patched_pass"] == 54
    assert rep["unified"]["cases"] == rep["unified"]["patched_pass"] == 73
    assert rep["unified"]["baseline_pass"] == 72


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
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "feat/unified-dropin" not in readme and "feat/unified-dropin" not in tcb
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
        assert defect in readme and defect in plan, defect
    assert "framac-analysis:latest" in readme


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "rocq_stage"
    shutil.copytree(REPO_ROOT / "fval-verified" / "rocq", stage / "fval-verified" / "rocq")
    shutil.copytree(ROCQ_DIR, stage / "eva-glue-verified" / "rocq")
    shutil.copytree(DIFF_DIR, stage / "eva-glue-verified" / "diff")
    cid = f"eva-glue-test-{uuid.uuid4().hex[:8]}"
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
                "-lc",
                "cp -r /tmp/src /tmp/work && cd /tmp/work/eva-glue-verified/rocq && bash ./verify.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{stage}/.", f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
        assert res.returncode == 0, (res.stdout + res.stderr)[-2000:]
        assert "VERIFY PASSED: 6/6 gates." in res.stdout + res.stderr
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "diff_stage"
    eg = stage / "eva-glue-verified"
    shutil.copytree(DIFF_DIR, eg / "diff")
    shutil.copytree(ROCQ_DIR, eg / "rocq")
    (eg / "patches").mkdir(parents=True, exist_ok=True)
    shutil.copy2(PATCH_FILE, eg / "patches" / PATCH_FILE.name)
    diff_out_stale = eg / "diff" / "diff_report.json"
    if diff_out_stale.exists():
        diff_out_stale.unlink()
    shutil.copytree(REPO_ROOT / "dropin-integration" / "eva_plugins", stage / "dropin-integration" / "eva_plugins")
    for sibling in ("inout-sign", "equality", "taint", "symbolic-locs", "fval"):
        shutil.copytree(REPO_ROOT / f"{sibling}-verified" / "rocq", stage / f"{sibling}-verified" / "rocq")
    cid = f"eva-glue-diff-test-{uuid.uuid4().hex[:8]}"
    out_report = tmp_path / "diff_report.json"
    try:
        subprocess.run(
            [
                "docker",
                "create",
                "--network=none",
                "--name",
                cid,
                DIFF_IMAGE,
                "bash",
                "-lc",
                "cp -r /tmp/src /tmp/work && DIFF_BUILD_DIR=/tmp/build DIFF_OUT=/tmp/out_diff_report.json "
                "bash /tmp/work/eva-glue-verified/diff/run_diff.sh",
            ],
            check=True,
        )
        subprocess.run(["docker", "cp", f"{stage}/.", f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], check=False, capture_output=True, text=True)
        assert res.returncode == 0, (res.stdout + res.stderr)[-2000:]
        subprocess.run(["docker", "cp", f"{cid}:/tmp/out_diff_report.json", str(out_report)], check=True)
        rep = _load_json(out_report)
        assert rep["status"] == "passed" and rep["parts_passed"] == 5
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)
