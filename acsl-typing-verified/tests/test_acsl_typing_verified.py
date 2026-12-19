"""Host QA suite for acsl-typing-verified (AcslTyping_core, Stage 40)."""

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
LIVE_DIR = DIFF_DIR / "live"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_ACSL_TYPING_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "acsl_typing_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "acsl_typing_core_rocq.mli"

V_FILES = [
    "AcslTypes.v",
    "AcslUnify.v",
    "AcslLogicConst.v",
    "AcslFold.v",
    "AcslCoerce.v",
    "AcslSpec.v",
    "AcslInductive.v",
    "AcslTyping.v",
    "AcslScope.v",
    "AcslSame.v",
    "NegativeWitnesses.v",
    "AcslTypingApi.v",
    "AcslCompCertBridge.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "AcslCompCertBridge.v"
# Files allowed to import CompCert / Flocq floats (the literal rounding of
# AcslCoerce, the witnesses, the bridge and the extraction directives).
COMPCERT_IMPORTERS = {"AcslCoerce.v", "NegativeWitnesses.v", "AcslCompCertBridge.v", "Extract.v"}
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/acsl_typing_core_rocq.ml",
    "rocq/extracted/acsl_typing_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_acsl_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "diff/live/manifest.json",
]
MARKDOWN_FILES = [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC]

LIVE_DEFECT_ISSUES = {
    "bug_numeric_coerce_inexact_literal": 236,
    "bug_pxor_true": 237,
    "bug_constfold_div_mod_euclid": 238,
    "bug_same_behavior_allocation": 239,
    "bug_numeric_coerce_bool_cast": 240,
    "bug_inductive_positivity_ite_xor": 241,
    "bug_ptr_minus_incompatible": 242,
}
DESIGN_WITNESSES = {"design_implicit_int_sign"}
# Defects whose live disagreements the seeded Part C corpus attributes.
SEEDED_DEFECTS = {"bug_pxor_true", "bug_numeric_coerce_bool_cast"}

# Theorems the interface and the issues cite: they must exist.
CITED_THEOREMS = {
    "AcslLogicConst.v": [
        "pand_sound",
        "por_sound",
        "pimplies_sound",
        "pif_sound",
        "piff_sound",
        "peval_sound",
        "pxor_sound",
    ],
    "AcslFold.v": ["fold_sound", "fold_div_mod_zero_none"],
    "AcslCoerce.v": [
        "numeric_coerce_preserves",
        "suffixed_literal_exact",
        "is_exact_float_spec",
        "truncate_int_width_in_range",
        "type_acsl_wchar_in_range",
        "check_acsl_narrow_char_codes_sound",
    ],
    "AcslSpec.v": ["merge_complete"],
    "AcslInductive.v": ["check_def_monotone", "check_def_has_lfp", "lfp_fixpoint", "lfp_least"],
    "AcslTyping.v": ["implicit_ok_preserves", "type_ptr_sub_compatible", "cast_bool_is_ne_zero"],
    "AcslUnify.v": ["unify_sound", "unify_refl", "is_instance_sound", "occurs_no_unifier"],
    "AcslScope.v": ["let_elim", "tsubst_sound", "default_label_ok", "lemma_rejects_here"],
    "AcslSame.v": ["is_same_pred_sound", "is_same_cterm_sound", "expr_to_term_correct"],
    "AcslTypingApi.v": [
        "api_fold_spec",
        "api_peval_spec",
        "api_pxor_spec",
        "api_numeric_coerce_spec",
        "api_merge_spec",
        "api_check_def_spec",
        "api_unify_spec",
        "api_type_ptr_sub_spec",
        "api_implicit_int_spec",
        "api_wrap_spec",
        "api_is_exact_float_spec",
        "api_truncate_int_width_spec",
        "api_type_acsl_wchar_spec",
        "api_check_acsl_narrow_char_codes_spec",
    ],
    "AcslCompCertBridge.v": [
        "bridge_cast_bool_two",
        "bridge_divs_example",
        "bridge_fold_div_compcert",
        "bridge_literal_01_inexact",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
WITNESS_RE = re.compile(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$", re.M
)
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("ACSL_ROCQ_IMAGE", "acsl-typing-rocq:local")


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


def _witness_catalogue() -> list[tuple[str, str, str, str]]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    entries: list[tuple[str, str, str, str]] = WITNESS_RE.findall(raw)
    assert len(entries) == len(re.findall(r"^\s*WITNESS\b", raw, re.M)), "malformed WITNESS line"
    return entries


def test_required_files_exist() -> None:
    for rel in REQUIRED_FILES:
        assert (PROTO_ROOT / rel).is_file(), f"missing {rel}"
    on_disk_v = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk_v == sorted(V_FILES), f"unexpected .v files: {on_disk_v}"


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


def test_text_file_hygiene() -> None:
    patterns = ("*.sh", "*.py", "*.ml", "*.mli", "*.c", "*.json", "*.md", "Dockerfile*", "dune*")
    files = {p for pat in patterns for p in PROTO_ROOT.rglob(pat) if "__pycache__" not in p.parts}
    assert files
    for f in sorted(files):
        raw = f.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {f}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {f}"
        assert not EMOJI_RE.search(raw.decode("utf-8")), f"emoji in {f}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "rte-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "LABEL " in df_mine
    assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], "RUN layers differ from rte-verified"
    assert "AcslTyping_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name AcslTypingVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = _rocq_source(BRIDGE_FILE)
    for mod in ("Integers", "Floats", "Ctypes", "Cop"):
        assert re.search(rf"\b{mod}\b", bridge.split("Import ListNotations")[0]), f"bridge does not import {mod}"
    importers = {v for v in V_FILES if re.search(r"From\s+compcert\.", _rocq_source(v))}
    assert importers <= COMPCERT_IMPORTERS, f"unexpected CompCert importers: {importers - COMPCERT_IMPORTERS}"
    assert BRIDGE_FILE in importers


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
        for bad in ("Obj.magic", "Rdefinitions", "Classical"):
            assert bad not in text, f"{bad} found in extracted {label}"
    ml = ml_bytes.decode("utf-8")
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_defs = re.findall(
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "AcslTypingApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == len(set(mli_vals)) == 57
    upstream = [op for op in mli_vals if op.endswith("_upstream")]
    assert len(upstream) == 13
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert f"let {op} " in harness and f'mk "{op}"' in harness, f"{op} not recorded by the Part E harness"
    extract = _rocq_source("Extract.v")
    assert 'Extraction "acsl_typing_core_rocq.ml"' in extract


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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 127
    assert total_lems == rep["lemma_count"] == 53
    assert rep["total_proved_statements"] == 180
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 121
    assert rep["stdlib_reals_only_count"] == 6
    assert rep["stdlib_reals_and_compcert_count"] == 0
    for t in rep["stdlib_reals_only_theorems"]:
        assert t.split(".")[0] in ("AcslCoerce", "AcslSame", "NegativeWitnesses", "AcslCompCertBridge"), t

    assert rep["exported_operations_count"] == 57
    assert rep["verified_operations_count"] == 44
    assert rep["upstream_operations_count"] == 13

    assert rep["extracted_sha256"]["extracted/acsl_typing_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/acsl_typing_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())
        if v != "Extract.v":
            assert rep["theorems_by_file"][v] == len(_theorems(v)), v

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 14
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    entries = _witness_catalogue()
    stems = {f"{cls}_{stem}": diff for stem, cls, _lines, diff in entries}
    assert set(stems) == set(LIVE_DEFECT_ISSUES) | DESIGN_WITNESSES
    for defect in LIVE_DEFECT_ISSUES:
        assert stems[defect] == defect
    for design in DESIGN_WITNESSES:
        assert stems[design] == "none"
    for _stem, _cls, lines, _diff in entries:
        for ref in lines.split(","):
            assert re.fullmatch(r"src/kernel/[A-Za-z0-9_/]+\.ml:\d+-\d+", ref), ref

    thms = set(_theorems("NegativeWitnesses.v"))
    for wid in set(LIVE_DEFECT_ISSUES) | DESIGN_WITNESSES:
        stem = wid.split("_", 1)[1]
        assert any(t == f"refute_buggy_{stem}" or t.startswith(f"refute_buggy_{stem}_") for t in thms), wid
        assert f"fixed_{stem}_satisfies_spec" in thms, wid

    rep = _rocq_report()
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES) | DESIGN_WITNESSES
    assert rep["negative_witness_count"] == len(by_id)
    for defect in LIVE_DEFECT_ISSUES:
        w = by_id[defect]
        assert w["classification"] == "bug" and w["diff_report_id"] == defect
        assert w["refutations"] and w["fixed_theorems"]
    design = by_id["design_implicit_int_sign"]
    assert design["classification"] == "design" and design["diff_report_id"] is None
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])

    # rocq_report.json must be regenerated once diff_report.json exists,
    # and every bug witness must be confirmed live.
    assert rep["diff_report"]["present"] is True
    assert rep["notes"] == []
    assert set(rep["diff_report"]["confirmed_live_ids"]) == set(LIVE_DEFECT_ISSUES)
    for defect in LIVE_DEFECT_ISSUES:
        assert by_id[defect]["live_status"] == "confirmed_live", defect


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    assert diff["seed"] == 42
    for fname in ("acsl_typing_core_rocq.ml", "acsl_typing_core_rocq.mli"):
        assert diff["extracted_sha256"][fname] == _sha256(ROCQ_DIR / "extracted" / fname)
    parts = diff["parts"]
    assert all(parts[p]["passed"] is True for p in "ABCDE")

    oracle_lines = parts["A"]["oracle_lines"]
    assert oracle_lines == 4157
    assert set(parts["A"]["oracle_kinds"]) == {"DIV", "CAST_BOOL", "WRAP", "XOR", "DNE", "FDEQ", "DBITS", "FBITS"}
    assert sum(parts["A"]["oracle_kinds"].values()) == oracle_lines

    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES)

    c = parts["C"]
    assert c["programs"] == 40
    assert c["model_matches_c"] == c["sanitizers_clean"] == c["live_ran"] == 40
    assert c["unexplained_soundness_disagreements"] == 0
    assert c["true_assertions"] > 0 and c["false_assertions"] > 0
    assert set(c["explained_disagreements"]) == SEEDED_DEFECTS
    assert all(n > 0 for n in c["explained_disagreements"].values())
    assert c["soundness_disagreements"] == sum(c["explained_disagreements"].values()) == len(c["disagreements"])
    for row in c["disagreements"]:
        assert row["c_truth"] is False and row["model_verdict"] is False and row["explained_by"]

    d = parts["D"]
    assert d["failures"] == []
    for name in ("connectives", "fold", "coerce", "same_behavior"):
        assert d[name]["live_equals_upstream_model"] == d[name]["cases"] > 0, name
        assert d[name]["verified_differs_exactly_on_defects"] is True, name
        assert d[name]["defect_cases"] > 0, name
    assert d["fold"]["crash_cases"] > 0 and d["fold"]["wrong_value_cases"] > 0
    in_process = d["defects_reproduced_in_process"]
    assert set(in_process) == set(LIVE_DEFECT_ISSUES) - {
        "bug_inductive_positivity_ite_xor",
        "bug_ptr_minus_incompatible",
    }
    assert all(n > 0 for n in in_process.values())

    e = parts["E"]
    assert e["failures"] == [] and e["oracle_disagreements"] == 0 and e["oracle_lines"] == oracle_lines
    assert e["mutants_caught"] == e["mutants_total"] == len(e["mutants"]) >= 7
    assert all(e["mutants"].values())
    assert e["exported_ops_covered"] == e["exported_ops_total"] == 57 and e["uncovered_ops"] == []
    assert diff["exported_ops_covered"] == diff["exported_ops_total"] == 57
    for name, st in e["sweeps"].items():
        assert st["checks"] > 0, name
        if not name.endswith("_upstream"):
            assert st["refuted"] == 0, name
        else:
            assert st["refuted"] > 0, name
    assert set(e["witnesses"]) == set(LIVE_DEFECT_ISSUES) | DESIGN_WITNESSES
    assert all(e["witnesses"].values())

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        entry = live[defect]
        assert entry["reproduced_live"] is True and entry["controls_ok"] is True and entry["exec_ok"] is True
        assert entry["github_issue"] == issue and entry["model_witness_ok"] is True
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())
    assert diff["summary"]["live_defects_reproduced"] == len(LIVE_DEFECT_ISSUES)


def test_live_manifest_files_exist() -> None:
    man = _load_json(LIVE_DIR / "manifest.json")
    ids = {d["id"] for d in man["defects"]}
    assert ids == set(LIVE_DEFECT_ISSUES)
    for d in man["defects"]:
        assert d["github_issue"] == LIVE_DEFECT_ISSUES[d["id"]]
        assert d["reproducers"] and d["controls"], d["id"]
        for run in d["reproducers"] + d["controls"]:
            cmd = run["cmd"]
            assert cmd[0] == "frama-c"
            sources = [a for a in cmd if a.endswith(".c")]
            assert sources and all((LIVE_DIR / run["cwd"] / s).is_file() for s in sources), cmd
        for ex in d["exec"]:
            assert (LIVE_DIR / ex["file"]).is_file()
    stray = [p for p in LIVE_DIR.rglob("*") if p.suffix in (".cache", ".log") or p.name == "_exec"]
    assert not stray, stray


def test_markdown_hygiene_and_link_resolution() -> None:
    for md in MARKDOWN_FILES:
        assert md.is_file(), f"missing required markdown file {md}"
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {md}"
        txt = raw.decode("utf-8")
        assert not EMOJI_RE.search(txt), f"emoji found in {md}"
        for target in re.findall(r"\]\(([^)]+)\)", txt):
            if target.startswith(("http://", "https://", "#", "mailto:")):
                continue
            assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"
            resolved = (md.parent / target.split("#", 1)[0]).resolve()
            assert resolved.exists(), f"broken markdown link {target!r} in {md}"


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    (stage / "fval-verified" / "rocq").mkdir(parents=True)
    shutil.copy(REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml", stage / "fval-verified" / "rocq")
    shutil.copytree(PROTO_ROOT, stage / "acsl-typing-verified", ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "acsl-typing-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
        (ROCQ_IMAGE, "acsl-typing-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"acsl-test-{uuid.uuid4().hex[:8]}"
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
