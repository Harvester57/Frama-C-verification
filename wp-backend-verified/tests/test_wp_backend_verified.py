"""Structural and report checks of wp-backend-verified (Stage 42, WpBackend_core)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_WP_BACKEND_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "wp_backend_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "wp_backend_core_rocq.mli"

V_FILES = [
    "WbSequent.v",
    "WbTactics.v",
    "WbTacticsInt.v",
    "WbWhy3Export.v",
    "WbProofStatus.v",
    "WbCfg.v",
    "WbPipeline.v",
    "NegativeWitnesses.v",
    "WpBackendApi.v",
    "WpBackendCompCertBridge.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "WpBackendCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/smoke.ml",
    "rocq/zarith_shim.ml",
    "rocq/rocq_report.json",
    "rocq/extracted/wp_backend_core_rocq.ml",
    "rocq/extracted/wp_backend_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/c99_wb_oracle.c",
    "diff/partc_model.ml",
    "diff/partd_model.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_probe_extracted.ml",
    "diff/diff_report.json",
    "diff/live/manifest.json",
]

LIVE_DEFECT_ISSUES = {
    "bug_tac_nested_step_global": 299,
    "bug_tac_split_forall_if": 300,
    "bug_logic_overload_collision": 301,
    "bug_why3_builtin_theory_clash": 302,
    "bug_why3_trigger_set_typo": 303,
    "bug_why3_trigger_unbound_var": 304,
    "bug_cfloat_hex_literal": 305,
    "bug_multi_behavior_shared_proof": 306,
    "bug_session_script_json_crash": 307,
    "bug_cfg_asm_goto_edges": 308,
    "bug_cfg_goto_cycle_terminates": 309,
    "bug_cfg_init_constructor": 310,
}
NON_LIVE_WITNESSES = {"cand_bitwised_mask_wrap": "cand"}
REJECTED_FILES = {"why3/abs_lemma.c"}
SEEDED_FAMILIES = {"hex", "bhv", "asm", "spin", "ctor", "over"}

CITED_THEOREMS = {
    "WbSequent.v": ["local_sound_tactical_sound"],
    "WbTactics.v": [
        "tac_rewrite_local_sound",
        "tac_absurd_local_sound",
        "tac_contrapose_local_sound",
        "tac_split_forall_if_local_sound",
        "tac_split_forall_if_complete",
        "tac_rewrite_agrees_top",
    ],
    "WbTacticsInt.v": [
        "tac_bitwised_local_sound",
        "tac_shift_local_sound",
        "tac_modmask_local_sound",
        "tac_bittest_local_sound",
        "tac_array_local_sound",
        "bitwised_mask_wraps",
    ],
    "WbWhy3Export.v": [
        "print_fixed_names_distinct",
        "export_call_fixed_spec",
        "export_call_unregistered_none",
        "import_fixed_total",
        "export_triggers_fixed_scoped",
        "parse_fixed_hex_spec",
        "parse_fixed_dec_spec",
        "parse_fixed_rejects_malformed",
    ],
    "WbProofStatus.v": [
        "status_fixed_sound",
        "status_fixed_complete",
        "status_fixed_single_iff",
        "parse_json_roundtrip",
        "parse_json_rejects_malformed",
        "load_fixed_total",
    ],
    "WbCfg.v": [
        "reachable_sound",
        "dead_fixed_sound",
        "dead_fixed_complete",
        "terminates_fixed_sound",
        "terminates_fixed_complete",
        "init_hyp_fixed_sound",
        "init_hyp_fixed_iff",
    ],
    "WbPipeline.v": [
        "get_result_valid_sound",
        "assigns_frame",
        "havoc_any_sound",
        "final_valid_sound",
        "dead_by_assert_false_sound",
        "dead_fixed_asserts_hold",
    ],
    "WpBackendCompCertBridge.v": [
        "bridge_teval_land",
        "bridge_tac_shift_lsr",
        "bridge_tac_shift_lsl",
        "bridge_feval_bit",
        "bridge_sem_and_teval",
        "bridge_array_at_inhabited",
        "bridge_array_store",
        "bridge_goto_spin_forever",
        "bridge_loop_execinf",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("WB_ROCQ_IMAGE", "wp-backend-rocq:local")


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


def _mli_api() -> list[str]:
    return re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", EXTRACTED_MLI.read_text(encoding="utf-8"), re.M)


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
            if re.search(r"^\s*(Variable|Variables|Hypothesis|Hypotheses|Context)\b", line):
                assert depth > 0, f"top-level section declaration in {v}: {line.strip()}"
        assert depth == 0, f"unbalanced Section/End in {v}"
    caches = [p for pat in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in PROTO_ROOT.rglob(pat)]
    assert not caches, f"solver caches found: {caches}"


def test_diff_and_tests_text_hygiene() -> None:
    files = [p for d in (DIFF_DIR, PROTO_ROOT / "tests") for p in d.rglob("*") if p.is_file()]
    files = [p for p in files if "__pycache__" not in p.parts]
    assert files
    for f in files:
        raw = f.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {f}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {f}"
        assert not raw or raw.endswith(b"\n"), f"missing trailing LF in {f}"
    import tomllib

    verify_sh = (ROCQ_DIR / "verify.sh").read_text(encoding="utf-8")
    assert "tools/verify/run_verify.py" in verify_sh
    cfg = tomllib.loads((ROCQ_DIR / "stage.toml").read_text(encoding="utf-8"))
    assert "admit" in cfg["hygiene"]["forbidden_keywords"], "stage.toml Gate 1 must reject admit"
    assert cfg["assumptions"]["audit_all_statements"] is True, (
        "stage.toml must audit Corollary and Lemma alongside Theorem"
    )
    assert cfg["witnesses"]["fail_on_unbacked_bugs"] is True, "stage.toml Gate 6 must fail on unconfirmed bugs"
    for text_file in [*PROTO_ROOT.rglob("*.sh"), *PROTO_ROOT.rglob("*.ml"), *PROTO_ROOT.rglob("*.mli")]:
        assert b"\r" not in text_file.read_bytes(), f"CR line ending in {text_file}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    assert not (ROCQ_DIR / "float_shim.ml").exists(), "no float is extracted: no float shim expected"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("rte-verified", "wp-qed-verified", "wp-vc-verified", "wp-region-why3-verified"):
        ref_file = REPO_ROOT / ref / "docker" / "Dockerfile.rocq"
        if not ref_file.is_file():
            continue
        df_ref = ref_file.read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "WpBackend_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name WpBackendVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = _rocq_source(BRIDGE_FILE)
    assert re.search(r"From\s+compcert(\.\w+)*\s+Require", bridge), "bridge does not import upstream CompCert"
    for mod in ("Clight", "ClightBigstep", "Cop", "Memory", "Integers"):
        assert re.search(rf"\b{mod}\b", bridge), f"CompCert bridge does not use {mod}"
    for mod in ("WbSequent", "WbTacticsInt", "WbCfg"):
        assert re.search(rf"\b{mod}\b", bridge), f"CompCert bridge does not connect {mod}"
    for v in V_FILES:
        if v not in (BRIDGE_FILE, "Extract.v"):
            assert not re.search(r"From\s+compcert\b", _rocq_source(v)), f"{v} imports CompCert"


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "WpBackendApi.v").read_text(encoding="utf-8"), re.M
    )
    api_specs = set(_theorems("WpBackendApi.v"))
    for op in api_defs:
        if not op.endswith("_upstream"):
            assert f"{op}_spec" in api_specs, f"verified op {op} lacks {op}_spec in WpBackendApi.v"
    mli_vals = _mli_api()
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 47
    upstream = [op for op in mli_vals if op.endswith("_upstream")]
    assert len(upstream) == 15
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert re.search(rf"\b{op}\b", harness), f"{op} not called by the Part E harness"
    extract = _rocq_source("Extract.v")
    assert 'Extraction "wp_backend_core_rocq.ml"' in extract
    smoke = (ROCQ_DIR / "smoke.ml").read_text(encoding="utf-8")
    for defect in LIVE_DEFECT_ISSUES.values():
        assert f"#{defect}" in smoke, f"smoke.ml does not exercise #{defect}"
    for op in mli_vals:
        assert re.search(rf"\b{op}\b", smoke), f"{op} not exercised by smoke.ml"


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
    assert rep["wp_backend_build_warning_count"] == 0

    total_thms = sum(len(_theorems(v)) for v in V_FILES if v != "Extract.v")
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v != "Extract.v")
    assert total_thms == rep["theorem_count"]
    assert total_lems == rep["lemma_count"]
    assert rep["total_proved_statements"] == total_thms + total_lems == rep["assumptions_checked"]
    assert rep["unexpected_axioms"] == []
    assert (
        rep["closed_under_global_context_count"]
        + rep["stdlib_reals_only_count"]
        + rep["stdlib_reals_and_compcert_count"]
        == rep["total_proved_statements"]
    )
    not_closed = rep["stdlib_reals_only_theorems"] + rep["stdlib_reals_and_compcert_theorems"]
    # Only the CompCert bridge may rely on Stdlib axioms or CompCert parameters.
    assert all(t.startswith("WpBackendCompCertBridge.") for t in not_closed), not_closed

    assert rep["exported_operations_count"] == 47
    assert rep["verified_operations_count"] == 32
    assert rep["upstream_operations_count"] == 15

    assert rep["extracted_sha256"]["extracted/wp_backend_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/wp_backend_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())
    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE))
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_extract_print_assumptions_cover_every_theorem() -> None:
    extract = _rocq_source("Extract.v")
    printed = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract, re.M)
    assert len(printed) == len(set(printed))
    expected = {f"{v[:-2]}.{t}" for v in V_FILES if v != "Extract.v" for t in (_theorems(v) + _lemmas(v))}
    assert len(printed) == len(expected) == _rocq_report()["assumptions_checked"]
    assert set(printed) == expected


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    entries = re.findall(r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=\S+\s+diff=(\S+)\s*$", raw, re.M)
    assert len(entries) == len(re.findall(r"^\s*WITNESS\b", raw, re.M))
    by_witness = {f"{cls}_{stem}": (cls, diff) for stem, cls, diff in entries}
    bug_entries = {k: v for k, v in by_witness.items() if v[0] == "bug"}
    assert {k: v[1] for k, v in bug_entries.items()} == {k: k for k in LIVE_DEFECT_ISSUES}
    assert {k: v[0] for k, v in by_witness.items() if v[0] != "bug"} == NON_LIVE_WITNESSES
    assert all(v[1] == "none" for k, v in by_witness.items() if v[0] != "bug")

    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(by_witness)
    assert rep["negative_witness_count"] == len(by_witness)
    thms = set(_theorems("NegativeWitnesses.v"))
    diff_confirmed = {d["id"] for d in _diff_report()["live_defects"] if d["reproduced_live"] is True}
    assert rep["diff_report"]["present"] is True
    for defect in LIVE_DEFECT_ISSUES:
        w = by_id[defect]
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["diff_report_id"] == defect
        assert defect in diff_confirmed, defect
        assert w["live_status"] == "confirmed_live", defect
        assert any(t.startswith(f"refute_buggy_{stem}") for t in thms), stem
        assert f"fixed_{stem}_satisfies_spec" in thms, stem
        assert w["refutations"] and w["fixed_theorems"]
    for wid, cls in NON_LIVE_WITNESSES.items():
        assert by_id[wid]["classification"] == cls and by_id[wid]["diff_report_id"] is None
    assert rep["notes"] == []


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["framac_source_commit"] == "438c6df4c2, VERSION 35~dev"
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    assert diff["seed"] == 42
    parts = diff["parts"]
    assert all(parts[p]["passed"] for p in "ABCDE")

    oracle_lines = parts["A"]["oracle_lines"]
    assert oracle_lines > 400

    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES)
    assert set(parts["B"]["rejected_candidates"]) == REJECTED_FILES

    c = parts["C"]
    assert c["programs"] >= 30 and set(c["families"]) == SEEDED_FAMILIES
    assert c["soundness_disagreements"] == 0
    assert c["upstream_live_mismatches"] == 0
    assert c["harness_failures"] == 0
    assert c["live_unsound_programs"] > 0
    assert all(f["fixed_differs_upstream"] > 0 for f in c["families"].values())

    d = parts["D"]
    assert d["passed"] is True and d["failures"] == []
    assert d["programs_ran"] == d["programs"] > 0
    assert d["steps_checked"] > 0 and d["nested_atomic_steps"] > 0
    assert d["literals"] > 500 and d["literals_parsed_zero"] > 0
    assert d["name_rows"] > 0 and d["files_with_live_name_collision"] > 0

    e = parts["E"]
    assert e["failures"] == []
    assert e["oracle_lines"] == oracle_lines and e["oracle_disagreements"] == 0
    assert e["oracle_upstream_literal_mismatches"] > 0
    assert e["mutants_caught"] == e["mutants_total"] >= 16
    assert e["api_ops_exercised"] == e["api_ops_total"] == 47 and e["api_ops_missing"] == []
    for name, st in e["sweeps"].items():
        assert st["fixed"] == 0, name
        if "upstream" in st:
            assert st["upstream"] > 0, name
    assert set(e["witnesses"]) == set(LIVE_DEFECT_ISSUES) and all(e["witnesses"].values())

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        entry = live[defect]
        assert entry["reproduced_live"] is True and entry["controls_ok"] is True and entry["exec_ok"] is True
        assert entry["github_issue"] == issue and entry["model_witness_ok"] is True
    s = diff["summary"]
    assert s["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values()) == list(range(299, 311))
    assert s["live_defects"] == s["live_defects_reproduced"] == 12
    assert s["seeded_soundness_disagreements"] == 0 and s["seeded_upstream_live_mismatches"] == 0
    assert s["api_ops_exercised"] == 47


def test_live_manifest_files_exist() -> None:
    man = _load_json(LIVE_DIR / "manifest.json")
    ids = {d["id"] for d in man["defects"]}
    assert ids == set(LIVE_DEFECT_ISSUES)
    referenced_c: set[Path] = set()
    for d in man["defects"]:
        assert d["github_issue"] == LIVE_DEFECT_ISSUES[d["id"]]
        assert d["reproducers"] and d["controls"], d["id"]
        for run in d["reproducers"] + d["controls"]:
            cmd = run["cmd"]
            assert cmd[0] in ("frama-c", "bash")
            sources = re.findall(r"[A-Za-z0-9_]+\.c\b", " ".join(cmd))
            assert sources and all((LIVE_DIR / run["cwd"] / s).is_file() for s in sources), cmd
            for s in sources:
                referenced_c.add((LIVE_DIR / run["cwd"] / s).resolve())
            assert run["checks"]
        # a control is the same program without the trigger (no script, or a
        # well-formed script) or a ctl_ variant of it
        for run in d["controls"]:
            assert run["cmd"] not in [r["cmd"] for r in d["reproducers"]], run["cmd"]
        for ex in d["exec"]:
            p = (LIVE_DIR / ex["file"]).resolve()
            assert p.is_file()
            referenced_c.add(p)
    rejected = {r["file"] for r in man["rejected_candidates"]}
    assert rejected == REJECTED_FILES
    for r in rejected:
        p = (LIVE_DIR / r).resolve()
        assert p.is_file()
        referenced_c.add(p)
    all_c = {p.resolve() for p in LIVE_DIR.rglob("*.c")}
    assert all_c == referenced_c, f"unreferenced .c files in diff/live/: {sorted(all_c - referenced_c)}"
    stray = [p for p in LIVE_DIR.rglob("*") if p.suffix in (".cache", ".log", ".sav") or p.name == "_exec"]
    assert not stray, stray


def test_seeded_corpus_generation(tmp_path: Path) -> None:
    res = subprocess.run(
        [sys.executable, str(DIFF_DIR / "seeded_programs.py"), str(tmp_path), "--count", "32", "--seed", "42"],
        check=True,
        capture_output=True,
        text=True,
    )
    assert "generated" in res.stdout
    meta = json.loads((tmp_path / "partc_meta.json").read_text(encoding="utf-8"))
    assert {p["family"] for p in meta} == SEEDED_FAMILIES
    corpus = (tmp_path / "partc_corpus.ml").read_text(encoding="utf-8")
    for p in meta:
        assert (tmp_path / f"{p['name']}.c").is_file()
        assert f'("{p["name"]}",' in corpus
    again = tmp_path / "again"
    subprocess.run(
        [sys.executable, str(DIFF_DIR / "seeded_programs.py"), str(again), "--count", "32", "--seed", "42"],
        check=True,
        capture_output=True,
    )
    assert (again / "partc_corpus.ml").read_bytes() == (tmp_path / "partc_corpus.ml").read_bytes()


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
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "35.0~~dev" in readme
    for issue in LIVE_DEFECT_ISSUES.values():
        assert f"#{issue}" in readme, f"missing issue #{issue} in README.md"
        assert f"#{issue}" in plan, f"missing issue #{issue} in the plan"
    for v in V_FILES:
        assert v in readme, f"README.md does not list {v}"
    assert "-wp-model eva" in plan and "-wp-model eva" in tcb
    # Cross-check key metrics cited in README.md and TCB_AUDIT.md against frozen reports.
    rrep = _rocq_report()
    drep = _diff_report()
    assert f"{rrep['theorem_count']} theorems, {rrep['lemma_count']} lemmas" in readme
    assert f"{rrep['total_proved_statements']} proved statements" in readme
    assert f"{rrep['total_proved_statements']} proved statements" in tcb
    assert f"{drep['parts']['D']['literal_errors']} raise an error" in tcb
    assert f"{drep['parts']['E']['mutants_caught']}/{drep['parts']['E']['mutants_total']} mutants" in readme


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    (stage / "fval-verified" / "rocq").mkdir(parents=True)
    shutil.copy(REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml", stage / "fval-verified" / "rocq")
    shutil.copytree(PROTO_ROOT, stage / "wp-backend-verified", ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "wp-backend-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
        (ROCQ_IMAGE, "wp-backend-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"wb-test-{uuid.uuid4().hex[:8]}"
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
