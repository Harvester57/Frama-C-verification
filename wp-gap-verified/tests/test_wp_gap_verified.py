"""Host QA suite for wp-gap-verified (WpGap_core, Stage 49)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_WP_GAP_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "wp_gap_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "wp_gap_core_rocq.mli"

V_FILES = [
    "WgWhy3Math.v",
    "WgWhy3MemBytes.v",
    "WgSigmaLowering.v",
    "WgCompilerLogic.v",
    "WgWhy3Import.v",
    "WgSequent.v",
    "WgTacticalsA.v",
    "WgTacticalsB.v",
    "WgMemFrontier.v",
    "WgCfgFrontier.v",
    "WgWpSoundness.v",
    "NegativeWitnesses.v",
    "WpGapApi.v",
    "WpGapCompCertBridge.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "WpGapCompCertBridge.v"
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/wp_gap_core_rocq.ml",
    "rocq/extracted/wp_gap_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_wg_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "diff/live/manifest.json",
]

LIVE_DEFECT_ISSUES = {
    "bug_caveat_nullable_missing_sep": 422,
    "bug_wp_subset_union": 423,
    "bug_wp_pointer_comparable": 424,
    "bug_tac_bitrange_land_any": 425,
    "bug_wprte_special_float_status": 426,
    "bug_refusage_param_byaddr": 427,
    "bug_why3import_recursive_ddata": 428,
    "bug_driver_boolean_kind": 429,
    "bug_wp_from_nothing_typed": 288,
}
CRASH_DEFECTS = {"bug_refusage_param_byaddr", "bug_why3import_recursive_ddata"}
V18_DROPIN_WITNESSES = {
    "bug_cfloat_double_rounding": "dropin_wp_67_double_rounding",
    "bug_non_finite_const": "dropin_wp_68_non_finite",
    "bug_probe_drops_frame": "dropin_wp_19_probe_frame",
    "bug_void_object_size": "dropin_wp_64_void_size",
    "bug_floor_ceil_truncate": "dropin_wp_65_floor_ceil_truncate",
    "bug_empty_range_add_sub": "dropin_wp_66_empty_range",
    "bug_dangling_in_predicate": "dropin_wp_95_dangling_pred",
}
NON_LIVE_WITNESSES = {
    "design_membytes_float_admit": "design",
    "design_membytes_addr_pigeonhole": "design",
    "design_tac_bitwised_63bit_mask": "design",
    "design_vset_is_empty_descr": "design",
    "cand_wpreached_por_const": "cand",
    "design_region_add_field_range_strict": "design",
}

CITED_THEOREMS = {
    "WpGapApi.v": [
        "api_encode_decode_uint_spec",
        "api_bitrange_land_leq_cond_sound",
        "api_bitwised_eq_sound",
        "api_heap_malloc_free_roundtrip_sound",
        "api_region_merge_size_divides",
    ],
    "NegativeWitnesses.v": [
        "refute_buggy_caveat_nullable_missing_sep",
        "fixed_caveat_nullable_missing_sep_satisfies_spec",
        "refute_buggy_wp_subset_union",
        "fixed_wp_subset_union_satisfies_spec",
        "refute_buggy_wp_pointer_comparable",
        "fixed_wp_pointer_comparable_satisfies_spec",
        "refute_buggy_tac_bitrange_land_any",
        "fixed_tac_bitrange_land_any_satisfies_spec",
        "refute_buggy_wprte_special_float_status",
        "fixed_wprte_special_float_status_satisfies_spec",
        "refute_buggy_refusage_param_byaddr",
        "fixed_refusage_param_byaddr_satisfies_spec",
        "refute_buggy_why3import_recursive_ddata",
        "fixed_why3import_recursive_ddata_satisfies_spec",
        "refute_buggy_driver_boolean_kind",
        "fixed_driver_boolean_kind_satisfies_spec",
        "refute_buggy_wp_from_nothing_typed",
        "fixed_wp_from_nothing_typed_satisfies_spec",
    ],
    "WpGapCompCertBridge.v": [
        "bridge_decode_encode_int32_compcert",
        "bridge_decode_encode_int64_compcert",
        "bridge_sigma_chunk_load_store_other",
        "bridge_ptr_comparable_compcert_valid",
        "bridge_bitrange_int32_land",
        "bridge_bitwised_int64",
        "bridge_caveat_sep_compcert_store",
        "bridge_malloc_compcert_alloc",
        "bridge_free_compcert_free",
        "bridge_region_gcd_align_divides",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("WG_ROCQ_IMAGE", "wp-gap-rocq:local")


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
    assert cfg["assumptions"]["include_corollary"] is True, "stage.toml must audit Corollary alongside Theorem"
    assert cfg["witnesses"]["fail_on_unbacked_bugs"] is True, "stage.toml Gate 6 must fail on unconfirmed bugs"
    for text_file in [*PROTO_ROOT.rglob("*.sh"), *PROTO_ROOT.rglob("*.ml"), *PROTO_ROOT.rglob("*.mli")]:
        assert b"\r" not in text_file.read_bytes(), f"CR line ending in {text_file}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    assert not (ROCQ_DIR / "float_shim.ml").exists(), "no float is extracted: no float shim expected"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    for ref in ("wp-region-why3-verified", "wp-qed-verified", "wp-vc-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "WpGap_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name WpGapVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = _rocq_source(BRIDGE_FILE)
    assert re.search(r"From\s+compcert(\.\w+)*\s+Require", bridge), "bridge does not import upstream CompCert"
    for mod in ("WgWhy3MemBytes", "WgCompilerLogic", "WgTacticalsB", "WgMemFrontier"):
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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "WpGapApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == 62
    upstream = [op for op in mli_vals if op.endswith("_upstream")]
    assert len(upstream) == 18
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert f"W.{op}" in harness, f"{op} not called by the Part E harness"
    extract = _rocq_source("Extract.v")
    assert 'Extraction "wp_gap_core_rocq.ml"' in extract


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
    assert rep["wp_gap_build_warning_count"] == 0

    total_thms = sum(len(_theorems(v)) for v in V_FILES if v != "Extract.v")
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v != "Extract.v")
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"]
    assert total_lems == rep["lemma_count"]
    assert rep["total_proved_statements"] == total_thms + total_lems
    assert rep["unexpected_axioms"] == []
    assert (
        rep["closed_under_global_context_count"]
        + rep["stdlib_reals_only_count"]
        + rep["stdlib_reals_and_compcert_count"]
        == total_thms
    )
    not_closed = rep["stdlib_reals_only_theorems"] + rep["stdlib_reals_and_compcert_theorems"]
    assert all(t.startswith(("WpGapCompCertBridge.", "WgWhy3Math.")) for t in not_closed), not_closed
    assert not any(t.startswith("NegativeWitnesses.") for t in not_closed)

    assert rep["exported_operations_count"] == 62
    assert rep["verified_operations_count"] == 44
    assert rep["upstream_operations_count"] == 18

    assert rep["extracted_sha256"]["extracted/wp_gap_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/wp_gap_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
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
    expected = {f"{v[:-2]}.{t}" for v in V_FILES if v != "Extract.v" for t in _theorems(v)}
    assert len(printed) == len(expected) == _rocq_report()["assumptions_checked"]
    assert set(printed) == expected


def test_negative_witness_catalogue_matches_issues() -> None:
    rep = _rocq_report()
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    entries = re.findall(r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=\S+\s+diff=(\S+)\s*$", raw, re.M)
    assert len(entries) == len(re.findall(r"^\s*WITNESS\b", raw, re.M))
    by_witness = {f"{cls}_{stem}": (cls, diff) for stem, cls, diff in entries}
    bug_entries = {k: v for k, v in by_witness.items() if v[0] == "bug"}
    expected_bugs = {**{k: k for k in LIVE_DEFECT_ISSUES}, **V18_DROPIN_WITNESSES}
    assert {k: v[1] for k, v in bug_entries.items()} == expected_bugs
    assert {k: v[0] for k, v in by_witness.items() if v[0] != "bug"} == NON_LIVE_WITNESSES
    assert all(v[1] == "none" for k, v in by_witness.items() if v[0] != "bug")

    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(by_witness)
    assert rep["negative_witness_count"] == len(by_witness)
    thms = set(_theorems("NegativeWitnesses.v"))
    diff_confirmed = {d["id"] for d in _diff_report()["live_defects"] if d["reproduced_live"] is True}
    diff_present = rep.get("diff_report", {}).get("present") is True
    assert diff_present is True
    assert rep["notes"] == []
    for defect in LIVE_DEFECT_ISSUES:
        w = by_id[defect]
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["diff_report_id"] == defect
        assert defect in diff_confirmed, defect
        assert w["live_status"] == "confirmed_live", defect
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms
        assert w["refutations"] and w["fixed_theorems"]
    for defect, diff_id in V18_DROPIN_WITNESSES.items():
        w = by_id[defect]
        stem = defect[len("bug_") :]
        assert w["classification"] == "bug"
        assert w["diff_report_id"] == diff_id
        assert w["live_status"] == "confirmed_live_dropin", defect
        assert f"refute_buggy_{stem}" in thms and f"fixed_{stem}_satisfies_spec" in thms
        assert w["refutations"] and w["fixed_theorems"]
    for wid, cls in NON_LIVE_WITNESSES.items():
        assert by_id[wid]["classification"] == cls and by_id[wid]["diff_report_id"] is None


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
    assert oracle_lines > 1000

    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES)

    c = parts["C"]
    assert c["programs"] == 40
    assert c["sanitizers_clean"] == 40 and c["model_ok"] == 40 and c["live_ran"] == 40
    assert c["soundness_disagreements"] == 0

    d = parts["D"]
    assert d["checks_total"] == d["checks_passed"] >= 10
    assert all(d["checks"].values())

    e = parts["E"]
    assert e["failures"] == []
    assert e["oracle_lines"] == oracle_lines and e["oracle_disagreements"] == 0
    assert e["mutants_caught"] == e["mutants_total"] >= 15
    assert e["api_ops_exercised"] == e["api_ops_total"] == 62
    assert len(e["api_calls"]) == 62 and all(n > 0 for n in e["api_calls"].values())
    for name, st in e["sweeps"].items():
        assert st["checks"] > 0 and st["applied"] > 0 and st["applied"] + st["skipped"] == st["checks"], name
        if name.endswith("_upstream"):
            assert st["refuted"] > 0, name
        else:
            assert st["refuted"] == 0, name
    assert set(e["witnesses"]) == set(LIVE_DEFECT_ISSUES) and all(e["witnesses"].values())

    live = {x["id"]: x for x in diff["live_defects"]}
    assert set(live) == set(LIVE_DEFECT_ISSUES)
    for defect, issue in LIVE_DEFECT_ISSUES.items():
        entry = live[defect]
        assert entry["reproduced_live"] is True and entry["controls_ok"] is True and entry["exec_ok"] is True
        assert entry["github_issue"] == issue and entry["model_witness_ok"] is True
    s = diff["summary"]
    assert s["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())
    assert s["live_defects"] == s["live_defects_reproduced"] == 9
    assert s["seeded_soundness_disagreements"] == 0
    assert s["mutants_caught"] >= 15 and s["api_ops_exercised"] == 62


def test_live_manifest_files_exist() -> None:
    man = _load_json(LIVE_DIR / "manifest.json")
    macros = man["macros"]
    ids = {d["id"] for d in man["defects"]}
    assert ids == set(LIVE_DEFECT_ISSUES)
    for d in man["defects"]:
        assert d["github_issue"] == LIVE_DEFECT_ISSUES[d["id"]]
        assert d["reproducers"] and d["controls"], d["id"]
        for run in d["reproducers"] + d["controls"]:
            cmd = run["cmd"]
            cwd = LIVE_DIR / run["cwd"] if run.get("cwd") else LIVE_DIR
            assert cmd[0] == "frama-c"
            assert all(a in macros for a in cmd if a.startswith("@"))
            sources = [a for a in cmd if a.endswith(".c")]
            assert sources and all((cwd / s).is_file() for s in sources), cmd
            assert run["checks"]
        for run in d["controls"]:
            assert all(Path(a).name.startswith("ctl_") for a in run["cmd"] if a.endswith(".c"))
        for ex in d["exec"]:
            assert (LIVE_DIR / ex["file"]).is_file()
        kinds = {c["kind"] for r in d["reproducers"] for c in r["checks"]}
        if d["id"] in CRASH_DEFECTS:
            assert "contains" in kinds and "exit_nonzero" in kinds
    stray = [p for p in LIVE_DIR.rglob("*") if p.suffix in (".cache", ".log") or p.name == "_exec"]
    assert not stray, stray


def test_markdown_hygiene_and_link_resolution() -> None:
    for md in (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC):
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md}"
        if md != PLAN_DOC:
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
    assert "35.0~~dev" in readme
    for issue in LIVE_DEFECT_ISSUES.values():
        assert f"#{issue}" in readme, f"missing issue #{issue} in README.md"
        assert f"#{issue}" in plan, f"missing issue #{issue} in the plan"


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_verify_and_diff(tmp_path: Path) -> None:
    assert shutil.which("docker") is not None
    stage = tmp_path / "stage"
    (stage / "fval-verified" / "rocq").mkdir(parents=True)
    shutil.copy(REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml", stage / "fval-verified" / "rocq")
    shutil.copytree(PROTO_ROOT, stage / "wp-gap-verified", ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for image, workdir, script, marker in (
        (ROCQ_IMAGE, "wp-gap-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
        (FRAMAC_IMAGE, "wp-gap-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
    ):
        cid = f"wg-test-{uuid.uuid4().hex[:8]}"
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
