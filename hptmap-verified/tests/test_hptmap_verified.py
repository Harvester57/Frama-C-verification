"""Host QA suite for hptmap-verified (Stage A: Hptmap_core)."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "hptmap_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "hptmap_core_rocq.mli"
DIFF_ML = ROCQ_DIR / "extracted" / "hptmap_diff_rocq.ml"
DIFF_MLI = ROCQ_DIR / "extracted" / "hptmap_diff_rocq.mli"
# Extraction files: they state no theorem or lemma.
EXTRACTION_V = ("Extract.v", "ExtractDiff.v")

V_FILES = [
    "HptKeyBits.v",
    "HptTree.v",
    "HptTreeOps.v",
    "HptCombine.v",
    "HptPredicates.v",
    "HptLattice.v",
    "HptSet.v",
    "NegativeWitnesses.v",
    "HptmapApi.v",
    "Extract.v",
    "ExtractDiff.v",
]

REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "verify.sh",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/zarith_shim.ml",
    "rocq/extracted/hptmap_core_rocq.ml",
    "rocq/extracted/hptmap_core_rocq.mli",
    "rocq/extracted/hptmap_diff_rocq.ml",
    "rocq/extracted/hptmap_diff_rocq.mli",
    "diff/hc_hptmap.ml",
    "diff/hc_hptmap.mli",
    "diff/diff_harness.ml",
    "diff/bench_scaling.ml",
    "diff/rocq_report.json",
    "diff/diff_report.json",
    "diff/bench_report.json",
]

LIVE_DEFECT_ISSUES = {
    "HPT-01": 416,
    "HPT-02": 417,
    "HPT-03": 418,
    "HPT-04": 419,
}

CITED_THEOREMS = {
    "HptTree.v": [
        "wf_ne_canonical",
        "wf_ptree_canonical",
        "wf_pt_add_hc",
        "wf_pt_add",
        "pt_find_add_hc",
        "pt_find_add",
        "wf_pt_remove_hc",
        "wf_pt_remove",
        "pt_find_remove_hc",
        "pt_find_remove",
        "wf_pt_replace_hc",
        "wf_pt_replace",
        "pt_find_replace_hc",
        "pt_find_replace",
    ],
    "HptTreeOps.v": [
        "wf_pt_empty",
        "wf_pt_singleton",
        "pt_is_empty_iff",
        "pt_is_singleton_iff",
        "pt_cardinal_length",
        "pt_fold_to_list",
        "pt_to_list_sorted",
        "wf_pt_of_list",
        "pt_find_of_list",
    ],
    "HptCombine.v": [
        "pt_generic_merge_hc_spec",
        "pt_merge_hc_spec",
        "pt_join_hc_spec",
        "wf_pt_join",
        "pt_find_join",
        "pt_inter_hc_spec",
        "wf_pt_inter",
        "pt_find_inter",
        "pt_diff_hc_spec",
        "pt_inter_with_shape_spec",
        "pt_diff_with_shape_spec",
    ],
    "HptPredicates.v": [
        "pt_widen_hc_spec",
        "wf_pt_replace_key",
        "pt_binary_predicate_spec",
        "pt_is_included_iff",
        "pt_equal_iff",
        "pt_intersects_iff",
    ],
    "HptLattice.v": [
        "pt_is_included_refl",
        "pt_is_included_antisym",
        "pt_is_included_trans",
        "pt_join_comm",
        "pt_join_assoc",
        "pt_join_idem",
        "pt_join_upper_l",
        "pt_join_upper_r",
        "pt_join_lub",
        "pt_inter_comm",
        "pt_inter_assoc",
        "pt_inter_idem",
        "pt_inter_glb",
        "pt_widen_upper_l",
        "pt_widen_upper_r",
        "pt_compare_eq_iff",
        "pt_compare_antisym",
        "pt_compare_trans",
    ],
    "HptSet.v": [
        "wf_pset_canonical",
        "ps_mem_union",
        "ps_mem_inter",
        "ps_mem_diff",
        "ps_subset_iff",
        "ps_intersects_iff",
        "ps_equal_iff",
    ],
    "NegativeWitnesses.v": [
        "refute_buggy_hptmap_replace",
        "fixed_hptmap_replace_satisfies_spec",
        "refute_buggy_hptmap_replace_key",
        "fixed_hptmap_replace_key_satisfies_spec",
        "refute_buggy_hptmap_initial_values",
        "fixed_hptmap_of_list_satisfies_spec",
        "refute_buggy_hptmap_pretty_prefix",
        "fixed_hptmap_prefix_match_satisfies_spec",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")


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


def test_shim_and_dockerfile_parity() -> None:
    fval_shim = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert (ROCQ_DIR / "zarith_shim.ml").read_bytes() == fval_shim.read_bytes()
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "\r" not in df_mine
    for ref in ("specialized-plugins-verified", "kernel-spec-verified"):
        df_ref = (REPO_ROOT / ref / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
        assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], f"RUN layers differ from {ref}"
    assert "Hptmap_core" in df_mine


def test_extracted_and_adapter_ocaml_hygiene() -> None:
    for path in (EXTRACTED_ML, EXTRACTED_MLI, DIFF_ML, DIFF_MLI):
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CR in {path.name}"
        assert all(b < 128 for b in raw), f"non-ASCII in {path.name}"
        text = raw.decode("utf-8")
        for bad in ("Obj.magic", "Rdefinitions", "Classical"):
            assert bad not in text, f"{bad} found in {path.name}"
    for path in (EXTRACTED_ML, DIFF_ML):
        ml = path.read_text(encoding="utf-8")
        assert "assert false" not in ml
        assert "==" not in ml
        assert not re.search(r"\bref\b|:=|\bmutable\b", ml)

    for path in (DIFF_DIR / "hc_hptmap.ml", DIFF_DIR / "hc_hptmap.mli"):
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CR in {path.name}"
        assert all(b < 128 for b in raw), f"non-ASCII in {path.name}"
        assert "Obj.magic" not in raw.decode("utf-8"), f"Obj.magic in {path.name}"


def _blocks(path: Path) -> list[str]:
    return [b.strip("\n") for b in path.read_text(encoding="utf-8").split("\n\n") if b.strip()]


def test_shipped_extraction_is_part_of_the_harness_extraction() -> None:
    # Frama-C links hptmap_core_rocq (Extract.v); the differential harness links
    # hptmap_diff_rocq (ExtractDiff.v), which must hold every shipped definition verbatim.
    for core, diff in ((EXTRACTED_ML, DIFF_ML), (EXTRACTED_MLI, DIFF_MLI)):
        held = set(_blocks(diff))
        missing = [b.splitlines()[0] for b in _blocks(core) if b not in held]
        assert not missing, f"{core.name} blocks missing from {diff.name}: {missing[:3]}"
    for name in ("hptmap_core_rocq", "hptmap_diff_rocq"):
        for src in (DIFF_DIR / "diff_harness.ml", DIFF_DIR / "hc_hptmap.ml", DIFF_DIR / "bench_scaling.ml"):
            text = src.read_text(encoding="utf-8")
            if name == "hptmap_core_rocq":
                assert "Hptmap_core_rocq" not in text, f"{src.name} links the shipped module, not the diff module"
            else:
                assert "Hptmap_diff_rocq" in text, f"{src.name} does not use Hptmap_diff_rocq"


def test_cited_theorems_exist() -> None:
    for fname, names in CITED_THEOREMS.items():
        thms = set(_theorems(fname))
        for name in names:
            assert name in thms, f"{fname} lacks Theorem {name}"


def test_rocq_report_gates_counts_and_hashes() -> None:
    rep = _load_json(DIFF_DIR / "rocq_report.json")
    assert rep["stage"] == "Hptmap_core"
    assert rep["track"] == "B" and rep["tool"] == "rocq" and rep["status"] == "passed"
    assert rep["gates_passed"] == 5
    assert rep["admitted_count"] == 0
    for key in (
        "zero_custom_axioms",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "zero_rdefinitions_extracted",
        "zero_classical_extracted",
        "extraction_identical_to_committed",
        "shim_identical_to_fval",
        "ocaml_compile_ok",
        "smoke_test_ok",
    ):
        assert rep[key] is True, key
    assert rep["rocq_version"].startswith("The Rocq Prover, version 9.2")
    assert rep["ocaml_version"] == "5.5.2"

    total_thms = sum(len(_theorems(v)) for v in V_FILES if v not in EXTRACTION_V)
    total_lems = sum(len(_lemmas(v)) for v in V_FILES if v not in EXTRACTION_V)
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"]
    assert rep["closed_under_global_context_count"] == total_thms
    assert total_lems == rep["lemma_count"]
    assert rep["total_proved_statements"] == total_thms + total_lems
    assert rep["unexpected_axioms"] == []
    assert rep["extracted_sha256"]["extracted/hptmap_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/hptmap_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    assert rep["extracted_sha256"]["extracted/hptmap_diff_rocq.ml"] == _sha256(DIFF_ML)
    assert rep["extracted_sha256"]["extracted/hptmap_diff_rocq.mli"] == _sha256(DIFF_MLI)
    assert rep["extraction_directives_identical"] is True
    assert rep["shim_sha256"]["zarith_shim.ml"] == _sha256(ROCQ_DIR / "zarith_shim.ml")


def test_diff_report_and_live_defects() -> None:
    diff = _load_json(DIFF_DIR / "diff_report.json")
    assert diff["stage"] == "Hptmap_core"
    assert diff["status"] == "passed"
    assert "35.0~~dev" in diff["frama_c_version"]
    assert diff["docker_image"] == "framac-dropin-src:local"
    assert diff["network"] == "none"
    assert diff["unexpected_mismatches"] == 0
    assert diff["mismatches"] == []
    assert diff["total_checks"] >= 10000

    p1 = diff["part_1_live_defects"]
    assert p1["total"] == p1["reproduced"] == p1["controls_passed"] == len(LIVE_DEFECT_ISSUES)
    by_id = {d["id"]: d for d in diff["live_defects"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES)
    for did, issue in LIVE_DEFECT_ISSUES.items():
        d = by_id[did]
        assert d["github_issue"] == issue
        assert d["reproduced_live"] is True
        assert d["control_passed"] is True
        assert d["rocq_buggy_model_matched"] is True
        assert d["verified_fixed_ok"] is True

    p2 = diff["part_2_framac_diff"]
    assert p2["map_pairs"] >= 100 and p2["set_pairs"] >= 100
    assert set(p2["cache_modes_tested"]) == {"NoCache", "TemporaryCache", "PersistentCache"}

    p3 = diff["part_3_signed_z_diff"]
    assert p3["pairs"] >= 100 and p3["includes_negative_and_gt_2p128"] is True

    p4 = diff["part_4_hash_consing"]
    assert p4["canonical_phys_eq_ok"] is True
    assert p4["map_intern_hits"] > 0
    assert p4["map_fast_eq_hits"] > 0
    assert p4["set_fast_eq_hits"] > 0

    p5 = diff["part_5_mutants"]
    assert p5["total"] == p5["caught"] == 8
    assert all(c["caught"] is True for c in p5["cases"])


def test_bench_report_o_changed_scaling() -> None:
    bench = _load_json(DIFF_DIR / "bench_report.json")
    assert bench["stage"] == "Hptmap_core"
    assert bench["status"] == "passed"
    assert bench["o_changed_scaling_confirmed"] is True

    rows = bench["rows"]
    assert [r["n"] for r in rows] == [64, 256, 1024, 4096]
    for r in rows:
        for key in (
            "hptmap_core_pure_phys",
            "hptmap_core_hc",
            "hptmap_core_no_fast_eq",
            "framac_hptmap_nocache",
            "ocaml_map_avl",
        ):
            assert r[key]["us_per_op"] > 0.0
            assert r[key]["total_words_per_op"] > 0.0

    s4096 = bench["summary_n4096"]
    assert s4096["alloc_reduction_pure_phys_vs_ocaml_avl"] >= 2.0
    assert s4096["alloc_reduction_hc_vs_ocaml_avl"] >= 1.5
    assert s4096["speedup_pure_phys_vs_no_fast_eq"] >= 2.0
    assert s4096["revert_workload_hc_alloc_reduction_vs_pure"] >= 2.0


def test_verify_sh_strictly_offline_no_bind_mounts() -> None:
    raw = (PROTO_ROOT / "verify.sh").read_bytes()
    assert b"\r" not in raw
    assert all(b < 128 for b in raw)
    txt = raw.decode("utf-8")
    assert "--network=none" in txt
    assert "docker create --network=none" in txt
    assert "docker cp" in txt
    assert "docker rm -f" in txt
    # Never use -v / --volume / --mount bind mounts on OneDrive under Docker VMM.
    for line in txt.splitlines():
        stripped = line.strip()
        if stripped.startswith("#"):
            continue
        if "docker " in stripped:
            assert " -v " not in stripped, f"bind mount flag found: {stripped}"
            assert "--volume" not in stripped, f"bind mount flag found: {stripped}"
            assert "--mount" not in stripped, f"bind mount flag found: {stripped}"


def test_markdown_hygiene_and_relative_links() -> None:
    for md in (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md"):
        raw = md.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {md.name}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {md.name}"
        txt = raw.decode("utf-8")
        assert not EMOJI_RE.search(txt), f"emoji found in {md.name}"
        for target in re.findall(r"\]\(([^)]+)\)", txt):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-relative link {target!r} in {md.name}"
            resolved = (md.parent / target.split("#", 1)[0]).resolve()
            assert resolved.exists(), f"broken markdown link {target!r} in {md.name}"
        assert "35.0~~dev" in txt, f"Frama-C version missing in {md.name}"
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    for did, issue in LIVE_DEFECT_ISSUES.items():
        assert did in readme, f"missing {did} in README.md"
        assert f"issues/{issue}" in readme, f"missing issue #{issue} in README.md"
