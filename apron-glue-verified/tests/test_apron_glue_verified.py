"""Verification, hygiene, parity, and report tests for ApronGlue_core."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
ROCQ_DIR = ROOT / "rocq"
EXTRACTED_DIR = ROCQ_DIR / "extracted"
DIFF_DIR = ROOT / "diff"

EXPECTED_V_FILES = [
    "ApronBoxManager.v",
    "ApronDomain.v",
    "ApronGlueApi.v",
    "ApronGlueCompCertBridge.v",
    "ApronTranslate.v",
    "ApronTypes.v",
    "Extract.v",
    "LocationsContextProduct.v",
    "NegativeWitnesses.v",
]

FORBIDDEN_V_PAT = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
    r"Hypothesis|Hypotheses|Context|Abort)\b"
)

EMOJI_PAT = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f000-\U0001f2ff]")


def _strip_coq_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def test_rocq_file_inventory_size_and_hygiene() -> None:
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == EXPECTED_V_FILES
    for fname in EXPECTED_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"{fname} has CR line endings"
        assert b"\t" not in raw, f"{fname} has TAB characters"
        assert all(b <= 127 for b in raw), f"{fname} has non-ASCII bytes"
        text = raw.decode("utf-8")
        line_count = len(text.splitlines())
        assert line_count <= 1500, f"{fname} exceeds 1,500-line modularity cap ({line_count})"
        clean = _strip_coq_comments(text)
        assert not FORBIDDEN_V_PAT.search(clean), f"Forbidden declaration in {fname}"
    caches = [p for p in ROOT.rglob("*") if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))]
    assert caches == []


def test_zarith_shim_parity_and_extraction_hygiene() -> None:
    shim = ROCQ_DIR / "zarith_shim.ml"
    fval_shim = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert shim.read_bytes() == fval_shim.read_bytes()
    assert not (ROCQ_DIR / "float_shim.ml").exists()
    for fname in ("apron_glue_core_rocq.ml", "apron_glue_core_rocq.mli"):
        raw = (EXTRACTED_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"{fname} has CR line endings"
        text = raw.decode("utf-8")
        for pat in (r"Obj\.magic", r"assert false", r"==", r"\bref\b", r":=", r"Float\."):
            assert not re.search(pat, text), f"Forbidden pattern {pat} in {fname}"


def test_dockerfile_layer_cache_parity() -> None:
    apron_df = (ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    model_df = (REPO / "model-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "\r" not in apron_df
    apron_prefix = apron_df.split("LABEL ", 1)[0]
    model_prefix = model_df.split("LABEL ", 1)[0]
    assert apron_prefix == model_prefix


def test_compcert_bridge_uses_upstream_imports() -> None:
    text = (ROCQ_DIR / "ApronGlueCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert Require Import" in text
    assert "Coqlib Maps Errors Integers AST Memdata Memory Values Globalenvs Events" in text
    assert "Ctypes Cop Clight ClightBigstep" in text


def test_rocq_report_passed_and_complete() -> None:
    report = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert report["track"] == "B"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["gates_total"] == 6
    assert report["admitted_count"] == 0
    assert report["theorems_total"] == 78
    assert report["lemmas_total"] == 58
    assert report["proved_statements_total"] == 136
    assert report["axiom_audit"]["unexpected_axioms"] == []
    assert (
        report["axiom_audit"]["closed_under_global_context"]
        + report["axiom_audit"]["stdlib_4_axioms_only"]
        + report["axiom_audit"]["stdlib_4_plus_compcert_events"]
        == report["theorems_total"]
    )
    assert report["notes"] == []
    shim_sha = hashlib.sha256((ROCQ_DIR / "zarith_shim.ml").read_bytes()).hexdigest()
    assert report["zarith_shim_sha256"] == shim_sha
    for fname in ("apron_glue_core_rocq.ml", "apron_glue_core_rocq.mli"):
        sha = hashlib.sha256((EXTRACTED_DIR / fname).read_bytes()).hexdigest()
        assert report["extraction"][fname]["sha256"] == sha
    witnesses = report["negative_witnesses"]
    assert len(witnesses) == 12
    assert sum(1 for w in witnesses if w["class"] == "bug") == 9
    assert sum(1 for w in witnesses if w["class"] == "trap") == 3


def test_diff_report_passed_and_all_reproducers_verified() -> None:
    diff = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert diff["domain"] == "ApronGlue_core"
    assert diff["status"] == "passed"
    assert diff["passed"] is True
    assert diff["part_a_oracle"]["four_way_agreement"] is True
    assert diff["part_a_oracle"]["programs"] == 36
    assert diff["part_a_oracle"]["records"] >= 70
    assert diff["part_b_live_eva"]["oracle_control_rc"] == 0
    assert diff["part_b_live_eva"]["oracle_apron_glue_rc"] == 0
    assert diff["part_b_live_eva"]["oracle_apron_glue_invalid_status"] == 0
    assert diff["part_b_live_eva"]["reproducers_count"] == 5
    assert diff["part_b_live_eva"]["repro1_upstream_reproduced"] is True
    assert diff["part_b_live_eva"]["repro2_upstream_reproduced"] is True
    assert diff["part_b_live_eva"]["all_apron_glue_sound"] is True
    assert diff["part_c_snippets"]["snippets"] == 40
    assert diff["part_c_snippets"]["records"] == 40
    assert diff["part_c_snippets"]["four_way_agreement"] is True
    assert diff["part_c_snippets"]["soundness_failures"] == 0
    assert diff["part_d_direct_checks"]["status"] == "passed"
    assert diff["part_d_direct_checks"]["upstream_eva_product_failures"] == 0
    assert diff["part_d_direct_checks"]["locations_product_size_fatal_confirmed"] is True
    assert diff["part_d_direct_checks"]["ival_error_bottom_confirmed"] is True
    assert diff["part_d_direct_checks"]["extracted_randomized_checks"] >= 3000
    assert diff["part_d_direct_checks"]["extracted_randomized_failures"] == 0
    assert diff["part_e_extracted_replay"]["status"] == "passed"
    assert diff["part_e_extracted_replay"]["eva_domain"] == "apron-glue"
    assert diff["part_e_extracted_replay"]["defects_replayed"] == 5
    assert diff["part_e_extracted_replay"]["soundness_failures"] == 0
    bugs = diff["known_bugs"]
    assert len(bugs) == 5
    assert [b["bug_id"] for b in bugs] == [
        "DEF-APRON-01",
        "DEF-APRON-02",
        "DEF-APRON-03",
        "DEF-APRON-04",
        "DEF-APRON-05",
    ]
    assert all(b["reproduced_live"] for b in bugs)
    assert all(b["apron_glue_sound"] for b in bugs)
    assert all(b["inside_modelled_core"] for b in bugs)


def test_docs_links_caveats_lf_and_no_emojis() -> None:
    tcb_text = (ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "Scope and Modeling Caveats" in tcb_text
    for doc in (
        ROOT / "README.md",
        ROOT / "TCB_AUDIT.md",
        REPO / "docs" / "PLAN_APRON_GLUE_VERIFIED.md",
    ):
        raw = doc.read_bytes()
        assert b"\r" not in raw, f"{doc.name} has CR line endings"
        text = raw.decode("utf-8")
        assert not EMOJI_PAT.search(text), f"Emoji found in {doc.name}"
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
            target = m.group(1)
            assert target.startswith(("./", "../", "#", "http://", "https://")), (
                f"Non-relative link {target!r} in {doc.name}"
            )
