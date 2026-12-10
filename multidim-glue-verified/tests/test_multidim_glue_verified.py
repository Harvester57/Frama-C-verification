"""Verification, hygiene, and report tests for MultidimGlue_core."""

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
    "BoundExp.v",
    "CellLocation.v",
    "CellMemory.v",
    "Extract.v",
    "MultidimDomain.v",
    "MultidimGlueApi.v",
    "MultidimGlueCexp.v",
    "MultidimGlueCompCertBridge.v",
    "NegativeWitnesses.v",
]

FORBIDDEN_V_PAT = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
    r"Hypothesis|Hypotheses|Context|Abort)\b"
)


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


def test_rocq_file_inventory_and_hygiene() -> None:
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == EXPECTED_V_FILES
    for fname in EXPECTED_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"{fname} has CR line endings"
        assert b"\t" not in raw, f"{fname} has TAB characters"
        assert all(b <= 127 for b in raw), f"{fname} has non-ASCII bytes"
        clean = _strip_coq_comments(raw.decode("utf-8"))
        assert not FORBIDDEN_V_PAT.search(clean), f"Forbidden declaration in {fname}"
    caches = [p for p in ROOT.rglob("*") if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))]
    assert caches == []


def test_zarith_shim_parity_and_extraction_hygiene() -> None:
    shim = ROCQ_DIR / "zarith_shim.ml"
    fval_shim = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert shim.read_bytes() == fval_shim.read_bytes()
    assert not (ROCQ_DIR / "float_shim.ml").exists()
    for fname in ("multidim_glue_rocq.ml", "multidim_glue_rocq.mli"):
        text = (EXTRACTED_DIR / fname).read_text(encoding="utf-8")
        for pat in (r"Obj\.magic", r"assert false", r"==", r"\bref\b", r":=", r"Float\."):
            assert not re.search(pat, text), f"Forbidden pattern {pat} in {fname}"


def test_dockerfile_layer_cache_parity() -> None:
    glue_df = (ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    core_df = (REPO / "multidim-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    glue_prefix = glue_df.split("LABEL ", 1)[0]
    core_prefix = core_df.split("LABEL ", 1)[0]
    assert glue_prefix == core_prefix


def test_compcert_bridge_uses_upstream_imports() -> None:
    text = (ROCQ_DIR / "MultidimGlueCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert Require Import" in text
    assert "Ctypes Cop Clight ClightBigstep" in text
    assert "Memdata Memory Values Globalenvs Events" in text


def test_rocq_report_passed_and_complete() -> None:
    report = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert report["track"] == "B"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["gates_total"] == 6
    assert report["admitted_count"] == 0
    assert report["theorems_total"] == 175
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
    assert len(report["negative_witnesses"]) == 9


def test_diff_report_passed_and_all_reproducers_verified() -> None:
    diff = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert diff["status"] == "passed"
    assert diff["passed"] is True
    assert diff["part_a_oracle"]["four_way_agreement"] is True
    assert diff["part_a_oracle"]["programs"] == 158
    assert diff["part_a_oracle"]["records"] >= 22559
    assert diff["part_b_live_multidim"]["unexplained_failures"] == 0
    assert diff["part_d_direct_calls"]["status"] == "passed"
    assert diff["part_d_direct_calls"]["model_check_failures"] == 0
    assert diff["part_d_direct_calls"]["ref_inv_failures"] == 0
    assert diff["part_e_multidim_glue"]["status"] == "passed"
    assert diff["part_e_multidim_glue"]["eva_domain"] == "multidim-glue"
    assert diff["part_e_multidim_glue"]["checks"] >= 40000
    assert diff["part_e_multidim_glue"]["soundness_failures"] == 0
    bugs = diff["known_bugs"]
    assert len(bugs) == 10
    assert all(b["reproduced_live"] for b in bugs)
    assert all(b["multidim_glue_sound"] for b in bugs)
    assert all(b["inside_modelled_core"] for b in bugs)


def test_docs_links_and_lf_hygiene() -> None:
    for doc in (
        ROOT / "README.md",
        ROOT / "TCB_AUDIT.md",
        REPO / "docs" / "PLAN_MULTIDIM_GLUE_VERIFIED.md",
    ):
        raw = doc.read_bytes()
        assert b"\r" not in raw, f"{doc.name} has CR line endings"
        text = raw.decode("utf-8")
        # Check every local markdown link starts with ./ or ../ or # or http
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
            target = m.group(1)
            assert target.startswith(("./", "../", "#", "http://", "https://")), (
                f"Non-relative link {target!r} in {doc.name}"
            )
