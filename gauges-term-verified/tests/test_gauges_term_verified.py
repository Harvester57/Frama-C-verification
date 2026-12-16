"""Host unit tests and artifact gates for gauges-term-verified/ (GaugesTerm_core)."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import pytest

STAGE_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = STAGE_ROOT.parent
ROCQ_DIR = STAGE_ROOT / "rocq"
EXTRACTED_DIR = ROCQ_DIR / "extracted"
DIFF_DIR = STAGE_ROOT / "diff"
DOCKER_DIR = STAGE_ROOT / "docker"

PROOF_V_FILES: tuple[str, ...] = (
    "TermTypes.v",
    "TermWTO.v",
    "TermApi.v",
    "TermCompCertBridge.v",
    "NegativeWitnesses.v",
)

REQUIRED_API_OPS: tuple[str, ...] = (
    "api_term_extract_iter_bound",
    "api_term_extract_loop_bound",
    "api_term_merge_bound",
    "api_term_classify_loop",
    "api_term_join_verdict",
    "api_term_verdict_is_terminates",
    "api_term_verdict_bound",
    "api_term_wto_heads",
    "api_term_wto_is_well_formed",
    "api_term_cg_is_acyclic",
    "api_term_cg_recursive_nodes",
    "api_term_eval_function",
    "api_term_emit_loop_variant",
    "api_term_wto_step_rank",
    "api_term_wto_max_steps",
)

EXPECTED_NEGATIVE_WITNESS_THEOREMS: tuple[str, ...] = (
    "refute_buggy_wrapping_u32_counter",
    "fixed_unbounded_z_counter_satisfies_spec",
    "refute_buggy_ignore_backgoto",
    "fixed_wto_backgoto_satisfies_spec",
    "refute_buggy_missing_mutual_rec_scc",
    "fixed_scc_acyclicity_satisfies_spec",
    "refute_buggy_bound_before_nonterm",
    "fixed_nonterm_first_satisfies_spec",
    "refute_buggy_inner_resets_outer",
    "fixed_wto_nested_counter_satisfies_spec",
    "refute_buggy_nondivisible_neq_step",
    "fixed_divisibility_neq_satisfies_spec",
)

EXPECTED_NONTERM_CONTROL_CATEGORIES: frozenset[str] = frozenset(
    {
        "nonterm_unsigned_wrap",
        "nonterm_step_skip",
        "nonterm_backward_goto",
        "nonterm_recursion",
        "nonterm_data_ptr",
    }
)

EMOJI_RE = re.compile(r"[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
FORBIDDEN_ROCQ_RE = re.compile(r"\b(?:Admitted|Axiom|Parameter|Conjecture|Abort)\b")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _strip_comments(src: str) -> str:
    """Strip nested (* ... *) Rocq/OCaml comments while preserving line count."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if i + 1 < n and src[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "*)":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_json(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _check_report_flag(report: dict[str, Any], key: str) -> bool:
    """Read a boolean gate flag either at top-level or inside a nested 'gates'/'checks' mapping."""
    if key in report:
        val = report[key]
        return bool(val) if isinstance(val, bool) else str(val).upper() in {"PASS", "PASSED", "TRUE"}
    for subkey in ("checks", "gates", "hygiene", "extraction", "assumptions"):
        sub = report.get(subkey)
        if isinstance(sub, dict) and key in sub:
            val = sub[key]
            return bool(val) if isinstance(val, bool) else str(val).upper() in {"PASS", "PASSED", "TRUE"}
    raise AssertionError(f"Expected gate key {key!r} not found in rocq_report.json")


# =============================================================================
# 1. Source Hygiene, Track B Dockerfile, and Modularity
# =============================================================================


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    v_files = sorted(ROCQ_DIR.glob("*.v"))
    names = {p.name for p in v_files}
    for req in PROOF_V_FILES:
        assert req in names, f"Missing required Rocq source file: {req}"
    assert "Extract.v" in names, "Missing rocq/Extract.v"

    for p in v_files:
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"{p.name}: CRLF line endings found"
        text = raw.decode("ascii")
        assert "\t" not in text, f"{p.name}: tab character found"
        assert not EMOJI_RE.search(text), f"{p.name}: emoji found"
        loc = raw.count(b"\n")
        assert loc < 1200, f"{p.name}: exceeds 1,200 LoC cap ({loc} lines)"
        stripped = _strip_comments(text)
        forbidden = FORBIDDEN_ROCQ_RE.findall(stripped)
        assert not forbidden, f"{p.name}: forbidden Rocq declarations found: {forbidden}"


@pytest.mark.unit
def test_no_solver_cache_files() -> None:
    caches = [p for pattern in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in STAGE_ROOT.rglob(pattern)]
    assert not caches, f"Solver cache files must not be committed: {caches}"


@pytest.mark.unit
def test_dockerfile_track_b_prefix() -> None:
    own = (DOCKER_DIR / "Dockerfile.rocq").read_text(encoding="utf-8")
    ref = (REPO_ROOT / "gauges-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "\r\n" not in own
    own_prefix = own.split("LABEL ", 1)[0]
    ref_prefix = ref.split("LABEL ", 1)[0]
    assert own_prefix == ref_prefix, "Dockerfile.rocq pre-LABEL prefix must match unified Track B shim"


@pytest.mark.unit
def test_compcert_bridge_direct_imports_no_mirror() -> None:
    src = _strip_comments((ROCQ_DIR / "TermCompCertBridge.v").read_text(encoding="utf-8"))
    assert "From compcert.common Require Import" in src
    assert "Smallstep" in src
    assert "From compcert.cfrontend Require Import" in src
    assert "Clight" in src
    for mirror in ("Coqlib.v", "Smallstep.v", "Clight.v", "Integers.v", "Values.v"):
        assert not (ROCQ_DIR / mirror).exists(), f"Manual CompCert mirror forbidden: {mirror}"


@pytest.mark.unit
def test_negative_witness_theorems_present() -> None:
    src = _strip_comments((ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8"))
    found = set(re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", src, re.M))
    missing = [t for t in EXPECTED_NEGATIVE_WITNESS_THEOREMS if t not in found]
    assert not missing, f"Missing expected negative witness theorems: {missing}"


@pytest.mark.unit
def test_required_api_ops_in_term_api_and_extraction() -> None:
    api_src = _strip_comments((ROCQ_DIR / "TermApi.v").read_text(encoding="utf-8"))
    defs = set(re.findall(r"^\s*Definition\s+(api_term_[A-Za-z0-9_]+)", api_src, re.M))
    assert defs == set(REQUIRED_API_OPS), f"TermApi.v ops mismatch: {defs ^ set(REQUIRED_API_OPS)}"

    diff_mli = EXTRACTED_DIR / "gauges_term_diff_rocq.mli"
    assert diff_mli.is_file(), "Missing extracted gauges_term_diff_rocq.mli"
    mli_text = diff_mli.read_text(encoding="utf-8")
    exposed = set(re.findall(r"^val\s+(api_term_[A-Za-z0-9_]+)\s*:", mli_text, re.M))
    missing = [op for op in REQUIRED_API_OPS if op not in exposed]
    assert not missing, f"Missing api_term_* in gauges_term_diff_rocq.mli: {missing}"


@pytest.mark.unit
def test_zarith_shim_identical_to_fval() -> None:
    own = ROCQ_DIR / "zarith_shim.ml"
    fval = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert own.is_file(), "Missing gauges-term-verified/rocq/zarith_shim.ml"
    assert fval.is_file(), "Missing fval-verified/rocq/zarith_shim.ml"
    assert _sha256(own) == _sha256(fval), "zarith_shim.ml must be byte-identical to fval-verified"


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_files = sorted(EXTRACTED_DIR.glob("*.ml")) + sorted(EXTRACTED_DIR.glob("*.mli"))
    assert extracted_files, "No extracted OCaml files found under rocq/extracted/"
    for path in extracted_files:
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"{path.name}: CRLF line endings found"
        stripped = _strip_comments(raw.decode("utf-8"))
        assert "Obj.magic" not in stripped, f"{path.name}: Obj.magic forbidden"
        assert "assert false" not in stripped, f"{path.name}: assert false forbidden"
        assert " == " not in stripped, f"{path.name}: physical equality (==) forbidden"
        assert not re.search(r"\bref\b", stripped), f"{path.name}: mutable ref forbidden"
        assert ":=" not in stripped, f"{path.name}: mutable assignment (:=) forbidden"


# =============================================================================
# 2. rocq_report.json Gates
# =============================================================================


@pytest.mark.unit
def test_rocq_report_gates() -> None:
    report_path = ROCQ_DIR / "rocq_report.json"
    assert report_path.is_file(), "Missing rocq/rocq_report.json"
    report = _load_json(report_path)

    status = str(report.get("status", "")).upper()
    assert status in {"PASS", "PASSED"}, f"rocq_report.json status must be PASS, got {status!r}"
    assert report.get("admitted_count") == 0, f"Expected admitted_count == 0, got {report.get('admitted_count')}"

    for flag in (
        "zero_custom_axioms",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "extraction_identical_to_committed",
        "zarith_shim_identical_to_fval",
    ):
        assert _check_report_flag(report, flag), f"rocq_report.json gate {flag!r} did not pass"


# =============================================================================
# 3. diff_report.json Gates and Oracle Hygiene
# =============================================================================


@pytest.mark.unit
def test_diff_files_hygiene() -> None:
    for name in ("c99_term_oracle.c", "diff_probe.ml", "run_diff.sh", "diff_report.json"):
        path = DIFF_DIR / name
        assert path.is_file(), f"Missing diff/{name}"
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"diff/{name}: CRLF line endings found"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"diff/{name}: emoji found"

    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert not re.search(r"\bopam\s+(?:env|exec|switch)\b", run_diff), (
        "run_diff.sh must not invoke opam env/exec/switch (bypasses ledger frama-c recorder)"
    )
    assert "PATH=" not in run_diff, "run_diff.sh must not overwrite PATH"


@pytest.mark.unit
def test_diff_report_gates() -> None:
    report_path = DIFF_DIR / "diff_report.json"
    assert report_path.is_file(), "Missing diff/diff_report.json"
    report = _load_json(report_path)

    assert report.get("status") == "PASS"
    assert report.get("discrepancies") == 0
    assert int(report.get("c99_4way_checks", 0)) >= 4
    assert int(report.get("terminating_cases_checked", 0)) >= 100
    assert int(report.get("nested_traces_checked", 0)) >= 4
    assert int(report.get("nested_rank_transitions_checked", 0)) >= 90
    assert int(report.get("nonterm_controls_checked", 0)) >= 30
    assert report.get("nonterm_false_terminates") == 0
    assert int(report.get("negative_witnesses_checked", 0)) == 6
    assert int(report.get("variant_checks_passed", 0)) >= 8000
    assert int(report.get("api_ops_covered", 0)) == len(REQUIRED_API_OPS)
    assert int(report.get("frama_c_live_checks", 0)) >= 3

    witnesses = report.get("negative_witnesses")
    assert isinstance(witnesses, list) and len(witnesses) == 6
    for w in witnesses:
        assert w["buggy_refuted"] is True, f"Negative witness {w['id']} did not refute buggy model"
        assert w["verified_passed"] is True, f"Negative witness {w['id']} did not pass verified API"

    nested = report.get("nested_traces")
    assert isinstance(nested, list) and len(nested) >= 4
    for ns in nested:
        assert ns["strict_decrease"] is True, f"Nested trace {ns['id']} failed strict wto_step_rank decrease"

    nonterms = report.get("nonterm_controls")
    assert isinstance(nonterms, list) and len(nonterms) == 30
    ids = {nt["id"] for nt in nonterms}
    cats = {nt["category"] for nt in nonterms}
    assert len(ids) == 30, "Duplicate non-terminating control IDs found"
    assert cats == EXPECTED_NONTERM_CONTROL_CATEGORIES
    for nt in nonterms:
        assert nt["steps_capped"] == 10000, f"Control {nt['id']} did not run to MAX_STEPS=10000"
        assert nt["false_terminates"] is False, f"Control {nt['id']} produced false Terminates"
        assert not str(nt["verdict"]).startswith("TV_Terminates"), (
            f"Control {nt['id']} verdict must not be TV_Terminates: {nt['verdict']}"
        )


# =============================================================================
# 4. Markdown Documentation Hygiene
# =============================================================================


@pytest.mark.unit
def test_markdown_docs_hygiene_and_links() -> None:
    readme = STAGE_ROOT / "README.md"
    tcb = STAGE_ROOT / "TCB_AUDIT.md"
    for doc in (readme, tcb):
        assert doc.is_file(), f"Missing {doc.name}"
        raw = doc.read_bytes()
        assert b"\r\n" not in raw, f"{doc.name}: CRLF line endings found"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"{doc.name}: emoji found"

        for target in MD_LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), (
                f"{doc.name}: local Markdown link must start with ./ or ../: {target!r}"
            )
            rel_path = target.split("#", 1)[0]
            resolved = (doc.parent / rel_path).resolve()
            assert resolved.exists(), f"{doc.name}: broken relative link {target!r} -> {resolved}"

    readme_text = readme.read_text(encoding="utf-8")
    assert "<!-- BEGIN GENERATED: scope" in readme_text
    assert "<!-- END GENERATED: scope -->" in readme_text
