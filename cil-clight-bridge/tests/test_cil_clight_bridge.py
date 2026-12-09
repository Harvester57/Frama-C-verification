"""Host QA test suite for cil-clight-bridge and fc-certc.

Validates:
- rocq_report.json (0 Admitted, 0 unexpected axioms, 0 unsafe OCaml constructs,
  fresh extraction reproducibility, zarith_shim parity with fval-verified)
- certc_report.json (5/5 showcase binaries certified with 4-way oracle parity,
  CertifiedEvaChecker TCB reduction, 13/13 adversarial rejections at exact gate)
- All 5 generated JSON and self-contained offline HTML Assurance Certificates
- README.md and TCB_AUDIT.md numerical consistency with JSON reports
- Repository hygiene: LF line endings, explicit ./ or ../ Markdown relative
  links, zero emojis, zero solver caches or stray build outputs.
"""

from __future__ import annotations

import json
import pathlib
import re
from typing import Any

BRIDGE_ROOT = pathlib.Path(__file__).resolve().parent.parent
ROCQ_DIR = BRIDGE_ROOT / "rocq"
REPORTS_DIR = BRIDGE_ROOT / "reports"
CERTS_DIR = REPORTS_DIR / "certs"
SHOWCASE_DIR = BRIDGE_ROOT / "showcase"
FC_CERTC_DIR = BRIDGE_ROOT / "fc_certc"
README_PATH = BRIDGE_ROOT / "README.md"
TCB_AUDIT_PATH = BRIDGE_ROOT / "TCB_AUDIT.md"

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf\U00002300-\U000023ff]")

MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _load_json(path: pathlib.Path) -> dict[str, Any]:
    assert path.is_file(), f"Missing required JSON artifact: {path}"
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def test_rocq_report_integrity() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
    assert report["module"] == "CilClightBridge_core"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["admitted_count"] == 0
    assert report["zero_custom_axioms"] is True
    assert report["zero_compcert_parameters_core"] is True
    assert report["zero_obj_magic"] is True
    assert report["zero_assert_false"] is True
    assert report["zero_physical_equality"] is True
    assert report["zero_mutable_refs"] is True
    assert report["zero_rdefinitions_extracted"] is True
    assert report["zero_classical_extracted"] is True
    assert report["shim_identical_to_fval"] is True
    assert report["extraction_identical_to_committed"] is True
    assert report["ocaml_compile_ok"] is True
    assert report["signature_check_ok"] is True
    assert report["smoke_test_ok"] is True
    assert report["unexpected_axioms"] == []

    theorems = int(report["theorem_count"])
    lemmas = int(report["lemma_count"])
    total = int(report["total_proved_statements"])
    checked = int(report["assumptions_checked"])
    closed_n = int(report["closed_under_global_context_count"])
    reals_n = int(report["stdlib_reals_only_count"])
    compcert_n = int(report["stdlib_reals_and_compcert_count"])

    assert theorems >= 60
    assert total == theorems + lemmas
    assert checked == theorems
    assert closed_n + reals_n + compcert_n == theorems
    assert int(report["negative_witness_count"]) >= 8
    assert int(report["exported_operations_count"]) == 18


def test_extracted_ocaml_hygiene() -> None:
    ml_path = ROCQ_DIR / "extracted" / "cil_clight_bridge_core_rocq.ml"
    mli_path = ROCQ_DIR / "extracted" / "cil_clight_bridge_core_rocq.mli"
    shim_path = ROCQ_DIR / "zarith_shim.ml"
    assert ml_path.is_file() and mli_path.is_file() and shim_path.is_file()

    ml_text = ml_path.read_text(encoding="utf-8")
    for forbidden in ("Obj.magic", "assert false", "==", "Rdefinitions", "Classical"):
        assert forbidden not in ml_text, f"Forbidden construct {forbidden!r} in extracted ML"
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml_text)

    fval_shim = BRIDGE_ROOT.parent / "fval-verified" / "rocq" / "zarith_shim.ml"
    if fval_shim.is_file():
        assert shim_path.read_bytes() == fval_shim.read_bytes()


def test_certc_report_showcase_and_adversarial() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    assert report["status"] == "passed"
    assert report["showcase_total"] == 5
    assert report["showcase_passed"] == 5
    assert report["oracle_4way_parity_all_ok"] is True

    modules = report["showcase_modules"]
    assert isinstance(modules, list) and len(modules) == 5
    for mod in modules:
        assert isinstance(mod, dict)
        assert mod["passed"] is True
        assert mod["certified"] is True
        assert mod["bridge_status"] == "ok"
        assert mod["ccomp_exit_code"] == 0
        assert mod["oracle_4way_parity_ok"] is True
        assert mod["alarms_valid"] == mod["alarms_total"]
        assert mod["acsl_valid"] == mod["acsl_total"]
        assert int(mod["certified_eva_functions"]) >= 1
        assert isinstance(mod["binary_sha256"], str) and len(mod["binary_sha256"]) == 64

        oracles = mod["oracles"]
        assert isinstance(oracles, dict)
        for oname in ("gcc_O0", "gcc_O2", "gcc_asan_ubsan", "clang_O2"):
            assert oname in oracles
            assert oracles[oname]["parity_ok"] is True
            assert oracles[oname]["digest"] == mod["ccomp_digest"]

    cert_eva = report["certified_eva_summary"]
    assert isinstance(cert_eva, dict)
    assert int(cert_eva["certified_eva_functions"]) == 5
    assert int(cert_eva["total_functions_validated"]) == 30

    assert int(report["adversarial_total"]) >= 12
    assert report["adversarial_passed"] == report["adversarial_total"]
    assert int(report["adversarial_ub_gate_passed"]) >= 6
    assert int(report["adversarial_bridge_gate_passed"]) >= 6

    cases = report["adversarial_cases"]
    assert isinstance(cases, list)
    for case in cases:
        assert isinstance(case, dict)
        assert case["passed"] is True
        assert case["no_binary_produced"] is True
        assert case["actual_gate"] == case["expected_gate"]
        if case["expected_diagnostic"] is not None:
            assert case["actual_diagnostic"] == case["expected_diagnostic"]


def test_assurance_certificates_schema_and_html() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    modules = report["showcase_modules"]
    assert isinstance(modules, list)
    for mod in modules:
        assert isinstance(mod, dict)
        cert_json_path = REPORTS_DIR / str(mod["cert_json"])
        cert_html_path = REPORTS_DIR / str(mod["cert_html"])
        assert cert_json_path.is_file(), f"Missing cert JSON: {cert_json_path}"
        assert cert_html_path.is_file(), f"Missing cert HTML: {cert_html_path}"

        cert = _load_json(cert_json_path)
        assert cert["status"] == "certified"
        assert cert["failed_gate"] is None
        assert cert["target"] == "x86_64-linux"
        assert cert["machdep"] == "gcc_x86_64"

        src = cert["source"]
        assert isinstance(src, dict)
        assert isinstance(src["sha256"], str) and len(src["sha256"]) == 64
        assert isinstance(src["preprocessed_sha256"], str) and len(src["preprocessed_sha256"]) == 64

        fc = cert["framac_verification"]
        assert isinstance(fc, dict)
        assert fc["dropin_version"] == "Unified Drop-In v4"
        assert fc["ub_and_spec_gate"]["gate_passed"] is True

        rocq = cert["rocq_bridge_core"]
        assert isinstance(rocq, dict)
        assert rocq["module"] == "CilClightBridge_core"
        assert rocq["admitted_count"] == 0
        assert rocq["zero_custom_axioms"] is True

        br = cert["bridge_validation"]
        assert isinstance(br, dict)
        assert br["status"] == "ok"
        assert br["machdep_check"] == "ok"
        assert br["composite_env_check"] == "ok"
        assert br["program_validation"] == "ok"

        cc = cert["compcert_compilation"]
        assert isinstance(cc, dict)
        assert cc["compiled"] is True
        assert cc["binary_sha256"] == mod["binary_sha256"]

        html_text = cert_html_path.read_text(encoding="utf-8")
        assert "<!DOCTYPE html>" in html_text
        assert "fc-certc Full-Stack C99 Assurance Certificate" in html_text
        assert str(src["sha256"]) in html_text
        assert str(cc["binary_sha256"]) in html_text
        assert "http://" not in html_text and "https://" not in html_text


def test_docs_consistency_and_markdown_links() -> None:
    rocq = _load_json(ROCQ_DIR / "rocq_report.json")
    certc = _load_json(REPORTS_DIR / "certc_report.json")

    readme = README_PATH.read_text(encoding="utf-8")
    tcb = TCB_AUDIT_PATH.read_text(encoding="utf-8")

    # Verify numerical consistency between reports and README
    assert f"**{rocq['theorem_count']}**" in readme
    assert f"**{rocq['lemma_count']}**" in readme
    assert f"{rocq['total_proved_statements']} proved statements" in readme
    assert f"`{rocq['closed_under_global_context_count']}` Closed" in readme
    assert (
        f"`{certc['certified_eva_summary']['certified_eva_functions']}/{certc['certified_eva_summary']['total_functions_validated']}`"
        in readme
    )
    assert f"({certc['adversarial_passed']}/{certc['adversarial_total']} Rejected" in readme
    assert f"({certc['showcase_passed']}/{certc['showcase_total']} Certified" in readme

    # Explicit ./ or ../ relative Markdown links and target existence
    for md_path in (README_PATH, TCB_AUDIT_PATH):
        text = md_path.read_text(encoding="utf-8")
        links = MD_LINK_RE.findall(text)
        assert links, f"Expected Markdown links in {md_path}"
        for target in links:
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), (
                f"Markdown link {target!r} in {md_path.name} must start with './' or '../'"
            )
            rel_file = target.split("#", 1)[0]
            resolved = (md_path.parent / rel_file).resolve()
            assert resolved.exists(), f"Broken relative link {target!r} in {md_path.name} -> {resolved}"

    # Ensure honest TCB sections are present
    for required_topic in ("export_cil_sexp.ml", "parse_clight.ml", "ocamlopt", "Alt-Ergo", "ccomp"):
        assert required_topic in tcb


def test_repo_hygiene_lf_no_emoji_no_caches() -> None:
    for path in BRIDGE_ROOT.rglob("*"):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        assert not path.name.endswith(
            (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".glob", ".aux", ".cmx", ".cmi", ".cmxs", ".exe")
        ), f"Build or cache artifact found in tree: {path}"
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending found in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"Emoji character found in {path}"
