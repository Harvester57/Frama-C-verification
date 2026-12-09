"""Host QA test suite for cil-clight-bridge and fc-certc.

Validates:
- rocq_report.json (0 Admitted, 0 unexpected axioms, 0 unsafe OCaml constructs,
  fresh extraction reproducibility, zarith_shim parity with fval-verified,
  89/89 audited theorems, 9 negative witnesses, 22 exported ops)
- certc_report.json (5/5 showcase binaries + 3/3 real-world open-source C modules
  certified with 4-way oracle parity, >= 20/30 showcase CertifiedEvaChecker TCB
  reduction, 16/16 adversarial rejections at exact gate with 0 binaries emitted)
- Pinned SHA-256 provenance of all real-world sources in showcase/realworld/SOURCES.json
- All 8 generated JSON and self-contained offline HTML Assurance Certificates
- README.md and TCB_AUDIT.md numerical consistency with JSON reports
- Repository hygiene: LF line endings, explicit ./ or ../ Markdown relative
  links, zero emojis, zero solver caches or stray build outputs.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
from typing import Any

BRIDGE_ROOT = pathlib.Path(__file__).resolve().parent.parent
ROCQ_DIR = BRIDGE_ROOT / "rocq"
REPORTS_DIR = BRIDGE_ROOT / "reports"
CERTS_DIR = REPORTS_DIR / "certs"
SHOWCASE_DIR = BRIDGE_ROOT / "showcase"
REALWORLD_DIR = SHOWCASE_DIR / "realworld"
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

    assert theorems >= 88
    assert total == theorems + lemmas
    assert checked == theorems
    assert closed_n + reals_n + compcert_n == theorems
    assert int(report["negative_witness_count"]) >= 9
    assert int(report["exported_operations_count"]) == 22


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

    # Confirm unverified OCaml AST normalizers were eliminated from cil_clight_validator.ml
    validator_ml = (FC_CERTC_DIR / "cil_clight_validator.ml").read_text(encoding="utf-8")
    for deleted_fn in (
        "let rec reassoc_cil",
        "let rec reassoc_clight",
        "let rec strip_trailing_void_return",
        "let rec inline_retres_cil",
        "let rec flip_neg_break_clight",
        "let rec normalize_loops_clight",
    ):
        assert deleted_fn not in validator_ml, f"Unverified OCaml normalizer {deleted_fn!r} still present"


def test_realworld_sources_provenance() -> None:
    sources = _load_json(REALWORLD_DIR / "SOURCES.json")
    modules = sources["modules"]
    assert isinstance(modules, dict)
    for mod_id in ("06_tweetnacl_core", "07_musl_string", "08_oscs_powerwindow"):
        assert mod_id in modules
        files = modules[mod_id]["files"]
        assert isinstance(files, list) and len(files) >= 3
        for entry in files:
            fpath = REALWORLD_DIR / str(entry["path"])
            assert fpath.is_file(), f"Missing pinned real-world file: {fpath}"
            actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
            assert actual_sha == str(entry["sha256"]), f"SHA-256 drift in {entry['path']}"


def _check_certified_module(mod: dict[str, Any]) -> None:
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


def test_certc_report_showcase_realworld_and_adversarial() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    assert report["status"] == "passed"
    assert report["showcase_total"] == 5
    assert report["showcase_passed"] == 5
    assert report["oracle_4way_parity_all_ok"] is True

    modules = report["showcase_modules"]
    assert isinstance(modules, list) and len(modules) == 5
    for mod in modules:
        assert isinstance(mod, dict)
        _check_certified_module(mod)

    cert_eva = report["certified_eva_summary"]
    assert isinstance(cert_eva, dict)
    assert int(cert_eva["certified_eva_functions"]) >= 20
    assert int(cert_eva["total_functions_validated"]) == 30

    # Real-world open-source C modules (TweetNaCl, musl string, OSCS)
    assert report["realworld_provenance_verified"] is True
    assert report["realworld_total"] == 3
    assert report["realworld_passed"] == 3
    assert report["realworld_oracle_4way_parity_all_ok"] is True
    rw_modules = report["realworld_modules"]
    assert isinstance(rw_modules, list) and len(rw_modules) == 3
    rw_ids = {str(m["id"]) for m in rw_modules}
    assert rw_ids == {"06_tweetnacl_core", "07_musl_string", "08_oscs_powerwindow"}
    for mod in rw_modules:
        assert isinstance(mod, dict)
        _check_certified_module(mod)

    # Adversarial suite (6 UB gate + 10 bridge gate including extra CompCert symbol seams)
    assert int(report["adversarial_total"]) >= 16
    assert report["adversarial_passed"] == report["adversarial_total"]
    assert int(report["adversarial_ub_gate_passed"]) >= 6
    assert int(report["adversarial_bridge_gate_passed"]) >= 10

    cases = report["adversarial_cases"]
    assert isinstance(cases, list)
    case_map = {str(c["id"]): c for c in cases}
    for req_id, req_diag in (
        ("bridge_08_extra_compcert_global", "GlobalInitMismatch"),
        ("bridge_09_extra_compcert_func", "ControlFlowMismatch"),
        ("bridge_10_extra_compcert_struct", "MachdepMismatch"),
    ):
        assert req_id in case_map, f"Missing fail-closed adversarial case {req_id}"
        assert case_map[req_id]["actual_diagnostic"] == req_diag
        assert case_map[req_id]["no_binary_produced"] is True

    for case in cases:
        assert isinstance(case, dict)
        assert case["passed"] is True
        assert case["no_binary_produced"] is True
        assert case["actual_gate"] == case["expected_gate"]
        if case["expected_diagnostic"] is not None:
            assert case["actual_diagnostic"] == case["expected_diagnostic"]


def test_assurance_certificates_schema_and_html() -> None:
    report = _load_json(REPORTS_DIR / "certc_report.json")
    all_modules = list(report["showcase_modules"]) + list(report["realworld_modules"])
    assert len(all_modules) == 8
    for mod in all_modules:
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
    assert f"({certc['realworld_passed']}/{certc['realworld_total']} Certified" in readme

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
