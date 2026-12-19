"""Host QA suite for parser-verified (Parser_core, Stage 45)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_PARSER_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "parser_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "parser_core_rocq.mli"

V_FILES = [
    "ParserTypes.v",
    "CLexerCore.v",
    "LexerhackEnv.v",
    "CParserCore.v",
    "LogicPreprocess.v",
    "LogicLexerCore.v",
    "LogicParserCore.v",
    "NegativeWitnesses.v",
    "ParserApi.v",
    "ParserCompCertBridge.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "ParserCompCertBridge.v"
COMPCERT_IMPORTERS = {"ParserCompCertBridge.v"}
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/parser_core_rocq.ml",
    "rocq/extracted/parser_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_parser_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "diff/live/manifest.json",
]
MARKDOWN_FILES = [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC]

LIVE_DEFECT_ISSUES = {
    "bug_clexer_comment_eat": 331,
    "bug_clexer_wide_hex_escape": 332,
    "bug_cparser_param_typedef": 333,
    "bug_cparser_spec_drop_misattach": 334,
    "bug_lexerhack_context_desync": 335,
    "bug_logic_preprocess_oneline_inject": 336,
    "bug_logic_preprocess_sentinels_linedrop": 337,
    "bug_logic_lexer_hex_oct_ucn": 338,
    "bug_logic_lexer_check_merge_stack": 339,
    "bug_logic_parser_loop_ext_drop": 340,
    "bug_logic_parser_unary_plus": 341,
}
SEEDED_DEFECTS = {"bug_logic_lexer_hex_oct_ucn", "bug_logic_parser_unary_plus"}

CITED_THEOREMS = {
    "ParserTypes.v": ["bstring_eqb_iff"],
    "CLexerCore.v": [
        "lex_c_int_nonneg",
        "scan_comment_or_annot_empty_preserves_rest",
        "scan_linedir_filename_no_newline_leak",
        "scan_ghost_else_never_crashes",
        "decode_utf8_2byte_exact",
        "decode_c_hex_escape_bounds",
        "decode_c_hex_escape_rejects_upper_X",
    ],
    "LexerhackEnv.v": [
        "lh_push_pop_preserves_classify",
        "lh_inner_type_restores_outer_ident",
        "lh_typedef_stack_nested_preserved",
        "lh_for_scope_restores_outer",
        "lh_ghost_proto_balanced",
        "scan_line_ref_handles_crlf_and_flags",
    ],
    "CParserCore.v": [
        "c_prec_mul_over_add",
        "c_assoc_sub_left",
        "c_assoc_ternary_right",
        "parse_param_paren_typedef_is_fnptr",
        "attach_decl_spec_never_drops",
        "attach_ghost_spec_covers_all",
        "attach_label_spec_entry_reachable",
    ],
    "LogicPreprocess.v": [
        "pp_scan_ignores_annot_in_string",
        "pp_scan_ignores_annot_in_comment",
        "pp_emit_oneline_never_injects_code",
        "pp_utf8_roundtrip",
        "pp_strip_line_directive_preserves_non_hash",
        "pp_close_annot_comment_no_splice",
    ],
    "LogicLexerCore.v": [
        "lex_acsl_hex_single_char",
        "lex_acsl_hex_041_is_65",
        "lex_acsl_hex_wide_1234_is_4660",
        "lex_acsl_oct_escape_bounds",
        "lex_acsl_ucn_valid_scalar",
        "lex_utf8_step_splits_consecutive_ops",
        "lex_acsl_stream_fresh_state_no_leak",
        "lex_acsl_stream_preserves_requires_var_in_expr",
        "lex_acsl_hex_code_bounds",
        "lex_acsl_oct_code_bounds",
        "acsl_wchar_trunc_value_range",
    ],
    "LogicParserCore.v": [
        "acsl_prec_and_over_or",
        "acsl_assoc_imp_right",
        "acsl_unary_plus_promotes_char_sizeof",
        "desugar_rel_chain_monotone_lt_sound",
        "desugar_rel_chain_rejects_mixed_lt_gt",
        "concat_loop_preserves_existing_assigns",
        "concat_loop_preserves_existing_alloc",
        "classify_acsl_annot_preserves_non_ext_clauses",
        "escape_acsl_label_no_backslash3",
        "parse_inductive_cases_keeps_tvars_in_scope",
    ],
    "ParserApi.v": [
        "api_lex_c_int_spec",
        "api_decode_c_hex_escape_spec",
        "api_lh_scope_spec",
        "api_scan_line_ref_spec",
        "api_parse_param_paren_spec",
        "api_attach_decl_spec_spec",
        "api_pp_utf8_roundtrip_spec",
        "api_pp_emit_oneline_spec",
        "api_lex_acsl_hex_escape_spec",
        "api_lex_acsl_stream_spec",
        "api_concat_loop_assigns_alloc_spec",
        "api_unary_plus_sizeof_spec",
        "api_lex_acsl_hex_code_spec",
        "api_acsl_wchar_trunc_value_spec",
    ],
    "ParserCompCertBridge.v": [
        "bridge_lex_c_int_u64_exact",
        "bridge_hex_escape_u64_wraparound_compcert",
        "bridge_eval_c_div_compcert",
        "bridge_c_int_kind_sizeof",
        "bridge_unary_plus_promotion_compcert",
        "bridge_param_typedef_distinct_compcert_type",
        "bridge_hex_float_0x1_8p1_exact",
        "bridge_dec_float_0_1_inexact",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
WITNESS_RE = re.compile(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$", re.M
)
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("PARSER_ROCQ_IMAGE", "acsl-typing-rocq:local")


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
    patterns = ("*.sh", "*.py", "*.ml", "*.mli", "*.c", "*.i", "*.json", "*.md", "Dockerfile*", "dune*")
    files = {p for pat in patterns for p in PROTO_ROOT.rglob(pat) if "__pycache__" not in p.parts}
    assert files
    for f in sorted(files):
        raw = f.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {f}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {f}"
        # UTF-8 bytes are intentional only inside diff/live/ reproducers testing UTF-8 lexing.
        if LIVE_DIR not in f.parents:
            assert all(b < 128 for b in raw), f"non-ASCII byte in {f}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "acsl-typing-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "LABEL " in df_mine
    assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], "RUN layers differ from acsl-typing-verified"
    assert "Parser_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name ParserVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = _rocq_source(BRIDGE_FILE)
    for mod in ("Integers", "Floats", "Ctypes", "Cop"):
        assert re.search(rf"\b{mod}\b", bridge.split("Import ListNotations")[0]), f"bridge does not import {mod}"
    importers = {v for v in V_FILES if re.search(r"From\s+compcert\.", _rocq_source(v))}
    assert importers == COMPCERT_IMPORTERS, f"unexpected CompCert importers: {importers}"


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "ParserApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == len(set(mli_vals)) == 97
    upstream = [op for op in mli_vals if op.endswith("_upstream")]
    assert len(upstream) == 37
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert f'"{op}"' in harness, f"{op} not recorded by the Part E harness"
    extract = _rocq_source("Extract.v")
    assert 'Extraction "parser_core_rocq.ml"' in extract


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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 225
    assert total_lems == rep["lemma_count"] == 53
    assert rep["total_proved_statements"] == 278
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 218
    assert rep["stdlib_reals_only_count"] == 7
    assert rep["stdlib_reals_and_compcert_count"] == 0
    for t in rep["stdlib_reals_only_theorems"]:
        assert t.startswith("ParserCompCertBridge."), t

    assert rep["exported_operations_count"] == 97
    assert rep["verified_operations_count"] == 60
    assert rep["upstream_operations_count"] == 37

    assert rep["extracted_sha256"]["extracted/parser_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/parser_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())
        if v != "Extract.v":
            assert rep["theorems_by_file"][v] == len(_theorems(v)), v

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 29
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    entries = _witness_catalogue()
    stems = {f"{cls}_{stem}": diff for stem, cls, _lines, diff in entries}
    assert set(stems) == set(LIVE_DEFECT_ISSUES)
    for defect in LIVE_DEFECT_ISSUES:
        assert stems[defect] == defect

    thms = set(_theorems("NegativeWitnesses.v"))
    for wid in LIVE_DEFECT_ISSUES:
        stem = wid.split("_", 1)[1]
        assert any(t == f"refute_buggy_{stem}" or t.startswith(f"refute_buggy_{stem}_") for t in thms), wid
        assert any(
            t == f"fixed_{stem}_satisfies_spec" or (t.startswith(f"fixed_{stem}_") and t.endswith("_satisfies_spec"))
            for t in thms
        ), wid

    rep = _rocq_report()
    by_id = {w["id"]: w for w in rep["negative_witnesses"]}
    assert set(by_id) == set(LIVE_DEFECT_ISSUES)
    assert rep["negative_witness_count"] == 11
    for defect in LIVE_DEFECT_ISSUES:
        w = by_id[defect]
        assert w["classification"] == "bug" and w["diff_report_id"] == defect
        assert w["refutations"] and w["fixed_theorems"]
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_only_theorems"])
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])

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
    for fname in ("parser_core_rocq.ml", "parser_core_rocq.mli"):
        assert diff["extracted_sha256"][fname] == _sha256(ROCQ_DIR / "extracted" / fname)
    parts = diff["parts"]
    assert all(parts[p]["passed"] is True for p in "ABCDE")

    oracle_lines = parts["A"]["oracle_lines"]
    assert oracle_lines == 95
    assert sum(parts["A"]["oracle_kinds"].values()) == oracle_lines

    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES)

    c = parts["C"]
    assert c["programs"] == 40
    assert c["model_matches_c"] == c["sanitizers_clean"] == c["live_ran"] == 40
    assert c["live_verdict_equals_upstream_model"] == 40
    assert c["unexplained_soundness_disagreements"] == 0
    assert c["true_assertions"] > 0 and c["false_assertions"] > 0
    assert set(c["explained_disagreements"]) == SEEDED_DEFECTS
    assert all(n > 0 for n in c["explained_disagreements"].values())
    assert c["soundness_disagreements"] == sum(c["explained_disagreements"].values()) == len(c["disagreements"])

    d = parts["D"]
    assert d["failures"] == []
    assert d["total_cases"] == d["live_equals_upstream_total"] == 92
    assert d["defect_cases_total"] > 0
    in_process = d["defects_reproduced_in_process"]
    assert set(in_process) == set(LIVE_DEFECT_ISSUES)
    assert all(n > 0 for n in in_process.values())

    e = parts["E"]
    assert e["failures"] == [] and e["oracle_disagreements"] == 0 and e["oracle_lines"] == oracle_lines
    assert e["mutants_caught"] == e["mutants_total"] == len(e["mutants"]) == 12
    assert all(e["mutants"].values())
    assert e["exported_ops_covered"] == e["exported_ops_total"] == 97 and e["uncovered_ops"] == []
    assert diff["exported_ops_covered"] == diff["exported_ops_total"] == 97
    assert e["sweep_checks"] >= 19000
    for name, st in e["sweeps"].items():
        assert st["checks"] > 0, name
        if not name.endswith("_upstream"):
            assert st["refuted"] == 0, name
        else:
            assert st["refuted"] > 0, name
    assert set(e["witnesses"]) == set(LIVE_DEFECT_ISSUES)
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
            sources = [a for a in cmd if a.endswith((".c", ".i"))]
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
    shutil.copytree(PROTO_ROOT, stage / "parser-verified", ignore=shutil.ignore_patterns("tests", "__pycache__"))
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "parser-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
        (ROCQ_IMAGE, "parser-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"parser-test-{uuid.uuid4().hex[:8]}"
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
