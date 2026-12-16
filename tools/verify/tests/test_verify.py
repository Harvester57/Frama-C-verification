"""Fast host unit tests for tools/verify/ and all 50 stage.toml configurations."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
_TOOLS_DIR = Path(__file__).resolve().parents[2]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from verify.assumptions import parse_print_assumptions_blocks, run_assumptions  # noqa: E402
from verify.audit_configs import STANDALONE_SCRIPTS, audit_all  # noqa: E402
from verify.check_equivalence import compare_extracted_dirs, compare_reports  # noqa: E402
from verify.config import StageConfig, load_config  # noqa: E402
from verify.coq_parse import (  # noqa: E402
    alpha_equivalent,
    extract_extraction_directives,
    extract_extraction_roots,
    extract_lemmas,
    extract_print_assumptions,
    extract_theorems,
    ocaml_globals_of,
    split_ocaml_blocks,
    strip_coq_comments,
)
from verify.extraction import run_extraction  # noqa: E402
from verify.hygiene import GateError, run_hygiene  # noqa: E402
from verify.run_verify import run_stage  # noqa: E402

# ---------------------------------------------------------------------------
# Comment stripping and Rocq/OCaml parsing
# ---------------------------------------------------------------------------


def test_strip_coq_comments_nested_and_string_literals() -> None:
    src = (
        "(* outer (* nested *) comment *)\n"
        'Extract Inductive prod => "(*)" [ "(,)" ].\n'
        'Definition quote_str := "a ""(*"" b".\n'
        "Theorem ok : True.\n"
        "(* Admitted. *)\n"
        "Proof. exact I. Qed.\n"
    )
    stripped = strip_coq_comments(src)
    assert 'Extract Inductive prod => "(*)" [ "(,)" ].' in stripped
    assert 'Definition quote_str := "a ""(*"" b".' in stripped
    assert "Theorem ok : True." in stripped
    assert "Admitted" not in stripped
    assert len(stripped.splitlines()) == len(src.splitlines())


def test_extract_declarations_and_directives() -> None:
    src = (
        "Theorem t1 : True. Proof. exact I. Qed.\n"
        "Corollary c1 : True. Proof. exact I. Qed.\n"
        "Lemma l1 : True. Proof. exact I. Qed.\n"
    )
    assert extract_theorems(src, include_corollary=False) == ["t1"]
    assert extract_theorems(src, include_corollary=True) == ["t1", "c1"]
    assert extract_lemmas(src) == ["l1"]

    ext = (
        "Print Assumptions M.t1.\n"
        "Print Assumptions M.c1.\n"
        "Extraction Language OCaml.\n"
        "Set Extraction AccessOpaque.\n"
        'Extract Inductive prod => "(*)" [ "(,)" ].\n'
        'Extraction "foo_core_rocq.ml"\n'
        "  FooApi.api_a\n"
        "  FooApi.api_b.\n"
    )
    dirs, total = extract_print_assumptions(ext)
    assert dirs == ["M.t1", "M.c1"]
    assert total == 2
    assert len(extract_extraction_directives(ext, include_all_extraction=True)) == 3
    assert len(extract_extraction_directives(ext, include_all_extraction=False)) == 2
    assert extract_extraction_roots(ext) == ["FooApi.api_a", "FooApi.api_b"]


def test_split_ocaml_blocks_and_alpha_equivalent() -> None:
    core = "module Pos =\nstruct\n  let succ x = x\nend\n\nlet f a = a\n"
    diff = "module Pos =\nstruct\n  let succ x = x\n\n  let pred y = y\nend\n\nlet f b = b\n"
    core_blocks = split_ocaml_blocks(core, split_module_headers=True)
    diff_blocks = split_ocaml_blocks(diff, split_module_headers=True)
    assert "module Pos =" in core_blocks
    assert "  let succ x = x" in diff_blocks
    assert alpha_equivalent("let f a = a", "let f b = b", ocaml_globals_of(core), ocaml_globals_of(diff))
    assert not alpha_equivalent("let f a = a", "let g b = b", ocaml_globals_of(core), ocaml_globals_of(diff))


# ---------------------------------------------------------------------------
# Gate 1: Source hygiene
# ---------------------------------------------------------------------------


def _write_minimal_stage(tmp_path: Path, *, allow_section_scoped: bool = False, write_failure: bool = True) -> Path:
    rocq = tmp_path / "rocq"
    rocq.mkdir(parents=True)
    (rocq / "Core.v").write_text("Theorem ok : True.\nProof. exact I. Qed.\n", encoding="utf-8", newline="\n")
    (rocq / "Extract.v").write_text(
        'Print Assumptions Core.ok.\nExtraction "core_rocq.ml" Core.ok.\n', encoding="utf-8", newline="\n"
    )
    (rocq / "zarith_shim.ml").write_text("type z = Z.t\nlet z_zero = Z.zero\n", encoding="utf-8", newline="\n")
    cfg_toml = (
        "[stage]\n"
        'name = "mini"\n'
        'rocq_files = ["Core.v", "Extract.v"]\n'
        f"write_failure_report = {'true' if write_failure else 'false'}\n\n"
        "[hygiene]\n"
        f"allow_section_scoped = {'true' if allow_section_scoped else 'false'}\n"
        "max_lines = 50\n"
        'shims = ["zarith_shim.ml"]\n'
        'shim_ref_dir = ""\n'
        "check_scripts = []\n\n"
        "[extraction]\n"
        'core_module = "core_rocq"\n'
    )
    toml_path = rocq / "stage.toml"
    toml_path.write_text(cfg_toml, encoding="utf-8", newline="\n")
    return toml_path


def test_hygiene_passes_clean_stage(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path)
    cfg = load_config(toml_path)
    res = run_hygiene(cfg, toml_path.parent)
    assert res.admitted_count == 0
    assert res.files_checked == 2
    assert len(res.zarith_shim_sha256) == 64


def test_hygiene_rejects_admitted_and_top_level_variable(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path, allow_section_scoped=True)
    rocq = toml_path.parent
    (rocq / "Core.v").write_text("Theorem bad : False.\nAdmitted.\n", encoding="utf-8", newline="\n")
    with pytest.raises(GateError, match="Admitted"):
        run_hygiene(load_config(toml_path), rocq)

    (rocq / "Core.v").write_text("Variable v : nat.\nTheorem ok : True. Proof. exact I. Qed.\n", encoding="utf-8")
    with pytest.raises(GateError, match="top-level Variable"):
        run_hygiene(load_config(toml_path), rocq)

    # Inside a balanced Section, Variable is permitted and counted.
    (rocq / "Core.v").write_text(
        "Section S.\nVariable v : nat.\nTheorem ok : True. Proof. exact I. Qed.\nEnd S.\n",
        encoding="utf-8",
        newline="\n",
    )
    res = run_hygiene(load_config(toml_path), rocq)
    assert res.section_scoped_declarations == 1


def test_hygiene_rejects_caches_impure_shim_and_crlf(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path)
    rocq = toml_path.parent
    (rocq / "Core.v.lia.cache").write_text("x\n", encoding="utf-8")
    with pytest.raises(GateError, match="solver cache"):
        run_hygiene(load_config(toml_path), rocq)
    (rocq / "Core.v.lia.cache").unlink()

    (rocq / "zarith_shim.ml").write_text("let bad x = Obj.magic x\n", encoding="utf-8", newline="\n")
    with pytest.raises(GateError, match="Obj.magic"):
        run_hygiene(load_config(toml_path), rocq)
    (rocq / "zarith_shim.ml").write_text("let ok = Z.zero\n", encoding="utf-8", newline="\n")

    (rocq / "Core.v").write_bytes(b"Theorem ok : True.\r\nProof. exact I. Qed.\r\n")
    with pytest.raises(GateError, match="CR line ending"):
        run_hygiene(load_config(toml_path), rocq)


# ---------------------------------------------------------------------------
# Gate 3: Assumptions parsing and classification
# ---------------------------------------------------------------------------


def test_assumptions_three_class_and_violation(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path)
    rocq = toml_path.parent
    (rocq / "Bridge.v").write_text("Theorem b : True.\nProof. exact I. Qed.\n", encoding="utf-8", newline="\n")
    (rocq / "Extract.v").write_text(
        "Print Assumptions Core.ok.\nPrint Assumptions Bridge.b.\n", encoding="utf-8", newline="\n"
    )
    toml_path.write_text(
        '[stage]\nname = "mini"\nrocq_files = ["Core.v", "Bridge.v", "Extract.v"]\n\n'
        '[assumptions]\ncore_exempt_modules = ["Bridge"]\n\n'
        '[assumptions.file_max_class]\nCore = "closed"\nBridge = "reals_compcert"\n',
        encoding="utf-8",
        newline="\n",
    )
    cfg = load_config(toml_path)
    good_log = (
        "Closed under the global context\n"
        "Axioms:\n"
        "Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        "Events.external_functions_sem : Prop\n"
    )
    res = run_assumptions(cfg, rocq, good_log)
    assert res.closed_theorems == ["Core.ok"]
    assert res.reals_compcert_theorems == ["Bridge.b"]
    assert res.zero_compcert_parameters_core is True

    # Unexpected custom axiom must fail.
    bad_log = "Axioms:\nMyCustom.bogus_axiom : False\nClosed under the global context\n"
    with pytest.raises(GateError, match="Unexpected axioms"):
        run_assumptions(cfg, rocq, bad_log)

    # Exceeding file_max_class must fail.
    viol_log = "Axioms:\nClassical_Prop.classic : Prop\nClosed under the global context\n"
    with pytest.raises(GateError, match="above the class allowed"):
        run_assumptions(cfg, rocq, viol_log)

    assert parse_print_assumptions_blocks(good_log.splitlines()) == [
        [],
        ["Classical_Prop.classic", "Events.external_functions_sem"],
    ]


# ---------------------------------------------------------------------------
# Gate 4: Extraction hygiene
# ---------------------------------------------------------------------------


def test_extraction_hygiene_and_staleness(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path)
    rocq = toml_path.parent
    (rocq / "extracted").mkdir()
    (rocq / "extracted" / "core_rocq.ml").write_text("let f x = x\n", encoding="utf-8", newline="\n")
    (rocq / "extracted" / "core_rocq.mli").write_text("val f : 'a -> 'a\n", encoding="utf-8", newline="\n")

    build_dir = tmp_path / "build"
    (build_dir / "default").mkdir(parents=True)
    (build_dir / "default" / "core_rocq.ml").write_text("let f x = x\n", encoding="utf-8", newline="\n")
    (build_dir / "default" / "core_rocq.mli").write_text("val f : 'a -> 'a\n", encoding="utf-8", newline="\n")

    cfg = load_config(toml_path)
    res = run_extraction(cfg, rocq, build_dir)
    assert "extracted/core_rocq.ml" in res.extracted_sha256

    # Stale extraction must fail when compare_committed=true.
    (build_dir / "default" / "core_rocq.ml").write_text("let f x = x + 1\n", encoding="utf-8", newline="\n")
    with pytest.raises(GateError, match="differs from the committed"):
        run_extraction(cfg, rocq, build_dir)

    # Forbidden assert false in extracted .ml must fail.
    bad = "let f _ = assert false\n"
    (rocq / "extracted" / "core_rocq.ml").write_text(bad, encoding="utf-8", newline="\n")
    (build_dir / "default" / "core_rocq.ml").write_text(bad, encoding="utf-8", newline="\n")
    with pytest.raises(GateError, match="assert false"):
        run_extraction(cfg, rocq, build_dir)


# ---------------------------------------------------------------------------
# Failure-mode rocq_report.json reporting
# ---------------------------------------------------------------------------


def test_run_stage_writes_failure_report_on_gate_error(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path, write_failure=True)
    rocq = toml_path.parent
    (rocq / "Core.v").write_text("Theorem bad : False.\nAdmitted.\n", encoding="utf-8", newline="\n")

    rc = run_stage(toml_path, quiet=True)
    assert rc == 1
    rep = json.loads((rocq / "rocq_report.json").read_text(encoding="utf-8"))
    assert rep == {
        "track": "B",
        "tool": "rocq",
        "status": "failed",
        "failed_gate": 1,
        "failed_gate_name": "source_hygiene",
    }


def test_run_stage_skips_failure_report_when_disabled(tmp_path: Path) -> None:
    toml_path = _write_minimal_stage(tmp_path, write_failure=False)
    rocq = toml_path.parent
    (rocq / "Core.v").write_text("Theorem bad : False.\nAdmitted.\n", encoding="utf-8", newline="\n")

    rc = run_stage(toml_path, quiet=True)
    assert rc == 1
    assert not (rocq / "rocq_report.json").exists()


# ---------------------------------------------------------------------------
# Equivalence helper tests
# ---------------------------------------------------------------------------


def test_compare_reports_and_extracted_dirs(tmp_path: Path) -> None:
    a = {"track": "B", "build_time_seconds": 12.3, "theorem_count": 10}
    b = {"track": "B", "build_time_seconds": 14.8, "theorem_count": 10}
    assert compare_reports(a, b) == []

    c = {"track": "B", "build_time_seconds": 14.8, "theorem_count": 11}
    assert len(compare_reports(a, c)) == 1

    d_order = {"theorem_count": 10, "track": "B", "build_time_seconds": 14.8}
    assert compare_reports(a, d_order)

    d1, d2 = tmp_path / "d1", tmp_path / "d2"
    d1.mkdir()
    d2.mkdir()
    (d1 / "x.ml").write_bytes(b"let x = 1\n")
    (d2 / "x.ml").write_bytes(b"let x = 1\n")
    assert compare_extracted_dirs(d1, d2) == []
    (d2 / "x.ml").write_bytes(b"let x = 2\n")
    assert len(compare_extracted_dirs(d1, d2)) == 1


# ---------------------------------------------------------------------------
# Full-repo stage.toml completeness and audit across all 50 stages
# ---------------------------------------------------------------------------


def test_all_50_stage_tomls_pass_audit() -> None:
    covered, errors = audit_all(REPO_ROOT)
    assert errors == [], "\n".join(errors)
    assert len(covered) == 50
    assert len(STANDALONE_SCRIPTS) == 5
    for stage in covered:
        cfg = load_config(REPO_ROOT / stage / "rocq" / "stage.toml")
        assert isinstance(cfg, StageConfig)
        assert cfg.stage == stage


def test_all_50_stage_tomls_pass_gate1_hygiene() -> None:
    covered, _ = audit_all(REPO_ROOT)
    for stage in covered:
        rocq_dir = REPO_ROOT / stage / "rocq"
        cfg = load_config(rocq_dir / "stage.toml")
        res = run_hygiene(cfg, rocq_dir)
        assert res.admitted_count == 0, f"{stage}: non-zero admitted_count"
