"""Host QA suite for kernel-stdlib-aux-verified (KernelStdlibAux_core, Stage 47)."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_KERNEL_STDLIB_AUX_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "kernel_stdlib_aux_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "kernel_stdlib_aux_core_rocq.mli"

V_FILES = [
    "KsaBase.v",
    "KsaVariadic.v",
    "KsaAnalysisCore.v",
    "KsaAnalysis.v",
    "KsaPrintingCore.v",
    "KsaPrinting.v",
    "KsaLibcCore.v",
    "KsaLibcMath.v",
    "KsaLibcPosix.v",
    "KsaLibcSoundnessV18.v",
    "NegativeWitnesses.v",
    "KsaApi.v",
    "KsaCompCertBridge.v",
    "Extract.v",
]
SHIM_FILES = ("zarith_shim.ml",)
BRIDGE_FILE = "KsaCompCertBridge.v"
COMPCERT_IMPORTERS = {
    "KsaLibcCore.v",
    "NegativeWitnesses.v",
    "KsaApi.v",
    "KsaCompCertBridge.v",
}
FLOCQ_IMPORTERS = {
    "KsaLibcMath.v",
    "KsaCompCertBridge.v",
}
REQUIRED_FILES = [
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/kernel_stdlib_aux_core_rocq.ml",
    "rocq/extracted/kernel_stdlib_aux_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/seeded_programs.py",
    "diff/partc_model.ml",
    "diff/c99_ksa_oracle.c",
    "diff/diff_probe_extracted.ml",
    "diff/diff_probe_upstream.ml",
    "diff/diff_report.json",
    "diff/live/manifest.json",
]
MARKDOWN_FILES = [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC]

LIVE_DEFECT_ISSUES = {
    "KSA_VAR_01": 410,
    "KSA_VAR_02": 411,
    "KSA_VAR_03": 412,
    "KSA_VAR_04": 413,
    "KSA_VAR_05": 414,
    "KSA_VAR_06": 415,
    "KSA_ANA_01": 390,
    "KSA_ANA_02": 391,
    "KSA_ANA_03": 392,
    "KSA_ANA_04": 393,
    "KSA_ANA_05": 394,
    "KSA_ANA_06": 395,
    "KSA_PRINT_01": 400,
    "KSA_PRINT_02": 402,
    "KSA_PRINT_03": 404,
    "KSA_PRINT_04": 406,
    "KSA_PRINT_05": 408,
    "KSA_PRINT_06": 409,
    "KSA_LIBC_CORE_01": 396,
    "KSA_LIBC_CORE_02": 397,
    "KSA_LIBC_CORE_03": 398,
    "KSA_LIBC_CORE_04": 399,
    "KSA_LIBC_CORE_05": 401,
    "KSA_LIBC_CORE_06": 403,
    "KSA_LIBC_CORE_07": 405,
    "KSA_LIBC_CORE_08": 407,
    "KSA_MATH_01": 378,
    "KSA_MATH_02": 379,
    "KSA_MATH_03": 380,
    "KSA_MATH_04": 381,
    "KSA_MATH_05": 382,
    "KSA_FENV_01": 383,
    "KSA_ATOMIC_01": 384,
    "KSA_POSIX_01": 385,
    "KSA_POSIX_02": 386,
    "KSA_POSIX_03": 387,
    "KSA_POSIX_04": 388,
    "KSA_POSIX_05": 389,
}

CITED_THEOREMS = {
    "KsaBase.v": [
        "ksa_err_eqb_iff",
        "bstring_eqb_iff",
        "frame_sound_mono",
        "c_int_in_range_iff",
        "overlapping_contradictory_behaviors_unsound",
    ],
    "KsaVariadic.v": [
        "scanf_arg_dir_covers_c99_writes",
        "static_string_iff_immutable",
        "printf_s_precond_sound",
        "buffer_get_terminates",
        "va_start_find_vpar_after_add_vpar",
        "type_int_lm_preserves_signedness",
        "funptr_compat_type_equal",
    ],
    "KsaAnalysisCore.v": [
        "fixed_destructor_switch_label_move_satisfies_spec",
        "fixed_undef_seq_field_addrof_satisfies_spec",
        "undef_seq_no_conflict_order_independent",
        "fixed_find_offset_bitfield_width_satisfies_spec",
        "fixed_find_offset_struct_padding_satisfies_spec",
        "struct_size_aligned_sound",
    ],
    "KsaAnalysis.v": [
        "fixed_service_graph_fixpoint_satisfies_spec",
        "fixed_exn_flow_dispatch_satisfies_spec",
        "fixed_logic_deps_tapp_and_valid_satisfies_spec",
        "dataflow2_post_fixpoint_sound",
        "dominators_path_containment_sound",
        "filecheck_stmt_sound",
    ],
    "KsaPrintingCore.v": [
        "c_stmt_dangling_else_roundtrip",
        "lterm_print_parse_preserves_type_and_eval",
        "if_goto_elide_preserves_contracts",
    ],
    "KsaPrinting.v": [
        "encode_c_string_roundtrip",
        "ghost_unspec_seq_no_comment_delims",
        "acsl_compound_term_always_parseable",
        "acsl_label_print_parse_roundtrip",
        "attrparam_print_parse_roundtrip",
        "c_expr_print_parse_roundtrip",
    ],
    "KsaLibcCore.v": [
        "c99_uchar_of_int_range",
        "fixed_memset_memchr_satisfies_spec",
        "fixed_stdio_ftell_ungetc_satisfies_spec",
        "fixed_strnlen_nstring_satisfies_spec",
        "fixed_strto_errno_endptr_satisfies_spec",
        "fixed_libc_c_stubs_satisfies_spec",
        "fixed_imaxdiv_renameat_perror_satisfies_spec",
    ],
    "KsaLibcMath.v": [
        "frexp_normalized_mantissa_sound",
        "fmod_contract_verified_sound",
        "sqrt_post_verified_b32_sound",
        "sqrt_post_verified_b64_sound",
        "finite_double_verified_iff_flocq",
        "fetestexcept_verified_masked",
        "be_cas_verified_u32_exact",
    ],
    "KsaLibcPosix.v": [
        "strftime_verified_sound",
        "clock_gettime_verified_sound",
    ],
    "KsaLibcSoundnessV18.v": [
        "fixed_libc_44_strlcat_satisfies_spec",
        "fixed_libc_72_pclose_satisfies_spec",
        "fixed_libc_93_realpath_satisfies_spec",
        "fixed_libc_96_freopen_satisfies_spec",
        "fixed_libc_97_iconv_satisfies_spec",
        "fixed_libc_101_format_length_satisfies_spec",
        "fixed_libc_102_wformat_length_satisfies_spec",
    ],
    "KsaApi.v": [
        "api_var_scanf_arg_dir_spec",
        "api_ana_may_overlap_lval_spec",
        "api_print_c_stmt_spec",
        "api_libc_memset_memchr_spec",
        "api_math_frexp_and_fmod_spec",
        "api_posix_contracts_spec",
        "api_libc_v18_soundness_spec",
    ],
    "KsaCompCertBridge.v": [
        "bridge_c_int_size_compcert_sizeof",
        "bridge_variadic_zd_tu_signedness_int64",
        "bridge_undef_seq_clight_bigstep_assign_frame",
        "bridge_dangling_else_clight_bigstep",
        "bridge_memset_memchr_compcert_store_load",
        "bridge_sqrt_compcert_float_sqrt",
        "bridge_posix_msgrcv_ctime_r_strftime_mem_unchanged_on",
        "bridge_builtin_add_overflow_i64",
    ],
}

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
WITNESS_RE = re.compile(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    re.M,
)
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-dropin-src:local")
ROCQ_IMAGE = os.environ.get("KSA_ROCQ_IMAGE", "kernel-stdlib-aux-rocq:local")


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
        assert all(b < 128 for b in raw), f"non-ASCII byte in {f}"


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "parser-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "LABEL " in df_mine
    assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], "RUN layers differ from parser-verified"
    assert "KernelStdlibAux_core" in df_mine


def test_dune_links_upstream_flocq_and_compcert() -> None:
    dune_text = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name KernelStdlibAuxVerified)" in dune_text
    for lib in ("Stdlib", "Flocq", "compcert"):
        assert lib in dune_text
    bridge = _rocq_source(BRIDGE_FILE)
    header = bridge.split("Import ListNotations")[0]
    for mod in (
        "Integers",
        "Floats",
        "Values",
        "Memdata",
        "Memory",
        "Events",
        "Ctypes",
        "Cop",
        "Clight",
        "ClightBigstep",
    ):
        assert re.search(rf"\b{mod}\b", header), f"bridge does not import {mod}"
    importers = {v for v in V_FILES if re.search(r"From\s+compcert\.", _rocq_source(v))}
    assert importers == COMPCERT_IMPORTERS, f"unexpected CompCert importers: {importers}"
    flocq_importers = {v for v in V_FILES if re.search(r"From\s+Flocq\b", _rocq_source(v))}
    assert flocq_importers == FLOCQ_IMPORTERS, f"unexpected Flocq importers: {flocq_importers}"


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
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "KsaApi.v").read_text(encoding="utf-8"), re.M
    )
    mli_vals = re.findall(r"^val\s+(api_[A-Za-z0-9_']+)\s*:", mli_bytes.decode("utf-8"), re.M)
    assert set(api_defs) == set(mli_vals)
    assert len(mli_vals) == len(set(mli_vals)) == 217
    upstream = [op for op in mli_vals if op.endswith("_upstream")]
    assert len(upstream) == 94
    harness = (DIFF_DIR / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    for op in mli_vals:
        assert f'"{op}"' in harness, f"{op} not recorded by the Part E harness"
    extract = _rocq_source("Extract.v")
    assert 'Extraction "kernel_stdlib_aux_core_rocq.ml"' in extract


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
    assert total_thms == rep["theorem_count"] == rep["assumptions_checked"] == 431
    assert total_lems == rep["lemma_count"] == 105
    assert rep["total_proved_statements"] == 536
    assert rep["unexpected_axioms"] == []
    assert rep["closed_under_global_context_count"] == 405
    assert rep["stdlib_reals_only_count"] == 24
    assert rep["stdlib_reals_and_compcert_count"] == 2
    for t in rep["stdlib_reals_only_theorems"]:
        assert t.startswith(("KsaLibcMath.", "KsaCompCertBridge.")), t
    for t in rep["stdlib_reals_and_compcert_theorems"]:
        assert t.startswith("KsaCompCertBridge."), t

    assert rep["exported_operations_count"] == 217
    assert rep["verified_operations_count"] == 123
    assert rep["upstream_operations_count"] == 94

    assert rep["extracted_sha256"]["extracted/kernel_stdlib_aux_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/kernel_stdlib_aux_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim)
    for v in V_FILES:
        assert rep["rocq_loc_by_file"][v] == len((ROCQ_DIR / v).read_text(encoding="utf-8").splitlines())
        if v != "Extract.v":
            assert rep["theorems_by_file"][v] == len(_theorems(v)), v

    assert rep["compcert_bridge"]["bridge_theorem_count"] == len(_theorems(BRIDGE_FILE)) == 29
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True


def test_negative_witness_catalogue_matches_issues() -> None:
    assert sorted(LIVE_DEFECT_ISSUES.values()) == list(range(378, 416))
    entries = _witness_catalogue()
    assert len(entries) == 38
    diff_to_stem = {diff: (stem, cls) for stem, cls, _lines, diff in entries}
    assert set(diff_to_stem) == set(LIVE_DEFECT_ISSUES)

    thms = set(_theorems("NegativeWitnesses.v"))
    for defect, (stem, cls) in diff_to_stem.items():
        assert cls == "bug", defect
        assert any(t == f"refute_buggy_{stem}" or t.startswith(f"refute_buggy_{stem}_") for t in thms), defect
        assert any(
            t == f"fixed_{stem}_satisfies_spec" or (t.startswith(f"fixed_{stem}_") and t.endswith("_satisfies_spec"))
            for t in thms
        ), defect

    rep = _rocq_report()
    by_diff = {w["diff_report_id"]: w for w in rep["negative_witnesses"]}
    assert set(by_diff) == set(LIVE_DEFECT_ISSUES)
    assert rep["negative_witness_count"] == 38
    for defect in LIVE_DEFECT_ISSUES:
        w = by_diff[defect]
        assert w["classification"] == "bug" and w["diff_report_id"] == defect
        assert w["refutations"] and w["fixed_theorems"]
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_only_theorems"])
    assert not any(t.startswith("NegativeWitnesses.") for t in rep["stdlib_reals_and_compcert_theorems"])

    assert rep["diff_report"]["present"] is True
    assert rep["notes"] == []
    assert set(rep["diff_report"]["confirmed_live_ids"]) == set(LIVE_DEFECT_ISSUES)
    for defect in LIVE_DEFECT_ISSUES:
        assert by_diff[defect]["live_status"] == "confirmed_live", defect


def test_diff_report_five_parts_passed() -> None:
    diff = _diff_report()
    assert diff["status"] == "passed" and diff["parts_passed"] == 5
    assert diff["framac_version"] == "35.0~~dev (Bromine)"
    assert diff["image"] == "framac-dropin-src:local" and diff["network"] == "none"
    assert diff["seed"] == 42
    for fname in ("kernel_stdlib_aux_core_rocq.ml", "kernel_stdlib_aux_core_rocq.mli"):
        assert diff["extracted_sha256"][fname] == _sha256(ROCQ_DIR / "extracted" / fname)
    parts = diff["parts"]
    assert all(parts[p]["passed"] is True for p in "ABCDE")

    oracle_lines = parts["A"]["oracle_lines"]
    assert oracle_lines == 49
    assert sum(parts["A"]["oracle_kinds"].values()) == oracle_lines

    assert parts["B"]["defects"] == len(LIVE_DEFECT_ISSUES) == 38

    c = parts["C"]
    assert c["programs"] == 60
    assert c["model_matches_c"] == c["sanitizers_clean"] == c["live_ran"] == 60
    assert c["live_verdict_equals_upstream_model"] == 60
    assert c["unexplained_soundness_disagreements"] == 0
    assert c["true_assertions"] > 0 and c["false_assertions"] > 0
    assert c["explained_disagreements"] and all(n > 0 for n in c["explained_disagreements"].values())
    assert set(c["explained_disagreements"]).issubset(set(LIVE_DEFECT_ISSUES))
    assert c["soundness_disagreements"] == sum(c["explained_disagreements"].values()) == len(c["disagreements"])

    d = parts["D"]
    assert d["failures"] == []
    assert d["total_cases"] > 0 and d["total_cases"] == d["live_equals_upstream_total"]
    assert d["defect_cases_total"] > 0
    in_process = d["defects_reproduced_in_process"]
    assert in_process and set(in_process).issubset(set(LIVE_DEFECT_ISSUES))
    assert all(n > 0 for n in in_process.values())

    e = parts["E"]
    assert e["failures"] == [] and e["oracle_disagreements"] == 0 and e["oracle_lines"] == oracle_lines
    assert e["mutants_caught"] == e["mutants_total"] == len(e["mutants"]) >= 18
    assert all(e["mutants"].values())
    assert e["exported_ops_covered"] == e["exported_ops_total"] == 217 and e["uncovered_ops"] == []
    assert diff["exported_ops_covered"] == diff["exported_ops_total"] == 217
    assert e["sweep_checks"] >= 5000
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
        assert entry.get("github_issue", entry.get("issue")) == issue
        assert entry["model_witness_ok"] is True
    assert diff["summary"]["github_issues"] == sorted(LIVE_DEFECT_ISSUES.values())
    assert diff["summary"]["live_defects_reproduced"] == len(LIVE_DEFECT_ISSUES) == 38


def test_live_manifest_files_exist() -> None:
    man = _load_json(LIVE_DIR / "manifest.json")
    assert man["total_defects"] == len(LIVE_DEFECT_ISSUES) == 38
    ids = {d["id"] for d in man["defects"]}
    assert ids == set(LIVE_DEFECT_ISSUES)
    for d in man["defects"]:
        assert d["github_issue"] == d["issue"] == LIVE_DEFECT_ISSUES[d["id"]]
        assert (LIVE_DIR / d["bug_file"]).is_file(), d["bug_file"]
        assert (LIVE_DIR / d["ctl_file"]).is_file(), d["ctl_file"]
        assert (LIVE_DIR / d["exec_file"]).is_file(), d["exec_file"]
        if d.get("pre_build_cmxs"):
            assert (LIVE_DIR / d["pre_build_cmxs"]).is_file(), d["pre_build_cmxs"]
        assert d["reproducers"] and d["controls"] and d["exec"], d["id"]
        for run in d["reproducers"] + d["controls"]:
            cmd = run["cmd"]
            assert cmd[0] in ("frama-c", "bash"), cmd
            if cmd[0] == "frama-c":
                sources = [a for a in cmd if a.endswith((".c", ".i"))]
                assert sources and all((LIVE_DIR / run["cwd"] / s).is_file() for s in sources), cmd
        for ex in d["exec"]:
            assert (LIVE_DIR / ex["file"]).is_file()
    stray = [
        p
        for p in LIVE_DIR.rglob("*")
        if p.suffix in (".cache", ".log", ".cmxs", ".cmi", ".cmx", ".o") or p.name == "_exec"
    ]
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
    shutil.copytree(
        PROTO_ROOT,
        stage / "kernel-stdlib-aux-verified",
        ignore=shutil.ignore_patterns("tests", "__pycache__"),
    )
    for image, workdir, script, marker in (
        (FRAMAC_IMAGE, "kernel-stdlib-aux-verified/diff", "run_diff.sh", "[diff] parts passed: 5/5"),
        (ROCQ_IMAGE, "kernel-stdlib-aux-verified/rocq", "verify.sh", "VERIFY PASSED: 6/6 gates."),
    ):
        cid = f"ksa-test-{uuid.uuid4().hex[:8]}"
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
