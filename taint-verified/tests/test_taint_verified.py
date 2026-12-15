"""Host unit tests and offline Docker integration tests for taint-verified/."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_TAINT_VERIFIED.md"

CORE_V_FILES: tuple[str, ...] = (
    "TaintZone.v",
    "TaintTypes.v",
    "TaintState.v",
    "TaintDomain.v",
    "TaintEngineHooks.v",
    "TaintCexp.v",
    "TaintApi.v",
    "TaintCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
    "ExtractDiff.v",
)

# The two extraction files: Extract.v (axiom audit, and the module Frama-C links) and ExtractDiff.v (the
# module the differential harness links). Neither states a theorem.
EXTRACTION_V_FILES: tuple[str, ...] = ("Extract.v", "ExtractDiff.v")

REQUIRED_TAINT_OPS: tuple[str, ...] = (
    # Taint lattice (5)
    "api_taint_leb",
    "api_taint_eqb",
    "api_taint_join",
    "api_taint_meet",
    "api_taint_lat_ops",
    # LmapBitwise taint maps (11)
    "api_tlmb_empty",
    "api_tlmb_top",
    "api_tlmb_bottom",
    "api_tlmb_find",
    "api_tlmb_add_binding",
    "api_tlmb_add_binding_loc",
    "api_tlmb_join",
    "api_tlmb_is_included",
    "api_tlmb_remove_base",
    "api_tlmb_filter_base",
    "api_ts_to_lmb",
    # Zones and statement sets (17)
    "api_z_bottom",
    "api_z_top",
    "api_z_inject",
    "api_z_add",
    "api_z_join",
    "api_z_diff",
    "api_z_narrow",
    "api_z_is_included",
    "api_z_intersects",
    "api_z_of_bases",
    "api_zone_memb",
    "api_ss_empty",
    "api_ss_add",
    "api_ss_union",
    "api_ss_inter",
    "api_ss_included",
    "api_ss_mem",
    # Single-taint state (13)
    "api_ts_empty",
    "api_ts_top",
    "api_ts_join",
    "api_ts_widen",
    "api_ts_narrow",
    "api_ts_is_included",
    "api_ts_intersects",
    "api_ts_is_in_tainted_scope",
    "api_ts_bit_taint",
    "api_ts_write",
    "api_ts_remove_bases",
    "api_ts_filter_memexec",
    "api_ts_reuse_memexec",
    # Multi-taint state (12)
    "api_mt_empty",
    "api_mt_top",
    "api_mt_join",
    "api_mt_widen",
    "api_mt_narrow",
    "api_mt_is_included",
    "api_mt_is_tainted",
    "api_mt_taint_names_by_kind",
    "api_mt_remove_bases",
    "api_mt_relate",
    "api_mt_filter",
    "api_mt_reuse",
    # Transfers (28)
    "api_ts_eval_deps",
    "api_et_kind",
    "api_ts_filter_assumes",
    "api_ts_assume",
    "api_ts_assign_aux",
    "api_ts_assign",
    "api_ts_assign_loc",
    "api_ts_start_call",
    "api_ts_finalize_call",
    "api_ts_rename_bases",
    "api_ts_start_recursive_call",
    "api_ts_finalize_recursive_call",
    "api_mt_assign",
    "api_mt_assume",
    "api_mt_start_call",
    "api_mt_finalize_call",
    "api_mt_start_recursive_call",
    "api_mt_finalize_recursive_call",
    "api_mt_enter_scope",
    "api_mt_leave_scope",
    "api_ts_acsl_taint",
    "api_ts_acsl_untaint",
    "api_mt_acsl_taint",
    "api_mt_acsl_untaint",
    "api_ts_logic_assign",
    "api_mt_logic_assign",
    "api_ts_auto_taint_buf",
    "api_mt_auto_taint_buf",
    # Faithful upstream models (6)
    "api_mt_leave_scope_upstream",
    "api_ts_filter_upstream",
    "api_ts_is_included_upstream",
    "api_ts_start_call_upstream",
    "api_ts_logic_assign_upstream",
    "api_ts_auto_taint_buf_upstream",
    # Eva engine drop-in hooks (#34, #48), TaintEngineHooks.v
    "api_memexec_extend_bases",
    "api_ss_scope_closes_at",
    "api_ts_scope_closes_at",
    "api_mt_scope_closes_at",
    "api_partitions_must_merge",
    "api_ts_merge_partitions",
    "api_ts_partition_merge_assign",
    "api_ts_slevel_postdom_fixed",
    # Stage D HptmapVerified + TaintCexp (40)
    "api_mk_taint_hc_hooks",
    "api_tzone_of_map_hc",
    "api_tz_add_hc",
    "api_tz_join_hc",
    "api_tz_narrow_hc",
    "api_tz_diff_hc",
    "api_tz_is_included_hc",
    "api_tz_intersects_hc",
    "api_tz_to_list",
    "api_ss_elements",
    "api_mt_all_assumes",
    "api_mt_bindings",
    "api_mt_find_ns",
    "api_mt_join_hc",
    "api_mt_widen_hc",
    "api_mt_narrow_hc",
    "api_mt_is_included_hc",
    "api_mt_is_tainted_hc",
    "api_mt_remove_bases_hc",
    "api_mt_filter_hc",
    "api_mt_reuse_hc",
    "api_mt_assign_hc",
    "api_mt_assume_hc",
    "api_mt_start_call_hc",
    "api_mt_finalize_call_hc",
    "api_mt_start_recursive_call_hc",
    "api_mt_finalize_recursive_call_hc",
    "api_mt_enter_scope_hc",
    "api_mt_leave_scope_hc",
    "api_mt_acsl_taint_hc",
    "api_mt_acsl_untaint_hc",
    "api_mt_logic_assign_hc",
    "api_mt_auto_taint_buf_hc",
    "api_mt_assign_interference_hc",
    "api_mt_assume_interference_hc",
    "api_mt_logic_assign_deps_hc",
    "api_join_auto_target",
    "api_mt_apply_auto_taint_hc",
    "api_eval_taint_pred_hc",
    "api_reduce_taint_pred_hc",
    # Frama-C-facing compositions (3): the transfers of the adapter, whose case is an option
    "api_mt_assign_hc_opt",
    "api_mt_assume_hc_opt",
    "api_mt_logic_assign_deps_hc_opt",
)

# The roots of rocq/Extract.v, extracted to taint_core_rocq.ml: the 42 values of the extracted module that a
# Frama-C file names (dropin-integration/eva_plugins/verified_taint/verified_taint.ml with the overlay of
# dropin-integration/engine_patch/verified-taint-overlay.patch, the engine hooks of
# dropin-integration/engine_patch/verified-engine.patch, and the glue probe
# dropin-integration/glue_v10_patch/reproducers/v4_v6_engine/v4_v6_engine_glue_probe.ml, which the assessment of
# the verified fork compiles). insert_itv is IntIntervals.insert_itv (OffsetmapVerified).
# rocq/ExtractDiff.v extracts taint_diff_rocq.ml under the same directives: its 145 roots are
# IntIntervals.insert_itv, the 143 operations of REQUIRED_TAINT_OPS that the differential harness runs and
# api_exported_ops, so every root of Extract.v is one of them.
FRAMA_C_FACING_VALUES: tuple[str, ...] = (
    "insert_itv",
    "api_z_bottom",
    "api_z_top",
    "api_z_inject",
    "api_zone_memb",
    "api_ss_empty",
    "api_ts_empty",
    "api_ts_intersects",
    "api_ts_filter_memexec",
    "api_ts_reuse_memexec",
    "api_mt_empty",
    "api_mt_top",
    "api_mt_relate",
    "api_memexec_extend_bases",
    "api_partitions_must_merge",
    "api_tz_add_hc",
    "api_tz_to_list",
    "api_ss_elements",
    "api_mt_all_assumes",
    "api_mt_bindings",
    "api_mt_join_hc",
    "api_mt_widen_hc",
    "api_mt_narrow_hc",
    "api_mt_is_included_hc",
    "api_mt_filter_hc",
    "api_mt_reuse_hc",
    "api_mt_start_call_hc",
    "api_mt_finalize_call_hc",
    "api_mt_start_recursive_call_hc",
    "api_mt_finalize_recursive_call_hc",
    "api_mt_enter_scope_hc",
    "api_mt_leave_scope_hc",
    "api_mt_acsl_taint_hc",
    "api_mt_assign_interference_hc",
    "api_mt_assume_interference_hc",
    "api_join_auto_target",
    "api_mt_apply_auto_taint_hc",
    "api_eval_taint_pred_hc",
    "api_reduce_taint_pred_hc",
    "api_mt_assign_hc_opt",
    "api_mt_assume_hc_opt",
    "api_mt_logic_assign_deps_hc_opt",
)

EXTRACTED_MODULES: tuple[str, ...] = ("taint_core_rocq", "taint_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

CONFIRMED_DEFECT_ISSUES: tuple[int, ...] = (33, 34, 43, 44, 45, 46, 47, 48)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
DIFF_RUN_TIMEOUT = 300


def _strip_ocaml_comments(src: str) -> str:
    """Remove nested (* ... *) comments from Rocq or OCaml source."""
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


def _load_diff_report() -> dict[str, Any]:
    path = DIFF_DIR / "diff_report.json"
    assert path.is_file(), f"Missing {path}"
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _extract_pre_label_dockerfile(path: Path) -> str:
    lines = path.read_text(encoding="utf-8").splitlines()
    out: list[str] = []
    for line in lines:
        if line.strip().startswith("LABEL "):
            break
        out.append(line)
    return "\n".join(out)


@pytest.mark.unit
def test_required_files_exist() -> None:
    expected = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "_CoqProject",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "zarith_shim.ml",
        *(ROCQ_DIR / "extracted" / name for name in EXTRACTED_FILES),
        DIFF_DIR / "c99_taint_oracle.c",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        PLAN_DOC,
    ]
    for name in CORE_V_FILES:
        expected.append(ROCQ_DIR / name)
    for path in expected:
        assert path.is_file(), f"Missing required file: {path}"
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(CORE_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == sorted(EXTRACTED_FILES), f"Unexpected files in extracted/: {extracted}"


@pytest.mark.unit
def test_no_solver_cache_files() -> None:
    bad: list[Path] = []
    for ext in ("*.lia.cache", "*.nia.cache", "*.nra.cache"):
        bad.extend(PROTO_ROOT.rglob(ext))
    assert bad == [], f"Solver cache files found: {bad}"


@pytest.mark.unit
def test_lf_line_endings_and_no_emojis() -> None:
    exts = {".v", ".ml", ".mli", ".sh", ".c", ".py", ".md"}
    files: list[Path] = [PROTO_ROOT / "docker" / "Dockerfile.rocq", PLAN_DOC]
    for path in PROTO_ROOT.rglob("*"):
        if path.is_file() and path.suffix in exts:
            files.append(path)
    for path in files:
        raw = path.read_bytes()
        assert b"\r" not in raw, f"CRLF detected in {path}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {path}"


@pytest.mark.unit
def test_markdown_relative_links() -> None:
    for doc in MARKDOWN_DOCS:
        text = doc.read_text(encoding="utf-8")
        for match in MD_LINK_RE.finditer(text):
            target = match.group(1).strip()
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in {doc}"
            rel_path = target.split("#", 1)[0]
            resolved = (doc.parent / rel_path).resolve()
            assert resolved.exists(), f"Broken relative link '{target}' in {doc} -> {resolved}"


@pytest.mark.unit
def test_dockerfile_and_shim_parity() -> None:
    taint_df = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    model_df = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert _extract_pre_label_dockerfile(taint_df) == _extract_pre_label_dockerfile(model_df)

    taint_shim = ROCQ_DIR / "zarith_shim.ml"
    fval_shim = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert _sha256(taint_shim) == _sha256(fval_shim)


@pytest.mark.unit
def test_rocq_source_hygiene_and_compcert_imports() -> None:
    forbidden = re.compile(r"\b(Admitted|Axiom|Parameter|Conjecture|Variable|Hypothesis|Context|Abort)\b")
    for v_path in sorted(ROCQ_DIR.glob("*.v")):
        stripped = _strip_ocaml_comments(v_path.read_text(encoding="utf-8"))
        m = forbidden.search(stripped)
        assert m is None, f"Forbidden keyword '{m.group(0)}' in {v_path.name}"

    bridge_src = (ROCQ_DIR / "TaintCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert." in bridge_src, "TaintCompCertBridge.v must import upstream compcert directly"
    assert "ClightBigstep" in bridge_src, "TaintCompCertBridge.v must bridge ClightBigstep"


@pytest.mark.unit
@pytest.mark.parametrize("module", EXTRACTED_MODULES)
def test_extraction_hygiene(module: str) -> None:
    ml_path = ROCQ_DIR / "extracted" / f"{module}.ml"
    mli_path = ROCQ_DIR / "extracted" / f"{module}.mli"
    ml_stripped = _strip_ocaml_comments(ml_path.read_text(encoding="utf-8"))
    mli_stripped = _strip_ocaml_comments(mli_path.read_text(encoding="utf-8"))

    assert "Obj.magic" not in ml_stripped
    assert "Obj.magic" not in mli_stripped
    assert "assert false" not in ml_stripped
    assert "==" not in ml_stripped
    assert "ref " not in ml_stripped
    assert ":=" not in ml_stripped
    assert "mutable " not in ml_stripped


@pytest.mark.unit
def test_diff_module_exports_every_api_operation() -> None:
    """taint_diff_rocq, which the differential harness links, declares every operation of TaintApi.v."""
    mli_text = (ROCQ_DIR / "extracted" / "taint_diff_rocq.mli").read_text(encoding="utf-8")
    exported = set(re.findall(r"^val (api_[A-Za-z0-9_]+)\b", mli_text, flags=re.MULTILINE))
    assert "api_exported_ops" in exported
    exported.discard("api_exported_ops")
    expected = set(REQUIRED_TAINT_OPS)
    assert exported == expected, f"Mismatch: missing={expected - exported}, extra={exported - expected}"


def _rocq_source(name: str) -> str:
    return _strip_ocaml_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _extraction_roots(name: str) -> list[str]:
    """The roots of the Extraction command that ends a .v file (qualified names included)."""
    text = _rocq_source(name)
    commands = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    assert len(commands) == 1, f"{name}: exactly one Extraction command expected"
    body = text[text.index(commands[0]) + len(commands[0]) :].strip()
    assert body.endswith("."), f"{name}: the Extraction command must end the file"
    return body[:-1].split()


def _extraction_directives(name: str) -> list[str]:
    sentences = [" ".join(x.split()) for x in re.split(r"\.\s*\n", _rocq_source(name))]
    return [x for x in sentences if x.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v")
    diff = _extraction_roots("ExtractDiff.v")
    assert len(core) == len(set(core)) == len(FRAMA_C_FACING_VALUES) == 42
    assert len(diff) == len(set(diff)) == len(REQUIRED_TAINT_OPS) + 2 == 145
    # insert_itv is IntIntervals.insert_itv; every other Frama-C-facing value is a TaintApi operation that the
    # harness module extracts too.
    assert [name for name in FRAMA_C_FACING_VALUES if not name.startswith("api_")] == ["insert_itv"]
    assert core == [
        "IntIntervals.insert_itv" if name == "insert_itv" else f"TaintApi.{name}" for name in FRAMA_C_FACING_VALUES
    ]
    assert diff == [
        "IntIntervals.insert_itv",
        *(f"TaintApi.{op}" for op in REQUIRED_TAINT_OPS),
        "TaintApi.api_exported_ops",
    ]
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too).
    assert set(core) <= set(diff)

    # The core interface declares every Frama-C-facing value, and api_exported_ops is not extracted there.
    core_mli = (ROCQ_DIR / "extracted" / "taint_core_rocq.mli").read_text(encoding="utf-8")
    declared = set(re.findall(r"^val ([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
    assert not set(FRAMA_C_FACING_VALUES) - declared, sorted(set(FRAMA_C_FACING_VALUES) - declared)
    assert "api_exported_ops" not in declared

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too), and the
    # axiom audit is in Extract.v only.
    assert _extraction_directives("Extract.v") and _extraction_directives("Extract.v") == _extraction_directives(
        "ExtractDiff.v"
    )
    for name in EXTRACTION_V_FILES:
        assert not re.search(r"^\s*(Theorem|Lemma)\s", _rocq_source(name), re.M), f"{name} must not state theorems"
    assert "Print Assumptions" not in _rocq_source("ExtractDiff.v"), "the axiom audit belongs to Extract.v"


OPERATION_CHECK_KINDS = (
    "property",
    "reference",
    "twin",
    "lattice_law",
    "non_interference",
    "defect_contrast",
)


def _probe_definition(src: str, name: str) -> str:
    """The text of a top-level definition of the probe, up to the next one."""
    start = src.index(f"\nlet {name} ")
    end = src.find("\nlet ", start + 1)
    return src[start : end if end != -1 else len(src)]


def _probe_called_ops() -> set[str]:
    src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    return set(re.findall(r'mark "(api_[A-Za-z0-9_]+)"', _probe_definition(src, "exercise_all_86_ops")))


@pytest.mark.unit
def test_diff_probe_suite_lists_follow_the_code() -> None:
    """An operation a suite list names is used in the function of that suite."""
    src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert len(_probe_called_ops()) == 86
    suites = {
        "lattice_law_ops": "run_taint_core_lattice_and_ni",
        "non_interference_ops": "run_taint_core_lattice_and_ni",
        "defect_contrast_ops": "run_part_e_bug_contrasts",
    }
    for list_name, function in suites.items():
        listed = re.findall(r'"(api_[A-Za-z0-9_]+)"', _probe_definition(src, list_name))
        assert listed, list_name
        body = _probe_definition(src, function)
        for op in listed:
            # z_var and z_byte build their zone with api_z_inject
            used = f"T.{op}" in body or (op == "api_z_inject" and "z_var" in body)
            assert used, f"{op} is in {list_name} but {function} does not use it"
        assert set(listed) <= set(REQUIRED_TAINT_OPS)
    kinds = re.findall(r'"([a-z_]+)"', _probe_definition(src, "op_check_kinds"))
    assert tuple(kinds) == OPERATION_CHECK_KINDS


OP_CHECK_MUTANTS = DIFF_DIR / "op_check_mutants.py"


@pytest.mark.unit
def test_op_check_mutants_apply_to_the_committed_core(tmp_path: Path) -> None:
    """Every mutant can be written: its text is in the committed extraction, and each operation of a suite
    list has a wrong result defined for its result type.  Running them needs OCaml (the test below)."""
    res = subprocess.run(
        [sys.executable, str(OP_CHECK_MUTANTS), "generate", str(tmp_path / "out")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stdout + res.stderr
    names = (tmp_path / "out" / "mutants.txt").read_text(encoding="utf-8").split()
    assert len(names) == len(set(names))
    src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    listed = {
        op
        for suite in ("lattice_law_ops", "non_interference_ops", "defect_contrast_ops")
        for op in re.findall(r'"(api_[A-Za-z0-9_]+)"', _probe_definition(src, suite))
    }
    assert {name.split("__")[1] for name in names if name.startswith("result__")} == listed


@pytest.mark.unit
def test_c99_oracle_structure() -> None:
    src = (DIFF_DIR / "c99_taint_oracle.c").read_text(encoding="utf-8")
    assert "/* HELPERS-BEGIN */" in src
    assert "/* HELPERS-END */" in src
    begins = re.findall(r"/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) \*/", src)
    ends = re.findall(r"/\* PROG-END id=(\d+) \*/", src)
    assert len(begins) == 60
    assert len(ends) == 60
    assert [int(x[0]) for x in begins] == list(range(1, 61))
    assert [int(x) for x in ends] == list(range(1, 61))


@pytest.mark.unit
def test_diff_report_parts_a_through_e() -> None:
    rep = _load_diff_report()
    assert rep["schema_version"] == 1
    assert rep["status"] == "passed"
    assert rep["passed"] is True
    assert rep["api_exported_ops"] == len(REQUIRED_TAINT_OPS)
    assert rep["ops_tested"] == len(REQUIRED_TAINT_OPS)
    assert rep["api_ops_missing"] == []
    assert rep["api_ops_unexpected"] == []

    # Per operation: an operation is asserted, or it is one of those the probe only calls.
    checks = rep["part_e_operation_checks"]
    assert checks["failures"] == 0
    assert checks["failure_samples"] == []
    assert checks["twin_control_cases_differing"] > 0
    assert checks["compared_with_stock_frama_c"] == []
    rows = {row["op"]: row["checks"] for row in checks["operations"]}
    assert set(rows) == set(REQUIRED_TAINT_OPS)
    called_only = set(checks["called_only"])
    assert called_only == {op for op, kinds in rows.items() if not kinds}
    assert called_only <= _probe_called_ops()
    assert checks["asserted"] == len(rows) - len(called_only) == rep["ops_asserted"]
    for op, kinds in rows.items():
        for kind, counts in kinds.items():
            assert kind in OPERATION_CHECK_KINDS, (op, kind)
            assert counts["evaluated"] > 0 and counts["failed"] == 0, (op, kind)

    # Part A
    part_a = rep["part_a_oracle"]
    assert part_a["programs"] == 60
    assert part_a["paired_verdicts"] == 132
    assert part_a["concretely_tainted"] >= 70
    assert part_a["four_way_identical"] is True
    assert part_a["asan_ubsan_clean"] is True

    # Part B
    part_b = rep["part_b_oracle"]
    assert len(part_b) == 3
    for entry in part_b:
        assert entry["checks"] == 132
        assert entry["unexplained_misses"] == 0

    # Part C
    part_c = rep["part_c_snippets"]
    assert part_c["snippet_count"] == 80
    assert part_c["four_way_identical"] is True
    assert part_c["asan_ubsan_clean"] is True
    assert len(part_c["runs"]) == 3
    for entry in part_c["runs"]:
        assert entry["checks"] == 160
        assert entry["soundness_misses"] == 0

    # Part D
    part_d = rep["part_d_live_defects"]
    assert part_d["confirmed_count"] == len(CONFIRMED_DEFECT_ISSUES)
    assert part_d["all_reproduced_live"] is True
    assert part_d["direct_eva_checks"] >= 10
    assert part_d["direct_eva_failures"] == 0
    found_issues = tuple(d["github_issue"] for d in part_d["defects"])
    assert found_issues == CONFIRMED_DEFECT_ISSUES
    for defect in part_d["defects"]:
        assert defect["reproduced_live"] is True
        assert defect["control_ok"] is True

    # Part E
    part_e = rep["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    assert part_e["lattice_law_checks"] >= 2000
    assert part_e["lattice_law_failures"] == 0
    assert part_e["concrete_ni_checks"] >= 4000
    assert part_e["concrete_ni_failures"] == 0
    assert part_e["all_bugs_contrasted_and_fixed"] is True
    assert len(part_e["bug_contrasts"]) == 7
    for contrast in part_e["bug_contrasts"]:
        assert contrast["upstream_model_reproduces"] is True
        assert contrast["verified_core_fixes"] is True


@pytest.mark.unit
def test_rocq_report_passes_six_gates() -> None:
    report_path = ROCQ_DIR / "rocq_report.json"
    assert report_path.is_file(), f"Missing {report_path}"
    rep: dict[str, Any] = json.loads(report_path.read_text(encoding="utf-8"))
    assert rep["track"] == "B"
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["zero_axioms_core"] is True
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["unexpected_axioms"] == []
    assert rep["assumptions_checked"] == rep["theorem_count"]
    assert rep["theorem_count"] >= 150
    assert rep["total_proved_statements"] == rep["theorem_count"] + rep["lemma_count"]
    assert len(rep["negative_witnesses"]) == len(CONFIRMED_DEFECT_ISSUES)
    assert all(status == "refuted" for status in rep["negative_witnesses"].values())
    assert rep["compcert_bridge"]["zero_custom_axioms"] is True
    assert rep["compcert_bridge"]["bridge_theorem_count"] >= 25
    # The roots of ExtractDiff.v: the 143 operations, api_exported_ops and IntIntervals.insert_itv.
    assert rep["exported_operations_count"] == len(REQUIRED_TAINT_OPS) + 2 == 145
    assert rep["diff_harness_operations"] == len(REQUIRED_TAINT_OPS) + 2 == 145
    assert rep["frama_c_facing_operations"] == len(FRAMA_C_FACING_VALUES) == 42
    assert rep["extraction_directives_identical"] is True
    assert rep["extraction_directive_count"] == len(_extraction_directives("Extract.v")) > 0
    blocks = rep["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert sorted(rep["extracted_files"]) == sorted(
        [*(f"extracted/{name}" for name in EXTRACTED_FILES), "zarith_shim.ml"]
    )
    for rel in (*(f"extracted/{name}" for name in EXTRACTED_FILES), "zarith_shim.ml"):
        loc = len((ROCQ_DIR / rel).read_text(encoding="utf-8").splitlines())
        assert rep["ocaml_loc"][rel] == loc, f"OCaml LoC drift in {rel}"
    assert rep["theorems_by_file"]["TaintEngineHooks.v"] == ENGINE_HOOK_THEOREMS


ENGINE_HOOK_THEOREMS = 18


@pytest.mark.unit
def test_engine_hooks_exported_with_soundness_theorems() -> None:
    """#34 and #48 engine decisions: exported, extracted, and audited."""
    hooks = (ROCQ_DIR / "TaintEngineHooks.v").read_text(encoding="utf-8")
    api = (ROCQ_DIR / "TaintApi.v").read_text(encoding="utf-8")
    extract = (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8")
    theorems = re.findall(r"^Theorem\s+([A-Za-z0-9_']+)", hooks, flags=re.MULTILINE)
    assert len(theorems) == ENGINE_HOOK_THEOREMS
    for thm in theorems:
        assert f"Print Assumptions TaintEngineHooks.{thm}." in extract
    for thm in (
        "api_mt_reuse_extended_sound",
        "api_memexec_extend_bases_spec",
        "api_ts_filter_memexec_extended_key_agree",
        "api_ts_reuse_extended_key_preserves_partial_taint",
        "api_mt_reuse_extended_key_sound",
        "api_memexec_unextended_key_partial_array_unsound",
        "api_partitions_must_merge_conservative_true",
        "api_partitions_must_merge_if_scope_closed",
        "api_ts_partition_merge_assign_sound",
    ):
        assert re.search(rf"^Theorem {thm} ", api, flags=re.MULTILINE)
        assert f"Print Assumptions TaintApi.{thm}." in extract
    assert "Definition api_exported_ops : Z := 143." in api
    assert "Admitted" not in hooks


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker diff suite")
def test_offline_docker_diff_suite(tmp_path: Path) -> None:
    script = (
        "set -euo pipefail; rm -rf /tmp/work; mkdir -p /tmp/work/taint-verified; "
        "cp -r /tmp/src/* /tmp/work/taint-verified/; "
        "chmod +x /tmp/work/taint-verified/diff/run_diff.sh; "
        "cd /tmp/work/taint-verified; bash diff/run_diff.sh"
    )
    cid = subprocess.check_output(
        ["docker", "create", "--network=none", FRAMAC_IMAGE, script],
        text=True,
    ).strip()
    try:
        subprocess.run(["docker", "cp", str(PROTO_ROOT), f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], timeout=DIFF_RUN_TIMEOUT, check=False)
        assert res.returncode == 0
        out_json = tmp_path / "diff_report.json"
        subprocess.run(
            ["docker", "cp", f"{cid}:/tmp/work/taint-verified/diff/diff_report.json", str(out_json)],
            check=True,
        )
        rep = json.loads(out_json.read_text(encoding="utf-8"))
        assert rep["passed"] is True
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


MUTANT_RUN_TIMEOUT = 1800


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run the offline mutant run")
def test_offline_docker_op_check_mutants(tmp_path: Path) -> None:
    """What the probe says each operation's result reaches is tested on changed copies of the extraction: an
    assertion of the operation fails for each body mutant, and each suite fails for a wrong result of each
    operation its list names."""
    out = tmp_path / "in"
    subprocess.run([sys.executable, str(OP_CHECK_MUTANTS), "generate", str(out)], check=True)
    cid = subprocess.check_output(
        [
            "docker",
            "create",
            "--network=none",
            FRAMAC_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/in /tmp/work && bash /tmp/work/run.sh",
        ],
        text=True,
    ).strip()
    try:
        subprocess.run(["docker", "cp", str(out), f"{cid}:/tmp/in"], check=True)
        res = subprocess.run(
            ["docker", "start", "-a", cid],
            timeout=MUTANT_RUN_TIMEOUT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        assert res.returncode == 0, res.stderr[-2000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    log = tmp_path / "mutants.log"
    log.write_text(res.stdout, encoding="utf-8")
    verdict = subprocess.run(
        [sys.executable, str(OP_CHECK_MUTANTS), "check", str(log)], capture_output=True, text=True, check=False
    )
    assert verdict.returncode == 0, verdict.stdout
