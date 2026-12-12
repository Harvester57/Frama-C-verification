"""Host unit tests and Docker integration tests for rich-engine-verified/."""

from __future__ import annotations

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_RICH_ENGINE_VERIFIED.md"

RICH_V_FILES: tuple[str, ...] = (
    "RichMemTypes.v",
    "RichOffsetmap.v",
    "RichModel.v",
    "OctProduct.v",
    "RichEval.v",
    "RichTransfer.v",
    "RichEngineApi.v",
    "RichClightBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "octagons-verified",
    "model-verified",
    "engine-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "OctagonsVerified",
    "ModelVerified",
    "EngineVerified",
)

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

# The RICH_ENGINE_CORE interface counted by rich_exported_ops (the constant itself excluded).
REQUIRED_RICH_OPS: tuple[str, ...] = (
    "rich_analyze",
    "rich_main",
    "rich_ret_obs",
    "rich_ret_signed",
    "rich_ret_defined",
    "rich_no_return",
    "rich_mem_top",
    "rich_alarms",
    "rich_alarms_all_but",
    "rich_alarm_key_site",
    "rich_alarm_key_kind",
    "rich_alarm_kinds",
)

# Program construction values named by the Extraction command besides the interface.
SUPPORT_VALUES: tuple[str, ...] = (
    "rtype_to_clight",
    "rexpr_to_clight",
    "rstmt_to_clight",
    "rich_funcs",
    "rich_cenv",
)

DESIGN_TRAPS: tuple[str, ...] = (
    "trap_psub_distinct_blocks",
    "trap_ptr_eq_dangling",
    "trap_ptr_lt_distinct_blocks",
    "trap_switch_fallthrough",
    "trap_undef_temp",
    "trap_freed_frame_load",
    "trap_signed_wrap",
)

# Measured with Print Assumptions on the offline build of Extract.v: the theorems stated over
# ClightBigstep (exec_stmt, eval_funcall, bigstep_program_terminates) or over the function analysis that
# is proved against it depend on the 4 Stdlib.Reals axioms plus the two parameters that CompCert 3.18
# itself declares in compcert.common.Events.
COMPCERT_PARAM_THEOREMS: frozenset[str] = frozenset(
    {
        "RichTransfer.rt_stmt_ok",
        "RichTransfer.rt_fun_body_wf",
        "RichTransfer.rt_fun_body_sound",
        "RichTransfer.rt_fun_wf",
        "RichTransfer.rt_fun_sound",
        "RichEngineApi.rich_analyze_wf",
        "RichClightBridge.rich_exec_stmt_sound",
        "RichClightBridge.rich_exec_stmt_wf",
        "RichClightBridge.rich_eval_funcall_sound",
        "RichClightBridge.rich_analyze_sound",
        "RichClightBridge.rich_main_sound",
        "RichClightBridge.rich_main_obs_sound",
    }
)

# Class sizes per file: (closed, Stdlib.Reals only, Stdlib.Reals plus CompCert parameters).
CLASS_COUNTS_BY_FILE: dict[str, tuple[int, int, int]] = {
    "RichMemTypes.v": (4, 2, 0),
    "RichOffsetmap.v": (8, 11, 0),
    "RichModel.v": (10, 14, 0),
    "OctProduct.v": (3, 13, 0),
    "RichEval.v": (0, 4, 0),
    "RichTransfer.v": (1, 1, 5),
    "RichEngineApi.v": (1, 4, 1),
    "RichClightBridge.v": (1, 8, 6),
    "NegativeWitnesses.v": (6, 1, 0),
}

HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "RichClightBridge.rich_eval_expr_sound",
        "RichClightBridge.rich_eval_lvalue_sound",
        "RichClightBridge.rich_eval_expr_no_alarm_progress_div",
        "RichClightBridge.rich_eval_expr_no_alarm_progress_shift",
        "RichClightBridge.rich_eval_expr_no_alarm_progress_load",
        "RichClightBridge.rich_exec_assign_no_alarm_progress",
        "RichClightBridge.rich_exec_assign_only_true_progress",
        "RichClightBridge.rich_exec_stmt_sound",
        "RichClightBridge.rich_eval_funcall_sound",
        "RichClightBridge.rich_analyze_sound",
        "RichClightBridge.rich_main_sound",
        "RichClightBridge.rich_main_obs_sound",
    }
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# Direct references of the extracted code to OCaml / Zarith library values outside the shims: the
# realization of nat (Stdlib.succ) and the hand-written realization of B754_finite in Extract.v.
# The float conversions are those of Engine_core: bit patterns through Stdlib.Int32 / Stdlib.Int64.
ALLOWED_DIRECT_RUNTIME_REFS: frozenset[str] = frozenset(
    {
        "Stdlib.succ",
        "Stdlib.Int32.shift_left",
        "Stdlib.Int32.logor",
        "Stdlib.Int32.float_of_bits",
        "Stdlib.Int64.shift_left",
        "Stdlib.Int64.logor",
        "Stdlib.Int64.float_of_bits",
    }
)

PRECISION_KEYS: tuple[str, ...] = ("equal", "rich_engine_more_precise", "frama_c_more_precise", "incomparable")
CATALOG_CLASSES: frozenset[str] = frozenset({"precision_gap_of_rich_engine_core", "alarm_class_only_in_frama_c"})

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile(
    "["
    + f"{chr(0x1F300)}-{chr(0x1FAFF)}"
    + f"{chr(0x2600)}-{chr(0x27BF)}"
    + f"{chr(0x1F1E0)}-{chr(0x1F1FF)}"
    + chr(0xFE0F)
    + "]"
)

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
RICH_ENGINE_ROCQ_IMAGE = "rich-engine-rocq:local"
# The verify.sh job rebuilds the seven sibling theories and the rich engine theory from scratch; the
# run_diff.sh job compiles two extractions, builds the oracle and the snippets with two compilers and three
# sanitizers, and runs two Eva analyses per program. Measured on the development machine: a little over
# one minute of Rocq build for verify.sh. Generous margins for slower or loaded machines.
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 3600

STAGING_IGNORE = shutil.ignore_patterns(
    "_build",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    "*.lia.cache",
    "*.nia.cache",
    "*.nra.cache",
)


def _strip_comments(src: str) -> str:
    """Remove (* ... *) nested comments from OCaml or Rocq source."""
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


def _rocq_source(name: str) -> str:
    return _strip_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _load_json(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _decode_extracted_positive(expr: str) -> int:
    """Evaluate a Zarith_shim binary-positive literal (z_2p / z_2p1 / z_one nesting)."""
    tokens = re.findall(r"Zarith_shim\.(z_2p1|z_2p|z_one|z_zero)\b", expr)
    assert tokens, f"No Zarith_shim literal found in {expr!r}"
    assert tokens[-1] in ("z_one", "z_zero"), f"Literal must end with z_one/z_zero: {tokens}"
    value = 1 if tokens[-1] == "z_one" else 0
    for tok in reversed(tokens[:-1]):
        value = 2 * value + (1 if tok == "z_2p1" else 0)
    return value


def _extracted_rich_exported_ops() -> int:
    ml = (ROCQ_DIR / "extracted" / "rich_engine_core_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let rich_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "rich_engine_core_rocq.ml does not define rich_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _oracle_program_names() -> list[str]:
    src = (DIFF_DIR / "c99_rich_engine_oracle.c").read_text(encoding="utf-8")
    begins = re.findall(r"^/\* PROG-BEGIN id=(\d+) name=([A-Za-z0-9_]+) \*/$", src, re.M)
    ends = re.findall(r"^/\* PROG-END id=(\d+) \*/$", src, re.M)
    assert [b[0] for b in begins] == ends, "PROG-BEGIN / PROG-END markers of the oracle do not pair up"
    assert [int(b[0]) for b in begins] == list(range(1, len(begins) + 1)), "program ids must be consecutive from 1"
    return [b[1] for b in begins]


def _run_offline_docker_job(
    image: str,
    command: list[str],
    copy_src: Path,
    container_src: str,
    container_out: str,
    host_out: Path,
    *,
    name_prefix: str,
    entrypoint: str | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    # A unique name per job keeps parallel workers (pytest -n 2) and repeated runs from colliding.
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_cmd = ["docker", "create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_cmd.extend(["--entrypoint", entrypoint])
    if env:
        for key, val in env.items():
            create_cmd.extend(["-e", f"{key}={val}"])
    create_cmd.append(image)
    create_cmd.extend(command)

    created = subprocess.run(create_cmd, capture_output=True, text=True, encoding="utf-8", check=True, timeout=60)
    cid = created.stdout.strip()
    try:
        subprocess.run(
            ["docker", "cp", str(copy_src), f"{cid}:{container_src}"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=300,
        )
        proc = subprocess.run(
            ["docker", "start", "-a", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
        if proc.returncode == 0:
            subprocess.run(
                ["docker", "cp", f"{cid}:{container_out}", str(host_out)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
                timeout=60,
            )
        return proc
    finally:
        subprocess.run(
            ["docker", "rm", "-f", cid],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=60,
        )


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of rich-engine-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["status"] == "passed"
    assert rdata["gates_passed"] == len(rdata["gates"]) == 6
    assert rdata["ocaml_version"] == "5.5.2"
    assert "9.2" in rdata["rocq_version"]
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["extraction_identical_to_committed"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["exported_operations_count"] == len(REQUIRED_RICH_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(RICH_V_FILES)
    assert sorted(lemmas_by_file) == sorted(RICH_V_FILES)

    theorem_count = rdata["theorem_count"]
    lemma_count = rdata["lemma_count"]
    total = rdata["total_proved_statements"]
    checked = rdata["assumptions_checked"]
    closed = rdata["closed_under_global_context_count"]
    reals = rdata["stdlib_reals_only_count"]
    reals_compcert = rdata["stdlib_reals_and_compcert_count"]
    for value in (theorem_count, lemma_count, total, checked, closed, reals, reals_compcert):
        assert isinstance(value, int)
    assert theorem_count == sum(theorems_by_file.values())
    assert lemma_count == sum(lemmas_by_file.values())
    assert total == theorem_count + lemma_count
    assert checked == theorem_count, "every Theorem must be under Print Assumptions"
    # Three classes: closed, Stdlib.Reals-only, and Stdlib.Reals plus CompCert's own two Events parameters.
    assert closed + reals + reals_compcert == checked
    closed_names = rdata["closed_under_global_context_theorems"]
    reals_names = rdata["stdlib_reals_only_theorems"]
    reals_compcert_names = rdata["stdlib_reals_and_compcert_theorems"]
    assert len(closed_names) == closed and len(set(closed_names)) == closed
    assert len(reals_names) == reals and len(set(reals_names)) == reals
    assert set(reals_compcert_names) == COMPCERT_PARAM_THEOREMS and len(reals_compcert_names) == reals_compcert
    assert not (set(closed_names) & set(reals_names))
    assert not ((set(closed_names) | set(reals_names)) & COMPCERT_PARAM_THEOREMS)
    by_file = rdata["assumption_class_counts_by_file"]
    assert sorted(by_file) == sorted(CLASS_COUNTS_BY_FILE)
    for name, (n_closed, n_reals, n_cc) in CLASS_COUNTS_BY_FILE.items():
        assert by_file[name] == {"closed": n_closed, "reals": n_reals, "reals_compcert": n_cc}, name
        assert theorems_by_file[name] == n_closed + n_reals + n_cc, name
        prefix = f"{name[:-2]}."
        assert sum(1 for t in closed_names if t.startswith(prefix)) == n_closed, name
        assert sum(1 for t in reals_names if t.startswith(prefix)) == n_reals, name

    # No Frama-C defect was found by the campaign: no witness, only design traps.
    assert rdata["negative_witnesses"] == {}
    assert rdata["negative_witness_details"] == {}
    assert rdata["precondition_witnesses"] == {}
    assert sorted(rdata["design_trap_theorems"]) == sorted(DESIGN_TRAPS)

    diff_summary = rdata["diff_report"]
    assert diff_summary["status"] == "passed"
    assert str(diff_summary["frama_c_version"]).startswith("35.0~~dev")
    assert diff_summary["known_bug_ids"] == []
    assert diff_summary["documented_precondition_ids"] == []

    cc_bridge = rdata["clight_bridge"]
    assert isinstance(cc_bridge, dict)
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["bridge_theorem_count"] == theorems_by_file["RichClightBridge.v"]
    assert cc_bridge["bridge_lemma_count"] == lemmas_by_file["RichClightBridge.v"]
    assert cc_bridge["zero_custom_axioms"] is True
    assert set(cc_bridge["exec_stmt_theorems"]) <= COMPCERT_PARAM_THEOREMS
    assert set(cc_bridge["eval_funcall_theorems"]) <= COMPCERT_PARAM_THEOREMS
    assert "RichClightBridge.rich_main_sound" in cc_bridge["eval_funcall_theorems"]

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]
    assert sorted(rdata["extracted_files"]) == sorted(
        ["extracted/rich_engine_core_rocq.ml", "extracted/rich_engine_core_rocq.mli", *SHARED_SHIM_FILES]
    )


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of rich-engine-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert str(data["frama_c_version"]).startswith("35.0~~dev")
    assert data["failures"] == []
    assert data["known_bugs"] == []
    assert data["documented_preconditions"] == []

    oracle_names = _oracle_program_names()
    oracle = data["oracle"]
    snippets = data["snippets"]
    assert oracle["programs"] == len(oracle_names)
    for word in ("gcc -O2", "gcc -O0", "clang -O2", "clang -O0", "-std=c99 -Wall -Wextra -Werror"):
        assert word in oracle["compilers"], word
    assert snippets["programs"] == data["random_cases"]
    assert snippets["sanitizers"] == "ubsan+asan+msan"
    assert snippets["interpreter_cross_checks"] > 0
    programs = oracle["programs"] + snippets["programs"]

    params = data["parameters"]
    assert "-eva-domains octagon -eva-octagon-through-calls" in params["frama_c_octagon"]
    assert "-eva-domains" not in params["frama_c_base"]
    assert params["frama_c_octagon"].startswith(params["frama_c_base"])
    for key in ("rich_loop_iterations", "rich_widening_delay", "rich_call_depth"):
        assert isinstance(params[key], int) and params[key] > 0

    soundness = data["soundness"]
    assert soundness["concrete_results_checked"] >= programs
    assert soundness["outside_rich_engine_core"] == 0
    assert soundness["outside_frama_c"] == 0

    precision = data["precision_against_frama_c"]
    assert sorted(precision) == ["eva", "eva_octagon"]
    for config in precision.values():
        assert sum(config[key] for key in PRECISION_KEYS) == programs

    alarms = data["alarm_classes_against_frama_c"]
    alarm_total = (
        alarms["same_or_no_alarm"]
        + alarms["more_classes_in_rich_engine_core"]
        + alarms["rich_engine_core_all_alarms_fallback"]
        + alarms["class_only_in_frama_c"]
    )
    assert alarm_total == programs
    assert len(alarms["class_only_in_frama_c_programs"]) == alarms["class_only_in_frama_c"]

    gains = data["precision_gains_over_engine_core"]
    assert gains["programs"] == programs
    assert gains["not_expressible_in_engine_core"] == sum(gains["not_expressible_reasons"].values())
    assert set(gains["not_expressible_reasons"]) <= {"call", "switch", "composite"}
    assert gains["programs"] == gains["not_expressible_in_engine_core"] + gains["comparable"]
    compared = ("equal", "rich_engine_more_precise", "engine_core_more_precise", "incomparable")
    assert sum(gains[key] for key in compared) == gains["comparable"]
    assert gains["rich_engine_more_precise"] > gains["engine_core_more_precise"]
    assert len(gains["engine_core_more_precise_programs"]) == gains["engine_core_more_precise"]
    assert gains["gains"], "the report lists no precision gain over Engine_core"
    for entry in gains["gains"]:
        assert isinstance(entry["program"], str) and entry["program"]
        assert isinstance(entry["gain"], str) and entry["gain"]

    for entry in data["defect_catalog"]:
        assert entry["class"] in CATALOG_CLASSES, entry
        assert entry["configuration"] in {"base", "oct"}, entry
        assert not str(entry["class"]).startswith("bug_")

    listed = data["oracle_programs"]
    assert [entry["name"] for entry in listed] == oracle_names
    assert [entry["id"] for entry in listed] == list(range(1, len(oracle_names) + 1))
    for entry in listed:
        assert entry["inputs"] >= 1
        for key in ("rich_engine_core", "frama_c_eva", "frama_c_eva_octagon", "engine_core"):
            assert isinstance(entry[key], str) and entry[key], f"{entry['name']}: empty {key}"


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in RICH_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/rich_engine_core_rocq.ml",
        "rocq/extracted/rich_engine_core_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_rich_engine_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_rich_engine_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_RICH_ENGINE_VERIFIED.md"
    assert "COMPLETED" in PLAN_DOC.read_text(encoding="utf-8")

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(RICH_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name RichEngineVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob")))
        or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under rich-engine-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    for name in ("RichTransfer.v", "RichClightBridge.v", "NegativeWitnesses.v"):
        src = _rocq_source(name)
        assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", src), name
        assert re.search(r"From compcert\.common Require Import[^.]*\bMemory\b", src), name
    redefined_re = re.compile(
        r"^\s*(?:Inductive|CoInductive)\s+"
        r"(eval_expr|eval_lvalue|eval_exprlist|exec_stmt|eval_funcall|statement|expr|outcome)\b",
        re.M,
    )
    for name in RICH_V_FILES:
        redefined = redefined_re.findall(_rocq_source(name))
        assert not redefined, f"{name} redefines Clight notions: {redefined}"


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing rich-engine-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: rich-engine-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"RichEngine_core must only ship the three shared shims: {shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    rich_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in rich_df and b"LABEL" in engine_df
    assert rich_df.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "rich-engine-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"RichEngine_core" in rich_df.split(b"LABEL", 1)[1]


@pytest.mark.unit
def test_source_and_script_files_use_lf_and_zero_emojis() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    checked_names = {"dune", "dune-project"}
    paths = [
        p
        for p in sorted(PROTO_ROOT.rglob("*"))
        if p.is_file()
        and "__pycache__" not in p.parts
        and (p.suffix in checked_suffixes or p.name in checked_names or p.name.startswith("Dockerfile"))
    ]
    paths.append(PLAN_DOC)
    assert any(p.name == "Dockerfile.rocq" for p in paths)
    assert any(p.name == "dune" for p in paths)
    crlf_files: list[str] = []
    emoji_files: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
    assert not crlf_files, f"Files with CR/CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"


@pytest.mark.unit
def test_rocq_sources_and_docs_are_ascii_without_tabs() -> None:
    paths = [ROCQ_DIR / name for name in RICH_V_FILES] + list(MARKDOWN_DOCS)
    bad: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        if b"\t" in raw:
            bad.append(f"{path.name}: TAB")
        if any(c > 127 for c in raw):
            bad.append(f"{path.name}: non-ASCII")
    assert not bad, f"Encoding hygiene violations: {bad}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    violations: list[str] = []
    for name in RICH_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in RICH_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in RICH_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert COMPCERT_PARAM_THEOREMS <= theorems
    assert HEADLINE_THEOREMS <= theorems
    assert len(theorems) == sum(sum(counts) for counts in CLASS_COUNTS_BY_FILE.values())
    # Every theorem whose statement mentions the big-step judgments is in the CompCert-parameter class.
    bigstep = re.compile(r"\bexec_stmt\b|\beval_funcall\b|\bbigstep_program_terminates\b")
    for name in RICH_V_FILES:
        src = _rocq_source(name)
        for thm, statement in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", src, re.M | re.S):
            if bigstep.search(statement):
                assert f"{name[:-2]}.{thm}" in COMPCERT_PARAM_THEOREMS, f"{name}: {thm} is stated over ClightBigstep"
    # The design traps are the theorems of NegativeWitnesses.v, each documented in its header.
    assert sorted(_theorem_names("NegativeWitnesses.v")) == sorted(DESIGN_TRAPS)
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    documented = re.findall(r"^\s*-\s+\[(trap_[A-Za-z0-9_']+)\]:", nw_raw, re.M)
    assert sorted(documented) == sorted(DESIGN_TRAPS)


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_ml = ROCQ_DIR / "extracted" / "rich_engine_core_rocq.ml"
    extracted_mli = ROCQ_DIR / "extracted" / "rich_engine_core_rocq.mli"
    for path in (extracted_ml, extracted_mli):
        code = _strip_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
    ml_code = _strip_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    assert "Zarith_shim." in ml_code
    assert "Float_shim." in ml_code
    direct = set(re.findall(r"\b(?:Stdlib|Q)\.[A-Za-z0-9_.]+", ml_code))
    assert direct == ALLOWED_DIRECT_RUNTIME_REFS, f"Unexpected direct runtime references: {sorted(direct)}"
    # As in Engine_core, a float is built from its bit pattern (Stdlib.Int32 / Stdlib.Int64
    # float_of_bits): Binary.B2BSN and the hand-written realization of B754_finite are not reached,
    # and the pattern-matching stub of the float type is not used either.
    assert "Stdlib.ldexp" not in ml_code and "b2BSN" not in ml_code
    assert "fun _ _ _ _ _ -> Float_shim.f_nan" not in ml_code


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_RICH_OPS) == 12
    assert len(set(REQUIRED_RICH_OPS)) == len(REQUIRED_RICH_OPS)
    mli = (ROCQ_DIR / "extracted" / "rich_engine_core_rocq.mli").read_text(encoding="utf-8")
    mli_values = set(re.findall(r"^val ([A-Za-z0-9_']+)\s*:", mli, re.M))
    for op in (*REQUIRED_RICH_OPS, *SUPPORT_VALUES, "rich_exported_ops"):
        assert op in mli_values, f"{op} is not declared by the extracted interface"

    exported = _extracted_rich_exported_ops()
    assert exported == len(REQUIRED_RICH_OPS)

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "rich_engine_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for rich_engine_core_rocq.ml"
    listed = re.findall(r"\bRichEngineApi\.([A-Za-z0-9_]+)", extraction.group(1))
    assert sorted(listed) == sorted((*REQUIRED_RICH_OPS, *SUPPORT_VALUES, "rich_exported_ops"))

    api_src = _rocq_source("RichEngineApi.v")
    m = re.search(r"Definition rich_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported
    for op in REQUIRED_RICH_OPS:
        assert re.search(rf"^\s*Definition\s+{op}\b", api_src, re.M), f"{op} is not defined by RichEngineApi.v"

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module R = Rich_engine_core_rocq" in probe_src
    assert "module E = Engine_core_rocq" in probe_src
    for op in ("rich_analyze", "rich_ret_obs", "rich_alarm_kinds", "rich_alarms_all_but"):
        assert f"R.{op}" in probe_src, f"diff_probe.ml does not call R.{op}"

    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert rdata["exported_operations_count"] == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    _assert_rocq_report_valid(rdata)

    for name in RICH_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    audited = (
        rdata["closed_under_global_context_theorems"]
        + rdata["stdlib_reals_only_theorems"]
        + rdata["stdlib_reals_and_compcert_theorems"]
    )
    theorems = {f"{name[:-2]}.{thm}" for name in RICH_V_FILES for thm in _theorem_names(name)}
    assert set(audited) == theorems and len(audited) == len(theorems)


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_json(DIFF_DIR / "diff_report.json")
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 120
    assert data["oracle"]["programs"] >= 60
    assert data["soundness"]["concrete_results_checked"] >= 1000
    reasons = data["precision_gains_over_engine_core"]["not_expressible_reasons"]
    assert all(reasons[key] > 0 for key in ("call", "switch", "composite"))
    # On the committed corpus RichEngine_core is never less precise than Engine_core.
    assert data["precision_gains_over_engine_core"]["engine_core_more_precise_programs"] == []


@pytest.mark.unit
def test_oracle_covers_the_new_features() -> None:
    names = _oracle_program_names()
    assert len(set(names)) == len(names)
    for family in ("call_", "recursion_", "switch_", "struct_", "union_", "psub_", "pcmp_", "oct_", "double_", "ptr_"):
        assert any(name.startswith(family) or f"_{family}" in name for name in names), f"no {family}* oracle program"
    for required_case in ("struct_copy", "loop_narrow_bound", "oct_diff", "oct_sub_const", "oct_loop_add_zero"):
        assert required_case in names, f"missing required oracle program {required_case}"
    src = (DIFF_DIR / "c99_rich_engine_oracle.c").read_text(encoding="utf-8")
    assert "__FRAMAC__" in src
    assert "Frama_C_show_each_res" in src
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    for word in ("-std=c99 -Wall -Wextra -Werror", "-fsanitize=", "-eva-domains octagon", "cmp "):
        assert word in run_diff, f"run_diff.sh does not mention {word!r}"


@pytest.mark.unit
def test_no_frama_c_defect_is_claimed_without_a_witness() -> None:
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"]}
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert set(witness_lines) == bug_ids, "WITNESS lines of NegativeWitnesses.v must be the known_bugs ids"
    assert set(witness_lines.values()) == bug_ids
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert bug_ids == set(rdata["negative_witnesses"])
    assert sorted(rdata["diff_report"]["known_bug_ids"]) == sorted(bug_ids)


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_path in MARKDOWN_DOCS:
        assert md_path.is_file(), f"Missing {md_path}"
        text = md_path.read_text(encoding="utf-8")
        assert not EMOJI_RE.search(text), f"{md_path.name} must not contain emojis"
        targets = link_re.findall(text)
        assert targets, f"{md_path.name} has no links"
        for target in targets:
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_path.name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_path.name} broken relative link: {target} -> {resolved}"


@pytest.mark.unit
def test_readme_figures_match_the_reports() -> None:
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    programs = ddata["oracle"]["programs"] + ddata["snippets"]["programs"]
    gains = ddata["precision_gains_over_engine_core"]
    figures = (
        f"`{rdata['theorem_count']}` Theorems",
        f"`{rdata['lemma_count']}` Lemmas",
        f"`{rdata['total_proved_statements']}` proved statements",
        f"`{rdata['rocq_loc_total']:,}` LoC",
        f"`{rdata['closed_under_global_context_count']}` `Closed under the global context`",
        f"`{programs}` programs",
        f"`{ddata['soundness']['concrete_results_checked']:,}` concrete results",
        f"`{gains['not_expressible_in_engine_core']}` are not expressible",
    )
    missing = [figure for figure in figures if figure not in readme]
    assert not missing, f"README.md figures out of date with the reports: {missing}"


def _stage_rocq_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "rich-engine-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_rocq_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=RICH_ENGINE_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/rich-engine-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/rich-engine-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="rich-engine-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = _load_json(out_file)
    _assert_rocq_report_valid(rep)

    checked_in = _load_json(ROCQ_DIR / "rocq_report.json")
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    # run_diff.sh links the Engine_core extraction next to the RichEngine_core one to measure the gains.
    stage = tmp_path / "work"
    shutil.copytree(PROTO_ROOT, stage / "rich-engine-verified", ignore=STAGING_IGNORE)
    shutil.copytree(
        REPO_ROOT / "engine-verified" / "rocq" / "extracted",
        stage / "engine-verified" / "rocq" / "extracted",
        ignore=STAGING_IGNORE,
    )
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/rich-engine-verified/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="rich-engine-verified-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = _load_json(out_file)
    _assert_diff_report_valid(data)

    checked_in = _load_json(DIFF_DIR / "diff_report.json")
    drift = sorted(k for k in set(data) | set(checked_in) if data.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated diff_report.json differs from the checked-in report on: {drift}"
