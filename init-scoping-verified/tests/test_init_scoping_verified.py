"""Host unit tests and Docker integration tests for init-scoping-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_INIT_SCOPING_VERIFIED.md"

INIT_V_FILES: tuple[str, ...] = (
    "InitScopingTypes.v",
    "GlobalInit.v",
    "LibEntryInit.v",
    "LocalsScoping.v",
    "InitScopingApi.v",
    "InitScopingCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

# The INIT_SCOPING_CORE interface counted by init_scoping_exported_ops (the constant itself excluded).
REQUIRED_API_OPS: tuple[str, ...] = (
    "api_default_cfg",
    "api_empty_state",
    "api_encode_int_bytes",
    "api_cell_byte",
    "api_cell_zero",
    "api_cell_uninit",
    "api_cell_top_byte",
    "api_cell_ptr",
    "api_cell_garbled",
    "api_bs_singleton",
    "api_bs_of_list",
    "api_init_global",
    "api_init_program",
    "api_lib_entry_global",
    "api_lib_entry_program",
    "api_lib_entry_float64",
    "api_lib_entry_float32",
    "api_float64_allows_nan",
    "api_float64_allows_inf",
    "api_enter_block",
    "api_leave_block",
    "api_unwind_blocks",
    "api_enter_call",
    "api_leave_call",
    "api_write_byte_strong",
    "api_write_byte_weak",
    "api_write_range_strong",
    "api_memset_bytes",
    "api_copy_bytes",
    "api_top_addresses_of_locals",
    "api_finalize_recursive_call",
    "api_read_byte",
    "api_read_raw",
    "api_is_bottom",
    "api_block_is_live",
    "api_block_is_readonly",
    "api_block_is_volatile",
    "api_is_clobbered",
    "api_cell_is_init",
    "api_cell_is_escaping",
    "api_cell_mentions_base",
    "api_cell_singleton_byte",
    "api_cell_is_top_byte",
)

# The six live Frama-C 34.0~beta defects (GitHub issues #62 to #67), 1-for-1 with the WITNESS lines of
# NegativeWitnesses.v and the known_bugs of diff/diff_report.json.
BUG_IDS: dict[str, int] = {
    "bug_union_volatile_init": 62,
    "bug_lib_entry_union_const_overwrite": 63,
    "bug_lib_entry_fc_mutable_strinit_crash": 64,
    "bug_cvalue_init_float_ignores_special_float": 65,
    "bug_recursion_clob_base_rename": 66,
    "bug_memset_drops_clobbered_locals": 67,
}

DESIGN_TRAPS: tuple[str, ...] = (
    "trap_union_padding",
    "trap_const_volatile_fold",
    "trap_weak_write_clob_miss",
    "trap_recursive_frame_aliasing",
    "trap_be_le_byte_order",
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = ("Events.external_functions_sem", "Events.inline_assembly_sem")

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

# Direct references of the extracted code to OCaml / Zarith library values outside the shims.
ALLOWED_DIRECT_RUNTIME_REFS: frozenset[str] = frozenset(
    {"Stdlib.succ", "Stdlib.ldexp", "Stdlib.Float.neg", "Q.of_bigint", "Q.to_float", "Q.to_int"}
)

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
INIT_SCOPING_ROCQ_IMAGE = "init-scoping-rocq:local"
# verify.sh rebuilds the five sibling theories and the init-scoping theory from scratch; run_diff.sh compiles
# the extraction, builds the oracle and the snippets four ways plus ASan/UBSan, and runs about 150 Eva analyses.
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


def _extracted_exported_ops() -> int:
    ml = (ROCQ_DIR / "extracted" / "init_scoping_core_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let init_scoping_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "init_scoping_core_rocq.ml does not define init_scoping_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _oracle_program_names() -> list[str]:
    src = (DIFF_DIR / "c99_init_scoping_oracle.c").read_text(encoding="utf-8")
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


def _all_theorems() -> set[str]:
    return {f"{name[:-2]}.{thm}" for name in INIT_V_FILES if name != "Extract.v" for thm in _theorem_names(name)}


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate all mandatory invariants of init-scoping-verified/rocq/rocq_report.json."""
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
    assert rdata["exported_operations_count"] == len(REQUIRED_API_OPS)
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(INIT_V_FILES)
    assert sorted(lemmas_by_file) == sorted(INIT_V_FILES)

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
    assert len(reals_compcert_names) == reals_compcert and len(set(reals_compcert_names)) == reals_compcert
    assert not (set(closed_names) & set(reals_names))
    assert not (set(reals_compcert_names) & (set(closed_names) | set(reals_names)))
    by_file = rdata["assumption_class_counts_by_file"]
    for name, counts in by_file.items():
        assert theorems_by_file[name] == counts["closed"] + counts["reals"] + counts["reals_compcert"], name

    # Six live Frama-C defects, each with a witness; and the design traps.
    assert sorted(rdata["negative_witnesses"]) == sorted(BUG_IDS)
    assert all(value == "refuted" for value in rdata["negative_witnesses"].values())
    assert sorted(rdata["negative_witness_details"]) == sorted(BUG_IDS)
    for bug_id, detail in rdata["negative_witness_details"].items():
        assert detail["diff_report_id"] == bug_id
        assert detail["refutations"], f"{bug_id}: no refute_buggy_* theorem"
        assert detail["fixed_theorems"], f"{bug_id}: no fixed_* theorem"
    assert sorted(rdata["design_trap_theorems"]) == sorted(DESIGN_TRAPS)

    diff_summary = rdata["diff_report"]
    assert diff_summary["status"] == "passed"
    assert str(diff_summary["frama_c_version"]).startswith("34.0~beta")
    assert sorted(diff_summary["known_bug_ids"]) == sorted(BUG_IDS)
    assert diff_summary["documented_precondition_ids"] == []

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]
    assert sorted(rdata["extracted_files"]) == sorted(
        ["extracted/init_scoping_core_rocq.ml", "extracted/init_scoping_core_rocq.mli", *SHARED_SHIM_FILES]
    )


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of init-scoping-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["domain"] == "InitScoping_core"
    assert str(data["frama_c_version"]).startswith("34.0~beta")
    assert data["failures"] == []
    assert data["documented_preconditions"] == []
    assert data["init_scoping_core_sound"] is True

    oracle_names = _oracle_program_names()
    oracle = data["oracle"]
    assert oracle["programs"] == len(oracle_names)
    for word in ("gcc -O2", "gcc -O0", "clang -O2", "clang -O0", "-std=c99 -Wall -Wextra -Werror"):
        assert word in oracle["compilers"], word
    assert oracle["sanitizers"] == "ubsan+asan"

    part_a = data["part_a_eva_default"]
    assert part_a["programs"] == len(oracle_names)
    assert part_a["concrete_checks"] >= len(oracle_names)
    assert part_a["misses"] == 0
    assert part_a["dangling_checks"] == part_a["dangling_detected"] > 0
    assert [entry["name"] for entry in part_a["oracle_programs"]] == oracle_names
    assert [entry["id"] for entry in part_a["oracle_programs"]] == list(range(1, len(oracle_names) + 1))
    for entry in part_a["oracle_programs"]:
        assert entry["misses"] == 0, entry
        assert entry["checks"] >= 1, entry
    assert all(entry["detected"] is True for entry in part_a["dangling_cases"])

    part_b = data["part_b_lib_entry"]
    assert part_b["cases"] == part_b["passed_cases"] == len(part_b["details"]) > 0
    assert all(entry["passed"] is True for entry in part_b["details"])
    flags = " ".join(entry["flags"] for entry in part_b["details"])
    for flag in ("-lib-entry", "-eva-context-depth", "-eva-context-width", "-eva-context-valid-pointers"):
        assert flag in flags, flag

    part_c = data["part_c_endian_and_snippets"]
    assert part_c["endian_programs"] == len(part_c["endian_details"]) > 0
    assert part_c["endian_misses"] == 0 and part_c["endian_checks"] > 0
    assert all(e["le_passed"] is True and e["be_passed"] is True for e in part_c["endian_details"])
    assert part_c["snippets_programs"] == data["random_cases"]
    assert part_c["snippets_misses"] == 0 and part_c["snippets_checks"] >= part_c["snippets_programs"]

    known = data["known_bugs"]
    assert sorted(entry["bug_id"] for entry in known) == sorted(BUG_IDS)
    for entry in known:
        assert entry["github_issue"] == BUG_IDS[entry["bug_id"]]
        assert entry["category"] in {"soundness", "crash"}
        assert entry["reproduced_live"] is True, entry["bug_id"]
        assert entry["init_scoping_core_sound"] is True, entry["bug_id"]
        assert entry["location"] and entry["description"] and entry["framac_out"]

    part_e = data["part_e_extracted_core"]
    assert part_e["enabled"] is True and part_e["passed"] is True
    assert part_e["init_scoping_core_sound"] is True
    assert part_e["api_ops_missing"] == [] and part_e["api_ops_unexpected"] == []
    assert part_e["api_exported_ops"] == part_e["api_ops_tested"] == len(REQUIRED_API_OPS)
    assert part_e["failed_checks"] == 0 and part_e["failures"] == []
    assert part_e["total_checks"] >= part_e["oracle_checks"] > 0
    assert part_e["live_defects_checked"] == len(BUG_IDS) and part_e["live_defects_core_sound"] is True


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in INIT_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/init_scoping_core_rocq.ml",
        "rocq/extracted/init_scoping_core_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_init_scoping_oracle.c",
        "diff/diff_probe.ml",
        "diff/part_e_rocq.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_init_scoping_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_INIT_SCOPING_VERIFIED.md"
    assert "COMPLETED" in PLAN_DOC.read_text(encoding="utf-8")

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(INIT_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name InitScopingVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob")))
        or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under init-scoping-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror|GenvMirror|MemMirror", p.name, re.I)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge = _rocq_source("InitScopingCompCertBridge.v")
    assert re.search(r"From compcert\.common Require Import[^.]*\bMemory\b", bridge), "bridge must import Memory"
    assert re.search(r"From compcert\.common Require Import[^.]*\bGlobalenvs\b", bridge), (
        "bridge must import Globalenvs"
    )
    redefined_re = re.compile(
        r"^\s*(?:Inductive|CoInductive|Definition|Fixpoint)\s+"
        r"(eval_expr|eval_lvalue|exec_stmt|eval_funcall|alloc_variables|init_mem|alloc_global|store_init_data_list|"
        r"free_list|storebytes|loadbytes|encode_val|decode_val)\b",
        re.M,
    )
    for name in INIT_V_FILES:
        redefined = redefined_re.findall(_rocq_source(name))
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing init-scoping-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: init-scoping-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"InitScoping_core must only ship the three shared shims: {shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_rich_engine() -> None:
    init_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    ref_df = (REPO_ROOT / "rich-engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in init_df and b"LABEL" in ref_df
    assert init_df.split(b"LABEL", 1)[0] == ref_df.split(b"LABEL", 1)[0], (
        "init-scoping-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "rich-engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"InitScoping_core" in init_df.split(b"LABEL", 1)[1]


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
    paths = [ROCQ_DIR / name for name in INIT_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in INIT_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in INIT_V_FILES:
        src = _rocq_source(name)
        assert "Obj.magic" not in src
        assert not re.search(r"\bAdmit\b|\badmit\b", src), f"{name} uses admit"
    for name in INIT_V_FILES:
        assert (ROCQ_DIR / name).stat().st_size < 1_500 * 80, f"{name} is too large; split it"
        assert _line_count(ROCQ_DIR / name) <= 1_500, f"{name} exceeds 1,500 lines; split it"


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = _all_theorems()
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )
    assert not re.search(r"^\s*Theorem\s", extract_src, re.M), "Extract.v must not state theorems"
    # Every theorem whose statement mentions the big-step judgments is in the CompCert-parameter class
    # (when the report is present, the report is the authority on the class lists).
    bigstep = re.compile(r"\bexec_stmt\b|\beval_funcall\b|\bbigstep_program_terminates\b")
    bigstep_theorems = {
        f"{name[:-2]}.{thm}"
        for name in INIT_V_FILES
        if name != "Extract.v"
        for thm, statement in re.findall(
            r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\b", _rocq_source(name), re.M | re.S
        )
        if bigstep.search(statement)
    }
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert bigstep_theorems <= set(rdata["stdlib_reals_and_compcert_theorems"]), (
        f"theorems over ClightBigstep outside the CompCert-parameter class: "
        f"{sorted(bigstep_theorems - set(rdata['stdlib_reals_and_compcert_theorems']))}"
    )
    # The design traps and defect witnesses are the theorems of NegativeWitnesses.v, each documented in its header.
    nw_thms = _theorem_names("NegativeWitnesses.v")
    traps = [t for t in nw_thms if t.startswith("trap_")]
    assert sorted(traps) == sorted(DESIGN_TRAPS)
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    documented = re.findall(r"^\s*-\s+\[(trap_[A-Za-z0-9_']+)\]:", nw_raw, re.M)
    assert sorted(documented) == sorted(DESIGN_TRAPS)
    for bug_id in BUG_IDS:
        stem = bug_id[len("bug_") :]
        assert f"refute_buggy_{stem}" in nw_thms, f"missing refute_buggy_{stem}"
        assert f"fixed_{stem}" in nw_thms, f"missing fixed_{stem}"
    assert len(nw_thms) == 2 * len(BUG_IDS) + len(DESIGN_TRAPS)


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_ml = ROCQ_DIR / "extracted" / "init_scoping_core_rocq.ml"
    extracted_mli = ROCQ_DIR / "extracted" / "init_scoping_core_rocq.mli"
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
    direct = set(re.findall(r"\b(?:Stdlib|Q)\.[A-Za-z_.]+", ml_code))
    assert direct <= ALLOWED_DIRECT_RUNTIME_REFS, f"Unexpected direct runtime references: {sorted(direct)}"
    assert "fun _ _ _ _ _ -> Float_shim.f_nan" not in ml_code


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    assert len(REQUIRED_API_OPS) == 43
    assert len(set(REQUIRED_API_OPS)) == len(REQUIRED_API_OPS)
    mli = (ROCQ_DIR / "extracted" / "init_scoping_core_rocq.mli").read_text(encoding="utf-8")
    mli_values = set(re.findall(r"^val ([A-Za-z0-9_']+)\s*:", mli, re.M))
    api_in_mli = {v for v in mli_values if v.startswith("api_")}
    assert api_in_mli == set(REQUIRED_API_OPS), (
        f"api_* values of the interface: {sorted(api_in_mli ^ set(REQUIRED_API_OPS))}"
    )
    assert "init_scoping_exported_ops" in mli_values

    exported = _extracted_exported_ops()
    assert exported == len(REQUIRED_API_OPS)

    api_src = _rocq_source("InitScopingApi.v")
    m = re.search(r"Definition init_scoping_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported
    for op in REQUIRED_API_OPS:
        assert re.search(rf"^\s*Definition\s+{op}\b", api_src, re.M), f"{op} is not defined by InitScopingApi.v"

    extract_src = _rocq_source("Extract.v")
    extraction = re.search(r'Extraction "init_scoping_core_rocq\.ml"(.*?)\.\s*\Z', extract_src, re.S)
    assert extraction, "Extract.v has no Extraction command for init_scoping_core_rocq.ml"
    listed = set(re.findall(r"\bInitScopingApi\.([A-Za-z0-9_]+)", extraction.group(1)))
    assert set(REQUIRED_API_OPS) | {"init_scoping_exported_ops"} <= listed

    # Part E exercises every operation of the interface, through one wrapper per operation.
    part_e_src = (DIFF_DIR / "part_e_rocq.ml").read_text(encoding="utf-8")
    assert "module R = Init_scoping_core_rocq" in part_e_src
    for op in REQUIRED_API_OPS:
        assert f'u "{op}"' in part_e_src, f"part_e_rocq.ml does not exercise {op}"
    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "Part_e_hook.run" in probe_src

    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert rdata["exported_operations_count"] == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    _assert_rocq_report_valid(rdata)

    for name in INIT_V_FILES:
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
    assert set(audited) == _all_theorems() and len(audited) == len(_all_theorems())


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = _load_json(DIFF_DIR / "diff_report.json")
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 60
    assert data["oracle"]["programs"] >= 30
    assert data["part_a_eva_default"]["concrete_checks"] >= 150
    assert data["part_c_endian_and_snippets"]["snippets_checks"] >= 500


@pytest.mark.unit
def test_oracle_covers_the_required_features() -> None:
    names = _oracle_program_names()
    assert len(set(names)) == len(names)
    for family in (
        "init_zero",
        "init_const_volatile",
        "init_struct",
        "init_union",
        "init_bitfield",
        "init_array",
        "init_string",
        "init_flex",
        "init_byte_order",
        "scope_nested",
        "scope_goto",
        "scope_direct_recursion",
        "scope_mutual_recursion",
    ):
        assert any(name.startswith(family) for name in names), f"no {family}* oracle program"
    src = (DIFF_DIR / "c99_init_scoping_oracle.c").read_text(encoding="utf-8")
    assert "__FRAMAC__" in src
    assert "Frama_C_show_each_s0" in src
    for construct in (": 0;", "[]", "volatile", "const volatile", "[2] = ", ".w = "):
        assert construct in src, f"oracle lacks the construct {construct!r}"
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    for word in (
        "-std=c99",
        "-Wall -Wextra -Werror",
        "-fsanitize=undefined,address",
        "cmp ",
    ):
        assert word in run_diff, f"run_diff.sh does not mention {word!r}"
    probe = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    for word in ("-lib-entry", "-eva-context-depth", "-eva-context-width", "-eva-context-valid-pointers", "ppc_32"):
        assert word in probe, f"diff_probe.ml does not mention {word!r}"


@pytest.mark.unit
def test_every_frama_c_defect_has_a_witness_and_a_reproducer() -> None:
    ddata = _load_json(DIFF_DIR / "diff_report.json")
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"]}
    assert bug_ids == set(BUG_IDS)
    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert set(witness_lines) == bug_ids, "WITNESS lines of NegativeWitnesses.v must be the known_bugs ids"
    assert set(witness_lines.values()) == bug_ids
    rdata = _load_json(ROCQ_DIR / "rocq_report.json")
    assert bug_ids == set(rdata["negative_witnesses"])
    assert sorted(rdata["diff_report"]["known_bug_ids"]) == sorted(bug_ids)
    probe = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    for bug_id, issue in BUG_IDS.items():
        assert f'b_id = "{bug_id}"' in probe, f"diff_probe.ml has no reproducer for {bug_id}"
        assert f"b_issue = {issue};" in probe, f"{bug_id}: issue number drift"
    part_e = (DIFF_DIR / "part_e_rocq.ml").read_text(encoding="utf-8")
    for bug_id in BUG_IDS:
        assert f'add "{bug_id}"' in part_e, f"part_e_rocq.ml has no regression witness for {bug_id}"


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
    part_a = ddata["part_a_eva_default"]
    part_c = ddata["part_c_endian_and_snippets"]
    part_e = ddata["part_e_extracted_core"]
    figures = (
        f"`{rdata['theorem_count']}` Theorems",
        f"`{rdata['lemma_count']}` Lemmas",
        f"`{rdata['total_proved_statements']}` proved statements",
        f"`{rdata['rocq_loc_total']:,}` LoC",
        f"`{rdata['closed_under_global_context_count']}` `Closed under the global context`",
        f"`{ddata['oracle']['programs']}` oracle programs",
        f"`{ddata['random_cases']}` seeded snippets",
        f"`{part_a['concrete_checks']:,}` concrete oracle results",
        f"`{part_c['snippets_checks']:,}` snippet results",
        f"`{part_e['total_checks']}` Part E checks",
        f"`{len(ddata['known_bugs'])}` live Frama-C defects",
    )
    missing = [figure for figure in figures if figure not in readme]
    assert not missing, f"README.md figures out of date with the reports: {missing}"
    for bug_id, issue in BUG_IDS.items():
        assert f"`{bug_id}`" in readme, f"README.md does not list {bug_id}"
        assert f"#{issue}" in readme, f"README.md does not link issue #{issue}"


def _stage_rocq_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "init-scoping-verified", ignore=STAGING_IGNORE)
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
        image=INIT_SCOPING_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/init-scoping-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/init-scoping-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="init-scoping-verified-rocq",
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
    stage = tmp_path / "work"
    shutil.copytree(PROTO_ROOT, stage / "init-scoping-verified", ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/init-scoping-verified/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="init-scoping-verified-diff",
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
