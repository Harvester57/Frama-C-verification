"""Host unit tests and Docker integration tests for logic-eval-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_LOGIC_EVAL_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "logic_eval_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "logic_eval_core_rocq.mli"

BRIDGE_FILE = "LogicCompCertBridge.v"
API_FILE = "LogicEvalApi.v"

# Files whose theorems never use a CompCert parameter.
CORE_FILES: tuple[str, ...] = (
    "LogicTypes.v",
    "MemPredicates.v",
    "EvalTerms.v",
    "SpecTransfer.v",
    "UpstreamModels.v",
    API_FILE,
    "NegativeWitnesses.v",
)

LOGIC_EVAL_V_FILES: tuple[str, ...] = (
    "LogicTypes.v",
    "MemPredicates.v",
    "EvalTerms.v",
    "SpecTransfer.v",
    "UpstreamModels.v",
    API_FILE,
    BRIDGE_FILE,
    "NegativeWitnesses.v",
    "Extract.v",
)

MAX_V_FILE_LINES = 1500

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

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = (
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
)

# Stem of each confirmed live defect and its issue on Harvester57/Frama-C-verification.
LIVE_DEFECTS: tuple[tuple[str, int], ...] = (
    ("bnot_unsigned_etype", 82),
    ("nexists_positive_reduce", 83),
    ("not_aligned_reduce", 84),
    ("subset_maybe_empty", 85),
    ("not_initialized_aggregate", 86),
    ("bool_cast_noop", 87),
    ("block_length_etype_crash", 88),
    ("float_to_int_cast_range", 89),
    ("integer_var_real_narrow_crash", 90),
    ("valid_const_empty", 91),
    ("valid_label_ignored", 92),
    ("inactive_behavior_invalid", 93),
    ("comprehension_under_separated", 94),
)

CRASH_STEMS: tuple[str, ...] = ("block_length_etype_crash", "integer_var_real_narrow_crash")

# Operations that have an [_upstream] transcription next to the verified one.
UPSTREAM_OPS: tuple[str, ...] = (
    "api_eval_term_upstream",
    "api_eval_pred_upstream",
    "api_reduce_nexists_upstream",
    "api_reduce_aligned_upstream",
    "api_subset_upstream",
    "api_comprehension_upstream",
    "api_reduce_not_initialized_upstream",
    "api_cast_bool_upstream",
    "api_block_length_etype_upstream",
    "api_cast_f2i_upstream",
    "api_narrow_by_real_upstream",
    "api_valid_const_upstream",
    "api_valid_at_upstream",
    "api_behavior_clause_upstream",
)

# Pruning stubs of Extract.v for standard-library helpers the model never calls.
INEXACT_EXTRACTION_STUBS: tuple[str, ...] = (
    "(fun _ -> false)",
    "(fun a -> (a, a))",
    "(fun _ x _ -> x)",
    "(fun _ -> Zarith_shim.z_zero)",
    "(fun _ -> 0)",
    "(fun _ _ p -> p)",
    "(fun _ a b -> Zarith_shim.z_gcd a b)",
)

EXPECTED_API_OPS = 64
EXPECTED_SNIPPETS = 60

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile(
    "["
    + chr(0x1F300)
    + "-"
    + chr(0x1FAFF)
    + chr(0x2600)
    + "-"
    + chr(0x27BF)
    + chr(0x1F1E0)
    + "-"
    + chr(0x1F1FF)
    + chr(0xFE0F)
    + "]"
)

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
LOGIC_EVAL_ROCQ_IMAGE = "logic-eval-rocq:local"
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 3600
DOCKER_CP_ATTEMPTS = 3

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
    """Remove (* ... *) nested comments from OCaml or Rocq source, keeping line breaks."""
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


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def _theorems(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _strip_comments(_read(ROCQ_DIR / name)), re.M)


def _api_definitions() -> list[str]:
    return re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", _read(ROCQ_DIR / API_FILE), re.M)


def _witness_entries() -> list[tuple[str, str, str, str]]:
    return re.findall(
        r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
        _read(ROCQ_DIR / "NegativeWitnesses.v"),
        re.M,
    )


def _load_rocq_report() -> dict[str, Any]:
    data = json.loads(_read(ROCQ_DIR / "rocq_report.json"))
    assert isinstance(data, dict)
    return data


def _load_diff_report() -> dict[str, Any]:
    data = json.loads(_read(DIFF_DIR / "diff_report.json"))
    assert isinstance(data, dict)
    return data


def _docker(args: list[str], *, timeout: int, check: bool) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["docker", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=check,
    )


def _docker_cp(src: str, dst: str, *, timeout: int) -> None:
    last: subprocess.CompletedProcess[str] | None = None
    for _ in range(DOCKER_CP_ATTEMPTS):
        last = _docker(["cp", src, dst], timeout=timeout, check=False)
        if last.returncode == 0:
            return
    assert last is not None
    raise AssertionError(f"docker cp {src} {dst} failed: {last.stderr}")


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
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    name = f"{name_prefix}-{os.getpid()}-{uuid.uuid4().hex[:12]}"
    create_args = ["create", "--network=none", "--name", name]
    if entrypoint is not None:
        create_args.extend(["--entrypoint", entrypoint])
    create_args.append(image)
    create_args.extend(command)

    created = _docker(create_args, timeout=60, check=True)
    cid = created.stdout.strip()
    try:
        _docker_cp(f"{copy_src}/.", f"{cid}:{container_src}", timeout=300)
        proc = _docker(["start", "-a", cid], timeout=timeout, check=False)
        if proc.returncode == 0:
            _docker_cp(f"{cid}:{container_out}", str(host_out), timeout=60)
        return proc
    finally:
        _docker(["rm", "-f", cid], timeout=60, check=False)


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
    """Validate the invariants of logic-eval-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["tool"] == "rocq"
    assert rdata["status"] == "passed"
    assert rdata["gates"] == list(GATE_NAMES)
    assert rdata["gates_passed"] == len(GATE_NAMES) == 6
    assert rdata["ocaml_version"] == "5.5.2"
    assert "9.2" in rdata["rocq_version"]
    assert rdata["admitted_count"] == 0
    for flag in (
        "zero_custom_axioms",
        "zero_compcert_parameters_core",
        "zero_obj_magic",
        "zero_assert_false",
        "zero_physical_equality",
        "zero_mutable_refs",
        "shim_identical_to_fval",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rdata[flag] is True, f"rocq_report.json: {flag} is not true"
    assert rdata["floating_point_shims_extracted"] is False
    assert rdata["unexpected_axioms"] == []
    assert rdata["exported_operations_count"] == EXPECTED_API_OPS
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)

    theorems_by_file = rdata["theorems_by_file"]
    assert sorted(theorems_by_file) == sorted(LOGIC_EVAL_V_FILES)
    assert theorems_by_file["Extract.v"] == 0
    assert rdata["theorem_count"] == sum(theorems_by_file.values()) == rdata["assumptions_checked"]
    assert rdata["total_proved_statements"] == rdata["theorem_count"] + rdata["lemma_count"]
    assert (
        rdata["closed_under_global_context_count"]
        + rdata["stdlib_reals_only_count"]
        + rdata["stdlib_reals_and_compcert_count"]
        == rdata["assumptions_checked"]
    )
    for thm in rdata["stdlib_reals_and_compcert_theorems"]:
        assert thm.startswith("LogicCompCertBridge."), thm
    for name in CORE_FILES:
        counts = rdata["assumption_class_counts_by_file"][name]
        assert counts["reals"] == 0 and counts["reals_compcert"] == 0, name
        assert rdata["assumption_file_max_class"][name] == "closed", name
    assert rdata["assumption_file_max_class"][BRIDGE_FILE] == "reals_compcert"

    assert rdata["negative_witness_count"] == len(LIVE_DEFECTS)
    assert rdata["negative_witness_ids_by_class"]["bug"] == sorted(f"bug_{stem}" for stem, _ in LIVE_DEFECTS)
    for witness in rdata["negative_witnesses"]:
        assert witness["classification"] == "bug"
        assert witness["live_status"] == "confirmed_live", witness["id"]
        assert witness["diff_report_id"] == f"live_{witness['stem']}"
        assert witness["refutations"] == [f"refute_{witness['stem']}"]
        assert witness["fixed_theorems"] == [f"fixed_{witness['stem']}_satisfies_spec"]
    assert rdata["notes"] == []
    assert rdata["diff_report"]["present"] is True and rdata["diff_report"]["status"] == "passed"

    bridge = rdata["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_clight_bigstep"
    assert bridge["bridge_theorem_count"] == theorems_by_file[BRIDGE_FILE]
    assert bridge["theorems_naming_exec_stmt_in_statement"], "no bridge theorem names exec_stmt"
    assert bridge["zero_custom_axioms"] is True
    assert rdata["composition"]["sibling_theories"] == list(SIBLING_THEORIES)
    assert rdata["extracted_files"] == [
        "extracted/logic_eval_core_rocq.ml",
        "extracted/logic_eval_core_rocq.mli",
        "zarith_shim.ml",
    ]


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the invariants of logic-eval-verified/diff/diff_report.json."""
    assert data["status"] == "passed"
    assert data["frama_c_version"].startswith("34.0~beta")
    assert data["oracle_lines"] > 6000
    part_a = data["part_a_c99_oracle"]
    assert part_a["builds"] == ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0"]
    assert part_a["byte_identical"] is True and part_a["asan_ubsan_clean"] is True

    defects = data["live_defects"]
    assert [d["id"] for d in defects] == [f"live_{stem}" for stem, _ in LIVE_DEFECTS]
    for defect, (stem, issue) in zip(defects, LIVE_DEFECTS, strict=True):
        assert defect["issue"] == issue
        assert defect["file"] == f"repro_{stem}.c"
        assert defect["reproduced_on_live_frama_c"] is True, stem
        assert defect["concrete_gcc_clang_agree"] is True, stem
        assert defect["failure_class"] == ("crash" if stem in CRASH_STEMS else "soundness")
        assert (defect["frama_c_exit_code"] != 0) == (stem in CRASH_STEMS), stem

    snippets = data["part_c_snippets"]
    assert [entry["run"] for entry in snippets] == ["def", "prec"]
    for entry in snippets:
        assert entry["snippets"] == EXPECTED_SNIPPETS
        assert entry["checks"] == 4 * EXPECTED_SNIPPETS
        assert entry["timeouts"] == 0
        assert entry["unsound"] == 0 and entry["unsound_snippets"] == [], entry["run"]
        assert 0 < entry["checks_proved_valid"] <= entry["checks"]

    part_d = data["part_d_installed_ival"]
    assert part_d["status"] == "passed"
    assert part_d["extracted_against_installed_checks"] > 0
    assert part_d["extracted_against_installed_failures"] == 0
    laws = {k: v for k, v in part_d.items() if isinstance(v, bool)}
    assert len(laws) == 10
    assert all(laws.values()), laws

    part_e = data["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    assert part_e["oracle_lines_replayed"] == data["oracle_lines"]
    for counter in (
        "malformed_lines",
        "concrete_failures",
        "abstract_term_failures",
        "status_failures",
        "reduction_failures",
    ):
        assert part_e[counter] == 0, f"part_e_extracted_core: {counter} is not 0"
    for counter in (
        "concrete_checks",
        "abstract_term_answers",
        "status_decided",
        "reduction_checks",
        "wrong_polarity_reductions_caught",
        "unsigned_bnot_upstream_caught",
        "valid_lines",
        "separated_lines",
    ):
        assert part_e[counter] > 0, f"part_e_extracted_core: {counter} is 0"
    assert part_e["mutants_caught"] is True
    assert all(part_e["transfer_checks"].values()), part_e["transfer_checks"]
    replays = part_e["witness_replays"]
    assert [entry["id"] for entry in replays] == [f"live_{stem}" for stem, _ in LIVE_DEFECTS]
    for entry in replays:
        assert entry["upstream_model_reproduces"] is True, entry["id"]
        assert entry["verified_function_fixed"] is True, entry["id"]


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    required = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "zarith_shim.ml",
        EXTRACTED_ML,
        EXTRACTED_MLI,
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "c99_logic_eval_oracle.c",
        DIFF_DIR / "diff_report.json",
        PLAN_DOC,
    ]
    missing = [str(p.relative_to(REPO_ROOT)) for p in required if not p.is_file()]
    assert not missing, f"Missing files: {missing}"
    assert sorted(p.name for p in ROCQ_DIR.glob("*.v")) == sorted(LOGIC_EVAL_V_FILES)
    assert sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir()) == [
        "logic_eval_core_rocq.ml",
        "logic_eval_core_rocq.mli",
    ]
    # No floating-point operation is extracted: the float shims are not copied.
    assert not (ROCQ_DIR / "float_shim.ml").exists()
    assert not (ROCQ_DIR / "float_shim_stubs.c").exists()


@pytest.mark.unit
def test_rocq_modules_stay_small() -> None:
    for name in LOGIC_EVAL_V_FILES:
        lines = len(_read(ROCQ_DIR / name).splitlines())
        assert lines < MAX_V_FILE_LINES, f"{name} has {lines} lines"


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    bad_suffixes = (
        ".lia.cache",
        ".nia.cache",
        ".nra.cache",
        ".vo",
        ".vos",
        ".vok",
        ".glob",
        ".aux",
        ".cmi",
        ".cmx",
        ".o",
    )
    bad = [
        str(p.relative_to(REPO_ROOT))
        for p in PROTO_ROOT.rglob("*")
        if p.name.endswith(bad_suffixes) or p.name == "_build"
    ]
    assert not bad, f"Build or cache files in the source tree: {bad}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    bridge = _strip_comments(_read(ROCQ_DIR / BRIDGE_FILE))
    for module in ("Integers", "Values", "Memory", "Ctypes", "Cop", "Clight", "ClightBigstep"):
        assert re.search(rf"\b{module}\b", bridge), f"{BRIDGE_FILE} does not import {module}"
    assert "From compcert.cfrontend Require Import" in bridge
    assert "exec_stmt" in bridge and "Mem.mem" in bridge
    for name in CORE_FILES:
        text = _strip_comments(_read(ROCQ_DIR / name))
        assert "compcert" not in text, f"{name} must not depend on CompCert"
    for name in LOGIC_EVAL_V_FILES:
        text = _strip_comments(_read(ROCQ_DIR / name))
        assert not re.search(r"^\s*(Module|Inductive|Record|Definition)\s+(Mem|Int|Ptrofs|Val)\b", text, re.M), name


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    dune = _read(ROCQ_DIR / "dune")
    assert "(name LogicEvalVerified)" in dune
    match = re.search(r"\(theories\s+([^)]*)\)", dune)
    assert match is not None
    theories = match.group(1).split()
    assert theories == ["Stdlib", "Flocq", "compcert", *SIBLING_THEORIES]
    for domain in SIBLING_DOMAINS:
        assert (REPO_ROOT / domain / "rocq" / "dune").is_file(), domain


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    ours = (ROCQ_DIR / "zarith_shim.ml").read_bytes()
    theirs = (REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    assert ours == theirs, "zarith_shim.ml must be byte-identical to fval-verified/rocq/zarith_shim.ml"
    assert "Float_shim" not in _read(EXTRACTED_ML)
    assert "Float_shim" not in _read(ROCQ_DIR / "Extract.v")


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_model() -> None:
    ours = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    model_df = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in ours and b"LABEL" in model_df
    assert ours.split(b"LABEL", 1)[0] == model_df.split(b"LABEL", 1)[0], (
        "logic-eval-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "model-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )
    assert b"LogicEval_core" in ours.split(b"LABEL", 1)[1]


@pytest.mark.unit
def test_text_files_use_lf_ascii_no_tabs_no_emojis() -> None:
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
    problems: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            problems.append(f"{rel}: CR")
        if any(c > 127 for c in raw):
            problems.append(f"{rel}: non-ASCII")
        if EMOJI_RE.search(raw.decode("utf-8")):
            problems.append(f"{rel}: emoji")
        if path.suffix in {".v", ".md", ".py"} and b"\t" in raw:
            problems.append(f"{rel}: TAB")
    assert not problems, problems


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    pattern = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    hits: list[str] = []
    for name in LOGIC_EVAL_V_FILES:
        text = _strip_comments(_read(ROCQ_DIR / name))
        for lineno, line in enumerate(text.splitlines(), 1):
            if pattern.search(line):
                hits.append(f"{name}:{lineno}: {line.strip()}")
    assert not hits, hits


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract = _strip_comments(_read(ROCQ_DIR / "Extract.v"))
    directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract, re.M)
    assert len(directives) == len(set(directives))
    expected = [f"{name[:-2]}.{thm}" for name in LOGIC_EVAL_V_FILES if name != "Extract.v" for thm in _theorems(name)]
    assert sorted(directives) == sorted(expected)
    assert not _theorems("Extract.v")
    header = _read(ROCQ_DIR / "Extract.v")
    for name in LOGIC_EVAL_V_FILES:
        if name != "Extract.v":
            assert f"{name[:-2]} ({len(_theorems(name))})" in header, name
    assert f"= {len(expected)} theorems." in header


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    ml = _read(EXTRACTED_ML)
    mli = _read(EXTRACTED_MLI)
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    assert "Zarith_shim" in ml
    extract = _read(ROCQ_DIR / "Extract.v")
    for stub in INEXACT_EXTRACTION_STUBS:
        assert f'"{stub}"' in extract, f"Extract.v no longer declares the stub {stub}"
        assert stub not in ml, f"inexact extraction stub {stub} reached the extracted code"


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    defs = _api_definitions()
    assert len(defs) == len(set(defs)) == EXPECTED_API_OPS
    mli_names = re.findall(r"^val\s+(api_\w+)\s*:", _read(EXTRACTED_MLI), re.M)
    assert sorted(mli_names) == sorted(defs)
    extract = _read(ROCQ_DIR / "Extract.v")
    assert re.findall(r"^\s+LogicEvalApi\.(api_\w+)", extract, re.M) == defs
    assert f"(* LOGIC_EVAL_CORE: {EXPECTED_API_OPS} operations. *)" in extract
    verify = _read(ROCQ_DIR / "verify.sh")
    block = re.search(r'LOGIC_EVAL_CORE = """\n(.*?)\n"""\.split\(\)', verify, re.S)
    assert block is not None
    assert block.group(1).split() == defs
    for op in UPSTREAM_OPS:
        assert op in defs, op
        assert op[: -len("_upstream")] in defs, op
    upstream = [d for d in defs if d.endswith("_upstream")]
    assert sorted(upstream) == sorted(UPSTREAM_OPS)
    # No soundness theorem is stated on an upstream transcription.
    for thm in _theorems(API_FILE):
        assert "_upstream" not in thm, thm


@pytest.mark.unit
def test_verify_script_has_six_gates() -> None:
    verify = _read(ROCQ_DIR / "verify.sh")
    for i in range(1, 7):
        assert f'echo "[{i}/6]' in verify
    assert "CURRENT_GATE=6" in verify and "CURRENT_GATE=7" not in verify
    for name in LOGIC_EVAL_V_FILES:
        assert f"  {name}\n" in verify, name
    run_diff = _read(DIFF_DIR / "run_diff.sh")
    for needle in ("gcc clang", "O2 O0", "-fsanitize=address,undefined", "DIFF_STAGE=gen", "DIFF_STAGE=check"):
        assert needle in run_diff, needle
    for script in (ROCQ_DIR / "verify.sh", DIFF_DIR / "run_diff.sh"):
        assert "docker" not in _read(script), f"{script.name} must not start containers"


@pytest.mark.unit
def test_rocq_report_green() -> None:
    _assert_rocq_report_valid(_load_rocq_report())


@pytest.mark.unit
def test_rocq_report_matches_sources() -> None:
    rep = _load_rocq_report()
    for name in LOGIC_EVAL_V_FILES:
        assert rep["theorems_by_file"][name] == len(_theorems(name)), name
        assert rep["rocq_loc_by_file"][name] == len(_read(ROCQ_DIR / name).splitlines()), name
    assert rep["ocaml_loc"]["extracted/logic_eval_core_rocq.ml"] == len(_read(EXTRACTED_ML).splitlines())
    assert rep["exported_operations_count"] == len(_api_definitions())


@pytest.mark.unit
def test_diff_report_green() -> None:
    _assert_diff_report_valid(_load_diff_report())


@pytest.mark.unit
def test_diff_probe_embeds_every_reproducer() -> None:
    probe = _read(DIFF_DIR / "diff_probe.ml")
    stems = re.findall(r'rstem = "([a-z0-9_]+)";', probe)
    issues = [int(n) for n in re.findall(r"rissue = (\d+);", probe)]
    assert stems == [stem for stem, _ in LIVE_DEFECTS]
    assert issues == [issue for _, issue in LIVE_DEFECTS]
    assert probe.count("{|#include <stdio.h>") == len(LIVE_DEFECTS)
    for stem, _ in LIVE_DEFECTS:
        assert f'"live_{stem}"' in probe, stem
    for part in ("Part B", "Part C", "Part D", "Part E"):
        assert part in probe, part


@pytest.mark.unit
def test_witness_catalogue_is_consistent_across_sources() -> None:
    entries = _witness_entries()
    assert [e[0] for e in entries] == [stem for stem, _ in LIVE_DEFECTS]
    thms = _theorems("NegativeWitnesses.v")
    text = _strip_comments(_read(ROCQ_DIR / "NegativeWitnesses.v"))
    for stem, cls, lines, diff_id in entries:
        assert cls == "bug"
        assert diff_id == f"live_{stem}"
        assert re.search(r"(eval_terms|transfer_logic|eval_op|cvalue_forward)\.ml:\d+", lines), lines
        assert f"refute_{stem}" in thms
        assert f"fixed_{stem}_satisfies_spec" in thms
        statement = re.search(rf"Theorem\s+refute_{stem}\s*:\s*(\S)", text)
        assert statement is not None and statement.group(1) == "~", stem
    upstream_models = _strip_comments(_read(ROCQ_DIR / "UpstreamModels.v"))
    for thm in _theorems("UpstreamModels.v"):
        assert thm.endswith("_sound"), thm
    assert not re.search(r"Theorem\s+\w*_upstream\w*", upstream_models)


@pytest.mark.unit
def test_docs_figures_match_reports() -> None:
    rep = _load_rocq_report()
    diff = _load_diff_report()
    part_e = diff["part_e_extracted_core"]
    readme = _read(PROTO_ROOT / "README.md")
    tcb = _read(PROTO_ROOT / "TCB_AUDIT.md")
    plan = _read(PLAN_DOC)
    figures = [
        f"{rep['theorem_count']} theorems",
        f"{rep['lemma_count']} lemmas",
        f"{rep['exported_operations_count']} operations",
        f"{rep['closed_under_global_context_count']} closed under the global context",
        f"{diff['oracle_lines']} oracle lines",
        f"{part_e['concrete_checks']} concrete checks",
        f"{len(LIVE_DEFECTS)} live defects",
        f"{EXPECTED_SNIPPETS} snippets",
    ]
    for figure in figures:
        assert figure in readme, f"README.md does not state: {figure}"
        assert figure in plan, f"plan does not state: {figure}"
    assert f"{rep['rocq_loc_total']} lines" in readme
    assert f"{rep['rocq_loc_total']} lines" in plan
    for stem, issue in LIVE_DEFECTS:
        link = f"https://github.com/Harvester57/Frama-C-verification/issues/{issue}"
        assert link in readme, stem
        assert f"`{stem}`" in readme and f"`{stem}`" in plan, stem
    assert "no upstream bug report is created in this repository" in readme
    for needle in ("match_validity", "mem_view", "zarith_shim.ml", "Events.external_functions_sem"):
        assert needle in tcb, needle


@pytest.mark.unit
def test_plan_is_marked_completed() -> None:
    plan = _read(PLAN_DOC)
    assert "Status: COMPLETED" in plan
    assert "claude/logic-eval-verified" in plan
    assert "Deviations" in plan


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_path in MARKDOWN_DOCS:
        assert md_path.is_file(), f"Missing {md_path}"
        text = _read(md_path)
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


def _stage_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "logic-eval-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=LOGIC_EVAL_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/logic-eval-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/logic-eval-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="logic-eval-verified-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert "VERIFY PASSED: 6/6 gates." in proc.stdout
    rep = json.loads(_read(out_file))
    _assert_rocq_report_valid(rep)
    checked_in = _load_rocq_report()
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "logic-eval-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/src",
        container_out="/tmp/work/diff/diff_report.json",
        host_out=out_file,
        name_prefix="logic-eval-verified-diff",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"diff/run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    rep = json.loads(_read(out_file))
    _assert_diff_report_valid(rep)
    assert rep == _load_diff_report(), "Regenerated diff_report.json differs from the checked-in report"
