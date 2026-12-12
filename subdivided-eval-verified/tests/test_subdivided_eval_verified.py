"""Host unit tests and Docker integration tests for subdivided-eval-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_SUBDIVIDED_EVAL_VERIFIED.md"

SUBDIV_V_FILES: tuple[str, ...] = (
    "SubdivSplit.v",
    "SubdivEval.v",
    "SubdivApi.v",
    "SubdivCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
    "engine-verified",
)

SIBLING_THEORIES: tuple[str, ...] = (
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
    "EngineVerified",
)

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

CONFIRMED_BUG_IDS: tuple[str, ...] = ("bug_subdiv_volatile_lvalue_unsound",)

GATING_CATEGORIES: frozenset[str] = frozenset({"soundness", "crash", "precision_defect"})

UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = (
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
)

ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
SUBDIV_ROCQ_IMAGE = "subdivided-eval-rocq:local"
ROCQ_VERIFY_TIMEOUT = 3600
DIFF_RUN_TIMEOUT = 1800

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


def _strip_ocaml_comments(src: str) -> str:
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


def _strip_rocq_comments(src: str) -> str:
    """Remove (* ... *) nested comments from Rocq (.v) source."""
    return _strip_ocaml_comments(src)


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _line_count(path: Path) -> int:
    return path.read_bytes().count(b"\n")


def _mli_api_values() -> list[str]:
    mli = (ROCQ_DIR / "extracted" / "subdivided_eval_rocq.mli").read_text(encoding="utf-8")
    return [op for op in re.findall(r"^val (api_[A-Za-z0-9_]+)\s*:", mli, re.M) if op != "api_exported_ops"]


def _decode_extracted_positive(expr: str) -> int:
    """Evaluate a Zarith_shim binary-positive literal (z_2p / z_2p1 / z_one nesting)."""
    tokens = re.findall(r"Zarith_shim\.(z_2p1|z_2p|z_one|z_zero)\b", expr)
    assert tokens, f"No Zarith_shim literal found in {expr!r}"
    assert tokens[-1] in ("z_one", "z_zero"), f"Literal must end with z_one/z_zero: {tokens}"
    value = 1 if tokens[-1] == "z_one" else 0
    for tok in reversed(tokens[:-1]):
        value = 2 * value + (1 if tok == "z_2p1" else 0)
    return value


def _extracted_api_exported_ops() -> int:
    ml = (ROCQ_DIR / "extracted" / "subdivided_eval_rocq.ml").read_text(encoding="utf-8")
    m = re.search(r"^let api_exported_ops\s*=(.*?)(?=^let |\Z)", ml, re.M | re.S)
    assert m, "subdivided_eval_rocq.ml does not define api_exported_ops"
    return _decode_extracted_positive(m.group(1))


def _oracle_program_count() -> int:
    src = (DIFF_DIR / "c99_subdiv_oracle.c").read_text(encoding="utf-8")
    begins = re.findall(r"^/\* PROG-BEGIN id=(\d+) name=[A-Za-z0-9_]+ \*/$", src, re.M)
    ends = re.findall(r"^/\* PROG-END id=(\d+) \*/$", src, re.M)
    assert begins == ends, "PROG-BEGIN / PROG-END markers of c99_subdiv_oracle.c do not pair up"
    assert [int(i) for i in begins] == list(range(1, len(begins) + 1)), "program ids must be consecutive from 1"
    return len(begins)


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
    """Validate all mandatory invariants of subdivided-eval-verified/rocq/rocq_report.json."""
    assert rdata["track"] == "B"
    assert rdata["status"] == "passed"
    assert rdata["gates_passed"] == len(rdata["gates"]) == 6
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["extraction_identical_to_committed"] is True
    assert rdata["smoke_test_ok"] is True
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert isinstance(theorems_by_file, dict) and isinstance(lemmas_by_file, dict)
    assert sorted(theorems_by_file) == sorted(SUBDIV_V_FILES)
    assert sorted(lemmas_by_file) == sorted(SUBDIV_V_FILES)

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
    assert closed + reals + reals_compcert == checked

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, dict)
    assert sorted(witnesses) == sorted(CONFIRMED_BUG_IDS)
    for name, status in witnesses.items():
        assert status == "refuted", f"Negative witness {name} was not refuted (status={status!r})"

    composition = rdata["composition"]
    assert isinstance(composition, dict)
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)


def _assert_catalog_entries(
    entries: list[dict[str, Any]],
    prefix: str,
    classes: set[str],
    categories: set[str],
) -> None:
    ids = [entry["bug_id"] for entry in entries]
    assert len(set(ids)) == len(ids), f"Duplicate catalog ids: {ids}"
    for entry in entries:
        bug_id = entry["bug_id"]
        assert bug_id.startswith(prefix), f"{bug_id} must start with {prefix!r}"
        assert entry["class"] in classes, f"{bug_id} has class {entry['class']}"
        assert entry["category"] in categories, f"{bug_id} has category {entry['category']}"
        assert entry["part"] in {"A", "B", "C", "D"}, f"{bug_id} has part {entry['part']}"
        assert entry["subdiv_core_sound"] is True, f"{bug_id}: SubdividedEval_core not sound"
        assert entry["reproduced_live"] is True, f"{bug_id}: not reproduced live"
        assert isinstance(entry["attributed_events"], int) and entry["attributed_events"] >= 0
        for key in ("location", "description", "reproducer", "framac_out", "expected", "subdiv_core_out"):
            assert isinstance(entry[key], str) and entry[key], f"{bug_id}: empty {key}"


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    """Validate the mandatory invariants of subdivided-eval-verified/diff/diff_report.json."""
    assert data["schema_version"] == 1
    assert data["status"] == "passed"
    assert data["passed"] is True
    assert data["frama_c_version"] == "35.0~~dev"
    assert data["ocaml_version"] == "5.5.2"
    assert data["subdiv_core_failure_samples"] == []
    assert data["framac_unexplained_samples"] == []

    config = data["config"]
    assert config["subdivide_levels"] == [0, 2, 4, 16, 64, 256]
    assert config["eva_analyses"] == 2 * len(config["subdivide_levels"])
    assert "ubsan+asan" in config["snippet_sanitizers"]

    oracle = data["oracle"]
    part_a = data["part_a_subdiv_api"]
    part_b = data["part_b_oracle_programs"]
    part_c = data["part_c_snippets"]
    part_d = data["part_d_reproducers"]
    for section in (oracle, part_a, part_b, part_c, part_d):
        assert isinstance(section, dict)

    assert part_a["cases"] > 0
    assert part_a["subdiv_core"]["soundness_failures"] == 0
    assert part_a["subdiv_core"]["crashes"] == 0

    programs = _oracle_program_count()
    assert oracle["programs"] == programs
    assert part_b["programs"] == programs
    assert part_b["records"] == oracle["records"]
    assert part_b["framac"]["soundness_failures"] == 0
    assert part_b["framac"]["crashes"] == 0
    assert part_b["framac"]["checks"] >= 20000
    assert len(part_b["by_subdiv_level"]) == len(config["subdivide_levels"])
    assert any(row["tighter_than_baseline"] > 0 for row in part_b["by_subdiv_level"])

    assert part_c["snippets"] == oracle["snippets"]
    assert part_c["runs"] == oracle["snippet_records"]
    assert part_c["framac"]["soundness_failures"] == 0
    assert part_c["framac"]["crashes"] == 0
    assert part_c["framac"]["checks"] >= 5000

    assert part_d["volatile_subdiv_0_captured"] is True
    assert part_d["volatile_subdiv_256_captured"] is True
    assert part_d["subdiv_01_reproduced_live"] is True

    known_bugs = data["known_bugs"]
    _assert_catalog_entries(known_bugs, "bug_", {"known_bug"}, set(GATING_CATEGORIES))
    _assert_catalog_entries(data["design_assumptions"], "design_", {"design"}, {"design"})
    _assert_catalog_entries(data["documented_preconditions"], "precond_", {"precondition"}, {"precondition"})
    _assert_catalog_entries(data["rejected_candidates"], "cand_", {"rejected"}, {"rejected"})
    assert {entry["bug_id"] for entry in known_bugs} == set(CONFIRMED_BUG_IDS)


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in SUBDIV_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/subdivided_eval_rocq.ml",
        "rocq/extracted/subdivided_eval_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_subdiv_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_subdivided_eval_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_SUBDIVIDED_EVAL_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(SUBDIV_V_FILES), f"Unexpected .v file set: {on_disk}"

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name SubdividedEvalVerified)" in dune_src
    assert " ".join(SIBLING_THEORIES) in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob")))
        or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected Rocq cache or build files under subdivided-eval-verified/: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"
    bridge_src = _rocq_source("SubdivCompCertBridge.v")
    assert "From compcert.cfrontend Require Import" in bridge_src
    assert "From compcert.lib Require Import" in bridge_src
    for name in SUBDIV_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr)\b", src, re.M)
        assert not redefined, f"{name} redefines Clight notions: {redefined}"


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file(), f"Missing reference shim: {ref}"
        assert ours.is_file(), f"Missing subdivided-eval-verified shim: {ours}"
        assert ours.read_bytes() == ref.read_bytes(), (
            f"Shim drift: subdivided-eval-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )
    shims = sorted(p.name for p in ROCQ_DIR.iterdir() if p.is_file() and "shim" in p.name)
    assert shims == sorted(SHARED_SHIM_FILES), f"SubdividedEval_core must only ship the three shared shims: {shims}"


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_engine() -> None:
    subdiv_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    engine_df = (REPO_ROOT / "engine-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in subdiv_df and b"LABEL" in engine_df
    assert subdiv_df.split(b"LABEL", 1)[0] == engine_df.split(b"LABEL", 1)[0], (
        "subdivided-eval-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "engine-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )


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
    paths = [ROCQ_DIR / name for name in SUBDIV_V_FILES] + list(MARKDOWN_DOCS)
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
    for name in SUBDIV_V_FILES:
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            for m in forbidden.finditer(line):
                violations.append(f"{name}:{lineno}: {m.group(1)}")
    assert not violations, f"Forbidden Rocq holes / declarations: {violations}"
    for name in SUBDIV_V_FILES:
        src = _rocq_source(name)
        assert not re.search(r"\bProgram\b|\bFunction\b", src), f"{name} uses Program/Function"
        assert "Obj.magic" not in src


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract_src = _rocq_source("Extract.v")
    directives = re.findall(r"^\s*Print Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_src, re.M)
    assert len(directives) == len(set(directives)), "Duplicate Print Assumptions directives"
    theorems = {f"{name[:-2]}.{thm}" for name in SUBDIV_V_FILES for thm in _theorem_names(name)}
    assert theorems, "No Theorem found"
    assert set(directives) == theorems, (
        f"missing: {sorted(theorems - set(directives))}; extra: {sorted(set(directives) - theorems)}"
    )


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    extracted_ml = ROCQ_DIR / "extracted" / "subdivided_eval_rocq.ml"
    extracted_mli = ROCQ_DIR / "extracted" / "subdivided_eval_rocq.mli"
    for path in (extracted_ml, extracted_mli):
        code = _strip_ocaml_comments(path.read_text(encoding="utf-8"))
        assert "Obj.magic" not in code, f"{path.name} must not contain Obj.magic"
        assert "assert false" not in code, f"{path.name} must not contain assert false"
        assert "==" not in code, f"{path.name} must not use physical equality (==)"
        assert ":=" not in code, f"{path.name} must not use mutable assignment (:=)"
        assert not re.search(r"\bref\b", code), f"{path.name} must not use mutable refs"
        assert not re.search(r"\bmutable\b", code), f"{path.name} must not declare mutable fields"
    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    unsafe = sorted(set(re.findall(r"\b(Obj|Unix|Sys|Marshal|Printf|Format|Hashtbl|Array|Bytes)\.", ml_code)))
    assert not unsafe, f"Extracted code references runtime modules outside the pure core: {unsafe}"
    assert "Zarith_shim." in ml_code


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    mli_values = _mli_api_values()
    assert mli_values, "No api_* values found in subdivided_eval_rocq.mli"
    assert len(set(mli_values)) == len(mli_values)

    exported = _extracted_api_exported_ops()
    assert exported > 0

    api_src = _rocq_source("SubdivApi.v")
    m = re.search(r"Definition api_exported_ops\s*:\s*Z\s*:=\s*(\d+)\s*\.", api_src)
    assert m and int(m.group(1)) == exported

    probe_src = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module S = Subdivided_eval_rocq" in probe_src
    assert "S.api_exported_ops" in probe_src

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rdata["exported_operations_count"] == exported
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert int(ddata["config"]["subdiv_core"]["api_exported_ops"]) == exported


@pytest.mark.unit
def test_rocq_report_green() -> None:
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rdata)

    for name in SUBDIV_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name)), f"theorem count drift in {name}"
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name)), f"lemma count drift in {name}"
        assert rdata["rocq_loc_by_file"][name] == _line_count(ROCQ_DIR / name), f"LoC drift in {name}"
    assert rdata["rocq_loc_total"] == sum(rdata["rocq_loc_by_file"].values())
    assert rdata["ocaml_loc"], "rocq_report.json lists no OCaml file"
    for rel, loc in rdata["ocaml_loc"].items():
        assert loc == _line_count(ROCQ_DIR / rel), f"OCaml LoC drift in {rel}"

    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert witness_lines, "NegativeWitnesses.v header lists no WITNESS line"
    assert sorted(witness_lines) == sorted(rdata["negative_witnesses"])
    assert all(k == v for k, v in witness_lines.items())


@pytest.mark.unit
def test_diff_report_green() -> None:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)
    assert data["seed"] == 42
    assert data["random_cases"] == 120
    assert data["oracle"]["programs"] == 40
    assert data["oracle"]["records"] >= 3000
    assert data["oracle"]["snippet_records"] >= 1000


@pytest.mark.unit
def test_bug_ids_match_negative_witnesses() -> None:
    ddata = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    bug_ids = {entry["bug_id"] for entry in ddata["known_bugs"]}
    assert bug_ids == set(CONFIRMED_BUG_IDS)
    other_ids = [
        entry["bug_id"]
        for key in ("design_assumptions", "documented_preconditions", "rejected_candidates")
        for entry in ddata[key]
    ]
    assert not [bug_id for bug_id in other_ids if bug_id.startswith("bug_")], "bug_ ids belong to known_bugs only"
    assert len(set(other_ids) | bug_ids) == len(other_ids) + len(bug_ids), "catalog ids must be unique"

    nw_raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    witness_lines = dict(re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M))
    assert set(witness_lines) == bug_ids, "WITNESS lines of NegativeWitnesses.v must be the known_bugs ids"
    assert set(witness_lines.values()) == bug_ids

    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert bug_ids == set(rdata["negative_witnesses"])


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


def _stage_subdiv_workspace(stage_repo: Path) -> None:
    shutil.copytree(PROTO_ROOT, stage_repo / "subdivided-eval-verified", ignore=STAGING_IGNORE)
    for domain in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / domain / "rocq", stage_repo / domain / "rocq", ignore=STAGING_IGNORE)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    _stage_subdiv_workspace(stage_repo)
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image=SUBDIV_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && cd /tmp/work/subdivided-eval-verified/rocq && bash verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/subdivided-eval-verified/rocq/rocq_report.json",
        host_out=out_file,
        name_prefix="subdivided-eval-rocq",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rep)

    checked_in = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    volatile = {"build_time_seconds"}
    drift = sorted(k for k in set(rep) | set(checked_in) if k not in volatile and rep.get(k) != checked_in.get(k))
    assert not drift, f"Regenerated rocq_report.json differs from the checked-in report on: {drift}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "subdivided-eval-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && bash /tmp/work/diff/run_diff.sh"],
        copy_src=stage,
        container_src="/tmp/src",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        name_prefix="subdivided-eval-diff",
        env={"DIFF_OUT": "/tmp/diff_report.json", "DIFF_SEED": "42"},
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_diff_report_valid(data)

    checked_in = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    for key in ("seed", "random_cases", "oracle"):
        assert data[key] == checked_in[key], f"Regenerated diff_report.json differs on {key}"
    for key in ("known_bugs", "design_assumptions", "documented_preconditions", "rejected_candidates"):
        assert [e["bug_id"] for e in data[key]] == [e["bug_id"] for e in checked_in[key]], f"catalog drift in {key}"
    rdata = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert {entry["bug_id"] for entry in data["known_bugs"]} == set(rdata["negative_witnesses"])
