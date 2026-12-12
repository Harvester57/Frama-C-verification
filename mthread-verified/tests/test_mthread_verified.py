"""Host unit tests and offline Docker integration tests for mthread-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_MTHREAD_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "mthread_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "mthread_core_rocq.mli"

MTHREAD_V_FILES: tuple[str, ...] = (
    "MthreadTypes.v",
    "LocksetDomain.v",
    "Interferences.v",
    "MthreadFixpoint.v",
    "MthreadApi.v",
    "MthreadCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

BRIDGE_FILE = "MthreadCompCertBridge.v"

CORE_FILES: tuple[str, ...] = (
    "MthreadTypes.v",
    "LocksetDomain.v",
    "Interferences.v",
    "MthreadFixpoint.v",
    "MthreadApi.v",
    "NegativeWitnesses.v",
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

SHARED_SHIM_FILES: tuple[str, ...] = ("zarith_shim.ml",)

GATE_NAMES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

CONFIRMED_LIVE_DEFECT_IDS: tuple[str, ...] = (
    "live_weak_update_strong_lock_suspend",
    "live_unlock_error_keeps_locked",
    "live_self_replicated_thread_no_interference",
    "live_interference_is_included_ignores_access",
    "live_write_only_shared_var_dropped",
    "live_local_stack_ptr_shared_ignored",
    "live_unlock_missing_domain_interference_injection",
    "live_cfg_context_state_after_hides_call_arg_race",
    "live_imprecise_thread_create_start_ignored",
)

GITHUB_ISSUES: tuple[int, ...] = (95, 96, 97, 98, 99, 100, 101, 102, 103)

WITNESS_CATALOGUE: dict[str, tuple[str, str, str | None]] = {
    "weak_update_strong_lock_suspend": (
        "bug",
        "mt_register.ml:83-98,194-202,256",
        "live_weak_update_strong_lock_suspend",
    ),
    "unlock_error_keeps_locked": (
        "bug",
        "mt_domain.ml:269-270,mt_analysis_hooks.ml:676-696",
        "live_unlock_error_keeps_locked",
    ),
    "self_replicated_thread_no_interference": (
        "bug",
        "interferences.ml:307-318,mt_shared_vars.ml:559-568",
        "live_self_replicated_thread_no_interference",
    ),
    "interference_is_included_ignores_access": (
        "bug",
        "interferences.ml:42-43,131-132,228-237",
        "live_interference_is_included_ignores_access",
    ),
    "write_only_shared_var_dropped": (
        "bug",
        "mt_shared_vars.ml:587-591,mt_analysis_fixpoint.ml:164-183",
        "live_write_only_shared_var_dropped",
    ),
    "local_stack_ptr_shared_ignored": (
        "bug",
        "interferences.ml:358,mt_shared_vars.ml:46,77",
        "live_local_stack_ptr_shared_ignored",
    ),
    "unlock_missing_domain_interference_injection": (
        "bug",
        "interferences.ml:356-381,mt_analysis_hooks.ml:692",
        "live_unlock_missing_domain_interference_injection",
    ),
    "cfg_context_state_after_hides_call_arg_race": (
        "bug",
        "mt_cfg.ml:832-848",
        "live_cfg_context_state_after_hides_call_arg_race",
    ),
    "imprecise_thread_create_start_ignored": (
        "bug",
        "mt_analysis_hooks.ml:383,445",
        "live_imprecise_thread_create_start_ignored",
    ),
    "narrow_overapprox_not_glb": ("design", "mt_register.ml:114-120", None),
    "widen_builtins_results_join": ("design", "mt_domain.ml:183-189", None),
}

WITNESS_CLASSES: frozenset[str] = frozenset({"bug", "design", "precond", "cand"})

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

MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
MTHREAD_ROCQ_IMAGE = "mthread-rocq:local"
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


def _rocq_source(name: str) -> str:
    return _strip_ocaml_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_rocq_report() -> dict[str, Any]:
    data = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _load_diff_report() -> dict[str, Any]:
    data = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _mli_api_values() -> list[str]:
    mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    return re.findall(r"^val\s+(api_[A-Za-z0-9_]+)\s*:", mli, re.M)


def _api_v_defs() -> list[str]:
    src = _rocq_source("MthreadApi.v")
    return re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", src, re.M)


def _witness_lines() -> dict[str, tuple[str, str, str | None]]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    found = re.findall(r"^\s*WITNESS\s+stem=(\S+)\s+class=(\S+)\s+lines=(\S+)\s+diff=(\S+)\s*$", raw, re.M)
    assert len(found) == len(re.findall(r"^\s*WITNESS\b", raw, re.M)), "malformed WITNESS line"
    stems = [stem for stem, _, _, _ in found]
    assert len(set(stems)) == len(stems), f"duplicate WITNESS stems: {stems}"
    return {stem: (cls, lines, None if diff == "none" else diff) for stem, cls, lines, diff in found}


def _docker(args: list[str], *, timeout: int, check: bool) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["docker", *args], capture_output=True, text=True, encoding="utf-8", check=check, timeout=timeout
    )


def _docker_cp(src: str, dst: str, *, timeout: int) -> None:
    last: subprocess.CompletedProcess[str] | None = None
    for _ in range(DOCKER_CP_ATTEMPTS):
        last = _docker(["cp", src, dst], timeout=timeout, check=False)
        if last.returncode == 0:
            return
    assert last is not None
    raise AssertionError(f"docker cp {src} {dst} failed {DOCKER_CP_ATTEMPTS} times:\n{last.stdout}\n{last.stderr}")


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
        _docker_cp(str(copy_src), f"{cid}:{container_src}", timeout=300)
        proc = _docker(["start", "-a", cid], timeout=timeout, check=False)
        if proc.returncode == 0:
            _docker_cp(f"{cid}:{container_out}", str(host_out), timeout=60)
        return proc
    finally:
        _docker(["rm", "-f", cid], timeout=60, check=False)


def _assert_rocq_report_valid(rdata: dict[str, Any]) -> None:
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
        "shims_identical_to_fval",
        "extraction_identical_to_committed",
        "ocaml_compile_ok",
        "signature_check_ok",
        "smoke_test_ok",
    ):
        assert rdata[flag] is True, f"rocq_report.json: {flag} is not true"
    assert rdata["unexpected_axioms"] == []
    assert rdata["exported_operations_count"] == 111
    assert sorted(rdata["allowed_stdlib_reals_axioms"]) == sorted(ALLOWED_REALS_AXIOMS)
    assert sorted(rdata["upstream_compcert_parameters"]) == sorted(UPSTREAM_COMPCERT_PARAMETERS)

    theorems_by_file = rdata["theorems_by_file"]
    lemmas_by_file = rdata["lemmas_by_file"]
    assert sorted(theorems_by_file) == sorted(MTHREAD_V_FILES)
    assert sorted(lemmas_by_file) == sorted(MTHREAD_V_FILES)

    theorem_count = rdata["theorem_count"]
    lemma_count = rdata["lemma_count"]
    total = rdata["total_proved_statements"]
    checked = rdata["assumptions_checked"]
    closed = rdata["closed_under_global_context_count"]
    reals = rdata["stdlib_reals_only_count"]
    reals_compcert = rdata["stdlib_reals_and_compcert_count"]
    assert theorem_count == sum(theorems_by_file.values())
    assert lemma_count == sum(lemmas_by_file.values())
    assert total == theorem_count + lemma_count
    assert checked == theorem_count
    assert closed + reals + reals_compcert == checked

    max_class = rdata["assumption_file_max_class"]
    by_file = rdata["assumption_class_counts_by_file"]
    for name in CORE_FILES:
        assert max_class[name] == "closed", f"{name} must be strictly closed"
        assert by_file[name]["reals"] == 0
        assert by_file[name]["reals_compcert"] == 0
        assert by_file[name]["closed"] == theorems_by_file[name]
    assert max_class[BRIDGE_FILE] == "reals_compcert"
    assert sum(by_file[BRIDGE_FILE].values()) == theorems_by_file[BRIDGE_FILE]

    witnesses = rdata["negative_witnesses"]
    assert rdata["negative_witness_count"] == len(witnesses) == len(WITNESS_CATALOGUE)
    for entry in witnesses:
        stem = entry["stem"]
        cls, lines, diff_id = WITNESS_CATALOGUE[stem]
        assert entry["classification"] == cls
        assert entry["id"] == f"{cls}_{stem}"
        assert entry["upstream_lines"] == lines
        assert entry["diff_report_id"] == diff_id
        assert entry["refutations"] and entry["fixed_theorems"]
        if cls == "bug":
            assert entry["live_status"] == "confirmed_live"
        else:
            assert entry["live_status"] == "no_diff_report_entry"

    diff_summary = rdata["diff_report"]
    assert diff_summary["present"] is True
    assert diff_summary["status"] == "passed"
    assert diff_summary["oracle_scenarios"] == 60
    assert diff_summary["confirmed_live_ids"] == sorted(CONFIRMED_LIVE_DEFECT_IDS)
    assert rdata["notes"] == []

    cc_bridge = rdata["compcert_bridge"]
    assert cc_bridge["mode"] == "upstream_coq_compcert_3_18_clight_interleaving"
    assert "3.18" in str(cc_bridge["upstream_reference"])
    assert "ClightBigstep" in str(cc_bridge["upstream_reference"])
    assert cc_bridge["zero_custom_axioms"] is True

    composition = rdata["composition"]
    assert composition["sibling_theories"] == list(SIBLING_THEORIES)
    assert composition["external_libraries"] == ["Stdlib", "Flocq", "compcert"]


def _assert_diff_report_valid(data: dict[str, Any]) -> None:
    assert data["status"] == "passed"
    assert data["domain"] == "mthread"
    assert "35.0~~dev" in data["frama_c_version"]
    assert data["oracle_lines"] == 69
    assert data["oracle_scenarios"] == 60

    part_a = data["part_a_c99_oracle"]
    assert part_a["builds"] == ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0"]
    assert part_a["byte_identical"] is True
    assert part_a["asan_ubsan_clean"] is True
    assert part_a["pthreads_witnesses"] == 9
    assert part_a["all_pthreads_witnesses_confirmed"] is True
    assert part_a["interleaving_scenarios"] == 60

    live = data["live_defects"]
    assert [entry["id"] for entry in live] == list(CONFIRMED_LIVE_DEFECT_IDS)
    assert [entry["github_issue"] for entry in live] == list(GITHUB_ISSUES)
    for entry in live:
        assert entry["reproduced_live"] is True, entry["id"]
        assert entry["concrete_pthreads_confirmed"] is True, entry["id"]
        if "control_sound" in entry:
            assert entry["control_sound"] is True, entry["id"]

    part_c = data["part_c_snippets"]
    assert [entry["run"] for entry in part_c] == ["default", "slevel8"]
    for entry in part_c:
        assert entry["snippets"] == 40
        assert entry["timeouts"] == 0
        assert entry["unsound"] == 0 and entry["unsound_snippets"] == []

    part_d = data["part_d_direct_ocaml"]
    assert part_d["status"] == "passed"
    checks = {k: v for k, v in part_d.items() if k != "status"}
    assert len(checks) == 10
    assert all(v is True for v in checks.values()), checks

    part_e = data["part_e_extracted_core"]
    assert part_e["status"] == "passed"
    assert part_e["exported_api_ops"] == 111
    assert part_e["law_checks"] == 86
    assert part_e["law_failures"] == 0
    assert part_e["interleaving_checks"] == 240
    assert part_e["interleaving_failures"] == 0
    assert part_e["no_inject_mutant_caught"] is True
    assert part_e["no_inject_mutant_failures"] > 0
    replays = part_e["witness_replays"]
    assert [entry["id"] for entry in replays] == list(CONFIRMED_LIVE_DEFECT_IDS)
    for entry in replays:
        assert entry["upstream_model_reproduces"] is True, entry["id"]
        assert entry["verified_function_fixed"] is True, entry["id"]


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        *(f"rocq/{name}" for name in MTHREAD_V_FILES),
        *(f"rocq/{name}" for name in SHARED_SHIM_FILES),
        "rocq/extracted/mthread_core_rocq.ml",
        "rocq/extracted/mthread_core_rocq.mli",
        "rocq/verify.sh",
        "rocq/rocq_report.json",
        "diff/c99_mthread_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "diff/diff_report.json",
        "tests/test_mthread_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required files: {missing}"
    assert PLAN_DOC.is_file(), "Missing docs/PLAN_MTHREAD_VERIFIED.md"

    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(MTHREAD_V_FILES), f"Unexpected .v file set: {on_disk}"
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == ["mthread_core_rocq.ml", "mthread_core_rocq.mli"]

    dune_src = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name MthreadVerified)" in dune_src
    assert "(theories Stdlib Flocq compcert " + " ".join(SIBLING_THEORIES) + ")" in dune_src


@pytest.mark.unit
def test_no_solver_cache_or_build_files_anywhere() -> None:
    bad_suffixes = (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".aux")
    ocaml_suffixes = (".cmi", ".cmx", ".cmo", ".o", ".cmxs")
    stray = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(PROTO_ROOT.rglob("*"))
        if (p.is_file() and p.name.endswith(bad_suffixes + ocaml_suffixes)) or (p.is_dir() and p.name == "_build")
    ]
    assert not stray, f"Unexpected cache or build files: {stray}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    mirror_files = [
        p.name
        for p in sorted(ROCQ_DIR.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror|ClightSpec|ClightMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files
    bridge = _rocq_source(BRIDGE_FILE)
    assert re.search(r"From compcert\.cfrontend Require Import[^.]*\bClight\b[^.]*\bClightBigstep\b", bridge)
    assert re.search(r"From compcert\.common Require Import[^.]*\bValues\b[^.]*\bMemory\b", bridge)
    assert re.search(r"From compcert\.lib Require Import[^.]*\bIntegers\b", bridge)
    for name in MTHREAD_V_FILES:
        src = _rocq_source(name)
        redefined = re.findall(
            r"^\s*Inductive\s+(eval_expr|eval_lvalue|exec_stmt|statement|expr|outcome|val)\b", src, re.M
        )
        assert not redefined, f"{name} redefines CompCert notions: {redefined}"
        if name not in (BRIDGE_FILE, "Extract.v"):
            assert "compcert" not in src, f"{name} must not depend on CompCert"


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    imported: set[str] = set()
    for name in MTHREAD_V_FILES:
        imported.update(re.findall(r"^From\s+(\w+Verified)\s+Require", _rocq_source(name), re.M))
    assert imported <= {"MthreadVerified", *SIBLING_THEORIES}, sorted(imported)
    assert {"MthreadVerified", "CvalueVerified", "ModelVerified", "OffsetmapVerified"} <= imported


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for name in SHARED_SHIM_FILES:
        ref = fval_rocq / name
        ours = ROCQ_DIR / name
        assert ref.is_file() and ours.is_file()
        assert ours.read_bytes() == ref.read_bytes()
    assert _load_rocq_report()["shim_sha256"] == {name: _sha256(ROCQ_DIR / name) for name in SHARED_SHIM_FILES}


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_model() -> None:
    ours = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_bytes()
    model_df = (REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq").read_bytes()
    assert b"LABEL" in ours and b"LABEL" in model_df
    assert ours.split(b"LABEL", 1)[0] == model_df.split(b"LABEL", 1)[0]
    assert b"Mthread_core" in ours.split(b"LABEL", 1)[1]


@pytest.mark.unit
def test_source_and_script_files_use_lf_ascii_and_zero_emojis() -> None:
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
    crlf_files: list[str] = []
    emoji_files: list[str] = []
    non_ascii_files: list[str] = []
    for path in paths:
        raw = path.read_bytes()
        rel = path.relative_to(REPO_ROOT).as_posix()
        if b"\r" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
        if any(c > 127 for c in raw):
            non_ascii_files.append(rel)
    assert not crlf_files, f"CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Emojis found: {emoji_files}"
    assert not non_ascii_files, f"Non-ASCII bytes: {non_ascii_files}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    hits: list[str] = []
    for name in MTHREAD_V_FILES:
        src = _rocq_source(name)
        for lineno, line in enumerate(src.splitlines(), 1):
            if forbidden.search(line):
                hits.append(f"{name}:{lineno}: {line.strip()}")
    assert not hits, f"Forbidden Rocq declarations: {hits}"


@pytest.mark.unit
def test_extraction_hygiene_and_api_parity() -> None:
    ml = EXTRACTED_ML.read_text(encoding="utf-8")
    mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    assert _mli_api_values() == _api_v_defs()
    assert len(_mli_api_values()) == 111


@pytest.mark.unit
def test_markdown_relative_links_and_plan_completed() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for doc in MARKDOWN_DOCS:
        text = doc.read_text(encoding="utf-8")
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"{doc.name}: link {target!r} must start with ./ or ../"
            resolved = (doc.parent / target.split("#", 1)[0]).resolve()
            assert resolved.exists(), f"{doc.name}: broken link {target!r} -> {resolved}"
    plan_text = PLAN_DOC.read_text(encoding="utf-8")
    assert "Status: **COMPLETED**" in plan_text


@pytest.mark.unit
def test_witness_catalogue_matches_source() -> None:
    assert _witness_lines() == WITNESS_CATALOGUE


@pytest.mark.unit
def test_committed_rocq_report_valid() -> None:
    rdata = _load_rocq_report()
    _assert_rocq_report_valid(rdata)
    for name in MTHREAD_V_FILES:
        assert rdata["theorems_by_file"][name] == len(_theorem_names(name))
        assert rdata["lemmas_by_file"][name] == len(_lemma_names(name))


@pytest.mark.unit
def test_committed_diff_report_valid() -> None:
    _assert_diff_report_valid(_load_diff_report())


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker tests")
def test_offline_rocq_verify_sh(tmp_path: Path) -> None:
    stage = tmp_path / "stage"
    stage.mkdir()
    for sib in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / sib / "rocq", stage / sib / "rocq", ignore=STAGING_IGNORE)
    shutil.copytree(ROCQ_DIR, stage / "mthread-verified" / "rocq", ignore=STAGING_IGNORE)
    shutil.copytree(DIFF_DIR, stage / "mthread-verified" / "diff", ignore=STAGING_IGNORE)
    out_json = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        MTHREAD_ROCQ_IMAGE,
        ["bash", "-c", "cp -r /tmp/src /tmp/work && cd /tmp/work/mthread-verified/rocq && bash verify.sh"],
        stage,
        "/tmp/src",
        "/tmp/work/mthread-verified/rocq/rocq_report.json",
        out_json,
        name_prefix="mthread-rocq-test",
        timeout=ROCQ_VERIFY_TIMEOUT,
    )
    assert proc.returncode == 0, f"verify.sh failed:\n{proc.stdout}\n{proc.stderr}"
    _assert_rocq_report_valid(json.loads(out_json.read_text(encoding="utf-8")))


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run offline Docker tests")
def test_offline_diff_run_sh(tmp_path: Path) -> None:
    stage = tmp_path / "mthread-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    out_json = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        FRAMAC_IMAGE,
        ["cp -r /tmp/src /tmp/work && bash /tmp/work/diff/run_diff.sh"],
        stage,
        "/tmp/src",
        "/tmp/work/diff/diff_report.json",
        out_json,
        name_prefix="mthread-diff-test",
        timeout=DIFF_RUN_TIMEOUT,
    )
    assert proc.returncode == 0, f"run_diff.sh failed:\n{proc.stdout}\n{proc.stderr}"
    _assert_diff_report_valid(json.loads(out_json.read_text(encoding="utf-8")))
