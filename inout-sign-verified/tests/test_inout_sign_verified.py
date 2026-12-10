"""Host unit tests and optional Docker integration tests for inout-sign-verified/."""

from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import subprocess
import uuid
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_INOUT_SIGN_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "inout_sign_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "inout_sign_core_rocq.mli"

V_FILES: tuple[str, ...] = (
    "SignValue.v",
    "SimpleMemory.v",
    "SignCexp.v",
    "InoutDomain.v",
    "HcexprsSpec.v",
    "InoutSignApi.v",
    "InoutSignCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)
BRIDGE_FILE = "InoutSignCompCertBridge.v"
SIBLING_THEORIES: tuple[str, ...] = (
    "HptmapVerified",
    "IvalVerified",
    "FvalVerified",
    "OffsetmapVerified",
    "CvalueVerified",
    "ModelVerified",
)
LIVE_DEFECTS: dict[str, int] = {
    "inout_call_args": 114,
    "inout_recursive_copies": 115,
    "inout_entry_initializers": 116,
    "hcexprs_signed_zero": 117,
}
REQUIRED_FILES: tuple[str, ...] = (
    "README.md",
    "TCB_AUDIT.md",
    "docker/Dockerfile.rocq",
    "rocq/dune",
    "rocq/dune-project",
    "rocq/verify.sh",
    "rocq/rocq_report.json",
    "rocq/zarith_shim.ml",
    "rocq/extracted/inout_sign_core_rocq.ml",
    "rocq/extracted/inout_sign_core_rocq.mli",
    "diff/run_diff.sh",
    "diff/diff_driver.py",
    "diff/diff_probe.ml",
    "diff/c99_inout_sign_oracle.c",
    "diff/diff_report.json",
    "tests/test_inout_sign_verified.py",
)
EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ROCQ_IMAGE = "inout-sign-rocq:local"


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    depth = 0
    while i < len(text):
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


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _rocq_report() -> dict[str, Any]:
    return _load_json(ROCQ_DIR / "rocq_report.json")


def _diff_report() -> dict[str, Any]:
    return _load_json(DIFF_DIR / "diff_report.json")


def _witness_lines() -> list[tuple[str, str, str]]:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    return re.findall(r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=\S+\s+diff=(\S+)\s*$", raw, re.M)


def _load_driver() -> ModuleType:
    spec = importlib.util.spec_from_file_location("inout_sign_diff_driver", DIFF_DIR / "diff_driver.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _fmt(value: int) -> str:
    return f"{value:,}"


# ---------------------------------------------------------------------------
# Layout and hygiene
# ---------------------------------------------------------------------------


def test_layout_and_required_files() -> None:
    for rel in REQUIRED_FILES:
        assert (PROTO_ROOT / rel).is_file(), rel
    assert PLAN_DOC.is_file()
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(V_FILES)
    extracted = sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir())
    assert extracted == ["inout_sign_core_rocq.ml", "inout_sign_core_rocq.mli"]


def test_no_solver_cache_or_build_outputs() -> None:
    bad = [
        p
        for p in PROTO_ROOT.rglob("*")
        if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".cmx", ".cmi"))
        or p.name == "_build"
    ]
    assert bad == []


def test_composition_on_sibling_theories() -> None:
    dune = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name InoutSignVerified)" in dune
    theories = re.search(r"\(theories\s+([^)]*)\)", dune)
    assert theories is not None
    assert theories.group(1).split() == ["Stdlib", "Flocq", "compcert", *SIBLING_THEORIES]


def test_no_manual_compcert_mirror() -> None:
    for name in V_FILES:
        text = _rocq_source(name)
        assert "Module Int" not in text
        assert not re.search(r"^\s*(Inductive|Record)\s+(expr|statement|val|mem|type)\b", text, re.M), name
    assert "From compcert" in (ROCQ_DIR / BRIDGE_FILE).read_text(encoding="utf-8")


def test_shim_byte_identical_to_fval() -> None:
    ref = REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert (ROCQ_DIR / "zarith_shim.ml").read_bytes() == ref.read_bytes()


def test_dockerfile_layers_before_label_match_model_verified() -> None:
    def before_label(path: Path) -> str:
        return path.read_text(encoding="utf-8").split("LABEL", 1)[0]

    mine = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    ref = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert before_label(mine) == before_label(ref)
    assert "InoutSign_core" in mine.read_text(encoding="utf-8")


def test_text_files_use_lf_and_no_emojis() -> None:
    paths = [
        p
        for p in PROTO_ROOT.rglob("*")
        if p.is_file() and p.suffix in {".v", ".ml", ".mli", ".sh", ".md", ".py", ".c", ".json"}
    ]
    paths.append(PLAN_DOC)
    for p in paths:
        raw = p.read_bytes()
        assert b"\r" not in raw, p
        assert not EMOJI_RE.search(raw.decode("utf-8")), p


def test_rocq_sources_are_ascii_without_tabs() -> None:
    for name in V_FILES:
        raw = (ROCQ_DIR / name).read_bytes()
        assert all(c < 128 for c in raw), name
        assert b"\t" not in raw, name
        assert len(raw.decode("utf-8").splitlines()) < 1500, name


def test_no_admitted_or_axioms() -> None:
    pat = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for name in V_FILES:
        assert not pat.search(_rocq_source(name)), name


def test_every_theorem_is_under_print_assumptions() -> None:
    extract = _rocq_source("Extract.v")
    directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract, re.M)
    theorems = [f"{n[:-2]}.{t}" for n in V_FILES if n != "Extract.v" for t in _theorems(n)]
    assert sorted(directives) == sorted(theorems)
    assert len(set(directives)) == len(directives)


def test_extracted_ocaml_hygiene() -> None:
    ml = EXTRACTED_ML.read_text(encoding="utf-8")
    mli = EXTRACTED_MLI.read_text(encoding="utf-8")
    assert "Obj.magic" not in ml + mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)


def test_api_surface_is_consistent() -> None:
    defs = re.findall(
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "InoutSignApi.v").read_text(encoding="utf-8"), re.M
    )
    mli = re.findall(r"^val\s+(api_\w+)\s*:", EXTRACTED_MLI.read_text(encoding="utf-8"), re.M)
    extract = re.findall(
        r"^\s+InoutSignApi\.(api_\w+)\.?\s*$", (ROCQ_DIR / "Extract.v").read_text(encoding="utf-8"), re.M
    )
    assert sorted(defs) == sorted(mli) == sorted(extract)
    assert _rocq_report()["exported_operations_count"] == len(defs)


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------


def test_rocq_report_green() -> None:
    r = _rocq_report()
    assert r["status"] == "passed"
    assert r["gates_passed"] == 6
    assert r["admitted_count"] == 0
    assert r["zero_custom_axioms"] is True
    assert r["unexpected_axioms"] == []
    assert r["extraction_identical_to_committed"] is True
    assert r["zero_obj_magic"] and r["zero_assert_false"] and r["zero_physical_equality"] and r["zero_mutable_refs"]
    total = sum(len(_theorems(n)) for n in V_FILES)
    assert r["theorem_count"] == total == r["assumptions_checked"]
    assert r["composition"]["sibling_theories"] == list(SIBLING_THEORIES)
    for t in r["stdlib_reals_and_compcert_theorems"]:
        assert t.startswith("InoutSignCompCertBridge.")


def test_diff_report_green() -> None:
    d = _diff_report()
    assert d["status"] == "passed"
    assert d["failures"] == []
    for entry in d["live_defects"]:
        assert entry["reproduced_live"] is True, entry["id"]
        assert entry["control_sound"] is True, entry["id"]
    sign = d["part_c_snippets"]["sign"]["stats"]
    assert sign["invalid_with_sign"] == 0
    assert sign["missing_reach_with_sign"] == 0
    io = d["part_c_snippets"]["inout"]["stats"]
    assert io["violations_unexplained"] == 0
    assert io["violations_attributed_to_call_args"] > 0
    assert all(v is True for v in d["part_d_direct_ocaml"].values())
    assert all(v is True for v in d["part_e_extracted_ocaml"]["checks"].values())


def test_witness_catalogue_is_consistent() -> None:
    lines = _witness_lines()
    report = {w["stem"]: w for w in _rocq_report()["negative_witnesses"]}
    assert sorted(s for s, _, _ in lines) == sorted(report)
    live_ids = {e["id"] for e in _diff_report()["live_defects"]}
    for stem, cls, diff_id in lines:
        if cls == "bug":
            assert stem in LIVE_DEFECTS
            assert diff_id in live_ids
            assert report[stem]["live_status"] == "confirmed_live"
            assert report[stem]["refutations"] and report[stem]["fixed_theorems"]
    assert sorted(s for s, c, _ in lines if c == "bug") == sorted(LIVE_DEFECTS)


def test_docs_figures_match_reports() -> None:
    r = _rocq_report()
    d = _diff_report()
    readme = (PROTO_ROOT / "README.md").read_text(encoding="utf-8")
    assert f"`{r['theorem_count']}` / `{r['lemma_count']}`" in readme
    assert f"`{r['assumptions_checked']}` / `{r['assumptions_checked']}`" in readme
    assert f"`{_fmt(r['rocq_loc_total'])}`" in readme
    assert f"`{r['exported_operations_count']}`" in readme
    assert f"`{r['closed_under_global_context_count']}` closed" in readme
    assert f"`{_fmt(d['oracle_lines'])}`" in readme
    for stem, number in LIVE_DEFECTS.items():
        assert f"issues/{number})" in readme, stem
        assert f"refute_{stem}" in readme
    plan = PLAN_DOC.read_text(encoding="utf-8")
    for number in LIVE_DEFECTS.values():
        assert f"issues/{number})" in plan


def test_plan_is_marked_completed() -> None:
    assert "**Status: COMPLETED**" in PLAN_DOC.read_text(encoding="utf-8")


def test_markdown_docs_use_valid_relative_links() -> None:
    docs = [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC]
    for doc in docs:
        text = doc.read_text(encoding="utf-8")
        for target in re.findall(r"\]\(([^)]+)\)", text):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), (doc.name, target)
            assert (doc.parent / target.split("#")[0]).exists(), (doc.name, target)


# ---------------------------------------------------------------------------
# Differential generator (pure Python)
# ---------------------------------------------------------------------------


def test_diff_generator_is_deterministic(tmp_path: Path) -> None:
    driver = _load_driver()
    a, b = tmp_path / "a", tmp_path / "b"
    a.mkdir()
    b.mkdir()
    driver.gen(a)
    driver.gen(b)
    files_a = sorted(p.name for p in a.iterdir())
    assert files_a == sorted(p.name for p in b.iterdir())
    for name in files_a:
        assert (a / name).read_bytes() == (b / name).read_bytes(), name
    runs = (a / "runs.txt").read_text(encoding="utf-8").splitlines()
    assert len(runs) == 2 * len(driver.REPROS) + 2 * driver.N_SIGN + driver.N_IO


def test_diff_driver_c_semantics() -> None:
    driver = _load_driver()
    assert driver.c_eval("/", -7, 2) == -3
    assert driver.c_eval("%", -7, 2) == -1
    assert driver.c_eval("&&", 3, 0) == 0
    assert driver.c_eval("<=", 2, 2) == 1


def test_diff_driver_parses_inout_dump() -> None:
    driver = _load_driver()
    log = (
        "  # inout:\n  Over outputs:\n    k; src\n  Over inputs:\n    \\nothing\n"
        "  Sure outputs:\n    k; src\n  Operational inputs:\n    g\n  ==END OF DUMP==\n"
    )
    sec = driver.inout_sections(log)
    assert sec["Sure outputs"] == {"k", "src"}
    assert sec["Operational inputs"] == {"g"}
    conc = driver.concrete_io("S 0\nR 1\nW 2\nR 2\nW 5\n")
    assert conc["reads"] == {"g1", "g2"}
    assert conc["writes"] == {"g2", "sink"}
    assert conc["op"] == {"g1"}


def test_diff_probe_embeds_every_live_check() -> None:
    probe = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    driver = (DIFF_DIR / "diff_driver.py").read_text(encoding="utf-8")
    for stem in LIVE_DEFECTS:
        assert f"live_{stem}" in driver
    assert "live_hcexprs_signed_zero" in probe
    assert "api_io_finalize_call_upstream" in probe


# ---------------------------------------------------------------------------
# Docker integration (opt-in: FRAMAC_DOCKER_TESTS=1)
# ---------------------------------------------------------------------------


def _docker(args: list[str], timeout: int) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["docker", *args], capture_output=True, text=True, timeout=timeout, check=False)


@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage = tmp_path / "stage"
    for d in (
        "hptmap-verified",
        "ival-verified",
        "fval-verified",
        "offsetmap-verified",
        "cvalue-verified",
        "model-verified",
        "inout-sign-verified",
    ):
        shutil.copytree(REPO_ROOT / d / "rocq", stage / d / "rocq")
    shutil.copytree(DIFF_DIR, stage / "inout-sign-verified" / "diff")
    name = f"inoutsign-test-{uuid.uuid4().hex[:8]}"
    script = "cp -r /tmp/in /tmp/work && cd /tmp/work/inout-sign-verified/rocq && bash verify.sh"
    assert _docker(["create", "--network=none", "--name", name, ROCQ_IMAGE, "bash", "-c", script], 120).returncode == 0
    try:
        assert _docker(["cp", str(stage), f"{name}:/tmp/in"], 600).returncode == 0
        run = _docker(["start", "-a", name], 3600)
        assert "VERIFY PASSED: 6/6 gates." in run.stdout, run.stdout[-3000:]
    finally:
        _docker(["rm", "-f", name], 120)


@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1")
def test_docker_diff_live_framac(tmp_path: Path) -> None:
    stage = tmp_path / "inout-sign-verified"
    shutil.copytree(PROTO_ROOT, stage, ignore=shutil.ignore_patterns("__pycache__", ".pytest_cache"))
    name = f"inoutsign-diff-test-{uuid.uuid4().hex[:8]}"
    script = "cp -r /tmp/in /tmp/work && cd /tmp/work/diff && DIFF_OUT=/tmp/work/report.json bash run_diff.sh"
    assert _docker(["create", "--network=none", "--name", name, FRAMAC_IMAGE, script], 120).returncode == 0
    try:
        assert _docker(["cp", str(stage), f"{name}:/tmp/in"], 600).returncode == 0
        run = _docker(["start", "-a", name], 3600)
        assert "status=passed" in run.stdout, run.stdout[-3000:]
    finally:
        _docker(["rm", "-f", name], 120)
