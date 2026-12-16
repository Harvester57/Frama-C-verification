"""Host unit tests and Docker integration tests for logic-eval-ext-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_LOGIC_EVAL_EXT_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "logic_eval_ext_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "logic_eval_ext_core_rocq.mli"

BRIDGE_FILE = "LogicExtCompCertBridge.v"
API_FILE = "LogicEvalExtApi.v"

V_FILES: tuple[str, ...] = (
    "ExtCommon.v",
    "FloatReal.v",
    "Lifetime.v",
    "EvalOpUnder.v",
    "Labels.v",
    "SpecExt.v",
    API_FILE,
    BRIDGE_FILE,
    "NegativeWitnesses.v",
    "Extract.v",
)

MAX_V_FILE_LINES = 1500
SIBLING_DOMAINS: tuple[str, ...] = ("ival-verified", "fval-verified")
SIBLING_THEORIES: tuple[str, ...] = ("IvalVerified", "FvalVerified")
SHIMS: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

EXPECTED_STEMS: tuple[str, ...] = (
    "freeable_ignores_free",
    "extremum_real_empty_range_crash",
    "offsm_under_interval_misaligned",
    "from_verify_under_assigns_zone",
    "use_spec_post_valid_without_hyps",
    "per_behavior_unknown_assumes_active",
    "for_behavior_annot_raw_status",
)
EXPECTED_ISSUES: dict[str, int] = {
    "freeable_ignores_free": 127,
    "extremum_real_empty_range_crash": 128,
    "offsm_under_interval_misaligned": 129,
    "from_verify_under_assigns_zone": 123,
    "use_spec_post_valid_without_hyps": 124,
    "per_behavior_unknown_assumes_active": 125,
    "for_behavior_annot_raw_status": 126,
}

EMOJI_RE = re.compile(
    "["
    + chr(0x1F300)
    + "-"
    + chr(0x1FAFF)
    + chr(0x2600)
    + "-"
    + chr(0x27BF)
    + chr(0x2B00)
    + "-"
    + chr(0x2BFF)
    + chr(0xFE0F)
    + "]"
)

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
ROCQ_IMAGE = "logic-eval-ext-rocq:local"
DOCKER_TIMEOUT = 3600
STAGING_IGNORE = shutil.ignore_patterns("__pycache__", "*.pyc", "_build", ".pytest_cache", ".mypy_cache")


def _strip_comments(src: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(src):
        if src.startswith("(*", i):
            depth += 1
            i += 2
        elif src.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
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
        r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=(\S+)\s+diff=([A-Za-z0-9_]+)\s*$",
        _read(ROCQ_DIR / "NegativeWitnesses.v"),
        re.M,
    )


def _load_json(path: Path) -> dict[str, Any]:
    data = json.loads(_read(path))
    assert isinstance(data, dict)
    return data


def _rocq_report() -> dict[str, Any]:
    return _load_json(ROCQ_DIR / "rocq_report.json")


def _diff_report() -> dict[str, Any]:
    return _load_json(DIFF_DIR / "diff_report.json")


# ---------------------------------------------------------------------------
# Layout and hygiene
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_layout_and_required_files() -> None:
    required = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "rocq_report.json",
        EXTRACTED_ML,
        EXTRACTED_MLI,
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_runner.py",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "c99_logic_eval_ext_oracle.c",
        DIFF_DIR / "diff_report.json",
        PLAN_DOC,
    ]
    required += [ROCQ_DIR / f for f in V_FILES]
    required += [ROCQ_DIR / s for s in SHIMS]
    missing = [str(p.relative_to(REPO_ROOT)) for p in required if not p.is_file()]
    assert not missing, missing
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(V_FILES)
    assert sorted(p.name for p in (ROCQ_DIR / "extracted").iterdir()) == sorted([EXTRACTED_ML.name, EXTRACTED_MLI.name])


@pytest.mark.unit
def test_rocq_modules_stay_small() -> None:
    for name in V_FILES:
        assert len(_read(ROCQ_DIR / name).splitlines()) <= MAX_V_FILE_LINES, name


@pytest.mark.unit
def test_no_solver_cache_or_build_output() -> None:
    bad = [
        p
        for p in PROTO_ROOT.rglob("*")
        if p.name.endswith(
            (".lia.cache", ".nia.cache", ".nra.cache", ".vo", ".vok", ".vos", ".glob", ".cmx", ".cmi", ".o")
        )
        or p.name == "_build"
    ]
    assert not bad, bad


@pytest.mark.unit
def test_text_files_lf_ascii_no_tabs_no_emojis() -> None:
    suffixes = (".v", ".ml", ".mli", ".c", ".sh", ".py", ".md", ".json")
    files = [p for p in PROTO_ROOT.rglob("*") if p.is_file() and p.suffix in suffixes and "__pycache__" not in p.parts]
    files.append(PLAN_DOC)
    for p in files:
        raw = p.read_bytes()
        assert b"\r" not in raw, p
        assert not EMOJI_RE.search(raw.decode("utf-8")), p
        if p.suffix in (".v", ".ml", ".mli", ".sh"):
            assert all(c < 128 for c in raw), p
            assert b"\t" not in raw, p


@pytest.mark.unit
def test_markdown_relative_links_are_explicit() -> None:
    for p in (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC):
        for target in re.findall(r"\]\(([^)]+)\)", _read(p)):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), (p.name, target)
            path = (p.parent / target.split("#", 1)[0]).resolve()
            assert path.exists(), (p.name, target)


@pytest.mark.unit
def test_shims_byte_identical_to_fval_verified() -> None:
    for name in SHIMS:
        mine = (ROCQ_DIR / name).read_bytes()
        ref = (REPO_ROOT / "fval-verified" / "rocq" / name).read_bytes()
        assert mine == ref, name
    report = _rocq_report()
    for name in SHIMS:
        assert report["shim_sha256"][name] == hashlib.sha256((ROCQ_DIR / name).read_bytes()).hexdigest()


@pytest.mark.unit
def test_dockerfile_layers_identical_to_fval_before_label() -> None:
    def before_label(p: Path) -> str:
        text = _read(p)
        return text[: text.index("LABEL")]

    mine = before_label(PROTO_ROOT / "docker" / "Dockerfile.rocq")
    ref = before_label(REPO_ROOT / "logic-eval-verified" / "docker" / "Dockerfile.rocq")
    assert mine == ref


@pytest.mark.unit
def test_composition_on_sibling_theories() -> None:
    dune = _read(ROCQ_DIR / "dune")
    m = re.search(r"\(theories\s+([^)]*)\)", dune)
    assert m is not None
    theories = m.group(1).split()
    assert theories[:3] == ["Stdlib", "Flocq", "compcert"]
    assert tuple(t for t in theories if t.endswith("Verified")) == SIBLING_THEORIES
    imports = "\n".join(_read(ROCQ_DIR / f) for f in V_FILES)
    for theory in SIBLING_THEORIES:
        assert f"From {theory} Require" in imports, theory
    for d in SIBLING_DOMAINS:
        assert (REPO_ROOT / d / "rocq" / "dune").is_file(), d


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    bridge = _read(ROCQ_DIR / BRIDGE_FILE)
    assert "From compcert.common Require Import" in bridge
    assert "From compcert.cfrontend Require Import" in bridge
    for f in V_FILES:
        text = _strip_comments(_read(ROCQ_DIR / f))
        assert not re.search(r"^\s*(Inductive|Record)\s+(mem|val|statement|outcome|binary_float)\b", text, re.M), f


# ---------------------------------------------------------------------------
# Proof sources
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_rocq_sources_have_no_holes_or_declarations() -> None:
    pat = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for f in V_FILES:
        text = _strip_comments(_read(ROCQ_DIR / f))
        assert not pat.search(text), f


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    extract = _strip_comments(_read(ROCQ_DIR / "Extract.v"))
    directives = set(re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract, re.M))
    expected = {f"{f[:-2]}.{t}" for f in V_FILES if f != "Extract.v" for t in _theorems(f)}
    assert directives == expected


@pytest.mark.unit
def test_extracted_ocaml_hygiene() -> None:
    ml = _read(EXTRACTED_ML)
    mli = _read(EXTRACTED_MLI)
    for text in (ml, mli):
        assert "Obj.magic" not in text
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)


@pytest.mark.unit
def test_api_surface_is_counted_consistently() -> None:
    import tomllib

    defs = _api_definitions()
    assert len(defs) == len(set(defs))
    mli_names = re.findall(r"^val\s+(api_\w+)\s*:", _read(EXTRACTED_MLI), re.M)
    assert set(defs) == set(mli_names)
    cfg = tomllib.loads(_read(ROCQ_DIR / "stage.toml"))
    assert set(cfg["ocaml"]["expected_api_ops"]) == set(defs)
    assert _rocq_report()["exported_operations_count"] == len(defs)


@pytest.mark.unit
def test_verify_script_has_six_gates() -> None:
    import tomllib

    verify = _read(ROCQ_DIR / "verify.sh")
    assert "tools/verify/run_verify.py" in verify
    runner = _read(REPO_ROOT / "tools" / "verify" / "run_verify.py")
    for i in range(1, 7):
        assert f"[{i}/6]" in runner
    cfg = tomllib.loads(_read(ROCQ_DIR / "stage.toml"))
    assert cfg["witnesses"]["refute_prefix"] == "refute_buggy_"


# ---------------------------------------------------------------------------
# Negative witnesses
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_witness_catalogue_matches_theorems() -> None:
    entries = _witness_entries()
    assert tuple(e[0] for e in entries) == EXPECTED_STEMS
    thms = set(_theorems("NegativeWitnesses.v"))
    for stem, cls, _lines, diff_id in entries:
        assert cls == "bug"
        assert diff_id == f"live_{stem}"
        assert f"refute_buggy_{stem}" in thms, stem
        assert f"fixed_{stem}_satisfies_spec" in thms, stem


@pytest.mark.unit
def test_refutations_are_negations() -> None:
    text = _strip_comments(_read(ROCQ_DIR / "NegativeWitnesses.v"))
    for stem in EXPECTED_STEMS:
        m = re.search(r"^\s*Theorem\s+refute_buggy_" + stem + r"\s*:(.*?)^\s*Proof\.", text, re.M | re.S)
        assert m is not None and m.group(1).strip().startswith("~"), stem
        f = re.search(r"^\s*Theorem\s+fixed_" + stem + r"_satisfies_spec\s*:(.*?)^\s*Proof\.", text, re.M | re.S)
        assert f is not None and not f.group(1).strip().startswith("~"), stem


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------


def _assert_rocq_report_valid(r: dict[str, Any]) -> None:
    assert r["status"] == "passed"
    assert r["gates_passed"] == 6
    assert r["admitted_count"] == 0
    assert r["zero_custom_axioms"] is True
    assert r["zero_compcert_parameters_core"] is True
    for key in ("zero_obj_magic", "zero_assert_false", "zero_physical_equality", "zero_mutable_refs"):
        assert r[key] is True, key
    assert r["shim_identical_to_fval"] is True
    assert r["floating_point_shims_extracted"] is True
    assert r["extraction_identical_to_committed"] is True
    assert r["unexpected_axioms"] == []
    assert r["theorem_count"] == r["assumptions_checked"]
    assert r["stdlib_reals_and_compcert_count"] == len(r["compcert_bridge"]["compcert_parameter_theorems"])
    bridge = r["compcert_bridge"]
    assert bridge["theorems_naming_floats"]
    assert bridge["theorems_naming_memory_lifetime"]
    assert bridge["theorems_naming_loop_or_call"]
    assert r["negative_witness_count"] == len(EXPECTED_STEMS)
    for w in r["negative_witnesses"]:
        assert w["live_status"] == "confirmed_live", w["id"]


@pytest.mark.unit
def test_rocq_report_green() -> None:
    _assert_rocq_report_valid(_rocq_report())


@pytest.mark.unit
def test_rocq_report_matches_sources() -> None:
    r = _rocq_report()
    assert r["theorem_count"] == sum(len(_theorems(f)) for f in V_FILES if f != "Extract.v")
    assert set(r["rocq_loc_by_file"]) == set(V_FILES)
    for f in V_FILES:
        assert r["rocq_loc_by_file"][f] == len(_read(ROCQ_DIR / f).splitlines()), f
    for path, digest in r["extracted_sha256"].items():
        assert hashlib.sha256((ROCQ_DIR / path).read_bytes()).hexdigest() == digest, path


def _assert_diff_report_valid(d: dict[str, Any]) -> None:
    assert d["status"] == "passed"
    assert d["frama_c_version"].startswith("35.0~~dev")
    a = d["part_a_c99_oracle"]
    assert a["status"] == "passed" and all(a["facts"].values())
    assert a["singleton_classification_mismatches"] == []
    live = {x["id"]: x for x in d["live_defects"]}
    assert set(live) == {f"live_{s}" for s in EXPECTED_STEMS}
    for stem in EXPECTED_STEMS:
        x = live[f"live_{stem}"]
        assert x["reproduced_on_live_frama_c"] is True, stem
        assert x["github_issue"] == EXPECTED_ISSUES[stem], stem
        assert x["control"]["all_patterns_matched"] is True, stem
    c = d["part_c_snippets"]
    assert c["status"] == "passed" and c["unsound"] == [] and c["snippets"] >= 60
    assert d["part_d_direct_ocaml"]["status"] == "passed"
    assert d["part_d_direct_ocaml"]["result"]["mismatches"] == 0
    e = d["part_e_extracted_core"]
    assert e["status"] == "passed" and e["failures"] == 0
    assert all(m["caught"] for m in e["mutants"])
    replays = {w["id"]: w for w in e["witness_replays"]}
    for stem in EXPECTED_STEMS:
        w = replays[f"live_{stem}"]
        assert w["upstream_model_reproduces"] and w["verified_function_fixed"], stem


@pytest.mark.unit
def test_diff_report_green() -> None:
    _assert_diff_report_valid(_diff_report())


@pytest.mark.unit
def test_reproducers_cover_every_witness() -> None:
    names = {p.name for p in (DIFF_DIR / "reproducers").glob("*.c")}
    for stem in EXPECTED_STEMS:
        assert f"repro_{stem}.c" in names, stem
    runner = _read(DIFF_DIR / "diff_runner.py")
    for name in names:
        assert name in runner, name


@pytest.mark.unit
def test_docs_cite_issues_and_figures() -> None:
    readme = _read(PROTO_ROOT / "README.md")
    plan = _read(PLAN_DOC)
    tcb = _read(PROTO_ROOT / "TCB_AUDIT.md")
    r = _rocq_report()
    for issue in EXPECTED_ISSUES.values():
        assert f"issues/{issue}" in readme, issue
    for stem in EXPECTED_STEMS:
        assert stem in readme and stem in plan, stem
    assert f"{r['theorem_count']} theorems" in readme
    assert f"{r['theorem_count']} theorems" in plan
    assert "## Scope" in tcb and "## Modeling Caveats" in tcb


# ---------------------------------------------------------------------------
# Docker integration (offline): set FRAMAC_DOCKER_TESTS=1
# ---------------------------------------------------------------------------


def _docker(args: list[str], timeout: int) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["docker", *args], capture_output=True, text=True, timeout=timeout, check=False)


def _run_offline(image: str, stage: Path, workdir: str, script: str, artifact: str, dest: Path) -> str:
    name = f"lee-test-{uuid.uuid4().hex[:10]}"
    created = _docker(
        [
            "create",
            "--name",
            name,
            "--network=none",
            "--entrypoint",
            "bash",
            image,
            "-lc",
            f"cp -r /tmp/src /tmp/work && cd /tmp/work/{workdir} && bash {script}",
        ],
        timeout=120,
    )
    assert created.returncode == 0, created.stderr
    try:
        cp = _docker(["cp", f"{stage}/.", f"{name}:/tmp/src"], timeout=600)
        assert cp.returncode == 0, cp.stderr
        started = _docker(["start", "-a", name], timeout=DOCKER_TIMEOUT)
        out = _docker(["cp", f"{name}:/tmp/work/{workdir}/{artifact}", str(dest)], timeout=120)
        assert out.returncode == 0, started.stdout[-4000:] + started.stderr[-4000:]
        return started.stdout
    finally:
        _docker(["rm", "-f", name], timeout=120)


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run the offline Docker jobs")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage = tmp_path / "stage"
    shutil.copytree(PROTO_ROOT, stage / PROTO_ROOT.name, ignore=STAGING_IGNORE)
    for d in SIBLING_DOMAINS:
        shutil.copytree(REPO_ROOT / d / "rocq", stage / d / "rocq", ignore=STAGING_IGNORE)
    dest = tmp_path / "rocq_report.json"
    _run_offline(ROCQ_IMAGE, stage, f"{PROTO_ROOT.name}/rocq", "verify.sh", "rocq_report.json", dest)
    _assert_rocq_report_valid(_load_json(dest))


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run the offline Docker jobs")
def test_docker_differential_suite(tmp_path: Path) -> None:
    stage = tmp_path / "stage"
    shutil.copytree(PROTO_ROOT, stage, ignore=STAGING_IGNORE)
    dest = tmp_path / "diff_report.json"
    _run_offline(FRAMAC_IMAGE, stage, "diff", "run_diff.sh", "diff_report.json", dest)
    _assert_diff_report_valid(_load_json(dest))
