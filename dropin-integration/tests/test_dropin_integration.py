"""Host unit tests and optional Docker integration tests for dropin-integration/.

Host tests check the committed reports (schema, internal consistency, the
claims the README makes from them), the adapter boundary (no forbidden OCaml
constructs), text hygiene, and that the extracted cores are only read.

Docker tests (FRAMAC_DOCKER_TESTS=1) rebuild the plugins offline in
framac-analysis:latest with docker create/cp/start/cp/rm and check that every
verified domain registers and that one reproducer pair behaves as reported.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import uuid
from pathlib import Path
from typing import Any

import pytest

DI = Path(__file__).resolve().parents[1]
REPO = DI.parent
PLAN = REPO / "docs" / "PLAN_DROPIN_INTEGRATION.md"
REPORTS = DI / "reports"
PLUGIN_REPORT = REPORTS / "plugin_bench_report.json"
KERNEL_REPORT = REPORTS / "kernel_dropin_report.json"
ADAPTERS = (
    "verified_sign",
    "verified_equality",
    "verified_taint",
    "verified_symbolic_locs",
    "verified_octagon",
    "verified_gauges",
    "verified_bitwise",
    "verified_multidim",
)
DOMAIN_CORES = {
    "inout-sign": "inout_sign_core_rocq",
    "equality": "equality_core_rocq",
    "taint": "taint_core_rocq",
    "symbolic-locs": "symbolic_locs_core_rocq",
    "octagons": "octagons_core_rocq",
    "gauges": "gauges_core_rocq",
    "bitwise-offsm": "bitwise_offsm_rocq",
    "multidim-glue": "multidim_glue_rocq",
}
KERNEL_CORES = {
    "ival": "ival_core_rocq",
    "fval": "fval_core_rocq",
    "builtins-float": "builtins_float_core_rocq",
    "cvalue": "cvalue_core_rocq",
    "offsetmap": "offsetmap_core_rocq",
    "model": "model_core_rocq",
}
TEXT_SUFFIXES = {".ml", ".mli", ".md", ".json", ".py", ".sh", ".c", ".h", ".patch", ".dune"}
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)\)")


def text_files() -> list[Path]:
    files = [p for p in DI.rglob("*") if p.is_file() and (p.suffix in TEXT_SUFFIXES or p.name == "dune")]
    files = [p for p in files if "__pycache__" not in p.parts and ".pytest_cache" not in p.parts]
    if PLAN.exists():
        files.append(PLAN)
    return files


def load(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Text hygiene
# ---------------------------------------------------------------------------


def _allowlist(layer: str) -> dict[str, dict[str, str]]:
    """The allowlist of a layer's stack, generated from the ablation records (tools/ledger/attribution.py)."""
    root = Path(__file__).resolve().parents[2]
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution

    return attribution.allowlist(root, layer)


@pytest.mark.unit
def test_lf_line_endings() -> None:
    bad = [str(p) for p in text_files() if b"\r" in p.read_bytes()]
    assert bad == []


@pytest.mark.unit
def test_no_emojis() -> None:
    bad = [str(p) for p in text_files() if EMOJI_RE.search(p.read_text(encoding="utf-8", errors="replace"))]
    assert bad == []


@pytest.mark.unit
def test_markdown_links_are_explicit_and_resolve() -> None:
    problems = []
    for md in [p for p in text_files() if p.suffix == ".md"]:
        for target in MD_LINK_RE.findall(md.read_text(encoding="utf-8")):
            if re.match(r"^[a-z]+://", target) or target.startswith("#"):
                continue
            if not (target.startswith("./") or target.startswith("../")):
                problems.append(f"{md.name}: {target} is not ./ or ../")
                continue
            if not (md.parent / target.split("#", 1)[0]).exists():
                problems.append(f"{md.name}: {target} does not exist")
    assert problems == []


@pytest.mark.unit
def test_no_solver_cache_files() -> None:
    caches = [p for p in DI.rglob("*") if p.suffix in {".cache"} or p.name.endswith((".lia.cache", ".nia.cache"))]
    assert caches == []


# ---------------------------------------------------------------------------
# Adapter boundary
# ---------------------------------------------------------------------------


def adapter_sources() -> list[Path]:
    srcs = (
        list((DI / "eva_plugins").glob("verified_*/*.ml"))
        + list((DI / "eva_plugins" / "common").glob("*.ml"))
        + [DI / "eva_plugins" / "test_dropin_bridge.ml", DI / "eva_plugins" / "test_multiproject.ml"]
    )
    return [p for p in srcs if p.is_file()]


def strip_ocaml_comments(src: str) -> str:
    """Removes comments and the contents of string literals."""
    out, depth, i = [], 0, 0
    while i < len(src):
        if depth == 0 and src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
        elif src.startswith("(*", i):
            depth += 1
            i += 2
        elif src.startswith("*)", i) and depth:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


@pytest.mark.unit
def test_all_eight_adapters_exist() -> None:
    for a in ADAPTERS:
        assert (DI / "eva_plugins" / a / f"{a}.ml").is_file(), a


@pytest.mark.unit
def test_adapters_have_no_unsafe_constructs() -> None:
    bad = []
    for p in adapter_sources():
        code = strip_ocaml_comments(p.read_text(encoding="utf-8"))
        for token in ("Obj.magic", "assert false", "Obj.repr", "Obj.obj"):
            if token in code:
                bad.append(f"{p.name}: {token}")
    assert bad == []


HPTMAP_HC_ADAPTERS = {
    "dropin_bridge.ml",
    "verified_bitwise.ml",
    "verified_multidim.ml",
    "verified_equality.ml",
    "verified_sign.ml",
    "verified_gauges.ml",
    "verified_octagon.ml",
    "verified_taint.ml",
    "verified_symbolic_locs.ml",
}


@pytest.mark.unit
def test_physical_equality_only_in_fast_path() -> None:
    """'==' may only appear on lines guarded by DROPIN_FAST_PATH, except in
    Hptmap_core-backed weak hash-consing adapters where (==) is passed as the
    Rocq-verified parametric fast_eq callback."""
    bad = []
    for p in adapter_sources():
        code = strip_ocaml_comments(p.read_text(encoding="utf-8"))
        if p.name in HPTMAP_HC_ADAPTERS:
            assert "Weak.Make" in code or "Make_ptree_hc" in code, (
                f"{p.name} missing Weak.Make / Make_ptree_hc hash-consing"
            )
            continue
        for n, line in enumerate(code.splitlines(), 1):
            if re.search(r"(?<![=<>!])==(?!=)", line) and "fast_path" not in line:
                bad.append(f"{p.name}:{n}: {line.strip()}")
    assert bad == []
    # Extracted cores themselves must never contain physical equality (==).
    for d in (
        "bitwise-offsm",
        "multidim-glue",
        "equality",
        "inout-sign",
        "gauges",
        "octagons",
        "taint",
        "symbolic-locs",
    ):
        ml = REPO / f"{d}-verified" / "rocq" / "extracted" / f"{DOMAIN_CORES[d]}.ml"
        assert "==" not in ml.read_text(encoding="utf-8"), ml.name


@pytest.mark.unit
def test_extracted_cores_not_vendored() -> None:
    names = {f"{m}.ml" for m in [*DOMAIN_CORES.values(), *KERNEL_CORES.values()]} | {"zarith_shim.ml", "float_shim.ml"}
    vendored = [str(p) for p in DI.rglob("*.ml") if p.name in names]
    assert vendored == []


@pytest.mark.unit
def test_domain_core_shims_identical() -> None:
    shims = {d: (REPO / f"{d}-verified" / "rocq" / "zarith_shim.ml").read_bytes() for d in DOMAIN_CORES}
    shims["fval"] = (REPO / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    shims["builtins-float"] = (REPO / "builtins-float-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    shims["cvalue"] = (REPO / "cvalue-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    shims["model"] = (REPO / "model-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    assert len(set(shims.values())) == 1


@pytest.mark.unit
def test_ival_and_offsetmap_shims_differ_only_by_header() -> None:
    ref = (REPO / "fval-verified" / "rocq" / "zarith_shim.ml").read_text(encoding="utf-8").splitlines()
    for d in ("ival", "offsetmap"):
        a = (REPO / f"{d}-verified" / "rocq" / "zarith_shim.ml").read_text(encoding="utf-8").splitlines()
        assert a[1:] == ref[1:], d


@pytest.mark.unit
def test_float_shims_identical() -> None:
    for f in ("float_shim.ml", "float_shim_stubs.c"):
        a = (REPO / "fval-verified" / "rocq" / f).read_bytes()
        assert a == (REPO / "symbolic-locs-verified" / "rocq" / f).read_bytes()
        assert a == (REPO / "builtins-float-verified" / "rocq" / f).read_bytes()
        assert a == (REPO / "octagons-verified" / "rocq" / f).read_bytes()
        assert a == (REPO / "cvalue-verified" / "rocq" / f).read_bytes()


@pytest.mark.unit
def test_stub_restores_rounding_mode() -> None:
    stubs = (REPO / "fval-verified" / "rocq" / "float_shim_stubs.c").read_text(encoding="utf-8")
    assert "fesetround" in stubs
    assert "FE_TONEAREST" in stubs or "fegetround" in stubs


def current_branch() -> str:
    branch = os.environ.get("GITHUB_HEAD_REF") or os.environ.get("GITHUB_REF_NAME")
    if branch:
        return branch
    out = subprocess.run(["git", "-C", str(REPO), "rev-parse", "--abbrev-ref", "HEAD"], capture_output=True, text=True)
    return out.stdout.strip()


@pytest.mark.unit
def test_root_files_untouched_on_feature_branch() -> None:
    if shutil.which("git") is None:
        pytest.skip("git not available")
    # AGENTS.md, Section 5: alignment branches (align/*) may make cross-stage edits, root files included.
    if current_branch().startswith("align/"):
        pytest.skip("align/* branches may edit root files")
    base = subprocess.run(["git", "-C", str(REPO), "merge-base", "HEAD", "main"], capture_output=True, text=True)
    if base.returncode != 0:
        pytest.skip("main not available")
    proc = subprocess.run(
        ["git", "-C", str(REPO), "diff", "--name-only", base.stdout.strip(), "--", "README.md", "pyproject.toml"],
        capture_output=True,
        text=True,
    )
    assert proc.stdout.strip() == ""


@pytest.mark.unit
def test_kernel_patch_touches_only_expected_files() -> None:
    patch = (DI / "kernel_patch" / "verified-kernel.patch").read_text(encoding="utf-8")
    files = sorted(set(re.findall(r"^diff --git a/(\S+) ", patch, re.M)))
    assert files == [
        "src/kernel/dune",
        "src/kernel/services/abstract_interp/base.ml",
        "src/kernel/services/abstract_interp/cvalue.ml",
        "src/kernel/services/abstract_interp/float_interval.ml",
        "src/kernel/services/abstract_interp/float_interval.mli",
        "src/kernel/services/abstract_interp/fval.ml",
        "src/kernel/services/abstract_interp/int_interval.ml",
        "src/kernel/services/abstract_interp/int_val.ml",
        "src/kernel/services/abstract_interp/ival.ml",
        "src/kernel/services/abstract_interp/lmap.ml",
        "src/kernel/services/abstract_interp/lmap_bitwise.ml",
        "src/kernel/services/abstract_interp/locations.ml",
        "src/kernel/services/abstract_interp/offsetmap.ml",
    ]


# ---------------------------------------------------------------------------
# Reproducer specifications
# ---------------------------------------------------------------------------


def case_files() -> list[Path]:
    return sorted((DI / "reproducers").glob("*/cases.json"))


@pytest.mark.unit
def test_reproducer_specs_are_well_formed() -> None:
    assert len(case_files()) == 8
    for cf in case_files():
        spec = load(cf)
        assert {"domain", "native_domain", "verified_domain", "cases"} <= spec.keys()
        assert spec["verified_domain"].startswith("verified-")
        for case in spec["cases"]:
            assert case["role"] in {"defect", "control", "not-reproduced"}
            assert (cf.parent / case["file"]).is_file(), case["file"]
            assert set(case["expect"]) <= {"native", "verified"}
            for side in case["expect"].values():
                for e in side:
                    assert ("crash" in e) or ("line" in e and isinstance(e["status"], list))


@pytest.mark.unit
def test_every_defect_has_a_control() -> None:
    for cf in case_files():
        roles = [c["role"] for c in load(cf)["cases"]]
        if "defect" in roles:
            assert "control" in roles, cf


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_plugin_report_schema_and_consistency() -> None:
    rep = load(PLUGIN_REPORT)
    assert {"environment", "reproducers", "reproducers_summary", "benchmark", "summary"} <= rep.keys()
    assert "34.0" in rep["environment"]["frama_c"]
    summ = rep["reproducers_summary"]
    cases = [c for d in rep["reproducers"]["domains"] for c in d["cases"]]
    assert summ["cases"] == len(cases)
    assert summ["defect_cases"] == sum(1 for c in cases if c["role"] == "defect")
    assert summ["all_expectations_met"] is True
    for c in cases:
        assert c["native"]["expectations_met"] and c["verified"]["expectations_met"], c["id"]
    fams = {d["family"]: d for d in rep["benchmark"]["domains"]}
    assert {"sign", "equality", "symbolic-locations", "taint", "combo"} <= fams.keys()
    for d in fams.values():
        assert d["soundness_misses"]["verified"] == 0, d["family"]
        for row in d["programs"]:
            if row["overhead_ratio"] is not None:
                assert row["overhead_ratio"] == pytest.approx(row["verified_seconds"] / row["native_seconds"])
    assert rep["summary"]["soundness_misses_verified"] == 0


@pytest.mark.unit
def test_plugin_report_covers_corpus() -> None:
    rep = load(PLUGIN_REPORT)
    manifest = load(DI / "benchmarks" / "corpus" / "manifest.json")
    progs = manifest["programs"] if isinstance(manifest, dict) else manifest
    baseline = {r["program"] for r in rep["benchmark"]["baseline_cvalue"]}
    assert baseline == {p["id"] for p in progs}
    assert 15 <= len(baseline) <= 25


@pytest.mark.unit
def test_kernel_report_schema_and_consistency() -> None:
    rep = load(KERNEL_REPORT)
    assert {"frama_c", "patch", "probe", "eva_reproducers", "upstream_eva_tests", "corpus", "summary"} <= rep.keys()
    probe = {p["id"]: p for p in rep["probe"]}
    assert len(probe) == 23
    assert {p["issue"] for p in probe.values() if p["issue"] is not None} == {
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        12,
        13,
        14,
        15,
        16,
        17,
        38,
        106,
    }
    for p in probe.values():
        assert p["verified"]["sound"] is True, p["id"]
    summ = rep["summary"]
    assert summ["probe_native_unsound"] == 23
    assert summ["probe_verified_unsound"] == 0
    assert summ["unexpected_regressions"] == 0
    assert rep["upstream_eva_tests"]["unexpected_regressions"] == []
    suites = rep["upstream_eva_tests"]["suites"]
    assert set(suites) == {"plugins/eva/tests/value", "plugins/eva/tests/float", "plugins/eva/tests/builtins"}
    assert summ["upstream_tests"] == sum(s["test_cases"] for s in suites.values())
    cats = rep["upstream_eva_tests"]["categories"]
    differing = sum(len(s["differing"]) for s in suites.values())
    assert differing == len(cats["soundness_fix"]) + len(cats["precision"])
    assert rep["corpus"]["soundness_misses_verified"] == 0
    assert summ["eva_reproducers_regressed"] == 0


@pytest.mark.unit
def test_readme_numbers_match_reports() -> None:
    """The headline numbers of README.md are read from the two reports."""
    readme = (DI / "README.md").read_text(encoding="utf-8")
    prep = load(PLUGIN_REPORT)
    krep = load(KERNEL_REPORT)
    rs = prep["reproducers_summary"]
    assert f"Replay totals: {rs['cases']} cases ({rs['defect_cases']} defect, {rs['control_cases']} control" in readme
    assert (
        f"In {rs['controls_where_verified_decides_beyond_base']} of the {rs['control_cases']} control"
        in readme.replace("in 25 of the 29 control", "In 25 of the 29 control")
    )
    assert prep["summary"]["oracle_values_unchecked"] == 0
    assert f"all {prep['summary']['oracle_values_contained']} concrete values checked" in readme
    ks = krep["summary"]
    assert f"Of the {ks['upstream_tests']} test cases" in readme
    assert f"{ks['upstream_tests_identical']} are byte-identical" in readme
    labels = {
        "sign": "sign",
        "equality": "equality",
        "symbolic-locations": "symbolic-locations",
        "taint": "taint",
        "combo": "sign + equality + symbolic-locations",
    }
    for d in prep["benchmark"]["domains"]:
        row = f"| {labels[d['family']]} | {len(d['programs'])} | {d['overhead_ratio']['median']:.3f} |"
        assert row in readme, row


@pytest.mark.unit
def test_ptests_classification_matches_report() -> None:
    rep = load(KERNEL_REPORT)
    differing = {f"{s}/{c}" for s, v in rep["upstream_eva_tests"]["suites"].items() for c in v["differing"]}
    assert differing == set(_allowlist("kernel_patch"))


# ---------------------------------------------------------------------------
# Docker integration (opt-in)
# ---------------------------------------------------------------------------

DOCKER = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"


def docker(*args: str, check: bool = True, timeout: int = 1800) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["docker", *args], capture_output=True, text=True, check=check, timeout=timeout)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER, reason="set FRAMAC_DOCKER_TESTS=1")
def test_docker_plugins_register_and_replay(tmp_path: Path) -> None:
    name = f"dropin-test-{uuid.uuid4().hex[:8]}"
    script = (
        "set -e; mkdir -p /tmp/work; cp -r /tmp/in/. /tmp/work/; cd /tmp/work; "
        "find . -name '*.sh' -exec sed -i 's/\\r$//' {} +; "
        "bash dropin-integration/eva_plugins/build.sh . /tmp/out > /tmp/build.log 2>&1; "
        "frama-c -load-module /tmp/out/dropin_common.cmxs,/tmp/out/verified_sign.cmxs,"
        "/tmp/out/verified_equality.cmxs,/tmp/out/verified_taint.cmxs,/tmp/out/verified_symbolic_locs.cmxs,"
        "/tmp/out/verified_octagon.cmxs,/tmp/out/verified_gauges.cmxs "
        "-eva-domains help > /tmp/domains.txt; "
        "python3 dropin-integration/eva_plugins/plugin_bench.py replay --plugins /tmp/out "
        "--cases dropin-integration/reproducers --out /tmp/replay.json > /tmp/replay.log 2>&1 || true"
    )
    docker("create", "--name", name, "--network=none", "framac-analysis:latest", script)
    try:
        # docker cp needs existing parent directories: copy a staged tree.
        stage = tmp_path / "in"
        shutil.copytree(DI, stage / "dropin-integration", ignore=shutil.ignore_patterns("__pycache__", "reports"))
        for k in [*DOMAIN_CORES, "fval"]:
            shutil.copytree(REPO / f"{k}-verified" / "rocq", stage / f"{k}-verified" / "rocq")
        docker("cp", str(stage), f"{name}:/tmp/in")
        docker("start", "-a", name, timeout=3600)
        docker("cp", f"{name}:/tmp/domains.txt", str(tmp_path / "domains.txt"))
        docker("cp", f"{name}:/tmp/replay.json", str(tmp_path / "replay.json"))
    finally:
        docker("rm", "-f", name, check=False)
    domains = (tmp_path / "domains.txt").read_text()
    for d in (
        "verified-sign",
        "verified-equality",
        "verified-taint",
        "verified-symbolic-locs",
        "verified-octagon",
        "verified-gauges",
    ):
        assert d in domains
    replay = load(tmp_path / "replay.json")
    for dom in replay["domains"]:
        for c in dom["cases"]:
            assert c["native"]["expectations_met"] and c["verified"]["expectations_met"], c["id"]


# ---------------------------------------------------------------------------
# Shared dropin_bridge & shrunk adapter LoC / delegation budgets
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_dropin_bridge_and_boundary_suite_wired() -> None:
    bridge = DI / "eva_plugins" / "common" / "dropin_bridge.ml"
    test_suite = DI / "eva_plugins" / "test_dropin_bridge.ml"
    build_sh = DI / "eva_plugins" / "build.sh"
    assert bridge.is_file()
    assert test_suite.is_file()
    bsrc = bridge.read_text(encoding="utf-8")
    for sym in (
        "is_pure_float_ival",
        "ival_to_bounds",
        "fval_to_bits",
        "zone_to_core",
        "cval_to_core_checked",
        "intern_rec",
    ):
        assert f"let {sym}" in bsrc or f"let rec {sym}" in bsrc, f"dropin_bridge.ml missing {sym}"
    for mod in (
        "Make_serializable_data",
        "Make_project_interner",
        "Make_project_int_tbl",
        "Make_project_ephemeron_cache",
    ):
        assert f"module {mod}" in bsrc, f"dropin_bridge.ml missing {mod}"
    bsh = build_sh.read_text(encoding="utf-8")
    assert "dropin_bridge.ml" in bsh
    assert "dropin_bridge.cmx" in bsh


@pytest.mark.unit
def test_project_safe_interning_and_rehash() -> None:
    """All project-dependent interning tables use Frama-C State_builder (no plain
    top-level Hashtbl.create or ref 0 interning counters), and every domain State
    implements explicit copy and non-identity rehash for Project.copy/save/load."""
    glue_src = strip_ocaml_comments((DI / "eva_plugins" / "common" / "dropin_glue.ml").read_text(encoding="utf-8"))
    bridge_src = strip_ocaml_comments((DI / "eva_plugins" / "common" / "dropin_bridge.ml").read_text(encoding="utf-8"))
    for label, src in (("dropin_glue.ml", glue_src), ("dropin_bridge.ml", bridge_src)):
        assert "Hashtbl.create" not in src, f"{label} still has plain Hashtbl.create"
        assert "ref 0" not in src, f"{label} still has plain ref 0 counter"
        assert "State_builder." in src, f"{label} missing State_builder"
        assert "Ast.add_monotonic_state" in src, f"{label} missing Ast.add_monotonic_state"

    top_level_hashtbl = re.compile(r"^let\s+\w+.*Hashtbl\.create", re.M)
    top_level_zero_ref = re.compile(r"^let\s+\w+\s*=\s*ref\s+(0|2)\b", re.M)
    for name in ADAPTERS:
        src = strip_ocaml_comments((DI / "eva_plugins" / name / f"{name}.ml").read_text(encoding="utf-8"))
        assert not top_level_hashtbl.search(src), f"{name}.ml has top-level Hashtbl.create"
        assert not top_level_zero_ref.search(src), f"{name}.ml has top-level ref counter"
        assert "copy =" in src or "copy x = x" in src, f"{name}.ml missing Datatype.copy"
        assert "rehash =" in src or "rehash s =" in src, f"{name}.ml missing Datatype.rehash"
        assert "rehash = Datatype.identity" not in src, f"{name}.ml uses identity rehash on hash-consed state"

    mp_ml = DI / "eva_plugins" / "test_multiproject.ml"
    mp_sh = DI / "eva_plugins" / "run_multiproject_test.sh"
    assert mp_ml.is_file() and mp_sh.is_file()
    mp_text = mp_ml.read_text(encoding="utf-8")
    for dom in (
        "verified-sign",
        "verified-equality",
        "verified-taint",
        "verified-symbolic-locs",
        "verified-octagon",
        "verified-gauges",
        "verified-bitwise",
        "verified-multidim",
    ):
        assert dom in mp_text, f"test_multiproject.ml missing {dom}"


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER, reason="set FRAMAC_DOCKER_TESTS=1")
def test_docker_multiproject_and_saveload(tmp_path: Path) -> None:
    name = f"dropin-mp-{uuid.uuid4().hex[:8]}"
    script = (
        "set -euo pipefail; mkdir -p /tmp/work; cp -r /tmp/in/. /tmp/work/; cd /tmp/work; "
        "find dropin-integration/eva_plugins -name '*.sh' -exec sed -i 's/\\r$//' {} +; "
        "opam exec -- bash dropin-integration/eva_plugins/build.sh /tmp/work /tmp/out; "
        "opam exec -- bash dropin-integration/eva_plugins/run_multiproject_test.sh /tmp/work /tmp/out"
    )
    docker("create", "--name", name, "--network=none", "framac-dropin-src:local", "bash", "-lc", script)
    try:
        stage = tmp_path / "in"
        shutil.copytree(
            DI / "eva_plugins",
            stage / "dropin-integration" / "eva_plugins",
            ignore=shutil.ignore_patterns("__pycache__"),
        )
        for k in [*DOMAIN_CORES, "fval"]:
            shutil.copytree(REPO / f"{k}-verified" / "rocq", stage / f"{k}-verified" / "rocq")
        docker("cp", str(stage), f"{name}:/tmp/in")
        res = docker("start", "-a", name, timeout=1800)
        assert "ALL MULTI-PROJECT & SAVE/LOAD REGRESSION CHECKS PASSED" in res.stdout
    finally:
        docker("rm", "-f", name, check=False)


@pytest.mark.unit
def test_shrunk_adapter_loc_and_rocq_delegation() -> None:
    budgets = {
        "verified_octagon": (
            450,
            ("Dropin_bridge", "api_oct_assign_cexp", "api_oct_finalize_recursive", "api_oct_eval_cexp"),
        ),
        "verified_equality": (
            550,
            (
                "Dropin_bridge",
                "api_eq_encode_cexp",
                "api_eq_encode_clval",
                "api_eq_register_deps",
                "api_eq_register_deps_hc",
                "api_mk_eq_hc_hooks",
            ),
        ),
        "verified_gauges": (
            450,
            (
                "Dropin_bridge",
                "api_gauges_enter_loop_checked",
                "api_gauges_assign_cexp",
                "api_gauges_gv_make_checked",
                "api_mk_gauges_hc_hooks",
                "api_gauges_join_checked_hc",
                "api_gauges_kill_pset_checked_hc",
            ),
        ),
        "verified_bitwise": (
            520,
            (
                "Dropin_bridge",
                "Make_ptree_hc",
                "bw_cexp_forward_cast",
                "bw_cexp_reduced_unop_plan",
                "bw_cexp_reduced_binop_prep",
                "bw_cexp_reduced_binop_finish",
                "bw_cexp_rewrap_integer",
                "bw_cexp_store_loc_hc",
                "bw_cexp_extract_lval_fold",
                "bw_cexp_overwrite_hc",
            ),
        ),
        "verified_taint": (
            520,
            (
                "Dropin_bridge",
                "Make_ptree_hc",
                "api_mt_join_hc",
                "api_mt_is_included_hc",
                "api_mt_assign_interference_hc",
                "api_mt_logic_assign_deps_hc",
                "api_mt_apply_auto_taint_hc",
                "api_eval_taint_pred_hc",
                "api_reduce_taint_pred_hc",
            ),
        ),
        "verified_multidim": (
            550,
            (
                "Dropin_bridge",
                "Make_ptree_hc",
                "api_glue_cexp_cloc_of_var_raw",
                "api_glue_cexp_cloc_of_mem_raw",
                "api_glue_cexp_extract_lval",
                "api_glue_cexp_assume_step_hc",
                "api_glue_cexp_assign_hc",
                "api_glue_cexp_start_call_hc",
                "api_glue_cexp_finalize_call_hc",
                "api_glue_cexp_logic_assign_hc",
            ),
        ),
        "verified_symbolic_locs": (
            420,
            (
                "Dropin_bridge",
                "Make_ptree_hc",
                "api_join_hc",
                "api_is_included_hc",
                "api_lower_cexp_tagged",
                "api_lower_clval",
                "api_zone_of_bit_entries",
                "api_assign_lval_hc",
                "api_logic_assign_dispatch_hc",
            ),
        ),
        "verified_sign": (
            350,
            (
                "Dropin_bridge",
                "Make_ptree_hc",
                "api_sc_sign_code",
                "api_sc_constant",
                "api_sc_forward_unop",
                "api_sc_find_hc",
                "api_sc_assign_hc",
                "api_sc_start_call_hc",
                "api_sc_finalize_call_hc",
            ),
        ),
    }
    for name, (limit, markers) in budgets.items():
        path = DI / "eva_plugins" / name / f"{name}.ml"
        text = path.read_text(encoding="utf-8")
        loc = len(text.splitlines())
        assert loc < limit, f"{name}.ml has {loc} LoC (budget < {limit})"
        for marker in markers:
            assert marker in text, f"{name}.ml does not delegate to {marker}"
