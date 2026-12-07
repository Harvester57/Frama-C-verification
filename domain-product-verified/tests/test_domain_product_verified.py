"""Host unit tests and optional Docker integration tests for domain-product-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_DOMAIN_PRODUCT_VERIFIED.md"

V_FILES: tuple[str, ...] = (
    "ProductTypes.v",
    "ValueProduct.v",
    "DomainProduct.v",
    "DomainInstances.v",
    "DomainModeLift.v",
    "DomainProductApi.v",
    "DomainProductCompCertBridge.v",
    "NegativeWitnesses.v",
    "Extract.v",
)
BRIDGE = "DomainProductCompCertBridge.v"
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
CONFIRMED_LIVE_DEFECTS: dict[str, int] = {
    "live_taint_mode_havoc": 104,
    "live_cvalue_mode_scope": 105,
}
WITNESSES: dict[str, tuple[str, str | None]] = {
    "taint_mode_havoc": ("bug", "live_taint_mode_havoc"),
    "cvalue_mode_scope": ("bug", "live_cvalue_mode_scope"),
    "fmode_none_prints_all": ("design", None),
    "restrict_nowrite_scope": ("design", None),
}
HEADLINE_THEOREMS: frozenset[str] = frozenset(
    {
        "DomainProduct.prod_dom_ok",
        "DomainProduct.dp_merge_sound",
        "DomainProduct.store_get_prod_sound",
        "ValueProduct.vprod_ok",
        "ValueProduct.narrow_truth_sound",
        "ValueProduct.reduce_cs_sound",
        "DomainModeLift.restrict_assign_sound",
        "DomainModeLift.restrict_start_call_sound",
        "DomainModeLift.restrict_finalize_sound",
        "DomainModeLift.restrict_reuse_sound",
        "DomainModeLift.cfg_fixed_wraps_only_absent_top",
        "DomainModeLift.lift_dom_ok",
        "DomainProductCompCertBridge.eval_funcall_copy_effect",
        "DomainProductCompCertBridge.clight_mode_switch_call_sound",
        "DomainProductCompCertBridge.clight_product_extract_sound",
        "NegativeWitnesses.refute_taint_mode_havoc",
        "NegativeWitnesses.refute_cvalue_mode_scope",
    }
)
EMOJI_RE = re.compile("[\U0001f300-\U0001faff☀-➿]")
MD_LINK_RE = re.compile(r"\]\(([^)]+)\)")
MARKDOWN_DOCS: tuple[Path, ...] = (PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC)


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def _rocq_source(name: str) -> str:
    return _strip_rocq_comments((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _theorem_names(name: str) -> list[str]:
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _lemma_names(name: str) -> list[str]:
    return re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", _rocq_source(name), re.M)


def _load_json(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _run_layers(dockerfile: Path) -> str:
    text = dockerfile.read_text(encoding="utf-8")
    return text[: text.index("LABEL")]


@pytest.mark.unit
def test_layout_is_complete() -> None:
    expected = [
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "zarith_shim.ml",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "extracted" / "domain_product_core_rocq.ml",
        ROCQ_DIR / "extracted" / "domain_product_core_rocq.mli",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_check.py",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "c99_domain_product_oracle.c",
        DIFF_DIR / "diff_report.json",
        *MARKDOWN_DOCS,
    ]
    expected += [ROCQ_DIR / name for name in V_FILES]
    missing = [str(p.relative_to(REPO_ROOT)) for p in expected if not p.is_file()]
    assert not missing, f"missing files: {missing}"
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(V_FILES)


@pytest.mark.unit
def test_dune_composes_sibling_theories_read_only() -> None:
    dune = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name DomainProductVerified)" in dune
    theories = re.search(r"\(theories\s+([^)]+)\)", dune)
    assert theories is not None
    assert theories.group(1).split() == ["Stdlib", "Flocq", "compcert", *SIBLING_THEORIES]
    for sibling in SIBLING_DOMAINS:
        assert (REPO_ROOT / sibling / "rocq" / "dune").is_file(), sibling


@pytest.mark.unit
def test_dockerfile_run_layers_match_model() -> None:
    mine = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    reference = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert _run_layers(mine) == _run_layers(reference)
    assert "DomainProduct_core" in mine.read_text(encoding="utf-8")


@pytest.mark.unit
def test_zarith_shim_is_byte_identical_to_fval() -> None:
    assert (ROCQ_DIR / "zarith_shim.ml").read_bytes() == (
        REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml"
    ).read_bytes()
    assert not (ROCQ_DIR / "float_shim.ml").exists()


@pytest.mark.unit
def test_rocq_sources_have_no_holes_and_stay_modular() -> None:
    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    violations: list[str] = []
    for name in V_FILES:
        raw = (ROCQ_DIR / name).read_bytes()
        assert b"\r" not in raw and b"\t" not in raw, name
        assert all(c < 128 for c in raw), name
        assert len(raw.decode("ascii").splitlines()) < 1500, f"{name} exceeds 1,500 lines"
        for lineno, line in enumerate(_rocq_source(name).splitlines(), 1):
            violations += [f"{name}:{lineno}: {m.group(1)}" for m in forbidden.finditer(line)]
    assert not violations, violations
    caches = [p for p in PROTO_ROOT.rglob("*") if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))]
    assert not caches


@pytest.mark.unit
def test_compcert_bridge_imports_upstream_without_mirrors() -> None:
    src = _rocq_source(BRIDGE)
    assert "From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep." in src
    assert "From compcert.common Require Import" in src
    assert "eval_funcall function_entry2" in src
    for name in V_FILES:
        if name != BRIDGE:
            assert "compcert" not in _rocq_source(name), f"{name} must not depend on CompCert"
    assert not re.search(r"^\s*(Inductive|Record)\s+(mem|val|expr|statement|block)\b", src, re.M)


@pytest.mark.unit
def test_every_theorem_is_under_print_assumptions() -> None:
    directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", _rocq_source("Extract.v"), re.M)
    assert len(directives) == len(set(directives))
    theorems = {f"{name[:-2]}.{t}" for name in V_FILES for t in _theorem_names(name)}
    assert set(directives) == theorems
    assert HEADLINE_THEOREMS <= theorems, sorted(HEADLINE_THEOREMS - theorems)
    assert not _theorem_names("Extract.v")


@pytest.mark.unit
def test_rocq_report_is_green_and_consistent() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["status"] == "passed"
    assert report["gates"] == list(GATE_NAMES)
    assert report["gates_passed"] == 6
    assert report["admitted_count"] == 0
    assert report["unexpected_axioms"] == []
    assert report["zero_custom_axioms"] is True
    for key in ("zero_obj_magic", "zero_assert_false", "zero_physical_equality", "zero_mutable_refs"):
        assert report[key] is True, key
    assert report["extraction_identical_to_committed"] is True
    total = sum(len(_theorem_names(name)) for name in V_FILES)
    assert report["theorem_count"] == total == report["assumptions_checked"]
    for name in V_FILES:
        assert report["theorems_by_file"][name] == len(_theorem_names(name)), name
        assert report["lemmas_by_file"][name] == len(_lemma_names(name)), name
    leaked = [
        t
        for t in report["stdlib_reals_only_theorems"] + report["stdlib_reals_and_compcert_theorems"]
        if not t.startswith("DomainProductCompCertBridge.")
    ]
    assert not leaked, f"theorems outside the bridge must be closed: {leaked}"
    assert report["extracted_sha256"] == {
        "extracted/domain_product_core_rocq.ml": _sha256(ROCQ_DIR / "extracted" / "domain_product_core_rocq.ml"),
        "extracted/domain_product_core_rocq.mli": _sha256(ROCQ_DIR / "extracted" / "domain_product_core_rocq.mli"),
    }
    assert report["zarith_shim_sha256"] == _sha256(ROCQ_DIR / "zarith_shim.ml")
    assert report["composition"]["sibling_theories"] == list(SIBLING_THEORIES)


@pytest.mark.unit
def test_extracted_ocaml_hygiene_and_api_surface() -> None:
    ml = (ROCQ_DIR / "extracted" / "domain_product_core_rocq.ml").read_text(encoding="utf-8")
    mli = (ROCQ_DIR / "extracted" / "domain_product_core_rocq.mli").read_text(encoding="utf-8")
    for text in (ml, mli):
        assert "Obj.magic" not in text
        assert "\r" not in text
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_src = _rocq_source("DomainProductApi.v")
    api = re.findall(r"^Definition\s+(api_[A-Za-z0-9_]+)", api_src, re.M)
    exported = re.search(r"api_exported_ops : Z := (\d+)\.", api_src)
    assert exported is not None
    assert int(exported.group(1)) == len(api) - 1
    mli_api = set(re.findall(r"^val\s+(api_[A-Za-z0-9_]+)\s*:", mli, re.M))
    assert mli_api == set(api)
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["exported_operations_count"] == len(api) - 1


@pytest.mark.unit
def test_witness_catalogue_matches_theorems_and_diff_report() -> None:
    raw = (ROCQ_DIR / "NegativeWitnesses.v").read_text(encoding="utf-8")
    rows = re.findall(r"^\s*WITNESS\s+stem=(\S+)\s+class=(\S+)\s+lines=(\S+)\s+diff=(\S+)\s*$", raw, re.M)
    assert {stem: (cls, None if diff == "none" else diff) for stem, cls, _l, diff in rows} == WITNESSES
    theorems = set(_theorem_names("NegativeWitnesses.v"))
    for stem in WITNESSES:
        assert any(t.startswith(f"refute_{stem}") for t in theorems), stem
        assert f"fixed_{stem}_satisfies_spec" in theorems, stem
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["negative_witness_count"] == len(WITNESSES)
    closed = set(report["closed_under_global_context_theorems"])
    assert {f"NegativeWitnesses.{t}" for t in theorems} <= closed


@pytest.mark.unit
def test_diff_report_is_green() -> None:
    report = _load_json(DIFF_DIR / "diff_report.json")
    assert report["status"] == "passed" and report["passed"] is True
    assert report["problems"] == []
    assert report["oracle_programs"] == 24
    assert len(report["domain_combinations"]) == 7
    partial = [r for r in report["part_b_oracle"] if r["partial"]]
    assert {r["mode"] for r in partial} == {"h_twice", "h_loop+"}
    for part in ("part_b_oracle", "part_c_snippets"):
        runs = report[part]
        assert len(runs) == report["configurations_per_part"] == (1 + 6 * 6) * 2, part
        assert all(r["misses"] == 0 and r["checks"] > 0 and not r.get("error") for r in runs), part
    probe = report["part_d_extracted_core"]
    assert probe["status"] == "passed"
    failures = {k: v for k, v in probe.items() if k.endswith("_failures") and not k.startswith("fmode_upstream") and v}
    assert not failures, failures
    assert probe["taint_upstream_violating_traces"] > 0
    assert probe["fmode_upstream_roundtrip_failures"] == 1
    assert all(report["part_e_extracted_replays"].values())
    live = {e["id"]: e for e in report["live_defects"]}
    assert set(live) == set(CONFIRMED_LIVE_DEFECTS)
    for ident, issue in CONFIRMED_LIVE_DEFECTS.items():
        entry = live[ident]
        assert entry["github_issue"] == issue
        assert entry["reproduced_live"] and entry["control_sound"] and entry["domain_product_core_sound"]


@pytest.mark.unit
def test_diff_generator_is_deterministic() -> None:
    import importlib.util

    spec = importlib.util.spec_from_file_location("diff_check", DIFF_DIR / "diff_check.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    a, rec_a = mod.gen_snippets(42, 20)
    b, rec_b = mod.gen_snippets(42, 20)
    assert a == b and rec_a == rec_b
    assert mod.parse_value("{1; 2; 3}") == [(1, 1, 0, 1), (2, 2, 0, 1), (3, 3, 0, 1)]
    assert mod.contains(mod.parse_value("[0..10],1%2"), 3)
    assert not mod.contains(mod.parse_value("[0..10],1%2"), 4)
    assert mod.contains(mod.parse_value("[--..--]"), -5)
    assert mod.needs_norec("cvalue,gauges,multidim") and not mod.needs_norec("cvalue,octagon")


@pytest.mark.unit
def test_markdown_hygiene() -> None:
    for path in MARKDOWN_DOCS:
        raw = path.read_bytes()
        assert b"\r" not in raw, path.name
        assert all(c < 128 for c in raw), path.name
        text = raw.decode("ascii")
        assert not EMOJI_RE.search(text), path.name
        for target in MD_LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"{path.name}: implicit relative link {target}"
            assert (path.parent / target).resolve().exists(), f"{path.name}: broken link {target}"
    assert "Status: `COMPLETED`" in PLAN_DOC.read_text(encoding="ascii")


def _docker_ready() -> bool:
    if os.environ.get("DOMAIN_PRODUCT_DOCKER_TESTS") != "1" or shutil.which("docker") is None:
        return False
    return subprocess.run(["docker", "info"], capture_output=True, check=False).returncode == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not _docker_ready(), reason="set DOMAIN_PRODUCT_DOCKER_TESTS=1 with Docker available")
def test_verify_sh_offline(tmp_path: Path) -> None:
    name = f"dp-verify-{uuid.uuid4().hex[:8]}"
    stage = tmp_path / "src"
    for sibling in (*SIBLING_DOMAINS, "domain-product-verified"):
        shutil.copytree(REPO_ROOT / sibling / "rocq", stage / sibling / "rocq")
    shutil.copytree(DIFF_DIR, stage / "domain-product-verified" / "diff")
    cmd = "cp -r /tmp/src /tmp/work && cd /tmp/work/domain-product-verified/rocq && timeout 3000 bash verify.sh"
    subprocess.run(
        ["docker", "create", "--name", name, "--network=none", "domain-product-rocq:local", "bash", "-lc", cmd],
        check=True,
        capture_output=True,
    )
    try:
        subprocess.run(["docker", "cp", f"{stage}/.", f"{name}:/tmp/src"], check=True, capture_output=True)
        run = subprocess.run(["docker", "start", "-a", name], capture_output=True, text=True, check=False)
        assert run.returncode == 0, run.stdout[-4000:] + run.stderr[-4000:]
        assert "Wrote rocq_report.json (status: passed, 6/6 gates)." in run.stdout
    finally:
        subprocess.run(["docker", "rm", "-f", name], capture_output=True, check=False)
