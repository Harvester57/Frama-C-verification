"""Host unit tests and offline Docker integration tests for numerors-verified/."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_NUMERORS_VERIFIED.md"

NUMERORS_V_FILES: tuple[str, ...] = (
    "NumScalar.v",
    "FieldInterval.v",
    "ErrorModel.v",
    "NumerorsValue.v",
    "NumerorsTransfer.v",
    "NumerorsDomain.v",
    "NumerorsCompCertBridge.v",
    "UpstreamModels.v",
    "NegativeWitnesses.v",
    "NumerorsApi.v",
    "Extract.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

SHIMS: tuple[str, ...] = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")

REQUIRED_API_OPS: tuple[str, ...] = (
    # Field_interval over rationals (17)
    "api_itv_singleton",
    "api_itv_top",
    "api_itv_join",
    "api_itv_is_included",
    "api_itv_narrow",
    "api_itv_neg",
    "api_itv_add",
    "api_itv_sub",
    "api_itv_mul",
    "api_itv_div",
    "api_itv_sqrt",
    "api_itv_backward_le",
    "api_itv_backward_ge",
    "api_itv_abs_bounds",
    "api_qsqrt_lo",
    "api_qsqrt_hi",
    "api_qlog2_floor",
    # IEEE754 error semantics (4)
    "api_elementary_abs",
    "api_linear_exact",
    "api_pow2_of",
    "api_normal_range",
    # Numerors values (17)
    "api_value_add",
    "api_value_sub",
    "api_value_mul",
    "api_value_div",
    "api_value_neg",
    "api_value_sqrt",
    "api_value_cast",
    "api_value_int_cast",
    "api_value_double_interval",
    "api_value_constant",
    "api_value_backward_le",
    "api_value_backward_eq",
    "api_value_join",
    "api_value_is_included",
    "api_value_narrow",
    "api_value_widen",
    "api_value_make",
    # Simple_memory domain (5)
    "api_env_assign",
    "api_env_remove",
    "api_env_join",
    "api_env_is_included",
    "api_env_find",
    # Upstream models (7)
    "api_elementary_upstream",
    "api_mul_exact_upstream",
    "api_linear_exact_master",
    "api_backward_gt_false_upstream",
    "api_backward_ne_false_upstream",
    "api_int_cast_upstream",
    "api_double_interval_upstream",
)

CONFIRMED_BUG_ISSUES: dict[str, int] = {
    "bug_elementary_log2_zero": 130,
    "bug_pow2_scaling_underflow": 131,
    "bug_backward_compare_on_reals": 132,
    "bug_int_to_float_cast_exact": 133,
    "bug_sqrt_infinite_bound_hang": 134,
    "bug_sqrt_absolute_scale": 135,
    "bug_double_interval_real_bounds": 136,
    "bug_represents_double_rounding": 137,
    "bug_cast_singleton_real_rounding": 138,
    "bug_sterbenz_zero_endpoint": 139,
}

LIVE_IDS: dict[str, int] = {
    "live_elementary_log2_zero": 130,
    "live_pow2_scaling_underflow": 131,
    "live_backward_compare_on_reals": 132,
    "live_backward_compare_on_reals_ne": 132,
    "live_int_to_float_cast_exact": 133,
    "live_sqrt_infinite_bound_hang": 134,
    "live_sqrt_relative_top_hang": 134,
    "live_sqrt_absolute_scale": 135,
    "live_double_interval_real_bounds": 136,
    "live_represents_double_rounding": 137,
    "live_cast_singleton_real_rounding": 138,
    "live_sterbenz_zero_endpoint": 139,
}

ORACLE_PREMISES: tuple[str, ...] = (
    "eft_vs_mpfr_mismatches",
    "bug_elementary_log2_zero",
    "bug_pow2_scaling_underflow",
    "bug_backward_compare_on_reals",
    "bug_int_to_float_cast_exact",
    "bug_sqrt_absolute_scale",
    "bug_double_interval_real_bounds",
    "bug_represents_double_rounding",
    "bug_cast_singleton_real_rounding",
    "bug_sterbenz_zero_endpoint",
)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
NUMERORS_ROCQ_IMAGE = "numerors-rocq:local"
ROCQ_VERIFY_TIMEOUT = 1200
DIFF_RUN_TIMEOUT = 2400


def _strip_coq_comments(src: str) -> str:
    """Remove (* ... *) nested comments from Rocq or OCaml source."""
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


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _extract_before_label(dockerfile: Path) -> str:
    lines = dockerfile.read_text(encoding="utf-8").splitlines()
    out: list[str] = []
    for line in lines:
        if line.startswith("LABEL "):
            break
        out.append(line)
    return "\n".join(out)


def _theorems(fname: str) -> list[str]:
    src = _strip_coq_comments((ROCQ_DIR / fname).read_text(encoding="utf-8"))
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", src, re.M)


@pytest.mark.unit
def test_required_files_exist() -> None:
    expected = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PLAN_DOC,
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        PROTO_ROOT / "docker" / "run_offline.sh",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "sig_check.ml",
        ROCQ_DIR / "gen_extract.py",
        ROCQ_DIR / "reals_allowlist.txt",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "extracted" / "numerors_core_rocq.ml",
        ROCQ_DIR / "extracted" / "numerors_core_rocq.mli",
        DIFF_DIR / "c99_numerors_oracle.c",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "seeded_snippets.py",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        DIFF_DIR / "live" / "check_live.py",
    ]
    expected += [ROCQ_DIR / f for f in NUMERORS_V_FILES]
    expected += [ROCQ_DIR / s for s in SHIMS]
    missing = [str(p) for p in expected if not p.is_file()]
    assert not missing, f"Missing required files: {missing}"


@pytest.mark.unit
def test_dockerfile_shares_run_layers_with_siblings() -> None:
    ours = _extract_before_label(PROTO_ROOT / "docker" / "Dockerfile.rocq")
    model_df = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert ours == _extract_before_label(model_df), "Dockerfile RUN layers before LABEL must match model-verified"


@pytest.mark.unit
@pytest.mark.parametrize("shim", SHIMS)
def test_shims_byte_identical_to_fval(shim: str) -> None:
    ours = (ROCQ_DIR / shim).read_bytes()
    fval = (REPO_ROOT / "fval-verified" / "rocq" / shim).read_bytes()
    assert ours == fval


@pytest.mark.unit
def test_dune_theory_composition() -> None:
    dune = (ROCQ_DIR / "dune").read_text(encoding="utf-8")
    assert "(name NumerorsVerified)" in dune
    m = re.search(r"\(theories\s+([^)]*)\)", dune)
    assert m is not None
    assert m.group(1).split() == [
        "Stdlib",
        "Flocq",
        "compcert",
        "IvalVerified",
        "FvalVerified",
        "OffsetmapVerified",
        "CvalueVerified",
        "ModelVerified",
    ]


@pytest.mark.unit
def test_rocq_sources_hygiene_and_zero_holes() -> None:
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(NUMERORS_V_FILES)

    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort|admit)\b"
    )
    for fname in NUMERORS_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"CR line ending in {fname}"
        assert b"\t" not in raw, f"TAB in {fname}"
        assert all(c <= 127 for c in raw), f"Non-ASCII byte in {fname}"
        assert len(raw.splitlines()) <= 1500, f"{fname} exceeds 1,500 lines"
        cleaned = _strip_coq_comments(raw.decode("utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            assert not forbidden.search(line), f"Forbidden token in {fname}:{lineno}: {line.strip()}"

    cache_files = (
        list(PROTO_ROOT.rglob("*.lia.cache"))
        + list(PROTO_ROOT.rglob("*.nia.cache"))
        + list(PROTO_ROOT.rglob("*.nra.cache"))
    )
    assert not cache_files, f"Solver cache files present: {cache_files}"


@pytest.mark.unit
def test_print_assumptions_cover_every_theorem() -> None:
    extract = _strip_coq_comments((ROCQ_DIR / "Extract.v").read_text(encoding="utf-8"))
    directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract, re.M)
    theorems = {f"{fname[:-2]}.{t}" for fname in NUMERORS_V_FILES if fname != "Extract.v" for t in _theorems(fname)}
    assert len(directives) == len(set(directives))
    assert set(directives) == theorems

    allow = set((ROCQ_DIR / "reals_allowlist.txt").read_text(encoding="utf-8").split())
    assert allow <= theorems
    # The two refutations decided by computation stay closed.
    assert "NegativeWitnesses.refute_buggy_elementary_log2_zero" not in allow
    assert "NegativeWitnesses.refute_buggy_sqrt_infinite_bound_hang" not in allow


@pytest.mark.unit
def test_extracted_ocaml_hygiene_and_interface() -> None:
    ml = (ROCQ_DIR / "extracted" / "numerors_core_rocq.ml").read_text(encoding="utf-8")
    mli = (ROCQ_DIR / "extracted" / "numerors_core_rocq.mli").read_text(encoding="utf-8")

    assert "\r" not in ml and "\r" not in mli
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)

    mli_ops = set(re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M))
    assert mli_ops == set(REQUIRED_API_OPS) | {"api_exported_ops"}

    sig = (ROCQ_DIR / "sig_check.ml").read_text(encoding="utf-8")
    block = re.search(r"\(\* BEGIN SIGNATURE \*\)(.*?)\(\* END SIGNATURE \*\)", sig, re.S)
    assert block is not None
    assert set(re.findall(r"^\s*val\s+(api_\w+)\s*:", block.group(1), re.M)) == mli_ops

    api = _strip_coq_comments((ROCQ_DIR / "NumerorsApi.v").read_text(encoding="utf-8"))
    m = re.search(r"Definition api_exported_ops : Z := (\d+)\.", api)
    assert m is not None and int(m.group(1)) == len(REQUIRED_API_OPS)


@pytest.mark.unit
def test_rocq_report_gates_and_counts() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
    assert report["domain"] == "Numerors_core"
    assert report["admitted_count"] == 0
    assert report["zero_custom_axioms"] is True
    assert report["zero_obj_magic"] is True
    assert report["zero_assert_false"] is True
    assert report["zero_physical_equality"] is True
    assert report["zero_mutable_refs"] is True
    assert report["shims_identical_to_fval"] is True
    assert report["extraction_byte_identical_to_committed"] is True
    assert report["exported_operations_count"] == len(REQUIRED_API_OPS)
    assert report["assumptions_checked"] == report["theorem_count"]
    assert report["closed_under_global_context_count"] + report["stdlib_reals_only_count"] == report["theorem_count"]
    allow = set((ROCQ_DIR / "reals_allowlist.txt").read_text(encoding="utf-8").split())
    assert set(report["stdlib_reals_only_theorems"]) == allow
    assert report["stdlib_reals_only_count"] == len(allow)
    assert report["unexpected_axioms"] == []
    assert report["ocaml_compile_ok"] is True
    assert report["signature_check_ok"] is True
    assert set(report["smoke_checks"]) == set(CONFIRMED_BUG_ISSUES)

    assert set(report["composition"]["sibling_theories"]) == {
        "IvalVerified",
        "FvalVerified",
        "OffsetmapVerified",
        "CvalueVerified",
        "ModelVerified",
    }
    bridge = report["compcert_bridge"]
    assert bridge["zero_custom_axioms"] is True
    assert {
        "Float.add",
        "Float.sub",
        "Float.mul",
        "Float.div",
        "Float.sqrt",
        "Float.to_single",
        "Float.of_long",
        "Float32.add",
        "Float32.mul",
    } <= set(bridge["operations_covered"])

    assert set(report["negative_witnesses"]) == set(CONFIRMED_BUG_ISSUES)
    for bug_id, issue in CONFIRMED_BUG_ISSUES.items():
        assert report["negative_witnesses"][bug_id] == "refuted"
        detail = report["negative_witness_details"][bug_id]
        assert detail["github_issue"] == issue
        assert len(detail["refutations"]) >= 1
        assert len(detail["fixed_theorems"]) >= 1


@pytest.mark.unit
def test_compcert_and_flocq_bridge_direct_upstream_imports() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "NumerorsCompCertBridge.v").read_text(encoding="utf-8"))
    assert "From compcert.lib Require Import Integers Floats IEEE754_extra." in src
    assert "From Flocq Require Import Core.Core IEEE754.Binary." in src
    for lemma in (
        "Bplus_correct",
        "Bminus_correct",
        "Bmult_correct",
        "Bdiv_correct",
        "Bsqrt_correct",
        "Bconv_correct",
        "BofZ_correct",
    ):
        assert lemma in src, lemma
    # No CompCert or Flocq mirror: no float type is redefined in this stage.
    for fname in NUMERORS_V_FILES:
        text = _strip_coq_comments((ROCQ_DIR / fname).read_text(encoding="utf-8"))
        assert not re.search(r"^\s*Inductive\s+binary_float\b", text, re.M), fname


@pytest.mark.unit
def test_int_cast_composes_ival_verified() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "NumerorsTransfer.v").read_text(encoding="utf-8"))
    assert "From IvalVerified Require IvalSpec." in src
    assert "IvalSpec.gamma iv n" in src
    assert "Theorem int_cast_v_sound" in src


@pytest.mark.unit
def test_diff_report_parts() -> None:
    report = _load_json(DIFF_DIR / "diff_report.json")
    assert report["passed"] is True
    # #139 is a regression of Frama-C master: run_diff.sh takes the target from the Frama-C it runs.
    target = "beta" if report["frama_c_version"].startswith("34.0~beta") else "master"

    oracle = report["part_a_c99_mpfr_oracle"]
    assert oracle["byte_identical"] is True
    assert len(oracle["builds"]) == 4
    assert oracle["concrete_results"] >= 8000
    assert oracle["premises_hold"] is True
    assert set(oracle["witness_premises"]) == set(ORACLE_PREMISES)
    assert all(v == 0 for v in oracle["witness_premises"].values())

    live = report["part_b_live_reproducers"]
    assert live["all_reproduced"] is True
    assert live["target"] == target
    assert live["frama_c_version"] == report["frama_c_version"]
    cases = {c["id"]: c for c in live["cases"]}
    assert set(cases) == set(LIVE_IDS)
    for live_id, issue in LIVE_IDS.items():
        entry = cases[live_id]
        assert entry["issue"] == issue
        assert entry["passed"] is True
        assert entry["control_ok"] is True
        # The master-only regression reproduces on master and stays sound on 34.0~beta.
        assert entry["reproduced"] is (live_id != "live_sterbenz_zero_endpoint" or target == "master")

    snippets = report["part_c_seeded_snippets"]
    assert snippets["programs"] >= 40
    assert snippets["framac_crashes"] == 0
    assert snippets["framac_soundness_failures"] == 0
    assert snippets["variables_checked"] > 200

    probe = report["part_d_e_direct_and_extraction"]
    assert probe["passed"] is True
    assert probe["random_cases"] >= 3000
    names = {c["name"]: c["ok"] for c in probe["checks"]}
    assert all(names.values())
    for required in (
        "D1_upstream_mul_crashes_on_zero_float_interval",
        "D3_upstream_field_interval_sound",
        "E3_extracted_field_interval_sound",
        "D4_upstream_ieee754_sound_on_singletons",
        "E4_extracted_value_sound_on_singletons",
        "D5_pow2_scaling_underflow_reproduced",
        "D5_backward_compare_on_reals_reproduced",
        "D5_sqrt_absolute_scale_reproduced",
        "D5_cast_singleton_real_rounding_reproduced",
        "E5_pow2_scaling_underflow_fixed",
        "E5_backward_compare_on_reals_fixed",
        "E5_sqrt_absolute_scale_fixed",
        "E5_cast_singleton_real_rounding_fixed",
    ):
        assert required in names, required
    sterbenz = (
        "D5_sterbenz_zero_endpoint_reproduced" if target == "master" else "D5_sterbenz_zero_endpoint_control_beta"
    )
    assert sterbenz in names
    assert "E5_sterbenz_zero_endpoint_fixed" in names


@pytest.mark.unit
def test_live_master_report_when_present() -> None:
    path = DIFF_DIR / "live_master_report.json"
    if not path.is_file():
        pytest.skip("live_master_report.json is produced by run_offline.sh live-master")
    report = _load_json(path)
    assert report["target"] == "master"
    assert report["all_reproduced"] is True


@pytest.mark.unit
def test_markdown_docs_links_and_hygiene() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for doc in MARKDOWN_DOCS:
        raw = doc.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {doc}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"Emoji found in {doc}"
        for match in link_re.finditer(text):
            target = match.group(1)
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"Non-explicit relative link {target!r} in {doc}"
            rel_path = target.split("#", 1)[0]
            resolved = (doc.parent / rel_path).resolve()
            assert resolved.exists(), f"Broken link {target!r} in {doc}"
    assert "COMPLETED" in PLAN_DOC.read_text(encoding="utf-8")
    tcb = (PROTO_ROOT / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "Scope and Modeling Caveats" in tcb


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_rocq_verify(tmp_path: Path) -> None:
    stage = tmp_path / "verify_stage"
    for dom in (*SIBLING_DOMAINS, "numerors-verified"):
        shutil.copytree(REPO_ROOT / dom / "rocq", stage / dom / "rocq")
    create = subprocess.run(
        [
            "docker",
            "create",
            "--network=none",
            "-e",
            "EXPECT_COMMITTED_EXTRACTION=1",
            NUMERORS_ROCQ_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/src /tmp/work && cd /tmp/work/numerors-verified/rocq && bash verify.sh",
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cid = create.stdout.strip()
    try:
        subprocess.run(["docker", "cp", str(stage), f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(
            ["docker", "start", "-a", cid], capture_output=True, text=True, timeout=ROCQ_VERIFY_TIMEOUT
        )
        assert res.returncode == 0, res.stdout[-2000:] + "\n" + res.stderr[-2000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], capture_output=True)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_diff(tmp_path: Path) -> None:
    stage = tmp_path / "diff_stage"
    shutil.copytree(PROTO_ROOT, stage / "numerors-verified")
    create = subprocess.run(
        [
            "docker",
            "create",
            "--network=none",
            "--memory=6g",
            "-e",
            "DIFF_OUT=/tmp/diff_report.json",
            "--entrypoint",
            "bash",
            FRAMAC_IMAGE,
            "-c",
            "cp -r /tmp/src /tmp/work && cd /tmp/work/numerors-verified && bash diff/run_diff.sh",
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cid = create.stdout.strip()
    try:
        subprocess.run(["docker", "cp", str(stage), f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(["docker", "start", "-a", cid], capture_output=True, text=True, timeout=DIFF_RUN_TIMEOUT)
        assert res.returncode == 0, res.stdout[-2000:] + "\n" + res.stderr[-2000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], capture_output=True)
