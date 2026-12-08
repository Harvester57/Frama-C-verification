"""Host unit tests and offline Docker integration tests for builtins-float-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_BUILTINS_FLOAT_VERIFIED.md"

BUILTINS_FLOAT_V_FILES: tuple[str, ...] = (
    "FloatBuiltinTypes.v",
    "IEEE754Helpers.v",
    "PowParity.v",
    "FloatBuiltins.v",
    "FloatPow.v",
    "FloatFmod.v",
    "FloatBuiltinWrapper.v",
    "SplitMiscBuiltins.v",
    "BuiltinsFloatCompCertBridge.v",
    "NegativeWitnesses.v",
    "BuiltinsFloatApi.v",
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
    # Float_interval transformers behind builtins_float.ml (21)
    "api_exp",
    "api_atan",
    "api_log",
    "api_log10",
    "api_asin",
    "api_acos",
    "api_cos",
    "api_sin",
    "api_pow",
    "api_pow_upstream",
    "api_fmod",
    "api_atan2",
    "api_sqrt",
    "api_fabs",
    "api_floor",
    "api_ceil",
    "api_trunc",
    "api_round",
    "api_next_float",
    "api_prev_float",
    "api_pi_up",
    # Cvalue wrapper (5)
    "api_remove_special",
    "api_builtin_arity1_double",
    "api_builtin_arity2_double",
    "api_builtin_arity1_float",
    "api_builtin_arity2_float",
    # Split, watchpoint, min/max (7)
    "api_split_v",
    "api_aux_split",
    "api_aux_split_upstream",
    "api_add_watch",
    "api_add_watch_upstream",
    "api_abstract_min",
    "api_abstract_max",
    # Contract-only builtins (2)
    "api_interval_contract",
    "api_float_interval_contract",
)

CONFIRMED_BUG_ISSUES: dict[str, int] = {
    "bug_pow_nan_special_values": 106,
    "bug_split_level_overflow": 107,
    "bug_ieee754_elementary_threshold": 108,
    "bug_ieee754_exactness_on_reals": 109,
    "bug_watch_outside_fatal": 110,
}

LIVE_IDS: dict[str, int] = {
    "live_pow_nan_special_values": 106,
    "live_split_level_overflow": 107,
    "live_ieee754_elementary_threshold": 108,
    "live_ieee754_exactness_on_reals": 109,
    "live_watch_outside_fatal": 110,
}

ANNEX_F_PREMISES: tuple[str, ...] = (
    "pow_zero_spec",
    "pow_one_spec",
    "pow_nan_spec",
    "powf_zero_spec",
    "powf_one_spec",
    "fmod_nan_spec",
    "fmod_abs_spec",
    "fmod_bound_spec",
    "fmodf_bound_spec",
    "cos_sin_range",
    "cosf_sinf_range",
    "atan2_pi_up_range",
    "monotone_samples",
    "adjacent_monotone",
)

PART_E_OTHER_OPERATIONS: tuple[str, ...] = (
    "next_prev_float",
    "float_interval_contract",
    "split",
    "watch_min_max",
    "remove_special",
)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
BUILTINS_FLOAT_ROCQ_IMAGE = "builtins-float-rocq:local"
ROCQ_VERIFY_TIMEOUT = 900
DIFF_RUN_TIMEOUT = 1800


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
        ROCQ_DIR / "extracted" / "builtins_float_core_rocq.ml",
        ROCQ_DIR / "extracted" / "builtins_float_core_rocq.mli",
        DIFF_DIR / "c99_builtins_float_oracle.c",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "seeded_snippets.py",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        DIFF_DIR / "c99_transcendental_premises.c",
        DIFF_DIR / "run_premises.sh",
        DIFF_DIR / "premises_report.json",
        DIFF_DIR / "live" / "check_live.py",
        DIFF_DIR / "live" / "bf01_pow_nan_special_values.c",
        DIFF_DIR / "live" / "bf02_split_level_overflow.c",
        DIFF_DIR / "live" / "bf03_watch_outside_fatal.c",
        DIFF_DIR / "live" / "bf04_ieee754_elementary_threshold.c",
        DIFF_DIR / "live" / "bf05_ieee754_exactness_on_reals.c",
    ]
    expected += [ROCQ_DIR / f for f in BUILTINS_FLOAT_V_FILES]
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
    assert "(name BuiltinsFloatVerified)" in dune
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
    assert on_disk == sorted(BUILTINS_FLOAT_V_FILES)

    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for fname in BUILTINS_FLOAT_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"CR line ending in {fname}"
        assert b"\t" not in raw, f"TAB in {fname}"
        assert all(c <= 127 for c in raw), f"Non-ASCII byte in {fname}"
        assert len(raw.splitlines()) < 1500, f"{fname} exceeds 1,500 lines"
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
    theorems = {
        f"{fname[:-2]}.{t}" for fname in BUILTINS_FLOAT_V_FILES if fname != "Extract.v" for t in _theorems(fname)
    }
    assert len(directives) == len(set(directives))
    assert set(directives) == theorems

    allow = set((ROCQ_DIR / "reals_allowlist.txt").read_text(encoding="utf-8").split())
    assert allow <= theorems
    # Discrete layers stay closed: no split, watch, wrapper or contract theorem is allowlisted.
    for prefix in ("SplitMiscBuiltins.", "FloatBuiltinWrapper.", "FloatBuiltinTypes."):
        assert not any(t.startswith(prefix) for t in allow), prefix


@pytest.mark.unit
def test_extracted_ocaml_hygiene_and_interface() -> None:
    ml = (ROCQ_DIR / "extracted" / "builtins_float_core_rocq.ml").read_text(encoding="utf-8")
    mli = (ROCQ_DIR / "extracted" / "builtins_float_core_rocq.mli").read_text(encoding="utf-8")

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


@pytest.mark.unit
def test_rocq_report_gates_and_counts() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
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
    assert set(report["smoke_checks"]) >= {
        "bug_pow_nan_special_values",
        "bug_split_level_overflow",
        "bug_watch_outside_fatal",
        "builtin_wrapper",
        "fmod",
        "contracts",
    }

    assert set(report["composition"]["sibling_theories"]) == {
        "IvalVerified",
        "FvalVerified",
        "OffsetmapVerified",
        "CvalueVerified",
        "ModelVerified",
    }
    bridge = report["compcert_bridge"]
    assert bridge["zero_custom_axioms"] is True
    assert {"Float.abs", "Float.sqrt", "Float32.abs", "Float32.sqrt", "Vfloat", "Vsingle"} <= set(
        bridge["operations_covered"]
    )

    for bug_id, issue in CONFIRMED_BUG_ISSUES.items():
        assert report["negative_witnesses"][bug_id] == "refuted"
        detail = report["negative_witness_details"][bug_id]
        assert detail["github_issue"] == issue
        assert len(detail["refutations"]) >= 1
        assert len(detail["fixed_theorems"]) >= 1


@pytest.mark.unit
def test_compcert_bridge_direct_upstream_imports() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "BuiltinsFloatCompCertBridge.v").read_text(encoding="utf-8"))
    assert "From compcert.lib Require Import Integers Floats." in src
    assert "From compcert.common Require Import Values." in src
    assert "FvalCompCertBridge" in src


@pytest.mark.unit
def test_make_unknown_composes_model_add_binding() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "SplitMiscBuiltins.v").read_text(encoding="utf-8"))
    assert "From ModelVerified Require Import ModelTypes LmapModel." in src
    assert "m_add_binding_sound" in src
    assert "Theorem make_unknown_sound" in src


@pytest.mark.unit
def test_diff_report_parts() -> None:
    report = _load_json(DIFF_DIR / "diff_report.json")
    assert report["passed"] is True

    oracle = report["part_a_c99_oracle"]
    assert oracle["byte_identical"] is True
    assert len(oracle["builds"]) == 6
    assert oracle["lines"] > 8000
    assert oracle["premises_hold"] is True
    assert set(oracle["annex_f_premises"]) == set(ANNEX_F_PREMISES)
    assert all(v == 0 for v in oracle["annex_f_premises"].values())

    live = report["part_b_live_reproducers"]
    assert live["all_reproduced"] is True
    for live_id, issue in LIVE_IDS.items():
        entry = live["reproducers"][live_id]
        assert entry["github_issue"] == issue
        assert entry["reproduced"] is True

    snippets = report["part_c_seeded_snippets"]
    assert snippets["programs"] >= 40
    assert snippets["framac_crashes"] == 0
    assert snippets["framac_soundness_failures"] == 0

    probe = report["part_d_e_direct_and_extraction"]
    assert probe["passed"] is True
    part = probe["part_d_e"]
    assert part["live_unsound_unexplained"] == 0
    assert part["live_unsound"] == part["live_unsound_known_bug_pow_nan_special_values"]
    assert part["live_unsound_known_bug_pow_nan_special_values"] > 0
    assert part["rocq_unsound"] == 0
    assert part["rocq_crash"] == 0
    assert part["samples"] > 1_000_000
    ops = part["by_operation"]
    for name in ("pow", "fmod", "atan2", "exp", "log", "sqrt", "cos", "sin"):
        assert f"D1.{name}" in ops
        assert f"D2.{name}f" in ops
    other = probe["part_e_other_operations"]
    assert set(other) == set(PART_E_OTHER_OPERATIONS)
    for name in PART_E_OTHER_OPERATIONS:
        assert other[name]["checks"] > 1000, name
        assert other[name]["failures"] == 0, name


TRANSCENDENTAL_PREMISES: tuple[str, ...] = (
    "pow_pos_spec",
    "pow_neg_even_spec",
    "pow_neg_odd_spec",
    "pow_nonint_spec",
    "powf_pos_spec",
    "powf_neg_even_spec",
    "powf_neg_odd_spec",
    "powf_nonint_spec",
    "cos_sin_shape",
    "cosf_sinf_shape",
    "atan2_mono_spec",
    "fmod_neg_small_spec",
    "fmodf_neg_small_spec",
)


@pytest.mark.unit
def test_precise_pow_and_cos_sin_premises_are_explicit() -> None:
    builtins = _strip_coq_comments((ROCQ_DIR / "FloatBuiltins.v").read_text(encoding="utf-8"))
    pow_v = _strip_coq_comments((ROCQ_DIR / "FloatPow.v").read_text(encoding="utf-8"))
    parity = _strip_coq_comments((ROCQ_DIR / "PowParity.v").read_text(encoding="utf-8"))
    api = _strip_coq_comments((ROCQ_DIR / "BuiltinsFloatApi.v").read_text(encoding="utf-8"))
    # cos / sin: window evaluation, sound under the shape premise.
    m = re.search(r"Theorem cos_sin_sound :(.*?)Proof\.", builtins, re.S)
    assert m is not None and "cos_sin_shape sec f" in m.group(1)
    assert "Definition cos_sin_shape" in builtins and "Theorem cos_sin_window" in builtins
    assert "(cos_sin_sec p) f v" in api and "16777216" in api
    # pow: corner evaluation on parity-split boxes, sound under pow_mono_spec.
    m = re.search(r"Theorem pow_sound :(.*?)Proof\.", pow_v, re.S)
    assert m is not None
    for premise in ("pow_zero_spec", "pow_one_spec", "pow_nan_spec", "pow_mono_spec Hp Hm pw"):
        assert premise in m.group(1), premise
    for name in ("pow_pos_spec", "pow_neg_spec", "pow_nonint_spec", "pow_mono_spec"):
        assert f"Definition {name}" in pow_v, name
    assert "pow_general" not in pow_v and "pow_general" not in builtins
    for name in ("split_even_cover", "split_odd_cover", "split_even_ends", "split_odd_ends", "nonint_cover"):
        assert f"Theorem {name}" in parity, name
    # atan2: corner evaluation in binary64 under atan2_mono_spec, fallback in binary32.
    m = re.search(r"Theorem atan2_sound :(.*?)Proof\.", builtins, re.S)
    assert m is not None and "precise = true -> atan2_mono_spec at2" in m.group(1)
    assert "Definition atan2_precise" in api and "Single => false" in api
    # fmod: upstream positive_fmod, sound under C99 facts only; continuity proved.
    fmod_v = _strip_coq_comments((ROCQ_DIR / "FloatFmod.v").read_text(encoding="utf-8"))
    m = re.search(r"Theorem fmod_sound :(.*?)Proof\.", fmod_v, re.S)
    assert m is not None
    for premise in ("fmod_neg_spec", "fmod_small_spec", "fmod_exact_spec"):
        assert premise in m.group(1), premise
    for name in ("floor_div_ZR", "positive_fmod_sound", "fmod_wf"):
        assert f"Theorem {name}" in fmod_v, name
    assert "Definition fmod_continuous" in fmod_v and "mode_ZR" in fmod_v
    # Upstream constants: m_pi (13176796 * 2^-22) and m_pi / 4 in single precision.
    assert "mode_NE 13176796)" in api and "4194304" in api


@pytest.mark.unit
def test_transcendental_premises_report() -> None:
    report = _load_json(DIFF_DIR / "premises_report.json")
    assert report["passed"] is True
    assert report["byte_identical"] is True
    assert len(report["builds"]) == 6
    assert set(report["violations"]) == set(TRANSCENDENTAL_PREMISES)
    assert set(report["checks"]) == set(TRANSCENDENTAL_PREMISES)
    assert all(v == 0 for v in report["violations"].values())
    assert all(report["checks"][p] > 10000 for p in TRANSCENDENTAL_PREMISES)
    assert report["total_checks"] == sum(report["checks"].values())


@pytest.mark.unit
def test_float_interval_contract_uses_ieee_order() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "SplitMiscBuiltins.v").read_text(encoding="utf-8"))
    assert "Theorem float_interval_contract_signed_zeros" in src
    assert "flt_ieee_le prec emax mn mx" in src
    assert "widen_zero_lo" in src and "widen_zero_hi" in src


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


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_rocq_verify(tmp_path: Path) -> None:
    stage = tmp_path / "verify_stage"
    for dom in (*SIBLING_DOMAINS, "builtins-float-verified"):
        shutil.copytree(REPO_ROOT / dom / "rocq", stage / dom / "rocq")

    create = subprocess.run(
        [
            "docker",
            "create",
            "--network=none",
            "-e",
            "EXPECT_COMMITTED_EXTRACTION=1",
            BUILTINS_FLOAT_ROCQ_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/src /tmp/work && cd /tmp/work/builtins-float-verified/rocq && bash verify.sh",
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
    shutil.copytree(PROTO_ROOT, stage / "builtins-float-verified")
    create = subprocess.run(
        [
            "docker",
            "create",
            "--network=none",
            "-e",
            "DIFF_OUT=/tmp/diff_report.json",
            "--entrypoint",
            "bash",
            FRAMAC_IMAGE,
            "-c",
            "cp -r /tmp/src /tmp/work && cd /tmp/work/builtins-float-verified && bash diff/run_diff.sh",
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
