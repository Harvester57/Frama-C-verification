"""Host unit tests and Docker integration tests for cvalue-verified/."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent

REQUIRED_CVALUE_OPS: tuple[str, ...] = (
    # 43 Unified Ival ops
    "api_iv_bottom",
    "api_iv_zero",
    "api_iv_one",
    "api_iv_top",
    "api_iv_inject_singleton",
    "api_iv_inject_set",
    "api_iv_inject_range",
    "api_iv_inject_interval",
    "api_iv_inject_float32",
    "api_iv_inject_float64",
    "api_iv_is_bottom",
    "api_iv_is_zero",
    "api_iv_is_int",
    "api_iv_is_float",
    "api_iv_contains_zero",
    "api_iv_contains_non_zero",
    "api_iv_cardinal_zero_or_one",
    "api_iv_project_small_set",
    "api_iv_is_included",
    "api_iv_join",
    "api_iv_narrow",
    "api_iv_widen",
    "api_iv_add_int",
    "api_iv_sub_int",
    "api_iv_mul",
    "api_iv_div",
    "api_iv_c_rem",
    "api_iv_cast_int_to_int",
    "api_iv_bitwise_and",
    "api_iv_bitwise_or",
    "api_iv_bitwise_xor",
    "api_iv_bitwise_not",
    "api_iv_shift_left",
    "api_iv_shift_right",
    "api_iv_forward_comp_int",
    "api_iv_backward_comp_int_left",
    "api_iv_backward_mult_int_left",
    "api_iv_reinterpret_as_float",
    "api_iv_reinterpret_as_int",
    "api_iv_cast_float_to_int",
    "api_iv_cast_int_to_float",
    "api_iv_cast_float_to_int_inverse",
    "api_iv_cast_int_to_float_inverse",
    # 48 Cvalue.V ops
    "api_cv_bottom",
    "api_cv_top",
    "api_cv_top_int",
    "api_cv_singleton_zero",
    "api_cv_inject_int",
    "api_cv_inject_ival",
    "api_cv_inject_float32",
    "api_cv_inject_float64",
    "api_cv_inject_ptr",
    "api_cv_is_bottom",
    "api_cv_is_arithmetic",
    "api_cv_is_isotropic",
    "api_cv_contains_zero",
    "api_cv_contains_non_zero",
    "api_cv_cardinal_zero_or_one",
    "api_cv_may_reach",
    "api_cv_topify_with_origin",
    "api_cv_filter_base",
    "api_cv_remove_escaping_locals",
    "api_cv_replace_base",
    "api_cv_is_included",
    "api_cv_join",
    "api_cv_narrow",
    "api_cv_widen",
    "api_cv_anisotropic_cast",
    "api_cv_extract_bits",
    "api_cv_shift_bits",
    "api_cv_merge_neutral_element",
    "api_cv_merge_distinct_bits",
    "api_cv_add_untyped",
    "api_cv_sub_untyped_pointwise",
    "api_cv_cast_int_to_int",
    "api_cv_mul",
    "api_cv_div",
    "api_cv_c_rem",
    "api_cv_shift_left",
    "api_cv_shift_right",
    "api_cv_bitwise_and",
    "api_cv_bitwise_or",
    "api_cv_bitwise_xor",
    "api_cv_bitwise_not",
    "api_cv_forward_comp_int",
    "api_cv_backward_comp_int_left",
    "api_cv_backward_comp_float32_left_true",
    "api_cv_backward_comp_float32_left_false",
    "api_cv_backward_comp_float64_left_true",
    "api_cv_backward_comp_float64_left_false",
    "api_cv_backward_mult_int_left",
    # 15 Cvalue_forward & Cvalue_backward ops
    "api_assume_non_zero",
    "api_assume_bounded",
    "api_assume_not_nan",
    "api_assume_pointer",
    "api_assume_aligned",
    "api_assume_comparable",
    "api_forward_unop",
    "api_forward_binop_int",
    "api_forward_binop_float",
    "api_forward_cast",
    "api_rewrap_integer",
    "api_reinterpret",
    "api_backward_unop",
    "api_backward_binop",
    "api_backward_cast",
)

WAVE2_EXTENDED_CVALUE_OPS: tuple[str, ...] = (
    # 33 extended Int_val ops
    "api_iv_join_v2",
    "api_iv_join_int_v2",
    "api_iv_diff_if_one",
    "api_iv_diff",
    "api_iv_backward_comp_int_left_full",
    "api_iv_widen_full",
    "api_iv_cardinal",
    "api_iv_intersects",
    "api_iv_link",
    "api_iv_add_under",
    "api_iv_add_singleton",
    "api_iv_neg",
    "api_iv_abs",
    "api_iv_scale",
    "api_iv_scale_div",
    "api_iv_scale_div_under",
    "api_iv_scale_rem",
    "api_iv_subdivide",
    "api_iv_extract_bits",
    "api_iv_create_all_values",
    "api_iv_all_values",
    "api_iv_complement_under",
    "api_iv_add_int_v2",
    "api_iv_sub_int_v2",
    "api_iv_mul_v2",
    "api_iv_div_v2",
    "api_iv_ediv_v2",
    "api_iv_c_rem_v2",
    "api_iv_shift_left_v2",
    "api_iv_shift_right_v2",
    "api_iv_bitwise_and_precise",
    "api_iv_bitwise_or_precise",
    "api_iv_bitwise_xor_precise",
    # 7 extended Ival ops
    "api_ival_narrow_full",
    "api_ival_intersects_v2",
    "api_ival_reinterpret_as_int_v2",
    "api_ival_extract_bits_v2",
    "api_ival_subdivide",
    "api_ival_cardinal",
    "api_ival_cardinal_zero_or_one",
    # 19 extended Cvalue.V ops
    "api_cv_contains_zero_v2",
    "api_cv_cardinal_zero_or_one_v2",
    "api_cv_intersects_v2",
    "api_cv_forward_comp_int_v2",
    "api_cv_diff_if_one",
    "api_cv_backward_comp_int_left_v2",
    "api_cv_cast_int_to_int_v2",
    "api_cv_reinterpret_as_int_v2",
    "api_cv_add_untyped_v2",
    "api_cv_add_untyped_under",
    "api_cv_sub_untyped_pointwise_v2",
    "api_cv_bitwise_or_v2",
    "api_cv_bitwise_and_v2",
    "api_cv_bitwise_xor_v2",
    "api_cv_extract_bits_v2",
    "api_cv_shift_bits_v2",
    "api_cv_merge_distinct_bits_v2",
    "api_cv_all_values_v2",
    "api_cv_anisotropic_cast_v2",
)

KNOWN_CVALUE_BUG_IDS: tuple[str, ...] = (
    "bug_int_val_forward_comp",
    "bug_ival_narrow_zero_neg_zero",
    "bug_cvalue_cast_int_to_float_inverse_int",
    "bug_cvalue_merge_distinct_bits_float",
    "bug_cvalue_cast_int_to_int_float",
    "bug_cvalue_forward_assume_pointer_float",
    "bug_cvalue_forward_binop_int_float",
    "bug_cvalue_backward_binop_float",
)

SHARED_SHIM_FILES: tuple[str, ...] = (
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\ufe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")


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
            i += 1
    return "".join(out)


def _strip_rocq_comments(src: str) -> str:
    """Remove (* ... *) nested comments from Rocq (.v) source."""
    return _strip_ocaml_comments(src)


def _run_offline_docker_job(
    image: str,
    command: list[str],
    copy_src: Path,
    container_src: str,
    container_out: str,
    host_out: Path,
    *,
    entrypoint: str | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Run an offline (--network=none) Docker container using docker cp for host isolation."""
    create_cmd = ["docker", "create", "--network=none"]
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
            timeout=60,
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


def _assert_rocq_report_valid(rdata: dict[str, object]) -> None:
    """Validate all mandatory invariants of cvalue-verified/rocq/rocq_report.json."""
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["exported_operations_count"] == len(REQUIRED_CVALUE_OPS) + len(WAVE2_EXTENDED_CVALUE_OPS)
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True

    assumptions_checked = rdata["assumptions_checked"]
    closed_count = rdata["closed_under_global_context_count"]
    reals_count = rdata["stdlib_reals_only_count"]
    theorem_count = rdata["theorem_count"]
    total_stmts = rdata["total_proved_statements"]
    assert isinstance(assumptions_checked, int) and assumptions_checked >= 569
    assert isinstance(closed_count, int) and closed_count > 0
    assert isinstance(reals_count, int) and reals_count == assumptions_checked - closed_count
    assert isinstance(theorem_count, int) and theorem_count >= 569
    assert isinstance(total_stmts, int) and total_stmts >= 800

    witnesses = rdata["negative_witnesses"]
    assert isinstance(witnesses, dict) and len(witnesses) >= 12
    for expected_w in (
        "refute_buggy_ival_intersects_bottom",
        "refute_buggy_ival_intersects_nan_unsound",
        "refute_buggy_ival_intersects_signed_zeros",
    ):
        assert expected_w in witnesses, f"Missing Bug 10 negative witness: {expected_w}"
    for name, status in witnesses.items():
        assert status == "refuted", f"Negative witness {name} was not refuted (status={status!r})"

    cc_bridge = rdata["compcert_bridge"]
    assert isinstance(cc_bridge, dict)
    assert "3.18" in str(cc_bridge.get("upstream_reference", ""))
    assert isinstance(cc_bridge.get("bridge_theorem_count"), int) and cc_bridge["bridge_theorem_count"] >= 60
    assert cc_bridge["zero_custom_axioms"] is True

    om_bridge = rdata["offsetmap_bridge"]
    assert isinstance(om_bridge, dict)
    assert isinstance(om_bridge.get("bridge_theorem_count"), int) and om_bridge["bridge_theorem_count"] >= 54
    assert om_bridge["zero_custom_axioms"] is True


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        "rocq/CvalTypes.v",
        "rocq/IntSet.v",
        "rocq/IvalUnified.v",
        "rocq/CvalSpec.v",
        "rocq/CvalLattice.v",
        "rocq/CvalPointerArith.v",
        "rocq/CvalForwardBackward.v",
        "rocq/CvalApi.v",
        "rocq/CvalCompCertBridge.v",
        "rocq/CvalOffsetmapBridge.v",
        "rocq/IntValExt.v",
        "rocq/IntValBitwise.v",
        "rocq/IvalExt.v",
        "rocq/CvalExt.v",
        "rocq/CvalApiExt.v",
        "rocq/NegativeWitnesses.v",
        "rocq/Extract.v",
        "rocq/zarith_shim.ml",
        "rocq/float_shim.ml",
        "rocq/float_shim_stubs.c",
        "rocq/extracted/cvalue_core_rocq.ml",
        "rocq/extracted/cvalue_core_rocq.mli",
        "rocq/verify.sh",
        "diff/c99_cvalue_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "tests/test_cvalue_verified.py",
        "README.md",
        "TCB_AUDIT.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"

    rocq_dir = PROTO_ROOT / "rocq"
    cache_files = [
        p.relative_to(PROTO_ROOT).as_posix()
        for p in sorted(rocq_dir.rglob("*"))
        if p.is_file() and p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
    ]
    assert not cache_files, f"Unexpected Rocq solver cache files in rocq/: {cache_files}"


@pytest.mark.unit
def test_no_manual_compcert_mirrors() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    mirror_files = [
        p.name
        for p in sorted(rocq_dir.glob("*.v"))
        if re.search(r"CompCert.*Spec\.v$|CompCertMirror", p.name, re.IGNORECASE)
    ]
    assert not mirror_files, f"Manual CompCert mirror files are forbidden: {mirror_files}"

    bridge_src = _strip_rocq_comments((rocq_dir / "CvalCompCertBridge.v").read_text(encoding="utf-8"))
    assert "From compcert.common Require Import" in bridge_src
    assert "From compcert.lib Require Import" in bridge_src


@pytest.mark.unit
def test_shim_parity_with_fval_verified() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    cval_rocq = PROTO_ROOT / "rocq"
    for name in SHARED_SHIM_FILES:
        fval_file = fval_rocq / name
        cval_file = cval_rocq / name
        assert fval_file.is_file(), f"Missing reference shim: {fval_file}"
        assert cval_file.is_file(), f"Missing cvalue-verified shim: {cval_file}"
        assert cval_file.read_bytes() == fval_file.read_bytes(), (
            f"Shim drift detected: cvalue-verified/rocq/{name} is not byte-identical to fval-verified/rocq/{name}"
        )


@pytest.mark.unit
def test_dockerfile_layers_before_label_identical_to_offsetmap() -> None:
    cval_df = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    om_df = (REPO_ROOT / "offsetmap-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert "LABEL" in cval_df and "LABEL" in om_df
    cval_prefix = cval_df.split("LABEL", 1)[0]
    om_prefix = om_df.split("LABEL", 1)[0]
    assert cval_prefix == om_prefix, (
        "cvalue-verified/docker/Dockerfile.rocq layers before LABEL must be byte-identical to "
        "offsetmap-verified/docker/Dockerfile.rocq for Docker layer-cache sharing"
    )


@pytest.mark.unit
def test_source_and_script_files_use_lf_and_zero_emojis() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    checked_names = {"dune", "dune-project"}
    crlf_files: list[str] = []
    emoji_files: list[str] = []
    for path in sorted(PROTO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if (
            path.suffix not in checked_suffixes
            and path.name not in checked_names
            and not path.name.startswith("Dockerfile")
        ):
            continue
        raw = path.read_bytes()
        rel = path.relative_to(PROTO_ROOT).as_posix()
        if b"\r\n" in raw:
            crlf_files.append(rel)
        if EMOJI_RE.search(raw.decode("utf-8")):
            emoji_files.append(rel)
    assert not crlf_files, f"Files with CRLF line endings: {crlf_files}"
    assert not emoji_files, f"Files containing emojis: {emoji_files}"


@pytest.mark.unit
def test_diff_probe_defines_all_106_ops_and_known_bugs() -> None:
    assert len(REQUIRED_CVALUE_OPS) == 106
    probe_src = (PROTO_ROOT / "diff" / "diff_probe.ml").read_text(encoding="utf-8")
    mli_src = (PROTO_ROOT / "rocq" / "extracted" / "cvalue_diff_rocq.mli").read_text(encoding="utf-8")
    for op in REQUIRED_CVALUE_OPS:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", mli_src), f"cvalue_diff_rocq.mli missing op: {op}"
        assert f'"{op}"' in probe_src, f"diff_probe.ml does not sweep op: {op}"
    for bug_id in KNOWN_CVALUE_BUG_IDS:
        assert f'bug_id = "{bug_id}"' in probe_src, f"diff_probe.ml missing known bug: {bug_id}"


@pytest.mark.unit
def test_extracted_mli_defines_all_wave2_extended_ops() -> None:
    assert len(WAVE2_EXTENDED_CVALUE_OPS) == 59
    mli_src = (PROTO_ROOT / "rocq" / "extracted" / "cvalue_diff_rocq.mli").read_text(encoding="utf-8")
    for op in WAVE2_EXTENDED_CVALUE_OPS:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", mli_src), f"cvalue_diff_rocq.mli missing Wave 2 op: {op}"
    core_mli = (PROTO_ROOT / "rocq" / "extracted" / "cvalue_core_rocq.mli").read_text(encoding="utf-8")
    for core_op in (
        "api_iv_join_v2",
        "api_cv_add_untyped_v2",
        "api_assume_pointer",
        "api_backward_binop",
    ):
        assert re.search(rf"\bval\s+{re.escape(core_op)}\s*:", core_mli), (
            f"cvalue_core_rocq.mli missing live op: {core_op}"
        )


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) >= 17, "Expected at least 17 .v files in cvalue-verified/rocq/"

    forbidden_patterns = (
        r"\bAdmitted\s*\.",
        r"\bAxiom\b",
        r"\bAxioms\b",
        r"\bParameter\b",
        r"\bParameters\b",
        r"\bConjecture\b",
        r"\bVariable\b",
    )
    violations: list[str] = []
    for vf in v_files:
        cleaned = _strip_rocq_comments(vf.read_text(encoding="utf-8"))
        for pat in forbidden_patterns:
            if re.search(pat, cleaned):
                violations.append(f"{vf.name} matched {pat}")
    assert not violations, f"Forbidden Rocq axiom/admitted declarations: {violations}"

    extract_src = _strip_rocq_comments((rocq_dir / "Extract.v").read_text(encoding="utf-8"))
    assert "Print Assumptions" in extract_src, "Extract.v must audit theorems with Print Assumptions"


@pytest.mark.unit
def test_extracted_ocaml_has_no_obj_magic_or_assert_false() -> None:
    extracted_ml = PROTO_ROOT / "rocq" / "extracted" / "cvalue_core_rocq.ml"
    extracted_mli = PROTO_ROOT / "rocq" / "extracted" / "cvalue_core_rocq.mli"
    assert extracted_ml.is_file(), "rocq/extracted/cvalue_core_rocq.ml missing"
    assert extracted_mli.is_file(), "rocq/extracted/cvalue_core_rocq.mli missing"

    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    mli_code = _strip_ocaml_comments(extracted_mli.read_text(encoding="utf-8"))

    assert "Obj.magic" not in ml_code, "extracted cvalue_core_rocq.ml must not contain Obj.magic"
    assert "Obj.magic" not in mli_code, "extracted cvalue_core_rocq.mli must not contain Obj.magic"
    assert "assert false" not in ml_code, "extracted cvalue_core_rocq.ml must not contain assert false"
    assert "==" not in ml_code, "extracted cvalue_core_rocq.ml must not use physical equality (==)"
    assert ":=" not in ml_code, "extracted cvalue_core_rocq.ml must not use mutable assignment (:=)"
    assert not re.search(r"\bref\b", ml_code), "extracted cvalue_core_rocq.ml must not use mutable refs"


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_name in ("README.md", "TCB_AUDIT.md"):
        md_path = PROTO_ROOT / md_name
        assert md_path.is_file(), f"Missing {md_name}"
        text = md_path.read_text(encoding="utf-8")
        assert not EMOJI_RE.search(text), f"{md_name} must not contain emojis"
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_name} broken relative link: {target} -> {resolved}"


@pytest.mark.unit
def test_rocq_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "rocq" / "rocq_report.json"
    if not report_path.is_file():
        pytest.skip("rocq/rocq_report.json not generated yet")
    rdata = json.loads(report_path.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rdata)


@pytest.mark.unit
def test_diff_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "diff" / "diff_report.json"
    if not report_path.is_file():
        pytest.skip("diff/diff_report.json not generated yet")
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_CVALUE_OPS)
    assert data["total_cases"] >= 5000

    cv_verified = data["cvalue_core"]
    assert cv_verified["wf_failures"] == 0
    assert cv_verified["soundness_failures"] == 0
    assert cv_verified["crashes"] == 0

    bugs = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    for bug_id in KNOWN_CVALUE_BUG_IDS:
        assert bug_id in bugs, f"Missing bug entry: {bug_id}"
        entry = bugs[bug_id]
        assert entry["framac_sound"] is False, f"Expected Frama-C 34.0~beta to fail on {bug_id}"
        assert entry["cvalue_core_sound"] is True, f"Expected Cvalue_core to succeed on {bug_id}"
        assert entry["reproduced_and_fixed"] is True

    c99 = data["c99_oracle"]
    assert c99["enabled"] is True
    assert c99["records"] >= 10000
    assert c99["checks"] >= 50000
    assert c99["cvalue_core_failures"] == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    stage_repo = tmp_path / "repo"
    for domain in ("ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified"):
        src_rocq = REPO_ROOT / domain / "rocq"
        dst_rocq = stage_repo / domain / "rocq"
        shutil.copytree(
            src_rocq,
            dst_rocq,
            ignore=shutil.ignore_patterns("_build", "*.lia.cache", "*.nia.cache", "*.nra.cache"),
        )

    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image="cvalue-rocq:local",
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && bash /tmp/work/cvalue-verified/rocq/verify.sh"],
        copy_src=stage_repo,
        container_src="/tmp/src",
        container_out="/tmp/work/cvalue-verified/rocq/rocq_report.json",
        host_out=out_file,
        timeout=600,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    _assert_rocq_report_valid(rep)


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_src=PROTO_ROOT,
        container_src="/tmp/work",
        container_out="/tmp/diff_report.json",
        host_out=out_file,
        env={
            "DIFF_OUT": "/tmp/diff_report.json",
            "DIFF_SEED": "42",
            "DIFF_RANDOM_CASES": "100",
        },
        timeout=180,
    )
    assert proc.returncode == 0, f"run_diff.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "diff_report.json was not written"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_CVALUE_OPS)
    assert data["cvalue_core"]["wf_failures"] == 0
    assert data["cvalue_core"]["soundness_failures"] == 0
    assert data["cvalue_core"]["crashes"] == 0
    assert all(b["reproduced_and_fixed"] is True for b in data["known_bugs"])
    assert data["c99_oracle"]["enabled"] is True
    assert data["c99_oracle"]["records"] >= 10000
    assert data["c99_oracle"]["cvalue_core_failures"] == 0
