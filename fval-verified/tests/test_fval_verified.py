"""Host unit tests and Docker integration tests for fval-verified/."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]

REQUIRED_FVAL_OPS: tuple[str, ...] = (
    # 22 lattice, constructor & predicate ops
    "nan",
    "pos_infinity",
    "neg_infinity",
    "singleton",
    "inject",
    "top",
    "top_finite",
    "is_included",
    "join",
    "narrow",
    "widen",
    "is_finite",
    "is_infinite",
    "is_not_nan",
    "is_negative",
    "contains_a_zero",
    "contains_pos_zero",
    "contains_neg_zero",
    "contains_non_zero",
    "contains_pos_infinity",
    "contains_neg_infinity",
    "contains_nan",
    # 11 forward arithmetic & unary ops
    "neg",
    "abs",
    "add",
    "sub",
    "mul",
    "div",
    "sqrt",
    "floor",
    "ceil",
    "trunc",
    "round",
    # 8 comparison & backward ops
    "forward_comp",
    "backward_comp_left_true",
    "backward_comp_left_false",
    "backward_is_finite",
    "backward_is_infinite",
    "backward_is_nan",
    "backward_add",
    "backward_sub",
    # 4 cast ops
    "forward_cast",
    "backward_cast",
    "cast_int_to_float",
    "cast_float_to_int",
)

REQUIRED_WAVE1_EXTRACTED_OPS: tuple[str, ...] = (
    "is_singleton",
    "has_greater_min_bound",
    "has_smaller_max_bound",
    "next_float_frama",
    "prev_float_frama",
    "widen_hints",
    "subdivide",
    "bits_of_float32_list",
    "bits_of_float64_list",
)

# Operations no Frama-C file calls: extracted by rocq/ExtractDiff.v for the differential
# harness only. Frama-C calls widen_hints (not widen) and the two casts below (not
# forward_cast); Ival routes cast_float_to_int to Cvalue_core.
DIFF_ONLY_FVAL_OPS: tuple[str, ...] = ("widen", "forward_cast", "cast_float_to_int")

# Called by Frama-C (Fc_verified.forward_cast) and extracted otherwise only as dependencies.
FRAMA_C_FACING_EXTRA_OPS: tuple[str, ...] = (
    "forward_cast_d2s",
    "forward_cast_id",
    "default_prec",
    "default_emax",
)

KNOWN_FVAL_BUG_IDS: tuple[str, ...] = (
    "bug_fval_backward_cast",
    "bug_fval_backward_add",
    "bug_fval_backward_sub",
)

EXPECTED_NEGATIVE_WITNESSES: tuple[str, ...] = (
    "refute_buggy_backward_cast_d2s",
    "refute_buggy_backward_cast_d2s_pos_inf",
    "refute_buggy_backward_add",
    "refute_buggy_backward_sub",
    "refute_buggy_double_round_int_to_single",
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\ufe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")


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


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        "rocq/FvalFloat.v",
        "rocq/FvalSpec.v",
        "rocq/FvalLattice.v",
        "rocq/FvalArith.v",
        "rocq/FvalBackward.v",
        "rocq/FvalCast.v",
        "rocq/FvalExt.v",
        "rocq/FvalBits.v",
        "rocq/NegativeWitnesses.v",
        "rocq/FvalApi.v",
        "rocq/FvalCompCertBridge.v",
        "rocq/Extract.v",
        "rocq/ExtractDiff.v",
        "rocq/zarith_shim.ml",
        "rocq/float_shim.ml",
        "rocq/float_shim_stubs.c",
        "rocq/extracted/fval_core_rocq.ml",
        "rocq/extracted/fval_core_rocq.mli",
        "rocq/extracted/fval_diff_rocq.ml",
        "rocq/extracted/fval_diff_rocq.mli",
        "rocq/verify.sh",
        "diff/c99_float_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "tests/test_fval_verified.py",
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
def test_source_and_script_files_use_lf() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    checked_names = {"dune", "dune-project"}
    crlf_files: list[str] = []
    for path in sorted(PROTO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if (
            path.suffix not in checked_suffixes
            and path.name not in checked_names
            and not path.name.startswith("Dockerfile")
        ):
            continue
        if b"\r\n" in path.read_bytes():
            crlf_files.append(path.relative_to(PROTO_ROOT).as_posix())
    assert not crlf_files, f"Files with CRLF line endings: {crlf_files}"


@pytest.mark.unit
def test_diff_probe_defines_all_45_ops_and_known_bugs() -> None:
    assert len(REQUIRED_FVAL_OPS) == 45
    probe_src = (PROTO_ROOT / "diff" / "diff_probe.ml").read_text(encoding="utf-8")
    for op in REQUIRED_FVAL_OPS:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", probe_src), f"FVAL_CORE missing op: {op}"
        assert f'~op:"{op}"' in probe_src, f"diff_probe.ml does not sweep op: {op}"
    for bug_id in KNOWN_FVAL_BUG_IDS:
        assert f'~bug_id:"{bug_id}"' in probe_src, f"diff_probe.ml missing known bug: {bug_id}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) >= 12, "Expected 12 .v files in fval-verified/rocq/"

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


def _extraction_roots(v_file: Path) -> list[str]:
    text = _strip_rocq_comments(v_file.read_text(encoding="utf-8"))
    match = re.search(r'Extraction\s+"[^"]+"(.*)$', text, re.S)
    assert match, f"no Extraction command in {v_file.name}"
    body = match.group(1).strip()
    assert body.endswith("."), f"unterminated Extraction command in {v_file.name}"
    return [root.rsplit(".", 1)[-1] for root in body[:-1].split()]


@pytest.mark.unit
@pytest.mark.parametrize("module", ["fval_core_rocq", "fval_diff_rocq"])
def test_extracted_ocaml_has_no_obj_magic_or_assert_false(module: str) -> None:
    extracted_ml = PROTO_ROOT / "rocq" / "extracted" / f"{module}.ml"
    extracted_mli = PROTO_ROOT / "rocq" / "extracted" / f"{module}.mli"
    assert extracted_ml.is_file(), f"rocq/extracted/{module}.ml missing"
    assert extracted_mli.is_file(), f"rocq/extracted/{module}.mli missing"

    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    mli_code = _strip_ocaml_comments(extracted_mli.read_text(encoding="utf-8"))

    assert "Obj.magic" not in ml_code, f"extracted {module}.ml must not contain Obj.magic"
    assert "Obj.magic" not in mli_code, f"extracted {module}.mli must not contain Obj.magic"
    assert "assert false" not in ml_code, f"extracted {module}.ml must not contain assert false"
    assert "==" not in ml_code, f"extracted {module}.ml must not use physical equality (==)"
    assert ":=" not in ml_code, f"extracted {module}.ml must not use mutable assignment (:=)"
    assert not re.search(r"\bref\b", ml_code), f"extracted {module}.ml must not use mutable refs"

    expected = REQUIRED_FVAL_OPS + REQUIRED_WAVE1_EXTRACTED_OPS + FRAMA_C_FACING_EXTRA_OPS
    if module == "fval_core_rocq":
        expected = tuple(op for op in expected if op not in DIFF_ONLY_FVAL_OPS)
    for op in expected:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", mli_code), (
            f"extracted {module}.mli missing exported op: {op}"
        )


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_operations_and_extract_diff_the_rest() -> None:
    core = _extraction_roots(PROTO_ROOT / "rocq" / "Extract.v")
    diff = _extraction_roots(PROTO_ROOT / "rocq" / "ExtractDiff.v")
    every = REQUIRED_FVAL_OPS + REQUIRED_WAVE1_EXTRACTED_OPS + FRAMA_C_FACING_EXTRA_OPS
    assert sorted(diff) == sorted(every)
    assert sorted(core) == sorted(op for op in every if op not in DIFF_ONLY_FVAL_OPS)
    core_mli = (PROTO_ROOT / "rocq" / "extracted" / "fval_core_rocq.mli").read_text(encoding="utf-8")
    for op in DIFF_ONLY_FVAL_OPS:
        assert not re.search(rf"\bval\s+{re.escape(op)}\s*:", core_mli), f"{op} is not Frama-C-facing"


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
    assert rdata["admitted_count"] == 0
    assert rdata["zero_custom_axioms"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["zero_obj_magic"] is True
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["assumptions_checked"] >= 203
    assert rdata["closed_under_global_context_count"] >= 113
    assert rdata["stdlib_reals_only_count"] == (
        rdata["assumptions_checked"] - rdata["closed_under_global_context_count"]
    )
    witnesses = rdata["negative_witnesses"]
    for name in EXPECTED_NEGATIVE_WITNESSES:
        assert witnesses.get(name) == "refuted", f"Negative witness {name} was not refuted"

    bridge = rdata["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_floats"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["formats_covered"] == ["Float32 (binary32)", "Float (binary64)"]
    assert bridge["bridge_theorem_count"] >= 54
    assert bridge["bridge_lemma_count"] >= 51
    assert bridge["zero_custom_axioms"] is True


@pytest.mark.unit
def test_diff_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "diff" / "diff_report.json"
    if not report_path.is_file():
        pytest.skip("diff/diff_report.json not generated yet")
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_FVAL_OPS)
    assert data["total_cases"] > 0

    fc_verified = data["fval_core"]
    assert fc_verified["wf_failures"] == 0
    assert fc_verified["soundness_failures"] == 0
    assert fc_verified["crashes"] == 0

    bugs = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    for bug_id in KNOWN_FVAL_BUG_IDS:
        assert bug_id in bugs, f"Missing bug entry: {bug_id}"
        entry = bugs[bug_id]
        assert entry["framac_sound"] is False, f"Expected Frama-C 34.0~beta to fail on {bug_id}"
        assert entry["fval_core_sound"] is True, f"Expected Fval_core to succeed on {bug_id}"
        assert entry["reproduced_and_fixed"] is True

    c99 = data["c99_oracle"]
    assert c99["enabled"] is True
    assert c99["records"] >= 33000
    assert c99["checks"] >= 119000
    assert c99["fval_core_failures"] == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image="fval-rocq:local",
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"],
        copy_src=PROTO_ROOT,
        container_src="/tmp/src",
        container_out="/tmp/work/rocq/rocq_report.json",
        host_out=out_file,
        timeout=300,
    )
    assert proc.returncode == 0, f"rocq/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "rocq_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    assert rep["admitted_count"] == 0
    assert rep["zero_custom_axioms"] is True
    assert rep["unexpected_axioms"] == []
    assert rep["zero_obj_magic"] is True
    assert rep["ocaml_compile_ok"] is True
    assert rep["signature_check_ok"] is True
    assert rep["assumptions_checked"] >= 203
    assert rep["closed_under_global_context_count"] >= 113
    bridge = rep["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_floats"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["formats_covered"] == ["Float32 (binary32)", "Float (binary64)"]
    assert bridge["bridge_theorem_count"] >= 54
    assert bridge["bridge_lemma_count"] >= 51
    assert bridge["zero_custom_axioms"] is True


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
    assert data["ops_tested"] == len(REQUIRED_FVAL_OPS)
    assert data["fval_core"]["wf_failures"] == 0
    assert data["fval_core"]["soundness_failures"] == 0
    assert data["fval_core"]["crashes"] == 0
    assert all(b["reproduced_and_fixed"] is True for b in data["known_bugs"])
    assert data["c99_oracle"]["enabled"] is True
    assert data["c99_oracle"]["records"] >= 33000
    assert data["c99_oracle"]["fval_core_failures"] == 0
