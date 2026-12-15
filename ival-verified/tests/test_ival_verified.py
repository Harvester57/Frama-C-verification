"""Host unit tests and Docker integration tests for ival-verified/."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]

REQUIRED_OPS: tuple[str, ...] = (
    "top",
    "inject_singleton",
    "inject_range",
    "make",
    "mem",
    "is_included",
    "join",
    "narrow",
    "widen",
    "neg",
    "abs",
    "add_singleton_int",
    "add",
    "sub",
    "scale",
    "mul",
    "div",
    "ediv",
    "c_rem",
    "complement_under",
    "cast",
    "forward_comp",
    "backward_comp_left",
    "backward_mult_int_left",
    "bitwise_signed_not",
    "bitwise_unsigned_not",
    "bitwise_and",
    "bitwise_or",
    "bitwise_xor",
    "shift_left",
    "shift_right",
    "extract_bits",
)

WAVE1_ROCQ_OPS: tuple[str, ...] = (
    "wf_bool",
    "make_or_bottom",
    "cardinal",
    "cardinal_zero_or_one",
    "intersects",
    "link",
    "add_under",
    "scale_div",
    "scale_div_under",
    "scale_rem",
    "subdivide",
    "reduce_sign",
    "reduce_bit",
)

# The operations no Frama-C file calls (Int_val routes them to Cvalue_core): extracted by
# rocq/ExtractDiff.v for the differential harness only, not by rocq/Extract.v.
DIFF_ONLY_OPS: tuple[str, ...] = (
    "make",
    "sub",
    "forward_comp",
    "backward_comp_left",
    "bitwise_signed_not",
    "bitwise_unsigned_not",
    "bitwise_and",
    "bitwise_or",
    "bitwise_xor",
    "shift_left",
    "shift_right",
    "extract_bits",
)

# Called by Frama-C (int_interval.ml) and reached otherwise only through backward_comp_left.
FRAMA_C_FACING_EXTRA_OPS: tuple[str, ...] = ("diff_if_one",)

KNOWN_BUG_IDS: tuple[str, ...] = (
    "bug_complement_under",
    "bug_c_rem",
    "bug_backward_mult_int_left",
)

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
    """Remove (* ... *) nested comments (including GOSPEL (*@ ... *)) from OCaml source."""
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
        "docker/Dockerfile.cameleer",
        "docker/Dockerfile.rocq",
        "cameleer/z_spec.mli",
        "cameleer/ival_core.ml",
        "cameleer/verify.sh",
        "cameleer/negative_witnesses/bug_complement_under.ml",
        "cameleer/negative_witnesses/bug_c_rem.ml",
        "cameleer/negative_witnesses/bug_backward_mult.ml",
        "rocq/zarith_shim.ml",
        "rocq/verify.sh",
        "rocq/IvalBitwise.v",
        "rocq/IvalExtended.v",
        "rocq/IvalReduce.v",
        "rocq/NegativeWitnesses.v",
        "rocq/IvalCompCertBridge.v",
        "rocq/Extract.v",
        "rocq/ExtractDiff.v",
        "rocq/extracted/ival_core_rocq.ml",
        "rocq/extracted/ival_diff_rocq.ml",
        "diff/diff_probe.ml",
        "diff/c99_oracle.c",
        "diff/run_diff.sh",
        "tests/test_ival_verified.py",
        "README.md",
        "COMPARISON.md",
    ]
    missing = [rel for rel in expected if not (PROTO_ROOT / rel).is_file()]
    assert not missing, f"Missing required prototype files: {missing}"


@pytest.mark.unit
def test_source_and_script_files_use_lf() -> None:
    checked_suffixes = {".sh", ".ml", ".mli", ".v", ".c", ".py", ".md", ".json"}
    crlf_files: list[str] = []
    for path in sorted(PROTO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if path.suffix not in checked_suffixes and not path.name.startswith("Dockerfile"):
            continue
        if b"\r\n" in path.read_bytes():
            crlf_files.append(path.relative_to(PROTO_ROOT).as_posix())
    assert not crlf_files, f"Files with CRLF line endings: {crlf_files}"


@pytest.mark.unit
def test_diff_probe_defines_all_32_ops_and_known_bugs() -> None:
    probe_src = (PROTO_ROOT / "diff" / "diff_probe.ml").read_text(encoding="utf-8")
    for op in REQUIRED_OPS:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", probe_src), f"IVAL_CORE missing op: {op}"
        assert f'~op:"{op}"' in probe_src, f"diff_probe.ml does not sweep op: {op}"
    for bug_id in KNOWN_BUG_IDS:
        assert f'~bug_id:"{bug_id}"' in probe_src, f"diff_probe.ml missing known bug: {bug_id}"


@pytest.mark.unit
def test_cameleer_source_hygiene_and_exports() -> None:
    ival_ml = PROTO_ROOT / "cameleer" / "ival_core.ml"
    assert ival_ml.is_file(), "cameleer/ival_core.ml missing"
    raw = ival_ml.read_text(encoding="utf-8")
    code = _strip_ocaml_comments(raw)

    assert "==" not in code, "cameleer/ival_core.ml must not use physical equality (==)"
    assert ":=" not in code, "cameleer/ival_core.ml must not use mutable assignment (:=)"
    assert "Obj.magic" not in code, "cameleer/ival_core.ml must not use Obj.magic"
    assert not re.search(r"\bref\b", code), "cameleer/ival_core.ml must not use mutable refs"

    for op in REQUIRED_OPS:
        assert re.search(rf"\blet\s+(?:rec\s+)?{re.escape(op)}\b", code), (
            f"cameleer/ival_core.ml does not define required operation: {op}"
        )


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert v_files, "No .v files found in ival-verified/rocq/"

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
    match = re.search(r'Extraction\s+"[^"]+"\s+([^.]+)\.', text)
    assert match, f"no Extraction command in {v_file.name}"
    return match.group(1).split()


@pytest.mark.unit
@pytest.mark.parametrize("module", ["ival_core_rocq", "ival_diff_rocq"])
def test_rocq_extracted_hygiene_and_wave1_exports(module: str) -> None:
    ml_path = PROTO_ROOT / "rocq" / "extracted" / f"{module}.ml"
    mli_path = PROTO_ROOT / "rocq" / "extracted" / f"{module}.mli"
    assert ml_path.is_file() and mli_path.is_file()

    ml_code = _strip_ocaml_comments(ml_path.read_text(encoding="utf-8"))
    assert "Obj.magic" not in ml_code, f"extracted {module}.ml must not contain Obj.magic"
    assert "assert false" not in ml_code, f"extracted {module}.ml must not contain assert false"
    assert "==" not in ml_code, f"extracted {module}.ml must not use physical equality (==)"
    assert ":=" not in ml_code, f"extracted {module}.ml must not use mutable assignment (:=)"
    assert not re.search(r"\bref\b", ml_code), f"extracted {module}.ml must not use mutable refs"

    mli_text = mli_path.read_text(encoding="utf-8")
    if module == "ival_diff_rocq":
        expected = REQUIRED_OPS + WAVE1_ROCQ_OPS + FRAMA_C_FACING_EXTRA_OPS
    else:
        expected = tuple(op for op in REQUIRED_OPS + WAVE1_ROCQ_OPS if op not in DIFF_ONLY_OPS)
        expected += FRAMA_C_FACING_EXTRA_OPS
    for op in expected:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", mli_text), (
            f"extracted {module}.mli missing exported operation: {op}"
        )


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_operations_and_extract_diff_the_rest() -> None:
    core = _extraction_roots(PROTO_ROOT / "rocq" / "Extract.v")
    diff = _extraction_roots(PROTO_ROOT / "rocq" / "ExtractDiff.v")
    facing = [op for op in REQUIRED_OPS + WAVE1_ROCQ_OPS if op not in DIFF_ONLY_OPS]
    assert sorted(core) == sorted(facing + list(FRAMA_C_FACING_EXTRA_OPS))
    assert sorted(diff) == sorted(REQUIRED_OPS + WAVE1_ROCQ_OPS + FRAMA_C_FACING_EXTRA_OPS)
    core_mli = (PROTO_ROOT / "rocq" / "extracted" / "ival_core_rocq.mli").read_text(encoding="utf-8")
    for op in DIFF_ONLY_OPS:
        assert not re.search(rf"\bval\s+{re.escape(op)}\s*:", core_mli), f"{op} is not Frama-C-facing"


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_name in ("README.md", "COMPARISON.md"):
        md_path = PROTO_ROOT / md_name
        assert md_path.is_file(), f"Missing {md_name}"
        text = md_path.read_text(encoding="utf-8")
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_name} broken relative link: {target} -> {resolved}"


@pytest.mark.unit
def test_diff_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "diff" / "diff_report.json"
    if not report_path.is_file():
        pytest.skip("diff/diff_report.json not generated yet")
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_OPS)
    assert data["total_cases"] > 0

    for track_key in ("track_a", "track_b"):
        stats = data[track_key]
        assert stats["wf_failures"] == 0, f"{track_key} had wf failures"
        assert stats["soundness_failures"] == 0, f"{track_key} had soundness failures"
        assert stats["crashes"] == 0, f"{track_key} crashed"

    bugs = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    for bug_id in KNOWN_BUG_IDS:
        assert bug_id in bugs, f"Missing bug entry: {bug_id}"
        entry = bugs[bug_id]
        assert entry["framac_sound"] is False, f"Expected Frama-C 34.0~beta to fail on {bug_id}"
        assert entry["track_a_sound"] is True, f"Expected Track A to succeed on {bug_id}"
        assert entry["track_b_sound"] is True, f"Expected Track B to succeed on {bug_id}"
        assert entry["reproduced_and_fixed"] is True

    c99 = data["c99_oracle"]
    assert c99["enabled"] is True
    assert c99["records"] >= 44000
    assert c99["checks_per_track"] >= 110000
    assert c99["track_a_failures"] == 0
    assert c99["track_b_failures"] == 0


@pytest.mark.unit
def test_track_reports_green_when_present() -> None:
    cameleer_report = PROTO_ROOT / "cameleer" / "cameleer_report.json"
    if cameleer_report.is_file():
        cdata = json.loads(cameleer_report.read_text(encoding="utf-8"))
        assert cdata["all_passed"] is True
        assert cdata["z_spec_typecheck"] is True
        pos = cdata["positive_proof"]
        assert pos["goals_total"] >= 245
        assert pos["goals_proved"] == pos["goals_total"]
        assert pos["goals_failed"] == 0
        assert pos["vcs_total"] >= 1600
        assert pos["vcs_proved"] == pos["vcs_total"]
        neg = cdata["negative_witnesses"]
        assert neg["total"] == 3
        assert neg["rejected"] == 3
        assert cdata["ocamlopt_compile"]["ok"] is True
        assert cdata["ocamlopt_compile"]["signature_check_ok"] is True

    rocq_report = PROTO_ROOT / "rocq" / "rocq_report.json"
    if rocq_report.is_file():
        rdata = json.loads(rocq_report.read_text(encoding="utf-8"))
        assert rdata["admitted_count"] == 0
        assert rdata["zero_axioms"] is True
        assert rdata["axiom_check_status"] == "closed_under_global_context"
        assert rdata["assumptions_checked"] >= 174
        assert rdata["theorem_count"] >= 174
        assert rdata["ocaml_compile_ok"] is True
        assert rdata["signature_check_ok"] is True
        assert all(v == "refuted" for v in rdata["negative_witnesses"].values())
        for witness in (
            "refute_buggy_reduce_sign",
            "refute_buggy_reduce_sign_neg_false",
            "refute_buggy_reduce_sign_zero_false",
            "refute_buggy_reduce_sign_expands",
            "refute_buggy_link",
            "refute_buggy_subdivide",
        ):
            assert rdata["negative_witnesses"].get(witness) == "refuted"
        bridge = rdata["compcert_bridge"]
        assert bridge["mode"] == "upstream_coq_compcert_3_18_integers"
        assert "coq-compcert 3.18" in bridge["upstream_reference"]
        assert bridge["zero_axioms"] is True
        assert bridge["bridge_theorem_count"] >= 68
        assert bridge["widths_covered"] == [8, 16, 32, 64]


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
    assert data["ops_tested"] == len(REQUIRED_OPS)
    assert data["track_a"]["wf_failures"] == 0
    assert data["track_a"]["soundness_failures"] == 0
    assert data["track_b"]["wf_failures"] == 0
    assert data["track_b"]["soundness_failures"] == 0
    assert all(b["reproduced_and_fixed"] is True for b in data["known_bugs"])
    assert data["c99_oracle"]["enabled"] is True
    assert data["c99_oracle"]["records"] >= 44000
    assert data["c99_oracle"]["track_a_failures"] == 0
    assert data["c99_oracle"]["track_b_failures"] == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_cameleer_verify(tmp_path: Path) -> None:
    out_file = tmp_path / "cameleer_report.json"
    proc = _run_offline_docker_job(
        image="ival-cameleer:local",
        entrypoint="bash",
        command=["-lc", "cp -r /tmp/src /tmp/work && WHY3_WORKERS=6 bash /tmp/work/cameleer/verify.sh"],
        copy_src=PROTO_ROOT,
        container_src="/tmp/src",
        container_out="/tmp/work/cameleer/cameleer_report.json",
        host_out=out_file,
        timeout=1200,
    )
    assert proc.returncode == 0, f"cameleer/verify.sh failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert out_file.is_file(), "cameleer_report.json was not written"
    rep = json.loads(out_file.read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["positive_proof"]["goals_total"] >= 245


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image="ival-rocq:local",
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
    assert rep["zero_axioms"] is True
    assert rep["admitted_count"] == 0
    assert rep["assumptions_checked"] >= 127
    assert rep["compcert_bridge"]["mode"] == "upstream_coq_compcert_3_18_integers"
    assert rep["compcert_bridge"]["bridge_theorem_count"] >= 59
