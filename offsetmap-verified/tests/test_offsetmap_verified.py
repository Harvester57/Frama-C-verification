"""Host unit tests and Docker integration tests for offsetmap-verified/."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]

REQUIRED_OFFSETMAP_OPS: tuple[str, ...] = (
    # 15 Int_Intervals ops
    "itv_bottom",
    "itv_top",
    "itv_is_top",
    "itv_is_bottom",
    "itv_mem",
    "itv_inject_bounds",
    "itv_inject_list",
    "itv_is_included",
    "itv_intersects",
    "itv_join",
    "itv_narrow",
    "itv_diff",
    "itv_project_singleton",
    "itv_from_ival_size",
    "itv_from_ival_size_under",
    # 3 Tr_offset ops
    "is_weak_validity",
    "size_from_validity",
    "trim_by_validity",
    # 23 V_Or_Uninitialized ops
    "vou_bottom",
    "vou_uninitialized",
    "vou_zero",
    "vou_top",
    "vou_singleton",
    "vou_of_ival",
    "vou_is_bottom",
    "vou_is_isotropic",
    "vou_topify",
    "vou_anisotropic_cast",
    "vou_extract_bits",
    "vou_shift_bits",
    "vou_merge_distinct_bits",
    "vou_merge_neutral_element",
    "vou_is_included",
    "vou_join",
    "vou_narrow",
    "vou_narrow_reinterpret",
    "vou_widen",
    "vou_cardinal_zero_or_one",
    "vou_reduce_by_initializedness",
    "vou_reduce_by_danglingness",
    "vou_remove_indeterminateness",
    # 25 Offsetmap ops
    "om_empty",
    "om_create",
    "om_create_isotropic",
    "om_size",
    "om_bounds",
    "om_is_single_interval",
    "om_single_interval_value",
    "om_is_same_value",
    "om_cardinal_zero_or_one",
    "om_is_included",
    "om_join",
    "om_narrow",
    "om_narrow_reinterpret",
    "om_widen",
    "om_map_on_values",
    "om_find",
    "om_find_single",
    "om_find_imprecise",
    "om_find_imprecise_everywhere",
    "om_add",
    "om_update",
    "om_update_under",
    "om_update_imprecise_everywhere",
    "om_copy_slice",
    "om_paste_slice",
)

WAVE1_OFFSETMAP_OPS: tuple[str, ...] = (
    # 23 V_Or_Uninitialized flag-only ops
    "vou_flags_make",
    "vou_flags_bottom",
    "vou_flags_uninitialized",
    "vou_flags_top",
    "vou_flags_is_initialized",
    "vou_flags_is_noesc",
    "vou_flags_is_indeterminate",
    "vou_flags_is_bottom",
    "vou_flags_cardinal_zero_or_one",
    "vou_flags_is_included",
    "vou_flags_join",
    "vou_flags_narrow",
    "vou_flags_link",
    "vou_flags_meet",
    "vou_flags_widen",
    "vou_flags_reduce_by_initializedness",
    "vou_flags_reduce_by_danglingness",
    "vou_flags_remove_indeterminateness",
    "vou_flags_extract_bits",
    "vou_flags_shift_bits",
    "vou_flags_merge_distinct_bits",
    "vou_flags_anisotropic_cast",
    "vou_flags_unspecify_escaping_locals",
    # 8 Int_Intervals & Tr_offset extended ops
    "ival_in_to_ext",
    "itv_inject_itv",
    "itv_link",
    "itv_meet",
    "itv_from_ival_size_ext",
    "itv_from_ival_size_under_ext",
    "trim_by_validity_ext",
    "om_trim_by_validity_ext",
    # 20 Parametric Option B Offsetmap.Make slice/node algebra ops
    "om_extract_bits_bounds",
    "om_merge_bits_offset",
    "om_realign",
    "om_is_above",
    "om_normalize_rem_modu",
    "om_copy_node_params",
    "om_subspan_params",
    "om_are_mergeable_nodes",
    "om_is_included_node_step",
    "om_extract_and_stitch_step",
    "om_extract_and_stitch",
    "om_find_slice_fold",
    "om_merge_node_generic",
    "om_merge_node_decision",
    "om_widen_node_step",
    "om_weak_update_node_step",
    "om_tr_offset_approximates",
    "om_update_under_approx",
    "om_copy_slice_plan",
    "om_paste_slice_plan",
)

KNOWN_OFFSETMAP_BUG_IDS: tuple[str, ...] = (
    "bug_paste_slice_bottom",
    "bug_update_under_overlap",
    "bug_v_or_uninit_widen",
    "bug_update_itv_isotropic",
)

EXPECTED_NEGATIVE_WITNESSES: tuple[str, ...] = (
    "refute_buggy_paste_slice_bottom",
    "refute_buggy_paste_slice_invalid_zero",
    "refute_buggy_update_under_overlap",
    "refute_buggy_v_or_uninit_widen",
    "refute_buggy_update_itv_isotropic",
    "refute_buggy_straddling_weak_isotropic_shortcut",
)

EXPECTED_COMPCERT_CHUNKS: list[str] = [
    "Mbool",
    "Mint8signed",
    "Mint8unsigned",
    "Mint16signed",
    "Mint16unsigned",
    "Mint32",
    "Mint64",
]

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


@pytest.mark.unit
def test_prototype_layout_and_required_files() -> None:
    expected = [
        "docker/Dockerfile.rocq",
        "rocq/dune",
        "rocq/dune-project",
        "rocq/BitVal.v",
        "rocq/IntIntervals.v",
        "rocq/TrOffset.v",
        "rocq/VOrUninit.v",
        "rocq/VOrUninitFlags.v",
        "rocq/IntIntervalsExt.v",
        "rocq/OffsetmapSpec.v",
        "rocq/OffsetmapLattice.v",
        "rocq/OffsetmapRead.v",
        "rocq/OffsetmapWrite.v",
        "rocq/OffsetmapSlice.v",
        "rocq/OffsetmapApi.v",
        "rocq/OffsetmapParam.v",
        "rocq/OffsetmapParamOps.v",
        "rocq/OffsetmapParamInst.v",
        "rocq/OffsetmapCompCertBridge.v",
        "rocq/NegativeWitnesses.v",
        "rocq/Extract.v",
        "rocq/ExtractDiff.v",
        "rocq/zarith_shim.ml",
        "rocq/extracted/offsetmap_core_rocq.ml",
        "rocq/extracted/offsetmap_core_rocq.mli",
        "rocq/extracted/offsetmap_diff_rocq.ml",
        "rocq/extracted/offsetmap_diff_rocq.mli",
        "rocq/verify.sh",
        "diff/c99_mem_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "tests/test_offsetmap_verified.py",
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
def test_diff_probe_defines_all_66_ops_and_known_bugs() -> None:
    assert len(REQUIRED_OFFSETMAP_OPS) == 66
    probe_src = (PROTO_ROOT / "diff" / "diff_probe.ml").read_text(encoding="utf-8")
    for op in REQUIRED_OFFSETMAP_OPS:
        assert re.search(rf"\bval\s+{re.escape(op)}\s*:", probe_src), f"OFFSETMAP_CORE missing op: {op}"
        assert f'~op:"{op}"' in probe_src, f"diff_probe.ml does not sweep op: {op}"
    for bug_id in KNOWN_OFFSETMAP_BUG_IDS:
        assert f'bug_id = "{bug_id}"' in probe_src, f"diff_probe.ml missing known bug: {bug_id}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) >= 18, "Expected at least 18 .v files in offsetmap-verified/rocq/"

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


# The 62 operations no Frama-C file calls: extracted by rocq/ExtractDiff.v for the differential
# harness only. offsetmap.ml keeps its own hash-consed tree and calls the core per node; cvalue.ml
# calls the flag-only V_Or_Uninitialized API.
DIFF_ONLY_OFFSETMAP_OPS: tuple[str, ...] = (
    "itv_bottom",
    "itv_top",
    "itv_is_bottom",
    "itv_mem",
    "itv_from_ival_size",
    "itv_from_ival_size_under",
    "is_weak_validity",
    "trim_by_validity",
    "vou_bottom",
    "vou_uninitialized",
    "vou_zero",
    "vou_top",
    "vou_singleton",
    "vou_of_ival",
    "vou_is_bottom",
    "vou_is_isotropic",
    "vou_topify",
    "vou_anisotropic_cast",
    "vou_extract_bits",
    "vou_shift_bits",
    "vou_merge_distinct_bits",
    "vou_merge_neutral_element",
    "vou_is_included",
    "vou_join",
    "vou_narrow",
    "vou_narrow_reinterpret",
    "vou_widen",
    "vou_cardinal_zero_or_one",
    "vou_reduce_by_initializedness",
    "vou_reduce_by_danglingness",
    "vou_remove_indeterminateness",
    "om_empty",
    "om_create",
    "om_create_isotropic",
    "om_size",
    "om_bounds",
    "om_is_single_interval",
    "om_single_interval_value",
    "om_is_same_value",
    "om_cardinal_zero_or_one",
    "om_is_included",
    "om_join",
    "om_narrow",
    "om_narrow_reinterpret",
    "om_widen",
    "om_map_on_values",
    "om_find",
    "om_find_single",
    "om_find_imprecise",
    "om_find_imprecise_everywhere",
    "om_add",
    "om_update",
    "om_update_under",
    "om_update_imprecise_everywhere",
    "om_copy_slice",
    "om_paste_slice",
    "ival_in_to_ext",
    "trim_by_validity_ext",
    "om_subspan_params",
    "om_extract_and_stitch_step",
    "om_find_slice_fold",
    "om_merge_node_generic",
)


def _extraction_roots(v_file: Path) -> list[str]:
    text = _strip_rocq_comments(v_file.read_text(encoding="utf-8"))
    match = re.search(r'Extraction\s+"[^"]+"(.*)$', text, re.S)
    assert match, f"no Extraction command in {v_file.name}"
    body = match.group(1).strip()
    assert body.endswith("."), f"unterminated Extraction command in {v_file.name}"
    return [root.rsplit(".", 1)[-1] for root in body[:-1].split()]


@pytest.mark.unit
@pytest.mark.parametrize("module", ["offsetmap_core_rocq", "offsetmap_diff_rocq"])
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


@pytest.mark.unit
@pytest.mark.parametrize("module", ["offsetmap_core_rocq", "offsetmap_diff_rocq"])
def test_extracted_mli_exports_its_operations(module: str) -> None:
    mli_code = (PROTO_ROOT / "rocq" / "extracted" / f"{module}.mli").read_text(encoding="utf-8")
    all_ops = REQUIRED_OFFSETMAP_OPS + WAVE1_OFFSETMAP_OPS
    assert len(all_ops) == 117
    if module == "offsetmap_core_rocq":
        all_ops = tuple(op for op in all_ops if op not in DIFF_ONLY_OFFSETMAP_OPS)
        assert len(all_ops) == 55
    missing = [op for op in all_ops if not re.search(rf"\bval\s+{re.escape(op)}\s*:", mli_code)]
    assert not missing, f"extracted {module}.mli missing ops: {missing}"


@pytest.mark.unit
def test_extract_names_the_frama_c_facing_operations_and_extract_diff_the_rest() -> None:
    assert len(set(DIFF_ONLY_OFFSETMAP_OPS)) == 62
    core = _extraction_roots(PROTO_ROOT / "rocq" / "Extract.v")
    diff = _extraction_roots(PROTO_ROOT / "rocq" / "ExtractDiff.v")
    every = REQUIRED_OFFSETMAP_OPS + WAVE1_OFFSETMAP_OPS
    assert sorted(diff) == sorted(every)
    assert sorted(core) == sorted(op for op in every if op not in DIFF_ONLY_OFFSETMAP_OPS)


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
    assert rdata["zero_axioms_core"] is True
    assert rdata["unexpected_axioms"] == []
    assert rdata["zero_obj_magic"] is True
    assert rdata["zero_assert_false"] is True
    assert rdata["zero_physical_equality"] is True
    assert rdata["zero_mutable_refs"] is True
    assert rdata["exported_operations_count"] == len(REQUIRED_OFFSETMAP_OPS) + len(WAVE1_OFFSETMAP_OPS)
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["assumptions_checked"] >= 269
    assert rdata["closed_under_global_context_count"] >= 262
    assert rdata["stdlib_reals_only_count"] == (
        rdata["assumptions_checked"] - rdata["closed_under_global_context_count"]
    )
    assert rdata["theorem_count"] >= 269
    assert rdata["total_proved_statements"] >= 592
    witnesses = rdata["negative_witnesses"]
    for name in EXPECTED_NEGATIVE_WITNESSES:
        assert witnesses.get(name) == "refuted", f"Negative witness {name} was not refuted"

    bridge = rdata["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_memdata_memory"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["chunks_covered"] == EXPECTED_COMPCERT_CHUNKS
    assert bridge["endiannesses_covered"] == ["little_endian", "big_endian"]
    assert bridge["bridge_theorem_count"] >= 31
    assert bridge["bridge_lemma_count"] >= 41
    assert bridge["zero_custom_axioms"] is True


@pytest.mark.unit
def test_diff_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "diff" / "diff_report.json"
    if not report_path.is_file():
        pytest.skip("diff/diff_report.json not generated yet")
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_OFFSETMAP_OPS)
    assert data["total_cases"] >= 11000

    om_verified = data["offsetmap_core"]
    assert om_verified["wf_failures"] == 0
    assert om_verified["soundness_failures"] == 0
    assert om_verified["crashes"] == 0

    bugs = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    for bug_id in KNOWN_OFFSETMAP_BUG_IDS:
        assert bug_id in bugs, f"Missing bug entry: {bug_id}"
        entry = bugs[bug_id]
        assert entry["framac_sound"] is False, f"Expected Frama-C 34.0~beta to fail on {bug_id}"
        assert entry["offsetmap_core_sound"] is True, f"Expected Offsetmap_core to succeed on {bug_id}"
        assert entry["reproduced_and_fixed"] is True

    c99 = data["c99_oracle"]
    assert c99["enabled"] is True
    assert c99["records"] >= 7600
    assert c99["checks"] >= 37000
    assert c99["offsetmap_core_failures"] == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    out_file = tmp_path / "rocq_report.json"
    proc = _run_offline_docker_job(
        image="offsetmap-rocq:local",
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
    assert rep["zero_axioms_core"] is True
    assert rep["unexpected_axioms"] == []
    assert rep["zero_obj_magic"] is True
    assert rep["zero_assert_false"] is True
    assert rep["zero_physical_equality"] is True
    assert rep["zero_mutable_refs"] is True
    assert rep["exported_operations_count"] == len(REQUIRED_OFFSETMAP_OPS) + len(WAVE1_OFFSETMAP_OPS)
    assert rep["ocaml_compile_ok"] is True
    assert rep["signature_check_ok"] is True
    assert rep["assumptions_checked"] >= 269
    assert rep["closed_under_global_context_count"] >= 262
    bridge = rep["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_memdata_memory"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["chunks_covered"] == EXPECTED_COMPCERT_CHUNKS
    assert bridge["endiannesses_covered"] == ["little_endian", "big_endian"]
    assert bridge["bridge_theorem_count"] >= 31
    assert bridge["bridge_lemma_count"] >= 41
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
    assert data["ops_tested"] == len(REQUIRED_OFFSETMAP_OPS)
    assert data["offsetmap_core"]["wf_failures"] == 0
    assert data["offsetmap_core"]["soundness_failures"] == 0
    assert data["offsetmap_core"]["crashes"] == 0
    assert all(b["reproduced_and_fixed"] is True for b in data["known_bugs"])
    assert data["c99_oracle"]["enabled"] is True
    assert data["c99_oracle"]["records"] >= 7600
    assert data["c99_oracle"]["offsetmap_core_failures"] == 0
