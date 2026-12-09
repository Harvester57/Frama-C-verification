"""Host unit tests and Docker integration tests for octagons-verified/."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent

REQUIRED_OCTAGONS_OPS: tuple[str, ...] = (
    # 15 Canonical pair & scalar oct_val ops
    "make_pair",
    "ov_top",
    "ov_is_top",
    "ov_kind",
    "ov_singleton_int",
    "ov_range_int",
    "ov_singleton_float",
    "ov_is_included",
    "ov_join",
    "ov_narrow",
    "ov_widen",
    "ov_neg",
    "ov_add",
    "ov_sub",
    "ov_apply",
    # 11 Diamond ops
    "diamond_top",
    "diamond_is_top",
    "diamond_make",
    "diamond_swap",
    "diamond_neg",
    "diamond_is_included",
    "diamond_join",
    "diamond_narrow",
    "diamond_widen",
    "diamond_from_intervals",
    "diamond_transitive",
    # 19 Octagon state constructors, queries, lattice & invalidation ops
    "oct_top",
    "oct_is_top",
    "oct_find",
    "itv_find",
    "rel_find",
    "dep_find",
    "oct_related_diamonds",
    "oct_set_interval",
    "oct_narrow_interval",
    "oct_set_deps",
    "oct_add_diamond",
    "oct_add",
    "oct_is_included",
    "oct_join",
    "oct_narrow",
    "oct_widen",
    "oct_forget_var",
    "oct_kill_zone",
    "oct_kill_zones",
    # 12 Forward evaluation, backward guards & assignment transfer ops
    "oct_eval_add",
    "oct_eval_sub",
    "oct_eval_cmp",
    "oct_infer_var_interval",
    "oct_assume_rel",
    "oct_assume_cmp",
    "oct_reduce_from_intervals",
    "oct_assign_const",
    "oct_assign_copy_offset",
    "oct_assign_self_shift",
    "oct_assign_unknown",
    "oct_assign_int_checked",
)

REQUIRED_OCTAGONS_ADAPTER_OPS: tuple[str, ...] = (
    # 25 extended octagon & C-expression ops
    "ov_scale_int",
    "omz_bottom",
    "omz_top",
    "omz_join",
    "omz_narrow",
    "omz_intersects",
    "omz_is_included",
    "oct_ext_top",
    "oct_ext_empty",
    "oct_ext_is_included",
    "oct_ext_join",
    "oct_ext_widen",
    "oct_ext_narrow",
    "oct_ext_remove_var",
    "oct_ext_register_var",
    "oct_ext_set_interval",
    "oct_ext_add_rel",
    "oct_ext_kill_mzone",
    "oct_ext_kill_varinfos",
    "oct_rewrite_exp",
    "oct_rewrite_binop",
    "oct_make_octagons",
    "oct_eval_cexp",
    "oct_assign_cexp",
    "oct_finalize_recursive",
    # 55 HptmapVerified parametric *_hc, equality, and adapter helper ops
    "oct_hc_default",
    "mk_oct_hc_hooks",
    "ov_eqb",
    "diamond_eqb",
    "bit_ranges_eqb",
    "omz_eqb_fast",
    "vdep_eqb_fast",
    "oct_entries",
    "itv_entries",
    "ps_empty",
    "ps_add_hc",
    "ps_of_list_hc",
    "ps_elements",
    "omz_of_list_hc",
    "omz_of_list",
    "omz_join_hc",
    "omz_narrow_hc",
    "omz_intersects_hc",
    "omz_is_included_hc",
    "oct_set_interval_hc",
    "oct_narrow_interval_hc",
    "oct_set_deps_hc",
    "oct_add_diamond_hc",
    "oct_add_hc",
    "oct_is_included_hc",
    "oct_join_hc",
    "oct_narrow_hc",
    "oct_widen_hc",
    "oct_forget_var_hc",
    "oct_kill_zone_hc",
    "oct_kill_zones_hc",
    "oct_assume_rel_hc",
    "oct_assume_cmp_hc",
    "oct_reduce_from_intervals_hc",
    "oct_assign_const_hc",
    "oct_assign_copy_offset_hc",
    "oct_assign_self_shift_hc",
    "oct_assign_unknown_hc",
    "oct_assign_int_checked_hc",
    "oct_ext_is_included_hc",
    "oct_ext_join_hc",
    "oct_ext_widen_hc",
    "oct_ext_narrow_hc",
    "oct_ext_remove_var_hc",
    "oct_ext_register_var_hc",
    "oct_ext_set_interval_hc",
    "oct_ext_add_rel_hc",
    "oct_ext_kill_mzone_hc",
    "oct_ext_kill_varinfos_hc",
    "oct_assign_cexp_hc",
    "oct_finalize_recursive_hc",
    "oct_ext_relate_bases_hc",
    "oct_ext_filter_bases_hc",
    "oct_ext_reuse_hc",
    "vdeps_list_find",
)

KNOWN_OCTAGONS_BUG_IDS: tuple[str, ...] = (
    "bug_octagon_self_indirect_sub_delta",
    "bug_octagon_minuspp_unscaled",
    "bug_octagon_eval_ne_missing",
)

EXPECTED_NEGATIVE_WITNESSES: tuple[str, ...] = (
    "refute_buggy_self_indirect_sub_delta",
    "refute_buggy_minuspp_unscaled",
    "refute_buggy_eval_ne_missing",
)

EXPECTED_COMPCERT_TYPES: list[str] = [
    "Int (32-bit signed/unsigned)",
    "Int64 (64-bit signed/unsigned)",
    "Float32 (IEEE-754 binary32)",
    "Float (IEEE-754 binary64)",
    "Values.val (Vint/Vlong/Vsingle/Vfloat)",
]

AUDITED_SHIM_FILES: tuple[str, ...] = (
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\ufe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
OCTAGONS_ROCQ_IMAGE = os.environ.get("OCTAGONS_ROCQ_IMAGE", "octagons-rocq:local")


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
    copy_inputs: list[tuple[Path, str]],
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
        for copy_src, container_dst in copy_inputs:
            subprocess.run(
                ["docker", "cp", str(copy_src), f"{cid}:{container_dst}"],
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
        "rocq/OctTypes.v",
        "rocq/OctDiamond.v",
        "rocq/OctLattice.v",
        "rocq/OctTransfer.v",
        "rocq/OctCexp.v",
        "rocq/OctApi.v",
        "rocq/OctCompCertBridge.v",
        "rocq/NegativeWitnesses.v",
        "rocq/Extract.v",
        "rocq/zarith_shim.ml",
        "rocq/float_shim.ml",
        "rocq/float_shim_stubs.c",
        "rocq/extracted/octagons_core_rocq.ml",
        "rocq/extracted/octagons_core_rocq.mli",
        "rocq/verify.sh",
        "diff/c99_octagons_oracle.c",
        "diff/diff_probe.ml",
        "diff/run_diff.sh",
        "tests/test_octagons_verified.py",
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
def test_dockerfile_track_b_layer_cache_parity() -> None:
    oct_df = PROTO_ROOT / "docker" / "Dockerfile.rocq"
    om_df = REPO_ROOT / "offsetmap-verified" / "docker" / "Dockerfile.rocq"
    assert oct_df.is_file(), "Missing octagons-verified/docker/Dockerfile.rocq"
    assert om_df.is_file(), "Missing offsetmap-verified/docker/Dockerfile.rocq"

    oct_text = oct_df.read_text(encoding="utf-8")
    om_text = om_df.read_text(encoding="utf-8")
    assert "LABEL " in oct_text, "octagons-verified Dockerfile.rocq missing LABEL"
    assert "LABEL " in om_text, "offsetmap-verified Dockerfile.rocq missing LABEL"

    oct_prefix = oct_text.split("LABEL ", 1)[0]
    om_prefix = om_text.split("LABEL ", 1)[0]
    assert oct_prefix == om_prefix, (
        "octagons-verified/docker/Dockerfile.rocq must match offsetmap-verified/docker/Dockerfile.rocq "
        "identically before LABEL for Docker layer-cache sharing"
    )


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
    plan_doc = REPO_ROOT / "docs" / "PLAN_OCTAGONS_VERIFIED.md"
    if plan_doc.is_file() and b"\r\n" in plan_doc.read_bytes():
        crlf_files.append("docs/PLAN_OCTAGONS_VERIFIED.md")
    assert not crlf_files, f"Files with CRLF line endings: {crlf_files}"


@pytest.mark.unit
def test_diff_probe_defines_all_57_ops_and_known_bugs() -> None:
    assert len(REQUIRED_OCTAGONS_OPS) == 57
    probe_src = (PROTO_ROOT / "diff" / "diff_probe.ml").read_text(encoding="utf-8")
    for op in REQUIRED_OCTAGONS_OPS:
        assert re.search(rf"\bval\s+api_{re.escape(op)}\s*:", probe_src), f"OCTAGONS_CORE missing op: api_{op}"
        assert f'"{op}"' in probe_src, f"diff_probe.ml does not reference op: {op}"
    for bug_id in KNOWN_OCTAGONS_BUG_IDS:
        assert f'bug_id = "{bug_id}"' in probe_src, f"diff_probe.ml missing known bug: {bug_id}"


@pytest.mark.unit
def test_rocq_sources_have_no_admitted_or_axioms() -> None:
    rocq_dir = PROTO_ROOT / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) >= 9, "Expected 9 .v files in octagons-verified/rocq/"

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
def test_extracted_ocaml_and_audited_shims() -> None:
    extracted_ml = PROTO_ROOT / "rocq" / "extracted" / "octagons_core_rocq.ml"
    extracted_mli = PROTO_ROOT / "rocq" / "extracted" / "octagons_core_rocq.mli"
    assert extracted_ml.is_file(), "rocq/extracted/octagons_core_rocq.ml missing"
    assert extracted_mli.is_file(), "rocq/extracted/octagons_core_rocq.mli missing"

    ml_code = _strip_ocaml_comments(extracted_ml.read_text(encoding="utf-8"))
    mli_code = _strip_ocaml_comments(extracted_mli.read_text(encoding="utf-8"))

    assert "Obj.magic" not in ml_code, "extracted octagons_core_rocq.ml must not contain Obj.magic"
    assert "Obj.magic" not in mli_code, "extracted octagons_core_rocq.mli must not contain Obj.magic"
    assert "assert false" not in ml_code, "extracted octagons_core_rocq.ml must not contain assert false"
    assert "==" not in ml_code, "extracted octagons_core_rocq.ml must not use physical equality (==)"
    assert ":=" not in ml_code, "extracted octagons_core_rocq.ml must not use mutable assignment (:=)"
    assert not re.search(r"\bref\b", ml_code), "extracted octagons_core_rocq.ml must not use mutable refs"
    for op in REQUIRED_OCTAGONS_ADAPTER_OPS:
        assert re.search(rf"\bval\s+api_{re.escape(op)}\s*:", mli_code), (
            f"extracted octagons_core_rocq.mli missing adapter op: api_{op}"
        )

    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim_name in AUDITED_SHIM_FILES:
        oct_shim = PROTO_ROOT / "rocq" / shim_name
        ref_shim = fval_rocq / shim_name
        assert oct_shim.is_file(), f"Missing audited shim in octagons-verified/rocq/: {shim_name}"
        assert ref_shim.is_file(), f"Missing reference shim in fval-verified/rocq/: {shim_name}"
        assert oct_shim.read_bytes() == ref_shim.read_bytes(), (
            f"Audited shim octagons-verified/rocq/{shim_name} must be byte-identical to fval-verified/rocq/{shim_name}"
        )


@pytest.mark.unit
def test_markdown_docs_use_valid_relative_links_and_no_emojis() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    md_paths = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        REPO_ROOT / "docs" / "PLAN_OCTAGONS_VERIFIED.md",
    ]
    for md_path in md_paths:
        assert md_path.is_file(), f"Missing Markdown document: {md_path}"
        text = md_path.read_text(encoding="utf-8")
        assert not EMOJI_RE.search(text), f"{md_path.name} must not contain emojis"
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            assert target.startswith(("./", "../")), f"{md_path.name} link must start with './' or '../': {target}"
            file_part = target.split("#", 1)[0]
            if file_part:
                resolved = (md_path.parent / file_part).resolve()
                assert resolved.exists(), f"{md_path.name} broken relative link: {target} -> {resolved}"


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
    assert rdata["exported_operations_count"] == (len(REQUIRED_OCTAGONS_OPS) + len(REQUIRED_OCTAGONS_ADAPTER_OPS))
    assert rdata["ocaml_compile_ok"] is True
    assert rdata["signature_check_ok"] is True
    assert rdata["assumptions_checked"] >= 299
    assert rdata["closed_under_global_context_count"] >= 98
    assert rdata["stdlib_reals_only_count"] == (
        rdata["assumptions_checked"] - rdata["closed_under_global_context_count"]
    )
    assert rdata["theorem_count"] >= 299
    assert rdata["total_proved_statements"] >= 510

    witnesses = rdata["negative_witnesses"]
    for name in EXPECTED_NEGATIVE_WITNESSES:
        assert witnesses.get(name) == "refuted", f"Negative witness {name} was not refuted"

    bridge = rdata["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_integers_floats_values"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["types_covered"] == EXPECTED_COMPCERT_TYPES
    assert bridge["bridge_theorem_count"] >= 54
    assert bridge["bridge_lemma_count"] >= 10
    assert bridge["zero_custom_axioms"] is True


@pytest.mark.unit
def test_diff_report_green_when_present() -> None:
    report_path = PROTO_ROOT / "diff" / "diff_report.json"
    if not report_path.is_file():
        pytest.skip("diff/diff_report.json not generated yet")
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["passed"] is True
    assert data["ops_tested"] == len(REQUIRED_OCTAGONS_OPS)
    assert data["total_cases"] >= 7000

    oct_verified = data["octagons_core"]
    assert oct_verified["wf_failures"] == 0
    assert oct_verified["soundness_failures"] == 0
    assert oct_verified["crashes"] == 0

    bugs = {entry["bug_id"]: entry for entry in data["known_bugs"]}
    for bug_id in KNOWN_OCTAGONS_BUG_IDS:
        assert bug_id in bugs, f"Missing bug entry: {bug_id}"
        entry = bugs[bug_id]
        assert entry["octagons_core_sound"] is True, f"Expected Octagons_core to succeed on {bug_id}"
        assert entry["reproduced_and_fixed"] is True

    c99 = data["c99_oracle"]
    assert c99["enabled"] is True
    assert c99["records"] >= 15000
    assert c99["checks"] >= 30000
    assert c99["octagons_core_failures"] == 0


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_rocq_verify(tmp_path: Path) -> None:
    out_file = tmp_path / "rocq_report.json"
    staging_cmd = (
        "mkdir -p /tmp/work/hptmap-verified /tmp/work/ival-verified "
        "/tmp/work/fval-verified /tmp/work/octagons-verified "
        "&& cp -r /tmp/src_hptmap /tmp/work/hptmap-verified/rocq "
        "&& cp -r /tmp/src_ival /tmp/work/ival-verified/rocq "
        "&& cp -r /tmp/src_fval /tmp/work/fval-verified/rocq "
        "&& cp -r /tmp/src_oct /tmp/work/octagons-verified/rocq "
        "&& bash /tmp/work/octagons-verified/rocq/verify.sh"
    )
    proc = _run_offline_docker_job(
        image=OCTAGONS_ROCQ_IMAGE,
        entrypoint="bash",
        command=["-lc", staging_cmd],
        copy_inputs=[
            (REPO_ROOT / "hptmap-verified" / "rocq", "/tmp/src_hptmap"),
            (REPO_ROOT / "ival-verified" / "rocq", "/tmp/src_ival"),
            (REPO_ROOT / "fval-verified" / "rocq", "/tmp/src_fval"),
            (PROTO_ROOT / "rocq", "/tmp/src_oct"),
        ],
        container_out="/tmp/work/octagons-verified/rocq/rocq_report.json",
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
    assert rep["exported_operations_count"] == (len(REQUIRED_OCTAGONS_OPS) + len(REQUIRED_OCTAGONS_ADAPTER_OPS))
    assert rep["ocaml_compile_ok"] is True
    assert rep["signature_check_ok"] is True
    assert rep["assumptions_checked"] >= 299
    assert rep["closed_under_global_context_count"] >= 98
    bridge = rep["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_integers_floats_values"
    assert "coq-compcert 3.18" in bridge["upstream_reference"]
    assert bridge["types_covered"] == EXPECTED_COMPCERT_TYPES
    assert bridge["bridge_theorem_count"] >= 54
    assert bridge["bridge_lemma_count"] >= 10
    assert bridge["zero_custom_axioms"] is True


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_diff_probe_live_framac(tmp_path: Path) -> None:
    out_file = tmp_path / "diff_report.json"
    proc = _run_offline_docker_job(
        image=FRAMAC_IMAGE,
        command=["bash /tmp/work/diff/run_diff.sh"],
        copy_inputs=[(PROTO_ROOT, "/tmp/work")],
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
    assert data["ops_tested"] == len(REQUIRED_OCTAGONS_OPS)
    assert data["octagons_core"]["wf_failures"] == 0
    assert data["octagons_core"]["soundness_failures"] == 0
    assert data["octagons_core"]["crashes"] == 0
    assert len(data["known_bugs"]) == len(KNOWN_OCTAGONS_BUG_IDS)
    assert all(b["reproduced_and_fixed"] is True for b in data["known_bugs"])
    assert data["c99_oracle"]["enabled"] is True
    assert data["c99_oracle"]["records"] >= 15000
    assert data["c99_oracle"]["octagons_core_failures"] == 0
