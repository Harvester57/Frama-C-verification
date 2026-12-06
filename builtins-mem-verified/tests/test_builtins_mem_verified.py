"""Host unit tests and offline Docker integration tests for builtins-mem-verified/."""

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
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_BUILTINS_MEM_VERIFIED.md"

BUILTINS_MEM_V_FILES: tuple[str, ...] = (
    "BuiltinsMemTypes.v",
    "BuiltinsMemory.v",
    "BuiltinsString.v",
    "BuiltinsMalloc.v",
    "BuiltinsCompCertBridge.v",
    "BuiltinsMemApi.v",
    "NegativeWitnesses.v",
    "Extract.v",
)

SIBLING_DOMAINS: tuple[str, ...] = (
    "ival-verified",
    "fval-verified",
    "offsetmap-verified",
    "cvalue-verified",
    "model-verified",
)

REQUIRED_API_OPS: tuple[str, ...] = (
    # 12 memory builtins
    "api_reduce_to_valid_loc",
    "api_char_location",
    "api_compute_memcpy",
    "api_builtin_memcpy",
    "api_builtin_memmove",
    "api_memset_byte_val",
    "api_compute_memset",
    "api_builtin_memset",
    "api_builtin_is_base_aligned",
    "api_builtin_offset",
    "api_builtin_interval_split",
    "api_builtin_ungarble",
    # 17 string builtins
    "api_read_exact_char",
    "api_check_limit",
    "api_return_length",
    "api_return_pointer",
    "api_return_top",
    "api_reduce_by_validity",
    "api_do_search",
    "api_builtin_strlen",
    "api_builtin_strnlen",
    "api_builtin_memchr",
    "api_builtin_memchr_off",
    "api_builtin_rawmemchr",
    "api_builtin_strchr",
    "api_builtin_wcslen",
    "api_builtin_wcschr",
    "api_builtin_wmemchr",
    "api_builtin_wmemchr_off",
    # 19 dynamic allocation builtins
    "api_heap_model_env",
    "api_extract_size",
    "api_zero_to_max_bytes",
    "api_alloc_size_ok",
    "api_make_escaping_model",
    "api_freeable",
    "api_resolve_bases_to_free",
    "api_free_bases",
    "api_builtin_malloc",
    "api_builtin_vla_alloc",
    "api_builtin_alloca",
    "api_builtin_calloc",
    "api_builtin_free",
    "api_builtin_vla_free",
    "api_builtin_free_automatic_bases",
    "api_builtin_realloc",
    "api_builtin_reallocarray",
    "api_check_if_base_is_leaked",
    "api_builtin_check_leak",
)

CONFIRMED_BUG_ISSUES: dict[str, int] = {
    "bug_memset_imprecise_extra_oob_bottom": 49,
    "bug_is_base_aligned_div_by_zero": 50,
    "bug_string_read_exact_char_truncate": 51,
    "bug_string_return_pointer_null_overwrite": 52,
    "bug_string_return_top_crash": 53,
    "bug_vla_free_strong_on_weak_base": 54,
    "bug_realloc_imprecise_loses_data": 55,
    "bug_calloc_reallocarray_off_by_one_max_bytes": 56,
}

COMPCERT_OPS: tuple[str, ...] = (
    "Mem.alloc",
    "Mem.free",
    "Mem.loadbytes",
    "Mem.perm",
    "Mem.storebytes",
    "Mem.valid_access",
)

MARKDOWN_DOCS: tuple[Path, ...] = (
    PROTO_ROOT / "README.md",
    PROTO_ROOT / "TCB_AUDIT.md",
    PLAN_DOC,
)

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")

DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
FRAMAC_IMAGE = os.environ.get("FRAMAC_IMAGE", "framac-analysis:latest")
BUILTINS_MEM_ROCQ_IMAGE = "builtins-mem-rocq:local"
ROCQ_VERIFY_TIMEOUT = 600
DIFF_RUN_TIMEOUT = 300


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


@pytest.mark.unit
def test_required_files_exist() -> None:
    expected = [
        PROTO_ROOT / "README.md",
        PROTO_ROOT / "TCB_AUDIT.md",
        PLAN_DOC,
        PROTO_ROOT / "docker" / "Dockerfile.rocq",
        ROCQ_DIR / "dune",
        ROCQ_DIR / "dune-project",
        ROCQ_DIR / "zarith_shim.ml",
        ROCQ_DIR / "verify.sh",
        ROCQ_DIR / "rocq_report.json",
        ROCQ_DIR / "extracted" / "builtins_mem_core_rocq.ml",
        ROCQ_DIR / "extracted" / "builtins_mem_core_rocq.mli",
        DIFF_DIR / "c99_builtins_mem_oracle.c",
        DIFF_DIR / "diff_probe.ml",
        DIFF_DIR / "part_e_rocq.ml",
        DIFF_DIR / "run_diff.sh",
        DIFF_DIR / "diff_report.json",
        DIFF_DIR / "live" / "run_live_reproducers.sh",
        DIFF_DIR / "live" / "live_bugs_summary.json",
    ] + [ROCQ_DIR / f for f in BUILTINS_MEM_V_FILES]
    missing = [str(p) for p in expected if not p.is_file()]
    assert not missing, f"Missing required files: {missing}"


@pytest.mark.unit
def test_dockerfile_shares_run_layers_with_siblings() -> None:
    ours = _extract_before_label(PROTO_ROOT / "docker" / "Dockerfile.rocq")
    model_df = REPO_ROOT / "model-verified" / "docker" / "Dockerfile.rocq"
    assert ours == _extract_before_label(model_df), "Dockerfile RUN layers before LABEL must match sibling domains"


@pytest.mark.unit
def test_zarith_shim_byte_identical_to_fval() -> None:
    ours = (ROCQ_DIR / "zarith_shim.ml").read_bytes()
    fval = (REPO_ROOT / "fval-verified" / "rocq" / "zarith_shim.ml").read_bytes()
    assert ours == fval


@pytest.mark.unit
def test_rocq_sources_hygiene_and_zero_holes() -> None:
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == sorted(BUILTINS_MEM_V_FILES)

    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
        r"Hypothesis|Hypotheses|Context|Abort)\b"
    )
    for fname in BUILTINS_MEM_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"CR line ending in {fname}"
        assert b"\t" not in raw, f"TAB in {fname}"
        assert all(c <= 127 for c in raw), f"Non-ASCII byte in {fname}"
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
def test_extracted_ocaml_hygiene_and_interface() -> None:
    ml = (ROCQ_DIR / "extracted" / "builtins_mem_core_rocq.ml").read_text(encoding="utf-8")
    mli = (ROCQ_DIR / "extracted" / "builtins_mem_core_rocq.mli").read_text(encoding="utf-8")

    assert "\r" not in ml and "\r" not in mli
    assert "Obj.magic" not in ml and "Obj.magic" not in mli
    assert "assert false" not in ml
    assert "==" not in ml
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)

    mli_ops = set(re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M))
    expected = set(REQUIRED_API_OPS) | {"api_exported_ops"}
    assert mli_ops == expected


@pytest.mark.unit
def test_rocq_report_gates_and_counts() -> None:
    report = _load_json(ROCQ_DIR / "rocq_report.json")
    assert report["track"] == "B"
    assert report["tool"] == "rocq"
    assert report["admitted_count"] == 0
    assert report["zero_custom_axioms"] is True
    assert report["zero_axioms_core"] is True
    assert report["zero_obj_magic"] is True
    assert report["zero_assert_false"] is True
    assert report["zero_physical_equality"] is True
    assert report["zero_mutable_refs"] is True
    assert report["zarith_shim_identical_to_fval"] is True
    assert report["exported_operations_count"] == len(REQUIRED_API_OPS)
    assert report["assumptions_checked"] == report["theorem_count"]
    assert report["closed_under_global_context_count"] == report["theorem_count"]
    assert report["unexpected_axioms"] == []
    assert report["ocaml_compile_ok"] is True
    assert report["signature_check_ok"] is True

    assert set(report["composition"]["sibling_theories"]) == {
        "IvalVerified",
        "FvalVerified",
        "OffsetmapVerified",
        "CvalueVerified",
        "ModelVerified",
    }

    bridge = report["compcert_bridge"]
    assert bridge["mode"] == "upstream_coq_compcert_3_18_memory_multiblock"
    assert bridge["zero_custom_axioms"] is True
    assert set(COMPCERT_OPS).issubset(set(bridge["operations_covered"]))
    assert set(bridge["endiannesses_covered"]) == {"big_endian", "little_endian"}

    for bug_id, issue in CONFIRMED_BUG_ISSUES.items():
        assert report["negative_witnesses"][bug_id] == "refuted"
        detail = report["negative_witness_details"][bug_id]
        assert detail["github_issue"] == issue
        assert len(detail["refutations"]) >= 1
        assert len(detail["fixed_theorems"]) >= 1


@pytest.mark.unit
def test_compcert_bridge_direct_upstream_imports() -> None:
    src = _strip_coq_comments((ROCQ_DIR / "BuiltinsCompCertBridge.v").read_text(encoding="utf-8"))
    assert "From compcert.lib Require Import" in src
    assert "From compcert.common Require Import" in src
    assert "Memory" in src and "Memdata" in src and "Values" in src and "Integers" in src


@pytest.mark.unit
def test_diff_report_and_live_reproducers() -> None:
    diff_report = _load_json(DIFF_DIR / "diff_report.json")
    assert diff_report["passed"] is True
    assert diff_report["domain"] == "BuiltinsMem_core"
    assert diff_report["framac"]["unexplained"] == 0
    assert diff_report["harness_errors"] == []

    oracle_build = diff_report["c99_oracle_build"]
    assert oracle_build["bit_identical"] is True
    assert oracle_build["trace_lines"] > 10000
    assert len(oracle_build["builds"]) >= 4

    c99_oracle = diff_report["c99_oracle"]
    assert c99_oracle["enabled"] is True
    assert c99_oracle["replay_mismatches"] == 0

    live = diff_report["live_reproducers"]
    assert live["total_defects"] == len(CONFIRMED_BUG_ISSUES)
    assert live["reproduced_count"] == len(CONFIRMED_BUG_ISSUES)
    assert live["all_reproduced"] is True
    live_map = {d["bug_id"]: d for d in live["defects"]}
    for bug_id, issue in CONFIRMED_BUG_ISSUES.items():
        assert bug_id in live_map
        assert live_map[bug_id]["github_issue"] == issue
        assert live_map[bug_id]["reproduced"] is True

    part_e = diff_report["part_e"]
    assert part_e["enabled"] is True
    assert part_e["passed"] is True
    assert part_e["api_exported_ops"] == len(REQUIRED_API_OPS)
    assert part_e["api_ops_tested"] == len(REQUIRED_API_OPS)
    assert part_e["api_ops_missing"] == []
    assert part_e["soundness_failures"] == 0
    assert part_e["crashes"] == 0
    assert part_e["total_checks"] >= 10000
    assert len(part_e["regression_witnesses"]) == len(CONFIRMED_BUG_ISSUES)
    assert all(w["fixed"] is True for w in part_e["regression_witnesses"])
    assert part_e["c99_oracle_rocq"]["enabled"] is True
    assert part_e["c99_oracle_rocq"]["failures"] == 0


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


@pytest.mark.integration
@pytest.mark.slow
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_rocq_verify(tmp_path: Path) -> None:
    stage = tmp_path / "verify_stage"
    for dom in (*SIBLING_DOMAINS, "builtins-mem-verified"):
        dst = stage / dom / "rocq"
        dst.mkdir(parents=True)
        for f in (REPO_ROOT / dom / "rocq").iterdir():
            if f.is_file():
                shutil.copy2(f, dst / f.name)

    create = subprocess.run(
        [
            "docker",
            "create",
            "--network=none",
            BUILTINS_MEM_ROCQ_IMAGE,
            "bash",
            "-lc",
            "cp -r /tmp/src /tmp/work && cd /tmp/work/builtins-mem-verified/rocq && bash verify.sh",
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cid = create.stdout.strip()
    try:
        subprocess.run(["docker", "cp", str(stage), f"{cid}:/tmp/src"], check=True)
        res = subprocess.run(
            ["docker", "start", "-a", cid],
            capture_output=True,
            text=True,
            timeout=ROCQ_VERIFY_TIMEOUT,
        )
        assert res.returncode == 0, res.stdout[-2000:] + "\n" + res.stderr[-2000:]
    finally:
        subprocess.run(["docker", "rm", "-f", cid], capture_output=True)
