"""Host QA suite for cil-transform-verified (CilTransform_core, Stage 41)."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

PROTO_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PROTO_ROOT.parent
ROCQ_DIR = PROTO_ROOT / "rocq"
DIFF_DIR = PROTO_ROOT / "diff"
PLAN_DOC = REPO_ROOT / "docs" / "PLAN_CIL_TRANSFORM_VERIFIED.md"
EXTRACTED_ML = ROCQ_DIR / "extracted" / "cil_transform_core_rocq.ml"
EXTRACTED_MLI = ROCQ_DIR / "extracted" / "cil_transform_core_rocq.mli"
ROCQ_REPORT = ROCQ_DIR / "rocq_report.json"
DIFF_REPORT = DIFF_DIR / "diff_report.json"
FRAMAC_VERSION = "35.0~~dev (Bromine)"
SHIM_FILES = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
DIFF_FILES = [
    "run_diff.sh",
    "diff_driver.py",
    "seeded_programs.py",
    "gen_c99_oracle.py",
    "c99_cil_transform_oracle.c",
    "diff_probe_extracted.ml",
    "probe_shim.c",
]
PROBE_FAMILIES = ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f10", "f11", "f12", "mf"]
# Live defects confirmed on Frama-C 35.0~~dev: stem -> GitHub issue on
# Harvester57/Frama-C-verification (the table of the plan).
PLAN_DEFECTS = {
    "cond_assign_tresult": 243,
    "bool_call_collapse": 244,
    "simplify_cfg_default": 245,
    "ulevel_residual_loopentry": 246,
    "inline_pre_label": 247,
    "special_float_negated_requires": 248,
    "special_float_merge_assigns": 249,
    "ulevel_invariant_residual_only": 250,
    "ulevel_copy_name_capture": 251,
    "ulevel_goto_loop_label": 252,
    "inline_requires_dropped": 253,
}
TEXT_SUFFIXES = {".v", ".ml", ".mli", ".c", ".h", ".py", ".sh", ".md", ".json", ".txt", ".rocq", ""}
BUILD_OUTPUT_RE = re.compile(r"(\.vo|\.vok|\.vos|\.glob|\.aux|\.cm[ioxa]|\.cmxa|\.cmxs|\.o|\.a|\.exe)$")
EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e0-\U0001f1ff\U0000fe0f]")
GENERATED_REPORTS = {"rocq_report.json", "diff_report.json"}
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"


def _load(name: str) -> ModuleType:
    """import a diff/ module by path (the diff/ directory is not a package)"""
    target = (DIFF_DIR / f"{name}.py").resolve()
    mod_name = f"_cil_transform_diff_{name}"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    if str(DIFF_DIR) not in sys.path:
        sys.path.insert(0, str(DIFF_DIR))
    saved: dict[str, ModuleType | None] = {}
    if name == "diff_driver":
        for dep in ("gen_c99_oracle", "seeded_programs"):
            saved[dep] = sys.modules.get(dep)
            sys.modules[dep] = _load(dep)
    spec = importlib.util.spec_from_file_location(mod_name, target)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        spec.loader.exec_module(mod)
    except BaseException:
        sys.modules.pop(mod_name, None)
        raise
    finally:
        for dep, prev in saved.items():
            if prev is None:
                sys.modules.pop(dep, None)
            else:
                sys.modules[dep] = prev
    return mod


def _load_json(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return data


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _project_files() -> list[Path]:
    """files of cil-transform-verified/ that git tracks or would track"""
    git = shutil.which("git")
    if git:
        res = subprocess.run(
            [git, "ls-files", "-co", "--exclude-standard", "--", "."],
            cwd=PROTO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            return [PROTO_ROOT / ln for ln in res.stdout.splitlines() if ln and (PROTO_ROOT / ln).is_file()]
    skip = {"__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", "_build"}
    return [p for p in PROTO_ROOT.rglob("*") if p.is_file() and not skip & set(p.parts)]


def _api_vals() -> list[str]:
    return re.findall(r"^val\s+(api_\w+)\s*:", EXTRACTED_MLI.read_text(encoding="utf-8"), re.M)


# ---------------------------------------------------------------------------
# hygiene
# ---------------------------------------------------------------------------


def test_required_diff_files_and_plan_exist() -> None:
    for rel in DIFF_FILES:
        assert (DIFF_DIR / rel).is_file(), f"missing diff/{rel}"
    assert (PROTO_ROOT / "docker" / "Dockerfile.rocq").is_file()
    assert PLAN_DOC.is_file(), f"missing {PLAN_DOC}"


def test_file_hygiene_lf_ascii_no_emoji_no_build_outputs() -> None:
    files = _project_files()
    assert files
    for f in files:
        rel = f.relative_to(PROTO_ROOT).as_posix()
        assert not BUILD_OUTPUT_RE.search(f.name), f"build output in the tree: {rel}"
        assert not f.name.endswith((".lia.cache", ".nia.cache", ".nra.cache")), f"solver cache: {rel}"
        if f.suffix not in TEXT_SUFFIXES:
            continue
        raw = f.read_bytes()
        assert b"\r" not in raw, f"CR line ending in {rel}"
        assert all(b < 128 for b in raw), f"non-ASCII byte in {rel}"
        assert not EMOJI_RE.search(raw.decode("utf-8")), f"emoji in {rel}"
        if f.suffix in (".py", ".sh", ".v"):
            assert b"\t" not in raw, f"TAB in {rel}"
    caches = [p for pat in ("*.lia.cache", "*.nia.cache", "*.nra.cache") for p in PROTO_ROOT.rglob(pat)]
    assert not caches, f"solver caches found: {caches}"


def test_run_diff_is_offline_and_never_bind_mounts() -> None:
    text = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert text.startswith("#!/usr/bin/env bash\n")
    assert "set -euo pipefail" in text
    assert "docker create --network=none" in text
    assert not re.search(r"docker (?:run|create)[^\n]*\s(?:-v|--volume|--mount)\b", text)
    assert "docker rm -f" in text and "trap cleanup EXIT" in text
    for mode in ("--inner-framac", "--inner-rocq"):
        assert mode in text


def test_shim_and_dockerfile_parity() -> None:
    fval_rocq = REPO_ROOT / "fval-verified" / "rocq"
    for shim in SHIM_FILES:
        assert (ROCQ_DIR / shim).read_bytes() == (fval_rocq / shim).read_bytes(), f"{shim} differs from fval-verified"
    df_mine = (PROTO_ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    df_ref = (REPO_ROOT / "rte-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    assert df_mine.split("LABEL ", 1)[0] == df_ref.split("LABEL ", 1)[0], "RUN layers differ from rte-verified"
    assert "CilTransform_core" in df_mine


# ---------------------------------------------------------------------------
# generators and the Python reference
# ---------------------------------------------------------------------------


def test_c99_oracle_is_generated_and_up_to_date() -> None:
    gen = _load("gen_c99_oracle")
    assert (DIFF_DIR / "c99_cil_transform_oracle.c").read_text(encoding="utf-8") == gen.gen()
    # bit-fields of every width 1..31, signed and unsigned
    assert len(gen.BITFIELDS) == 62
    assert gen.common("uint", "long") == "long" and gen.common("int", "uint") == "uint"
    assert not gen.casg_defined("int", "int", "add", 2**31 - 1, 1)
    assert not gen.casg_defined("int", "int", "div", -(2**31), -1)
    assert not gen.casg_defined("schar", "int", "shl", -1, 1)
    assert gen.casg_defined("uchar", "int", "mul", 255, 31)


def test_seeded_generator_is_deterministic_and_avoids_defect_shapes() -> None:
    sp = _load("seeded_programs")
    a = sp.generate_programs(42, 60)
    b = sp.generate_programs(42, 60)
    assert [p.source for p in a] == [p.source for p in b]
    assert sp.corpus_sha256(a) == sp.corpus_sha256(b)
    assert sp.corpus_sha256(a) != sp.corpus_sha256(sp.generate_programs(43, 60))
    frags = {f for p in a for f in p.fragments}
    assert frags == {"cond", "logic", "casg", "incdec", "switch", "loops", "inline"}
    for p in a:
        assert "_unfold_" not in p.source and not re.search(r"\bgoto\b", p.source), p.name
        assert "/*@" not in p.source, p.name
        assert not re.search(r"case [^:;]+:\s*default:", p.source), p.name
        assert "inline" not in p.fragments or p.helpers, p.name
    if DIFF_REPORT.is_file():
        c = _load_json(DIFF_REPORT)["parts"]["C"]
        assert c["corpus_sha256"] == sp.corpus_sha256(sp.generate_programs(c["seed"], c["programs"]))


def test_python_reference_semantics() -> None:
    d = _load("diff_driver")
    assert d.conv("uchar", 300) == 44 and d.conv("char", 200) == -56 and d.conv("bool", -3) == 1
    assert d.conv("bfs3", 4) == -4 and d.conv("bfu3", -1) == 7
    assert d.uac("int", "uint") == "uint" and d.uac("long", "uint") == "long" and d.uac("long", "ulong") == "ulong"
    assert d.uac("bfu31", "short") == "int" and d.uac("bfu32", "int") == "uint"
    assert d.c_binop("add", "int", 2**31 - 1, "int", 1) is None
    assert d.c_binop("div", "int", -(2**31), "int", -1) is None
    assert d.c_binop("shl", "int", -1, "int", 1) is None
    assert d.c_binop("shr", "int", -8, "int", 1) == (-4, "int")
    assert d.c_binop("sub", "uint", 0, "int", 1) == (2**32 - 1, "uint")
    assert d.c_binop("lt", "int", -1, "uint", 0) == (0, "int")
    # #243: c ? -1 : 0u into long long
    assert d.conv("long", d.conv(d.uac("int", "uint"), -1)) == 4294967295
    # #245: case 1: default: / case 2: dispatch
    items = [["c1", "d"], ["c2"]]
    assert d.py_dispatch_c99(items, 2) == 1 and d.py_dispatch_cfg(items, 2) == 0
    assert d.py_dispatch_cfg([["d", "c1"], ["c2"]], 2) == 1
    # linking: own static first (including intra-TU tentative + init), one external definition, tentative = 0
    assert d.c_link([["1si5", "2xt"], ["1xi7", "2xi3"]], 0, 1) == "5"
    assert d.c_link([["1si5", "2xt"], ["1xi7", "2xi3"]], 1, 1) == "7"
    assert d.c_link([["1st", "1si5"], ["1xi7"]], 0, 1) == "5"
    assert d.c_link([["2xt"], ["2xe"]], 1, 2) == "0"
    assert d.c_link([["2xi1"], ["2xi1"]], 0, 2) == "none"
    # shift count promotion (C99 6.5.7p3)
    assert d.c_binop("shl", "uint", 1, "uint", 2**32 + 1) == (2, "uint")


def test_part_e_reference_rejects_wrong_records() -> None:
    d = _load("diff_driver")
    good = "E conv uchar 300 44"
    bad = "E conv uchar 300 300"
    assert d.check_e_line(good.split(), good)[1] is True
    assert d.check_e_line(bad.split(), bad)[1] is False
    good = "E dispatch c1,d;c2 2 1 0"
    bad = "E dispatch c1,d;c2 2 0 0"
    assert d.check_e_line(good.split(), good)[1] is True
    assert d.check_e_line(bad.split(), bad)[1] is False
    good = "E entry 3 2 2 5 3 7"
    assert d.check_e_line(good.split(), good)[1] is True
    bad = "E entry 3 2 2 5 7 7"
    assert d.check_e_line(bad.split(), bad)[1] is False
    good_ret = "E oneret | uchar | 2 | (blk (inc 4 1) (retv 4)) | ret:3 | ret:3"
    bad_ret = "E oneret | uchar | 2 | (blk (inc 4 1) (retv 4)) | ret:2 | ret:2"
    assert d.check_e_line(good_ret.split(), good_ret)[1] is True
    assert d.check_e_line(bad_ret.split(), bad_ret)[1] is False


# ---------------------------------------------------------------------------
# the live defect table and the reproducers
# ---------------------------------------------------------------------------


def test_probe_corpus_and_expectations() -> None:
    d = _load("diff_driver")
    probes = d.probe_list(DIFF_DIR / "probes")
    names = {n for n, _, _, _ in probes}
    assert {d.probe_family(n) for n in names} >= set(PROBE_FAMILIES)
    assert set(d.REQUIRED_PROBE_FAMILIES) == set(PROBE_FAMILIES)
    defects = {f"bug_{x['stem']}" for x in d.LIVE_DEFECTS}
    for probe, why in d.PROBE_EXPECT.items():
        assert probe in names, f"expectation for a missing probe: {probe}"
        assert why in d.PROBE_EXCLUSIONS or why in defects, why
    for ex in d.PROBE_EXCLUSIONS.values():
        assert ex["status"] in ("framac_failed", "build_failed", "native_disagree", "differ") and ex["reason"]
        re.compile(ex["regex"])
    for n, srcs, sets, extra in probes:
        assert srcs and sets, n
        assert ("-fcommon" in extra) == n.startswith("mf_"), n


def test_live_defect_table_matches_plan_and_files() -> None:
    d = _load("diff_driver")
    table = {x["stem"]: x for x in d.LIVE_DEFECTS}
    assert {s: x["issue"] for s, x in table.items() if s in PLAN_DEFECTS} == PLAN_DEFECTS
    assert len({x["issue"] for x in d.LIVE_DEFECTS}) == len(d.LIVE_DEFECTS)
    plan = PLAN_DOC.read_text(encoding="utf-8")
    files = {f.name for f in (DIFF_DIR / "live").glob("*.c")}
    expected: set[str] = set()
    for stem, x in table.items():
        assert x["bug"] and x["ctl"], stem
        assert x["upstream_lines"] and x["signatures"], stem
        assert f"bug_{stem}.c" in files and f"ctl_{stem}.c" in files, stem
        expected |= {f"bug_{stem}.c", f"ctl_{stem}.c"}
        for run in x["bug"] + x["ctl"]:
            assert run["file"] in files, run["file"]
            assert run["kind"] in ("framac", "recompile")
        for name in (f"bug_{stem}.c", f"ctl_{stem}.c"):
            head = (DIFF_DIR / "live" / name).read_text(encoding="utf-8").split("*/", 1)[0]
            assert f"#{x['issue']}" in head, name
        if stem in PLAN_DEFECTS:
            assert f"`{stem}`" in plan and f"#{x['issue']}" in plan, stem
    assert files == expected, f"unexpected live files: {sorted(files ^ expected)}"


# ---------------------------------------------------------------------------
# diff_report.json
# ---------------------------------------------------------------------------


def test_diff_report_structure_and_live_defects() -> None:
    assert DIFF_REPORT.is_file(), "diff/diff_report.json missing"
    assert EXTRACTED_ML.is_file() and EXTRACTED_MLI.is_file(), "extracted OCaml missing"
    d = _load("diff_driver")
    rep = _load_json(DIFF_REPORT)
    assert FRAMAC_VERSION in rep["framac_version"]
    assert rep["image"] == "framac-dropin-src:local" and rep["network"] == "none"
    assert rep["status"] == "passed" and rep["parts_passed"] == 5 and rep["parts_pending"] == 0
    parts = rep["parts"]
    for key in ("A", "B", "C", "D", "E"):
        assert parts[key]["status"] == "passed" and parts[key]["passed"] is True, key

    a = parts["A"]
    assert a["byte_identical_4way"] and a["sanitizer_clean"]
    assert a["records"] == a["python_truth_agrees"] >= 40000
    assert a["python_truth_mismatches"] == []
    assert a["extracted_records"] == a["records"]
    assert a["extracted_agrees"] == a["records"]
    assert a["extracted_mismatches"] == []
    assert set(a["record_counts"]) == {"BOOL", "CASG", "COND", "INC", "SW"}

    b = parts["B"]
    assert b["defects"] == len(d.LIVE_DEFECTS)
    assert b["reproducers"] == b["reproducer_runs_confirmed"] > 0
    assert b["controls"] == b["control_runs_agree"] > 0
    assert b["signatures_checked"] == b["signatures_found"] > 0

    c = parts["C"]
    assert c["programs"] >= 60 and c["unexplained_count"] == 0 and c["unexplained"] == []
    assert c["native_gcc_clang_O2_agree_ubsan_clean"] == c["programs"]
    assert c["four_way_agree"] > 0.9 * c["runs"]
    assert c["combined_with_inline"] > 0 and c["combined_with_inline"] + c["combined_without_inline"] == c["programs"]
    assert set(c["option_sets"]) >= {"base", "ulevel1", "ulevel2", "ulevel3", "simplify_cfg", "inline"}
    pr = c["probes"]
    assert pr["present"] is True and pr["unexplained_count"] == 0 and pr["unexplained"] == []
    assert pr["missing_families"] == []
    assert pr["corpus_sha256"] == d.probes_sha256(DIFF_DIR / "probes"), "probe corpus changed: rerun run_diff.sh"
    assert pr["programs"] == len(d.probe_list(DIFF_DIR / "probes"))
    assert pr["native_o2_agree"] == pr["runs"]
    assert pr["native_ubsan_clean"] == pr["runs"]
    for fam in PROBE_FAMILIES:
        f = pr["families"][fam]
        assert f["programs"] >= 1 and f["unexplained"] == 0, fam
        assert f["runs"] == f["agree"] + f["excluded"] + f["attributed"], fam
    assert pr["runs"] == sum(f["runs"] for f in pr["families"].values())
    assert pr["expected"] == dict(sorted(d.PROBE_EXPECT.items()))

    live = {x["id"]: x for x in rep["live_defects"]}
    assert set(live) == {f"bug_{x['stem']}" for x in d.LIVE_DEFECTS}
    for x in d.LIVE_DEFECTS:
        r = live[f"bug_{x['stem']}"]
        assert r["reproduced_live"] is True and r["control_agrees"] is True, r["id"]
        assert r["issue"] == x["issue"] and r["upstream_lines"] == x["upstream_lines"]
        assert r["observed"] and r["expected"] and r["options"]["bug"] and r["options"]["ctl"]
        for f in r["reproducers"] + r["controls"]:
            assert (DIFF_DIR / f).is_file(), f
    assert rep["summary"]["github_issues"] == sorted(x["issue"] for x in d.LIVE_DEFECTS)


def test_diff_report_parts_d_e_against_extraction() -> None:
    assert DIFF_REPORT.is_file() and EXTRACTED_ML.is_file() and EXTRACTED_MLI.is_file()
    d = _load("diff_driver")
    rep = _load_json(DIFF_REPORT)
    assert rep["extracted_sha256"]["extracted/cil_transform_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/cil_transform_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    dp = rep["parts"]["D"]
    assert dp["unexplained_count"] == 0 and dp["errors"] == []
    sh = dp["shapes"]
    da = sh["a_cond_assign"]
    assert da["records"] == da["live_eq_upstream"] == da["native_eq_verified"] == da["native_eq_src"] > 0
    assert da["divergence_iff"] == da["records"]
    assert da["structural_eq_upstream"] == da["shapes"] > 0
    assert da["c99_differs"] > 0
    db = sh["b_call_collapse"]
    assert db["pairs"] == db["live_eq_upstream"] == db["no_collapse_only_identical"] > 0
    assert db["verified_differs"] > 0
    dc = sh["c_simplify_cfg_dispatch"]
    assert dc["records"] == dc["live_eq_upstream"] == dc["native_eq_verified"] > 0
    assert dc["upstream_differs"] > 0
    assert sh["d_ulevel_loopentry"]["loops"] == sh["d_ulevel_loopentry"]["agree"] > 0
    de = sh["e_special_float"]
    assert de["contracts"] == de["semantic_eq_upstream"] == de["structural_eq_upstream"] > 0
    assert de["verified_differs"] > 0
    fl = sh["f_multi_tu_link"]
    assert fl["references"] == fl["live_eq_model"] == fl["native_eq_model"] > 0
    e = rep["parts"]["E"]
    vals = _api_vals()
    assert e["ops_declared"] == e["ops_exercised"] == len(vals)
    assert set(e["op_calls"]) == set(vals) and all(n > 0 for n in e["op_calls"].values())
    assert e["failed_checks"] == 0 and e["failures"] == [] and e["checks"] >= 5000
    assert e["tmp_injective"] is True
    assert len(e["mutants"]) == len(d.MUTANTS) and e["mutants_caught"] == len(d.MUTANTS)
    assert all(m["caught"] for m in e["mutants"])


# ---------------------------------------------------------------------------
# rocq_report.json (written by rocq/verify.sh)
# ---------------------------------------------------------------------------


def test_rocq_report_gates() -> None:
    assert ROCQ_REPORT.is_file(), "rocq/rocq_report.json missing"
    rep = _load_json(ROCQ_REPORT)
    assert rep["status"] == "passed"
    assert rep["gates_passed"] == 6 and len(rep["gates"]) == 6
    assert rep["admitted_count"] == 0
    assert rep.get("unexpected_axioms", []) == []
    assert rep["theorem_count"] >= 72 and rep["lemma_count"] > 0
    assert rep["ocaml_compile_ok"] is True
    assert rep["signature_check_ok"] is True
    assert rep["smoke_test_ok"] is True
    assert rep["extraction_identical_to_committed"] is True
    assert rep["extracted_sha256"]["extracted/cil_transform_core_rocq.ml"] == _sha256(EXTRACTED_ML)
    assert rep["extracted_sha256"]["extracted/cil_transform_core_rocq.mli"] == _sha256(EXTRACTED_MLI)
    for shim in SHIM_FILES:
        assert rep["shim_sha256"][shim] == _sha256(ROCQ_DIR / shim), shim
    assert rep["exported_operations_count"] == len(_api_vals())
    assert rep["negative_witness_count"] == len(PLAN_DEFECTS)
    assert len(rep["negative_witnesses"]) == len(PLAN_DEFECTS)
    assert all(w["live_status"] == "confirmed_live" for w in rep["negative_witnesses"])


def test_extracted_ocaml_hygiene() -> None:
    assert EXTRACTED_ML.is_file() and EXTRACTED_MLI.is_file()
    ml = EXTRACTED_ML.read_text(encoding="utf-8")
    for bad in ("Obj.magic", "assert false", "=="):
        assert bad not in ml, bad
    assert not re.search(r"\bref\b|:=|\bmutable\b", ml)
    api_v = (ROCQ_DIR / "CtApi.v").read_text(encoding="utf-8")
    assert set(re.findall(r"^Definition\s+(api_\w+)", api_v, re.M)) == set(_api_vals())


# ---------------------------------------------------------------------------
# Markdown
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("md", [PROTO_ROOT / "README.md", PROTO_ROOT / "TCB_AUDIT.md", PLAN_DOC], ids=lambda p: p.name)
def test_markdown_hygiene_and_relative_links(md: Path) -> None:
    if not md.is_file():
        pytest.skip(f"{md.name} not written yet")
    raw = md.read_bytes()
    assert b"\r" not in raw, f"CR line ending in {md}"
    assert all(b < 128 for b in raw), f"non-ASCII byte in {md}"
    txt = raw.decode("utf-8")
    assert not EMOJI_RE.search(txt), f"emoji in {md}"
    for target in re.findall(r"\]\(([^)]+)\)", txt):
        if target.startswith(("http://", "https://", "#", "mailto:")):
            continue
        assert target.startswith(("./", "../")), f"non-relative markdown link {target!r} in {md}"
        resolved = (md.parent / target.split("#", 1)[0]).resolve()
        if resolved.name in GENERATED_REPORTS and not resolved.exists():
            continue  # written by rocq/verify.sh or diff/run_diff.sh
        assert resolved.exists(), f"broken markdown link {target!r} in {md}"


# ---------------------------------------------------------------------------
# Docker-gated offline replay
# ---------------------------------------------------------------------------


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_docker_offline_diff_replay(tmp_path: Path) -> None:
    bash = shutil.which("bash")
    assert bash is not None and shutil.which("docker") is not None
    out = tmp_path / "diff_report.json"
    env = dict(os.environ, DIFF_OUT=out.as_posix(), DIFF_LOG_DIR=tmp_path.as_posix(), MSYS_NO_PATHCONV="1")
    res = subprocess.run(
        [bash, (DIFF_DIR / "run_diff.sh").as_posix()], capture_output=True, text=True, env=env, check=False
    )
    assert res.returncode == 0, (res.stdout + res.stderr)[-3000:]
    rep = _load_json(out)
    assert rep["status"] in ("passed", "pending")
    for key in ("A", "B", "C"):
        assert rep["parts"][key]["status"] == "passed", key
    assert all(x["reproduced_live"] and x["control_agrees"] for x in rep["live_defects"])
    if EXTRACTED_ML.is_file():
        assert rep["status"] == "passed" and rep["parts_passed"] == 5
