"""Host QA tests for Drop-In v8b (CIL + CilTransform + ACSL Typing full wiring)."""

from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
DROPIN_DIR = REPO_ROOT / "dropin-integration"
V8_DIR = DROPIN_DIR / "cil_acsl_full_v8_patch"
PATCH_DIR = V8_DIR / "patches"
REPORT_PATH = V8_DIR / "cil_acsl_full_v8_dropin_report.json"
CLASS_PATH = V8_DIR / "ptests_classification.json"
README_PATH = V8_DIR / "README.md"
TCB_PATH = V8_DIR / "TCB_AUDIT.md"

SUBPATCHES = ("cil_core_full", "cil_transform_full", "acsl_typing_full")

EXPECTED_SUBPATCH_FILES: dict[str, set[str]] = {
    "cil_core_full": {
        "src/kernel/internals/typing/substitute_const_globals.ml",
        "src/kernel/internals/typing/cabs2cil.ml",
        "src/kernel/services/ast_queries/cil.ml",
    },
    "cil_transform_full": {
        "src/kernel/internals/typing/unfold_loops.ml",
        "src/kernel/services/ast_transformations/inline.ml",
        "src/kernel/services/ast_transformations/contract_special_float.ml",
    },
    "acsl_typing_full": {
        "src/kernel/services/ast_queries/logic_typing.ml",
    },
}

EXPECTED_ROCQ_HOOKS: dict[str, tuple[str, ...]] = {
    "cil_core_full": (
        "Frama_c_verified_non_eva_cores.Cil_core_rocq",
        ".subst",
        ".initialize",
        ".elab",
        ".sizeof_array",
        ".cond_const",
        ".place",
    ),
    "cil_transform_full": (
        "Frama_c_verified_non_eva_cores.Cil_transform_core_rocq",
        ".copy_name_fixed",
        ".rebind_ulab",
        ".unroll_annot_fixed",
        ".retarget_fixed",
        ".rebind",
        ".inline_req_annot_fixed",
        ".sf_fixed",
        ".intersect_assigns",
    ),
    "acsl_typing_full": (
        "Frama_c_verified_non_eva_cores.Acsl_typing_core_rocq",
        ".type_ptr_sub",
        ".check_hyp",
        ".check_concl",
    ),
}

ALLOWED_PRIOR_ADDITIVE_FILES: set[str] = {
    "src/kernel/internals/typing/cabs2cil.ml",
    "src/kernel/services/ast_queries/cil.ml",
    "src/kernel/services/ast_queries/logic_typing.ml",
}

PRIOR_LAYERS = (
    "kernel_patch",
    "engine_patch",
    "non_eva_patch",
    "v4_patch",
    "v5_patch",
    "hptmap_kernel_patch",
    "v6_patch",
    "eva_ext_patch",
    "eva_core_v7_patch",
)

EXPECTED_ISSUES = [
    203,
    204,
    205,
    206,
    207,
    208,
    209,
    241,
    242,
    246,
    247,
    248,
    249,
    250,
    251,
    252,
    253,
]

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e6-\U0001f1ff]",
    flags=re.UNICODE,
)


def _parse_patch_files(patch_path: Path) -> list[str]:
    return [
        line[6:].strip() for line in patch_path.read_text(encoding="utf-8").splitlines() if line.startswith("+++ b/")
    ]


@pytest.mark.unit
def test_subpatch_files_disjoint_and_strictly_kernel() -> None:
    seen: dict[str, str] = {}
    for sp in SUBPATCHES:
        p = PATCH_DIR / f"{sp}.patch"
        assert p.exists(), f"missing {p}"
        files = _parse_patch_files(p)
        assert set(files) == EXPECTED_SUBPATCH_FILES[sp], f"unexpected file set in {sp}: {files}"
        for f in files:
            assert f.startswith("src/kernel/"), f"{sp} touches non-kernel file: {f}"
            assert not f.endswith("/dune") and f != "dune", f"{sp} must not touch dune files: {f}"
            assert f not in seen, f"overlap between {seen[f]} and {sp}: {f}"
            seen[f] = sp

    v8_files = set(seen.keys())
    for layer in PRIOR_LAYERS:
        ldir = DROPIN_DIR / layer
        if not ldir.exists():
            continue
        lfiles: set[str] = set()
        for pf in ldir.rglob("*.patch"):
            lfiles.update(_parse_patch_files(pf))
        overlap = v8_files & lfiles
        if layer == "non_eva_patch":
            assert overlap == ALLOWED_PRIOR_ADDITIVE_FILES, f"unexpected overlap with {layer}: {overlap}"
        else:
            assert not overlap, f"unexpected overlap with {layer}: {overlap}"


@pytest.mark.unit
def test_no_vendored_extracted_files() -> None:
    vendored = list(V8_DIR.rglob("*_rocq.ml*"))
    assert not vendored, f"vendored extracted files found under {V8_DIR}: {vendored}"


@pytest.mark.unit
def test_genuine_live_rocq_hook_traceability() -> None:
    for sp in SUBPATCHES:
        text = (PATCH_DIR / f"{sp}.patch").read_text(encoding="utf-8")
        added_lines = [ln[1:] for ln in text.splitlines() if ln.startswith("+") and not ln.startswith("+++")]
        added = "\n".join(added_lines)
        for token in EXPECTED_ROCQ_HOOKS[sp]:
            assert token in added, f"missing expected Rocq symbol {token!r} in {sp}.patch"
        assert not re.search(r"val\s+\w+\s*:\s*unit\s*->\s*bool", added), f"constant probe in {sp}.patch"
        assert not re.search(r"ignore\s*\([^)]*_rocq", added), f"dead ignore(..._rocq) in {sp}.patch"
        assert not re.search(r"\bthen\s+([A-Za-z0-9_.']+)\s+else\s+\1\b", added), (
            f"identical then/else branch in {sp}.patch"
        )


@pytest.mark.unit
def test_extracted_core_hygiene() -> None:
    for rel in (
        "cil-verified/rocq/extracted/cil_core_rocq.ml",
        "cil-transform-verified/rocq/extracted/cil_transform_core_rocq.ml",
        "acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.ml",
    ):
        p = REPO_ROOT / rel
        assert p.exists(), f"missing extracted core {p}"
        txt = p.read_text(encoding="utf-8")
        assert not re.search(r"\bObj\.magic\b", txt), f"Obj.magic in {rel}"
        assert not re.search(r"\bassert\s+false\b", txt), f"assert false in {rel}"
        assert not re.search(r"\s==\s", txt), f"physical equality in {rel}"
        assert not re.search(r"\bref\b|:=", txt), f"mutable ref in {rel}"


@pytest.mark.unit
def test_report_completeness_and_zero_regressions() -> None:
    assert REPORT_PATH.exists(), f"missing report {REPORT_PATH}"
    rep = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    assert rep["passed"] is True
    assert rep["stack_core_count"] == 46
    assert rep["issues_targeted"] == EXPECTED_ISSUES
    assert rep["issues_fixed_count"] == 17
    assert rep["controls_passed_count"] == 17
    assert rep["crashes"] == 0

    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == 3
    assert rep["composition"]["total_touched_files"] == 7

    assert rep["native_replay"]["all_passed"] is True
    assert rep["native_replay"]["reproduced"] == 17
    assert rep["native_replay"]["controls_passed"] == 17
    assert rep["native_replay"]["crashes"] == 0

    assert rep["patched_replay"]["all_passed"] is True
    assert rep["patched_replay"]["fixed"] == 17
    assert rep["patched_replay"]["controls_passed"] == 17
    assert rep["patched_replay"]["crashes"] == 0

    assert rep["per_core"]["Cil_core_rocq"] == {"total": 7, "fixed": 7, "controls_ok": 7}
    assert rep["per_core"]["Cil_transform_core_rocq"] == {"total": 8, "fixed": 8, "controls_ok": 8}
    assert rep["per_core"]["Acsl_typing_core_rocq"] == {"total": 2, "fixed": 2, "controls_ok": 2}

    oracle = rep["oracle_parity"]
    assert oracle["passed"] is True
    assert len(oracle["four_way_c99"]) == 5
    assert all(x["passed"] is True for x in oracle["four_way_c99"])
    assert len(oracle["ulevel_print_compile_run"]) == 2
    assert all(x["passed"] is True for x in oracle["ulevel_print_compile_run"])

    ne = rep["non_eva_nonregression"]
    assert ne["passed"] is True
    assert ne["missing_issues"] == []
    assert ne["failures"] == []
    assert len(ne["issues_covered"]) == 15

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected_count"] == 0
    assert pt["unexpected"] == []
    assert pt["identical"] + pt["soundness_fixes"] + pt["precision_diffs"] == pt["total"]

    cls_data = json.loads(CLASS_PATH.read_text(encoding="utf-8"))
    for key, val in cls_data["classifications"].items():
        assert isinstance(key, str) and "/" in key
        assert val["attribution"] in ("this layer", "another layer", "issue revert", "none"), (key, val)
        assert (val["category"] == "unattributed") == (val["attribution"] == "none"), (key, val)
        assert isinstance(val.get("reason"), str) and val["reason"].strip(), (key, val)


@pytest.mark.unit
def test_readme_report_consistency() -> None:
    rep = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    readme = README_PATH.read_text(encoding="utf-8")
    assert "17/17" in readme or "17 / 17" in readme
    assert str(rep["ptests"]["total"]) in readme
    assert str(rep["ptests"]["identical"]) in readme
    for issue in EXPECTED_ISSUES:
        assert f"#{issue}" in readme, f"missing #{issue} in README.md"


@pytest.mark.unit
def test_hygiene_lf_ascii_links_and_zero_emojis() -> None:
    files_to_check = list(V8_DIR.rglob("*")) + [Path(__file__)]
    for path in files_to_check:
        if path.is_dir():
            continue
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending found in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {path}"

    for md_path in (README_PATH, TCB_PATH):
        md_text = md_path.read_text(encoding="utf-8")
        for ch in md_text:
            assert ord(ch) < 0x2000, f"non-ASCII char U+{ord(ch):04X} in {md_path}"
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", md_text):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-explicit relative link {target!r} in {md_path}"
            clean = target.split("#", 1)[0]
            resolved = (md_path.parent / clean).resolve()
            assert resolved.exists(), f"broken relative link {target!r} in {md_path} -> {resolved}"
