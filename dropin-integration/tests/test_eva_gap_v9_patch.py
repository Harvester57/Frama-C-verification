"""Host QA tests for the eva_gap_v9_patch additive Drop-In v9b layer
(wiring Stage 50 EvaGap_core into Frama-C as frama-c.verified_eva_gap_cores
for all 10 Stage 50 live defects #430-#439 and upgrading all 24 Section 3B
structural OCaml glue fixes from eva_ext_patch to live Rocq calls).
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
EVA_V9 = DROPIN / "eva_gap_v9_patch"
WP_V9 = DROPIN / "wp_gap_v9_patch"
REPORT = EVA_V9 / "eva_gap_v9_dropin_report.json"

EVA_V9_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_eva_gap_v9_patch.sh",
    "eva_gap_v9_report.py",
    "ptests_classification.json",
    "run_eva_gap_v9_dropin.sh",
    "verified_eva_gap_cores.dune",
)
EVA_V9_SUBPATCHES = (
    "lib_reexport",
    "rational_numerors",
    "abstract_interp",
    "eva_domains_engine",
    "mthread_v9",
    "glue_builtins_part",
    "glue_traces_logic",
)
ALLOWED_PREFIXES = (
    "src/lib/dune",
    "src/lib/arithmetic/",
    "src/kernel/services/abstract_interp/",
    "plugins/eva/share/eva/",
    "plugins/eva/src/",
)
EXPECTED_STAGE50_ISSUES = list(range(430, 440))
EXPECTED_SECTION_3B_ISSUES = [
    49,
    55,
    68,
    69,
    70,
    71,
    72,
    73,
    74,
    75,
    77,
    78,
    79,
    83,
    87,
    88,
    90,
    94,
    95,
    96,
    100,
    101,
    103,
    124,
]
EXPECTED_STAGE50_SYMBOLS = (
    "api_base_alignof_abs",
    "api_final_empty_struct",
    "api_convert_abs_targets",
    "api_int_set_complement_under",
    "api_int_set_scale",
    "api_pthread_mutex_trylock",
    "api_pthread_join_ret",
    "api_recursion_check_spec",
    "api_inout_assign",
    "api_inout_overwrite",
    "api_sm_remove",
    "api_domain_mode_pretty",
    "api_rational_of_string",
    "api_numerors_rational_of_string_guard",
)
EXPECTED_GLUE_SYMBOLS = (
    "api_glue_fix_49",
    "api_glue_fix_55",
    "api_glue_fix_68",
    "api_glue_fix_69",
    "api_glue_fix_70",
    "api_glue_fix_71",
    "api_glue_fix_72",
    "api_glue_fix_73",
    "api_glue_fix_74",
    "api_glue_fix_74_join",
    "api_glue_fix_75",
    "api_glue_fix_77",
    "api_glue_fix_78",
    "api_glue_fix_79",
    "api_glue_fix_83",
    "api_glue_fix_87",
    "api_glue_fix_87_norm_bool",
    "api_glue_fix_88",
    "api_glue_fix_90",
    "api_glue_fix_94",
    "api_glue_fix_95",
    "api_glue_fix_96",
    "api_glue_fix_100",
    "api_glue_fix_101",
    "api_glue_fix_103",
    "api_glue_fix_124",
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_eva_gap_v9_disjointness_boundaries_and_live_routing() -> None:
    files_by_sub = {s: _patch_files(EVA_V9 / "patches" / f"{s}.patch") for s in EVA_V9_SUBPATCHES}

    # Pairwise disjoint across all 7 sub-patches
    for i, s1 in enumerate(EVA_V9_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in EVA_V9_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly under allowed Eva/kernel/arithmetic/lib_reexport paths only
    all_v9b = set().union(*files_by_sub.values())
    assert all(f == "src/lib/dune" or f.startswith(ALLOWED_PREFIXES[1:]) for f in all_v9b), sorted(all_v9b)
    assert not any(f.startswith(("plugins/wp/", "plugins/region/", "src/lib/qed/", "plugins/alias/")) for f in all_v9b)

    # Zero overlap with WP layers (wp_full_v8_patch, wp_gap_v9_patch) and cil_acsl_full_v8_patch
    wp_v8_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "wp_full_v8_patch" / "patches").glob("*.patch")))
    )
    cil_v8_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "cil_acsl_full_v8_patch" / "patches").glob("*.patch")))
    )
    wp_v9_files = set().union(*(_patch_files(p) for p in sorted((WP_V9 / "patches").glob("*.patch"))))
    assert not (all_v9b & wp_v8_files)
    assert not (all_v9b & cil_v8_files)
    assert not (all_v9b & wp_v9_files)

    # Distinct library name
    libs = _public_names(EVA_V9 / "verified_eva_gap_cores.dune")
    assert libs == {"frama-c.verified_eva_gap_cores"}

    # Live-data Rocq symbol routing across all 14 Stage 50 symbols + all 24 Section 3B glue symbols
    all_added_lines: list[str] = []
    for sub in EVA_V9_SUBPATCHES:
        patch_text = (EVA_V9 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        all_added_lines.append(added_lines)
        if sub != "lib_reexport":
            assert "Eva_gap_core_rocq" in added_lines, f"{sub}.patch missing Eva_gap_core_rocq"
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        assert not re.search(r"\bignore\s*\([^)]*(?:_rocq|EG\.)", added_lines), (
            f"{sub}.patch ignores a Rocq helper return value"
        )
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"

    combined_added = "\n".join(all_added_lines)
    for sym in EXPECTED_STAGE50_SYMBOLS:
        assert sym in combined_added, f"missing Stage 50 Rocq symbol: {sym}"
    for sym in EXPECTED_GLUE_SYMBOLS:
        assert sym in combined_added, f"missing Section 3B glue Rocq symbol: {sym}"

    # Zero vendored extracted OCaml files inside dropin-integration/eva_gap_v9_patch
    vendored = list(EVA_V9.rglob("*_core_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"


@pytest.mark.unit
def test_eva_gap_v9_extracted_core_and_shim_hygiene() -> None:
    stem = REPO / "eva-gap-verified" / "rocq" / "extracted" / "eva_gap_core_rocq"
    ml = stem.with_suffix(".ml")
    mli = stem.with_suffix(".mli")
    assert ml.is_file(), ml
    assert mli.is_file(), mli
    for path in (ml, mli):
        text = path.read_text(encoding="utf-8")
        assert "Obj.magic" not in text, path
        assert "assert false" not in text, path
        assert " == " not in text, path
        assert not re.search(r"\bref\b|:=", text), path
        assert "Float_shim" not in text, path

    z_ref = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    z_eg = REPO / "eva-gap-verified" / "rocq" / "zarith_shim.ml"
    assert hashlib.sha256(z_ref.read_bytes()).hexdigest() == hashlib.sha256(z_eg.read_bytes()).hexdigest()


@pytest.mark.unit
def test_eva_gap_v9_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["core"] == "EvaGap_core"
    assert rep["stage"] == 50
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(EVA_V9_SUBPATCHES)
    assert rep["composition"]["section_3b_upgraded_count"] == 24
    assert rep["composition"]["section_3b_remaining_structural_glue"] == 0
    assert rep["composition"]["section_3b_upgraded_issues"] == EXPECTED_SECTION_3B_ISSUES

    glue = rep["section_3b_glue_upgrade"]
    assert glue["static_upgraded"] == 24
    assert glue["total"] == 24
    assert glue["remaining_structural_glue"] == 0
    assert glue["dynamic_probe_passed"] is True

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == 10
    assert nat["reproduced"] == 10
    assert nat["controls_passed"] == 10
    assert nat["all_passed"] is True
    assert pat["total_cases"] == 10
    assert pat["fixed"] == 10
    assert pat["controls_passed"] == 10
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    issues_in_report = sorted({c["issue"] for c in rep["cases"]})
    assert issues_in_report == EXPECTED_STAGE50_ISSUES

    ext = rep["eva_ext_nonregression"]
    assert ext["total"] == 67
    assert ext["fixed"] == 67
    assert ext["controls_passed"] == 67
    assert ext["crashes"] == 0
    assert ext["all_passed"] is True

    d8 = rep["eight_domain_simultaneous"]
    assert d8["total"] == 109
    assert d8["sound_and_no_crash"] == 109
    assert d8["failures"] == 0

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    readme = (EVA_V9 / "README.md").read_text(encoding="utf-8")
    assert "10/10" in readme
    assert "24/24" in readme
    assert "67/67" in readme
    assert "109/109" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_eva_gap_v9_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(EVA_V9 / f for f in EVA_V9_CORE_FILES),
        *(EVA_V9 / "patches" / f"{s}.patch" for s in EVA_V9_SUBPATCHES),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [EVA_V9 / "README.md", EVA_V9 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
