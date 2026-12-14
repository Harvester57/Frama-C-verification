"""Host QA tests for the glue_v10_patch additive Drop-In Layer v10b
(upgrading the 13 remaining non_eva_patch structural fixes to direct live-data
Rocq calls, fixing kernel crash #180, and upgrading Parser/KernelSpec/
FromPdgSlicing/KernelStdlibAux/Taint glue on top of the 14-layer 50-core stack).
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
GLUE_V10 = DROPIN / "glue_v10_patch"
REPORT = GLUE_V10 / "glue_v10_dropin_report.json"

GLUE_V10_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_glue_v10_patch.sh",
    "glue_v10_report.py",
    "ptests_classification.json",
    "run_glue_v10_dropin.sh",
)
GLUE_V10_SUBPATCHES = (
    "rte_glue_v10",
    "wp_tac_glue_v10",
    "cil_acsl_glue_v10",
    "kernel_180_fix",
    "parser_v4_glue_v10",
    "kernelspec_fps_v4_glue_v10",
    "ksa_v6_glue_v10",
    "taint_engine_glue_v10",
)
FORBIDDEN_EXACT_FILES = frozenset(
    {
        "src/lib/utils/hptmap.ml",
        "src/lib/utils/hptset.ml",
    }
)
FORBIDDEN_PREFIXES = ("plugins/verified_eva_domains/",)
EXTRACTED_CORES = (
    "rte-verified/rocq/extracted/rte_core_rocq",
    "wp-vc-verified/rocq/extracted/wp_vc_core_rocq",
    "cil-verified/rocq/extracted/cil_core_rocq",
    "acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq",
    "cil-transform-verified/rocq/extracted/cil_transform_core_rocq",
    "parser-verified/rocq/extracted/parser_core_rocq",
    "kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq",
    "from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq",
    "kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq",
    "taint-verified/rocq/extracted/taint_core_rocq",
)
EXPECTED_REPRO_FILES = (
    "rte_wp/rte_wp_glue_probe.ml",
    "cil_acsl_180/180_formal_private_crash.c",
    "cil_acsl_180/180_formal_public_crash.c",
    "cil_acsl_180/ctl_180_global_local_declspec.c",
    "cil_acsl_180/cil_acsl_glue_probe.ml",
    "v4_v6_engine/316_large_cfg_nested_loop.c",
    "v4_v6_engine/339_nested_parens_ternary.c",
    "v4_v6_engine/34_partial_array_taint.c",
    "v4_v6_engine/412_printf_prec_and_scanf_init.c",
    "v4_v6_engine/repro_stale_status.c",
    "v4_v6_engine/v4_v6_engine_framac_probe.ml",
    "v4_v6_engine/v4_v6_engine_glue_probe.ml",
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _load_report_module() -> Any:
    mod_path = GLUE_V10 / "glue_v10_report.py"
    spec = importlib.util.spec_from_file_location("glue_v10_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["glue_v10_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_files(patch_path: Path) -> set[str]:
    files: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            files.add(line[6:].strip())
    return files


def _eva_tail_v10_files() -> set[str]:
    v10_patches = DROPIN / "eva_tail_v10_patch" / "patches"
    files: set[str] = set()
    for p in sorted(v10_patches.glob("*.patch")):
        files |= _patch_files(p)
    return files


@pytest.mark.unit
def test_glue_v10_scripts_and_classification_schema() -> None:
    apply_sh = (GLUE_V10 / "apply_glue_v10_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in GLUE_V10_SUBPATCHES:
        assert sub in apply_sh, f"apply_glue_v10_patch.sh missing sub-patch {sub}"

    run_sh = (GLUE_V10 / "run_glue_v10_dropin.sh").read_text(encoding="utf-8")
    for required_layer in (
        "apply_kernel_patch.sh",
        "apply_engine_patch.sh",
        "apply_non_eva_patch.sh",
        "apply_v4_patch.sh",
        "apply_v5_patch.sh",
        "apply_hptmap_kernel_patch.sh",
        "apply_v6_patch.sh",
        "apply_eva_ext_patch.sh",
        "apply_eva_core_v7_patch.sh",
        "apply_wp_full_v8_patch.sh",
        "apply_cil_acsl_full_v8_patch.sh",
        "apply_wp_gap_v9_patch.sh",
        "apply_eva_gap_v9_patch.sh",
        "apply_eva_tail_v10_patch.sh",
        "apply_glue_v10_patch.sh",
    ):
        assert required_layer in run_sh, f"run_glue_v10_dropin.sh missing {required_layer}"
    for required_nonreg in (
        "non_eva_report.py",
        "v4_report.py",
        "v6_report.py",
        "engine_report.py",
        "eva_tail_v10_report.py",
    ):
        assert required_nonreg in run_sh, f"run_glue_v10_dropin.sh missing non-regression {required_nonreg}"

    cls_data = json.loads((GLUE_V10 / "ptests_classification.json").read_text(encoding="utf-8"))
    for key, val in cls_data["classifications"].items():
        assert isinstance(key, str) and "/" in key
        assert val["attribution"] in ("this layer", "another layer", "issue revert", "none"), (key, val)
        assert (val["category"] == "unattributed") == (val["attribution"] == "none"), (key, val)
        assert isinstance(val.get("reason"), str) and val["reason"].strip(), (key, val)


@pytest.mark.unit
def test_glue_v10_anti_dummy_glue_detector_catches_violations() -> None:
    mod = _load_report_module()
    assert mod.audit_anti_dummy_glue("syn", ["val probe_ok : unit -> bool"])
    assert mod.audit_anti_dummy_glue("syn", ["let check_foo () : bool = true"])
    assert mod.audit_anti_dummy_glue("syn", ["ignore (Rte_core_rocq.api_f2i x)"])
    assert mod.audit_anti_dummy_glue("syn", ["Rte_core_rocq.api_f2i x |> ignore"])
    assert mod.audit_anti_dummy_glue("syn", ["let _ = Cil_core_rocq.api_eval_binop a b in c"])
    assert mod.audit_anti_dummy_glue("syn", ["if cond then x else x"])
    assert not mod.audit_anti_dummy_glue("syn", ["match Rte_core_rocq.api_f2i x with Some y -> y | None -> z"])


@pytest.mark.unit
def test_glue_v10_disjointness_boundaries_and_anti_dummy_glue() -> None:
    mod = _load_report_module()
    patches_dir = GLUE_V10 / "patches"
    files_by_sub: dict[str, set[str]] = {}
    for sub in GLUE_V10_SUBPATCHES:
        p = patches_dir / f"{sub}.patch"
        assert p.is_file(), f"missing sub-patch: {p}"
        fs = _patch_files(p)
        assert fs, f"empty sub-patch: {p}"
        files_by_sub[sub] = fs

    # Pairwise file disjointness across all 8 sub-patches
    for i, s1 in enumerate(GLUE_V10_SUBPATCHES):
        for s2 in GLUE_V10_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), (
                f"overlap between {s1} and {s2}: {sorted(files_by_sub[s1] & files_by_sub[s2])}"
            )

    # Strict disjointness from forbidden files, eva_tail_v10_patch's 8 files, and all dune files
    all_glue = set().union(*files_by_sub.values())
    assert not (all_glue & FORBIDDEN_EXACT_FILES), sorted(all_glue & FORBIDDEN_EXACT_FILES)
    assert not any(f.startswith(FORBIDDEN_PREFIXES) for f in all_glue), sorted(all_glue)
    eva_v10_files = _eva_tail_v10_files()
    assert len(eva_v10_files) == 8, f"expected 8 eva_tail_v10 files, found {len(eva_v10_files)}"
    assert not (all_glue & eva_v10_files), f"overlap with eva_tail_v10_patch: {sorted(all_glue & eva_v10_files)}"
    assert not any(f == "dune" or f.endswith("/dune") for f in all_glue), (
        f"glue_v10_patch must touch zero dune files: {sorted(all_glue)}"
    )

    # Static anti-dummy-glue + expected live Rocq symbols across all 8 sub-patches
    for sub in GLUE_V10_SUBPATCHES:
        p = patches_dir / f"{sub}.patch"
        added_lines = mod.patch_added_lines(p)
        errs = mod.audit_anti_dummy_glue(sub, added_lines)
        assert not errs, errs
        blob = "\n".join(added_lines)
        for sym in mod.EXPECTED_LIVE_SYMBOLS_BY_SUBPATCH.get(sub, []):
            assert sym in blob, f"{sub}.patch missing expected live Rocq symbol: {sym}"

    # Zero vendored extracted files, zero .ml/.mli outside reproducers/, zero dune files
    assert not list(GLUE_V10.rglob("*_rocq.ml*"))
    repro_root = GLUE_V10 / "reproducers"
    non_repro_ml = [
        p for p in GLUE_V10.rglob("*") if p.is_file() and p.suffix in (".ml", ".mli") and repro_root not in p.parents
    ]
    assert not non_repro_ml, f"vendored .ml/.mli outside reproducers/: {non_repro_ml}"
    assert not list(GLUE_V10.rglob("*dune*")), "glue_v10_patch must introduce no dune files"

    # All expected reproducer, control, and dynamic probe files exist
    for rel in EXPECTED_REPRO_FILES:
        assert (repro_root / rel).is_file(), f"missing reproducer/probe file: {rel}"


@pytest.mark.unit
def test_glue_v10_extracted_cores_hygiene() -> None:
    for stem_rel in EXTRACTED_CORES:
        stem = REPO / stem_rel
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


@pytest.mark.unit
def test_glue_v10_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths: list[Path] = [
        *(GLUE_V10 / f for f in GLUE_V10_CORE_FILES),
        Path(__file__),
    ]
    patches_dir = GLUE_V10 / "patches"
    if patches_dir.is_dir():
        paths.extend(sorted(patches_dir.glob("*.patch")))
    repro_dir = GLUE_V10 / "reproducers"
    if repro_dir.is_dir():
        paths.extend(
            sorted(
                p
                for p in repro_dir.rglob("*")
                if p.is_file() and p.suffix in (".c", ".h", ".ml", ".mli", ".py", ".sh", ".json", ".md")
            )
        )
    if REPORT.is_file():
        paths.append(REPORT)

    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    for md in (GLUE_V10 / "README.md", GLUE_V10 / "TCB_AUDIT.md"):
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"


@pytest.mark.unit
def test_glue_v10_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["layer"] == "glue_v10_patch"
    assert rep["core_count"] == 50
    assert rep["new_library_cores"] == []
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(GLUE_V10_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["all_passed"] is True
    assert pat["all_passed"] is True
    assert pat["crashes"] == 0

    non_reg = rep["non_regression"]
    assert non_reg["non_eva_patch"]["all_passed"] is True
    assert non_reg["non_eva_patch"]["defect_issues_sound"] == 29
    assert non_reg["non_eva_patch"]["upgraded_13_issues_sound"] == 13
    assert non_reg["v4_patch"]["all_passed"] is True
    assert non_reg["v6_patch"]["all_passed"] is True
    assert non_reg["engine_patch"]["all_passed"] is True
    assert non_reg["eva_tail_v10_patch"]["all_passed"] is True

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    readme = (GLUE_V10 / "README.md").read_text(encoding="utf-8")
    assert "50-core" in readme or "50-Core" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme
