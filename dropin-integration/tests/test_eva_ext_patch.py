"""Host QA tests for the eva_ext_patch additive Eva verification layer
(8 standalone Eva cores: BuiltinsMem_core, InitScoping_core, Partitioning_core,
Traces_core, LogicEval_core, Mthread_core, LogicEvalExt_core, Numerors_core).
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
EVA_EXT = DROPIN / "eva_ext_patch"
REPORT = EVA_EXT / "eva_ext_dropin_report.json"

EVA_EXT_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_eva_ext_patch.sh",
    "eva_ext_report.py",
    "ptests_classification.json",
    "run_eva_ext_dropin.sh",
    "verified_eva_ext_cores.dune",
)
EVA_EXT_SUBPATCHES = (
    "eva_dune",
    "builtins_init",
    "logic_eval",
    "partitioning",
    "numerors",
    "traces",
    "mthread",
)
ALLOWED_ENGINE_ADDITIVE = {
    "plugins/eva/src/dune",
    "plugins/eva/src/partitioning/trace_partitioning.ml",
}
EXTRACTED_CORES = (
    ("BuiltinsMem_core", "builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq"),
    ("InitScoping_core", "init-scoping-verified/rocq/extracted/init_scoping_core_rocq"),
    ("Partitioning_core", "partitioning-verified/rocq/extracted/partitioning_core_rocq"),
    ("Traces_core", "traces-verified/rocq/extracted/traces_core_rocq"),
    ("LogicEval_core", "logic-eval-verified/rocq/extracted/logic_eval_core_rocq"),
    ("Mthread_core", "mthread-verified/rocq/extracted/mthread_core_rocq"),
    ("LogicEvalExt_core", "logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq"),
    ("Numerors_core", "numerors-verified/rocq/extracted/numerors_core_rocq"),
)
EXPECTED_ISSUES = sorted(
    [
        *range(49, 57),
        *range(62, 104),
        *range(123, 140),
    ]
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_eva_ext_subpatch_disjointness_boundaries_and_core_routing() -> None:
    files_by_sub = {s: _patch_files(EVA_EXT / "patches" / f"{s}.patch") for s in EVA_EXT_SUBPATCHES}

    # Pairwise disjoint across all 7 sub-patches
    for i, s1 in enumerate(EVA_EXT_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in EVA_EXT_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly under plugins/eva/src/ only
    all_eva_ext = set().union(*files_by_sub.values())
    assert all(f.startswith("plugins/eva/src/") for f in all_eva_ext)

    # Zero overlap with kernel_patch, non_eva_patch, v4_patch, v5_patch;
    # only explicitly additive overlap with engine_patch
    kernel_files = _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
    engine_files = _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
    non_eva_files = _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
    v4_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
    v5_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v5_patch" / "patches").glob("*.patch"))))

    assert not (all_eva_ext & kernel_files)
    assert not (all_eva_ext & non_eva_files)
    assert not (all_eva_ext & v4_files)
    assert not (all_eva_ext & v5_files)
    assert (all_eva_ext & engine_files) <= ALLOWED_ENGINE_ADDITIVE

    # Distinct OCaml library public names across all layers
    libs = [
        _public_names(DROPIN / "kernel_patch" / "verified_cores.dune"),
        _public_names(DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune"),
        _public_names(DROPIN / "v4_patch" / "verified_v4_cores.dune"),
        _public_names(DROPIN / "v5_patch" / "verified_v5_cores.dune"),
        _public_names(EVA_EXT / "verified_eva_ext_cores.dune"),
    ]
    all_libs = [name for group in libs for name in group]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_eva_ext_cores" in all_libs

    # Genuine Rocq core routing check in every OCaml sub-patch (no fake wiring)
    expected_modules = {
        "builtins_init": ("Builtins_mem_core_rocq", "Init_scoping_core_rocq"),
        "logic_eval": ("Logic_eval_core_rocq", "Logic_eval_ext_core_rocq"),
        "partitioning": ("Partitioning_core_rocq",),
        "numerors": ("Numerors_core_rocq",),
        "traces": ("Traces_core_rocq",),
        "mthread": ("Mthread_core_rocq",),
    }
    for sub, mods in expected_modules.items():
        patch_text = (EVA_EXT / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        for mod in mods:
            assert mod in patch_text, f"{sub}.patch missing {mod} routing"
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        # Anti-fake-wiring: zero zero-argument `unit -> bool` constant probes
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        # Anti-dead-code: zero identical-branch `if ... then X else X` or `None -> X | Some _ -> X`
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"
        for m in re.finditer(r"None\s*->\s*([^\n|]+)\|\s*Some\s+_\s*->\s*([^\n|]+)", added_lines):
            assert m.group(1).strip() != m.group(2).strip(), f"{sub}.patch has dead-coded match: {m.group(0)}"

    # Non-tautological #81 native probe check
    probe81 = (EVA_EXT / "reproducers" / "traces" / "traces_probe_81.ml").read_text(encoding="utf-8")
    assert "PROBE_81_NATIVE BACK_JOINS=" in probe81
    assert "if TD.Node.compare src e.TD.edge_dst <= 0" not in probe81

    # Zero vendored extracted OCaml files inside dropin-integration/eva_ext_patch
    vendored = list(EVA_EXT.rglob("*_core_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"


@pytest.mark.unit
def test_eva_ext_extracted_cores_and_shim_integrity() -> None:
    for cname, stem in EXTRACTED_CORES:
        ml = REPO / f"{stem}.ml"
        mli = REPO / f"{stem}.mli"
        assert ml.is_file(), ml
        assert mli.is_file(), mli
        for path in (ml, mli):
            text = path.read_text(encoding="utf-8")
            assert "Obj.magic" not in text, f"{cname}: Obj.magic in {path}"
            assert "assert false" not in text, f"{cname}: assert false in {path}"
            assert " == " not in text, f"{cname}: physical equality in {path}"
            assert not re.search(r"\bref\b|:=", text), f"{cname}: mutable ref in {path}"

    # Byte-identical zarith_shim.ml across fval-verified and all 8 eva_ext stages
    z_shims = [
        REPO / "fval-verified" / "rocq" / "zarith_shim.ml",
        *(REPO / stem.split("/")[0] / "rocq" / "zarith_shim.ml" for _, stem in EXTRACTED_CORES),
    ]
    z_digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in z_shims}
    assert len(z_digests) == 1, f"zarith_shim.ml mismatch across stages: {z_digests}"

    # Byte-identical float_shim.ml across fval-verified and float-using stages
    f_shims = [
        REPO / "fval-verified" / "rocq" / "float_shim.ml",
        REPO / "init-scoping-verified" / "rocq" / "float_shim.ml",
        REPO / "partitioning-verified" / "rocq" / "float_shim.ml",
        REPO / "logic-eval-ext-verified" / "rocq" / "float_shim.ml",
    ]
    f_digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in f_shims}
    assert len(f_digests) == 1, f"float_shim.ml mismatch across stages: {f_digests}"


@pytest.mark.unit
def test_eva_ext_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(EVA_EXT_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == 67
    assert nat["reproduced"] == 67
    assert nat["controls_passed"] == 67
    assert nat["all_passed"] is True
    assert pat["total_cases"] == 67
    assert pat["fixed"] == 67
    assert pat["controls_passed"] == 67
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    per_core = rep["per_core"]
    assert set(per_core) == {name for name, _ in EXTRACTED_CORES}
    for cname, stats in per_core.items():
        assert stats["total"] > 0, cname
        assert stats["fixed"] == stats["total"], cname
        assert stats["controls_ok"] == stats["total"], cname

    issues_in_report = sorted(c["issue"] for c in rep["cases"])
    assert issues_in_report == EXPECTED_ISSUES

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    d8 = rep["eight_domain_simultaneous"]
    assert d8["total"] == 109
    assert d8["sound_and_no_crash"] == 109
    assert d8["failures"] == 0

    readme = (EVA_EXT / "README.md").read_text(encoding="utf-8")
    assert "67/67" in readme
    assert "36-core" in readme
    assert "109/109" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_eva_ext_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(EVA_EXT / f for f in EVA_EXT_CORE_FILES),
        *(EVA_EXT / "patches" / f"{s}.patch" for s in EVA_EXT_SUBPATCHES),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [EVA_EXT / "README.md", EVA_EXT / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
