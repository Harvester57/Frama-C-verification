"""Host QA tests for the eva_core_v7_patch additive Eva verification layer
(final 8 standalone verified Eva cores: EvaInfra_core, ApronGlue_core,
EvaGlue_core, MemExec_core, EvalTransfer_core, DomainProduct_core,
SubdividedEval_core, Engine_core -> 46-core unified Frama-C binary).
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
EVA_V7 = DROPIN / "eva_core_v7_patch"
REPORT = EVA_V7 / "eva_core_v7_dropin_report.json"

EVA_V7_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_eva_core_v7_patch.sh",
    "eva_core_v7_report.py",
    "ptests_classification.json",
    "run_eva_core_v7_dropin.sh",
    "verified_eva_v7_cores.dune",
)
EVA_V7_SUBPATCHES = (
    "eva_v7_dune",
    "eva_infra",
    "eva_glue_engine",
    "eval_subdiv_memexec",
    "domain_product",
    "apron_glue",
)
ALLOWED_ENGINE_ADDITIVE = {
    "plugins/eva/src/dune",
    "plugins/eva/src/domains/taint_domain.ml",
    "plugins/eva/src/engine/mem_exec.ml",
}
ALLOWED_EVA_EXT_ADDITIVE = {
    "plugins/eva/src/dune",
    "plugins/eva/src/engine/transfer_stmt.ml",
}
EXTRACTED_CORES = (
    ("EvaInfra_core", "eva-infra-verified/rocq/extracted/eva_infra_core_rocq"),
    ("ApronGlue_core", "apron-glue-verified/rocq/extracted/apron_glue_core_rocq"),
    ("EvaGlue_core", "eva-glue-verified/rocq/extracted/eva_glue_core_rocq"),
    ("MemExec_core", "memexec-verified/rocq/extracted/memexec_core_rocq"),
    ("EvalTransfer_core", "eval-transfer-verified/rocq/extracted/eval_transfer_core_rocq"),
    ("DomainProduct_core", "domain-product-verified/rocq/extracted/domain_product_core_rocq"),
    ("SubdividedEval_core", "subdivided-eval-verified/rocq/extracted/subdivided_eval_rocq"),
    ("Engine_core", "engine-verified/rocq/extracted/engine_core_rocq"),
)
EXPECTED_UNIQUE_ISSUES = sorted(
    [
        0,
        32,
        33,
        34,
        42,
        104,
        105,
        111,
        112,
        113,
        118,
        119,
        120,
        121,
        122,
        *range(140, 154),
        198,
        216,
        217,
        218,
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
def test_eva_v7_subpatch_disjointness_boundaries_and_core_routing() -> None:
    files_by_sub = {s: _patch_files(EVA_V7 / "patches" / f"{s}.patch") for s in EVA_V7_SUBPATCHES}

    # Pairwise disjoint across all 6 sub-patches
    for i, s1 in enumerate(EVA_V7_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in EVA_V7_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly under plugins/eva/src/ only
    all_v7 = set().union(*files_by_sub.values())
    assert all(f.startswith("plugins/eva/src/") for f in all_v7)

    # Zero overlap with kernel_patch, non_eva_patch, v4_patch, v5_patch,
    # hptmap_kernel_patch, v6_patch; only explicitly additive overlap with
    # engine_patch and eva_ext_patch.
    kernel_files = _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
    engine_files = _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
    non_eva_files = _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
    v4_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
    v5_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v5_patch" / "patches").glob("*.patch"))))
    hpt_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "hptmap_kernel_patch" / "patches").glob("*.patch")))
    )
    v6_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / "v6_patch" / "patches").glob("*.patch"))))
    eva_ext_files = set().union(
        *(_patch_files(p) for p in sorted((DROPIN / "eva_ext_patch" / "patches").glob("*.patch")))
    )

    assert not (all_v7 & kernel_files)
    assert not (all_v7 & non_eva_files)
    assert not (all_v7 & v4_files)
    assert not (all_v7 & v5_files)
    assert not (all_v7 & hpt_files)
    assert not (all_v7 & v6_files)
    assert (all_v7 & engine_files) <= ALLOWED_ENGINE_ADDITIVE
    assert (all_v7 & eva_ext_files) <= ALLOWED_EVA_EXT_ADDITIVE

    # Distinct OCaml library public names across all 9 layers
    dune_paths = [
        DROPIN / "kernel_patch" / "verified_cores.dune",
        DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune",
        DROPIN / "v4_patch" / "verified_v4_cores.dune",
        DROPIN / "v5_patch" / "verified_v5_cores.dune",
        DROPIN / "hptmap_kernel_patch" / "verified_hptmap_core.dune",
        DROPIN / "v6_patch" / "verified_v6_cores.dune",
        DROPIN / "eva_ext_patch" / "verified_eva_ext_cores.dune",
        EVA_V7 / "verified_eva_v7_cores.dune",
    ]
    all_libs = [name for dp in dune_paths if dp.is_file() for name in _public_names(dp)]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_eva_v7_cores" in all_libs

    # Genuine Rocq core routing check in every OCaml sub-patch (no fake wiring)
    expected_modules = {
        "eva_infra": ("Eva_infra_core_rocq",),
        "eva_glue_engine": ("Eva_glue_core_rocq", "Engine_core_rocq", "Eval_transfer_core_rocq"),
        "eval_subdiv_memexec": ("Eval_transfer_core_rocq", "Subdivided_eval_rocq", "Memexec_core_rocq"),
        "domain_product": ("Domain_product_core_rocq", "Memexec_core_rocq"),
        "apron_glue": ("Apron_glue_core_rocq",),
    }
    for sub, mods in expected_modules.items():
        patch_text = (EVA_V7 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        for mod in mods:
            assert mod in patch_text, f"{sub}.patch missing {mod} routing"
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        # Anti-fake-wiring: zero zero-argument `unit -> bool` constant probes
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        # Anti-ignored-call: zero `ignore (...Eva_v7_... / ..._rocq...)` calls
        assert not re.search(
            r"\bignore\s*\([^)]*(?:Eva_v7_|_rocq|\bME\.|\bDP\.|\bET\.|\bSE\.|\bG\.|\bI\.|\bA\.)", added_lines
        ), f"{sub}.patch ignores a Rocq helper return value"
        # Anti-dead-code: zero identical-branch `if ... then X else X` or `None -> X | Some _ -> X`
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"
        for m in re.finditer(r"None\s*->\s*([^\n|]+)\|\s*Some\s+_\s*->\s*([^\n|]+)", added_lines):
            assert m.group(1).strip() != m.group(2).strip(), f"{sub}.patch has dead-coded match: {m.group(0)}"

    # Zero vendored extracted OCaml files inside dropin-integration/eva_core_v7_patch
    vendored = list(EVA_V7.rglob("*_core_rocq.ml*")) + list(EVA_V7.rglob("subdivided_eval_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"


@pytest.mark.unit
def test_eva_v7_extracted_cores_and_shim_integrity() -> None:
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

    # Byte-identical zarith_shim.ml across fval-verified and all 8 v7 stages
    z_shims = [
        REPO / "fval-verified" / "rocq" / "zarith_shim.ml",
        *(REPO / stem.split("/")[0] / "rocq" / "zarith_shim.ml" for _, stem in EXTRACTED_CORES),
    ]
    z_digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in z_shims}
    assert len(z_digests) == 1, f"zarith_shim.ml mismatch across stages: {z_digests}"

    # Byte-identical float_shim.ml across fval-verified and float-using v7 stages
    f_shims = [
        REPO / "fval-verified" / "rocq" / "float_shim.ml",
        REPO / "eval-transfer-verified" / "rocq" / "float_shim.ml",
        REPO / "subdivided-eval-verified" / "rocq" / "float_shim.ml",
        REPO / "engine-verified" / "rocq" / "float_shim.ml",
    ]
    f_digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in f_shims}
    assert len(f_digests) == 1, f"float_shim.ml mismatch across stages: {f_digests}"


@pytest.mark.unit
def test_eva_v7_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(EVA_V7_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == 41
    assert nat["reproduced"] == 41
    assert nat["controls_passed"] == 41
    assert nat["all_passed"] is True
    assert pat["total_cases"] == 41
    assert pat["fixed"] == 41
    assert pat["controls_passed"] == 41
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    per_core = rep["per_core"]
    assert set(per_core) == {name for name, _ in EXTRACTED_CORES}
    for cname, stats in per_core.items():
        assert stats["total"] > 0, cname
        assert stats["fixed"] == stats["total"], cname
        assert stats["controls_ok"] == stats["total"], cname

    issues_in_report = sorted({c["issue"] for c in rep["cases"]})
    assert issues_in_report == EXPECTED_UNIQUE_ISSUES

    apron = rep["apron_verification"]
    assert apron["helper_typecheck_ok"] is True
    assert apron["apron_domain_parse_ok"] is True
    assert apron["probe_verified_issues"] == [118, 119, 120, 121, 122]

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    d8 = rep["eight_domain_simultaneous"]
    assert d8["total"] == 109
    assert d8["sound_and_no_crash"] == 109
    assert d8["failures"] == 0

    assert rep["core_count"] == 46
    assert rep["v7_cores_added"] == 8

    ext = rep["eva_ext_nonregression"]
    assert ext["total"] == 67
    assert ext["fixed"] == 67
    assert ext["controls_passed"] == 67
    assert ext["crashes"] == 0
    assert ext["all_passed"] is True

    readme = (EVA_V7 / "README.md").read_text(encoding="utf-8")
    assert "41/41" in readme
    assert "46-core" in readme
    assert "109/109" in readme
    assert "67/67" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_eva_v7_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(EVA_V7 / f for f in EVA_V7_CORE_FILES),
        *(EVA_V7 / "patches" / f"{s}.patch" for s in EVA_V7_SUBPATCHES),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [EVA_V7 / "README.md", EVA_V7 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
