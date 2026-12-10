"""Host QA tests for the eva_tail_v10_patch additive Drop-In v10 layer
(wiring BuiltinsFloat_core #107/#110, Cvalue_core assume_pointer/backward_binop,
InoutSign_core #114-#116, and BitwiseOffsm_core #35-#37/#39-#40 into
plugins/eva/src/ on top of the 13-layer 48-core Frama-C stack -> 50-core binary).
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
EVA_V10 = DROPIN / "eva_tail_v10_patch"
REPORT = EVA_V10 / "eva_tail_v10_dropin_report.json"

EVA_V10_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_eva_tail_v10_patch.sh",
    "eva_tail_v10_report.py",
    "ptests_classification.json",
    "run_eva_tail_v10_dropin.sh",
    "verified_eva_v10_cores.dune",
)
EVA_V10_SUBPATCHES = (
    "eva_v10_dune",
    "builtins_split_watch",
    "inout_domain_v10",
    "cvalue_fwd_bwd",
    "offsm_native_v10",
)
FORBIDDEN_PREFIXES = (
    "src/kernel/",
    "src/lib/",
    "share/libc/",
    "plugins/wp/",
    "plugins/region/",
    "src/lib/qed/",
)
EXPECTED_SYMBOLS_BY_SUBPATCH: dict[str, tuple[str, ...]] = {
    "builtins_split_watch": (
        "Builtins_float_core_rocq",
        "api_aux_split",
        "ocaml_max_int",
        "api_add_watch",
    ),
    "cvalue_fwd_bwd": (
        "Cvalue_core_rocq",
        "api_assume_pointer",
        "api_backward_binop",
    ),
    "inout_domain_v10": (
        "Inout_sign_core_rocq",
        "api_io",
        "api_io_view",
        "api_catenate",
        "api_io_assume",
        "api_io_entry_state",
        "api_io_finalize_call",
        "insert_itv",
        "itv_of_list",
    ),
    "offsm_native_v10": (
        "Bitwise_offsm_rocq",
        "api_ov_inject",
        "api_ov_read_bit",
        "mk_norm_slice",
        "slice_restrict",
        "ov_map2",
        "om_size",
        "ov_sign_bit",
        "ov_signed_default",
        "api_bw_store",
    ),
}
EXPECTED_CASE_IDS = sorted(
    [
        "bf-107-split-level-overflow",
        "bf-110-watch-outside-fatal",
        "cvalue-assume-pointer-float",
        "cvalue-backward-binop-float",
        "inout-114-call-args",
        "inout-115-recursive-copies",
        "inout-116-entry-initializers",
        "offsm-35-merge-list-neg-rem",
        "offsm-36-read-bit-uninit-zero",
        "offsm-37-signed-cast-botvalue",
        "offsm-39-merge-list-mismatch",
        "offsm-40-domain-store-top-size",
    ]
)
EXPECTED_REPRO_FILES = (
    "builtins_cvalue/bf107_split_level_overflow.c",
    "builtins_cvalue/bf107_split_level_control.c",
    "builtins_cvalue/bf110_watch_outside_fatal.c",
    "builtins_cvalue/bf110_watch_control.c",
    "builtins_cvalue/cvalue_fwd_bwd_probe.ml",
    "inout_v10/io_114_call_args.c",
    "inout_v10/io_114_ctrl_direct_assign.c",
    "inout_v10/io_115_recursive_copies.c",
    "inout_v10/io_115_ctrl_nonrec_call.c",
    "inout_v10/io_116_entry_initializers.c",
    "inout_v10/io_116_ctrl_zero_init.c",
    "offsm_v10/offsm_v10_probe.ml",
    "offsm_v10/offsm_bitwise_cli_control.c",
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_eva_tail_v10_disjointness_boundaries_and_live_routing() -> None:
    files_by_sub = {s: _patch_files(EVA_V10 / "patches" / f"{s}.patch") for s in EVA_V10_SUBPATCHES}

    # Pairwise disjoint across all 5 sub-patches
    for i, s1 in enumerate(EVA_V10_SUBPATCHES):
        assert files_by_sub[s1], f"empty sub-patch: {s1}"
        for s2 in EVA_V10_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strictly inside plugins/eva/src/ only; zero forbidden roots
    all_v10 = set().union(*files_by_sub.values())
    assert all(f.startswith("plugins/eva/src/") for f in all_v10), sorted(all_v10)
    assert not any(f.startswith(FORBIDDEN_PREFIXES) for f in all_v10)

    # Zero overlap with WP/CIL layers (wp_full_v8, cil_acsl_full_v8, wp_gap_v9)
    for other_dir in ("wp_full_v8_patch", "cil_acsl_full_v8_patch", "wp_gap_v9_patch"):
        other_files = set().union(*(_patch_files(p) for p in sorted((DROPIN / other_dir / "patches").glob("*.patch"))))
        assert not (all_v10 & other_files), f"unexpected overlap with {other_dir}: {sorted(all_v10 & other_files)}"

    # Distinct public library name across all drop-in dune files
    dune_paths = [
        DROPIN / "kernel_patch" / "verified_cores.dune",
        DROPIN / "engine_patch" / "verified_engine_cores.dune",
        DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune",
        DROPIN / "v4_patch" / "verified_v4_cores.dune",
        DROPIN / "v5_patch" / "verified_v5_cores.dune",
        DROPIN / "hptmap_kernel_patch" / "verified_hptmap_cores.dune",
        DROPIN / "v6_patch" / "verified_v6_cores.dune",
        DROPIN / "eva_ext_patch" / "verified_eva_ext_cores.dune",
        DROPIN / "eva_core_v7_patch" / "verified_eva_v7_cores.dune",
        DROPIN / "wp_gap_v9_patch" / "verified_wp_gap_cores.dune",
        DROPIN / "eva_gap_v9_patch" / "verified_eva_gap_cores.dune",
        EVA_V10 / "verified_eva_v10_cores.dune",
    ]
    all_libs = [name for dp in dune_paths if dp.is_file() for name in _public_names(dp)]
    assert len(all_libs) == len(set(all_libs)), f"duplicate public library names: {all_libs}"
    assert _public_names(EVA_V10 / "verified_eva_v10_cores.dune") == {"frama-c.verified_eva_v10_cores"}

    # Live-data Rocq symbol routing & forbidden-pattern checks across all 5 sub-patches
    for sub in EVA_V10_SUBPATCHES:
        patch_text = (EVA_V10 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        added_lines = "\n".join(
            line[1:] for line in patch_text.splitlines() if line.startswith("+") and not line.startswith("+++")
        )
        assert not re.search(r"val\s+[a-z0-9_]+\s*:\s*unit\s*->\s*bool\b", added_lines), (
            f"{sub}.patch declares a unit -> bool constant probe"
        )
        assert not re.search(
            r"\bignore\s*\([^)]*(?:_rocq|Builtins_float_core|Cvalue_core|Inout_sign_core|Bitwise_offsm)",
            added_lines,
        ), f"{sub}.patch ignores a Rocq helper return value"
        for m in re.finditer(r"\bthen\s+(\S+)\s+else\s+(\S+)", added_lines):
            assert m.group(1) != m.group(2), f"{sub}.patch has dead-coded branch: {m.group(0)}"
        for sym in EXPECTED_SYMBOLS_BY_SUBPATCH.get(sub, ()):
            assert sym in added_lines, f"{sub}.patch missing live Rocq symbol: {sym}"

    # Zero vendored extracted OCaml files under dropin-integration/eva_tail_v10_patch
    vendored = list(EVA_V10.rglob("*_rocq.ml*"))
    assert not vendored, f"unexpected vendored extracted files: {vendored}"

    # All reproducer, control, probe, and smoke files exist
    for rel in EXPECTED_REPRO_FILES:
        assert (EVA_V10 / "reproducers" / rel).is_file(), f"missing reproducer file: {rel}"


@pytest.mark.unit
def test_eva_tail_v10_extracted_cores_and_shim_hygiene() -> None:
    cores = (
        ("builtins-float-verified/rocq/extracted/builtins_float_core_rocq", False),
        ("cvalue-verified/rocq/extracted/cvalue_core_rocq", False),
        ("inout-sign-verified/rocq/extracted/inout_sign_core_rocq", True),
        ("bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq", True),
    )
    for stem_rel, forbid_float_shim in cores:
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
            if forbid_float_shim:
                assert "Float_shim" not in text, path

    z_ref = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    ref_hash = hashlib.sha256(z_ref.read_bytes()).hexdigest()
    for stage in ("inout-sign-verified", "bitwise-offsm-verified"):
        z_stage = REPO / stage / "rocq" / "zarith_shim.ml"
        assert hashlib.sha256(z_stage.read_bytes()).hexdigest() == ref_hash, stage


@pytest.mark.unit
def test_eva_tail_v10_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))

    assert rep["passed"] is True
    assert rep["layer"] == "eva_tail_v10_patch"
    assert rep["core_count"] == 50
    assert rep["composition"]["passed"] is True
    assert rep["composition"]["subpatch_count"] == len(EVA_V10_SUBPATCHES)

    nat = rep["native_replay"]
    pat = rep["patched_replay"]
    assert nat["total_cases"] == len(EXPECTED_CASE_IDS)
    assert nat["reproduced"] == len(EXPECTED_CASE_IDS)
    assert nat["controls_passed"] == len(EXPECTED_CASE_IDS)
    assert nat["cli_smoke_total"] == 1
    assert nat["cli_smoke_pass"] == 1
    assert nat["all_passed"] is True
    assert pat["total_cases"] == len(EXPECTED_CASE_IDS)
    assert pat["fixed"] == len(EXPECTED_CASE_IDS)
    assert pat["controls_passed"] == len(EXPECTED_CASE_IDS)
    assert pat["cli_smoke_total"] == 1
    assert pat["cli_smoke_pass"] == 1
    assert pat["crashes"] == 0
    assert pat["all_passed"] is True

    case_ids = sorted(str(c["id"]) for c in rep["cases"])
    assert case_ids == EXPECTED_CASE_IDS

    v9 = rep["eva_gap_v9_nonregression"]
    assert v9["total"] == 10
    assert v9["fixed"] == 10
    assert v9["controls_passed"] == 10
    assert v9["crashes"] == 0
    assert v9["glue_probe_24_of_24"] is True
    assert v9["all_passed"] is True

    ext = rep["eva_ext_nonregression"]
    assert ext["total"] == 67
    assert ext["fixed"] == 67
    assert ext["controls_passed"] == 67
    assert ext["crashes"] == 0
    assert ext["all_passed"] is True

    pt = rep["ptests"]
    assert pt["total"] > 0
    assert pt["unexpected"] == []
    assert pt["identical"] + len(pt["soundness_fixes"]) + len(pt["precision_diffs"]) == pt["total"]

    readme = (EVA_V10 / "README.md").read_text(encoding="utf-8")
    assert "50-core" in readme
    assert "12" in readme
    assert "67/67" in readme
    assert str(pt["total"]) in readme
    assert str(pt["identical"]) in readme


@pytest.mark.unit
def test_eva_tail_v10_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(EVA_V10 / f for f in EVA_V10_CORE_FILES),
        *(EVA_V10 / "patches" / f"{s}.patch" for s in EVA_V10_SUBPATCHES),
        *(EVA_V10 / "reproducers" / rel for rel in EXPECTED_REPRO_FILES),
        Path(__file__),
    ]
    if REPORT.is_file():
        paths.append(REPORT)
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [EVA_V10 / "README.md", EVA_V10 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
