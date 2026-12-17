"""Host QA tests for Drop-In Layer 19 (s2_eva_domains_v14_patch):
S2 Eva domains Class B -> Class A1/A2 refactoring across 2 pairwise-disjoint
fork sub-patches covering 3 fork files, 1 additive verified_taint adapter
overlay, and 8 Eva domain adapters on top of the 18-layer stack.
"""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
LAYER19 = DROPIN / "s2_eva_domains_v14_patch"
REPORT_PATH = LAYER19 / "s2_eva_domains_v14_report.json"
CLASSIFICATION_PATH = LAYER19 / "ptests_classification.json"

CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_s2_eva_domains_v14_patch.sh",
    "s2_eva_domains_v14_report.py",
    "ptests_classification.json",
    "run_s2_eva_domains_v14_dropin.sh",
)

EXPECTED_SUBPATCHES: dict[str, set[str]] = {
    "offsm_inout_v14": {
        "plugins/eva/src/domains/inout_domain.ml",
        "plugins/eva/src/values/offsm_value.ml",
    },
    "taint_hooks_v14": {
        "plugins/eva/src/utils/engine_taint_hooks.ml",
    },
}

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")
FLAGGED_WORDING_RE = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)\)")


def _load_report_module() -> Any:
    mod_path = LAYER19 / "s2_eva_domains_v14_report.py"
    spec = importlib.util.spec_from_file_location("s2_eva_domains_v14_report", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["s2_eva_domains_v14_report"] = mod
    spec.loader.exec_module(mod)
    return mod


def _patch_targets(patch_path: Path) -> set[str]:
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return targets


@pytest.mark.unit
def test_s2_eva_domains_v14_layout_and_scripts() -> None:
    for fname in CORE_FILES:
        assert (LAYER19 / fname).is_file(), f"missing core file: {fname}"

    apply_sh = (LAYER19 / "apply_s2_eva_domains_v14_patch.sh").read_text(encoding="utf-8")
    assert "--only" in apply_sh
    assert "git -C" in apply_sh and "apply --check" in apply_sh
    for sub in EXPECTED_SUBPATCHES:
        assert sub in apply_sh, f"apply_s2_eva_domains_v14_patch.sh missing {sub}"

    run_sh = (LAYER19 / "run_s2_eva_domains_v14_dropin.sh").read_text(encoding="utf-8")
    assert "--network=none" in run_sh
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
        "apply_kernel_v11_patch.sh",
        "apply_wp_rte_ks_v12_patch.sh",
        "apply_s1_abstract_interp_v13_patch.sh",
        "apply_s2_eva_domains_v14_patch.sh",
    ):
        assert required_layer in run_sh, f"run_s2_eva_domains_v14_dropin.sh missing {required_layer}"


@pytest.mark.unit
def test_s2_eva_domains_v14_taint_hooks_subpatch() -> None:
    mod = _load_report_module()
    targets, banned, errors = mod.check_subpatch(LAYER19, "taint_hooks_v14")
    assert errors == [], f"taint_hooks_v14 errors: {errors}"
    assert banned == [], f"taint_hooks_v14 banned hits: {banned}"
    assert targets == ["plugins/eva/src/utils/engine_taint_hooks.ml"]

    text = (LAYER19 / "patches" / "taint_hooks_v14.patch").read_text(encoding="utf-8")
    assert "+let filter_bases_by_ids kept_ids bases =" in text
    assert "+  filter_bases_by_ids" in text
    assert "+    (Core.api_memexec_extend_bases (ids c_bases) (ids written))" in text


@pytest.mark.unit
def test_s2_eva_domains_v14_verified_taint_overlay(tmp_path: Path) -> None:
    mod = _load_report_module()
    targets, banned, errors = mod.check_overlay(LAYER19)
    assert errors == [], f"verified_taint_overlay_v14 errors: {errors}"
    assert banned == [], f"verified_taint_overlay_v14 banned hits: {banned}"
    assert targets == ["verified_taint.ml"]

    overlay_v14 = LAYER19 / "patches" / "verified_taint_overlay_v14.patch"
    text = overlay_v14.read_text(encoding="utf-8")
    assert "+let all_assumes_ints s =" in text
    assert "+let () = Eva__Engine_taint_hooks.register_assume_probe Domain.key all_assumes_ints" in text
    assert "+      acsl_taint_direct ns (over over_mz) state" in text

    # Verify read-only Layer 2 overlay followed by Layer 19 overlay applies cleanly.
    taint_src = DROPIN / "eva_plugins" / "verified_taint" / "verified_taint.ml"
    layer2_overlay = DROPIN / "engine_patch" / "verified-taint-overlay.patch"
    tmp_taint = tmp_path / "verified_taint.ml"
    tmp_taint.write_bytes(taint_src.read_bytes().replace(b"\r\n", b"\n"))

    subprocess.run(["git", "apply", "--check", str(layer2_overlay)], cwd=tmp_path, check=True)
    subprocess.run(["git", "apply", str(layer2_overlay)], cwd=tmp_path, check=True)
    subprocess.run(["git", "apply", "--check", str(overlay_v14)], cwd=tmp_path, check=True)
    subprocess.run(["git", "apply", str(overlay_v14)], cwd=tmp_path, check=True)

    result = tmp_taint.read_text(encoding="utf-8")
    assert "let all_assumes_ints s =" in result
    assert "acsl_taint_direct ns (over over_mz) state" in result


@pytest.mark.unit
def test_s2_eva_domains_v14_subpatches_disjoint_and_clean() -> None:
    seen: dict[str, str] = {}
    for sub, expected in EXPECTED_SUBPATCHES.items():
        p = LAYER19 / "patches" / f"{sub}.patch"
        assert p.is_file(), f"missing patch: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {p.name}"
        targets = _patch_targets(p)
        assert targets == expected, f"{p.name}: {targets} != {expected}"
        for t in targets:
            assert t not in seen, f"overlap on {t} between {seen[t]} and {sub}"
            seen[t] = sub
    assert len(seen) == 3


@pytest.mark.unit
def test_s2_eva_domains_v14_composition_audit() -> None:
    mod = _load_report_module()
    res = mod.check_composition(REPO)
    assert res["passed"] is True, f"composition failed: {res['errors']}"
    assert res["subpatch_count"] == 2
    assert res["target_file_count"] == 3
    assert res["overlay_passed"] is True
    assert res["adapter_count"] == 8
    assert res["vendored_files"] == []
    assert res["banned_added_hits"] == []
    assert len(res["core_hygiene"]) == 9


@pytest.mark.unit
def test_s2_eva_domains_v14_report_builder_and_hygiene() -> None:
    mod = _load_report_module()
    payload = mod.build_report(REPO)
    assert payload["layer"] == 19
    assert payload["name"] == "s2_eva_domains_v14_patch"
    assert payload["target_file_count"] == 3
    assert payload["stages"] == [
        "octagons-verified",
        "bitwise-offsm-verified",
        "inout-sign-verified",
        "gauges-verified",
        "gauges-term-verified",
        "equality-verified",
        "symbolic-locs-verified",
        "taint-verified",
        "multidim-glue-verified",
    ]
    assert payload["adapter_overlay"] == {
        "name": "verified_taint_overlay_v14",
        "targets": ["verified_taint.ml"],
    }

    if REPORT_PATH.is_file():
        report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        assert report["layer"] == 19
        assert report["name"] == "s2_eva_domains_v14_patch"
        assert report["status"] == "PASS"
        assert report["target_file_count"] == 3
        assert report["fork_assessment"]["ptests_unexpected_diffs"] == 0
        assert report["liveness_results"]["wiring_audit_fixtures_passed"] is True
        assert report["liveness_results"]["blocking_flags_on_promoted_ops"] == 0
        assert report["liveness_results"]["ratchet_regressions"] == 0

    cls = json.loads(CLASSIFICATION_PATH.read_text(encoding="utf-8"))
    assert isinstance(cls, dict)
    assert cls["layer"] == "s2_eva_domains_v14_patch"
    assert cls["tier1"]["stack_ends_at"] == "kernel_v11_patch"
    assert cls["tier1"]["step"] is None

    tcb = (LAYER19 / "TCB_AUDIT.md").read_text(encoding="utf-8")
    assert "Bw.ov_map2" in tcb and "Bw.om_size" in tcb
    assert "V_Or_Uninitialized.t" in tcb

    for p in LAYER19.rglob("*"):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending in {p}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {p}"
        if p.suffix == ".md":
            assert not FLAGGED_WORDING_RE.search(text), f"flagged wording in {p.name}"
            for target in MD_LINK_RE.findall(text):
                if re.match(r"^[a-z]+://", target) or target.startswith("#"):
                    continue
                assert target.startswith("./") or target.startswith("../"), f"{p.name}: non-explicit link {target}"
