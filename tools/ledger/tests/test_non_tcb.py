"""Unit tests for the non-TCB unit-test API exclusion gate (`tools/ledger/non_tcb.py`)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import ledgerlib
import non_tcb
import pytest

REPO_ROOT = ledgerlib.REPO_ROOT


def _write_repo_fixture(
    root: Path,
    *,
    mli_text: str = "val api_unit_test : Zarith_shim.z -> bool\nval api_real_tcb : int -> int\n",
    catalog_text: str | None = None,
    stage_liveness_ops: dict[str, dict[str, Any]] | None = None,
    baseline_class_a: dict[str, dict[str, str]] | None = None,
    wiring_functions: list[dict[str, Any]] | None = None,
) -> Path:
    mli_rel = "demo-verified/rocq/extracted/demo_core_rocq.mli"
    mli_path = root / mli_rel
    mli_path.parent.mkdir(parents=True, exist_ok=True)
    mli_path.write_text(mli_text, encoding="utf-8")

    (root / "ledger" / "stages").mkdir(parents=True, exist_ok=True)
    if catalog_text is None:
        catalog_text = (
            "[[api]]\n"
            'stage = "demo-verified"\n'
            'module = "Demo_core_rocq"\n'
            'function = "api_unit_test"\n'
            f'mli = "{mli_rel}"\n'
            'signature = "Zarith_shim.z -> bool"\n'
            'reason = "Toy unit-test harness."\n'
        )
    (root / "ledger" / "non_tcb_apis.toml").write_text(catalog_text, encoding="utf-8")

    stage_ops = stage_liveness_ops or {
        "api_unit_test": {"class": "C", "reason": "not_called"},
        "api_real_tcb": {"class": "A1", "reason": "default"},
    }
    stage_payload = {
        "dir": "demo-verified",
        "operations": {"liveness": {"operations": stage_ops}},
    }
    (root / "ledger" / "stages" / "demo-verified.json").write_text(json.dumps(stage_payload), encoding="utf-8")

    baseline_payload = {
        "class_a_operations": baseline_class_a
        if baseline_class_a is not None
        else {"demo-verified": {"api_real_tcb": "A1"}},
    }
    (root / "ledger" / "ratchet_baseline.json").write_text(json.dumps(baseline_payload), encoding="utf-8")

    if wiring_functions is not None:
        wiring_payload = {"functions": wiring_functions}
        (root / "ledger" / "wiring_audit.json").write_text(json.dumps(wiring_payload), encoding="utf-8")
    return root


@pytest.mark.unit
def test_repository_non_tcb_catalog_passes_cleanly() -> None:
    """Every entry in the real ledger/non_tcb_apis.toml resolves in its .mli and is not Class A."""
    verdict = non_tcb.run_check(REPO_ROOT)
    assert verdict["passed"] is True, verdict["errors"]
    assert verdict["entries_checked"] >= 14
    names = {(e["module"], e["function"]) for e in verdict["entries"]}
    expected_required = {
        ("Eva_infra_core_rocq", "api_red_kglobal_is_red"),
        ("Eva_infra_core_rocq", "api_result_preserves_clobbered"),
        ("Eva_infra_core_rocq", "api_inconsistent_typedef_fn"),
        ("Eacsl_ext_core_rocq", "api_at_multivar_ok"),
        ("Eacsl_ext_core_rocq", "api_global_mark_ro"),
        ("Eacsl_ext_core_rocq", "api_call_init"),
        ("Eacsl_ext_core_rocq", "api_temporal_one_past_end"),
        ("Eacsl_ext_core_rocq", "api_temporal_uaf_reuse"),
        ("Eacsl_ext_core_rocq", "api_temporal_fp_call"),
        ("Eacsl_ext_core_rocq", "api_temporal_vla_init"),
        ("Eacsl_ext_core_rocq", "api_bt_safeloc_valid"),
        ("Eacsl_ext_core_rocq", "api_freeable_safeloc"),
        ("Eacsl_core_rocq", "api_temporal_reuse"),
        ("Eacsl_core_rocq", "api_shadow_access_ok"),
    }
    assert expected_required.issubset(names)
    assert non_tcb.main(["--check", "--repo-root", str(REPO_ROOT)]) == 0


@pytest.mark.unit
def test_parse_mli_vals_ignores_nested_comments_and_handles_multiline_signatures() -> None:
    mli = (
        "(* val commented_out : bool *)\n"
        "(* outer (* nested val also_commented : int -> int *) still comment *)\n"
        "val api_multi :\n"
        "  Zarith_shim.z ->\n"
        "  Zarith_shim.z -> bool\n"
        "val api_const : bool\n"
    )
    parsed = non_tcb.parse_mli_vals(mli)
    assert parsed == {
        "api_multi": "Zarith_shim.z -> Zarith_shim.z -> bool",
        "api_const": "bool",
    }


@pytest.mark.unit
def test_valid_fixture_passes(tmp_path: Path) -> None:
    _write_repo_fixture(tmp_path)
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is True
    assert verdict["entries_checked"] == 1
    assert verdict["errors"] == []


@pytest.mark.unit
def test_missing_mli_file_fails(tmp_path: Path) -> None:
    _write_repo_fixture(tmp_path)
    (tmp_path / "demo-verified" / "rocq" / "extracted" / "demo_core_rocq.mli").unlink()
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("missing .mli file" in err for err in verdict["symbol_errors"])


@pytest.mark.unit
def test_missing_or_commented_symbol_in_mli_fails(tmp_path: Path) -> None:
    _write_repo_fixture(
        tmp_path,
        mli_text="(* val api_unit_test : Zarith_shim.z -> bool *)\nval api_real_tcb : int -> int\n",
    )
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("val api_unit_test" in err and "not found" in err for err in verdict["symbol_errors"])
    assert non_tcb.main(["--check", "--repo-root", str(tmp_path)]) == 1


@pytest.mark.unit
def test_signature_mismatch_in_mli_fails(tmp_path: Path) -> None:
    _write_repo_fixture(
        tmp_path,
        mli_text="val api_unit_test : int -> bool\nval api_real_tcb : int -> int\n",
    )
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("signature mismatch" in err for err in verdict["symbol_errors"])


@pytest.mark.unit
def test_duplicate_and_missing_field_catalog_errors(tmp_path: Path) -> None:
    dup_catalog = (
        "[[api]]\n"
        'stage = "demo-verified"\n'
        'module = "Demo_core_rocq"\n'
        'function = "api_unit_test"\n'
        'mli = "demo-verified/rocq/extracted/demo_core_rocq.mli"\n'
        'signature = "Zarith_shim.z -> bool"\n'
        'reason = "First entry."\n'
        "\n"
        "[[api]]\n"
        'stage = "demo-verified"\n'
        'module = "Demo_core_rocq"\n'
        'function = "api_unit_test"\n'
        'mli = "demo-verified/rocq/extracted/demo_core_rocq.mli"\n'
        'signature = "Zarith_shim.z -> bool"\n'
        'reason = "Duplicate entry."\n'
        "\n"
        "[[api]]\n"
        'stage = "demo-verified"\n'
        'module = "Demo_core_rocq"\n'
        'function = "api_incomplete"\n'
    )
    _write_repo_fixture(tmp_path, catalog_text=dup_catalog)
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("duplicate catalog entry" in err for err in verdict["schema_errors"])
    assert any("missing non-empty field" in err for err in verdict["schema_errors"])


@pytest.mark.unit
@pytest.mark.parametrize("promoted_cls", ["A1", "A2"])
def test_rejects_class_a_promotion_in_stage_ledger(tmp_path: Path, promoted_cls: str) -> None:
    """Negative gate: promoting a cataloged non-TCB unit-test API to A1 or A2 must fail."""
    _write_repo_fixture(
        tmp_path,
        stage_liveness_ops={
            "api_unit_test": {"class": promoted_cls, "reason": "default"},
            "api_real_tcb": {"class": "A1", "reason": "default"},
        },
    )
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any(f"Class {promoted_cls}" in err and "api_unit_test" in err for err in verdict["liveness_violations"])
    assert non_tcb.main(["--check", "--repo-root", str(tmp_path)]) == 1


@pytest.mark.unit
def test_rejects_class_a_promotion_in_ratchet_baseline_and_explicit_liveness_json(tmp_path: Path) -> None:
    _write_repo_fixture(
        tmp_path,
        baseline_class_a={"demo-verified": {"api_unit_test": "A2", "api_real_tcb": "A1"}},
    )
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("ratchet_baseline.json" in err and "api_unit_test" in err for err in verdict["liveness_violations"])

    # Also test explicit --liveness-json in liveness.build() format (`by_stage`).
    liveness_path = tmp_path / "custom_liveness.json"
    liveness_path.write_text(
        json.dumps(
            {
                "by_stage": {
                    "demo-verified": {
                        "operations": {
                            "api_unit_test": {"class": "A1"},
                            "api_real_tcb": {"class": "A1"},
                        }
                    }
                }
            }
        ),
        encoding="utf-8",
    )
    custom_verdict = non_tcb.run_check(tmp_path, liveness_json=liveness_path)
    assert custom_verdict["passed"] is False
    assert any("api_unit_test" in err for err in custom_verdict["liveness_violations"])
    assert non_tcb.main(["--check", "--repo-root", str(tmp_path), "--liveness-json", str(liveness_path)]) == 1


@pytest.mark.unit
def test_non_class_a_statuses_are_permitted(tmp_path: Path) -> None:
    for cls in ("B", "C", "D", "unmeasured"):
        sub = tmp_path / cls
        _write_repo_fixture(
            sub,
            stage_liveness_ops={"api_unit_test": {"class": cls, "reason": "test"}},
        )
        verdict = non_tcb.run_check(sub)
        assert verdict["passed"] is True, f"class {cls} should be allowed: {verdict['errors']}"


@pytest.mark.unit
def test_rejects_live_wiring_call_site_and_allows_not_live(tmp_path: Path) -> None:
    live_wiring = [
        {
            "callee": "Frama_c_verified_cores.Demo_core_rocq.api_unit_test",
            "module": "Demo_core_rocq",
            "function": "api_unit_test",
            "call_sites": 1,
            "not_live_applications": 0,
            "every_site_flagged_not_live": False,
            "callers": [{"file": "src/patched.ml", "value": "sneaky_wrapper"}],
        }
    ]
    _write_repo_fixture(tmp_path, wiring_functions=live_wiring)
    verdict = non_tcb.run_check(tmp_path)
    assert verdict["passed"] is False
    assert any("live wiring call site" in err and "sneaky_wrapper" in err for err in verdict["wiring_violations"])

    not_live_wiring = [
        {
            "callee": "Frama_c_verified_cores.Demo_core_rocq.api_unit_test",
            "module": "Demo_core_rocq",
            "function": "api_unit_test",
            "call_sites": 1,
            "not_live_applications": 1,
            "every_site_flagged_not_live": True,
            "callers": [{"file": "src/probe.ml", "value": "probe"}],
        }
    ]
    sub = tmp_path / "not_live"
    _write_repo_fixture(sub, wiring_functions=not_live_wiring)
    clean_verdict = non_tcb.run_check(sub)
    assert clean_verdict["passed"] is True


@pytest.mark.unit
def test_cli_json_output_and_explicit_wiring_json(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _write_repo_fixture(tmp_path)
    wiring_path = tmp_path / "custom_wiring.json"
    wiring_path.write_text(json.dumps({"functions": []}), encoding="utf-8")
    rc = non_tcb.main(["--check", "--repo-root", str(tmp_path), "--wiring-json", str(wiring_path), "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["passed"] is True
    assert payload["entries_checked"] == 1
