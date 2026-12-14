"""Step 7 Tier 1 (tools/ledger/ablation.py): how a result log is keyed, how a classification file is read,
and that the steps follow the drop-in layers."""

from __future__ import annotations

import json
from pathlib import Path

import ablation
import pytest

ROOT = Path(__file__).resolve().parents[3]


@pytest.mark.unit
def test_a_result_log_is_keyed_by_suite_and_stem() -> None:
    assert (
        ablation.key_of("_build/default/plugins/eva/tests/value/result/offsetmap.0.res.log")[0]
        == "plugins/eva/tests/value/offsetmap.0"
    )
    assert ablation.key_of("_build/default/tests/syntax/result_ci/a.1.err.log")[0] == "tests/syntax/ci/a.1"


@pytest.mark.unit
def test_the_three_shapes_of_classification_file_are_read_as_written() -> None:
    flat = {"plugins/eva/tests/value/a.0": {"category": "soundness_fix"}}
    wp = {
        "description": "x",
        "soundness_fixes": {"plugins/wp/tests/wp_acsl/b.0": "r"},
        "precision_diffs": {"plugins/wp/tests/wp_acsl/c.1": "r"},
    }
    v11 = {
        "schema_version": 1,
        "classified_diffs": [
            {"log": "_build/default/plugins/eva/tests/float/result/nonlin.1.res.log", "category": "c"}
        ],
    }
    assert ablation.classification_keys(flat) == {"plugins/eva/tests/value/a.0"}
    assert ablation.classification_keys(wp) == {"plugins/wp/tests/wp_acsl/b.0", "plugins/wp/tests/wp_acsl/c.1"}
    assert ablation.classification_keys(v11) == {"plugins/eva/tests/float/nonlin.1"}


@pytest.mark.unit
def test_the_steps_are_the_patch_layers_of_dropin_integration_then_the_domains_plugin() -> None:
    names = [n for n, _ in ablation.LAYERS]
    with_patches = {
        p.parent.name if p.parent.name != "patches" else p.parent.parent.name
        for p in (ROOT / "dropin-integration").rglob("*.patch")
        if "reproducers" not in p.parts and p.name != "verified-taint-overlay.patch"
    }
    assert set(names[:-1]) == with_patches and len(names[:-1]) == 16
    assert names[-1] == "eva_domains"


@pytest.mark.unit
def test_the_container_script_is_lf_and_checks_every_tree() -> None:
    text = ablation.SCRIPT.read_bytes()
    assert b"\r" not in text
    assert b"git write-tree" in text and b"tree-mismatch" in text and b"--network" not in text


@pytest.mark.unit
def test_only_files_with_a_work_tree_mark_count_as_written_by_the_build() -> None:
    status = "M  src/staged.ml\nA  src/added.ml\n M share/gen.mlw\nMM src/both.ml\n?? share/new.mlw\n"
    assert ablation.written_by_the_build(status) == ["share/gen.mlw", "src/both.ml", "share/new.mlw"]


@pytest.mark.unit
def test_the_record_when_present_names_its_rules_and_inputs() -> None:
    if not ablation.RECORD.exists():
        pytest.skip("no Tier 1 record yet")
    record = json.loads(ablation.RECORD.read_text(encoding="utf-8"))
    assert record["rules"] == ablation.COMPARE_RULES
    assert record["image"]["id"].startswith("sha256:") and len(record["source_commit"]) in (40, 64)
    assert record["steps"][0]["step"] == 0 and len(record["steps"]) == len(ablation.LAYERS) + 1
    assert set(record["excluded_suites"]) == set(ablation.EXCLUDED_SUITES)
