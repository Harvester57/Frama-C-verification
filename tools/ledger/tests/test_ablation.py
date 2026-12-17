"""Step 7 Tier 1 (tools/ledger/ablation.py): how a result log is keyed, how a classification file is read,
and that the steps follow the drop-in layers."""

from __future__ import annotations

import json
import re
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
def test_a_generated_output_is_keyed_by_its_file_and_points_to_its_case() -> None:
    member = "_build/default/plugins/e-acsl/tests/arith/result/gen_comparison.0.c"
    assert not ablation.is_log(member) and ablation.is_log("_build/default/tests/x/result/a.0.res.log")
    key = ablation.generated_key(member)[0]
    assert key == "plugins/e-acsl/tests/arith/gen_comparison.0.c"
    assert ablation.case_of_generated(key) == "plugins/e-acsl/tests/arith/comparison.0"
    assert ablation.generated_key("_build/default/tests/syntax/result_ci/out.1.dot")[0] == "tests/syntax/ci/out.1.dot"
    assert ablation.case_of_generated("plugins/report/tests/report/csv.csv") == "plugins/report/tests/report/csv.csv"


@pytest.mark.unit
def test_ptests_report_names_logs_generated_outputs_cram_tests_and_failed_commands() -> None:
    text = "\n".join(
        [
            "# Running tests...",
            'File "tests/misc/machdep.t/run.t", line 1, characters 0-0:',
            "-  int main(void)",
            "+  [kernel] Frama-C aborted: invalid user input.",
            'File "tests/misc/oracle/help-messages.23.res.oracle", line 1, characters 0-0:',
            "-x",
            'File "plugins/e-acsl/tests/arith/oracle/gen_comparison.0.c", line 3, characters 0-0:',
            'File "tests/syntax/oracle_ci/a.1.err.oracle", line 1, characters 0-0:',
            '% dune build @"tests/pretty_printing/result/annotations.0.exec.wtests": return code (1) differs',
            'File "tests/misc/pragma-pack-gcc.t", line 1, characters 0-0:',
        ]
    )
    r = ablation.ptests_report(text)
    assert r["logs"] == {"tests/misc/help-messages.23", "tests/syntax/ci/a.1"}
    assert r["generated"] == {"plugins/e-acsl/tests/arith/gen_comparison.0.c"}
    assert set(r["cram"]) == {"tests/misc/machdep.t", "tests/misc/pragma-pack-gcc.t"}
    assert r["return_codes"] == {"tests/pretty_printing/annotations.0"} and not r["other"]
    # A cram test's output is the text printed for it, up to the next report line.
    changed = ablation.ptests_report(text.replace("invalid user input", "other"))
    assert changed["cram"]["tests/misc/machdep.t"] != r["cram"]["tests/misc/machdep.t"]
    assert changed["cram"]["tests/misc/pragma-pack-gcc.t"] == r["cram"]["tests/misc/pragma-pack-gcc.t"]


@pytest.mark.unit
def test_only_files_of_the_base_oracle_directories_are_generated_outputs() -> None:
    oracles = ablation.oracle_paths(["src/plugins/x/tests/t/oracle/gen_a.0.c", "tests/m/oracle_ci/b.csv", "README"])
    assert "plugins/x/tests/t/oracle/gen_a.0.c" in oracles and "tests/m/oracle_ci/b.csv" in oracles
    assert "README" not in oracles and "tests/m/oracle/dune" not in oracles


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
        if "reproducers" not in p.parts
        and p.name not in ("verified-taint-overlay.patch", "verified_taint_overlay_v14.patch")
    }
    assert set(names[:-1]) == with_patches and len(names[:-1]) == 19
    assert names[-1] == "eva_domains"


@pytest.mark.unit
def test_the_container_script_is_lf_and_checks_every_tree() -> None:
    text = ablation.SCRIPT.read_bytes()
    assert b"\r" not in text
    assert b"git write-tree" in text and b"tree-mismatch" in text and b"--network" not in text


@pytest.mark.unit
@pytest.mark.parametrize("script", ["ablation_tier1.sh", "ablation_tier2.sh"])
def test_every_archive_is_unpacked_with_the_time_of_unpacking_and_the_plugins_are_listed(script: str) -> None:
    # git archive stamps every member with the second it was written: unpacked with that time, a
    # directory a step adds can keep its parent's time, and dune then does not see it.
    text = (ablation.SCRIPT.parent / script).read_text(encoding="utf-8")
    unpacks = re.findall(r"\btar x\w*", text)
    assert unpacks and all("m" in u[len("tar x") :] for u in unpacks)
    assert "_build/install/default/lib/frama-c/plugins" in text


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
    assert record["steps"][0]["step"] == 0 and 18 <= len(record["steps"]) <= len(ablation.LAYERS) + 1
    assert set(record["excluded_suites"]) == set(ablation.EXCLUDED_SUITES)
    # The run's own gates: no case lost or added, no plug-in lost, nothing ptests reports left out.
    assert record["case_set_changes"] == {}
    assert all(not s.get("plugins_lost") for s in record["steps"])
    assert all(not s.get("reported_not_computed") for s in record["steps"])
