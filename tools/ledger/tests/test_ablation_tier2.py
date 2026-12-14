"""Step 7 Tier 2 (tools/ledger/ablation_tier2.py): how an issue's credit and hunks are read, and that a
reverted hunk gives back the base's lines."""

from __future__ import annotations

import json
from pathlib import Path

import ablation_tier2 as t2
import pytest


@pytest.mark.unit
def test_a_file_cell_gives_files_and_the_functions_named_after_them() -> None:
    cell = "`plugins/wp/src/RefUsage.{ml,mli}` (`compute_usage`, `get_verified`), `Factory.ml` (`refusage_param`)"
    assert t2.parse_cell(cell) == [
        ("plugins/wp/src/RefUsage.ml", ["compute_usage", "get_verified"]),
        ("plugins/wp/src/RefUsage.mli", ["compute_usage", "get_verified"]),
        ("Factory.ml", ["refusage_param"]),
    ]
    printer = "`cil_printer.ml` (`ksa_should_print_coerce`, `Precedence.getParenthLevelLogic`, `TCast(true, ...)`)"
    assert t2.parse_cell(printer) == [("cil_printer.ml", ["ksa_should_print_coerce", "getParenthLevelLogic", "TCast"])]
    assert t2.parse_cell("`stdlib.h`, `string.h`") == [("stdlib.h", []), ("string.h", [])]


@pytest.mark.unit
def test_reverting_chosen_hunks_gives_back_only_their_lines() -> None:
    base = b"a\nb\nc\nx\n"
    final = b"a\nB\nc\nd\n"
    # git diff -U0: "@@ -2 +2 @@" (b -> B), "@@ -4 +4 @@" (x -> d)
    h1 = {"old": (2, 1), "new": (2, 1), "text": ""}
    h2 = {"old": (4, 1), "new": (4, 1), "text": ""}
    assert t2.revert(final, base, [h1]) == b"a\nb\nc\nd\n"
    assert t2.revert(final, base, [h2]) == b"a\nB\nc\nx\n"
    assert t2.revert(final, base, [h1, h2]) == base
    # an insertion ("@@ -1,0 +2 @@") and a deletion ("@@ -3 +2,0 @@")
    assert t2.revert(b"a\nI\nb\n", b"a\nb\n", [{"old": (1, 0), "new": (2, 1), "text": ""}]) == b"a\nb\n"
    assert t2.revert(b"a\nb\nd\n", b"a\nb\nc\nd\n", [{"old": (3, 1), "new": (2, 0), "text": ""}]) == b"a\nb\nc\nd\n"


@pytest.mark.unit
def test_a_hunk_is_claimed_by_whole_words_of_its_header_and_changed_lines() -> None:
    h = {
        "text": "and eval_predicate env pred =\n-    | Pfreeable (BuiltinLabel Here, t) ->\n+    | Pfreeable (lbl, t) ->"
    }
    assert t2.claims(h, ["Pfreeable"]) and t2.claims(h, [])
    assert not t2.claims({"text": "x\n+ Ksa.api_var_scanf_arg_dir s"}, ["scanf_arg_dir"])


@pytest.mark.unit
def test_an_issue_is_credited_by_the_entries_that_name_it(tmp_path: Path) -> None:
    for layer, data in {
        "a_patch": {"plugins/eva/tests/value/x.0": {"reason": "Core #127 fix"}},
        "b_patch": {"soundness_fixes": {"plugins/wp/tests/y.0": "Issues #127 and #288"}},
        "c_patch": {"classified_diffs": [{"log": "_build/default/tests/libc/result/z.0.res.log", "why": "#288"}]},
    }.items():
        (tmp_path / layer).mkdir()
        (tmp_path / layer / "ptests_classification.json").write_text(json.dumps(data), encoding="utf-8")
    assert t2.credits(tmp_path) == {
        127: {"plugins/eva/tests/value/x.0": ["a_patch"], "plugins/wp/tests/y.0": ["b_patch"]},
        288: {"plugins/wp/tests/y.0": ["b_patch"], "tests/libc/z.0": ["c_patch"]},
    }


@pytest.mark.unit
def test_the_container_script_is_lf_and_checks_every_tree() -> None:
    text = t2.SCRIPT.read_bytes()
    assert b"\r" not in text
    assert b"git write-tree" in text and b"tree-mismatch" in text and b"final-tree-mismatch" in text


@pytest.mark.unit
def test_the_record_when_present_names_its_rules() -> None:
    if not t2.RECORD.exists():
        pytest.skip("no Tier 2 record yet")
    record = json.loads(t2.RECORD.read_text(encoding="utf-8"))
    assert record["rules"] == t2.TIER2_RULES and record["threshold"] == t2.THRESHOLD
    assert all("status" in r for r in record["issues"])
