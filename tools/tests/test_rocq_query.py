"""Unit tests for tools/rocq_query.py (zero external dependencies, no Docker required)."""

from __future__ import annotations

import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import rocq_query  # noqa: E402


def test_check_tactic_safety_blocks_runaway_and_admit() -> None:
    assert "unguarded_repeat" in rocq_query.check_tactic_safety("repeat (simpl; auto).")
    assert "large_do_loop" in rocq_query.check_tactic_safety("do 500 intro.")
    assert "huge_numeric_apply" in rocq_query.check_tactic_safety("apply foo with 10000000.")
    assert "forbidden_admit_or_abort" in rocq_query.check_tactic_safety("admit.")
    assert "forbidden_admit_or_abort" in rocq_query.check_tactic_safety("Admitted.")
    assert "empty_tactic" in rocq_query.check_tactic_safety("   ")

    assert rocq_query.check_tactic_safety("admit.", allow_admit=True) == []
    assert rocq_query.check_tactic_safety("intros; lia.") == []
    assert rocq_query.check_tactic_safety("destruct (Z.eq_dec x 0); lia.") == []


def test_wrap_tactic_with_timeout() -> None:
    assert rocq_query.wrap_tactic_with_timeout("lia.", 5) == "timeout 5 (lia)."
    assert rocq_query.wrap_tactic_with_timeout("intros; congruence", 3) == "timeout 3 (intros; congruence)."
    assert rocq_query.wrap_tactic_with_timeout("lia.", 0) == "lia."


def test_discover_dune_loadpaths(tmp_path: Path) -> None:
    dom_a = tmp_path / "ival-verified"
    dom_a.mkdir()
    (dom_a / "dune").write_text("(rocq.theory\n (name IvalVerified)\n (theories Stdlib))\n", encoding="utf-8")
    built_a = tmp_path / "_build" / "default" / "ival-verified"
    built_a.mkdir(parents=True)

    dom_b = tmp_path / "fval-verified"
    dom_b.mkdir()
    (dom_b / "dune").write_text("(rocq.theory\n (name FvalVerified)\n (theories IvalVerified))\n", encoding="utf-8")

    loadpaths = dict(rocq_query.discover_dune_loadpaths(tmp_path))
    assert loadpaths["IvalVerified"] == built_a
    assert loadpaths["FvalVerified"] == dom_b


def test_split_vernac_sentences_handles_comments_strings_and_bullets() -> None:
    src = """(* Outer (* nested comment with dot. *) still comment. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Theorem t : forall x : Z, x = x /\\ True.
Proof.
  intro x. split.
  - reflexivity.
  - exact I.
Qed.
"""
    header = rocq_query.extract_header_sentences(src)
    assert [s.text for s in header] == [
        "From Stdlib Require Import ZArith Lia.",
        "Open Scope Z_scope.",
    ]

    upto = rocq_query.split_vernac_sentences(src, max_line=8)
    assert any(s.text.startswith("Theorem t :") for s in upto)
    assert [s.text for s in upto[-2:]] == ["-", "reflexivity."]
    assert all(s.end_line <= 8 for s in upto)


def test_parse_coqidetop_xml_feedback_goals_and_errors() -> None:
    fb_xml = (
        '<feedback object="state" route="0"><state_id val="2"/>'
        '<feedback_content val="message"><message><message_level val="notice"/>'
        '<option val="none"/><richpp><_><pp>Z.rem_quot:&nbsp;forall&nbsp;a&nbsp;b,&nbsp;Z.rem&nbsp;a&nbsp;b&nbsp;=&nbsp;a</pp></_></richpp>'
        "</message></feedback_content></feedback>"
        '<value val="good"><unit/></value>'
    )
    elems = rocq_query.parse_coqidetop_elements(fb_xml)
    msgs = rocq_query.parse_feedback_messages(elems)
    assert msgs == [("notice", "Z.rem_quot: forall a b, Z.rem a b = a")]

    goals_xml = (
        '<value val="good"><option val="some"><goals>'
        "<list><goal><string>42</string>"
        "<list><richpp><_><pp>x&nbsp;:&nbsp;Z</pp></_></richpp>"
        "<richpp><_><pp>Hx&nbsp;:&nbsp;0&nbsp;&lt;=&nbsp;x</pp></_></richpp></list>"
        "<richpp><_><pp>x&nbsp;+&nbsp;0&nbsp;=&nbsp;x</pp></_></richpp>"
        '<option val="none"/>'
        "</goal></list><list/><list/><list/>"
        "</goals></option></value>"
    )
    val = rocq_query.parse_coqidetop_elements(goals_xml)[0]
    goals = rocq_query.parse_goals_value(val)
    assert len(goals) == 1
    assert goals[0].goal_id == "42"
    assert goals[0].hypotheses == ("x : Z", "Hx : 0 <= x")
    assert goals[0].conclusion == "x + 0 = x"
    rendered = rocq_query.format_goals(goals)
    assert "1 focused goal(s):" in rendered
    assert "Hx : 0 <= x" in rendered

    fail_xml = (
        '<value val="fail"><state_id val="2"/><option val="none"/>'
        "<richpp><_><pp>Unable&nbsp;to&nbsp;unify&nbsp;&quot;Z&quot;&nbsp;with&nbsp;&quot;nat&quot;.</pp></_></richpp>"
        "</value>"
    )
    fail_val = rocq_query.parse_coqidetop_elements(fail_xml)[0]
    assert 'Unable to unify "Z" with "nat".' in rocq_query.parse_value_error(fail_val)


def test_reduce_query_output_filters_ranks_and_caps() -> None:
    entries = [
        "Corelib.Init.Logic.eq_refl: forall A x, x = x",
        "Stdlib.Init.Datatypes.pair: A -> B -> A * B",
        "Z.add_comm: forall n m : Z, n + m = m + n",
        "Z.rem_bound_pos: forall a b : Z, 0 <= a -> 0 < b -> 0 <= Z.rem a b < b",
        "Z.quot_rem': forall a b : Z, a = b * (a ÷ b) + Z.rem a b",
    ] + [f"Z.extra_lemma_{i}: forall x : Z, x = x" for i in range(20)]

    reduced = rocq_query.reduce_query_output(
        entries,
        query_text="Search Z.rem.",
        goal_context="0 <= Z.rem a b < b",
        max_chars=320,
        max_entries=5,
    )
    assert "Corelib." not in reduced.text
    assert "Stdlib.Init." not in reduced.text
    # Highest relevance match to goal_context should rank first
    assert reduced.text.splitlines()[0].startswith("Z.rem_bound_pos:")
    assert reduced.truncated is True
    assert reduced.kept_entries <= 5
    assert "omitted" in reduced.text
