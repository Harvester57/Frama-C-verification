"""Tests of the specification scan (tools/specreview/scan.py)."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
import ledgerlib  # noqa: E402
import scan  # noqa: E402

pytestmark = pytest.mark.unit

SOURCE = """
Inductive av := Top | Bot | Odd | Even.
(* A comment with a branch | _ => True that is not code. *)
Definition gamma (a : av) (n : nat) : Prop :=
  match a with
  | Top => True
  | Bot => False
  | Odd => True
  | _ => True
  end.
Fixpoint all_ok (l : list nat) : Prop :=
  match l with
  | [] => True
  | x :: r => x > 0 /\\ all_ok r
  end.
Definition helper (o : option nat) : Prop :=
  match o with
  | None => True
  | Some n => n > 0
  end.
Definition pre (n : nat) : Prop := n > 0.
Definition op (a : av) : av := a.

Theorem op_sound : forall a n, pre n -> gamma (op a) n.
Proof. intros. destruct a; simpl; auto. Qed.

Example two : 1 + 1 = 2.
Proof. reflexivity. Qed.

Section S.
Variable f : nat -> nat.
Variable R : nat -> nat -> Prop.
Hypothesis f_mono : forall x y, x <= y -> f x <= f y.
Definition twice (x : nat) := f (f x).
Lemma same : forall x, twice x = twice x.
Proof. reflexivity. Qed.
Theorem main : forall x y, x <= y -> f x <= f y.
Proof. exact f_mono. Qed.
Lemma apart : forall x : nat, x = x + 0.
Proof. intros. lia. Qed.
End S.
"""
EXTRACT = """
Print Assumptions A.main.
Print Assumptions A.op_sound.
Print Assumptions A.same.
"""


@pytest.fixture
def stage(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    rocq = tmp_path / "s-verified" / "rocq"
    rocq.mkdir(parents=True)
    (rocq / "A.v").write_text(SOURCE, encoding="utf-8", newline="\n")
    (rocq / "Extract.v").write_text(EXTRACT, encoding="utf-8", newline="\n")

    def tracked(root: Path, *patterns: str) -> list[str]:
        found: set[str] = set()
        for pattern in patterns:
            head, _, tail = pattern.partition("/")
            found |= {p.relative_to(root).as_posix() for p in (root / head).rglob(tail)}
        return sorted(found)

    monkeypatch.setattr(ledgerlib, "tracked_files", tracked)
    monkeypatch.setattr(ledgerlib, "load_registry", lambda: [{"number": 1, "dir": "s-verified", "core": "S_core"}])
    return tmp_path


def hits(result: dict[str, Any], kind: str) -> list[dict[str, Any]]:
    return [h for h in result["hits"] if h["kind"] == kind]


def test_a_statement_is_split_at_the_arrows_outside_brackets() -> None:
    parts = scan.split_statement("(a : A) (H : P a) : forall x y, (x -> y) -> Q x <-> R y -> S (fun z => z -> z)")
    assert parts["binder_types"] == ["A", "P a"]
    assert parts["premises"] == ["x -> y", "Q x <-> R y"]
    assert parts["conclusion"] == "S (fun z => z -> z)"
    # An existential or a negation ends the split: what follows is inside its scope.
    assert (
        scan.split_statement(": forall n, n > 0 -> exists m, m < n -> False")["conclusion"]
        == "exists m, m < n -> False"
    )
    assert scan.split_statement(": P -> ~ Q -> R")["conclusion"] == "~ Q -> R"
    assert scan.split_statement(": match x with A => P -> Q | B => R end -> T")["premises"] == [
        "match x with A => P -> Q | B => R end"
    ]


@pytest.mark.parametrize(
    ("statement", "verdict"),
    [
        (": forall x, f x = f x", "same_text_on_both_sides"),
        (": forall x, (P x) <-> P x", "same_text_on_both_sides"),
        (": forall x, P x -> True", "conclusion_true"),
        (": forall x, P x -> Q -> P x", "conclusion_is_a_premise"),
        ("(H : P) : P", "conclusion_is_a_premise"),
        (": forall x, f x = g x", None),
        (": forall x, x <= x", None),
        (": forall a b, a = b -> b = a", None),
    ],
)
def test_tautologies_are_found_from_the_text(statement: str, verdict: str | None) -> None:
    assert scan.tautology(scan.split_statement(statement)) == verdict


@pytest.mark.parametrize(
    ("pattern", "expected"),
    [
        ("[]", "base"),
        ("[], []", "base"),
        ("O", "base"),
        ("_", "wildcard"),
        ("_, _", "wildcard"),
        ("MTop", "top"),
        ("VTop _", "top"),
        ("SUnknown, _", "top"),
        ("None", "absent"),
        ("None, None", "absent"),
        ("VInvalid", "constructor"),
        ("Stop", "top"),
        ("Some x, None", "constructor"),
    ],
)
def test_the_class_of_a_pattern(pattern: str, expected: str) -> None:
    # `Stop` shows the limit of a rule on names: a constructor ending in "top" is taken for a top element.
    assert scan.pattern_class(pattern) == expected


def test_a_stage_is_scanned_as_the_rules_say(stage: Path) -> None:
    result = scan.scan_stage(stage, "s-verified")
    assert result["statements"] == 5
    assert result["closed_statements"] == 1
    assert result["audited_statements_found"] == 3

    assert [(h["name"], h["why"], h["audited"]) for h in hits(result, "tautology")] == [
        ("same", "same_text_on_both_sides", True)
    ]

    # `gamma` is concluded by `op_sound`; its `Top` branch is a top element, `Bot => False` is no default.
    assert [(h["name"], h["pattern"], h["pattern_class"]) for h in hits(result, "default_true_branch")] == [
        ("gamma", "Odd", "constructor"),
        ("gamma", "_", "wildcard"),
    ]
    # `all_ok` and `helper` are concluded by no statement: their branches are counted, not flagged.
    assert result["default_true_branches"] == {
        "concluded:constructor": 1,
        "concluded:top": 1,
        "concluded:wildcard": 1,
        "not_concluded:absent": 1,
        "not_concluded:base": 1,
    }

    (section,) = result["sections_with_assumptions"]
    bound = {b["name"]: b for b in section["bound"]}
    assert section["section"] == "S" and section["statements"] == 3
    assert not bound["f"]["assumption_like"] and not bound["R"]["assumption_like"]
    assert bound["f_mono"]["assumption_like"]
    # `same` depends on `f` through the section's definition `twice`; `apart` depends on nothing.
    assert bound["f"]["statements_depending"] == 2
    assert bound["f_mono"]["audited_depending"] == ["main"]
    assert bound["f_mono"]["restated_by"] == ["main"]
    # `same` is stated after `f_mono` and does not name it: a proof could still use it, so it is listed.
    assert bound["f_mono"]["audited_stated_after"] == ["main", "same"]
    assert [(h["name"], h["audited_depending"]) for h in hits(result, "section_hypothesis")] == [("S.f_mono", ["main"])]

    assert [(a["name"], a["audited_statements_assuming"]) for a in result["assumed_never_concluded"]] == [("pre", 1)]


def test_a_decision_is_attached_and_a_decision_with_no_finding_is_refused(stage: Path) -> None:
    decisions = stage / scan.DECISIONS
    decisions.parent.mkdir(parents=True)
    entry = '[[decision]]\nstage = "s-verified"\nkind = "{kind}"\nfile = "rocq/A.v"\nname = "{name}"\n{extra}resolution = "{res}"\nreason = "read"\n\n'
    decisions.write_text(
        entry.format(kind="tautology", name="same", extra="", res="example")
        + entry.format(kind="default_true_branch", name="gamma", extra='pattern = "_"\n', res="limitation"),
        encoding="utf-8",
    )
    data = scan.build(stage)
    assert data["totals"]["hits"] == {"tautology": 1, "default_true_branch": 2, "section_hypothesis": 1}
    assert data["totals"]["decided"] == {"tautology": 1, "default_true_branch": 1, "section_hypothesis": 0}
    assert data["totals"]["undecided"] == {"tautology": 0, "default_true_branch": 1, "section_hypothesis": 1}
    assert data["totals"]["closed_statements"] == 1 and data["totals"]["assumed_never_concluded"] == 1

    decisions.write_text(entry.format(kind="tautology", name="gone", extra="", res="example"), encoding="utf-8")
    with pytest.raises(SystemExit, match="match no finding"):
        scan.build(stage)
    decisions.write_text(entry.format(kind="tautology", name="same", extra="", res="waived"), encoding="utf-8")
    with pytest.raises(SystemExit, match="bad kind/resolution"):
        scan.build(stage)


def test_the_committed_scan_is_current_and_counts_what_the_ledger_counts() -> None:
    data = scan.build()
    committed = ledgerlib.REPO_ROOT / scan.OUTPUT
    assert committed.exists(), "run `python tools/specreview/scan.py`"
    assert ledgerlib.read_text(committed) == ledgerlib.dump_json(data), "run `python tools/specreview/scan.py`"
    summary = json.loads(ledgerlib.read_text(ledgerlib.REPO_ROOT / "ledger" / "summary.json"))
    # Same files, same statement rule: the scan and the ledger census must agree stage by stage.
    stages = {s["dir"]: s for s in ledgerlib.load_registry()}
    assert set(data["stages"]) == set(stages)
    for directory, result in data["stages"].items():
        ledger_stage = json.loads(ledgerlib.read_text(ledgerlib.REPO_ROOT / "ledger" / "stages" / f"{directory}.json"))
        assert result["statements"] == ledger_stage["statements"]["total"], directory
        assert result["closed_statements"] == ledger_stage["statements"]["no_quantifier_or_binder"], directory
    assert data["totals"]["statements"] == sum(s["statements"] for s in data["stages"].values())
    assert summary["stages"] == data["totals"]["stages"] if "stages" in summary else True
    # Every finding carries the key a decision is matched on, and that key is unique.
    keys = [scan.hit_key(d, h) for d, s in data["stages"].items() for h in s["hits"]]
    assert len(keys) == len(set(keys))
