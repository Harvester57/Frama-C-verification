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
import testing  # noqa: E402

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
Definition run (a : av) (n : nat) : nat := n.
Definition run_ok (a : av) : Prop := forall n, run a n = n.
Definition good (a : av) : Prop := a = Top.

Theorem op_sound : forall a n, pre n -> gamma (op a) n.
Proof. intros. destruct a; simpl; auto. Qed.

Theorem both : forall a n, (run_ok a -> run a n = n) /\\ (good a -> gamma a n).
Proof. intros. split; intros H; [apply H | rewrite H; exact I]. Qed.

Example two : 1 + 1 = 2.
Proof. reflexivity. Qed.

Section S.
Variable f : nat -> nat.
Variable R : nat -> nat -> Prop.
Variable ok : pre 1.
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
Print Assumptions A.both.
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


def clause(premises: list[str], conclusion: str) -> dict[str, Any]:
    return {"premises": premises, "conclusion": conclusion}


def test_a_statement_is_read_as_clauses() -> None:
    parts = scan.clauses_of("(a : A) (H : P a) : forall x y, (x -> y) -> Q x <-> R y -> S (fun z => z -> z)")
    assert parts["binder_types"] == ["A", "P a"]
    assert parts["clauses"] == [clause(["x -> y", "Q x <-> R y"], "S (fun z => z -> z)")]
    # An `exists` is read through; a negation ends the reading: what follows is inside its scope.
    assert scan.clauses_of(": forall n, n > 0 -> exists m, m < n -> Q m")["clauses"] == [
        clause(["n > 0", "m < n"], "Q m")
    ]
    assert scan.clauses_of(": P -> ~ Q -> R")["clauses"] == [clause(["P"], "~ Q -> R")]
    assert scan.clauses_of(": match x with A => P -> Q | B => R end -> T")["clauses"] == [
        clause(["match x with A => P -> Q | B => R end"], "T")
    ]


def test_a_conjunction_gives_one_clause_per_conjunct() -> None:
    # The shape of `constant_propagation_sound`: each conjunct has its own premise.
    parts = scan.clauses_of(": forall a n, W a -> (A a -> B a n) /\\ (forall m, C m -> D a m /\\ E m)")
    assert parts["clauses"] == [
        clause(["W a", "A a"], "B a n"),
        clause(["W a", "C m"], "D a m"),
        clause(["W a", "C m"], "E m"),
    ]
    # A `let ... in` before the conclusion is read through: the clause is about what follows it.
    assert scan.clauses_of(": forall g, wf g -> let p := prune g in wf p /\\ size p <= size g")["clauses"] == [
        clause(["wf g"], "wf p"),
        clause(["wf g"], "size p <= size g"),
    ]
    # A premise that is a plain conjunction counts as its conjuncts; one under a quantifier or an arrow does not.
    assert scan.premise_atoms(clause(["P x /\\ Q x", "forall y, R y /\\ S y", "(T -> U) /\\ V"], "Z")) == [
        "P x",
        "Q x",
        "forall y, R y /\\ S y",
        "T -> U",
        "V",
    ]
    # Only an applied name is a predicate premise: an implication or a quantified premise is not.
    assert [scan.predicate_head(atom) for atom in ("P x", "T -> U", "forall y, R y", "x = y", "~ P x")] == [
        "P",
        None,
        None,
        None,
        None,
    ]


@pytest.mark.parametrize(
    ("conclusion", "heads"),
    [
        ("gamma (op a) n", {"gamma"}),
        ("run a n = n", {"run", "n"}),
        ("f x <= g y", {"f", "g"}),
        ("P x <-> Q x", {"P", "Q"}),
        ("P x \\/ Q x", {"P", "Q"}),
        ("~ P x", set()),
    ],
)
def test_the_names_a_conclusion_is_about(conclusion: str, heads: set[str]) -> None:
    assert scan.conclusion_heads(conclusion) == heads


@pytest.mark.parametrize(
    ("statement", "why", "whole"),
    [
        (": forall x, f x = f x", ["same_text_on_both_sides"], True),
        (": forall x, (P x) <-> P x", ["same_text_on_both_sides"], True),
        (": forall x, P x -> True", ["conclusion_true"], True),
        (": forall x, P x -> Q -> P x", ["conclusion_is_a_premise"], True),
        (": forall x, P x /\\ Q x -> Q x", ["conclusion_is_a_premise"], True),
        ("(H : P) : P", ["conclusion_is_a_premise"], True),
        # One clause of two holds whatever the definitions are: listed, and not a finding.
        (": forall x, P x -> P x /\\ Q x", ["conclusion_is_a_premise"], False),
        (": forall x, (A x -> f x = f x) /\\ (B x -> True)", ["conclusion_true", "same_text_on_both_sides"], True),
        (": forall x, f x = g x", None, None),
        (": forall x, x <= x", None, None),
        (": forall a b, a = b -> b = a", None, None),
        # The conjunct of a quantified premise says nothing by itself.
        (": forall x, (forall y, P y /\\ Q x) -> Q x", None, None),
    ],
)
def test_tautologies_are_found_from_the_text(statement: str, why: list[str] | None, whole: bool | None) -> None:
    verdict = scan.tautology(scan.clauses_of(statement))
    if why is None:
        assert verdict is None
    else:
        assert verdict is not None and (verdict["why"], verdict["whole"]) == (why, whole)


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
    assert result["statements"] == 6
    assert result["closed_statements"] == 1
    assert result["audited_statements_found"] == 4

    assert [(h["name"], h["why"], h["audited"]) for h in hits(result, "tautology")] == [
        ("same", ["same_text_on_both_sides"], True)
    ]
    assert result["tautological_clauses"] == []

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
    # Each branch that needs no decision is listed with what cleared it.
    assert [(b["name"], b["pattern"], b["cleared_as"]) for b in result["default_true_branches_cleared_by_rule"]] == [
        ("gamma", "Top", "top"),
        ("all_ok", "[]", "not_concluded"),
        ("helper", "None", "not_concluded"),
    ]

    (section,) = result["sections_with_assumptions"]
    bound = {b["name"]: b for b in section["bound"]}
    assert section["section"] == "S" and section["statements"] == 3
    assert not bound["f"]["assumption_like"] and not bound["R"]["assumption_like"]
    assert bound["f_mono"]["assumption_like"]
    # `ok` is a `Variable`, and its type applies a proposition of the stage: it is an assumption.
    assert bound["ok"]["assumption_like"]
    assert result["section_commands"] == {"Hypothesis": 1, "Variable": 3}
    # `same` depends on `f` through the section's definition `twice`; `apart` depends on nothing.
    assert bound["f"]["statements_depending"] == 2
    assert bound["f_mono"]["audited_depending"] == ["main"]
    assert bound["f_mono"]["restated_by"] == ["main"]
    # `same` is stated after `f_mono` and does not name it: a proof could still use it, so it is listed.
    assert bound["f_mono"]["audited_stated_after"] == ["main", "same"]
    assert [(h["name"], h["audited_depending"]) for h in hits(result, "section_hypothesis")] == [
        ("S.ok", []),
        ("S.f_mono", ["main"]),
    ]

    # `run_ok` and `good` are premises inside the conjuncts of `both`. No statement establishes them, and
    # `run_ok` is about `run`, the function its conjunct concludes on.
    assert [(a["name"], a["about_the_conclusion"]) for a in result["assumed_never_concluded"]] == [
        ("good", False),
        ("pre", False),
        ("run_ok", True),
    ]
    assert [(h["name"], h["shares"], h["first"]) for h in hits(result, "premise_about_the_conclusion")] == [
        ("run_ok", ["run"], ["A.both"])
    ]


def test_a_decision_is_attached_and_a_decision_with_no_finding_is_refused(stage: Path) -> None:
    decisions = stage / scan.DECISIONS
    decisions.parent.mkdir(parents=True)
    entry = '[[decision]]\nstage = "s-verified"\nkind = "{kind}"\nfile = "rocq/A.v"\nname = "{name}"\n{extra}resolution = "{res}"\nread = "{read}"\nreason = "read"\n\n'
    decisions.write_text(
        entry.format(kind="tautology", name="same", extra="", res="example", read="definition")
        + entry.format(
            kind="default_true_branch",
            name="gamma",
            extra='pattern = "_"\n',
            res="limitation",
            read="definition_use_from_review",
        ),
        encoding="utf-8",
    )
    data = scan.build(stage)

    def counts(tautology: int, branch: int, section: int, premise: int) -> dict[str, int]:
        return {
            "tautology": tautology,
            "default_true_branch": branch,
            "section_hypothesis": section,
            "premise_about_the_conclusion": premise,
        }

    assert data["totals"]["hits"] == counts(1, 2, 2, 1)
    assert data["totals"]["decided"] == counts(1, 1, 0, 0)
    assert data["totals"]["undecided"] == counts(0, 1, 2, 1)
    assert data["totals"]["closed_statements"] == 1 and data["totals"]["assumed_never_concluded"] == 3
    assert data["totals"]["decisions_by_resolution"] == {
        "example": 1,
        "limitation": 1,
        "no_issue": 0,
        "fix_pending": 0,
    }
    assert data["totals"]["decisions_by_what_was_read"] == {
        "definition": 1,
        "definition_and_use": 0,
        "definition_use_from_review": 1,
    }

    gone = entry.format(kind="tautology", name="gone", extra="", res="example", read="definition")
    decisions.write_text(gone, encoding="utf-8")
    with pytest.raises(SystemExit, match="match no finding"):
        scan.build(stage)
    # A resolution outside the three, or a decision that does not say what was read, is refused.
    for res, read in (("waived", "definition"), ("example", "nothing")):
        bad = entry.format(kind="tautology", name="same", extra="", res=res, read=read)
        decisions.write_text(bad, encoding="utf-8")
        with pytest.raises(SystemExit, match="bad kind/resolution/read"):
            scan.build(stage)


def test_a_pending_fix_names_a_source_fix_about_its_statement(stage: Path) -> None:
    decisions = stage / scan.DECISIONS
    decisions.parent.mkdir(parents=True)
    pending = (
        '[[decision]]\nstage = "s-verified"\nkind = "tautology"\nfile = "rocq/A.v"\nname = "same"\n'
        'resolution = "fix_pending"\nread = "definition"\nreason = "read"\n{followup}\n'
    )
    fix = (
        '[[source_fix]]\nid = "{id}"\nstage = "s-verified"\nfile = "rocq/A.v"\nstatement = "{name}"\n'
        'what = "w"\nchange = "c"\ncloses_when = "x"\n'
    )
    followups = stage / scan.FOLLOWUPS
    followups.write_text(fix.format(id="drop-same", name="same"), encoding="utf-8")
    decisions.write_text(pending.format(followup='followup = "drop-same"'), encoding="utf-8")
    data = scan.build(stage)
    assert data["totals"]["undecided"]["tautology"] == 0
    assert data["totals"]["decisions_by_resolution"]["fix_pending"] == 1
    # A pending fix with no follow-up, one that names no entry, or one about another statement is refused.
    decisions.write_text(pending.format(followup=""), encoding="utf-8")
    with pytest.raises(SystemExit, match="names its `followup`"):
        scan.build(stage)
    decisions.write_text(pending.format(followup='followup = "other"'), encoding="utf-8")
    with pytest.raises(SystemExit, match="no `\\[\\[source_fix\\]\\]`"):
        scan.build(stage)
    followups.write_text(fix.format(id="drop-same", name="twice"), encoding="utf-8")
    decisions.write_text(pending.format(followup='followup = "drop-same"'), encoding="utf-8")
    with pytest.raises(SystemExit, match="no `\\[\\[source_fix\\]\\]`"):
        scan.build(stage)


def test_the_committed_scan_is_current_and_counts_what_the_ledger_counts() -> None:
    # The scan reads every stage, and the ledger's summary is refreshed on main: as for the generated
    # blocks (tools/ledger/testing.py), a feature branch that changes a stage cannot satisfy this.
    if not testing.enforced_here():
        pytest.skip("the scan is refreshed and checked on main and align/* branches")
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
    assert summary["stages"] == data["totals"]["stages"] == len(stages)
    # Every finding carries the key a decision is matched on, and that key is unique.
    keys = [scan.hit_key(d, h) for d, s in data["stages"].items() for h in s["hits"]]
    assert len(keys) == len(set(keys))
