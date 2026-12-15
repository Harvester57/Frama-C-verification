"""Tests of the specification mutation harness (tools/specreview/mutate.py): what needs no Docker."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any, cast

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
import gate  # noqa: E402
import ledgerlib  # noqa: E402
import mutate  # noqa: E402
import testing  # noqa: E402

pytestmark = pytest.mark.unit

SOURCE = """From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
(* Definition fake (x : Z) : Z := 0. is a comment *)
Definition clamp (lo hi : Z) (x : Z) : Z :=
  if Z.ltb x lo then lo else if Z.leb hi x then hi else x.
Definition pick (a : option Z) (b : Z) : option Z :=
  match a with
  | Some v => Some (Z.min v b)
  | None => Some b
  end.
Lemma clamp_low : forall lo hi x, lo <= hi -> lo <= clamp lo hi x.
Proof.
  intros. unfold clamp.
  destruct (Z.ltb x lo) eqn:E; [lia |].
  destruct (Z.leb hi x); lia.
Qed.
Example clamp_at_3 : clamp 0 5 3 = 3.
Proof. reflexivity. Qed.
"""
RULES: dict[str, Any] = {"top": {"Z": ["0"], "option Z": ["None"]}}


def parsed() -> tuple[str, dict[str, mutate.Definition]]:
    blank = mutate.blank_comments(SOURCE)
    return blank, {d.name: d for d in mutate.definitions_of(blank, "T.v")}


def bodies(name: str) -> dict[str, list[str]]:
    """Per operator, the bodies of the mutants of a definition."""
    blank, definitions = parsed()
    d = definitions[name]
    found: dict[str, list[str]] = {}
    for mutant in mutate.mutants_of(d, SOURCE, blank, RULES):
        mutated = mutate.apply(SOURCE, mutant)
        body = mutated[d.body[0] : d.body[1] + len(mutated) - len(SOURCE)]
        found.setdefault(mutant.operator, []).append(mutate.squeeze(body))
    return found


def test_comments_are_blanked_in_place() -> None:
    blank, definitions = parsed()
    assert len(blank) == len(SOURCE)
    assert [i for i, c in enumerate(blank) if c == "\n"] == [i for i, c in enumerate(SOURCE) if c == "\n"]
    assert "fake" not in blank
    assert list(definitions) == ["clamp", "pick"]


def test_a_definition_is_read_with_its_binders_and_result() -> None:
    _, definitions = parsed()
    clamp = definitions["clamp"]
    assert clamp.binders == (("lo", "Z"), ("hi", "Z"), ("x", "Z"))
    assert clamp.result == "Z"
    assert SOURCE[clamp.body[0] : clamp.body[1]].strip().startswith("if Z.ltb x lo")
    assert SOURCE[clamp.end] == "."
    assert definitions["pick"].result == "option Z"


def test_every_mutant_changes_its_definition_and_nothing_else() -> None:
    blank, definitions = parsed()
    seen = set()
    for d in definitions.values():
        for mutant in mutate.mutants_of(d, SOURCE, blank, RULES):
            mutated = mutate.apply(SOURCE, mutant)
            assert mutated != SOURCE
            assert mutated[: d.body[0]] == SOURCE[: d.body[0]]
            assert mutated.endswith(SOURCE[d.end :])
            assert mutant.id not in seen
            seen.add(mutant.id)
            assert mutant.line == SOURCE.count("\n", 0, mutant.start) + 1
    assert len(seen) > 10


def test_the_operators_write_what_their_names_say() -> None:
    clamp = bodies("clamp")
    assert clamp["top"] == ["0"]
    assert clamp["arg"] == ["lo", "x"]  # at most two, the first and the last
    assert "if Z.leb x lo then lo else if Z.leb hi x then hi else x" in clamp["cmp"]
    assert "if Z.ltb x lo then lo else if Z.ltb hi x then hi else x" in clamp["cmp"]
    assert sorted(clamp["guard"]) == sorted(
        [
            "(lo)",
            "(if Z.leb hi x then hi else x)",
            "if Z.ltb x lo then lo else (hi)",
            "if Z.ltb x lo then lo else (x)",
        ]
    )
    pick = bodies("pick")
    assert pick["top"] == ["None"]
    assert "match a with | Some v => Some (Z.min v b) | None => Some (Z.succ b) end" in pick["bound"]
    assert "match a with | Some v => Some (Z.pred (Z.min v b)) | None => Some b end" in pick["bound"]
    assert "match a with | Some v => Some (Z.max v b) | None => Some b end" in pick["cmp"]
    # The `Some v` of the pattern is not a bound.
    assert not any("Some (Z.succ v) =>" in body or "Some (Z.pred v) =>" in body for body in pick["bound"])


def test_conditionals_nest() -> None:
    text = "if a then if b then c else d else e"
    found = mutate._conditionals(mutate.tokens(text), len(text))
    branches = [(text[t[0] : t[1]].strip(), text[e[0] : e[1]].strip()) for _, _, t, e in found]
    assert branches == [("if b then c else d", "e"), ("c", "d")]


def test_sampling_keeps_the_ends() -> None:
    assert mutate.spread(list(range(10)), 3) == [0, 4, 9]
    assert mutate.spread([1, 2], 5) == [1, 2]
    assert mutate.spread([1, 2, 3], 0) == []


def test_a_witness_log_is_read() -> None:
    log = (
        "SPECREVIEW-DEFINED\n"
        "SPECREVIEW-BEGIN diff helper\n(Differs,\n sg_v 1 :: sg_v 2 :: nil)\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN diff add\n(Wider, sg_v a :: nil)\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN diff sub\n(Drops, sg_v a :: sg_v (-12) :: nil)\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN refute M.add_sound\n(Some\n   (sg_v a :: nil))\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN refute M.add_wf\nNone\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN refute M.bridge\nunsupported\nSPECREVIEW-END\n"
    )
    seen = mutate.read_witness(log, 0, "helper", {"add", "sub"})
    assert seen["valid"] is True
    assert seen["difference"]["verdict"] == "Drops"
    assert seen["difference"]["judged_on"] == "exported operations"
    assert seen["difference"]["witness"]["definition"] == "sub"
    assert seen["difference"]["by_definition"] == {"add": "Wider", "helper": "Differs", "sub": "Drops"}
    assert [r["statement"] for r in seen["refuted"]] == ["M.add_sound"]
    assert seen["searches"] == {"holds_on_the_grid": 1, "refuted": 1, "unsupported": 1}
    assert seen["not_searched"] == ["M.bridge"]


def test_a_mutant_that_does_not_type_check_is_invalid() -> None:
    seen = mutate.read_witness('File "./W_x.v", line 3:\nError: The term "t" has type "itv".', 1, "helper", set())
    assert seen["valid"] is False
    assert seen["reason"].startswith("Error: The term")


@pytest.mark.parametrize(
    ("code", "log"),
    [
        (137, ""),
        (124, "Loading..."),
        (139, "Segmentation fault"),
        (1, ""),
        # What a file prints when it reaches its memory limit, as observed under `ulimit -d`.
        (134, "Fatal error: allocation failure during minor GC"),
    ],
)
def test_a_witness_file_stopped_before_the_definition_says_nothing_about_the_mutant(code: int, log: str) -> None:
    """Killed, timed out or crashed is not ill-typed: such a mutant stays in the run and is rebuilt."""
    seen = mutate.read_witness(log, code, "helper", set())
    assert seen["valid"] is None
    assert seen["witness_file_exit"] == code


def test_witness_jobs_follow_the_memory_of_the_docker_host(monkeypatch: pytest.MonkeyPatch) -> None:
    def docker_info(memory: str):
        return lambda *_args, **_kwargs: SimpleNamespace(returncode=0, stdout=memory.encode(), stderr=b"")

    monkeypatch.setattr(mutate, "sh", docker_info(str(35 * 2**30)))
    assert mutate.witness_jobs_for(0, 24) == (11, 35 * 2**30)
    assert mutate.witness_jobs_for(0, 4) == (4, 35 * 2**30)
    assert mutate.witness_jobs_for(6, 24) == (6, 35 * 2**30)
    monkeypatch.setattr(mutate, "sh", docker_info("not a number"))
    assert mutate.witness_jobs_for(0, 24) == (4, None)


def test_one_missing_comparison_leaves_the_mutant_unclassified() -> None:
    assert mutate.worst(["Same", "Wider"]) == "Wider"
    assert mutate.worst(["Same", "unsupported"]) == "not_computed"
    assert mutate.worst(["timeout", "Drops"]) == "Drops"
    assert mutate.worst([]) == "not_computed"


def fake_stage() -> mutate.Stage:
    blank, definitions = parsed()
    stage = SimpleNamespace(
        statements={"T.v": mutate.statement_spans(blank)},
        audited={"clamp_low"},
        definitions={d.key: d for d in definitions.values()},
        raw={"T.v": SOURCE},
    )
    return cast(mutate.Stage, stage)


def error_at(line: int) -> str:
    return f'File "./stage/T.v", line {line}, characters 2-10:\nError: Unable to unify.\n'


def test_a_rebuild_is_read_as_one_of_the_outcomes() -> None:
    stage = fake_stage()
    blank, definitions = parsed()
    mutant = mutate.mutants_of(definitions["clamp"], SOURCE, blank, RULES)[0]
    mutated = mutate.apply(SOURCE, mutant)
    assert mutate.read_build("", 0, stage, mutant, mutated) == {"outcome": "survived"}
    assert mutate.read_build("", 124, stage, mutant, mutated) == {"outcome": "timeout"}
    assert mutate.read_build("", 137, stage, mutant, mutated) == {"outcome": "timeout"}
    lemma_line = mutated.count("\n", 0, mutated.index("destruct (Z.leb")) + 1
    killed = mutate.read_build(error_at(lemma_line), 1, stage, mutant, mutated)
    assert killed["outcome"] == "killed"
    assert killed["killed_by"] == [
        {"file": "T.v", "statement": "clamp_low", "kind": "Lemma", "audited": True, "kill_kind": "statement"}
    ]
    example_line = mutated.count("\n", 0, mutated.index("Proof. reflexivity")) + 1
    by_example = mutate.read_build(error_at(example_line), 1, stage, mutant, mutated)
    assert by_example["killed_by"][0]["kill_kind"] == "closed_statement"
    assert by_example["killed_by"][0]["audited"] is False
    definition_line = mutated.count("\n", 0, mutated.index("Definition clamp")) + 1
    assert mutate.read_build(error_at(definition_line), 1, stage, mutant, mutated)["outcome"] == "invalid"
    assert mutate.read_build("Error: something else\n", 1, stage, mutant, mutated)["outcome"] == "error"


def row(outcome: str, verdict: str = "Same", **more: Any) -> dict[str, Any]:
    base: dict[str, Any] = {
        "id": f"{outcome}-{verdict}-{len(more)}",
        "file": "M.v",
        "definition": "add",
        "replacement": "Bottom",
        "operator": "cmp",
        "operations": ["add"],
        "outcome": outcome,
    }
    if outcome in ("killed", "survived"):
        base |= {"difference": {"verdict": verdict}, "refuted": [], "searches": {}, "not_searched": []}
    if outcome == "killed":
        base["killed_by"] = [{"audited": True, "kill_kind": "statement"}]
    return base | more


def test_totals_follow_from_the_rows() -> None:
    rows = [
        row("killed", "Drops", refuted=[{"statement": "M.add_sound", "concrete": True}]),
        row("killed", "Wider", killed_by=[{"audited": False, "kill_kind": "closed_statement"}]),
        row("survived", "Wider"),
        row("survived", "Drops"),
        row("survived", "not_computed"),
        row("invalid"),
        row("timeout"),
    ]
    totals = mutate.totals_of(rows)
    assert totals["mutants"] == 7
    assert totals["counted"] == 5
    assert (totals["killed"], totals["survived"]) == (2, 3)
    assert totals["outcomes"] == {"invalid": 1, "killed": 2, "survived": 3, "timeout": 1}
    assert totals["killed_with_an_audited_statement_among_the_first_failures"] == 1
    assert totals["killed_only_by_closed_statements_or_unfolding_lemmas"] == 1
    assert totals["killed_and_refuting_a_statement_about_concrete_values_on_the_grid"] == 1
    assert totals["survivors_unexplained"] == ["survived-Drops-0"]
    assert totals["survivors_not_classified"] == ["survived-not_computed-0"]
    assert totals["survivors_refuting_an_audited_statement_on_the_grid"] == 0


def controls(**changes: Any) -> dict[str, Any]:
    base: dict[str, Any] = {
        "comment_only": {"T.v": "survived"},
        "must_be_killed": [{"definition": "mem", "operator": "const", "replacement": "true", "outcome": "killed"}],
        "identity": {"definitions": 3, "same_as_themselves_on_the_grid": 2, "not_computed": {"narrow": "timeout"}},
        "statements": {
            "statements": 4,
            "hold_on_the_grid": 3,
            "refuted_as_proved": [],
            "not_searched": {"M.narrow_sound": "timeout"},
        },
        "baseline_rebuilt_at_the_end": True,
        "stage_directory_untouched": True,
    }
    return {"controls": base | changes}


def test_a_definition_that_does_not_compute_is_an_outcome_and_a_wrong_grid_voids_the_run() -> None:
    """No answer from a comparison or a search is recorded; a wrong answer means no count can be read."""
    assert mutate.control_problems(controls(), False) == []
    wrong = {"definitions": 3, "same_as_themselves_on_the_grid": 2, "not_computed": {"add": "Wider"}}
    assert len(mutate.control_problems(controls(identity=wrong), False)) == 1
    none = {"definitions": 3, "same_as_themselves_on_the_grid": 0, "not_computed": {"add": "timeout"}}
    assert len(mutate.control_problems(controls(identity=none), False)) == 1
    refuted = {"statements": 4, "hold_on_the_grid": 3, "refuted_as_proved": ["M.add_sound"], "not_searched": {}}
    assert len(mutate.control_problems(controls(statements=refuted), False)) == 1


@pytest.mark.parametrize(
    ("log", "code", "said"),
    [
        ("SPECREVIEW-BEGIN identity add\n(Same, nil)\nSPECREVIEW-END\n", 0, "Same"),
        ("SPECREVIEW-BEGIN identity add\n(Wider,\n sg_v a :: nil)\nSPECREVIEW-END\n", 0, "Wider"),
        ("SPECREVIEW-BEGIN identity add\ntimeout\nSPECREVIEW-END\n", 0, "timeout"),
        ("SPECREVIEW-BEGIN identity add\nunsupported\nSPECREVIEW-END\n", 0, "unsupported"),
        ("SPECREVIEW-BEGIN search M.add_sound\nNone\nSPECREVIEW-END\n", 0, "None"),
        ("SPECREVIEW-BEGIN search M.add_sound\n(Some\n  (sg_v a :: nil))\nSPECREVIEW-END\n", 0, "Some"),
        ("SPECREVIEW-BEGIN identity add\n", 124, "did not finish (exit 124)"),
        (
            "SPECREVIEW-BEGIN identity add\nFatal error: allocation failure during minor GC",
            134,
            "did not finish (exit 134)",
        ),
        ("SPECREVIEW-BEGIN identity add\nSPECREVIEW-END\n", 0, "no output"),
    ],
)
def test_a_control_file_is_read(log: str, code: int, said: str) -> None:
    assert mutate.read_control(log, code) == said


def test_an_operation_that_was_not_compared_never_counts_as_the_same() -> None:
    log = (
        "SPECREVIEW-DEFINED\n"
        "SPECREVIEW-BEGIN diff helper\n(Same, nil)\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN diff add\n(Same, nil)\nSPECREVIEW-END\n"
        "SPECREVIEW-BEGIN refute M.add_wf\nNone\nSPECREVIEW-END\n"
    )
    compared = ["helper", "add", "narrow"]
    seen = mutate.read_witness(
        log, 0, "helper", {"add", "narrow"}, compared, {"narrow": "timeout"}, {"M.narrow_sound": "timeout"}
    )
    assert seen["difference"]["verdict"] == "not_computed"
    assert seen["difference"]["not_compared"] == {"narrow": "timeout"}
    assert seen["searches"] == {"holds_on_the_grid": 1, "left_out_by_its_control": 1}
    assert seen["not_searched"] == ["M.narrow_sound"]
    # A search the file did not reach is counted, and named.
    cut = mutate.read_witness(log, 134, "helper", {"add"}, ["helper", "add"], {}, {}, ["M.add_wf", "M.add_sound"])
    assert cut["searches"] == {"holds_on_the_grid": 1, "not_reached_by_the_file": 1}
    assert cut["not_searched"] == ["M.add_sound"]
    assert cut["witness_file_exit"] == 134
    # A difference that was found stays one, whatever could not be compared.
    differs = log.replace("diff add\n(Same, nil)", "diff add\n(Drops, sg_v a :: nil)")
    again = mutate.read_witness(differs, 0, "helper", {"add", "narrow"}, compared, {"narrow": "timeout"}, {})
    assert again["difference"]["verdict"] == "Drops"
    # With every operation compared, the mutant is classified.
    whole = mutate.read_witness(log, 0, "helper", {"add"}, ["helper", "add"], {}, {})
    assert whole["difference"]["verdict"] == "Same"
    assert "not_compared" not in whole["difference"]
    row_ = row("survived", "not_computed", difference=seen["difference"])
    assert mutate.totals_of([row_])["mutants_with_an_operation_that_does_not_compute_in_rocq"] == 1
    assert mutate.totals_of([row_])["survivors_not_classified"] == [row_["id"]]


def test_a_run_whose_controls_fail_is_reported() -> None:
    assert mutate.control_problems(controls(), False) == []
    assert len(mutate.control_problems(controls(comment_only={"T.v": "exit 1"}), False)) == 1
    assert len(mutate.control_problems(controls(baseline_rebuilt_at_the_end=False), False)) == 1
    assert len(mutate.control_problems(controls(stage_directory_untouched=False), False)) == 1
    assert len(mutate.control_problems(controls(must_be_killed=[]), False)) == 1
    survived = [{"definition": "mem", "operator": "const", "replacement": "true", "outcome": "survived"}]
    assert len(mutate.control_problems(controls(must_be_killed=survived), False)) == 1
    absent = [{"definition": "mem", "operator": "const", "replacement": "true", "outcome": "not in this run"}]
    assert mutate.control_problems(controls(must_be_killed=absent), True) == []
    assert len(mutate.control_problems(controls(must_be_killed=absent), False)) == 1


# --- two files that define one name ----------------------------------------------------------------

BELOW = """Definition top : nat := 0.
Definition join (a b : nat) : nat := a.
Definition helper (a : nat) : nat := join a top.
Lemma join_left : forall a b, join a b = a.
Proof. reflexivity. Qed.
"""
ABOVE = """From T Require Import Below.
Definition early : nat := top.
Definition top : nat := S Below.top.
Definition join (a b : nat) : nat := Below.join a b.
Definition late : nat := join top (helper early).
Lemma join_same : forall a b, join a b = Below.join a b.
Proof. reflexivity. Qed.
"""
EXTRACT = """From T Require Import Below Above.
Extraction "t_core.ml" Above.join Above.late.
"""


@pytest.fixture
def twice(tmp_path: Path) -> mutate.Stage:
    """A stage whose two files define `top` and `join`, the upper one through the lower one's module."""
    folder = tmp_path / "t-verified" / "rocq"
    folder.mkdir(parents=True)
    files = {"dune": "(rocq.theory (name T))\n", "Below.v": BELOW, "Above.v": ABOVE, "Extract.v": EXTRACT}
    for name, content in files.items():
        (folder / name).write_bytes(content.encode())
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    rules = {"stages": {"t-verified": {"under": {"helper": "Below.join_left"}}}}
    with pytest.raises(SystemExit, match="does not name it"):
        mutate.Stage(tmp_path, "t-verified", rules)
    return mutate.Stage(tmp_path, "t-verified", {})


def test_a_name_is_resolved_by_its_module_and_by_where_it_stands(twice: mutate.Stage) -> None:
    assert twice.duplicates == ["join", "top"] and twice.twice_in_one_file == []
    above = twice.blank["Above.v"]
    # Before the file defines its own `top`, the name is the one it imports; after, its own.
    assert twice.resolve("Above.v", "top", above.index("early")) == "Below.top"
    assert twice.resolve("Above.v", "top", above.index("late")) == "Above.top"
    assert twice.resolve("Above.v", "Below.top", above.index("late")) == "Below.top"
    assert twice.resolve("Above.v", "T.Below.join", 0) == "Below.join"
    assert twice.resolve("Above.v", "Z.add", 0) is None and twice.resolve("Below.v", "late", 10**6) is None
    assert twice.uses["Above.join"] == {"Below.join"}
    assert twice.uses["Above.early"] == {"Below.top"}
    assert twice.uses["Above.late"] == {"Above.join", "Above.top", "Below.helper", "Above.early"}
    # The operations are the definitions the extraction command names, not the first of that name.
    assert twice.operation_keys == {"join": "Above.join", "late": "Above.late"}
    assert twice.everything == set(twice.definitions)
    assert twice.plan()["operations_not_found_as_a_definition"] == []


def test_a_mutant_of_the_lower_definition_is_restated_with_the_upper_one_under_two_names(twice: mutate.Stage) -> None:
    assert twice.affected("Below.join") == ["Below.join", "Below.helper", "Above.join", "Above.late"]
    names = twice.fresh_names("Below.join", "__mut")
    assert names == {
        "Below.join": "Below_join__mut",
        "Below.helper": "helper__mut",
        "Above.join": "Above_join__mut",
        "Above.late": "late__mut",
    }
    lines = mutate.chain_source(twice, "Below.join", "__mut", " b")
    assert "Definition Below_join__mut (a b : nat) : nat := b." in lines
    assert "Definition helper__mut (a : nat) : nat := Below_join__mut a top." in lines
    assert "Definition Above_join__mut (a b : nat) : nat := Below_join__mut a b." in lines
    assert "Definition late__mut : nat := Above_join__mut top (helper__mut early)." in lines
    # A statement is about the definition it names where it stands.
    about = {
        f"{module}.{statement['name']}": named
        for module, statement, named in mutate.statements_about(
            SimpleNamespace(**{**vars(twice), "audited": {"join_left", "join_same"}, "resolve": twice.resolve}),  # type: ignore[arg-type]
            ["Below.join", "Above.join"],
        )
    }
    assert about == {"Below.join_left": ["Below.join"], "Above.join_same": ["Below.join", "Above.join"]}
    assert mutate.compared_in(twice, "Below.join") == ["Below.join", "Above.join", "Above.late"]


def test_a_sample_takes_per_definition_one_operator_after_the_other(twice: mutate.Stage, tmp_path: Path) -> None:
    rules = {"top": {"nat": ["0"]}, "bottom": {"nat": ["1"]}, "sample": {"per_definition": 2}}
    whole = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": {**rules, "sample": None}}})
    sampled = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": rules}})
    assert whole.selected == whole.mutants and [m.id for m in sampled.mutants] == [m.id for m in whole.mutants]
    per_definition: dict[str, list[str]] = {}
    for mutant in sampled.selected:
        per_definition.setdefault(mutant.key, []).append(mutant.operator)
    assert per_definition["Below.join"] == ["top", "bottom"]
    assert all(len(operators) <= 2 for operators in per_definition.values())
    plan, full = sampled.plan(), whole.plan()
    assert plan["plan_digest"] == full["plan_digest"] and plan["selection_digest"] != full["selection_digest"]
    coverage = sampled.coverage({m.id for m in sampled.selected})
    assert coverage["mutants_run"] == len(sampled.selected) < coverage["mutants_in_the_plan"]
    assert coverage["sample"] == {"per_definition": 2}
    assert coverage["operations_with_a_mutant_of_their_own_definition_killed_or_survived"] == 2
    # A mutant that was refused as a definition, or whose rebuild did not end, covers nothing.
    none = sampled.coverage({m.id for m in sampled.selected}, set())
    assert none["mutants_run"] == len(sampled.selected) and none["mutants_killed_or_survived"] == 0
    assert none["definitions_with_a_mutant_killed_or_survived"] == 0
    assert none["operations_with_no_mutant_killed_or_survived_in_what_they_use"] == ["join", "late"]
    # The rules of a stage are part of what its report was made with; those of another stage are not.
    other = {"stages": {"t-verified": rules, "u-verified": {"protected": ["x"]}}}
    left = {k: v for k, v in mutate.tool_digests(ledgerlib.REPO_ROOT, sampled).items() if "#" in k}
    right = mutate.Stage(tmp_path, "t-verified", other)
    assert left == {k: v for k, v in mutate.tool_digests(ledgerlib.REPO_ROOT, right).items() if "#" in k}
    assert left != {k: v for k, v in mutate.tool_digests(ledgerlib.REPO_ROOT, whole).items() if "#" in k}


def test_a_wrapper_takes_its_direction_from_the_definition_it_applies(twice: mutate.Stage, tmp_path: Path) -> None:
    rules = {"under": {"Below.join": "Below.join_left"}, "top": {"nat": ["0"]}, "bottom": {"nat": ["1"]}}
    stage = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": rules}})
    # `helper` and `Above.join` apply `Below.join` to their binders and to a constant. `late` applies
    # `Above.join` to the result of another definition: that is more than forwarding, and it takes nothing.
    assert stage.under == {"Below.join", "Below.helper", "Above.join"}
    assert stage.wraps == {"Below.helper": "Below.join", "Above.join": "Below.join"}
    assert stage.direction("Above.late") == "over" and stage.undeclared == set()
    cited = stage.plan()["under_approximations_cited"]
    assert cited == {"Below.join": {"statement": "Below.join_left", "audited": False}}
    classes = {(m.key, m.operator): stage.class_of(m) for m in stage.mutants}
    assert classes["Above.join", "bottom"] == "precision" and classes["Above.join", "top"] == "soundness-breaking"
    unstated = {"direction_undeclared": {"Below.join": "no statement about its values"}, "top": {"nat": ["0"]}}
    other = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": unstated}})
    assert other.undeclared == {"Below.join", "Below.helper", "Above.join"} and other.under == set()
    assert {other.class_of(m) for m in other.mutants if m.key == "Above.join"} == {"direction-undeclared"}
    plan = other.plan()
    assert plan["definitions_with_no_declared_direction"] == ["Above.join", "Below.helper", "Below.join"]
    assert plan["definitions_named_under_with_no_rule"] == []


def test_a_sample_keeps_the_mutants_that_must_be_killed(twice: mutate.Stage, tmp_path: Path) -> None:
    control = {"definition": "join", "file": "Below.v", "operator": "arg", "replacement": "b"}
    rules = {"top": {"nat": ["0"]}, "bottom": {"nat": ["1"]}, "sample": {"per_definition": 1}}
    without = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": rules}})
    kept = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": {**rules, "must_be_killed": [control]}}})
    assert not [m for m in without.selected if mutate.is_wanted(m, control)]
    assert len([m for m in kept.selected if mutate.is_wanted(m, control)]) == 1
    assert len(kept.selected) == len(without.selected) + 1


def test_what_a_protected_definition_is_made_of_is_protected_with_it(tmp_path: Path, twice: mutate.Stage) -> None:
    stage = mutate.Stage(tmp_path, "t-verified", {"stages": {"t-verified": {"protected": ["helper", "nowhere"]}}})
    assert stage.protected == {"Below.helper", "Below.join", "Below.top"}
    assert {m.key for m in stage.mutants} <= {"Above.join", "Above.late", "Above.top", "Above.early"}
    assert stage.plan()["rules_naming_no_definition"] == ["nowhere"]
    coverage = stage.coverage({m.id for m in stage.selected})
    assert coverage["definitions_never_mutated_by_rule"] == 3


def test_the_class_of_a_mutant_follows_its_operator_and_the_direction_of_its_definition() -> None:
    assert [mutate.class_of(op) for op in ("bottom", "cmp", "logic", "bound", "guard")] == ["soundness-breaking"] * 5
    assert [mutate.class_of(op) for op in ("top", "arg", "const")] == ["precision", "precision", "constant"]
    # For an under-approximation, no value at all is the careful answer and the widest one the wrong one.
    assert (mutate.class_of("bottom", "under"), mutate.class_of("top", "under")) == ("precision", "soundness-breaking")
    # Where no statement gives the direction, a whole value is in neither class; the other changes are.
    assert [mutate.class_of(op, "undeclared") for op in ("top", "bottom", "arg", "cmp")] == [
        "direction-undeclared",
        "direction-undeclared",
        "direction-undeclared",
        "soundness-breaking",
    ]
    # Without abstract values an argument returned unchanged is a wrong answer, not a loss of precision.
    assert (mutate.class_of("arg", exact=True), mutate.class_of("const", exact=True)) == (
        "soundness-breaking",
        "constant",
    )
    over = row("survived", "Drops", **{"class": "soundness-breaking"})
    under = row("survived", "Drops", **{"class": "precision", "under": True, "operator": "bottom", "whole": True})
    wider = row("survived", "Wider", **{"class": "soundness-breaking", "under": True, "id": "w"})
    blind = row("survived", "not_computed", **{"class": "soundness-breaking", "id": "b"})
    fine = row("survived", "Wider", **{"class": "soundness-breaking", "id": "f"})
    totals = mutate.totals_of([over, under, wider, blind, fine, row("killed", "Drops", **{"class": "precision"})])
    assert totals["survivors_unexplained"] == sorted([over["id"], "w"])
    assert totals["soundness_breaking_survivors"] == sorted(["b", "f", "w", over["id"]])
    assert totals["soundness_breaking_survivors_without_an_explanation"] == sorted(["b", "w", over["id"]])
    assert totals["by_class"] == {
        "precision": {"killed": 1, "survived": 1},
        "soundness-breaking": {"killed": 0, "survived": 4},
    }
    assert totals["survivors_that_replace_the_whole_body"] == [
        {"file": "M.v", "definition": "add", "operator": "bottom", "body": "Bottom"}
    ]
    assert totals["other_survivors_without_an_explanation"] == []
    lost = row("survived", "Wider", **{"class": "direction-undeclared", "direction": "undeclared", "id": "u"})
    fixed = row("survived", "not_computed", **{"class": "constant", "id": "c"})
    same = row("survived", "Same", **{"class": "constant", "id": "s"})
    assert mutate.totals_of([lost, fixed, same])["other_survivors_without_an_explanation"] == ["c", "u"]
    # An argument returned unchanged that was not compared is listed: nothing says it loses precision only.
    kept = row("survived", "not_computed", **{"class": "precision", "operator": "arg", "id": "a"})
    widest = row("survived", "not_computed", **{"class": "precision", "operator": "top", "id": "t"})
    shown = row("survived", "Wider", **{"class": "precision", "operator": "arg", "id": "g"})
    assert mutate.totals_of([kept, widest, shown])["argument_survivors_not_compared"] == ["a"]


def test_a_run_without_a_grid_has_no_comparison_to_control() -> None:
    bare = controls(classification="none")
    del bare["controls"]["identity"], bare["controls"]["statements"]
    assert mutate.control_problems(bare, False) == []
    assert len(mutate.control_problems(controls(classification="none", must_be_killed=[]), False)) == 1
    # Every survivor of such a run stays unclassified: it is never counted as the same as the original.
    seen = row("survived", "not_computed", **{"class": "soundness-breaking"})
    totals = mutate.totals_of([seen])
    assert (
        totals["survivors_not_classified"]
        == totals["soundness_breaking_survivors_without_an_explanation"]
        == [seen["id"]]
    )


# --- against the stages that have rules --------------------------------------------------------------

CONFIG = mutate.load_config(ledgerlib.REPO_ROOT)
STAGES = sorted(CONFIG.get("stages", {}))
WITH_A_GRID = [name for name in STAGES if "grid_module" in CONFIG["stages"][name]]


@pytest.fixture(scope="module", params=STAGES)
def stage(request: pytest.FixtureRequest) -> mutate.Stage:
    return mutate.Stage(ledgerlib.REPO_ROOT, request.param, CONFIG)


@pytest.fixture(scope="module", params=WITH_A_GRID)
def gridded(request: pytest.FixtureRequest) -> mutate.Stage:
    return mutate.Stage(ledgerlib.REPO_ROOT, request.param, CONFIG)


def test_the_plan_covers_every_exported_operation(stage: mutate.Stage) -> None:
    plan = stage.plan()
    assert plan["operations"] == len(stage.operations) > 0
    assert plan["operations_not_found_as_a_definition"] == []
    assert plan["definitions_defined_twice_in_one_file"] == []
    assert plan["rules_naming_no_definition"] == []
    assert plan["definitions_named_under_with_no_rule"] == []
    mutated = {m.key for m in stage.mutants}
    assert not mutated & stage.protected
    assert mutated <= stage.everything
    assert len({m.id for m in stage.mutants}) == len(stage.mutants)
    # An operation is mutated, or a rule protects its definition, or no operator applies and the plan says so.
    unmutated = {key for key in stage.operation_keys.values() if key not in mutated and key not in stage.protected}
    assert unmutated <= set(plan["definitions_with_no_mutant"])
    coverage = stage.coverage({m.id for m in stage.selected})
    assert coverage["mutants_run"] == len(stage.selected) <= coverage["mutants_in_the_plan"] == len(stage.mutants)
    assert set(coverage["operations_never_mutated_by_rule"]) == {
        op for op, key in stage.operation_keys.items() if key in stage.protected
    }


def test_the_mutants_that_must_be_killed_are_in_the_sample(stage: mutate.Stage) -> None:
    wanted = stage.rules.get("must_be_killed", [])
    assert wanted
    for control in wanted:
        assert len([m for m in stage.selected if mutate.is_wanted(m, control)]) == 1, control


def test_the_grid_files_exist_and_admit_nothing(gridded: mutate.Stage) -> None:
    for name in (mutate.GENERIC_GRID, gridded.rules["grid_module"] + ".v"):
        text = mutate.blank_comments(ledgerlib.read_text(ledgerlib.REPO_ROOT / mutate.GRID_DIR / name))
        words = {token for token, _, _ in mutate.tokens(text)}
        assert not words & {"Admitted", "Axiom", "Axioms", "Parameter", "Parameters", "Hypothesis", "admit"}, name


def test_a_mutant_is_restated_with_every_definition_that_uses_it(gridded: mutate.Stage) -> None:
    stage = gridded
    mutant = next(m for m in stage.mutants if len(stage.affected(m.key)) > 1)
    used = mutant.key
    affected = stage.affected(used)
    assert affected[0] == used
    places = [(stage.file_order.index(stage.definitions[n].file), stage.definitions[n].start) for n in affected]
    assert places == sorted(places)
    names = stage.fresh_names(used, "__mut")
    lines = mutate.witness_source(stage, mutant).splitlines()
    for key in affected:
        assert any(line.startswith(f"{stage.definitions[key].kind} {names[key]} ") for line in lines)
    assert f"  sg_diff_report {stage.qualified(used)} {names[used]}." in lines
    # The grid is imported after the last restated definition, so that it cannot shadow a stage name.
    grid_at = next(i for i, line in enumerate(lines) if line.startswith("From SpecGrid Require Import"))
    assert not [line for line in lines[grid_at:] if line.startswith(("Definition ", "Fixpoint "))]
    control = mutate.copy_source(stage, used)
    assert control.count("Proof. reflexivity. Qed.") == len(affected)


def test_a_witness_file_leaves_out_what_its_controls_did_not_pass(gridded: mutate.Stage) -> None:
    stage = gridded
    mutant = next(
        m
        for m in stage.mutants
        if len(mutate.compared_in(stage, m.key)) > 1 and mutate.statements_about(stage, stage.affected(m.key))
    )
    compared = mutate.compared_in(stage, mutant.key)
    assert compared[0] == mutant.key
    assert set(compared[1:]) <= set(stage.operation_keys.values())
    whole = mutate.witness_source(stage, mutant)
    assert whole == mutate.witness_source(stage, mutant, None, None)
    assert whole.count("SPECREVIEW-BEGIN diff ") == len(compared)
    statements = mutate.statements_about(stage, stage.affected(mutant.key))
    assert whole.count("SPECREVIEW-BEGIN refute ") == len(statements)
    module, statement, _ = statements[0]
    kept = mutate.witness_source(stage, mutant, {compared[0]}, {f"{module}.{statement['name']}"})
    assert kept.count("SPECREVIEW-BEGIN diff ") == 1
    assert kept.count("SPECREVIEW-BEGIN refute ") == 1
    # The mutant is still defined, with every definition that uses it: whether it type-checks is read there.
    assert kept.split("Goal Logic.True.")[0].count("__mut ") >= len(stage.affected(mutant.key))
    bare = mutate.witness_source(stage, mutant, set(), set())
    assert "SPECREVIEW-DEFINED" in bare and "SPECREVIEW-BEGIN" not in bare


def test_the_control_files_name_the_stage_and_change_nothing(gridded: mutate.Stage) -> None:
    stage = gridded
    key = stage.operation_keys[next(iter(stage.operations))]
    identity = mutate.identity_source(stage, key)
    assert f"sg_diff_report {stage.qualified(key)} {stage.qualified(key)}." in identity
    assert "__mut" not in identity and "Definition" not in identity
    module, statement, _ = mutate.statements_about(stage, [key])[0]
    search = mutate.statement_source(stage, module, statement["name"])
    assert f"type of {stage.theory}.{module}.{statement['name']} in sg_search T" in search
    assert "__mut" not in search


def test_an_under_approximation_cites_a_statement_of_the_stage_that_names_it(stage: mutate.Stage) -> None:
    for name, cited in stage.rules.get("under", {}).items():
        module, _, statement = cited.rpartition(".")
        assert [s for s in stage.statements[module + ".v"] if s["name"] == statement], f"{name}: {cited}"
        assert [key for key in stage.under if key.endswith("." + name)], name
    # A definition is given one direction at most, and a wrapper only the one of what it applies.
    assert not stage.under & stage.undeclared
    for wrapper, applied in stage.wraps.items():
        assert stage.direction(wrapper) == stage.direction(applied) != "over"


def test_a_generated_file_runs_under_a_memory_limit_of_its_own() -> None:
    """A file whose computation grows must end alone: the limit is on the process, not on the container."""
    assert mutate.FILE_MEMORY_KB * 1024 < mutate.WITNESS_BYTES
    source = ledgerlib.read_text(ledgerlib.REPO_ROOT / "tools" / "specreview" / "mutate.py")
    assert "ulimit -d {FILE_MEMORY_KB}" in source
    grid = ledgerlib.read_text(ledgerlib.REPO_ROOT / mutate.GRID_DIR / mutate.GENERIC_GRID)
    assert "timeout 20 (" in grid


def test_committed_reports_are_whole_and_each_stale_one_is_listed() -> None:
    """`mutate.py --check` fails on every stale report; the gate (tools/specreview/gate.py) splits its checks:
    a report that is not whole fails on every branch, a stale one must be listed in ledger/review/stale.toml
    where staleness is enforced (main and align/* branches)."""
    problems, _ = gate.check_reports(ledgerlib.REPO_ROOT, testing.enforced_here())
    assert [p for p in problems if gate.MUTATION_DIR in p] == []
