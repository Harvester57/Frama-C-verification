"""Tests of the specification mutation harness (tools/specreview/mutate.py): what needs no Docker."""

from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any, cast

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
import ledgerlib  # noqa: E402
import mutate  # noqa: E402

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
        definitions=definitions,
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
        "definition": "add",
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


# --- against the stages that have a grid ---------------------------------------------------------

CONFIG = mutate.load_config(ledgerlib.REPO_ROOT)
STAGES = sorted(CONFIG.get("stages", {}))


@pytest.fixture(scope="module", params=STAGES)
def stage(request: pytest.FixtureRequest) -> mutate.Stage:
    return mutate.Stage(ledgerlib.REPO_ROOT, request.param, CONFIG)


def test_the_plan_covers_every_exported_operation(stage: mutate.Stage) -> None:
    plan = stage.plan()
    assert plan["operations"] == len(stage.operations) > 0
    assert plan["operations_not_found_as_a_definition"] == []
    assert plan["definitions_defined_twice"] == []
    mutated = {m.definition for m in stage.mutants}
    assert [op for op in stage.operations if op not in mutated and op not in stage.protected] == []
    assert not mutated & stage.protected
    assert len({m.id for m in stage.mutants}) == len(stage.mutants)


def test_the_mutants_that_must_be_killed_are_in_the_plan(stage: mutate.Stage) -> None:
    wanted = stage.rules.get("must_be_killed", [])
    assert wanted
    for control in wanted:
        assert [
            m
            for m in stage.mutants
            if m.definition == control["definition"]
            and m.operator == control["operator"]
            and mutate.squeeze(m.replacement) == control["replacement"]
        ]


def test_the_grid_files_exist_and_admit_nothing(stage: mutate.Stage) -> None:
    for name in (mutate.GENERIC_GRID, stage.rules["grid_module"] + ".v"):
        text = mutate.blank_comments(ledgerlib.read_text(ledgerlib.REPO_ROOT / mutate.GRID_DIR / name))
        words = {token for token, _, _ in mutate.tokens(text)}
        assert not words & {"Admitted", "Axiom", "Axioms", "Parameter", "Parameters", "Hypothesis", "admit"}, name


def test_a_mutant_is_restated_with_every_definition_that_uses_it(stage: mutate.Stage) -> None:
    mutant = next(m for m in stage.mutants if len(stage.affected(m.definition)) > 1)
    used = mutant.definition
    affected = stage.affected(used)
    assert affected[0] == used
    places = [(stage.file_order.index(stage.definitions[n].file), stage.definitions[n].start) for n in affected]
    assert places == sorted(places)
    lines = mutate.witness_source(stage, mutant).splitlines()
    for name in affected:
        assert any(line.startswith(f"{stage.definitions[name].kind} {name}__mut ") for line in lines)
    assert f"  sg_diff_report {stage.qualified(used)} {used}__mut." in lines
    # The grid is imported after the last restated definition, so that it cannot shadow a stage name.
    grid_at = next(i for i, line in enumerate(lines) if line.startswith("From SpecGrid Require Import"))
    assert not [line for line in lines[grid_at:] if line.startswith(("Definition ", "Fixpoint "))]
    control = mutate.copy_source(stage, used)
    assert control.count("Proof. reflexivity. Qed.") == len(affected)


def test_a_witness_file_leaves_out_what_its_controls_did_not_pass(stage: mutate.Stage) -> None:
    mutant = next(
        m
        for m in stage.mutants
        if len(mutate.compared_in(stage, m.definition)) > 1
        and mutate.statements_about(stage, stage.affected(m.definition))
    )
    compared = mutate.compared_in(stage, mutant.definition)
    assert compared[0] == mutant.definition
    assert set(compared[1:]) <= set(stage.operations)
    whole = mutate.witness_source(stage, mutant)
    assert whole == mutate.witness_source(stage, mutant, None, None)
    assert whole.count("SPECREVIEW-BEGIN diff ") == len(compared)
    statements = mutate.statements_about(stage, stage.affected(mutant.definition))
    assert whole.count("SPECREVIEW-BEGIN refute ") == len(statements)
    module, statement, _ = statements[0]
    kept = mutate.witness_source(stage, mutant, {compared[0]}, {f"{module}.{statement['name']}"})
    assert kept.count("SPECREVIEW-BEGIN diff ") == 1
    assert kept.count("SPECREVIEW-BEGIN refute ") == 1
    # The mutant is still defined, with every definition that uses it: whether it type-checks is read there.
    assert kept.split("Goal Logic.True.")[0].count("__mut ") >= len(stage.affected(mutant.definition))
    bare = mutate.witness_source(stage, mutant, set(), set())
    assert "SPECREVIEW-DEFINED" in bare and "SPECREVIEW-BEGIN" not in bare


def test_the_control_files_name_the_stage_and_change_nothing(stage: mutate.Stage) -> None:
    name = next(iter(stage.operations))
    identity = mutate.identity_source(stage, name)
    assert f"sg_diff_report {stage.qualified(name)} {stage.qualified(name)}." in identity
    assert "__mut" not in identity and "Definition" not in identity
    module, statement, _ = mutate.statements_about(stage, [name])[0]
    search = mutate.statement_source(stage, module, statement["name"])
    assert f"type of {stage.theory}.{module}.{statement['name']} in sg_search T" in search
    assert "__mut" not in search


def test_a_generated_file_runs_under_a_memory_limit_of_its_own() -> None:
    """A file whose computation grows must end alone: the limit is on the process, not on the container."""
    assert mutate.FILE_MEMORY_KB * 1024 < mutate.WITNESS_BYTES
    source = ledgerlib.read_text(ledgerlib.REPO_ROOT / "tools" / "specreview" / "mutate.py")
    assert "ulimit -d {FILE_MEMORY_KB}" in source
    grid = ledgerlib.read_text(ledgerlib.REPO_ROOT / mutate.GRID_DIR / mutate.GENERIC_GRID)
    assert "timeout 20 (" in grid


def test_committed_reports_are_current() -> None:
    assert mutate.check(ledgerlib.REPO_ROOT, strict=False) == 0
