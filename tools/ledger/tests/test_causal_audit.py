"""Unit tests for tools/ledger/causal_audit.py."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import causal_audit as ca
import pytest

# ---------------------------------------------------------------------------
# 1. Op ID normalization & CLI parsing
# ---------------------------------------------------------------------------


def test_normalize_and_parse_ops() -> None:
    assert ca.normalize_op_id("ival_core_rocq.backward_mult") == "Ival_core_rocq.backward_mult"
    assert ca.normalize_op_id("  Eacsl_core_rocq.api_foo  ") == "Eacsl_core_rocq.api_foo"
    assert ca.parse_ops_arg(["a_mod.f1, B_mod.f2", "A_mod.f1,C_mod.f3"]) == [
        "A_mod.f1",
        "B_mod.f2",
        "C_mod.f3",
    ]
    with pytest.raises(ValueError):
        ca.normalize_op_id("no_dot_here")
    with pytest.raises(ValueError):
        ca.normalize_op_id("Mod.UpperFn")


# ---------------------------------------------------------------------------
# 2. .mli parsing & return-type perturbation planning
# ---------------------------------------------------------------------------

SAMPLE_MLI = """\
(* Top-level comment with (* nested val fake : bool -> bool *) inside *)

type z = Zarith_shim.z
type my_pair = bool * Z.t
type 'a my_opt = 'a option
type pred_fn = int -> bool
type custom_adt =
| CtorA
| CtorB of int

module Nested :
 sig
  val hidden_fn : int -> bool
  val shadow_name : bool -> bool
 end

val shadow_name : int -> string

val f_bool : int -> bool

val f_curried_multiline :
  Zarith_shim.z ->
  (int -> bool) ->
  Zarith_shim.z ->
  Zarith_shim.z

val f_int : Z.t -> int
val f_int64 : int -> int64
val f_int64_t : int -> Int64.t
val f_string : int -> string
val f_opt_poly : 'a1 -> 'a1 option
val f_opt_unit : int -> unit option
val f_opt_bool : int -> bool option
val f_opt_z : int -> Zarith_shim.z option
val f_opt_list : int -> custom_adt list option
val f_list_poly : 'a -> 'a list
val f_list_int : int -> int list
val f_list_z : int -> Z.t list
val f_tuple_bools : int -> bool * bool
val f_tuple_nested : int -> (Zarith_shim.z * bool) * string
val f_tuple_partial : int -> custom_adt * bool
val f_tuple_opaque : int -> custom_adt * custom_adt
val f_abbrev_z : int -> z
val f_abbrev_pair : int -> my_pair
val f_abbrev_opt : int -> bool my_opt
val f_abbrev_arrow : int -> pred_fn
val f_labeled : x:int -> ?flag:bool -> int
val f_adt : int -> custom_adt
val f_const : bool
val f_poly_ret : 'a -> 'a
val f_unit : int -> unit
"""


def test_parse_mli_skips_comments_and_nested_modules() -> None:
    abbrevs, vals = ca.parse_mli_declarations(SAMPLE_MLI)
    assert "hidden_fn" not in vals
    assert "fake" not in vals
    assert "custom_adt" not in abbrevs
    assert "z" in abbrevs
    assert "my_opt" in abbrevs
    # Top-level shadow_name (string) must win over Nested.shadow_name (bool).
    sig = ca.parse_val_signature(vals["shadow_name"], abbrevs)
    assert sig.return_type_raw == "string"
    assert sig.arity == 1


@pytest.mark.parametrize(
    ("fn_name", "expected_arity", "expected_supported", "expected_strategy", "expected_uses_z", "expected_always"),
    [
        ("f_bool", 1, True, "bool_negate", False, True),
        ("f_curried_multiline", 3, True, "z_succ", True, True),
        ("f_int", 1, True, "int_succ", False, True),
        ("f_int64", 1, True, "int64_succ", False, True),
        ("f_int64_t", 1, True, "int64_succ", False, True),
        ("f_string", 1, True, "string_suffix", False, True),
        ("f_opt_poly", 1, True, "option_some_to_none", False, False),
        ("f_opt_unit", 1, True, "option_unit_flip", False, True),
        ("f_opt_bool", 1, True, "option_bool_flip", False, True),
        ("f_opt_z", 1, True, "option_flip_with_default", True, True),
        ("f_opt_list", 1, True, "option_flip_with_default", False, True),
        ("f_list_poly", 1, True, "list_to_empty", False, False),
        ("f_list_int", 1, True, "list_flip_with_default", False, True),
        ("f_list_z", 1, True, "list_flip_with_default", True, True),
        ("f_tuple_bools", 1, True, "tuple(bool_negate,bool_negate)", False, True),
        ("f_tuple_nested", 1, True, "tuple(tuple(z_succ,bool_negate),string_suffix)", True, True),
        ("f_tuple_partial", 1, True, "tuple(id,bool_negate)", False, True),
        ("f_tuple_opaque", 1, False, "UNSUPPORTED_TYPE", False, False),
        ("f_abbrev_z", 1, True, "z_succ", True, True),
        ("f_abbrev_pair", 1, True, "tuple(bool_negate,z_succ)", True, True),
        ("f_abbrev_opt", 1, True, "option_bool_flip", False, True),
        ("f_abbrev_arrow", 2, True, "bool_negate", False, True),
        ("f_labeled", 2, True, "int_succ", False, True),
        ("f_adt", 1, False, "UNSUPPORTED_TYPE", False, False),
        ("f_const", 0, False, "UNSUPPORTED_TYPE", False, False),
        ("f_poly_ret", 1, False, "UNSUPPORTED_TYPE", False, False),
        ("f_unit", 1, False, "UNSUPPORTED_TYPE", False, False),
    ],
)
def test_return_type_perturbation_plans(
    fn_name: str,
    expected_arity: int,
    expected_supported: bool,
    expected_strategy: str,
    expected_uses_z: bool,
    expected_always: bool,
) -> None:
    abbrevs, vals = ca.parse_mli_declarations(SAMPLE_MLI)
    sig = ca.parse_val_signature(vals[fn_name], abbrevs)
    plan = ca.plan_perturbation(sig)
    assert sig.arity == expected_arity
    assert plan.supported is expected_supported
    assert plan.strategy == expected_strategy
    assert plan.uses_z is expected_uses_z
    assert plan.always_changes is expected_always


def test_parse_type_unparseable_syntax_reports_unsupported() -> None:
    sig = ca.parse_val_signature("int -> [> `Ok | `Err ]")
    plan = ca.plan_perturbation(sig)
    assert not plan.supported
    assert plan.strategy == "UNSUPPORTED_TYPE"
    assert "could not parse" in plan.reason


# ---------------------------------------------------------------------------
# 3. OCaml wrapper & fork instrumentation generation
# ---------------------------------------------------------------------------


def test_generate_wrapper_avoids_z_shadowing_and_handles_all_strategies() -> None:
    abbrevs, vals = ca.parse_mli_declarations(SAMPLE_MLI)
    targets = []
    for fn in ("f_bool", "f_curried_multiline", "f_opt_poly", "f_list_poly", "f_labeled", "f_adt"):
        sig = ca.parse_val_signature(vals[fn], abbrevs)
        plan = ca.plan_perturbation(sig)
        targets.append(ca.WrappedTarget(op_id=f"Demo_core_rocq.{fn}", fn_name=fn, sig=sig, plan=plan))

    ml = ca.generate_wrapper_ml("demo_core_rocq", targets, "Verified_causal_rt_demo")
    # Causal_Stdlib__ and __causal_z_succ must be bound BEFORE `include Demo_core_rocq_causal_orig`.
    idx_stdlib = ml.index("module Causal_Stdlib__ = Stdlib")
    idx_z = ml.index("let __causal_z_succ = Z.succ")
    idx_inc = ml.index("include Demo_core_rocq_causal_orig")
    assert idx_stdlib < idx_z < idx_inc

    # Supported functions perturb under is_perturbed.
    assert 'register "Demo_core_rocq.f_bool"' in ml
    assert "Causal_Stdlib__.not res" in ml
    assert "__causal_z_succ res" in ml
    assert "| Some _ -> Verified_causal_rt_demo.record_mutated" in ml
    assert "| _ :: _ -> Verified_causal_rt_demo.record_mutated" in ml
    # Labeled and optional args preserved in both parameter and forwarding call.
    assert "let f_labeled ~x:__a1 ?flag:__a2 =" in ml
    assert "Demo_core_rocq_causal_orig.f_labeled ~x:__a1 ?flag:__a2" in ml
    # Unsupported ADT function still records calls safely without modifying return value.
    assert 'register "Demo_core_rocq.f_adt"' in ml
    assert "Demo_core_rocq_causal_orig.f_adt __a1\n" in ml


def test_generate_wrapper_omits_z_bindings_when_not_needed() -> None:
    abbrevs, vals = ca.parse_mli_declarations(SAMPLE_MLI)
    sig = ca.parse_val_signature(vals["f_bool"], abbrevs)
    plan = ca.plan_perturbation(sig)
    ml = ca.generate_wrapper_ml(
        "demo_core_rocq",
        [ca.WrappedTarget("Demo_core_rocq.f_bool", "f_bool", sig, plan)],
        "Verified_causal_rt_demo",
    )
    assert "__causal_z_succ" not in ml
    assert "__causal_z_zero" not in ml


def test_instrument_fork_tree_rewrites_copy_and_leaves_mli_intact(tmp_path: Path) -> None:
    core_dir = tmp_path / "src" / "verified_demo"
    core_dir.mkdir(parents=True)
    (core_dir / "dune").write_text("(library (name frama_c_demo) (libraries zarith))\n", encoding="utf-8")
    mli_text = "val api_ok : int -> bool\nval api_adt : int -> opaque\n"
    ml_text = "type opaque = O\nlet api_ok x = x > 0\nlet api_adt _ = O\n"
    (core_dir / "demo_core_rocq.mli").write_text(mli_text, encoding="utf-8")
    (core_dir / "demo_core_rocq.ml").write_text(ml_text, encoding="utf-8")

    manifest_dir = tmp_path / "verified"
    manifest_dir.mkdir()
    (manifest_dir / "VERIFIED_MANIFEST.json").write_text(
        json.dumps(
            {
                "files": [
                    {"kind": "extracted_core", "path": "src/verified_demo/demo_core_rocq.mli", "sha256": "0" * 64},
                    {"kind": "extracted_core", "path": "src/verified_demo/demo_core_rocq.ml", "sha256": "0" * 64},
                ]
            }
        ),
        encoding="utf-8",
    )

    meta = ca.instrument_fork_tree(
        tmp_path,
        [
            "Demo_core_rocq.api_ok",
            "Demo_core_rocq.api_adt",
            "Demo_core_rocq.missing_fn",
            "Missing_mod.foo",
        ],
    )
    assert meta["instrumented_modules"] == ["src/verified_demo/demo_core_rocq"]
    by_op = {row["op"]: row for row in meta["ops"]}
    assert by_op["Demo_core_rocq.api_ok"]["instrument_status"] == "INSTRUMENTED"
    assert by_op["Demo_core_rocq.api_adt"]["instrument_status"] == "UNSUPPORTED_TYPE"
    assert by_op["Demo_core_rocq.missing_fn"]["instrument_status"] == "NOT_FOUND"
    assert by_op["Missing_mod.foo"]["instrument_status"] == "NOT_FOUND"

    # Original .mli untouched; _causal_orig created; runtime generated.
    assert (core_dir / "demo_core_rocq.mli").read_text(encoding="utf-8") == mli_text
    assert (core_dir / "demo_core_rocq_causal_orig.ml").read_text(encoding="utf-8") == ml_text
    assert (core_dir / "demo_core_rocq_causal_orig.mli").read_text(encoding="utf-8") == mli_text
    assert (core_dir / "verified_causal_rt_frama_c_demo.ml").is_file()
    wrapped_ml = (core_dir / "demo_core_rocq.ml").read_text(encoding="utf-8")
    assert "include Demo_core_rocq_causal_orig" in wrapped_ml
    assert "FRAMA_C_PERTURB_OP" in (core_dir / "verified_causal_rt_frama_c_demo.ml").read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# 4. --diff-against op selection (using a temporary git repository)
# ---------------------------------------------------------------------------


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True)


def _write_stage_ledger(repo: Path, stage_dir: str, mod_stem: str, ops: dict[str, str]) -> None:
    p = repo / "ledger" / "stages" / f"{stage_dir}.json"
    p.parent.mkdir(parents=True, exist_ok=True)
    data = {
        "dir": stage_dir,
        "operations": {
            "target": [f"{mod_stem}.ml"],
            "liveness": {
                "modules": [{"module": mod_stem}],
                "operations": {name: {"class": cls} for name, cls in ops.items()},
            },
        },
    }
    p.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")


def test_select_promoted_ops_from_git_ref(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "user.email", "test@example.invalid")

    (repo / "ledger").mkdir()
    (repo / "ledger" / "stages.toml").write_text(
        '[[stage]]\nnumber = 1\ndir = "alpha-verified"\ncore = "Alpha"\n'
        '[[stage]]\nnumber = 2\ndir = "beta-verified"\ncore = "Beta"\n',
        encoding="utf-8",
    )
    _write_stage_ledger(repo, "alpha-verified", "alpha_core_rocq", {"op_old": "A1", "op_new": "C"})
    _write_stage_ledger(repo, "beta-verified", "beta_core_rocq", {"op_b": "B"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "base")

    # Clean repo vs main -> 0 promotions.
    ops_none, meta_none = ca.select_promoted_ops_from_git_ref(repo, "main")
    assert ops_none == []
    assert meta_none["promoted_count"] == 0

    # Promote op_new (C -> A1) and op_b (B -> A2) on working tree.
    _write_stage_ledger(repo, "alpha-verified", "alpha_core_rocq", {"op_old": "A1", "op_new": "A1"})
    _write_stage_ledger(repo, "beta-verified", "beta_core_rocq", {"op_b": "A2"})

    ops_promoted, meta_promoted = ca.select_promoted_ops_from_git_ref(repo, "main")
    assert ops_promoted == ["Alpha_core_rocq.op_new", "Beta_core_rocq.op_b"]
    assert meta_promoted["promoted_count"] == 2

    with pytest.raises(ValueError):
        ca.select_promoted_ops_from_git_ref(repo, "nonexistent-ref-xyz")


# ---------------------------------------------------------------------------
# 5. Output normalization, diffing, stability masking, and classification
# ---------------------------------------------------------------------------


def test_normalize_output_strips_timings_and_tmpdirs_but_keeps_goals_and_alarms() -> None:
    raw1 = (
        "[wp] Proved goals:   12 / 12\n"
        "  Qed:            10  (0.12ms-1.5ms)\n"
        "  Alt-Ergo 2.6.2:  2  (14ms-42ms) (18)\n"
        "[wp] [Unknown] typed_tac_shift_props_ensures_2 (Tactic) (Qed 1ms)\n"
        "Prover Qed returns Valid\n"
        "[eva:alarm] /tmp/causal_run_abc123/test.c:5: assertion got status unknown.\n"
    )
    raw2 = (
        "[wp] Proved goals:   12 / 12\n"
        "  Qed:            10  (0.99ms-3ms)\n"
        "  Alt-Ergo 2.6.2:  2  (80ms-120ms) (18)\n"
        "[wp] [Unknown] typed_tac_shift_props_ensures_2 (Tactic) (Qed 2ms)\n"
        "Prover Qed returns Valid (1ms)\n"
        "[eva:alarm] /tmp/causal_run_zzz999/test.c:5: assertion got status unknown.\n"
    )
    assert ca.normalize_output(raw1) == ca.normalize_output(raw2)

    raw_changed_goals = raw1.replace("12 / 12", "11 / 12")
    assert ca.normalize_output(raw1) != ca.normalize_output(raw_changed_goals)
    raw_changed_status = raw1.replace("returns Valid", "returns Unknown")
    assert ca.normalize_output(raw1) != ca.normalize_output(raw_changed_status)


def test_diff_workload_results_and_stability_masks() -> None:
    base = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout="line1\nnonce=111\nProved goals: 4 / 4\n",
        stderr="",
        artifacts={"eacsl_out.c": "int main() { return 0; }\n"},
        calls={"M.f": (3, 0)},
    )
    # Identical result -> no diff.
    same = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout=base.stdout,
        stderr="",
        artifacts={"eacsl_out.c": "int main() { return 0; }\n"},
        calls={"M.f": (3, 3)},
    )
    assert not ca.diff_workload_results(base, same).changed

    # Artifact-only change (e.g., E-ACSL generated C code changed) -> detected!
    art_diff = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout=base.stdout,
        stderr="",
        artifacts={"eacsl_out.c": "int main() { return 1; }\n"},
        calls={"M.f": (3, 3)},
    )
    d_art = ca.diff_workload_results(base, art_diff)
    assert d_art.changed
    assert "artifact:eacsl_out.c" in d_art.channels

    # Exit code change -> detected!
    rc_diff = ca.WorkloadResult(
        workload_id="w1",
        exit_code=1,
        timed_out=False,
        stdout=base.stdout,
        stderr="",
        artifacts=base.artifacts,
        calls={"M.f": (3, 3)},
    )
    d_rc = ca.diff_workload_results(base, rc_diff)
    assert d_rc.changed
    assert "exit_code" in d_rc.channels

    # Nondeterminism mask ignores unstable nonce line while still catching real diffs.
    base2 = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout="line1\nnonce=222\nProved goals: 4 / 4\n",
        stderr="",
        artifacts=base.artifacts,
        calls={"M.f": (3, 0)},
    )
    masks = ca.compute_stability_masks(base, base2)
    pert_only_nonce = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout="line1\nnonce=333\nProved goals: 4 / 4\n",
        stderr="",
        artifacts=base.artifacts,
        calls={"M.f": (3, 3)},
    )
    assert ca.diff_workload_results(base, pert_only_nonce).changed
    assert not ca.diff_workload_results(base, pert_only_nonce, masks=masks).changed

    pert_real = ca.WorkloadResult(
        workload_id="w1",
        exit_code=0,
        timed_out=False,
        stdout="line1\nnonce=333\nProved goals: 3 / 4\n",
        stderr="",
        artifacts=base.artifacts,
        calls={"M.f": (3, 3)},
    )
    assert ca.diff_workload_results(base, pert_real, masks=masks).changed


def test_classify_op_and_summarize_results() -> None:
    assert ca.classify_op("INSTRUMENTED", 5, ["w1"]) == "CAUSAL"
    assert ca.classify_op("INSTRUMENTED", 5, []) == "CAUSALLY_DEAD"
    assert ca.classify_op("INSTRUMENTED", 0, []) == "NOT_INVOKED"
    assert ca.classify_op("UNSUPPORTED_TYPE", 3, []) == "UNSUPPORTED_TYPE"
    assert ca.classify_op("UNSUPPORTED_TYPE", 0, []) == "NOT_INVOKED"
    assert ca.classify_op("NOT_FOUND", 0, []) == "NOT_FOUND"

    pass_summary = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.h", "status": "UNSUPPORTED_TYPE"},
        ]
    )
    assert pass_summary["passed"] is True
    assert pass_summary["causal"] == 1
    assert pass_summary["causally_dead"] == 0
    assert pass_summary["not_invoked"] == 0
    assert pass_summary["not_found"] == 0
    assert pass_summary["unsupported_type"] == 1

    not_invoked_fail = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.g", "status": "NOT_INVOKED"},
        ]
    )
    assert not_invoked_fail["passed"] is False
    assert not_invoked_fail["not_invoked"] == 1

    not_invoked_allowed = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.g", "status": "NOT_INVOKED"},
        ],
        allow_not_invoked=True,
    )
    assert not_invoked_allowed["passed"] is True

    not_found_fail = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.missing", "status": "NOT_FOUND"},
        ],
        allow_not_invoked=True,
    )
    assert not_found_fail["passed"] is False
    assert not_found_fail["not_found"] == 1

    not_invoked_unsupported = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.adt_zero_calls", "status": ca.classify_op("UNSUPPORTED_TYPE", 0, [])},
        ]
    )
    assert not_invoked_unsupported["passed"] is False
    assert not_invoked_unsupported["not_invoked"] == 1
    assert not_invoked_unsupported["unsupported_type"] == 0

    fail_summary = ca.summarize_results(
        [
            {"op": "A.f", "status": "CAUSAL"},
            {"op": "A.dead", "status": "CAUSALLY_DEAD"},
        ]
    )
    assert fail_summary["passed"] is False
    assert fail_summary["causally_dead"] == 1


# ---------------------------------------------------------------------------
# 6. CLI zero-target fast path & exit code handling
# ---------------------------------------------------------------------------


def test_cli_zero_targets_writes_valid_report_and_exits_zero(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    fork = tmp_path / "fork"
    repo.mkdir()
    fork.mkdir()
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "user.email", "test@example.invalid")
    (repo / "ledger").mkdir()
    (repo / "ledger" / "stages.toml").write_text(
        '[[stage]]\nnumber = 1\ndir = "alpha-verified"\ncore = "Alpha"\n',
        encoding="utf-8",
    )
    _write_stage_ledger(repo, "alpha-verified", "alpha_core_rocq", {"op1": "A1"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "init")

    out_json = tmp_path / "out" / "report.json"
    rc = ca.main(["--fork", str(fork), "--repo", str(repo), "--diff-against", "main", "--out", str(out_json)])
    assert rc == 0
    report = json.loads(out_json.read_text(encoding="utf-8"))
    assert report["schema"] == ca.SCHEMA_VERSION
    assert report["summary"]["targets_total"] == 0
    assert report["summary"]["passed"] is True
    assert report["results"] == []


def test_cli_bad_op_and_missing_fork_exit_nonzero(tmp_path: Path) -> None:
    rc_missing = ca.main(["--fork", str(tmp_path / "does_not_exist"), "--ops", "M.f"])
    assert rc_missing == 2

    fork = tmp_path / "fork"
    fork.mkdir()
    rc_bad_op = ca.main(["--fork", str(fork), "--ops", "not_qualified"])
    assert rc_bad_op == 2


def test_run_workload_captures_eacsl_print_ocode_and_wp_print(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    cfile = tmp_path / "t.c"
    cfile.write_text("int main(void) { return 0; }\n", encoding="utf-8")
    seen_cmds: list[list[str]] = []

    def fake_run(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(cmd)
        if "-ocode" in cmd:
            out_file = Path(cmd[cmd.index("-ocode") + 1])
            out_file.write_text("/* generated eacsl */\n", encoding="utf-8")
        return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")

    monkeypatch.setattr(ca.subprocess, "run", fake_run)

    eacsl_spec = ca.WorkloadSpec(id="eacsl_test", cfile="t.c", cwd=".", args=("-e-acsl", "-machdep", "x86_64"))
    res_eacsl = ca.run_workload(tmp_path, eacsl_spec, perturb_op="Eacsl_core_rocq.api_in_cint")
    assert "-then-last" in seen_cmds[0]
    assert "-print" in seen_cmds[0]
    assert "-ocode" in seen_cmds[0]
    assert res_eacsl.artifacts["eacsl_out.c"] == "/* generated eacsl */\n"

    eacsl_existing_ocode = ca.WorkloadSpec(
        id="eacsl_existing_ocode",
        cfile="t.c",
        cwd=".",
        args=("-e-acsl", "-machdep", "x86_64"),
        post_args=("-then-last", "-ocode", "fixed_out.c"),
    )
    res_eacsl2 = ca.run_workload(tmp_path, eacsl_existing_ocode, perturb_op="")
    assert "-print" in seen_cmds[1]
    assert "-ocode" in seen_cmds[1]
    assert seen_cmds[1][seen_cmds[1].index("-ocode") + 1] != "fixed_out.c"
    assert res_eacsl2.artifacts["eacsl_out.c"] == "/* generated eacsl */\n"

    wp_spec = ca.WorkloadSpec(id="wp_test", cfile="t.c", cwd=".", args=("-wp", "-wp-prover", "qed"))
    ca.run_workload(tmp_path, wp_spec, perturb_op="")
    assert "-wp-print" in seen_cmds[2]


def test_container_run_triggers_tier2_and_flags_uninvoked_unsupported_type(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    meta_path = tmp_path / "meta.json"
    out_path = tmp_path / "out.json"
    meta_path.write_text(
        json.dumps(
            {
                "instrumented_modules": ["src/demo_core_rocq"],
                "ops": [
                    {
                        "op": "Demo_core_rocq.api_adt_hit_t2",
                        "instrument_status": "UNSUPPORTED_TYPE",
                        "reason": "unsupported ADT return type",
                        "locations": ["src/demo_core_rocq.mli"],
                    },
                    {
                        "op": "Demo_core_rocq.api_adt_never_hit",
                        "instrument_status": "UNSUPPORTED_TYPE",
                        "reason": "unsupported ADT return type",
                        "locations": ["src/demo_core_rocq.mli"],
                    },
                ],
            }
        ),
        encoding="utf-8",
    )

    t1 = [ca.WorkloadSpec(id="t1/w1", cfile="w1.c", cwd=".", args=("-eva",), tier=1)]
    t2 = [ca.WorkloadSpec(id="t2/w2", cfile="w2.c", cwd=".", args=("-wp",), tier=2)]
    monkeypatch.setattr(ca, "discover_workloads", lambda _root: (t1, t2))

    ran_wids: list[str] = []

    def fake_run_workload(_root: Path, spec: ca.WorkloadSpec, perturb_op: str = "") -> ca.WorkloadResult:
        assert perturb_op == ""
        ran_wids.append(spec.id)
        calls = {"Demo_core_rocq.api_adt_hit_t2": (2, 0)} if spec.id == "t2/w2" else {}
        return ca.WorkloadResult(
            workload_id=spec.id,
            exit_code=0,
            timed_out=False,
            stdout="ok\n",
            stderr="",
            artifacts={},
            calls=calls,
        )

    monkeypatch.setattr(ca, "run_workload", fake_run_workload)
    rc = ca._container_run(
        tmp_path, meta_path, out_path, jobs=1, all_workloads=False, early_stop=True, workload_filter=""
    )
    assert rc == 0
    assert ran_wids == ["t1/w1", "t2/w2"]

    payload = json.loads(out_path.read_text(encoding="utf-8"))
    assert payload["tier2_workloads_run"] == 1
    by_op = {r["op"]: r for r in payload["results"]}
    assert by_op["Demo_core_rocq.api_adt_hit_t2"]["status"] == "UNSUPPORTED_TYPE"
    assert by_op["Demo_core_rocq.api_adt_hit_t2"]["baseline_calls"] == 2
    assert by_op["Demo_core_rocq.api_adt_never_hit"]["status"] == "NOT_INVOKED"
    assert by_op["Demo_core_rocq.api_adt_never_hit"]["baseline_calls"] == 0
    summary = ca.summarize_results(payload["results"])
    assert summary["passed"] is False
    assert summary["not_invoked"] == 1
    assert summary["unsupported_type"] == 1
