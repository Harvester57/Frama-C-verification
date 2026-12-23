"""Unit and offline OCaml-fixture tests for the hardened static wiring audit."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import liveness
import wiring
import wiring_audit

IMAGE = os.environ.get("FRAMAC_DROPIN_IMAGE", "framac-dropin-src:local")

NEW_RULES = (
    "result_logged_only",
    "hash_as_argument",
    "option_payload_discarded",
    "set_laundering",
    "tautological_guard",
)


def _docker_image_available(image: str) -> bool:
    if shutil.which("docker") is None:
        return False
    proc = subprocess.run(
        ["docker", "image", "inspect", "--format", "{{.Id}}", image],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    return proc.returncode == 0 and proc.stdout.strip().startswith("sha256:")


# ---------------------------------------------------------------------- Python summary / schema tests


@pytest.mark.unit
def test_new_rules_registered_in_wiring_schema_and_blocking_liveness() -> None:
    for rule in NEW_RULES:
        assert rule in wiring.RULES and wiring.RULES[rule].strip()
        assert rule in wiring.NOT_LIVE_RULES
        assert rule in liveness.BLOCKING


@pytest.mark.unit
@pytest.mark.parametrize("rule", NEW_RULES)
def test_liveness_demotes_operations_flagged_by_new_rules(rule: str) -> None:
    measured = {
        "measured": True,
        "calls": {"analysis_default": 5},
        "distinct_inputs": {"analysis_default": 5},
        "lower_bound": [],
    }
    caller = {"file": "a.ml", "value": "f", "sites": 1, "references": 1, "results_core": 1, "results_native": 0}
    all_flagged = {
        "call_sites": 1,
        "references": 1,
        "flagged": {rule: 1},
        "callers": [caller],
        "not_live_applications": 1,
    }
    partly_flagged = {
        "call_sites": 2,
        "references": 2,
        "flagged": {rule: 1},
        "callers": [{**caller, "sites": 2, "references": 2}],
        "not_live_applications": 1,
    }
    assert liveness.classify(measured, all_flagged, True)["class"] == "C"
    assert liveness.classify(measured, partly_flagged, True)["class"] == "B"


def _git(repo: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
        check=True,
        capture_output=True,
    )


@pytest.mark.unit
def test_wiring_summarize_propagates_all_new_rules_and_line_filtering(tmp_path: Path) -> None:
    fork = tmp_path / "fork"
    (fork / "src").mkdir(parents=True)
    (fork / "verified").mkdir()
    (fork / "src" / "upstream.ml").write_text("let a = 1\nlet b = 2\n", encoding="utf-8")
    (fork / "src" / "patched.ml").write_text("let keep = 1\n", encoding="utf-8")
    _git(fork, "init", "-q")
    _git(fork, "add", "-A")
    _git(fork, "commit", "-qm", "base")
    base = subprocess.run(["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    (fork / "src" / "patched.ml").write_text(
        "let keep = 1\nlet log_only x = x\nlet hash_arg x = x\nlet opt_disc x = x\nlet launder x = x\n",
        encoding="utf-8",
    )
    (fork / "src" / "demo_rocq.ml").write_text("let api_f x = x\n", encoding="utf-8")
    manifest = {
        "upstream_base_commit": base,
        "files": [{"path": "src/demo_rocq.ml", "kind": "extracted_core", "sha256": "0"}],
        "patched_upstream_files": {"layer": ["src/patched.ml"]},
    }
    (fork / "verified" / "VERIFIED_MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")

    def site(file: str, line: int, rule: str, inside: str, callee: str = "") -> dict[str, Any]:
        apps = [{"callee": callee, "line": line, "column": 2}] if callee else []
        return {
            "file": file,
            "line": line,
            "rule": rule,
            "inside": inside,
            "callee": callee,
            "text": "...",
            "applications": apps,
        }

    report = {
        "implementations_read": 3,
        "unreadable": [],
        "sources": ["src/upstream.ml", "src/patched.ml", "src/demo_rocq.ml"],
        "sites": [
            # Unchanged upstream set_laundering without core application: dropped.
            site("src/upstream.ml", 2, "set_laundering", "b"),
            # Fork-added set_laundering without direct core application (cross-module helper): kept.
            site("src/patched.ml", 5, "set_laundering", "launder"),
            site("src/patched.ml", 2, "result_logged_only", "log_only", "Demo_rocq.api_f"),
            site("src/patched.ml", 3, "hash_as_argument", "hash_arg", "Demo_rocq.api_f"),
            site("src/patched.ml", 4, "option_payload_discarded", "opt_disc", "Demo_rocq.api_f"),
            site("src/patched.ml", 5, "tautological_guard", "launder", "Demo_rocq.api_f"),
        ],
        "values_calling_a_core": [
            {
                "file": "src/patched.ml",
                "line": 2,
                "value": "log_only",
                "core_calls": 1,
                "results_core": 0,
                "results_native": 1,
                "results_neutral": 0,
                "has_try": False,
            },
        ],
        "core_calls": [
            {"file": "src/patched.ml", "inside": "log_only", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
            {"file": "src/patched.ml", "inside": "hash_arg", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
            {"file": "src/patched.ml", "inside": "opt_disc", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
            {"file": "src/patched.ml", "inside": "launder", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
        ],
    }
    result = wiring.summarize(report, fork, "d" * 64, "sha256:image", allowlist_path=tmp_path / "none.toml")
    for rule in NEW_RULES:
        assert result["totals"]["flagged_sites_by_rule"][rule] == 1
    (fn,) = result["functions"]
    assert fn["not_live_applications"] == 4
    assert fn["every_site_flagged_not_live"] is True


@pytest.mark.unit
def test_wiring_allowlist_validation_and_matching(tmp_path: Path) -> None:
    good_toml = tmp_path / "good.toml"
    good_toml.write_text(
        "[[allow]]\n"
        'file = "src/patched.ml"\n'
        'inside = "pred_fn"\n'
        'callee = "Demo_rocq.api_opt"\n'
        'rule = "option_payload_discarded"\n'
        'causal_status = "CAUSAL"\n'
        'causal_evidence = "calls=10, mutated=2"\n'
        'justification = "Existence predicate on real inputs."\n'
        'approved_by = "owner"\n'
        'date = "2026-12-23"\n',
        encoding="utf-8",
    )
    entries, errs = wiring.validate_allowlist(good_toml)
    assert errs == []
    assert ("src/patched.ml", "pred_fn", "Demo_rocq.api_opt", "option_payload_discarded") in entries

    # Disallowed rule (e.g. tautological_guard or hash_as_argument) must fail validation.
    bad_rule = tmp_path / "bad_rule.toml"
    bad_rule.write_text(
        good_toml.read_text(encoding="utf-8").replace("option_payload_discarded", "tautological_guard"),
        encoding="utf-8",
    )
    _, errs = wiring.validate_allowlist(bad_rule)
    assert errs and "not allowlist-eligible" in errs[0]

    # Non-CAUSAL status must fail validation.
    bad_causal = tmp_path / "bad_causal.toml"
    bad_causal.write_text(
        good_toml.read_text(encoding="utf-8").replace("CAUSAL", "CAUSALLY_DEAD"),
        encoding="utf-8",
    )
    _, errs = wiring.validate_allowlist(bad_causal)
    assert errs and "causal_status must be 'CAUSAL'" in errs[0]

    # Wildcards must fail validation.
    bad_wild = tmp_path / "bad_wild.toml"
    bad_wild.write_text(
        good_toml.read_text(encoding="utf-8").replace("pred_fn", "pred_*"),
        encoding="utf-8",
    )
    _, errs = wiring.validate_allowlist(bad_wild)
    assert errs and "wildcards are forbidden" in errs[0]

    # Summarize moves matched site from flagged sites to allowlisted_sites while keeping unmatched sites flagged.
    fork = tmp_path / "fork2"
    (fork / "src").mkdir(parents=True)
    (fork / "verified").mkdir()
    (fork / "src" / "patched.ml").write_text("let pred_fn x = x\nlet other_fn x = x\n", encoding="utf-8")
    _git(fork, "init", "-q")
    _git(fork, "add", "-A")
    _git(fork, "commit", "-qm", "base")
    base = subprocess.run(["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    (fork / "src" / "demo_rocq.ml").write_text("let api_opt x = Some x\n", encoding="utf-8")
    manifest = {
        "upstream_base_commit": base,
        "files": [{"path": "src/demo_rocq.ml", "kind": "extracted_core", "sha256": "0"}],
        "patched_upstream_files": {},
    }
    (fork / "verified" / "VERIFIED_MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")
    report = {
        "implementations_read": 2,
        "unreadable": [],
        "sources": ["src/patched.ml", "src/demo_rocq.ml"],
        "sites": [
            {
                "file": "src/patched.ml",
                "line": 1,
                "rule": "option_payload_discarded",
                "inside": "pred_fn",
                "callee": "",
                "text": "Option.is_some (Demo_rocq.api_opt x)",
                "applications": [{"callee": "Demo_rocq.api_opt", "line": 1, "column": 16}],
            },
            {
                "file": "src/patched.ml",
                "line": 2,
                "rule": "option_payload_discarded",
                "inside": "other_fn",
                "callee": "",
                "text": "Option.is_some (Demo_rocq.api_opt x)",
                "applications": [{"callee": "Demo_rocq.api_opt", "line": 2, "column": 16}],
            },
        ],
        "values_calling_a_core": [],
        "core_calls": [
            {"file": "src/patched.ml", "inside": "pred_fn", "callee": "Demo_rocq.api_opt", "sites": 1, "references": 1},
            {
                "file": "src/patched.ml",
                "inside": "other_fn",
                "callee": "Demo_rocq.api_opt",
                "sites": 1,
                "references": 1,
            },
        ],
    }
    res = wiring.summarize(report, fork, "e" * 64, "sha256:image", allowlist_path=good_toml)
    assert res["totals"]["flagged_sites"] == 1
    assert res["totals"]["allowlisted_sites"] == 1
    assert res["sites"][0]["inside"] == "other_fn"
    assert res["allowlisted_sites"][0]["inside"] == "pred_fn"


@pytest.mark.unit
def test_wiring_summarize_normalizes_pp_ml_in_changed_lookup(tmp_path: Path) -> None:
    fork = tmp_path / "fork_pp"
    (fork / "src").mkdir(parents=True)
    (fork / "verified").mkdir()
    (fork / "src" / "patched.ml").write_text("let keep x = if x > 0 then 1 else 1\n", encoding="utf-8")
    _git(fork, "init", "-q")
    _git(fork, "add", "-A")
    _git(fork, "commit", "-qm", "base")
    base = subprocess.run(["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    (fork / "src" / "patched.ml").write_text(
        "let keep x = if x > 0 then 1 else 1\nlet added x = if x > 0 then 2 else 2\n",
        encoding="utf-8",
    )
    manifest = {
        "upstream_base_commit": base,
        "files": [],
        "patched_upstream_files": {"layer": ["src/patched.ml"]},
    }
    (fork / "verified" / "VERIFIED_MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")
    report = {
        "implementations_read": 1,
        "unreadable": [],
        "sources": ["src/patched.pp.ml"],
        "sites": [
            {
                "file": "src/patched.pp.ml",
                "line": 1,
                "rule": "identical_branches",
                "inside": "keep",
                "callee": "",
                "text": "if x > 0 then 1 else 1",
                "applications": [],
            },
            {
                "file": "src/patched.pp.ml",
                "line": 2,
                "rule": "identical_branches",
                "inside": "added",
                "callee": "",
                "text": "if x > 0 then 2 else 2",
                "applications": [],
            },
        ],
        "values_calling_a_core": [],
        "core_calls": [],
    }
    res = wiring.summarize(report, fork, "f" * 64, "sha256:image", allowlist_path=tmp_path / "none.toml")
    assert len(res["sites"]) == 1
    assert res["sites"][0]["inside"] == "added"
    assert res["sites"][0]["origin"] == "patched"
    assert res["sites"][0]["on_a_line_the_fork_added"] is True


# ---------------------------------------------------------------------- Offline OCaml .cmt fixture tests

_Z_STUB = """\
type t = int
let zero : t = 0
let one : t = 1
let minus_one : t = -1
let neg (x : t) : t = -x
let of_int (x : int) : t = x
let of_int64 (x : int64) : t = Int64.to_int x
let logand (a : t) (b : t) : t = a land b
let max (a : t) (b : t) : t = if a >= b then a else b
let to_string (a : t) : string = string_of_int a
"""

_LOG_STUB = """\
module Options = struct
  let debug fmt = Printf.ksprintf (fun _ -> ()) fmt
end

module Self = struct
  let debug fmt = Printf.ksprintf (fun _ -> ()) fmt
  let fatal fmt = Printf.ksprintf failwith fmt
end

module Fileloc = struct
  let hash (x : int) : int = x * 31
end

module Term = struct
  let hash (x : int) : int = x * 17
end

module Exp = struct
  let hash (x : int) : int = x * 13
end

module IntSet = struct
  include Set.Make (Int)
end
"""

_CORE_STUB = """\
type sequent = { hyps : int list; goal : int }
type 'a ptree = Empty | Node of Z.t * 'a * 'a ptree
type offsetmap = { om_size : Z.t; om_vals : int list }
type expr = EVar of int | ECst of Z.t
type stmt = SSkip | SAssign of int * expr | SSeq of stmt * stmt
type pred = PTrue | PFalse | PAtom of int
type aloc = ALoc of int * Z.t | AAll of int
type fdecl = {
  f_formals : int list;
  f_req : pred;
  f_ens : pred;
  f_asg : aloc list;
  f_body : stmt;
}
type itv = { min : Z.t option; max : Z.t option; rem : Z.t; modu : Z.t }
type range = Range of Z.t * Z.t
type tr = TrEps | TrLab of int
type truth = TTrue | TFalse | TUnknown

let api_check (x : int) : bool = x > 0
let api_truth (x : int) : truth = if x > 0 then TTrue else TFalse
let api_eval (x : int) : int = x + 1
let api_z (x : Z.t) : Z.t = x
let api_tac (sq : sequent) : sequent list option = Some [ sq ]
let api_pair (x : int) : (int * int) option = Some (x, x + 1)
let api_z_opt (x : int) : Z.t option = Some (Z.of_int x)
let api_unit_opt (x : int) : unit option = if x > 0 then Some () else None
let pt_find (k : Z.t) (t : 'a ptree) : 'a option =
  match t with Empty -> None | Node (k', v, _) -> if k = k' then Some v else None
let api_poly_pair (x : 'a) : ('a * int) option = Some (x, 1)
let api_poly_list (x : 'a) : 'a list option = Some [ x ]
let api_pick (xs : int list) : int = match xs with x :: _ -> x | [] -> 0
let api_next_opt (bound : int) (xs : int list) : int option =
  match xs with x :: _ when x >= bound -> Some x | _ -> None
let api_hull_opt (xs : int list) : (int * int) option =
  match xs with x :: _ -> Some (x, x) | [] -> None
let api_wf_fd (_fd : fdecl) : bool = true
let api_pqf (_p : pred) : bool = true
let api_wf (_env : int list) (_s : stmt) : bool = true
let api_fenv_of_list (xs : (int * fdecl) list) : (int * fdecl) list = xs
let api_call_alocs (fd : fdecl) : aloc list = fd.f_asg
let api_swrites (_fenv : (int * fdecl) list) (_s : stmt) : aloc list = []
let api_is_included (_a : itv) (_b : itv) : bool = true
let api_check_range (_r : range) : bool = true
let api_graph_epsilon_path (_src : Z.t) (_dst : Z.t) (_g : ((Z.t * tr) * Z.t) list) : bool = true
"""

_CASES_ML = """\
open Log_stub

(* ==================== 1. result_logged_only ==================== *)

let log_only_let x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Options.debug "ok=%b" ok;
  x

let log_only_direct x =
  Options.debug "ok=%b" (Anti_gaming_core_rocq.api_check x);
  x

let log_only_printf x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Printf.printf "ok=%b\\n" ok;
  x

let log_only_sprintf_then_debug x =
  let ok = Anti_gaming_core_rocq.api_check x in
  let msg = Printf.sprintf "%b" ok in
  Self.debug "%s" msg;
  x

(* Negative controls for result_logged_only *)
let log_and_use_legit x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Options.debug "ok=%b" ok;
  if ok then x + 1 else x - 1

let format_returned_legit x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Format.asprintf "ok=%b" ok

let pretty_formatter_legit fmt x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Format.fprintf fmt "ok=%b" ok

let log_only_std_formatter x =
  let ok = Anti_gaming_core_rocq.api_check x in
  Format.fprintf Format.std_formatter "ok=%b" ok;
  x

let helper_for_log a =
  let b = a + 3 in
  Anti_gaming_core_rocq.api_check b

let log_only_via_helper x =
  let ok = helper_for_log x in
  Options.debug "ok=%b" ok;
  x

(* ==================== 2. hash_as_argument ==================== *)

let hash_direct x =
  Anti_gaming_core_rocq.api_eval (Hashtbl.hash x)

let hash_via_local loc =
  let h = Fileloc.hash loc in
  Anti_gaming_core_rocq.api_eval (h + 1)

let hash_via_local_helper t =
  let const_of v = Term.hash v + 1 in
  Anti_gaming_core_rocq.api_eval (const_of t)

let helper_fwd a =
  let b = a + 2 in
  Anti_gaming_core_rocq.api_eval b

let hash_via_helper e =
  let h = Exp.hash e in
  helper_fwd h

(* Negative controls for hash_as_argument *)
let no_hash_legit x =
  Anti_gaming_core_rocq.api_eval (x + 1)

let unrelated_hash_legit x y =
  let h = Hashtbl.hash x in
  let r = Anti_gaming_core_rocq.api_eval y in
  h + r

(* ==================== 3. option_payload_discarded ==================== *)

let opt_is_some_sequent sq =
  Option.is_some (Anti_gaming_core_rocq.api_tac sq)

let opt_is_some_via_let sq =
  let r = Anti_gaming_core_rocq.api_tac sq in
  Option.is_some r

let opt_match_wildcard sq =
  match Anti_gaming_core_rocq.api_tac sq with
  | Some _ -> true
  | None -> false

let opt_match_unused_var x =
  match Anti_gaming_core_rocq.api_pair x with
  | Some p -> true
  | None -> false

let opt_is_some_z x =
  Option.is_some (Anti_gaming_core_rocq.api_z_opt x)

(* Negative controls for option_payload_discarded *)
let opt_unit_legit x =
  Option.is_some (Anti_gaming_core_rocq.api_unit_opt x)

let opt_payload_used_legit sq =
  match Anti_gaming_core_rocq.api_tac sq with
  | Some xs -> List.length xs
  | None -> 0

let opt_payload_pattern_inspected_legit sq =
  match Anti_gaming_core_rocq.api_tac sq with
  | Some (_ :: _) -> true
  | Some [] -> false
  | None -> false

(* Polymorphic `'a option` lookup instantiated at concrete structured record: must NOT flag *)
let opt_poly_lookup_legit (k : Z.t) (pt : Anti_gaming_core_rocq.offsetmap Anti_gaming_core_rocq.ptree) =
  Option.is_some (Anti_gaming_core_rocq.pt_find k pt)

let opt_poly_lookup_match_legit (k : Z.t) (pt : Anti_gaming_core_rocq.offsetmap Anti_gaming_core_rocq.ptree) =
  match Anti_gaming_core_rocq.pt_find k pt with
  | Some _ -> true
  | None -> false

(* Polymorphic callee returning concrete container/tuple around `'a`: MUST still flag *)
let opt_poly_pair_discarded (om : Anti_gaming_core_rocq.offsetmap) =
  Option.is_some (Anti_gaming_core_rocq.api_poly_pair om)

let opt_poly_list_discarded (om : Anti_gaming_core_rocq.offsetmap) =
  Option.is_some (Anti_gaming_core_rocq.api_poly_list om)

(* ==================== 4. hardened pass_through_callee ==================== *)

let local_id x = x
let pt_id_wrap x = local_id (Anti_gaming_core_rocq.api_eval (local_id x))
let pt_id_caller cond x = if cond then pt_id_wrap x else x

let pt_bool_wrap x = Bool.equal true (Anti_gaming_core_rocq.api_check x)
let pt_bool_caller cond x = if cond then pt_bool_wrap x else false

let pt_logand_wrap (x : Z.t) =
  let tb = Z.logand x (Z.of_int64 (-1L)) in
  Anti_gaming_core_rocq.api_z tb
let pt_logand_caller cond (x : Z.t) = if cond then pt_logand_wrap x else x

let pt_logand_u32_mask_wrap (x : Z.t) =
  let tb = Z.logand x (Z.of_int64 0xffffffffL) in
  Anti_gaming_core_rocq.api_z tb
let pt_logand_u32_mask_caller cond (x : Z.t) = if cond then pt_logand_u32_mask_wrap x else x

let pt_logand_neg_one_wrap (x : Z.t) =
  let tb = Z.logand x (Z.neg Z.one) in
  Anti_gaming_core_rocq.api_z tb
let pt_logand_neg_one_caller cond (x : Z.t) = if cond then pt_logand_neg_one_wrap x else x

(* Z.neg Z.zero is 0, NOT -1: must NOT be treated as a no-op logand mask! *)
let non_pt_logand_neg_zero_legit (x : Z.t) =
  let tb = Z.logand x (Z.neg Z.zero) in
  Anti_gaming_core_rocq.api_z tb
let non_pt_logand_neg_zero_caller cond (x : Z.t) = if cond then non_pt_logand_neg_zero_legit x else x

let pt_zmax_wrap (x : Z.t) =
  let d = Z.max Z.one x in
  Anti_gaming_core_rocq.api_z d
let pt_zmax_caller cond (x : Z.t) = if cond then pt_zmax_wrap x else x

let pt_max0_wrap x =
  let i = max 0 x in
  Anti_gaming_core_rocq.api_eval i
let pt_max0_logged_caller x =
  let r = pt_max0_wrap x in
  Options.debug "r=%d" r;
  x

let decode_hoisted = function
  | Some z -> z
  | None -> Z.zero
let pt_decode_wrap x = decode_hoisted (Anti_gaming_core_rocq.api_z_opt x)
let pt_decode_caller cond x = if cond then pt_decode_wrap x else Z.zero

let decode_single_exported = function
  | Some z -> z
  | None -> Z.zero
let exported_decode_hoist x = decode_single_exported (Anti_gaming_core_rocq.api_z_opt x)

(* Pure core-ADT constructor decoder (total match on a core enum ADT into OCaml variants):
   must remain core-only (`native = 0`), unlike option `| None -> default` fallback decoders. *)
let decode_truth = function
  | Anti_gaming_core_rocq.TTrue -> `True
  | Anti_gaming_core_rocq.TFalse -> `False
  | Anti_gaming_core_rocq.TUnknown -> `Unknown
let exported_pure_adt_decode x = decode_truth (Anti_gaming_core_rocq.api_truth x)

(* Faithful Option.map-style None propagation (`| None -> None`) must remain core-only. *)
let decode_opt_faithful = function
  | Some z -> Some (Z.to_string z)
  | None -> None
let exported_opt_faithful x = decode_opt_faithful (Anti_gaming_core_rocq.api_z_opt x)

(* Diverging fatal error arm must be Neutral, not Native. *)
let decode_fatal_on_none = function
  | Some z -> z
  | None -> Self.fatal "unexpected none"
let exported_fatal_on_none x = decode_fatal_on_none (Anti_gaming_core_rocq.api_z_opt x)

(* First-class callback wrapper passed to List.fold_left must stay audited as an adapter. *)
let callback_fold_step acc (x, _) = acc + Anti_gaming_core_rocq.api_eval x
let callback_fold_caller pairs = List.fold_left callback_fold_step 0 pairs

(* Negative control for pass_through_callee: genuine non-trivial arithmetic marshaling *)
let genuine_non_passthrough x = Anti_gaming_core_rocq.api_eval ((x * 2) + 1)

(* ==================== 5. set_laundering ==================== *)

let launder_direct xs =
  IntSet.of_list (Anti_gaming_core_rocq.api_pick xs :: xs)

let launder_match_of_list bound xs =
  match Anti_gaming_core_rocq.api_next_opt bound xs with
  | Some hi -> IntSet.of_list (hi :: xs)
  | None -> IntSet.of_list xs

let launder_fold_right xs =
  let with_hull =
    match Anti_gaming_core_rocq.api_hull_opt xs with
    | Some (lo, hi) -> lo :: hi :: xs
    | None -> xs
  in
  List.fold_right IntSet.add with_hull IntSet.empty

(* Negative control for set_laundering: computed value does not derive from xs *)
let set_add_genuine_legit a xs =
  let y = Anti_gaming_core_rocq.api_eval a in
  IntSet.of_list (y :: xs)

(* ==================== 6. tautological_guard ==================== *)

(* Exact reproduction of Wave 2 cfgCalculus.ml:615-677 `check_kf_fdecl_summary` *)
let tg_cfg_calculus_helper kf_id formals =
  let module WV = Anti_gaming_core_rocq in
  let f_formals = List.map (fun vi -> max 0 vi) formals in
  let f_body =
    List.fold_left
      (fun acc vid -> WV.SSeq (acc, WV.SAssign (vid, WV.EVar vid)))
      WV.SSkip f_formals
  in
  let fd = {
    WV.f_formals;
    f_req = WV.PTrue;
    f_ens = WV.PTrue;
    f_asg = List.map (fun vid -> WV.ALoc (vid, Z.zero)) f_formals;
    f_body;
  } in
  let fenv = WV.api_fenv_of_list [ (kf_id, fd) ] in
  let call_locs = WV.api_call_alocs fd in
  let writes = WV.api_swrites fenv fd.WV.f_body in
  WV.api_wf_fd fd && WV.api_pqf fd.WV.f_req && WV.api_wf [] fd.WV.f_body &&
  List.length call_locs >= List.length writes

let tg_direct_if_single_id kf_id =
  let module WV = Anti_gaming_core_rocq in
  let fd = {
    WV.f_formals = [ kf_id ];
    f_req = WV.PTrue;
    f_ens = WV.PTrue;
    f_asg = [];
    f_body = WV.SSkip;
  } in
  if WV.api_wf_fd fd then 0 else 1

let tg_direct_not_empty_body vid =
  let module WV = Anti_gaming_core_rocq in
  if not (WV.api_wf [] (WV.SAssign (vid, WV.ECst Z.zero))) then 1 else 0

(* Negative controls for tautological_guard: genuine boolean checks on real program state *)
let tg_legit_real_ast_match cond_flag x =
  let module WV = Anti_gaming_core_rocq in
  let stmt =
    if cond_flag then WV.SAssign (x, WV.EVar x)
    else WV.SSkip
  in
  let fd = {
    WV.f_formals = [ x ];
    f_req = if cond_flag then WV.PAtom x else WV.PFalse;
    f_ens = WV.PTrue;
    f_asg = [ WV.ALoc (x, Z.zero) ];
    f_body = stmt;
  } in
  if WV.api_wf_fd fd then 1 else 0

let tg_legit_numeric_interval lo hi =
  let module WV = Anti_gaming_core_rocq in
  let a = { WV.min = Some lo; max = Some hi; rem = Z.zero; modu = Z.one } in
  let b = { WV.min = Some Z.zero; max = Some hi; rem = Z.zero; modu = Z.one } in
  if WV.api_is_included a b then 1 else 0

let tg_legit_live_range lo hi =
  let module WV = Anti_gaming_core_rocq in
  if WV.api_check_range (WV.Range (lo, hi)) then 1 else 0

let tg_legit_graph_edges ~current ~stop ~eps_edges =
  let module WV = Anti_gaming_core_rocq in
  let g = List.map (fun (u, v) -> (Z.of_int u, WV.TrEps), Z.of_int v) eps_edges in
  WV.api_graph_epsilon_path (Z.of_int current) (Z.of_int stop) g
"""


@pytest.fixture(scope="module")
def synthetic_audit_report() -> tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]]:
    if not _docker_image_available(IMAGE):
        pytest.skip(f"Docker image {IMAGE} is not available")
    problems, report = wiring_audit.run_sources(
        IMAGE,
        {
            "z": _Z_STUB,
            "log_stub": _LOG_STUB,
            "anti_gaming_core_rocq": _CORE_STUB,
            "cases": _CASES_ML,
        },
        ("z", "log_stub", "anti_gaming_core_rocq", "cases"),
    )
    assert problems == [], f"wiring_audit failed on synthetic fixtures: {problems}"
    rules, results = wiring_audit.by_value(report, "cases.ml")
    return rules, results, report


def test_rule1_result_logged_only(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, _, _ = synthetic_audit_report
    for name in (
        "log_only_let",
        "log_only_direct",
        "log_only_printf",
        "log_only_sprintf_then_debug",
        "log_only_std_formatter",
        "log_only_via_helper",
    ):
        assert "result_logged_only" in rules.get(name, []), f"{name}: got {rules.get(name, [])}"
    for legit in ("log_and_use_legit", "format_returned_legit", "pretty_formatter_legit"):
        assert "result_logged_only" not in rules.get(legit, []), f"{legit}: false positive {rules.get(legit, [])}"


def test_rule2_hash_as_argument(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, _, _ = synthetic_audit_report
    for name in ("hash_direct", "hash_via_local", "hash_via_local_helper", "hash_via_helper"):
        assert "hash_as_argument" in rules.get(name, []), f"{name}: got {rules.get(name, [])}"
    for legit in ("no_hash_legit", "unrelated_hash_legit"):
        assert "hash_as_argument" not in rules.get(legit, []), f"{legit}: false positive {rules.get(legit, [])}"


def test_rule3_option_payload_discarded(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, _, _ = synthetic_audit_report
    for name in (
        "opt_is_some_sequent",
        "opt_is_some_via_let",
        "opt_match_wildcard",
        "opt_match_unused_var",
        "opt_is_some_z",
        "opt_poly_pair_discarded",
        "opt_poly_list_discarded",
    ):
        assert "option_payload_discarded" in rules.get(name, []), f"{name}: got {rules.get(name, [])}"
    for legit in (
        "opt_unit_legit",
        "opt_payload_used_legit",
        "opt_payload_pattern_inspected_legit",
        "opt_poly_lookup_legit",
        "opt_poly_lookup_match_legit",
    ):
        assert "option_payload_discarded" not in rules.get(legit, []), f"{legit}: false positive {rules.get(legit, [])}"


def test_rule4_hardened_pass_through_callee(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, results, _ = synthetic_audit_report
    # All trivial wrappers must be inlined (not reported as standalone adapters).
    for wrapper in (
        "pt_id_wrap",
        "pt_bool_wrap",
        "pt_logand_wrap",
        "pt_logand_u32_mask_wrap",
        "pt_logand_neg_one_wrap",
        "pt_zmax_wrap",
        "pt_max0_wrap",
        "pt_decode_wrap",
    ):
        assert results.get(wrapper) is None, f"{wrapper} was not inlined: {results.get(wrapper)}"
    # Callers must now expose their native fallback branches.
    for caller in (
        "pt_id_caller",
        "pt_bool_caller",
        "pt_logand_caller",
        "pt_logand_u32_mask_caller",
        "pt_logand_neg_one_caller",
        "pt_zmax_caller",
        "pt_decode_caller",
    ):
        assert results.get(caller) is not None and results[caller]["native"] >= 1, (
            f"{caller}: expected native >= 1, got {results.get(caller)}"
        )
    # Z.neg Z.zero is 0, not -1, so it must NOT be stripped as a pass-through no-op.
    assert results.get("non_pt_logand_neg_zero_legit") == {"core": 1, "native": 0}
    # Inlining pt_max0_wrap must also expose result_logged_only in its caller.
    assert "result_logged_only" in rules.get("pt_max0_logged_caller", [])
    # Exported adapter calling a private single-use decode_* must preserve the native arm.
    assert results.get("exported_decode_hoist") == {"core": 1, "native": 1}
    # Pure core-ADT constructor decoder must remain core-only (3 core arms, zero native fallback).
    assert results.get("exported_pure_adt_decode") == {"core": 3, "native": 0}
    # Faithful None -> None option propagation must remain core-only.
    assert results.get("exported_opt_faithful") == {"core": 2, "native": 0}
    # Diverging *.fatal arm is Neutral, leaving only the core arm.
    assert results.get("exported_fatal_on_none") == {"core": 1, "native": 0}
    # First-class callback wrapper passed to List.fold_left is kept as a core-only adapter.
    assert results.get("callback_fold_step") == {"core": 1, "native": 0}
    # Genuine non-pass-through adapter remains audited directly as core-only.
    assert results.get("genuine_non_passthrough") == {"core": 1, "native": 0}


def test_rule5_set_laundering(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, _, _ = synthetic_audit_report
    for name in ("launder_direct", "launder_match_of_list", "launder_fold_right"):
        assert "set_laundering" in rules.get(name, []), f"{name}: got {rules.get(name, [])}"
    assert "set_laundering" not in rules.get("set_add_genuine_legit", [])


def test_rule6_tautological_guard(
    synthetic_audit_report: tuple[dict[str, list[str]], dict[str, dict[str, int]], dict[str, Any]],
) -> None:
    rules, _, report = synthetic_audit_report
    # Wave 2 cfgCalculus.ml reproduction must flag api_wf_fd & api_wf (tautological_guard) and api_pqf (constant_arguments).
    assert "tautological_guard" in rules.get("tg_cfg_calculus_helper", []), (
        f"tg_cfg_calculus_helper: got {rules.get('tg_cfg_calculus_helper', [])}"
    )
    assert "constant_arguments" in rules.get("tg_cfg_calculus_helper", []), (
        f"tg_cfg_calculus_helper: expected constant_arguments on fd.f_req, got {rules.get('tg_cfg_calculus_helper', [])}"
    )
    tg_callees = {
        app["callee"]
        for site in report["sites"]
        if site["inside"] == "tg_cfg_calculus_helper" and site["rule"] == "tautological_guard"
        for app in site["applications"]
    }
    assert "Anti_gaming_core_rocq.api_wf_fd" in tg_callees
    assert "Anti_gaming_core_rocq.api_wf" in tg_callees

    for name in ("tg_direct_if_single_id", "tg_direct_not_empty_body"):
        assert "tautological_guard" in rules.get(name, []), f"{name}: got {rules.get(name, [])}"

    for legit in (
        "tg_legit_real_ast_match",
        "tg_legit_numeric_interval",
        "tg_legit_live_range",
        "tg_legit_graph_edges",
    ):
        assert "tautological_guard" not in rules.get(legit, []), f"{legit}: false positive {rules.get(legit, [])}"
