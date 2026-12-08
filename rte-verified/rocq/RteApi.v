(** * RteApi: flat extractable operations of [Rte_core]

    Every [api_*] value is a plain function over the first-order data of
    [RteTypes] / [RteSem]; [_upstream] operations run the live upstream
    model ([q_upstream]), the others the verified generator. *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import IEEE754_extra Integers Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen RteStmt.

Import ListNotations.
Open Scope Z_scope.

Definition qsel (upstream : bool) : quirks := if upstream then q_upstream else q_verified.

(** Flags and quirks. *)
Definition api_flags_default : flags := flags_default.
Definition api_flags_all : flags := flags_all.
Definition api_with_trivial (fl : flags) : flags := with_trivial fl.

(** Generators. *)
Definition api_rte_exp (fl : flags) (e : exp) : gen := rte_exp q_verified fl e.
Definition api_rte_exp_upstream (fl : flags) (e : exp) : gen := rte_exp q_upstream fl e.
Definition api_rte_instr (fl : flags) (i : instr) : gen := rte_instr q_verified fl i.
Definition api_rte_instr_upstream (fl : flags) (i : instr) : gen := rte_instr q_upstream fl i.

Definition crash_instr (q : quirks) (fl : flags) (i : instr) : bool :=
  let ce := crash_exp q fl in
  let cl := crash_lval q fl in
  match i with
  | ISet lv e => cl lv || ce e
  | ICall ret fn args =>
      match ret with Some lv => cl lv | None => false end || ce fn || existsb ce args
  | IDirectCall ret args =>
      match ret with Some lv => cl lv | None => false end || existsb ce args
  end.

Definition api_crash_instr (fl : flags) (i : instr) : bool := crash_instr q_verified fl i.
Definition api_crash_instr_upstream (fl : flags) (i : instr) : bool := crash_instr q_upstream fl i.

Definition api_alarm_code (a : alarm) : Z := alarm_code a.
Definition api_codes (g : gen) : list (Z * bool) := map (fun p => (alarm_code (fst p), snd p)) g.

(** Node generators exposed for the probes. *)
Definition api_f2i (fl : flags) (ty : typ) (e : exp) : gen := f2i q_verified (f_remove_trivial fl) ty e.
Definition api_f2i_upstream (fl : flags) (ty : typ) (e : exp) : gen := f2i q_upstream (f_remove_trivial fl) ty e.
Definition api_cast_node (fl : flags) (ty : typ) (e : exp) : gen := cast_node q_verified fl (ECast ty e) ty e.
Definition api_cast_node_upstream (fl : flags) (ty : typ) (e : exp) : gen := cast_node q_upstream fl (ECast ty e) ty e.
Definition api_lval_assertion (fl : flags) (lv : lval) : gen := lval_assertion q_verified fl lv ForReading.
Definition api_lval_assertion_upstream (fl : flags) (lv : lval) : gen := lval_assertion q_upstream fl lv ForReading.
Definition api_shl_exceeds (l r mx : Z) : bool := shl_exceeds true l r mx.
Definition api_shl_exceeds_upstream (l r mx : Z) : bool := shl_exceeds false l r mx.
Definition api_cfold (e : exp) : option Z := cfold e.

(** Predicates. *)
Definition api_create_pred (a : alarm) : pred := create_pred q_verified a.
Definition api_create_pred_upstream (a : alarm) : pred := create_pred q_upstream a.
Definition api_holds (fl : flags) (en : env) (m : mem) (a : alarm) : option bool :=
  eval_pred fl en m (create_pred q_verified a).
Definition api_holds_upstream (fl : flags) (en : env) (m : mem) (a : alarm) : option bool :=
  eval_pred fl en m (create_pred q_upstream a).

(** Semantics. *)
Definition api_eval (fl : flags) (en : env) (m : mem) (e : exp) : res val := eval fl en m e.
Definition api_exec_instr (fl : flags) (en : env) (m : mem) (i : instr) : res mem := exec_instr fl en m i.
Definition api_store (m : mem) (b o : Z) (v : val) : mem := store m b o v.
Definition api_typeof (e : exp) : typ := typeof e.
Definition api_sizeof (t : typ) : Z := sizeof t.
Definition api_ub_enabled (fl : flags) (k : ub) : bool := ub_enabled fl k.

(** Integer ranges. *)
Definition api_ik_min (k : ikind) : Z := ik_min k.
Definition api_ik_max (k : ikind) : Z := ik_max k.
Definition api_wrap (s : bool) (w z : Z) : Z := wrap s w z.

(** Floats from their IEEE bit patterns. *)
Definition api_f64_of_bits (z : Z) : float := Float.of_bits (Int64.repr z).
Definition api_f32_of_bits (z : Z) : float32 := Float32.of_bits (Int.repr z).
Definition api_bits_of_f64 (x : float) : Z := Int64.unsigned (Float.to_bits x).
Definition api_bits_of_f32 (x : float32) : Z := Int.unsigned (Float32.to_bits x).
Definition api_zofb64 (x : float) : option Z := ZofB _ _ x.
Definition api_zofb32 (x : float32) : option Z := ZofB _ _ x.
Definition api_f64_to_Q (x : float) : option Q := f64_to_Q x.
Definition api_f64_add (x y : float) : float := Float.add x y.
Definition api_f32_add (x y : float32) : float32 := Float32.add x y.

(** Statements. *)
Definition api_annotate (fl : flags) (s : stmt) : stmt := annotate q_verified fl s.
Definition api_annotate_upstream (fl : flags) (s : stmt) : stmt := annotate q_upstream fl s.
Definition api_exec (fuel : nat) (fl : flags) (en : env) (m : mem) (s : stmt) : outcome := exec fuel fl en m s.
