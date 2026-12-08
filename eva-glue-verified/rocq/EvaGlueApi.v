(** * EvaGlueApi: the extracted interface of EvaGlue_core

    Every operation the differential probes (../diff, Parts D and E) and
    the smoke test of verify.sh call.  Verified operations come with an
    [_upstream] twin when the faithful upstream model differs from the
    verified one. *)

From Stdlib Require Import ZArith Bool List.
From EvaGlueVerified Require Import
  EvaGlueTypes EvaAlarmset EvaEvalMonad EvaEqualityCoop EvaParameters DropinAdapters.
Import ListNotations.
Open Scope Z_scope.

(* Alarmset (alarmset.ml) *)
Definition api_none : EvaAlarmset.t := EvaAlarmset.none.
Definition api_all : EvaAlarmset.t := EvaAlarmset.all.
Definition api_find (a : alarm) (s : EvaAlarmset.t) : status := find a s.
Definition api_set (a : alarm) (st : status) (s : EvaAlarmset.t) : EvaAlarmset.t := set a st s.
Definition api_singleton (st : status) (a : alarm) : EvaAlarmset.t := singleton st a.
Definition api_is_empty (s : EvaAlarmset.t) : bool := is_empty s.
Definition api_union (s1 s2 : EvaAlarmset.t) : EvaAlarmset.t := union s1 s2.
Definition api_inter (s1 s2 : EvaAlarmset.t) : option EvaAlarmset.t := inter s1 s2.
Definition api_combine (s1 s2 : EvaAlarmset.t) : EvaAlarmset.t := combine s1 s2.
Definition api_status_join (a b : status) : status := status_join a b.
Definition api_status_inter (a b : status) : option status := status_inter a b.
Definition api_dangling (lv : Z) : alarm := dangling lv.
Definition api_uninit (lv : Z) : alarm := uninit lv.

(* Eval / evaluation.ml / domain_product.ml *)
Definition api_close_deref (lv : Z) (s : EvaAlarmset.t) : EvaAlarmset.t := close_deref lv s.
Definition api_copy_flags (lv : Z) (s : EvaAlarmset.t) : bool * bool * EvaAlarmset.t :=
  let (fl, a) := @indeterminate_copy unit lv (Value tt) s in (finit fl, fesc fl, a).
Definition api_product_alarms (a1 a2 : EvaAlarmset.t) : bool * EvaAlarmset.t := product_alarms a1 a2.
Definition api_emitted_expr (fwd : EvaAlarmset.t) (doms : list EvaAlarmset.t) : bool * EvaAlarmset.t :=
  emitted_expr fwd doms.
Definition api_emitted_lval (lv : Z) (loc : EvaAlarmset.t) (doms : list EvaAlarmset.t) : bool * EvaAlarmset.t :=
  emitted_lval lv loc doms.

(* Equality coop_eval and the #198 concrete model *)
Definition api_exec_c (st : stmt) (S : list cstate) : list cstate := exec_c st S.
Definition api_run_c (prog : list stmt) (S : list cstate) : list cstate := run_c prog S.
Definition api_run_eq (prog : list stmt) (E : eqstate) : eqstate := run_eq prog E.
Definition api_dangb (s : cstate) (x : Z) : bool := dangb s x.
Definition api_cv_status (S : list cstate) (x : Z) : status := cv_status S x.
Definition api_in_class (E : eqstate) (x : Z) : bool := in_class E x.
Definition api_eq_coop (E : eqstate) (x : Z) : EvaAlarmset.t := eq_coop_fixed E x.
Definition api_eq_coop_upstream (E : eqstate) (x : Z) : EvaAlarmset.t := eq_coop_upstream E x.
Definition api_read_alarms (S : list cstate) (E : eqstate) (x : Z) : bool * EvaAlarmset.t :=
  read_alarms eq_coop_fixed S E x.
Definition api_read_alarms_upstream (S : list cstate) (E : eqstate) (x : Z) : bool * EvaAlarmset.t :=
  read_alarms eq_coop_upstream S E x.

(* Parameters (parameters.ml, kernel warnings) *)
Definition api_kernel_defaults : warn_flags := kernel_defaults.
Definition api_kind_enabled (w : warn_flags) (k : alarm_kind) : bool := kind_enabled w k.
Definition api_precision_domains (n : Z) : domset := precision_domains n.
Definition api_slevel_of_precision (n : Z) : Z := table_get slevel_table n.
Definition api_prec_set (clear : bool) (t : Z) (o : vopt Z) : vopt Z := vprec_set 0 clear t o.
Definition api_prec_set_upstream (clear : bool) (t : Z) (o : opt Z) : opt Z := prec_set Z.eqb 0 clear t o.
Definition api_user_set (v : Z) (o : vopt Z) : vopt Z := vuser_set v o.
Definition api_user_set_upstream (v : Z) (o : opt Z) : opt Z := user_set v o.
Definition api_lhs_shift_msg (d : shift_dir) : option shift_dir := lhs_shift_msg_fixed d.
Definition api_lhs_shift_msg_upstream (d : shift_dir) : option shift_dir := lhs_shift_msg_upstream d.
Definition api_help_refers (o : cli_opt) : list cli_opt := help_refers_fixed o.
Definition api_help_refers_upstream (o : cli_opt) : list cli_opt := help_refers_upstream o.
Definition api_registered (o : cli_opt) : bool := registered o.

(* Drop-in adapter boundary *)
Definition api_view_of_bits (a : bits) : view := view_of_bits a.
Definition api_intern (b : Z) (t : itab) : Z * itab := intern b t.
Definition api_empty_itab : itab := empty_itab.
Definition api_byte_itv (lo hi : Z) : Z * Z := byte_itv lo hi.
Definition api_over (oz : option zone) : zone := over oz.
Definition api_under (oz : option zone) : zone := under oz.
Definition api_covers_base (env : Z -> option vinfo) (b typ : Z) (o : option (list Z)) (sz : Z) : bool :=
  covers_base env b typ o sz.
Definition api_hull (l : list Z) : option (Z * Z) := hull l.
Definition api_int_itv_to_core (t : int_itv_native) : int_itv_core := to_core t.
Definition api_int_itv_of_core (v : int_itv_core) : int_itv_native := of_core v.
Definition api_fval_to (v : fval_native) : fval_core := fval_to v.
Definition api_fval_of (v : fval_core) : fval_native := fval_of v.
Definition api_stub_mode (want cur : rmode) : rmode := snd (stub want cur (fun _ => 0)).
