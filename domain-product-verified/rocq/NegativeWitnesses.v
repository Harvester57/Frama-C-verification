(** * NegativeWitnesses: refutations of the upstream models and proofs of
    the verified fixes.

    Machine-readable witness catalogue (cross-checked by verify.sh and pytest):

    WITNESS stem=taint_mode_havoc class=bug lines=domain_builder.ml:469-478;taint_domain.ml:732-734;abstract_domain.ml:429-434 diff=live_taint_mode_havoc
    WITNESS stem=cvalue_mode_scope class=bug lines=abstractions.ml:779-798;domain_builder.ml:421-440,499-526,571-582 diff=live_cvalue_mode_scope
    WITNESS stem=fmode_none_prints_all class=design lines=domain_mode.ml:51-54,65-75 diff=none
    WITNESS stem=restrict_nowrite_scope class=design lines=domain_builder.ml:571-582 diff=none
*)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct DomainProduct
  DomainInstances DomainModeLift DomainProductApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Witness 1 (bug, #104): taint lost by a no-write assignment                *)
(** ========================================================================= *)

(** [repro_taint_mode_havoc.c]: [secret] is base 1 (tainted), [pub] is
    base 2; [copy] runs with mode [copy-] ([mode_none]) and executes
    [pub = secret]. *)
Definition w1_state : taint_state := mk_taint false [1].
Definition w1_x : option (taint_state * mode) := Some (w1_state, mode_none).
Definition w1_c : cst := fun b => if Z.eqb b 1 then (8, true) else (0, false).
Definition w1_post : cst := cassign w1_c 2 [1] 8.

Theorem refute_taint_mode_havoc :
  rd_g taint_g w1_x w1_c /\
  api_rt_assign_upstream 2 [1] (ival_const 8) w1_x = Some w1_x /\
  ~ rd_g taint_g w1_x w1_post.
Proof.
  split; [| split; [reflexivity |]].
  - right. intros b Hb. unfold ctaint, w1_c in Hb.
    destruct (Z.eqb_spec b 1); [subst; left; reflexivity | discriminate].
  - intros [H | H]; [discriminate |].
    assert (Ht : ctaint w1_post 2 = true) by reflexivity.
    destruct (H 2 Ht) as [E | []]. discriminate.
Qed.

Theorem companion_taint_mode_havoc_upstream_is_identity : forall b s,
  taint_havoc_upstream b s = s.
Proof. reflexivity. Qed.

Theorem companion_taint_mode_havoc_fixed_taints_pub :
  exists r, api_rt_assign_fixed 2 [1] (ival_const 8) w1_x = Some (Some (r, mode_none)) /\
            taint_mem r 2 = true /\ rd_g taint_g (Some (r, mode_none)) w1_post.
Proof.
  eexists. split; [reflexivity |]. split; [reflexivity |].
  right. intros b Hb. simpl. unfold ctaint, w1_post, cassign, upd, w1_c in Hb.
  destruct (Z.eqb_spec b 2); [left; symmetry; assumption |].
  destruct (Z.eqb_spec b 1); [right; left; symmetry; assumption | discriminate].
Qed.

Theorem fixed_taint_mode_havoc_satisfies_spec :
  (forall s c b cl, taint_g s c -> taint_g (taint_havoc_fixed b s) (upd c b cl)) /\
  (forall x c b srcs a v, rd_g taint_g x c -> ival_g a v ->
     exists r, api_rt_assign_fixed b srcs a x = Some r /\ rd_g taint_g r (cassign c b srcs v)).
Proof.
  split; [exact taint_havoc_fixed_sound | exact api_rt_assign_fixed_sound].
Qed.

(** ========================================================================= *)
(** Witness 2 (bug, #105): cvalue restricted to [f+r]                         *)
(** ========================================================================= *)

(** [repro_cvalue_mode_scope.c]: [f] is function 5 with formals [a] (base
    10) and [p] (base 11); the global [G] is base 1.  The caller [main]
    runs with [Mode.all]; [f] is listed with mode [r]. *)
Definition mode_r : mode := mk_mode (mk_perm true false) perm_no.
Definition w2_fm : list (Z * mode) := [(5, mode_r)].
Definition w2_x : option (cv_state * mode) := Some ([(1, ival_const 0)], mode_all).
Definition w2_afs : list (base_id * list base_id * itv) := [(10, [], ival_const 4); (11, [], IvalSpec.top)].
Definition w2_cfs : list (base_id * list base_id * Z) := [(10, [], 4); (11, [], 1)].
Definition w2_c : cst := fun _ => (0, false).

Theorem refute_cvalue_mode_scope :
  exists r,
    api_rc_start_call w2_fm 5 w2_afs [10; 11] w2_x = Some r /\
    rd_g cv_g r (bind_formals w2_c w2_cfs) /\
    fst (api_rc_extract r 10) = None /\
    ~ extract_ok (V := vd_ival) (api_rc_extract r 10) (bind_formals w2_c w2_cfs) 10.
Proof.
  exists (Some ([(1, ival_const 0)], mode_r)). split; [reflexivity |].
  split; [| split; [reflexivity |]].
  - intros x t [E | []]. inversion E; subst. apply ival_const_g.
  - intros [a [E _]]. discriminate.
Qed.

Theorem companion_cvalue_mode_scope_upstream_wraps_cvalue :
  api_cfg_upstream 0 [mk_reg 1 true (Some w2_fm) false] =
  [(1, Some ((0, mode_all) :: w2_fm))].
Proof. reflexivity. Qed.

Theorem companion_cvalue_mode_scope_cvd_not_absent_top : ~ AbsentTop cvd.
Proof. exact cvd_not_absent_top. Qed.

Theorem fixed_cvalue_mode_scope_satisfies_spec :
  api_cfg_fixed 0 [mk_reg 1 true (Some w2_fm) false] = None /\
  (forall main regs out, api_cfg_fixed main regs = Some out ->
     forall n ms, In (n, Some ms) out ->
     exists r, In r regs /\ r_name r = n /\ r_absent_top r = true) /\
  (forall x c b, rd_g eq_g x c -> extract_ok (V := vd_ival) (api_re_extract x b) c b).
Proof.
  split; [reflexivity |]. split; [exact cfg_fixed_wraps_only_absent_top | exact api_re_extract_sound].
Qed.

(** ========================================================================= *)
(** Witness 3 (design): [Function_Mode.to_string] prints [Mode.none] as [f+] *)
(** ========================================================================= *)

Theorem refute_fmode_none_prints_all :
  api_fmode_print_upstream mode_none = FSPlus [] /\
  api_fmode_parse (api_fmode_print_upstream mode_none) = Some mode_all /\
  mode_all <> mode_none.
Proof. split; [reflexivity | split; [reflexivity | discriminate]]. Qed.

Theorem fixed_fmode_none_prints_all_satisfies_spec :
  forall m, api_fmode_parse (api_fmode_print_fixed m) = Some m.
Proof. exact fmode_print_fixed_roundtrip. Qed.

(** ========================================================================= *)
(** Witness 4 (design): skipping [leave_scope] without write permission       *)
(** ========================================================================= *)

(** A no-write state that still holds [x == y] for a local [x] (base 3)
    leaving scope: [Restrict.leave_scope] keeps the fact, the new
    instance of [x] may differ. *)
Definition w4_x : option (eq_state * mode) := Some ([(3, 4)], mode_none).
Definition w4_c : cst := fun _ => (0, false).
Definition w4_c' : cst := upd w4_c 3 (7, false).

Theorem refute_restrict_nowrite_scope :
  rd_g eq_g w4_x w4_c /\ agree_out [3] w4_c w4_c' /\
  ~ rd_g eq_g (rd_lift (eq_kill [3]) w4_x) w4_c'.
Proof.
  split; [| split].
  - intros a b [E | []]. inversion E; subst. reflexivity.
  - apply agree_out_upd. left. reflexivity.
  - intros H. specialize (H 3 4 (or_introl eq_refl)). discriminate.
Qed.

Theorem fixed_restrict_nowrite_scope_satisfies_spec :
  forall vs x c c', rd_g eq_g x c -> agree_out vs c c' ->
  (forall s m, x = Some (s, m) -> is_write m = false -> eq_free vs s) ->
  rd_g eq_g (rd_lift (eq_kill vs) x) c'.
Proof.
  intros vs x c c' Hx Hag Hf.
  destruct (restrict_scope_sound vd_ival eqd eqd_ok vs x c c' Hx Hag) as [H _].
  - intros s m Hs Hw. apply eq_free_unconstrained. exact (Hf s m Hs Hw).
  - exact H.
Qed.
