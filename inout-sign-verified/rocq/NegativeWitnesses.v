(** * NegativeWitnesses: refutations of the upstream models and proofs of
    the fixed ones for the InoutSign_core stage.

    Catalogue (one line per entry, read by verify.sh; [lines] are upstream
    source lines of Frama-C 34.0~beta, plugins/eva/src/ unless stated):

    WITNESS stem=inout_call_args class=bug lines=domains/inout_domain.ml:232-236 diff=live_inout_call_args
    WITNESS stem=inout_recursive_copies class=bug lines=domains/inout_domain.ml:232-236 diff=live_inout_recursive_copies
    WITNESS stem=inout_entry_initializers class=bug lines=domains/inout_domain.ml:244-246,engine/initialization.ml:106-114,engine/initialization.ml:391-396 diff=live_inout_entry_initializers
    WITNESS stem=hcexprs_signed_zero class=bug lines=domains/hcexprs.ml:24-56,domains/hcexprs.ml:74-90,ast/eva_ast_types.ml:61-79 diff=live_hcexprs_signed_zero
    WITNESS stem=sm_finalize_collision class=precond lines=domains/simple_memory.ml:271-276 diff=none
    WITNESS stem=sm_remove_top class=design lines=domains/simple_memory.ml:144-146,domains/simple_memory.ml:205-210 diff=none
    WITNESS stem=logical_or_precision class=cand lines=kernel_base/services/abstract_interp/sign_val.ml:137-141 diff=none
*)

From Stdlib Require Import ZArith Bool Lia List.
From HptmapVerified Require Import HptTree HptTreeOps.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From InoutSignVerified Require Import SignValue SimpleMemory InoutDomain HcexprsSpec.

Import ListNotations.
Open Scope Z_scope.

Definition reads_of (l : list (Z * Z)) : trace := map (fun bp => Read (fst bp) (snd bp)) l.

Lemma inject_top_wf : forall b, 0 <= b -> wf_zone (z_inject b IItvTop).
Proof. intros b Hb. apply z_inject_wf; [exact Hb | exact I]. Qed.

Lemma inject_top_mem : forall b p, gamma_zone (z_inject b IItvTop) b p.
Proof. intros b p. apply z_inject_iff. split; [reflexivity | exact I]. Qed.

(** ========================================================================= *)
(** 1. inout_call_args: the reads of the arguments and of the function        *)
(**    pointer at a call site are lost.                                       *)
(** ========================================================================= *)

Definition finalize_args_spec (f : zone -> inout -> inout -> inout) : Prop :=
  forall args pre post t_pre arg_reads t_callee,
  wf_io pre -> wf_io post -> wf_zone args -> gamma_io pre t_pre -> gamma_io post t_callee ->
  (forall b p, In (b, p) arg_reads -> gamma_zone args b p) ->
  gamma_io (f args pre post) ((t_pre ++ reads_of arg_reads) ++ t_callee).

Theorem refute_inout_call_args :
  ~ finalize_args_spec (fun _ pre post => io_finalize_call_upstream pre post).
Proof.
  intros H.
  assert (Ha : forall b p, In (b, p) [(1, 0)] -> gamma_zone (z_inject 1 IItvTop) b p).
  { intros b p [E|[]]. inversion E; subst. apply inject_top_mem. }
  destruct (H (z_inject 1 IItvTop) io_empty io_empty [] [(1, 0)] [] io_empty_wf io_empty_wf
              (inject_top_wf 1 ltac:(lia)) io_empty_sound io_empty_sound Ha) as [_ [Hi _]].
  specialize (Hi 1 0 (or_introl eq_refl)).
  vm_compute in Hi. destruct Hi as [s [E _]]. discriminate.
Qed.

Theorem fixed_inout_call_args_satisfies_spec :
  finalize_args_spec (fun args pre post => io_finalize_call_fixed args None pre post).
Proof.
  intros args pre post t_pre arg_reads t_callee Wp Wq Wa Gp Gq Ha.
  exact (io_finalize_call_fixed_sound args pre post t_pre arg_reads t_callee Wp Wq Wa Gp Gq Ha).
Qed.

Theorem companion_inout_call_args_fixed_records_read :
  gamma_zone (over_inputs (io_finalize_call_fixed (z_inject 1 IItvTop) None io_empty io_empty)) 1 0.
Proof. vm_compute. eexists. split; [reflexivity | exact I]. Qed.

(** ========================================================================= *)
(** 2. inout_recursive_copies: the zones of a recursive callee keep the       *)
(**    copies of the caller's variables.                                      *)
(** ========================================================================= *)

Definition finalize_copies_spec (f : zone -> (Z -> Z) -> inout -> inout -> inout) : Prop :=
  forall copies args ren pre post,
  ren_ok ren -> wf_io pre -> wf_io post -> wf_zone args ->
  (forall k, ~ In (ren k) copies) -> no_copy_under copies pre ->
  no_copy_under copies (f args ren pre post).

Definition copy_ren (k : Z) : Z := if k =? 7 then 3 else k.

Definition post_with_copy : inout := mk_inout z_bottom z_bottom (z_inject 7 IItvTop) z_bottom.

Theorem refute_inout_recursive_copies :
  ~ finalize_copies_spec (fun _ _ pre post => io_finalize_call_upstream pre post).
Proof.
  intros H.
  assert (R : ren_ok copy_ren) by (intros k Hk; unfold copy_ren; destruct (Z.eqb_spec k 7); lia).
  assert (W : wf_io post_with_copy).
  { unfold wf_io, post_with_copy; simpl. repeat split; try apply z_bottom_wf. apply inject_top_wf. lia. }
  assert (Hr : forall k, ~ In (copy_ren k) [7]).
  { intros k [E|[]]. unfold copy_ren in E. destruct (Z.eqb_spec k 7); lia. }
  assert (Hp : no_copy_under [7] io_empty) by (intros b p _ G; exact (z_bottom_empty b p G)).
  apply (H [7] z_bottom copy_ren io_empty post_with_copy R io_empty_wf W z_bottom_wf Hr Hp 7 0
           (or_introl eq_refl)).
  vm_compute. eexists. split; [reflexivity | exact I].
Qed.

Theorem fixed_inout_recursive_copies_satisfies_spec :
  finalize_copies_spec (fun args ren pre post => io_finalize_call_fixed args (Some ren) pre post).
Proof.
  intros copies args ren pre post R Wp Wq Wa Hr Hp.
  exact (io_finalize_call_fixed_no_copies copies args ren pre post R Wp Wq Wa Hr Hp).
Qed.

(** ========================================================================= *)
(** 3. inout_entry_initializers: the effects of the global initializers are  *)
(**    effects of the entry point.                                            *)
(** ========================================================================= *)

Definition entry_spec (f : list inout -> inout) : Prop := forall inits, gamma_io (f inits) [].

Theorem refute_inout_entry_initializers : ~ entry_spec io_entry_state_upstream.
Proof.
  intros H. destruct (H [effects_assign z_bottom (z_inject 3 IItvTop) true]) as [_ [_ [Hu _]]].
  apply (Hu 3 0). vm_compute. eexists. split; [reflexivity | exact I].
Qed.

Theorem fixed_inout_entry_initializers_satisfies_spec : entry_spec io_entry_state_fixed.
Proof. intros inits. exact (io_entry_state_fixed_sound inits). Qed.

(** ========================================================================= *)
(** 4. hcexprs_signed_zero: [a * -0.] and [a * -(-0.)] are one HCE.          *)
(** ========================================================================= *)

Definition one_bits : Z := 4607182418800017408.

Definition hc_tbl : list exp := [EBinOp BMult (ELval (LVar 1)) (EConst (CReal sign_bit64 64 None))].
Definition hc_query : exp := EBinOp BMult (ELval (LVar 1)) (EConst (CReal 0 64 None)).
Definition hc_mem : memory := fun _ _ => VFloat one_bits.

Theorem refute_hcexprs_signed_zero : ~ hashcons_spec hashcons_upstream.
Proof.
  intros H. specialize (H hc_tbl hc_query hc_mem). vm_compute in H. inversion H.
Qed.

Theorem fixed_hcexprs_signed_zero_satisfies_spec : hashcons_spec hashcons_fixed.
Proof. exact hashcons_fixed_satisfies_spec. Qed.

Theorem companion_hcexprs_signed_zero_same_hce :
  snd (hashcons_upstream hc_tbl hc_query) = EBinOp BMult (ELval (LVar 1)) (EConst (CReal sign_bit64 64 None)).
Proof. vm_compute. reflexivity. Qed.

Theorem companion_hcexprs_signed_zero_values :
  eval hc_mem hc_query = VFloat 0 /\
  eval hc_mem (snd (hashcons_upstream hc_tbl hc_query)) = VFloat sign_bit64.
Proof. vm_compute. split; reflexivity. Qed.

(** ========================================================================= *)
(** 5. sm_finalize_collision (precondition): [disjoint_union] aborts when     *)
(**    the callee's final state still binds a withdrawn variable.            *)
(** ========================================================================= *)

Theorem refute_sm_finalize_collision :
  ~ (forall withdrawal sub (pre post : state sign),
       sm_finalize_recursive_call withdrawal sub pre post <> None).
Proof.
  intros H. apply (H [5] [] (sm_of_list [(5, s_posv)]) (sm_of_list [(5, s_negv)])).
  apply (sm_finalize_recursive_collision_aborts sign [5] [] (sm_of_list [(5, s_posv)])
           (sm_of_list [(5, s_negv)]) 5 s_posv s_negv);
    [apply wf_pt_of_list | apply wf_pt_of_list | left; reflexivity | reflexivity | reflexivity].
Qed.

Theorem fixed_sm_finalize_collision_satisfies_spec :
  forall withdrawal sub (pre post : state sign) cmp cmq cmF,
  wf_state pre -> wf_state post ->
  wf_subst sub ->
  (forall a b, In a withdrawal -> In b (map fst sub) \/ In b (map snd sub) -> a <> b) ->
  gamma_sm gamma pre cmp -> gamma_sm gamma post cmq ->
  (forall b, In b withdrawal \/ In b (map fst sub) -> pt_find b post = None) ->
  (forall o c, In (o, c) sub -> cmF o = cmq c) ->
  (forall w, In w withdrawal -> cmF w = cmp w) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cmF b = cmq b) ->
  exists s, sm_finalize_recursive_call withdrawal sub pre post = Some s /\ gamma_sm gamma s cmF.
Proof. intros. eapply sm_finalize_recursive_call_sound; eauto. Qed.

(** ========================================================================= *)
(** 6. sm_remove_top (design): [Make_Memory.remove] does not catch            *)
(**    [Error_Top] on a location with top bases.                              *)
(** ========================================================================= *)

Theorem refute_sm_remove_top : ~ (forall l (st : state sign), sm_remove_loc l st <> None).
Proof. intros H. apply (H (mk_sloc ATopAll None) sm_top). reflexivity. Qed.

Theorem fixed_sm_remove_top_satisfies_spec : forall l (st : state sign) cm cm',
  wf_state st ->
  gamma_sm gamma st cm -> (forall b, ~ In b (loc_bases l) -> cm' b = cm b) ->
  gamma_sm gamma (sm_remove_loc_fixed l st) cm'.
Proof. intros. eapply sm_remove_loc_fixed_sound; eauto. Qed.

(** ========================================================================= *)
(** 7. logical_or_precision (rejected candidate): [logical_or] keeps zero    *)
(**    whenever the left operand may be zero; it is sound.                    *)
(** ========================================================================= *)

Theorem companion_logical_or_precision_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (logical_or v1 v2) (if negb (Z.eqb x 0) || negb (Z.eqb y 0) then 1 else 0).
Proof. exact logical_or_sound. Qed.

Theorem companion_logical_or_precision_imprecise :
  s_zero (logical_or s_zerov s_posv) = true /\ (if negb (Z.eqb 0 0) || negb (Z.eqb 1 0) then 1 else 0) = 1.
Proof. split; reflexivity. Qed.
