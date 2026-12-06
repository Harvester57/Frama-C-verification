(** * MemExecCompCertBridge: Direct Upstream CompCert 3.18 Bridge.

    Imports upstream CompCert 3.18 directly ([compcert.lib.*],
    [compcert.common.*], [compcert.cfrontend.*]) with zero manual CompCert
    mirrors:
    1. Memory block agreement, [Mem.load]/[Mem.store] frame preservation,
       and folding stores over writable global blocks.
    2. [Clight.eval_expr] and [Clight.eval_lvalue] frame-agreement theorems.
    3. Concrete [ClightBigstep.eval_funcall] frame-separation theorem for
       internal C functions.
    4. End-to-end soundness of [MemExecCache.reuse_previous_call] on
       [prod_vm_rs_domain] against [ClightBigstep.eval_funcall] and
       [ClightBigstep.bigstep_program_terminates]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MemExecVerified Require Import MemExecContract MemExecCache MemExecApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert [Memory.mem] Frame Agreement and Block Store Folding  *)
(** ========================================================================= *)

Definition mem_to_zstore (m : mem) : store Z :=
  fun b =>
    if 0 <? b then
      match Mem.load Mint32 m (Z.to_pos b) 0 with
      | Some (Vint i) => Int.signed i
      | _ => 0
      end
    else 0.

Definition mem_agree_on (P : base_id -> Prop) (m1 m2 : mem) : Prop :=
  forall b chunk ofs, P (Z.pos b) -> Mem.load chunk m1 b ofs = Mem.load chunk m2 b ofs.

Theorem mem_agree_on_refl : forall P m, mem_agree_on P m m.
Proof. intros P m b ch ofs _. reflexivity. Qed.

Theorem mem_agree_on_sym : forall P m1 m2,
  mem_agree_on P m1 m2 -> mem_agree_on P m2 m1.
Proof. intros P m1 m2 H b ch ofs Hb. symmetry. exact (H b ch ofs Hb). Qed.

Theorem mem_agree_on_trans : forall P m1 m2 m3,
  mem_agree_on P m1 m2 -> mem_agree_on P m2 m3 -> mem_agree_on P m1 m3.
Proof.
  intros P m1 m2 m3 H12 H23 b ch ofs Hb.
  transitivity (Mem.load ch m2 b ofs); [exact (H12 b ch ofs Hb) | exact (H23 b ch ofs Hb)].
Qed.

Theorem mem_load_store_other_block : forall chunk m bw ofsw v m' b ch ofs,
  Mem.store chunk m bw ofsw v = Some m' ->
  b <> bw ->
  Mem.load ch m' b ofs = Mem.load ch m b ofs.
Proof.
  intros chunk m bw ofsw v m' b ch ofs Hst Hne.
  eapply Mem.load_store_other; [exact Hst | left; exact Hne].
Qed.

Theorem mem_store_preserves_outside : forall chunk m bw ofsw v m' (W : base_id -> Prop),
  Mem.store chunk m bw ofsw v = Some m' ->
  W (Z.pos bw) ->
  mem_agree_on (fun b => ~ W b) m m' /\
  agree_on (fun b => ~ W b) (mem_to_zstore m) (mem_to_zstore m').
Proof.
  intros chunk m bw ofsw v m' W Hst HW. split.
  - intros b ch ofs HnW. symmetry.
    eapply mem_load_store_other_block; [exact Hst |].
    intro E. subst b. exact (HnW HW).
  - intros b HnW. unfold mem_to_zstore.
    destruct (Z.ltb_spec 0 b); [| reflexivity].
    assert (Hne : Z.to_pos b <> bw).
    { intro E. apply HnW. rewrite <- (Z2Pos.id b H), E. exact HW. }
    rewrite (mem_load_store_other_block chunk m bw ofsw v m' (Z.to_pos b) Mint32 0 Hst Hne).
    reflexivity.
Qed.

Theorem mem_store_agree_on_same : forall chunk m1 m2 bw ofsw v m1' m2',
  Mem.store chunk m1 bw ofsw v = Some m1' ->
  Mem.store chunk m2 bw ofsw v = Some m2' ->
  Mem.load chunk m1' bw ofsw = Mem.load chunk m2' bw ofsw.
Proof.
  intros chunk m1 m2 bw ofsw v m1' m2' H1 H2.
  rewrite (Mem.load_store_same _ _ _ _ _ _ H1).
  rewrite (Mem.load_store_same _ _ _ _ _ _ H2).
  reflexivity.
Qed.

Lemma mem_agree_implies_zstore_agree : forall P m1 m2,
  mem_agree_on P m1 m2 ->
  agree_on (fun b => 0 < b /\ P b) (mem_to_zstore m1) (mem_to_zstore m2).
Proof.
  intros P m1 m2 Hag b [Hpos HP]. unfold mem_to_zstore.
  apply Z.ltb_lt in Hpos as Hltb. rewrite Hltb.
  assert (Hb : Z.pos (Z.to_pos b) = b) by (apply Z2Pos.id; lia).
  rewrite <- Hb in HP. rewrite (Hag (Z.to_pos b) Mint32 0 HP). reflexivity.
Qed.

Definition writable_int32_blocks (m : mem) (B : list base_id) : Prop :=
  Forall (fun b => 0 < b /\
                   Mem.valid_access m Mint32 (Z.to_pos b) 0 Writable /\
                   exists i, Mem.load Mint32 m (Z.to_pos b) 0 = Some (Vint i)) B.

Fixpoint patch_mem_blocks (B : list base_id) (s_src : store Z) (m_dst : mem) : option mem :=
  match B with
  | [] => Some m_dst
  | b :: rest =>
      match Mem.store Mint32 m_dst (Z.to_pos b) 0 (Vint (Int.repr (s_src b))) with
      | Some m' => patch_mem_blocks rest s_src m'
      | None => None
      end
  end.

Lemma patch_mem_blocks_valid_access : forall chunk b0 ofs p m bw vw m',
  Mem.store chunk m bw 0 vw = Some m' ->
  Mem.valid_access m Mint32 b0 ofs p ->
  Mem.valid_access m' Mint32 b0 ofs p.
Proof.
  intros chunk b0 ofs p m bw vw m' Hst Hva.
  exact (Mem.store_valid_access_1 chunk m bw 0 vw m' Hst Mint32 b0 ofs p Hva).
Qed.

Theorem patch_mem_blocks_exists : forall B s_src m_dst,
  writable_int32_blocks m_dst B ->
  exists m',
    patch_mem_blocks B s_src m_dst = Some m' /\
    (forall b, In b B ->
       Mem.load Mint32 m' (Z.to_pos b) 0 =
       Some (Vint (Int.repr (s_src b)))) /\
    (forall b ch ofs, ~ In (Z.pos b) B ->
       Mem.load ch m' b ofs = Mem.load ch m_dst b ofs).
Proof.
  induction B as [| x rest IH]; intros s_src m_dst Hwr.
  - exists m_dst. split; [reflexivity | split; [intros b [] | intros; reflexivity]].
  - inversion Hwr as [| ? ? (Hxpos & Hva & _) Hrest]; subst.
    destruct (Mem.valid_access_store m_dst Mint32 (Z.to_pos x) 0
                (Vint (Int.repr (s_src x))) Hva) as [m1 Hst].
    assert (Hwr1 : writable_int32_blocks m1 rest).
    { apply Forall_forall. intros b Hb.
      pose proof (proj1 (Forall_forall _ _) Hrest b Hb) as (Hbpos & Hbva & [ib Hld]).
      split; [exact Hbpos | split; [exact (patch_mem_blocks_valid_access _ _ _ _ _ _ _ _ Hst Hbva) |]].
      destruct (Pos.eq_dec (Z.to_pos b) (Z.to_pos x)) as [E | E].
      - rewrite E. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). eexists; reflexivity.
      - rewrite (mem_load_store_other_block _ _ _ _ _ _ _ _ _ Hst E). exists ib; exact Hld. }
    destruct (IH s_src m1 Hwr1) as [m' (Hp & Hload_in & Hload_out)].
    exists m'. split.
    + simpl. rewrite Hst. exact Hp.
    + split.
      * intros b [Eb | Hin].
        -- subst b.
           destruct (in_dec Z.eq_dec x rest) as [Hxin | Hxnot];
             [exact (Hload_in x Hxin) |].
           assert (Hnx : ~ In (Z.pos (Z.to_pos x)) rest) by
             (rewrite Z2Pos.id; [exact Hxnot | lia]).
           rewrite (Hload_out (Z.to_pos x) Mint32 0 Hnx).
           rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity.
        -- exact (Hload_in b Hin).
      * intros b ch ofs Hnotin.
        assert (Hne : b <> Z.to_pos x).
        { intro E. apply Hnotin. left. rewrite E, Z2Pos.id; [reflexivity | lia]. }
        assert (Hnr : ~ In (Z.pos b) rest) by (intro H; apply Hnotin; right; exact H).
        rewrite (Hload_out b ch ofs Hnr).
        exact (mem_load_store_other_block _ _ _ _ _ _ _ _ _ Hst Hne).
Qed.

(** ========================================================================= *)
(** Section 2: [Clight.eval_expr] and [Clight.eval_lvalue] Frame Agreement    *)
(** ========================================================================= *)

Lemma sem_cast_vp_ext : forall m1 m2
  (Hvp : forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs)
  v1 t1 t2, sem_cast v1 t1 t2 m1 = sem_cast v1 t1 t2 m2.
Proof.
  intros m1 m2 Hvp v1 t1 t2.
  unfold sem_cast. destruct (classify_cast t1 t2), v1; try reflexivity;
    unfold Mem.weak_valid_pointer; rewrite !Hvp; reflexivity.
Qed.

Lemma sem_unary_vp_ext : forall m1 m2
  (Hvp : forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs)
  op v1 t1, sem_unary_operation op v1 t1 m1 = sem_unary_operation op v1 t1 m2.
Proof.
  intros m1 m2 Hvp op v1 t1.
  destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat, bool_val;
    destruct (classify_bool t1), (classify_neg t1), (classify_notint t1), v1; try reflexivity;
    unfold Mem.weak_valid_pointer; rewrite !Hvp; reflexivity.
Qed.

Lemma cmp_ptr_vp_ext : forall m1 m2
  (Hvp : forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs)
  c v1 v2, cmp_ptr m1 c v1 v2 = cmp_ptr m2 c v1 v2.
Proof.
  intros m1 m2 Hvp c v1 v2.
  unfold cmp_ptr, Val.cmpu_bool, Val.cmplu_bool, Mem.weak_valid_pointer.
  destruct Archi.ptr64, v1, v2; simpl; try reflexivity;
    rewrite !Hvp; reflexivity.
Qed.

Lemma sem_binarith_vp_ext : forall m1 m2
  (Hvp : forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs)
  si sl sf ss v1 t1 v2 t2,
  sem_binarith si sl sf ss v1 t1 v2 t2 m1 = sem_binarith si sl sf ss v1 t1 v2 t2 m2.
Proof.
  intros m1 m2 Hvp si sl sf ss v1 t1 v2 t2.
  unfold sem_binarith. rewrite !(sem_cast_vp_ext m1 m2 Hvp). reflexivity.
Qed.

Lemma sem_binary_vp_ext : forall m1 m2
  (Hvp : forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs)
  cenv op v1 t1 v2 t2,
  sem_binary_operation cenv op v1 t1 v2 t2 m1 = sem_binary_operation cenv op v1 t1 v2 t2 m2.
Proof.
  intros m1 m2 Hvp cenv op v1 t1 v2 t2.
  destruct op; simpl;
    unfold sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor,
           sem_shl, sem_shr, sem_cmp, sem_shift;
    repeat rewrite (sem_binarith_vp_ext m1 m2 Hvp);
    try reflexivity;
    (destruct (classify_cmp t1 t2);
      [rewrite (cmp_ptr_vp_ext m1 m2 Hvp); reflexivity
      | destruct v2; try reflexivity; destruct Archi.ptr64; try reflexivity; rewrite (cmp_ptr_vp_ext m1 m2 Hvp); reflexivity
      | destruct v1; try reflexivity; destruct Archi.ptr64; try reflexivity; rewrite (cmp_ptr_vp_ext m1 m2 Hvp); reflexivity
      | destruct v2; try reflexivity; destruct Archi.ptr64; try reflexivity; rewrite (cmp_ptr_vp_ext m1 m2 Hvp); reflexivity
      | destruct v1; try reflexivity; destruct Archi.ptr64; try reflexivity; rewrite (cmp_ptr_vp_ext m1 m2 Hvp); reflexivity
      | reflexivity]).
Qed.

Theorem eval_expr_lvalue_mem_agree : forall ge e le (R : base_id -> Prop) m1 m2,
  mem_agree_on R m1 m2 ->
  (forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs) ->
  (forall a v, eval_expr ge e le m1 a v ->
     (forall chunk b ofs v0,
        Mem.loadv chunk m1 (Vptr b ofs) = Some v0 -> R (Z.pos b)) ->
     eval_expr ge e le m2 a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m1 a b ofs bf ->
     (forall chunk b0 ofs0 v0,
        Mem.loadv chunk m1 (Vptr b0 ofs0) = Some v0 -> R (Z.pos b0)) ->
     eval_lvalue ge e le m2 a b ofs bf).
Proof.
  intros ge e le R m1 m2 Hag Hvp.
  apply eval_expr_lvalue_ind; intros; try (constructor; fail).
  - constructor. exact H.
  - constructor. apply H0. exact H1.
  - econstructor; [apply H0; exact H2 | rewrite <- (sem_unary_vp_ext m1 m2 Hvp); exact H1].
  - econstructor; [apply H0; exact H4 | apply H2; exact H4 | rewrite <- (sem_binary_vp_ext m1 m2 Hvp); exact H3].
  - econstructor; [apply H0; exact H2 | rewrite <- (sem_cast_vp_ext m1 m2 Hvp); exact H1].
  - eapply eval_Elvalue; [apply H0; exact H2 |].
    inversion H1; subst.
    + eapply deref_loc_value; [exact H3 |].
      unfold Mem.loadv in *. rewrite <- (Hag loc chunk (Ptrofs.unsigned ofs)).
      * exact H4.
      * apply (H2 chunk loc ofs v H4).
    + eapply deref_loc_reference; exact H3.
    + eapply deref_loc_copy; exact H3.
    + eapply deref_loc_bitfield.
      inversion H3; subst.
      econstructor; [eassumption | eassumption | eassumption | reflexivity |].
      match goal with
      | Hld : Mem.loadv ?ch m1 (Vptr ?b ?o) = Some _ |- _ =>
          unfold Mem.loadv in *;
          rewrite <- (Hag b ch (Ptrofs.unsigned o));
          [exact Hld | eapply H2; exact Hld]
      end.
  - eapply eval_Evar_local. exact H.
  - eapply eval_Evar_global; eassumption.
  - constructor. apply H0. exact H1.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Theorem eval_expr_mem_agree : forall ge e le (R : base_id -> Prop) m1 m2 a v,
  mem_agree_on R m1 m2 ->
  (forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs) ->
  (forall chunk b ofs v0, Mem.loadv chunk m1 (Vptr b ofs) = Some v0 -> R (Z.pos b)) ->
  eval_expr ge e le m1 a v ->
  eval_expr ge e le m2 a v.
Proof.
  intros ge e le R m1 m2 a v Hag Hvp HR Hev.
  exact (proj1 (eval_expr_lvalue_mem_agree ge e le R m1 m2 Hag Hvp) a v Hev HR).
Qed.

Theorem eval_lvalue_mem_agree : forall ge e le (R : base_id -> Prop) m1 m2 a b ofs bf,
  mem_agree_on R m1 m2 ->
  (forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs) ->
  (forall chunk b0 ofs0 v0, Mem.loadv chunk m1 (Vptr b0 ofs0) = Some v0 -> R (Z.pos b0)) ->
  eval_lvalue ge e le m1 a b ofs bf ->
  eval_lvalue ge e le m2 a b ofs bf.
Proof.
  intros ge e le R m1 m2 a b ofs bf Hag Hvp HR Hlv.
  exact (proj2 (eval_expr_lvalue_mem_agree ge e le R m1 m2 Hag Hvp) a b ofs bf Hlv HR).
Qed.

(** ========================================================================= *)
(** Section 3: [ClightBigstep.eval_funcall] Frame Separation & Replay Bridge  *)
(** ========================================================================= *)

Definition clight_i32 : type := Tint I32 Signed noattr.

(** Concrete [Sassign (Evar dst clight_i32) rhs] function body with zero local
    variables satisfies [frame_separated] on [mem_to_zstore] across
    [ClightBigstep.eval_funcall]. *)
Theorem eval_funcall_sassign_frame_separated :
  forall (ge : genv) f dst rhs bw R vargs m1 m2 m2' vres,
    fn_vars f = [] ->
    fn_body f = Ssequence (Sassign (Evar dst clight_i32) rhs) (Sreturn None) ->
    typeof rhs = clight_i32 ->
    Genv.find_symbol ge dst = Some bw ->
    mem_agree_on R m1 m2 ->
    (forall b ofs, Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs) ->
    Mem.valid_access m1 Mint32 bw 0 Writable ->
    (forall m e le v chunk b ofs v0,
       eval_expr ge e le m rhs v ->
       Mem.loadv chunk m (Vptr b ofs) = Some v0 ->
       R (Z.pos b)) ->
    eval_funcall function_entry2 ge m2 (Internal f) vargs E0 m2' vres ->
    agree_on (fun b => b <> Z.pos bw) (mem_to_zstore m2) (mem_to_zstore m2') /\
    exists m1',
      eval_funcall function_entry2 ge m1 (Internal f) vargs E0 m1' vres /\
      agree_on (fun b => b = Z.pos bw) (mem_to_zstore m1') (mem_to_zstore m2').
Proof.
  intros ge f dst rhs bw R vargs m1 m2 m2' vres Hvars Hbody Hty Hsym Hag Hvp Hva1 HR Hev.
  inversion Hev as [m0 f0 vargs0 t0 e0 le1_ le2_ m1_ m2_ out0 vres0 m3_ Hfe Hexec Hout Hfree | ]; subst.
  inversion Hfe as [Hnr1 Hnr2 Hdisj Halloc Hbind]; subst.
  rewrite Hvars in Halloc. inversion Halloc; subst e0 m1_.
  rewrite Hbody in Hexec.
  inversion Hexec; subst.
  - match goal with
    | He1 : exec_stmt _ ge _ ?le0 m2 (Sassign (Evar dst clight_i32) rhs) ?t1 ?le1' ?m1' Out_normal,
      He2 : exec_stmt _ ge _ ?le1' ?m1' (Sreturn None) ?t2 _ _ _,
      Hteq : ?t1 ** ?t2 = E0 |- _ =>
        destruct t1; [| discriminate]; simpl in *; subst t2;
        rename He1 into Hstep1, He2 into Hstep2
    end.
    inversion Hstep1 as [| ? ? ? ? ? loc0 ofs0 bf0 v2 v_cast m_st Hlv Hrhs Hcast Hass | | | | | | | | | | | | | |]; subst.
    inversion Hlv; subst;
      [match goal with Hn : empty_env ! dst = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
    assert (Heqloc : loc0 = bw) by congruence; subst loc0.
    inversion Hass as [v_s chunk_s m_s Hmode Hstv | |]; subst; [| discriminate].
    simpl in Hmode. inversion Hmode; subst chunk_s.
    unfold Mem.storev in Hstv. simpl in Hstv. rewrite Ptrofs.unsigned_zero in Hstv.
    destruct (zle (0 + size_chunk Mint32) Ptrofs.modulus); [| discriminate].
    inversion Hstep2; subst.
    unfold Clight.blocks_of_env in Hfree. simpl in Hfree. inversion Hfree; subst m2'.
    destruct (mem_store_preserves_outside _ m2 bw 0 v_cast _ (fun b => b = Z.pos bw) Hstv eq_refl)
      as [_ HagNW2].
    split; [exact HagNW2 |].
    assert (Hcast1 : Cop.sem_cast v2 (typeof rhs) clight_i32 m1 = Some v_cast) by
      (rewrite (sem_cast_vp_ext m1 m2 Hvp); exact Hcast).
    destruct (Mem.valid_access_store m1 Mint32 bw 0 v_cast Hva1) as [m1_st Hst1].
    exists m1_st. split.
    + eapply eval_funcall_internal with
        (e := empty_env) (m1 := m1) (m2 := m1_st) (out := Out_return None).
      * constructor; try assumption; [rewrite Hvars; constructor | exact Hbind].
      * rewrite Hbody.
        eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m1_st).
        -- econstructor.
           ++ eapply eval_Evar_global; [rewrite PTree.gempty; reflexivity | exact Hsym].
           ++ eapply eval_expr_mem_agree; [exact (mem_agree_on_sym _ _ _ Hag) | | | exact Hrhs].
              ** intros b ofs. symmetry. exact (Hvp b ofs).
              ** intros ch b ofs v0 Hld. exact (HR _ _ _ _ ch b ofs v0 Hrhs Hld).
           ++ exact Hcast1.
           ++ eapply assign_loc_value; [reflexivity |].
              unfold Mem.storev. simpl. rewrite Ptrofs.unsigned_zero.
              destruct (zle (0 + size_chunk Mint32) Ptrofs.modulus); [exact Hst1 | lia].
        -- constructor.
      * simpl in *. exact Hout.
      * unfold Clight.blocks_of_env. simpl. reflexivity.
    + intros b HbW. subst b. unfold mem_to_zstore. simpl.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1), (Mem.load_store_same _ _ _ _ _ _ Hstv).
      reflexivity.
  - exfalso.
    match goal with
    | He1 : exec_stmt _ ge _ _ m2 (Sassign _ _) _ _ _ ?o,
      Hneq : ?o <> Out_normal |- _ =>
        inversion He1; subst; apply Hneq; reflexivity
    end.
Qed.

(** Concretization of [prod_state] directly to CompCert [Memory.mem]. *)
Definition gamma_clight_prod (d : prod_state) (m : mem) : Prop :=
  prod_gamma vm_domain rs_domain d (mem_to_zstore m).

Definition clight_opt_z_to_val (oz : option Z) : val :=
  match oz with
  | None => Vundef
  | Some z => Vint (Int.repr z)
  end.

Definition clight_call_sem
  (ge : genv) (fd_of : kf_id -> option function)
  (kf : kf_id) (args : list (option Z)) (s1 s2 : store Z) : Prop :=
  exists f m1 m2 vres,
    fd_of kf = Some f /\
    agree_on (fun _ => True) s1 (mem_to_zstore m1) /\
    agree_on (fun _ => True) s2 (mem_to_zstore m2) /\
    eval_funcall function_entry2 ge m1 (Internal f) (map clight_opt_z_to_val args) E0 m2 vres.

Theorem clight_memexec_eval_funcall_sound :
  forall ge fd_of (cache : memexec_cache prod_state Z (option Z))
         kf args cur_st (outs : list (Z * prod_state)) cid m_in m_out f vres,
    (forall p, prod_wf vm_domain rs_domain p ->
       exists s0, prod_gamma vm_domain rs_domain p s0) ->
    cache_sound prod_vm_rs_domain (clight_call_sem ge fd_of) cache ->
    fd_of kf = Some f ->
    prod_wf vm_domain rs_domain cur_st ->
    reuse_previous_call prod_vm_rs_domain opt_z_eqb kf args cur_st cache = Some (outs, cid) ->
    gamma_clight_prod cur_st m_in ->
    eval_funcall function_entry2 ge m_in (Internal f) (map clight_opt_z_to_val args) E0 m_out vres ->
    exists k d_out, In (k, d_out) outs /\ gamma_clight_prod d_out m_out.
Proof.
  intros ge fd_of cache kf args cur_st outs cid m_in m_out f vres Hne Hcache Hfd Wcur Hreuse Gin Hev.
  unfold gamma_clight_prod in *.
  eapply api_reuse_call_prod_sound with (sem := clight_call_sem ge fd_of) (s_in := mem_to_zstore m_in);
    try eassumption.
  exists f, m_in, m_out, vres.
  split; [exact Hfd | split; [apply agree_on_refl | split; [apply agree_on_refl | exact Hev]]].
Qed.

(** ========================================================================= *)
(** Section 4: Worked End-to-End Clight Call-Cache and Program Theorems       *)
(** ========================================================================= *)

Definition ex_id_src : ident := 1%positive.
Definition ex_id_dst : ident := 2%positive.
Definition ex_id_main : ident := 3%positive.
Definition ex_id_f : ident := 4%positive.

Definition ex_fn_copy : function := {|
  fn_return := Tvoid;
  fn_callconv := cc_default;
  fn_params := [];
  fn_vars := [];
  fn_temps := [];
  fn_body := Ssequence
               (Sassign (Evar ex_id_dst clight_i32) (Evar ex_id_src clight_i32))
               (Sreturn None)
|}.

Definition ex_fn_main : function := {|
  fn_return := clight_i32;
  fn_callconv := cc_default;
  fn_params := [];
  fn_vars := [];
  fn_temps := [];
  fn_body := Sreturn (Some (Econst_int (Int.repr 7) clight_i32))
|}.

Definition ex_prog_defs : list (ident * globdef fundef type) :=
  [(ex_id_src, Gvar {| gvar_info := clight_i32; gvar_init := [Init_int32 (Int.repr 5)];
                       gvar_readonly := false; gvar_volatile := false |});
   (ex_id_dst, Gvar {| gvar_info := clight_i32; gvar_init := [Init_int32 (Int.repr 0)];
                       gvar_readonly := false; gvar_volatile := false |});
   (ex_id_f, Gfun (Internal ex_fn_copy));
   (ex_id_main, Gfun (Internal ex_fn_main))].

(** Worked cached-call soundness theorem:
    On any CompCert global environment [ge] where [ex_id_src] maps to [b_src]
    and [ex_id_dst] maps to [b_dst], if a cached analysis of [ex_fn_copy]
    recorded [src in [5, 5], dst in [5, 5]] from an input memory [m_orig],
    and we replay the cache at a new memory [m_cur] whose unrelated blocks
    changed arbitrarily while [src = 5], then the replayed [prod_state]
    soundly over-approximates [m_out] from [ClightBigstep.eval_funcall]. *)
Theorem clight_worked_cached_call_sound :
  forall (ge : genv) b_src b_dst m_orig m_cur m_out vres,
    Genv.find_symbol ge ex_id_src = Some b_src ->
    Genv.find_symbol ge ex_id_dst = Some b_dst ->
    b_src <> b_dst ->
    Z.pos b_src < Z.pos b_dst ->
    Mem.load Mint32 m_orig b_src 0 = Some (Vint (Int.repr 5)) ->
    Mem.valid_access m_orig Mint32 b_dst 0 Writable ->
    Mem.load Mint32 m_cur b_src 0 = Some (Vint (Int.repr 5)) ->
    Mem.valid_access m_cur Mint32 b_dst 0 Writable ->
    (forall ch b ofs v0,
       Mem.loadv ch m_cur (Vptr b ofs) = Some v0 ->
       eval_expr ge empty_env (PTree.empty val) m_cur (Evar ex_id_src clight_i32) (Vint (Int.repr 5)) ->
       b = b_src) ->
    eval_funcall function_entry2 ge m_cur (Internal ex_fn_copy) [] E0 m_out vres ->
    let d_cur : prod_state := ([(Z.pos b_src, (5, 5)); (Z.pos b_dst, (99, 99))], mk_rel_state [] []) in
    let d_prev : prod_state := ([(Z.pos b_src, (5, 5)); (Z.pos b_dst, (5, 5))], mk_rel_state [] []) in
    let cache : memexec_cache prod_state Z (option Z) :=
      [mk_cache_entry 4 [] [Z.pos b_src] ([(Z.pos b_src, (5, 5))], mk_rel_state [] [])
                      [Z.pos b_src; Z.pos b_dst] [(0, d_prev)] 1] in
    exists outs cid,
      reuse_previous_call prod_vm_rs_domain opt_z_eqb 4 [] d_cur cache = Some (outs, cid) /\
      cid = 1 /\
      forall k d_out, In (k, d_out) outs -> gamma_clight_prod d_out m_out.
Proof.
  intros ge b_src b_dst m_orig m_cur m_out vres
    HsymS HsymD Hne Hlt HldO HvaO HldC HvaC _ Hev d_cur d_prev cache.
  assert (Hreuse : reuse_previous_call prod_vm_rs_domain opt_z_eqb 4 [] d_cur cache =
                   Some ([(0, prod_reuse vm_domain rs_domain [Z.pos b_src; Z.pos b_dst] d_cur d_prev)], 1)).
  { unfold reuse_previous_call, cache, d_cur, prod_vm_rs_domain, product_domain. simpl.
    unfold prod_eqb, prod_filter. simpl.
    unfold vm_eqb, rs_eqb, vm_filter, rs_filter, am_filter, am_forall2. simpl.
    rewrite Pos.eqb_refl.
    replace (b_dst =? b_src)%positive with false by (symmetry; apply Pos.eqb_neq; exact (not_eq_sym Hne)).
    simpl.
    repeat (rewrite ?Pos.ltb_irrefl, ?Z.ltb_irrefl, ?Pos.compare_refl, ?Z.compare_refl, ?Pos.eqb_refl, ?Z.eqb_refl; simpl).
    reflexivity. }
  exists [(0, prod_reuse vm_domain rs_domain [Z.pos b_src; Z.pos b_dst] d_cur d_prev)], 1.
  split; [exact Hreuse | split; [reflexivity |]].
  intros k d_out Hin. destruct Hin as [Heq | []]. inversion Heq; subst k d_out.
  inversion Hev as [m0 f0 vargs0 t0 e0 le1_ le2_ m1_ m2_ out0 vres0 m3_ Hfe Hexec Hout Hfree | ]; subst.
  inversion Hfe as [Hnr1 Hnr2 Hdisj Halloc Hbind]; subst.
  simpl in Halloc. inversion Halloc; subst e0 m1_.
  simpl in Hexec.
  inversion Hexec; subst.
  - match goal with
    | He1 : exec_stmt _ ge _ _ m_cur (Sassign (Evar ex_id_dst clight_i32) (Evar ex_id_src clight_i32)) ?t1 ?le1' ?m1' Out_normal,
      He2 : exec_stmt _ ge _ ?le1' ?m1' (Sreturn None) ?t2 _ _ _,
      Hteq : ?t1 ** ?t2 = E0 |- _ =>
        destruct t1; [| discriminate]; simpl in *; subst t2;
        rename He1 into Hstep1, He2 into Hstep2
    end.
    inversion Hstep1 as [| ? ? ? ? ? loc0 ofs0 bf0 v2 v_cast m_st Hlv Hrhs Hcast Hass | | | | | | | | | | | | | |]; subst.
    inversion Hlv; subst;
      [match goal with Hn : empty_env ! ex_id_dst = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
    assert (Heqd : loc0 = b_dst) by congruence; subst loc0.
    inversion Hrhs; subst.
    match goal with
    | HlvR : eval_lvalue ge _ _ m_cur (Evar ex_id_src clight_i32) ?locR ?ofsR ?bfR,
      HderefR : deref_loc _ m_cur ?locR ?ofsR ?bfR _ |- _ =>
        rename HlvR into Hlv_r, HderefR into Hdr
    end.
    inversion Hlv_r; subst;
      [match goal with Hn : empty_env ! ex_id_src = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
    match goal with H : deref_loc _ m_cur ?lr _ _ _ |- _ =>
      assert (Heqs : lr = b_src) by congruence; subst lr end.
    inversion Hdr; subst; try (simpl in *; discriminate).
    match goal with
    | HmodeR : access_mode _ = By_value ?chR,
      HldR : Mem.loadv ?chR m_cur (Vptr b_src _) = Some _ |- _ =>
        rename HmodeR into Hmr, HldR into Hlr
    end.
    simpl in Hmr. inversion Hmr; subst.
    unfold Mem.loadv in Hlr. simpl in Hlr.
    rewrite Ptrofs.unsigned_zero in Hlr.
    rewrite HldC in Hlr. inversion Hlr; subst.
    simpl in Hcast; inversion Hcast; subst v_cast.
    try replace (cast_int_int I32 Signed (Int.repr 5)) with (Int.repr 5) in * by reflexivity.
    inversion Hass as [v_s chunk_s m_s HmodeW Hstv | |]; subst; try (simpl in *; discriminate).
    simpl in HmodeW. inversion HmodeW; subst chunk_s.
    unfold Mem.storev in Hstv. simpl in Hstv. rewrite Ptrofs.unsigned_zero in Hstv.
    destruct (zle (0 + size_chunk Mint32) Ptrofs.modulus); [| discriminate].
    inversion Hstep2; subst.
    unfold Clight.blocks_of_env in Hfree. simpl in Hfree. inversion Hfree; subst m_out.
    unfold gamma_clight_prod, prod_gamma, prod_reuse, d_cur, d_prev, vm_domain, rs_domain.
    simpl md_gamma. simpl md_reuse. simpl fst. simpl snd.
    split; [| unfold rs_gamma; intros p []].
    intros b lo hi Hfind. unfold vm_gamma, vm_reuse in Hfind.
    assert (Hsk1 : sorted_keys [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (99, 99))]) by
      (simpl; split; [exact Hlt | exact I]).
    assert (Hsk2 : sorted_keys [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (5, 5))]) by
      (simpl; split; [exact Hlt | exact I]).
    rewrite am_find_merge in Hfind by assumption.
    destruct (Z.eqb_spec b (Z.pos b_src)) as [Eb | Enb1].
    + subst b.
      assert (Hf1 : am_find (Z.pos b_src) [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (99, 99))] = Some (5, 5))
        by (simpl; rewrite Pos.eqb_refl; reflexivity).
      assert (Hf2 : am_find (Z.pos b_src) [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (5, 5))] = Some (5, 5))
        by (simpl; rewrite Pos.eqb_refl; reflexivity).
      rewrite Hf1, Hf2 in Hfind. simpl in Hfind.
      rewrite Pos.eqb_refl in Hfind. simpl in Hfind. inversion Hfind; subst lo hi.
      unfold mem_to_zstore. simpl.
      rewrite (mem_load_store_other_block _ _ _ _ _ _ _ _ _ Hstv Hne).
      rewrite HldC. change (Int.signed (Int.repr 5)) with 5. lia.
    + destruct (Z.eqb_spec b (Z.pos b_dst)) as [Ed | Enb2].
      * subst b.
        assert (Hf1 : am_find (Z.pos b_dst) [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (99, 99))] = Some (99, 99))
          by (cbn [am_find];
              rewrite (proj2 (Z.eqb_neq (Z.pos b_src) (Z.pos b_dst)) ltac:(lia)),
                      (proj2 (Z.ltb_ge (Z.pos b_dst) (Z.pos b_src)) ltac:(lia)), Z.eqb_refl;
              reflexivity).
        assert (Hf2 : am_find (Z.pos b_dst) [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (5, 5))] = Some (5, 5))
          by (cbn [am_find];
              rewrite (proj2 (Z.eqb_neq (Z.pos b_src) (Z.pos b_dst)) ltac:(lia)),
                      (proj2 (Z.ltb_ge (Z.pos b_dst) (Z.pos b_src)) ltac:(lia)), Z.eqb_refl;
              reflexivity).
        rewrite Hf1, Hf2 in Hfind. simpl in Hfind.
        rewrite Pos.eqb_refl, orb_true_r in Hfind. simpl in Hfind. inversion Hfind; subst lo hi.
        unfold mem_to_zstore. simpl.
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hstv). simpl.
        change (Int.signed (Int.repr 5)) with 5. lia.
      * destruct (am_find b [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (99, 99))]) as [c1 |] eqn:E1;
          destruct (am_find b [(Z.pos b_src, (5, 5)); (Z.pos b_dst, (5, 5))]) as [c2 |] eqn:E2;
          simpl in Hfind;
          [ exfalso; apply (am_find_In _ _ _ _ Hsk1) in E1;
            destruct E1 as [E1 | [E1 | []]]; inversion E1; congruence
          | exfalso; apply (am_find_In _ _ _ _ Hsk1) in E1;
            destruct E1 as [E1 | [E1 | []]]; inversion E1; congruence
          | exfalso; apply (am_find_In _ _ _ _ Hsk2) in E2;
            destruct E2 as [E2 | [E2 | []]]; inversion E2; congruence
          | discriminate ].
  - exfalso.
    match goal with
    | He1 : exec_stmt _ ge _ _ m_cur (Sassign _ _) _ _ _ ?o,
      Hneq : ?o <> Out_normal |- _ =>
        inversion He1; subst; apply Hneq; reflexivity
    end.
Qed.

(** Worked whole-program termination theorem against
    [ClightBigstep.bigstep_program_terminates]. *)
Theorem clight_worked_program_terminates_sound :
  forall p t r,
    Ctypes.prog_defs p = ex_prog_defs ->
    Ctypes.prog_main p = ex_id_main ->
    bigstep_program_terminates function_entry2 p t r ->
    Int.signed r = 7 /\
    prod_gamma vm_domain rs_domain
      ([(1, (7, 7))], mk_rel_state [] [])
      (fun b => if b =? 1 then Int.signed r else 0).
Proof.
  intros p t r Hdefs Hmain Hterm.
  inversion Hterm as [b f m0 m1 t0 r0 Hge Hinit Hsym Hfun Hty Hev]; subst.
  unfold Clight.globalenv, Ctypes.program_of_program in *.
  simpl in *. rewrite Hdefs, Hmain in *.
  assert (Hb : b = 4%positive).
  { revert Hsym. unfold ex_prog_defs, ex_id_main, ex_id_src, ex_id_dst, ex_id_f,
      Genv.globalenv, Genv.find_symbol, Genv.add_globals, Genv.add_global, Genv.empty_genv.
    simpl. intro Hsym0. inversion Hsym0. reflexivity. }
  subst b.
  assert (Hf : f = Internal ex_fn_main).
  { revert Hfun. unfold ex_prog_defs, ex_id_main, ex_id_src, ex_id_dst, ex_id_f,
      Genv.globalenv, Genv.find_funct_ptr, Genv.find_def, Genv.add_globals, Genv.add_global, Genv.empty_genv.
    simpl. intro Hfun0. inversion Hfun0. reflexivity. }
  subst f.
  inversion Hev as [m2 f2 vargs2 t2 e2 le2 le3 m3 m4 out2 vres2 m5 Hfe Hexec Hout Hfree | ]; subst.
  simpl in Hexec.
  inversion Hexec; subst.
  match goal with
  | Hv : eval_expr _ _ _ _ _ ?v0 |- _ => rename Hv into Hval
  end.
  inversion Hval; subst;
    try (match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inversion Hlv end).
  simpl in Hout. destruct Hout as [_ Hcast].
  unfold Cop.sem_cast in Hcast. vm_compute in Hcast. inversion Hcast; subst.
  split.
  - reflexivity.
  - split; [| intros q []].
    intros k lo hi Hfind. simpl fst in Hfind.
    apply am_find_In in Hfind; [| exact I].
    destruct Hfind as [E | []]; inversion E; subst.
    vm_compute. split; discriminate.
Qed.
