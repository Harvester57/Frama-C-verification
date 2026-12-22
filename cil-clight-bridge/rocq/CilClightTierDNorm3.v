(** * CilClightTierDNorm3: Round-2 CompCert 3.18 ClightBigstep-proved
      Tier D normalizers targeting the remaining live corpus clusters:
      1. Dead const-temp `KSIf` collapsing (`norm_tierd_const_temp_if_clight`):
         collapses `KSSet k (KEConstInt v _); KSIf (KETemp k _) t f` (and
         followed by `rest`) to `f` (`v mod 2^32 = 0`) or `t` (`v mod 2^32 <> 0`)
         whenever `k` is dead in the surviving branch and continuation
         (unlocks `DEBUG_LOG` across 8 `chrony` TUs).
      2. Negated-condition `KSIf` stripping (`norm_tierd_notnot_if_clight`):
         strips arbitrary leading `KEUnop BNotbool _ i32s` layers from `KSIf`
         conditions by flipping branches (collapses `if (!!e) t f` -> `if (e) t f`
         and residual `if (!e) f t` -> `if (e) t f`, unlocking `chrony/sched.c`).
      3. Pointer-assignment normalization (`norm_tierd_assign_ptr_clight`):
         - aligns `(void * )0` assigned to a function-pointer lval with CIL
           `(fn_ptr)0` (`chrony/local.c :: LCL_Initialise`),
         - strips volatile pointer-to-pointer casts on assignment to pointer
           lvals (`freertos/tasks.c :: uxTaskPriorityGet*`).
      4. Chained non-volatile assignment alignment
         (`norm_tierd_chained_assign_clight`): rewrites
         `KSSet k e; KSAssign lv1 (KETemp k ty); KSAssign lv2 (KETemp k ty)`
         (and with tail `rest`) to `KSAssign lv1 e; KSAssign lv2 lv1` when
         `lv1` is `KEVar x ty` (32-bit int, 64-bit long, float32, float64,
         or non-volatile pointer) or `KEField (KEVar s (BTstruct _ false)) f ty`
         (64-bit long, float32, float64, or non-volatile pointer), unconditionally
         sound even in bitfield programs (`chrony/local.c`).

    All four passes are unconditionally sound in CompCert 3.18 `ClightBigstep`
    with zero Admitted, zero custom axioms, and pure Z arithmetic in extracted
    OCaml. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightExprNorm CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.
Ltac inv_temp H :=
  inv H; [|match goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv Hlv end].

(* ========================================================================= *)
(* 1. Dead const-temp KSIf collapsing (`chrony` DEBUG_LOG)                   *)
(* ========================================================================= *)

Definition is_nonvol_int_btype (t : btype) : bool :=
  match t with
  | BTint _ _ false => true
  | _ => false
  end.

Definition const_int_is_zero (v : Z) : bool :=
  Z.eqb (Z.modulo v 4294967296) 0.

Lemma const_int_bool_val_sound : forall v sz sg m,
  Cop.bool_val (Vint (Int.repr v)) (Ctypes.Tint sz sg Ctypes.noattr) m =
  Some (negb (const_int_is_zero v)).
Proof.
  intros v sz sg m.
  destruct sz; unfold Cop.bool_val, Cop.classify_bool, const_int_is_zero; simpl;
    f_equal; f_equal; unfold Int.eq; rewrite Int.unsigned_repr_eq, Int.unsigned_zero;
    change Int.modulus with 4294967296;
    (destruct (Z.eqb (v mod 4294967296) 0) eqn:Ez;
     [apply Z.eqb_eq in Ez; rewrite Ez; destruct (zeq 0 0); [reflexivity | lia]
     |apply Z.eqb_neq in Ez; destruct (zeq (v mod 4294967296) 0); [lia | reflexivity]]).
Qed.

Fixpoint norm_tierd_const_temp_if_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet k (KEConstInt v cty)) rest =>
      let rest' := norm_tierd_const_temp_if_aux after rest in
      if Z.gtb k 0 && is_nonvol_int_btype cty && negb (after (pos_of_z k)) then
        match rest' with
        | KSIf (KETemp k' ty') t f =>
            if Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty' then
              let surv := if const_int_is_zero v then f else t in
              if negb (sc_stmt_reads_id (pos_of_z k) surv) then surv
              else KSSeq (KSSet k (KEConstInt v cty)) rest'
            else KSSeq (KSSet k (KEConstInt v cty)) rest'
        | KSSeq (KSIf (KETemp k' ty') t f) tl =>
            if Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty' then
              let surv := if const_int_is_zero v then f else t in
              if negb (sc_stmt_reads_id (pos_of_z k) surv) &&
                 negb (sc_stmt_reads_id (pos_of_z k) tl) then
                KSSeq surv tl
              else KSSeq (KSSet k (KEConstInt v cty)) rest'
            else KSSeq (KSSet k (KEConstInt v cty)) rest'
        | _ => KSSeq (KSSet k (KEConstInt v cty)) rest'
        end
      else KSSeq (KSSet k (KEConstInt v cty)) rest'
  | KSSeq a b =>
      let b' := norm_tierd_const_temp_if_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_const_temp_if_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_const_temp_if_aux after t) (norm_tierd_const_temp_if_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_const_temp_if_aux la b) (norm_tierd_const_temp_if_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_const_temp_if_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_const_temp_if_aux after b)
  | other => other
  end.

Definition norm_tierd_const_temp_if_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_const_temp_if_aux (fun _ => false) s.

Lemma norm_tierd_const_temp_if_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_const_temp_if_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_const_temp_if_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct rhs as [v cty| | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_const_temp_if_aux after s2) in *.
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    destruct (Z.gtb k 0 && is_nonvol_int_btype cty && negb (after (pos_of_z k)));
      [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| | | | | |t1 t2|c bt bf| | | | | | | |];
      try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct t1 as [| | | | | | |c bt bf| | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct c as [| | | | |k' ty'| | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty');
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      cbv zeta in Hrd.
      destruct (const_int_is_zero v);
        (destruct (negb (sc_stmt_reads_id (pos_of_z k) _) && negb (sc_stmt_reads_id (pos_of_z k) t2));
         [simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hs|Ht];
          [assert (Hr : sc_stmt_reads_id id (KSSeq (KSIf (KETemp k' ty') bt bf) t2) = true)
             by (simpl; rewrite Hs; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
           exact (IHr' Hr)
          |assert (Hr : sc_stmt_reads_id id (KSSeq (KSIf (KETemp k' ty') bt bf) t2) = true)
             by (simpl; rewrite Ht; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
           exact (IHr' Hr)]
         |exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)]).
    + destruct c as [| | | | |k' ty'| | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty');
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      cbv zeta in Hrd.
      destruct (const_int_is_zero v);
        (destruct (negb (sc_stmt_reads_id (pos_of_z k) _));
         [simpl in |- *;
          assert (Hr : sc_stmt_reads_id id (KSIf (KETemp k' ty') bt bf) = true)
            by (simpl; rewrite Hrd; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
          exact (IHr' Hr)
         |exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)]).
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierd_const_temp_if_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_const_temp_if_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_const_temp_if_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_const_temp_if_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_const_temp_if_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |]; try exact Hgen.
    destruct rhs as [v cty| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_const_temp_if_aux after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet k (KEConstInt v cty)) r')
                                         (KSSeq (KSSet k (KEConstInt v cty)) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]).
    destruct (Z.gtb k 0 && is_nonvol_int_btype cty && negb (after (pos_of_z k))) eqn:Ek; [|exact Hdef].
    repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ Hcty] Haf]; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z k)) by (exact (Hna _ Haf)).
    destruct r' as [| | | | | |t1 t2|c bt bf| | | | | | | |] eqn:Er; try exact Hdef.
    + destruct t1 as [| | | | | | |c bt bf| | | | | | | |]; try exact Hdef.
      destruct c as [| | | | |k' ty'| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty') eqn:Ec; [|exact Hdef].
      apply andb_true_iff in Ec as [Heq Hty']; apply Pos.eqb_eq in Heq.
      cbv zeta; set (surv := if const_int_is_zero v then bf else bt).
      destruct (negb (sc_stmt_reads_id (pos_of_z k) surv) &&
                negb (sc_stmt_reads_id (pos_of_z k) t2)) eqn:Enr; [|exact Hdef].
      apply andb_true_iff in Enr as [Hns Hnt]; apply negb_true_iff in Hns; apply negb_true_iff in Hnt.
      destruct cty as [|sz sg [|]| | | | | | |]; try discriminate;
      destruct ty' as [|sz' sg' [|]| | | | | | |]; try discriminate.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSeq surv t2) P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hx2 HagA]].
      set (le_k := Maps.PTree.set (pos_of_z k) (Vint (Int.repr v)) le2).
      assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le2 le_k)
        by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity).
      assert (Hnr_seq : sc_stmt_reads_id (pos_of_z k) (KSSeq surv t2) = false)
        by (simpl; rewrite Hns, Hnt; reflexivity).
      destruct (exec_stmt_te_agree fe ge e (KSSeq surv t2) le2 le_k m tr le2a m' out Hx2
                  (fun id => id <> pos_of_z k)
                  (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_k) as [le_t [Hst Hag_t]].
      assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                      (to_clight_stmt (norm_tierd_const_temp_if_aux after s2)) tr le_t m' out).
      { change (norm_tierd_const_temp_if_aux after s2) with r'; rewrite Er; simpl in Hst |- *.
        inv Hst.
        - eapply ClightBigstep.exec_Sseq_1; [|eassumption].
          eapply ClightBigstep.exec_Sifthenelse with (b := negb (const_int_is_zero v));
            [ apply Clight.eval_Etempvar; unfold le_k; rewrite <- Heq, Maps.PTree.gss; reflexivity
            | exact (const_int_bool_val_sound v (to_intsize sz') (to_signedness sg') m)
            | unfold surv in *; destruct (const_int_is_zero v); simpl; eassumption ].
        - eapply ClightBigstep.exec_Sseq_2; [|assumption].
          eapply ClightBigstep.exec_Sifthenelse with (b := negb (const_int_is_zero v));
            [ apply Clight.eval_Etempvar; unfold le_k; rewrite <- Heq, Maps.PTree.gss; reflexivity
            | exact (const_int_bool_val_sound v (to_intsize sz') (to_signedness sg') m)
            | unfold surv in *; destruct (const_int_is_zero v); simpl; eassumption ]. }
      destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]].
      exists le2'; split.
      * simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sset; apply Clight.eval_Econst_int | exact Hs2].
      * intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
          exact (Hag2 id Hid).
    + destruct c as [| | | | |k' ty'| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k) (pos_of_z k') && is_nonvol_int_btype ty') eqn:Ec; [|exact Hdef].
      apply andb_true_iff in Ec as [Heq Hty']; apply Pos.eqb_eq in Heq.
      cbv zeta; set (surv := if const_int_is_zero v then bf else bt).
      destruct (negb (sc_stmt_reads_id (pos_of_z k) surv)) eqn:Hns; [|exact Hdef].
      apply negb_true_iff in Hns.
      destruct cty as [|sz sg [|]| | | | | | |]; try discriminate;
      destruct ty' as [|sz' sg' [|]| | | | | | |]; try discriminate.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e surv P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hx2 HagA]].
      set (le_k := Maps.PTree.set (pos_of_z k) (Vint (Int.repr v)) le2).
      assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le2 le_k)
        by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity).
      destruct (exec_stmt_te_agree fe ge e surv le2 le_k m tr le2a m' out Hx2
                  (fun id => id <> pos_of_z k)
                  (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_k) as [le_t [Hst Hag_t]].
      assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                      (to_clight_stmt (norm_tierd_const_temp_if_aux after s2)) tr le_t m' out).
      { change (norm_tierd_const_temp_if_aux after s2) with r'; rewrite Er; simpl.
        eapply ClightBigstep.exec_Sifthenelse with (b := negb (const_int_is_zero v));
          [ apply Clight.eval_Etempvar; unfold le_k; rewrite <- Heq, Maps.PTree.gss; reflexivity
          | exact (const_int_bool_val_sound v (to_intsize sz') (to_signedness sg') m)
          | unfold surv in *; destruct (const_int_is_zero v); simpl; exact Hst ]. }
      destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]].
      exists le2'; split.
      * simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sset; apply Clight.eval_Econst_int | exact Hs2].
      * intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
          exact (Hag2 id Hid).
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_const_temp_if_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_const_temp_if_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_const_temp_if_aux la) cs id
                     (fun b0 H0 => norm_tierd_const_temp_if_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_const_temp_if_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_const_temp_if_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_const_temp_if_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 2. Recursive BNotbool KSIf stripping (`chrony/sched.c` `if (!!e)`)        *)
(* ========================================================================= *)

Fixpoint strip_notbool_if_clight (c : clight_expr) (t f : clight_stmt) : clight_stmt :=
  match c with
  | KEUnop BNotbool inner (BTint BI32 BSigned false) =>
      strip_notbool_if_clight inner f t
  | _ => KSIf c t f
  end.

Fixpoint norm_tierd_notnot_if_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => KSSeq (norm_tierd_notnot_if_clight a) (norm_tierd_notnot_if_clight b)
  | KSIf c t f =>
      strip_notbool_if_clight c (norm_tierd_notnot_if_clight t) (norm_tierd_notnot_if_clight f)
  | KSLoop b i => KSLoop (norm_tierd_notnot_if_clight b) (norm_tierd_notnot_if_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_notnot_if_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_notnot_if_clight b)
  | other => other
  end.

Lemma strip_notbool_if_clight_sound : forall fe ge e c t f le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (strip_notbool_if_clight c t f)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSIf c t f)) tr le' m' out.
Proof.
  intros fe ge e c; induction c; intros t f le m tr le' m' out Hx; try exact Hx.
  destruct op; try exact Hx; destruct ty as [|[] [] []| | | | | | |]; try exact Hx.
  simpl in Hx; pose proof (IHc f t le m tr le' m' out Hx) as Hinner; clear Hx.
  simpl in Hinner |- *; inv Hinner.
  eapply ClightBigstep.exec_Sifthenelse with (b := negb b).
  - eapply Clight.eval_Eunop; [eassumption|].
    cbn [Cop.sem_unary_operation]; unfold Cop.sem_notbool;
      match goal with Hbv : Cop.bool_val _ _ _ = Some b |- _ => rewrite Hbv; reflexivity end.
  - destruct b; reflexivity.
  - destruct b; assumption.
Qed.

Theorem norm_tierd_notnot_if_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_notnot_if_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_notnot_if_clight] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - apply strip_notbool_if_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; destruct b; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 3. Pointer assignment alignment: (void * )0 -> (fn_ptr)0 & vol ptr casts  *)
(* ========================================================================= *)

Definition norm_assign_ptr_rhs_clight (lv rhs : clight_expr) : clight_expr :=
  match clight_typeof lv with
  | BTpointer el1 false =>
      match rhs with
      | KECast e (BTpointer el2 false) =>
          match el1, e, el2 with
          | BTfunction pts ret, KEConstInt 0 (BTint BI32 BSigned false), BTvoid =>
              KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer (BTfunction pts ret) false)
          | _, _, _ =>
              match clight_typeof e with
              | BTpointer _ true => e
              | _ => rhs
              end
          end
      | _ => rhs
      end
  | _ => rhs
  end.

Fixpoint norm_tierd_assign_ptr_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign lv (norm_assign_ptr_rhs_clight lv rhs)
  | KSSeq a b => KSSeq (norm_tierd_assign_ptr_clight a) (norm_tierd_assign_ptr_clight b)
  | KSIf c t f => KSIf c (norm_tierd_assign_ptr_clight t) (norm_tierd_assign_ptr_clight f)
  | KSLoop b i => KSLoop (norm_tierd_assign_ptr_clight b) (norm_tierd_assign_ptr_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_assign_ptr_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_assign_ptr_clight b)
  | other => other
  end.

Lemma sem_cast_volptr_factor : forall v t0 t1 t2 m v',
  Cop.sem_cast v (Ctypes.Tpointer t0 (Ctypes.mk_attr true None)) (Ctypes.Tpointer t2 Ctypes.noattr) m = Some v' ->
  exists v1,
    Cop.sem_cast v (Ctypes.Tpointer t0 (Ctypes.mk_attr true None)) (Ctypes.Tpointer t1 Ctypes.noattr) m = Some v1 /\
    Cop.sem_cast v1 (Ctypes.Tpointer t1 Ctypes.noattr) (Ctypes.Tpointer t2 Ctypes.noattr) m = Some v'.
Proof.
  intros v t0 t1 t2 m v' Hc; unfold Cop.sem_cast in *; simpl in *;
    change Archi.ptr64 with true in *;
    destruct v; simpl in *; try discriminate; inv Hc; eexists; split; reflexivity.
Qed.

Lemma norm_assign_ptr_rhs_clight_sound : forall fe ge e lv rhs le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSAssign lv (norm_assign_ptr_rhs_clight lv rhs))) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSAssign lv rhs)) tr le' m' out.
Proof.
  intros fe ge e lv rhs le m tr le' m' out Hx; unfold norm_assign_ptr_rhs_clight in Hx.
  destruct (clight_typeof lv) as [| | | |el1 [|]| | | |] eqn:El; try exact Hx.
  destruct rhs as [| | | | | | | | | |e0 ty2| | |]; try exact Hx.
  destruct ty2 as [| | | |el2 [|]| | | |]; try exact Hx.
  assert (Hvol :
    ClightBigstep.exec_stmt fe ge e le m
      (to_clight_stmt (KSAssign lv (match clight_typeof e0 with BTpointer _ true => e0 | _ => KECast e0 (BTpointer el2 false) end)))
      tr le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSAssign lv (KECast e0 (BTpointer el2 false)))) tr le' m' out).
  { intro Hv; destruct (clight_typeof e0) as [| | | |el0 [|]| | | |] eqn:Ee0; try exact Hv.
    simpl in Hv |- *; inv Hv.
    lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr lv) _ _ _,
                        Hrv : Clight.eval_expr _ _ _ _ (to_clight_expr e0) ?v0,
                        Hca : Cop.sem_cast ?v0 _ _ m = Some ?v',
                        Has : Clight.assign_loc _ _ m _ _ _ ?v' m' |- _ =>
      rewrite !to_clight_expr_typeof, El, Ee0 in Hca; simpl in Hca;
      destruct (sem_cast_volptr_factor v0 (to_ctype el0) (to_ctype el2) (to_ctype el1) m v' Hca) as [v1 [Hc1 Hc2]];
      eapply ClightBigstep.exec_Sassign;
        [exact Hlv
        |eapply Clight.eval_Ecast; [exact Hrv | rewrite to_clight_expr_typeof, Ee0; exact Hc1]
        |rewrite to_clight_expr_typeof, El; simpl; exact Hc2
        |exact Has] end. }
  destruct el1 as [| | | | | | | |pts ret]; try exact (Hvol Hx).
  destruct e0 as [z ty0| | | | | | | | | | | | |]; try exact (Hvol Hx).
  destruct z; try exact (Hvol Hx).
  destruct ty0 as [|[] [] []| | | | | | |]; try exact (Hvol Hx).
  destruct el2; try exact (Hvol Hx).
  simpl in Hx |- *; inv Hx.
  lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr lv) _ _ _,
                      Hrv : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v1,
                      Hca : Cop.sem_cast ?v1 _ _ m = Some ?v',
                      Has : Clight.assign_loc _ _ m _ _ _ ?v' m' |- _ =>
    inv Hrv; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Ecast _ _) _ _ _ |- _ => inv H end];
    lazymatch goal with Hci : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?vz,
                        Hc0 : Cop.sem_cast ?vz _ _ m = Some ?v1' |- _ =>
      inv Hci; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Econst_int _ _) _ _ _ |- _ => inv H end];
      rewrite to_clight_expr_typeof, El in Hca;
      unfold Cop.sem_cast in Hc0, Hca; simpl in Hc0, Hca; change Archi.ptr64 with true in Hc0, Hca;
      inv Hc0; inv Hca;
      eapply ClightBigstep.exec_Sassign;
        [exact Hlv
        |eapply Clight.eval_Ecast;
          [apply Clight.eval_Econst_int
          |unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]
        |rewrite to_clight_expr_typeof, El; unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity
        |exact Has] end end.
Qed.

Theorem norm_tierd_assign_ptr_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_assign_ptr_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_assign_ptr_clight] in *; try exact Hx.
  - exact (norm_assign_ptr_rhs_clight_sound fe ge e l r le m tr le' m' out Hx).
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; destruct b; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. Chained non-volatile assignment alignment (`chrony/local.c`)           *)
(*    $k = e; lv1 = $k; lv2 = $k  -->  lv1 = e; lv2 = lv1                    *)
(* ========================================================================= *)

Definition is_store_load_exact_tierd (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Definition is_nonint_exact_tierd (t : btype) : bool :=
  match t with
  | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Definition is_chain_lval_clight (lv : clight_expr) : bool :=
  match lv with
  | KEVar _ ty => is_store_load_exact_tierd ty
  | KEField (KEVar _ (BTstruct _ false)) _ ty => is_nonint_exact_tierd ty
  | _ => false
  end.

Lemma store_load_exact_tierd_spec : forall ty v m v' ce loc ofs bf m1 v2,
  is_store_load_exact_tierd ty = true ->
  (bf = Ctypes.Full \/ is_nonint_exact_tierd ty = true) ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' ->
  Clight.assign_loc ce (to_ctype ty) m loc ofs bf v' m1 ->
  Clight.deref_loc (to_ctype ty) m1 loc ofs bf v2 ->
  v' = v /\ v2 = v.
Proof.
  intros ty v m v' ce loc ofs bf m1 v2 Hty Hbf Hc Has Hdr.
  assert (Hcast : v' = v /\ Ctypes.type_is_volatile (to_ctype ty) = false /\
    (is_nonint_exact_tierd ty = true -> forall n, v <> Vint n) /\
    exists ch, Ctypes.access_mode (to_ctype ty) = Ctypes.By_value ch /\ Val.load_result ch v = v).
  { destruct ty as [|[] [] []|[] []|[] []|? []| | | |]; simpl in Hty; try discriminate;
      unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
      destruct v; simpl in Hc; try discriminate; inv Hc;
      (repeat split; try (intros ? ?; discriminate);
       eexists; split; [reflexivity | try reflexivity; unfold Mptr; change Archi.ptr64 with true; reflexivity]). }
  destruct Hcast as [-> [Hnv [Hni [ch [Ham Hlr]]]]].
  assert (Hfull : bf = Ctypes.Full).
  { destruct Hbf as [->|Hni_b]; [reflexivity|].
    inv Has; try reflexivity.
    lazymatch goal with Hsbf : Cop.store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsbf end.
    exfalso; exact (Hni Hni_b _ eq_refl). }
  subst bf; split; [reflexivity|].
  inv Has; try congruence.
  rewrite Ham in H; inv H.
  inv Hdr; try congruence.
  rewrite Ham in H; inv H.
  lazymatch goal with Hst : Mem.storev ?c m (Vptr loc ofs) v = Some m1,
                      Hld : Mem.loadv ?c m1 (Vptr loc ofs) = Some v2 |- _ =>
    unfold Mem.storev in Hst; unfold Mem.loadv in Hld;
    destruct (zle (Ptrofs.unsigned ofs + size_chunk c) Ptrofs.modulus); [|discriminate];
    pose proof (Mem.load_store_same c m loc (Ptrofs.unsigned ofs) v m1 Hst) as Hls;
    rewrite Hld in Hls; inv Hls; exact Hlr end.
Qed.

Lemma chain_lval_det_and_exact : forall ge e le m m1 lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2,
  is_chain_lval_clight lv = true ->
  Clight.eval_lvalue ge e le m (to_clight_expr lv) loc1 ofs1 bf1 ->
  Cop.sem_cast v (to_ctype (clight_typeof lv)) (to_ctype (clight_typeof lv)) m = Some v' ->
  Clight.assign_loc (genv_cenv ge) (to_ctype (clight_typeof lv)) m loc1 ofs1 bf1 v' m1 ->
  Clight.eval_lvalue ge e le m1 (to_clight_expr lv) loc2 ofs2 bf2 ->
  Clight.deref_loc (to_ctype (clight_typeof lv)) m1 loc2 ofs2 bf2 v2 ->
  v' = v /\ v2 = v.
Proof.
  intros ge e le m m1 lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2 Hlv Hl1 Hca Has Hl2 Hdr.
  destruct lv as [| | | |x ty| | | | | | |base f ty| |]; simpl in Hlv; try discriminate.
  - simpl in Hl1, Hl2, Hca, Has, Hdr.
    assert (Heq : loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = bf2 /\ bf1 = Ctypes.Full)
      by (inv Hl1; inv Hl2; repeat split; congruence).
    destruct Heq as [<- [<- [<- Hbf]]].
    eapply store_load_exact_tierd_spec; [exact Hlv | left; exact Hbf | exact Hca | exact Has | exact Hdr].
  - destruct base as [| | | |s [| | | | | |cid [|]| |]| | | | | | | | |]; try discriminate.
    simpl in Hl1, Hl2, Hca, Has, Hdr.
    inv Hl1; [|simpl in *; discriminate]; inv Hl2; [|simpl in *; discriminate].
    lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ m (Clight.Evar _ _) (Vptr ?b1 ?o1),
      Hb : Clight.eval_expr _ _ _ m1 (Clight.Evar _ _) (Vptr ?b2 ?o2) |- _ =>
      inv Ha; inv Hb;
      lazymatch goal with
      | Hla : Clight.eval_lvalue _ _ _ m (Clight.Evar _ _) _ _ _,
        Hda : Clight.deref_loc _ m _ _ _ (Vptr b1 o1),
        Hlb : Clight.eval_lvalue _ _ _ m1 (Clight.Evar _ _) _ _ _,
        Hdb : Clight.deref_loc _ m1 _ _ _ (Vptr b2 o2) |- _ =>
        assert (Hb12 : b1 = b2 /\ o1 = o2) by
          (inv Hla; inv Hda; simpl in *; try discriminate;
           inv Hlb; inv Hdb; simpl in *; try discriminate; split; congruence);
        destruct Hb12 as [<- <-] end end.
    simpl in *; repeat match goal with H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => inv H end;
    lazymatch goal with
    | H1 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?c1,
      H2 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?c2 |- _ =>
      rewrite H1 in H2; inv H2 end.
    lazymatch goal with
    | Hf1 : Ctypes.field_offset _ _ _ = Errors.OK (?d1, bf1),
      Hf2 : Ctypes.field_offset _ _ _ = Errors.OK (?d2, bf2) |- _ =>
      rewrite Hf1 in Hf2; inv Hf2 end.
    assert (Hsl : is_store_load_exact_tierd ty = true)
      by (destruct ty as [| |? []|? []|? []| | | |]; simpl in Hlv |- *; try discriminate; reflexivity).
    eapply store_load_exact_tierd_spec; [exact Hsl | right; exact Hlv | exact Hca | exact Has | exact Hdr].
Qed.

Definition is_pure_const_kexpr (e : clight_expr) : bool :=
  match e with
  | KEConstInt _ (BTint _ _ false)
  | KEConstLong _ (BTlong _ false)
  | KEConstFloat32 _ (BTfloat BF32 false)
  | KEConstFloat64 _ (BTfloat BF64 false) => true
  | KECast (KEConstInt 0 (BTint BI32 BSigned false)) (BTpointer _ false) => true
  | _ => false
  end.

Fixpoint norm_tierd_chained_assign_aux (allow_const : bool) (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet k e) rest =>
      let rest' := norm_tierd_chained_assign_aux allow_const after rest in
      let kid := pos_of_z k in
      let ty := clight_typeof e in
      if Z.gtb k 0 && negb (after kid) && negb (sc_expr_reads_id kid e) && (allow_const || negb (is_pure_const_kexpr e)) then
        match rest' with
        | KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSAssign lv2 (KETemp k2 ty2)) =>
            if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
               btype_eqb ty1 ty && btype_eqb ty2 ty &&
               btype_eqb (clight_typeof lv1) ty &&
               is_chain_lval_clight lv1 &&
               negb (sc_expr_reads_id kid lv1) && negb (sc_expr_reads_id kid lv2) then
              KSSeq (KSAssign lv1 e) (KSAssign lv2 lv1)
            else KSSeq (KSSet k e) rest'
        | KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSSeq (KSAssign lv2 (KETemp k2 ty2)) tl) =>
            if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
               btype_eqb ty1 ty && btype_eqb ty2 ty &&
               btype_eqb (clight_typeof lv1) ty &&
               is_chain_lval_clight lv1 &&
               negb (sc_expr_reads_id kid lv1) && negb (sc_expr_reads_id kid lv2) &&
               negb (sc_stmt_reads_id kid tl) then
              KSSeq (KSAssign lv1 e) (KSSeq (KSAssign lv2 lv1) tl)
            else KSSeq (KSSet k e) rest'
        | _ => KSSeq (KSSet k e) rest'
        end
      else KSSeq (KSSet k e) rest'
  | KSSeq a b =>
      let b' := norm_tierd_chained_assign_aux allow_const after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_chained_assign_aux allow_const la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_chained_assign_aux allow_const after t) (norm_tierd_chained_assign_aux allow_const after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_chained_assign_aux allow_const la b) (norm_tierd_chained_assign_aux allow_const la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_chained_assign_aux allow_const la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_chained_assign_aux allow_const after b)
  | other => other
  end.

Definition norm_tierd_chained_assign_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_chained_assign_aux false (fun _ => false) s.

Definition norm_tierd_chained_assign_const_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_chained_assign_aux true (fun _ => false) s.

Lemma chain_lval_reads_no_id : forall lv id,
  is_chain_lval_clight lv = true ->
  sc_expr_reads_id id lv = false.
Proof.
  intros lv id H; destruct lv as [| | | | | | | | | | |base f ty| |]; try discriminate; [reflexivity|].
  destruct base as [| | | |s [| | | | | |cid [|]| |]| | | | | | | | |]; try discriminate; reflexivity.
Qed.

Lemma norm_tierd_chained_assign_aux_reads_sub : forall allow_const s after id,
  sc_stmt_reads_id id (norm_tierd_chained_assign_aux allow_const after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros allow_const s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_chained_assign_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_chained_assign_aux allow_const after s2) in *.
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    cbv zeta in Hrd.
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && negb (sc_expr_reads_id (pos_of_z k) rhs) && (allow_const || negb (is_pure_const_kexpr rhs)));
      [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| | | | | |a1 a2| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct a1 as [|lv1 r1| | | | | | | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct r1 as [| | | | |k1 ty1| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct a2 as [|lv2 r2| | | | |b1 b2| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct r2 as [| | | | |k2 ty2| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                btype_eqb ty1 (clight_typeof rhs) && btype_eqb ty2 (clight_typeof rhs) &&
                btype_eqb (clight_typeof lv1) (clight_typeof rhs) &&
                is_chain_lval_clight lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv1) &&
                negb (sc_expr_reads_id (pos_of_z k) lv2)) eqn:Eg;
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[_ _] _] _] _] Hcl] _] _].
      simpl in Hrd |- *; rewrite (chain_lval_reads_no_id lv1 id Hcl) in Hrd; simpl in Hrd.
      apply orb_true_iff in Hrd as [Hrhs|Hlv2];
        [rewrite Hrhs; reflexivity
        |rewrite orb_false_r in Hlv2;
         assert (Hr : sc_stmt_reads_id id (KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSAssign lv2 (KETemp k2 ty2))) = true)
           by (simpl; rewrite Hlv2; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
         rewrite (IHr' Hr), orb_true_r; reflexivity].
    + destruct b1 as [|lv2 r2| | | | | | | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct r2 as [| | | | |k2 ty2| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                btype_eqb ty1 (clight_typeof rhs) && btype_eqb ty2 (clight_typeof rhs) &&
                btype_eqb (clight_typeof lv1) (clight_typeof rhs) &&
                is_chain_lval_clight lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv1) &&
                negb (sc_expr_reads_id (pos_of_z k) lv2) &&
                negb (sc_stmt_reads_id (pos_of_z k) b2)) eqn:Eg;
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[[_ _] _] _] _] Hcl] _] _] _].
      simpl in Hrd |- *; rewrite (chain_lval_reads_no_id lv1 id Hcl) in Hrd; simpl in Hrd.
      apply orb_true_iff in Hrd as [Hrhs|Hrest]; [rewrite Hrhs; reflexivity|].
      apply orb_true_iff in Hrest as [Hlv2|Hb2];
        [rewrite orb_false_r in Hlv2;
         assert (Hr : sc_stmt_reads_id id (KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSSeq (KSAssign lv2 (KETemp k2 ty2)) b2)) = true)
           by (simpl; rewrite Hlv2; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
         rewrite (IHr' Hr), orb_true_r; reflexivity
        |assert (Hr : sc_stmt_reads_id id (KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSSeq (KSAssign lv2 (KETemp k2 ty2)) b2)) = true)
           by (simpl; rewrite Hb2; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity);
         rewrite (IHr' Hr), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierd_chained_assign_aux_sound : forall allow_const fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_chained_assign_aux allow_const after s) s P.
Proof.
  intros allow_const fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_chained_assign_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_chained_assign_aux allow_const after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_chained_assign_aux allow_const la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_chained_assign_aux allow_const after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet k rhs) r') (KSSeq (KSSet k rhs) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]).
    cbv zeta.
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && negb (sc_expr_reads_id (pos_of_z k) rhs) && (allow_const || negb (is_pure_const_kexpr rhs))) eqn:Ek;
      [|exact Hdef].
    repeat rewrite andb_true_iff in Ek; destruct Ek as [[[_ Haf] Hnre] _];
      apply negb_true_iff in Haf; apply negb_true_iff in Hnre.
    assert (Hnp : ~ P (pos_of_z k)) by (exact (Hna _ Haf)).
    destruct r' as [| | | | | |a1 a2| | | | | | | | |] eqn:Er; try exact Hdef.
    destruct a1 as [|lv1 r1| | | | | | | | | | | | | |]; try exact Hdef.
    destruct r1 as [| | | | |k1 ty1| | | | | | | |]; try exact Hdef.
    destruct a2 as [|lv2 r2| | | | |b1 b2| | | | | | | | |]; try exact Hdef.
    + destruct r2 as [| | | | |k2 ty2| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                btype_eqb ty1 (clight_typeof rhs) && btype_eqb ty2 (clight_typeof rhs) &&
                btype_eqb (clight_typeof lv1) (clight_typeof rhs) &&
                is_chain_lval_clight lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv1) &&
                negb (sc_expr_reads_id (pos_of_z k) lv2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg;
        destruct Eg as [[[[[[[Hk1 Hk2] Ht1] Ht2] Htlv] Hcl] Hnl1] Hnl2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2; apply btype_eqb_eq in Htlv;
        apply negb_true_iff in Hnl1; apply negb_true_iff in Hnl2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSeq (KSAssign lv1 rhs) (KSAssign lv2 lv1)) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hx2 HagA]].
      simpl in Hx2; inv Hx2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
        Ha2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ le2a m' out |- _ =>
        inv Ha1; inv Ha2;
        lazymatch goal with
        | Hlv1 : Clight.eval_lvalue _ _ ?le0 m (to_clight_expr lv1) ?loc1 ?ofs1 ?bf1,
          Hev  : Clight.eval_expr _ _ _ m (to_clight_expr rhs) ?v,
          Hca1 : Cop.sem_cast _ _ _ m = Some ?v1',
          Has1 : Clight.assign_loc _ _ m _ _ _ _ m1,
          Hlv2 : Clight.eval_lvalue _ _ _ m1 (to_clight_expr lv2) ?loc2 ?ofs2 ?bf2,
          Hev2 : Clight.eval_expr _ _ _ m1 (to_clight_expr lv1) ?v2,
          Hca2 : Cop.sem_cast _ _ _ m1 = Some ?v2',
          Has2 : Clight.assign_loc _ _ m1 _ _ _ _ m' |- _ =>
          assert (Hev2_lv : exists loc1b ofs1b bf1b,
            Clight.eval_lvalue ge e le0 m1 (to_clight_expr lv1) loc1b ofs1b bf1b /\
            Clight.deref_loc (to_ctype (clight_typeof lv1)) m1 loc1b ofs1b bf1b v2)
            by (destruct lv1 as [| | | | | | | | | | | | |]; simpl in Hcl; try discriminate;
                simpl in Hev2; inv Hev2; repeat eexists; eassumption);
          destruct Hev2_lv as [loc1b [ofs1b [bf1b [Hlv1b Hdr1b]]]];
          repeat rewrite to_clight_expr_typeof in Hca1; repeat rewrite to_clight_expr_typeof in Has1; repeat rewrite to_clight_expr_typeof in Hca2;
          rewrite <- Htlv in Hca1;
          destruct (chain_lval_det_and_exact ge e le0 m m1 lv1 loc1 ofs1 bf1 loc1b ofs1b bf1b v v1' v2
                      Hcl Hlv1 Hca1 Has1 Hlv1b Hdr1b) as [Hv1eq Hv2eq]; subst v1' v2;
          set (le_k := Maps.PTree.set (pos_of_z k) v le0);
          assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le0 le_k)
            by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity);
          assert (Hlv1k : Clight.eval_lvalue ge e le_k m (to_clight_expr lv1) loc1 ofs1 bf1)
            by (eapply (proj2 (eval_expr_te_agree ge e m le0 le_k)); [exact Hlv1 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
          assert (Hlv2k : Clight.eval_lvalue ge e le_k m1 (to_clight_expr lv2) loc2 ofs2 bf2)
            by (eapply (proj2 (eval_expr_te_agree ge e m1 le0 le_k)); [exact Hlv2 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
          assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                          (to_clight_stmt (norm_tierd_chained_assign_aux allow_const after s2)) (E0 ** E0) le_k m' ClightBigstep.Out_normal)
            by (change (norm_tierd_chained_assign_aux allow_const after s2) with r'; rewrite Er; simpl;
                rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
                [ eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv1k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                  | repeat rewrite to_clight_expr_typeof; rewrite <- Htlv; exact Hca1
                  | rewrite to_clight_expr_typeof; exact Has1 ]
                | eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv2k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                  | repeat rewrite to_clight_expr_typeof; rewrite <- Htlv; exact Hca2
                  | exact Has2 ] ]);
          destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
          exists le2'; split;
          [ simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2]
          | intros id Hid; rewrite (HagA id Hid); rewrite <- (Hag2 id Hid);
            unfold le_k; rewrite Maps.PTree.gso; [reflexivity | intro Heq0; subst; exact (Hnp Hid)] ] end end.
    + destruct b1 as [|lv2 r2| | | | | | | | | | | | | |]; try exact Hdef.
      destruct r2 as [| | | | |k2 ty2| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                btype_eqb ty1 (clight_typeof rhs) && btype_eqb ty2 (clight_typeof rhs) &&
                btype_eqb (clight_typeof lv1) (clight_typeof rhs) &&
                is_chain_lval_clight lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv1) &&
                negb (sc_expr_reads_id (pos_of_z k) lv2) &&
                negb (sc_stmt_reads_id (pos_of_z k) b2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg;
        destruct Eg as [[[[[[[[Hk1 Hk2] Ht1] Ht2] Htlv] Hcl] Hnl1] Hnl2] Hnb2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2; apply btype_eqb_eq in Htlv;
        apply negb_true_iff in Hnl1; apply negb_true_iff in Hnl2; apply negb_true_iff in Hnb2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSeq (KSAssign lv1 rhs) (KSSeq (KSAssign lv2 lv1) b2)) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hx2 HagA]].
      simpl in Hx2; inv Hx2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
        Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ le2a m' out |- _ =>
        inv Ha1; inv Hs2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Ha2 : ClightBigstep.exec_stmt _ _ _ _ m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
          Hb2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) ?tb2 le2a m' out |- _ =>
          inv Ha2;
          lazymatch goal with
          | Hlv1 : Clight.eval_lvalue _ _ ?le0 m (to_clight_expr lv1) ?loc1 ?ofs1 ?bf1,
            Hev  : Clight.eval_expr _ _ _ m (to_clight_expr rhs) ?v,
            Hca1 : Cop.sem_cast _ _ _ m = Some ?v1',
            Has1 : Clight.assign_loc _ _ m _ _ _ _ m1,
            Hlv2 : Clight.eval_lvalue _ _ _ m1 (to_clight_expr lv2) ?loc2 ?ofs2 ?bf2,
            Hev2 : Clight.eval_expr _ _ _ m1 (to_clight_expr lv1) ?v2,
            Hca2 : Cop.sem_cast _ _ _ m1 = Some ?v2',
            Has2 : Clight.assign_loc _ _ m1 _ _ _ _ m2 |- _ =>
            assert (Hev2_lv : exists loc1b ofs1b bf1b,
              Clight.eval_lvalue ge e le0 m1 (to_clight_expr lv1) loc1b ofs1b bf1b /\
              Clight.deref_loc (to_ctype (clight_typeof lv1)) m1 loc1b ofs1b bf1b v2)
              by (destruct lv1 as [| | | | | | | | | | | | |]; simpl in Hcl; try discriminate;
                  simpl in Hev2; inv Hev2; repeat eexists; eassumption);
            destruct Hev2_lv as [loc1b [ofs1b [bf1b [Hlv1b Hdr1b]]]];
            repeat rewrite to_clight_expr_typeof in Hca1; repeat rewrite to_clight_expr_typeof in Has1; repeat rewrite to_clight_expr_typeof in Hca2;
            rewrite <- Htlv in Hca1;
            destruct (chain_lval_det_and_exact ge e le0 m m1 lv1 loc1 ofs1 bf1 loc1b ofs1b bf1b v v1' v2
                        Hcl Hlv1 Hca1 Has1 Hlv1b Hdr1b) as [Hv1eq Hv2eq]; subst v1' v2;
            set (le_k := Maps.PTree.set (pos_of_z k) v le0);
            assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le0 le_k)
              by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity);
            assert (Hlv1k : Clight.eval_lvalue ge e le_k m (to_clight_expr lv1) loc1 ofs1 bf1)
              by (eapply (proj2 (eval_expr_te_agree ge e m le0 le_k)); [exact Hlv1 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
            assert (Hlv2k : Clight.eval_lvalue ge e le_k m1 (to_clight_expr lv2) loc2 ofs2 bf2)
              by (eapply (proj2 (eval_expr_te_agree ge e m1 le0 le_k)); [exact Hlv2 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
            destruct (exec_stmt_te_agree fe ge e b2 le0 le_k m2 tb2 le2a m' out Hb2
                        (fun id => id <> pos_of_z k)
                        (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_k) as [le_t [Hb2' Hag_t]];
            assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                            (to_clight_stmt (norm_tierd_chained_assign_aux allow_const after s2)) (E0 ** (E0 ** tb2)) le_t m' out)
              by (change (norm_tierd_chained_assign_aux allow_const after s2) with r'; rewrite Er; simpl;
                  rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                  [ eapply ClightBigstep.exec_Sassign;
                    [ exact Hlv1k
                    | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                    | repeat rewrite to_clight_expr_typeof; rewrite <- Htlv; exact Hca1
                    | rewrite to_clight_expr_typeof; exact Has1 ]
                  | rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                    [ eapply ClightBigstep.exec_Sassign;
                      [ exact Hlv2k
                      | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                      | repeat rewrite to_clight_expr_typeof; rewrite <- Htlv; exact Hca2
                      | exact Has2 ]
                    | exact Hb2' ] ]);
            destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2' Hag2]];
            exists le2'; split;
            [ simpl; rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2']
            | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
              exact (Hag2 id Hid) ] end end end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_chained_assign_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_chained_assign_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_chained_assign_aux allow_const la) cs id
                     (fun b0 H0 => norm_tierd_chained_assign_aux_reads_sub allow_const b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_chained_assign_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_chained_assign_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_chained_assign_aux_sound false fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

Theorem norm_tierd_chained_assign_const_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_chained_assign_const_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_chained_assign_aux_sound true fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 5. Post-inline pure expression constant-cast folding (Tier D)             *)
(*    Re-applies `norm_expr_w26_clight (norm_expr_clight _)` so newly        *)
(*    inlined constant casts like `(double)0` / `(T* )(void* )0` fold.       *)
(* ========================================================================= *)

Definition norm_tierd_expr_full_clight (e : clight_expr) : clight_expr :=
  norm_expr_w26_clight (norm_expr_clight e).

Fixpoint norm_tierd_expr_fold_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs => KSAssign (norm_tierd_expr_full_clight lv) (norm_tierd_expr_full_clight rhs)
  | KSSet t rhs => KSSet t (norm_tierd_expr_full_clight rhs)
  | KSCall r fn args => KSCall r (norm_tierd_expr_full_clight fn) (map norm_tierd_expr_full_clight args)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_tierd_expr_full_clight addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (norm_tierd_expr_full_clight addr) (norm_tierd_expr_full_clight rhs) ty
  | KSSeq a b => KSSeq (norm_tierd_expr_fold_clight a) (norm_tierd_expr_fold_clight b)
  | KSIf c t f => KSIf (norm_tierd_expr_full_clight c) (norm_tierd_expr_fold_clight t) (norm_tierd_expr_fold_clight f)
  | KSLoop b i => KSLoop (norm_tierd_expr_fold_clight b) (norm_tierd_expr_fold_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierd_expr_full_clight c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_expr_fold_clight b) :: go tl end) cs)
  | KSReturn oe => KSReturn (option_map norm_tierd_expr_full_clight oe)
  | KSLabel l b => KSLabel l (norm_tierd_expr_fold_clight b)
  | other => other
  end.

Lemma norm_tierd_expr_full_clight_typeof : forall e,
  clight_typeof (norm_tierd_expr_full_clight e) = clight_typeof e.
Proof.
  intro e; unfold norm_tierd_expr_full_clight; rewrite norm_expr_w26_clight_typeof, norm_expr_clight_typeof; reflexivity.
Qed.

Lemma norm_tierd_expr_full_clight_equiv : forall ge e le m ex,
  expr_eval_equiv ge e le m (to_clight_expr ex) (to_clight_expr (norm_tierd_expr_full_clight ex)).
Proof.
  intros ge e le m ex; unfold norm_tierd_expr_full_clight;
    destruct (norm_expr_clight_sound ge e le m ex) as [H1e H1l],
             (norm_expr_w26_clight_sound ge e le m (norm_expr_clight ex)) as [H2e H2l];
    split; [intro v; etransitivity; [apply H1e | apply H2e] | intros loc ofs bf; etransitivity; [apply H1l | apply H2l]].
Qed.

Theorem norm_tierd_expr_fold_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_expr_fold_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_expr_fold_clight] in *; try exact Hx.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sassign;
      [apply (proj2 (norm_tierd_expr_full_clight_equiv ge e _ _ l)); eassumption
      |apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ r)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_expr_full_clight_typeof in *; eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_expr_full_clight_typeof in *; eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset;
      apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ r)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_expr_full_clight_typeof in *; eassumption
      |apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ f)); eassumption
      |apply (proj2 (eval_exprlist_map_equiv ge e _ _ clight_expr to_clight_expr norm_tierd_expr_full_clight args _ _
                       (fun x => conj (eq_trans (to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_tierd_expr_full_clight_typeof x)) (eq_sym (to_clight_expr_typeof _))))
                                      (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ x))))); eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (to_clight_expr a :: nil) with (map to_clight_expr (a :: nil));
       apply (proj2 (eval_exprlist_map_equiv ge e _ _ clight_expr to_clight_expr norm_tierd_expr_full_clight (a :: nil) _ _
                       (fun x => conj (eq_trans (to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_tierd_expr_full_clight_typeof x)) (eq_sym (to_clight_expr_typeof _))))
                                      (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ x))))); eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [change (to_clight_expr a :: to_clight_expr r :: nil) with (map to_clight_expr (a :: r :: nil));
       apply (proj2 (eval_exprlist_map_equiv ge e _ _ clight_expr to_clight_expr norm_tierd_expr_full_clight (a :: r :: nil) _ _
                       (fun x => conj (eq_trans (to_clight_expr_typeof _) (eq_trans (f_equal to_ctype (norm_tierd_expr_full_clight_typeof x)) (eq_sym (to_clight_expr_typeof _))))
                                      (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ x))))); eassumption
      |eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ c)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_expr_full_clight_typeof in *; eassumption
      |destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ c)); eassumption
      |repeat rewrite to_clight_expr_typeof in *; rewrite !norm_tierd_expr_full_clight_typeof in *; eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - lazymatch goal with |- ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSReturn ?oe)) _ _ _ _ =>
      destruct oe as [a|]; [|exact Hx]; simpl in Hx |- *; inv Hx;
      rewrite !to_clight_expr_typeof, norm_tierd_expr_full_clight_typeof, <- (to_clight_expr_typeof a);
      eapply ClightBigstep.exec_Sreturn_some; apply (proj1 (norm_tierd_expr_full_clight_equiv ge e _ _ a)); eassumption end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Unconditional struct-var chained assignment (`chrony/sched.c`)         *)
(*    $k = v0; v1 = $k; v2 = $k  -->  v1 = v0; v2 = v1 (By_copy struct)      *)
(* ========================================================================= *)

Definition is_struct_var_rhs_clight (cid : Z) (e : clight_expr) : bool :=
  match e with
  | KEVar _ (BTstruct cid' false) => Z.eqb cid' cid
  | KECast (KEVar _ (BTstruct cid' false)) (BTstruct cid'' false) => Z.eqb cid' cid && Z.eqb cid'' cid
  | _ => false
  end.

Lemma eval_struct_var_rhs_ptr0 : forall ge e le m cid ex v,
  is_struct_var_rhs_clight cid ex = true ->
  Clight.eval_expr ge e le m (to_clight_expr ex) v ->
  exists b0, v = Vptr b0 Ptrofs.zero.
Proof.
  intros ge e le m cid ex v Hs Hev.
  destruct ex as [| | | |v0 ty0| | | | | |e0 ty1| | |]; simpl in Hs; try discriminate.
  - destruct ty0 as [| | | | | |cid' [|]| |]; try discriminate.
    simpl in Hev; inv Hev;
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
                          Hd : Clight.deref_loc _ _ _ _ _ v |- _ =>
        inv Hl; inv Hd; simpl in *; try discriminate; eexists; reflexivity end.
  - destruct e0 as [| | | |v0 ty0| | | | | | | | |]; try discriminate.
    destruct ty0 as [| | | | | |cid' [|]| |]; try discriminate.
    destruct ty1 as [| | | | | |cid'' [|]| |]; try discriminate.
    apply andb_true_iff in Hs as [H1 H2]; apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; subst.
    simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Ecast _ _) _ _ _ |- _ => inv H end].
    lazymatch goal with Ha : Clight.eval_expr _ _ _ _ (Clight.Evar _ _) ?v1,
                        Hc : Cop.sem_cast ?v1 _ _ _ = Some v |- _ =>
      inv Ha;
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
                          Hd : Clight.deref_loc _ _ _ _ _ v1 |- _ =>
        inv Hl; inv Hd; simpl in *; try discriminate;
        unfold Cop.sem_cast in Hc; simpl in Hc; rewrite Coqlib.dec_eq_true in Hc; inv Hc;
        eexists; reflexivity end end.
Qed.

Lemma struct_var_copy_chain_step : forall ge e le m m1 m2 cid v1 v2 b0 v0_expr,
  is_struct_var_rhs_clight cid v0_expr = true ->
  Clight.eval_expr ge e le m (to_clight_expr v0_expr) (Vptr b0 Ptrofs.zero) ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z v1) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr))
    b0 Ptrofs.zero Ctypes.Full \/ True ->
  forall b1 b2,
    Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z v1) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) b1 Ptrofs.zero Ctypes.Full ->
    Clight.assign_loc (genv_cenv ge) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr) m b1 Ptrofs.zero Ctypes.Full (Vptr b0 Ptrofs.zero) m1 ->
    Clight.eval_lvalue ge e le m1 (Clight.Evar (pos_of_z v2) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) b2 Ptrofs.zero Ctypes.Full ->
    Clight.assign_loc (genv_cenv ge) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr) m1 b2 Ptrofs.zero Ctypes.Full (Vptr b1 Ptrofs.zero) m2 ->
    Clight.assign_loc (genv_cenv ge) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr) m1 b2 Ptrofs.zero Ctypes.Full (Vptr b0 Ptrofs.zero) m2.
Proof.
  intros ge e le m m1 m2 cid v1 v2 b0 v0_expr _ _ _ b1 b2 _ Has1 _ Has2.
  inv Has1; simpl in *; try discriminate.
  inv Has2; simpl in *; try discriminate.
  lazymatch goal with
  | Hld1 : Mem.loadbytes m b0 (Ptrofs.unsigned Ptrofs.zero) ?sz = Some ?bytes1,
    Hst1 : Mem.storebytes m b1 (Ptrofs.unsigned Ptrofs.zero) ?bytes1 = Some m1,
    Hld2 : Mem.loadbytes m1 b1 (Ptrofs.unsigned Ptrofs.zero) ?sz = Some ?bytes2,
    Hst2 : Mem.storebytes m1 b2 (Ptrofs.unsigned Ptrofs.zero) ?bytes2 = Some m2 |- _ =>
    assert (Hsz_nonneg : 0 <= sz) by (pose proof (Ctypes.sizeof_pos (genv_cenv ge) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)); simpl in *; lia);
    assert (Hlen1' : Z.of_nat (length bytes1) = sz)
      by (rewrite (Mem.loadbytes_length _ _ _ _ _ Hld1); lia);
    assert (Hbsame : bytes2 = bytes1)
      by (pose proof (Mem.loadbytes_storebytes_same m b1 (Ptrofs.unsigned Ptrofs.zero) bytes1 m1 Hst1) as Hs;
          rewrite Hlen1' in Hs; rewrite Hld2 in Hs; inv Hs; reflexivity);
    subst bytes2;
    assert (Hld_b0 : Mem.loadbytes m1 b0 (Ptrofs.unsigned Ptrofs.zero) sz = Some bytes1)
      by (destruct (Coqlib.peq b0 b1) as [->|Hne];
          [exact Hld2
          |rewrite (Mem.loadbytes_storebytes_other m b1 (Ptrofs.unsigned Ptrofs.zero) bytes1 m1 Hst1 b0 (Ptrofs.unsigned Ptrofs.zero) sz ltac:(lia) (or_introl Hne)); exact Hld1]);
    eapply Clight.assign_loc_copy;
      [reflexivity
      |assumption
      |assumption
      |right; left; reflexivity
      |exact Hld_b0
      |exact Hst2] end.
Qed.

Fixpoint norm_tierd_chained_struct_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet k e) rest =>
      let rest' := norm_tierd_chained_struct_aux after rest in
      let kid := pos_of_z k in
      match clight_typeof e with
      | BTstruct cid false =>
          if Z.gtb k 0 && negb (after kid) && is_struct_var_rhs_clight cid e then
            match rest' with
            | KSSeq (KSAssign (KEVar v1 (BTstruct c1 false)) (KETemp k1 (BTstruct kt1 false)))
                    (KSAssign (KEVar v2 (BTstruct c2 false)) (KETemp k2 (BTstruct kt2 false))) =>
                if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
                   Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid then
                  KSSeq (KSAssign (KEVar v1 (BTstruct cid false)) e)
                        (KSAssign (KEVar v2 (BTstruct cid false)) (KEVar v1 (BTstruct cid false)))
                else KSSeq (KSSet k e) rest'
            | KSSeq (KSAssign (KEVar v1 (BTstruct c1 false)) (KETemp k1 (BTstruct kt1 false)))
                    (KSSeq (KSAssign (KEVar v2 (BTstruct c2 false)) (KETemp k2 (BTstruct kt2 false))) tl) =>
                if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
                   Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid &&
                   negb (sc_stmt_reads_id kid tl) then
                  KSSeq (KSAssign (KEVar v1 (BTstruct cid false)) e)
                        (KSSeq (KSAssign (KEVar v2 (BTstruct cid false)) (KEVar v1 (BTstruct cid false))) tl)
                else KSSeq (KSSet k e) rest'
            | _ => KSSeq (KSSet k e) rest'
            end
          else KSSeq (KSSet k e) rest'
      | _ => KSSeq (KSSet k e) rest'
      end
  | KSSeq a b =>
      let b' := norm_tierd_chained_struct_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_chained_struct_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_chained_struct_aux after t) (norm_tierd_chained_struct_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_chained_struct_aux la b) (norm_tierd_chained_struct_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_chained_struct_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_chained_struct_aux after b)
  | other => other
  end.

Definition norm_tierd_chained_struct_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_chained_struct_aux (fun _ => false) s.

Lemma is_struct_var_rhs_reads_no_id : forall cid e id,
  is_struct_var_rhs_clight cid e = true ->
  sc_expr_reads_id id e = false.
Proof.
  intros cid e id H; destruct e as [| | | |? ty0| | | | | |e0 ty1| | |]; simpl in H; try discriminate; [reflexivity|].
  destruct e0 as [| | | |? ty0| | | | | | | | |]; try discriminate; reflexivity.
Qed.

Lemma norm_tierd_chained_struct_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_chained_struct_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_chained_struct_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_chained_struct_aux after s2) in *.
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    cbv zeta in Hrd.
    destruct (clight_typeof rhs) as [| | | | | |cid [|]| |] eqn:Ety;
      try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && is_struct_var_rhs_clight cid rhs) eqn:Ek;
      [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
    repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ _] Hsv].
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| | | | | |a1 a2| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct a1 as [|lv1 r1| | | | | | | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct lv1 as [| | | |v1 [| | | | | |c1 [|]| |]| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct r1 as [| | | | |k1 [| | | | | |kt1 [|]| |]| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    destruct a2 as [|lv2 r2| | | | |b1 b2| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct lv2 as [| | | |v2 [| | | | | |c2 [|]| |]| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct r2 as [| | | | |k2 [| | | | | |kt2 [|]| |]| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid);
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      simpl in Hrd; rewrite (is_struct_var_rhs_reads_no_id _ _ id Hsv) in Hrd; discriminate.
    + destruct b1 as [|lv2 r2| | | | | | | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct lv2 as [| | | |v2 [| | | | | |c2 [|]| |]| | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct r2 as [| | | | |k2 [| | | | | |kt2 [|]| |]| | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid &&
                negb (sc_stmt_reads_id (pos_of_z k) b2));
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      simpl in Hrd |- *; rewrite (is_struct_var_rhs_reads_no_id _ _ id Hsv) in Hrd; simpl in Hrd.
      assert (Hr : sc_stmt_reads_id id (KSSeq (KSAssign (KEVar v1 (BTstruct c1 false)) (KETemp k1 (BTstruct kt1 false)))
                                             (KSSeq (KSAssign (KEVar v2 (BTstruct c2 false)) (KETemp k2 (BTstruct kt2 false))) b2)) = true)
        by (simpl; rewrite Hrd, !orb_true_r; reflexivity).
      rewrite (IHr' Hr), orb_true_r; reflexivity.
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierd_chained_struct_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_chained_struct_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_chained_struct_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_chained_struct_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_chained_struct_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_chained_struct_aux after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet k rhs) r') (KSSeq (KSSet k rhs) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]).
    cbv zeta.
    destruct (clight_typeof rhs) as [| | | | | |cid [|]| |] eqn:Ety; try exact Hdef.
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && is_struct_var_rhs_clight cid rhs) eqn:Ek;
      [|exact Hdef].
    repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ Haf] Hsv]; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z k)) by (exact (Hna _ Haf)).
    destruct r' as [| | | | | |a1 a2| | | | | | | | |] eqn:Er; try exact Hdef.
    destruct a1 as [|lv1 r1| | | | | | | | | | | | | |]; try exact Hdef.
    destruct lv1 as [| | | |v1 [| | | | | |c1 [|]| |]| | | | | | | | |]; try exact Hdef.
    destruct r1 as [| | | | |k1 [| | | | | |kt1 [|]| |]| | | | | | | |]; try exact Hdef.
    destruct a2 as [|lv2 r2| | | | |b1 b2| | | | | | | | |]; try exact Hdef.
    + destruct lv2 as [| | | |v2 [| | | | | |c2 [|]| |]| | | | | | | | |]; try exact Hdef.
      destruct r2 as [| | | | |k2 [| | | | | |kt2 [|]| |]| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[Hk1 Hk2] Hc1] Hkt1] Hc2] Hkt2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply Z.eqb_eq in Hc1; apply Z.eqb_eq in Hkt1; apply Z.eqb_eq in Hc2; apply Z.eqb_eq in Hkt2; subst.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e
                  (KSSeq (KSAssign (KEVar v1 (BTstruct cid false)) rhs)
                         (KSAssign (KEVar v2 (BTstruct cid false)) (KEVar v1 (BTstruct cid false)))) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hx2 HagA]].
      simpl in Hx2; inv Hx2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
        Ha2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ le2a m' out |- _ =>
        inv Ha1; inv Ha2;
        lazymatch goal with
        | Hlv1 : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar (pos_of_z v1) _) ?b1 ?o1 ?bf1,
          Hev  : Clight.eval_expr _ _ _ m (to_clight_expr rhs) ?vr,
          Hca1 : Cop.sem_cast _ _ _ m = Some ?vc1,
          Has1 : Clight.assign_loc _ _ m _ _ _ _ m1,
          Hlv2 : Clight.eval_lvalue _ _ _ m1 (Clight.Evar (pos_of_z v2) _) ?b2 ?o2 ?bf2,
          Hev2 : Clight.eval_expr _ _ _ m1 (Clight.Evar (pos_of_z v1) _) ?vv1,
          Hca2 : Cop.sem_cast _ _ _ m1 = Some ?vc2,
          Has2 : Clight.assign_loc _ _ m1 _ _ _ _ m' |- _ =>
          destruct (eval_struct_var_rhs_ptr0 ge e le0 m cid rhs vr Hsv Hev) as [b0 ->];
          assert (Ho1 : o1 = Ptrofs.zero /\ bf1 = Ctypes.Full) by (inv Hlv1; split; reflexivity); destruct Ho1 as [-> ->];
          assert (Ho2 : o2 = Ptrofs.zero /\ bf2 = Ctypes.Full) by (inv Hlv2; split; reflexivity); destruct Ho2 as [-> ->];
          rewrite to_clight_expr_typeof, Ety in Hca1; unfold Cop.sem_cast in Hca1; simpl in Hca1; rewrite Coqlib.dec_eq_true in Hca1; inv Hca1;
          assert (Hvv1 : vv1 = Vptr b1 Ptrofs.zero)
            by (inv Hev2; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ m1 (Clight.Evar (pos_of_z v1) _) _ _ _, Hd : Clight.deref_loc _ m1 _ _ _ _ |- _ =>
                inv Hl; inv Hd; simpl in *; try discriminate; inv Hlv1; congruence end);
          subst vv1;
          unfold Cop.sem_cast in Hca2; simpl in Hca2; rewrite Coqlib.dec_eq_true in Hca2; inv Hca2;
          pose proof (struct_var_copy_chain_step ge e le0 m m1 m' cid v1 v2 b0 rhs Hsv Hev (or_intror I) b1 b2 Hlv1 Has1 Hlv2 Has2) as Has2';
          set (le_k := Maps.PTree.set (pos_of_z k) (Vptr b0 Ptrofs.zero) le0);
          assert (Hlv1k : Clight.eval_lvalue ge e le_k m (Clight.Evar (pos_of_z v1) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) b1 Ptrofs.zero Ctypes.Full)
            by (inv Hlv1; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
          assert (Hlv2k : Clight.eval_lvalue ge e le_k m1 (Clight.Evar (pos_of_z v2) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) b2 Ptrofs.zero Ctypes.Full)
            by (inv Hlv2; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
          assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                          (to_clight_stmt (norm_tierd_chained_struct_aux after s2)) (E0 ** E0) le_k m' ClightBigstep.Out_normal)
            by (change (norm_tierd_chained_struct_aux after s2) with r'; rewrite Er; simpl;
                rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
                [ eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv1k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                  | unfold Cop.sem_cast; simpl; rewrite Coqlib.dec_eq_true; reflexivity
                  | exact Has1 ]
                | eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv2k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                  | unfold Cop.sem_cast; simpl; rewrite Coqlib.dec_eq_true; reflexivity
                  | exact Has2' ] ]);
          destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
          exists le2'; split;
          [ simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2]
          | intros id Hid; rewrite (HagA id Hid); rewrite <- (Hag2 id Hid);
            unfold le_k; rewrite Maps.PTree.gso; [reflexivity | intro Heq0; subst; exact (Hnp Hid)] ] end end.
    + destruct b1 as [|lv2 r2| | | | | | | | | | | | | |]; try exact Hdef.
      destruct lv2 as [| | | |v2 [| | | | | |c2 [|]| |]| | | | | | | | |]; try exact Hdef.
      destruct r2 as [| | | | |k2 [| | | | | |kt2 [|]| |]| | | | | | | |]; try exact Hdef.
      destruct (Pos.eqb (pos_of_z k1) (pos_of_z k) && Pos.eqb (pos_of_z k2) (pos_of_z k) &&
                Z.eqb c1 cid && Z.eqb kt1 cid && Z.eqb c2 cid && Z.eqb kt2 cid &&
                negb (sc_stmt_reads_id (pos_of_z k) b2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[Hk1 Hk2] Hc1] Hkt1] Hc2] Hkt2] Hnb2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply Z.eqb_eq in Hc1; apply Z.eqb_eq in Hkt1; apply Z.eqb_eq in Hc2; apply Z.eqb_eq in Hkt2;
        apply negb_true_iff in Hnb2; subst.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e
                  (KSSeq (KSAssign (KEVar v1 (BTstruct cid false)) rhs)
                         (KSSeq (KSAssign (KEVar v2 (BTstruct cid false)) (KEVar v1 (BTstruct cid false))) b2)) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hx2 HagA]].
      simpl in Hx2; inv Hx2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
        Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ le2a m' out |- _ =>
        inv Ha1; inv Hs2;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Ha2 : ClightBigstep.exec_stmt _ _ _ _ m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
          Hb2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) ?tb2 le2a m' out |- _ =>
          inv Ha2;
          lazymatch goal with
          | Hlv1 : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar (pos_of_z v1) _) ?b1 ?o1 ?bf1,
            Hev  : Clight.eval_expr _ _ _ m (to_clight_expr rhs) ?vr,
            Hca1 : Cop.sem_cast _ _ _ m = Some ?vc1,
            Has1 : Clight.assign_loc _ _ m _ _ _ _ m1,
            Hlv2 : Clight.eval_lvalue _ _ _ m1 (Clight.Evar (pos_of_z v2) _) ?blk2 ?o2 ?bf2,
            Hev2 : Clight.eval_expr _ _ _ m1 (Clight.Evar (pos_of_z v1) _) ?vv1,
            Hca2 : Cop.sem_cast _ _ _ m1 = Some ?vc2,
            Has2 : Clight.assign_loc _ _ m1 _ _ _ _ m2 |- _ =>
            destruct (eval_struct_var_rhs_ptr0 ge e le0 m cid rhs vr Hsv Hev) as [b0 ->];
            assert (Ho1 : o1 = Ptrofs.zero /\ bf1 = Ctypes.Full) by (inv Hlv1; split; reflexivity); destruct Ho1 as [-> ->];
            assert (Ho2 : o2 = Ptrofs.zero /\ bf2 = Ctypes.Full) by (inv Hlv2; split; reflexivity); destruct Ho2 as [-> ->];
            rewrite to_clight_expr_typeof, Ety in Hca1; unfold Cop.sem_cast in Hca1; simpl in Hca1; rewrite Coqlib.dec_eq_true in Hca1; inv Hca1;
            assert (Hvv1 : vv1 = Vptr b1 Ptrofs.zero)
              by (inv Hev2; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ m1 (Clight.Evar (pos_of_z v1) _) _ _ _, Hd : Clight.deref_loc _ m1 _ _ _ _ |- _ =>
                  inv Hl; inv Hd; simpl in *; try discriminate; inv Hlv1; congruence end);
            subst vv1;
            unfold Cop.sem_cast in Hca2; simpl in Hca2; rewrite Coqlib.dec_eq_true in Hca2; inv Hca2;
            pose proof (struct_var_copy_chain_step ge e le0 m m1 m2 cid v1 v2 b0 rhs Hsv Hev (or_intror I) b1 blk2 Hlv1 Has1 Hlv2 Has2) as Has2';
            set (le_k := Maps.PTree.set (pos_of_z k) (Vptr b0 Ptrofs.zero) le0);
            assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le0 le_k)
              by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity);
            assert (Hlv1k : Clight.eval_lvalue ge e le_k m (Clight.Evar (pos_of_z v1) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) b1 Ptrofs.zero Ctypes.Full)
              by (inv Hlv1; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
            assert (Hlv2k : Clight.eval_lvalue ge e le_k m1 (Clight.Evar (pos_of_z v2) (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr)) blk2 Ptrofs.zero Ctypes.Full)
              by (inv Hlv2; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
            destruct (exec_stmt_te_agree fe ge e b2 le0 le_k m2 tb2 le2a m' out Hb2
                        (fun id => id <> pos_of_z k)
                        (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_k) as [le_t [Hb2' Hag_t]];
            assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                            (to_clight_stmt (norm_tierd_chained_struct_aux after s2)) (E0 ** (E0 ** tb2)) le_t m' out)
              by (change (norm_tierd_chained_struct_aux after s2) with r'; rewrite Er; simpl;
                  rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                  [ eapply ClightBigstep.exec_Sassign;
                    [ exact Hlv1k
                    | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                    | unfold Cop.sem_cast; simpl; rewrite Coqlib.dec_eq_true; reflexivity
                    | exact Has1 ]
                  | rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                    [ eapply ClightBigstep.exec_Sassign;
                      [ exact Hlv2k
                      | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                      | unfold Cop.sem_cast; simpl; rewrite Coqlib.dec_eq_true; reflexivity
                      | exact Has2' ]
                    | exact Hb2' ] ]);
            destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2' Hag2]];
            exists le2'; split;
            [ simpl; rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2']
            | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
              exact (Hag2 id Hid) ] end end end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_chained_struct_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_chained_struct_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_chained_struct_aux la) cs id
                     (fun b0 H0 => norm_tierd_chained_struct_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_chained_struct_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_chained_struct_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_chained_struct_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.
