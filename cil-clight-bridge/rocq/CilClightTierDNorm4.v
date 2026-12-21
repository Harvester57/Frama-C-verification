(** * CilClightTierDNorm4: Round-3 CompCert 3.18 ClightBigstep-proved
      Tier D normalizers:
      1. 1-level `KSIf` `KSAssign` sinking (`norm_tierd_sink_if_assign_clight`):
         sinks `KSAssign (KEVar dst tdst) (KETemp k ty)` one level into an
         outer `KSIf` when one branch is `KSSet k e1` and the other is a
         nested `KSIf` (e.g. `CLAMP(0.0, max_freq_ppm, 500000.0)` in
         `chrony/local.c :: LCL_Initialise`), unconditionally sound.
      2. Pointer-deref struct-field chained non-volatile assignment alignment
         (`norm_tierd_chained_ptr_field_clight`): rewrites
         `KSSet k e; KSAssign (p->f) (KETemp k ty); KSAssign lv2 (KETemp k ty)`
         -> `KSAssign (p->f) e; KSAssign lv2 (p->f)` when `e` is non-constant,
         `ty` is `is_store_load_exact_tierd`, and `field_ok cid f = true`
         (guarantees `bf = Ctypes.Full`, sound even in bitfield TUs for plain
         fields such as `emitter->last_anchor_id` in `libyaml/dumper.c`, as
         well as `inst->last_sample` in `chrony/sourcestats.c`, under
         `ptr_var_no_self_alias`).

    Zero Admitted, zero custom axioms, zero section-scoped variables. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound CilClightTierC3 CilClightTierC7 CilClightTierDNorm3.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. 1-level KSIf KSAssign sinking (`chrony/local.c :: LCL_Initialise`)     *)
(* ========================================================================= *)

Definition is_nested_if_clight (s : clight_stmt) : bool :=
  match s with
  | KSIf _ _ _ | KSSeq (KSIf _ _ _) _ => true
  | _ => false
  end.

Fixpoint norm_tierd_sink_if_assign_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSIf c bt bf) rest =>
      let rest' := norm_tierd_sink_if_assign_aux after rest in
      let la := fun id => sc_stmt_reads_id id rest' || after id in
      let bt' := norm_tierd_sink_if_assign_aux la bt in
      let bf' := norm_tierd_sink_if_assign_aux la bf in
      match rest' with
      | KSAssign (KEVar dst tdst) (KETemp k' ty) =>
          match bt', bf' with
          | KSSet k e1, _ =>
              if Z.gtb k 0 && Pos.eqb (pos_of_z k) (pos_of_z k') &&
                 negb (after (pos_of_z k)) && negb (btype_volatile tdst) &&
                 btype_eqb (clight_typeof e1) ty && btype_eqb ty tdst &&
                 negb (sc_expr_reads_id (pos_of_z k) e1) &&
                 is_nested_if_clight bf' then
                KSIf c (KSAssign (KEVar dst tdst) e1)
                       (KSSeq bf' (KSAssign (KEVar dst tdst) (KETemp k' ty)))
              else KSSeq (KSIf c bt' bf') rest'
          | _, KSSet k e2 =>
              if Z.gtb k 0 && Pos.eqb (pos_of_z k) (pos_of_z k') &&
                 negb (after (pos_of_z k)) && negb (btype_volatile tdst) &&
                 btype_eqb (clight_typeof e2) ty && btype_eqb ty tdst &&
                 negb (sc_expr_reads_id (pos_of_z k) e2) &&
                 is_nested_if_clight bt' then
                KSIf c (KSSeq bt' (KSAssign (KEVar dst tdst) (KETemp k' ty)))
                       (KSAssign (KEVar dst tdst) e2)
              else KSSeq (KSIf c bt' bf') rest'
          | _, _ => KSSeq (KSIf c bt' bf') rest'
          end
      | KSSeq (KSAssign (KEVar dst tdst) (KETemp k' ty)) tl =>
          match bt', bf' with
          | KSSet k e1, _ =>
              if Z.gtb k 0 && Pos.eqb (pos_of_z k) (pos_of_z k') &&
                 negb (after (pos_of_z k)) && negb (sc_stmt_reads_id (pos_of_z k) tl) &&
                 negb (btype_volatile tdst) &&
                 btype_eqb (clight_typeof e1) ty && btype_eqb ty tdst &&
                 negb (sc_expr_reads_id (pos_of_z k) e1) &&
                 is_nested_if_clight bf' then
                KSSeq (KSIf c (KSAssign (KEVar dst tdst) e1)
                              (KSSeq bf' (KSAssign (KEVar dst tdst) (KETemp k' ty)))) tl
              else KSSeq (KSIf c bt' bf') rest'
          | _, KSSet k e2 =>
              if Z.gtb k 0 && Pos.eqb (pos_of_z k) (pos_of_z k') &&
                 negb (after (pos_of_z k)) && negb (sc_stmt_reads_id (pos_of_z k) tl) &&
                 negb (btype_volatile tdst) &&
                 btype_eqb (clight_typeof e2) ty && btype_eqb ty tdst &&
                 negb (sc_expr_reads_id (pos_of_z k) e2) &&
                 is_nested_if_clight bt' then
                KSSeq (KSIf c (KSSeq bt' (KSAssign (KEVar dst tdst) (KETemp k' ty)))
                              (KSAssign (KEVar dst tdst) e2)) tl
              else KSSeq (KSIf c bt' bf') rest'
          | _, _ => KSSeq (KSIf c bt' bf') rest'
          end
      | _ => KSSeq (KSIf c bt' bf') rest'
      end
  | KSSeq a b =>
      let b' := norm_tierd_sink_if_assign_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_sink_if_assign_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_sink_if_assign_aux after t) (norm_tierd_sink_if_assign_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_sink_if_assign_aux la b) (norm_tierd_sink_if_assign_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_sink_if_assign_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_sink_if_assign_aux after b)
  | other => other
  end.

Definition norm_tierd_sink_if_assign_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_sink_if_assign_aux (fun _ => false) s.

Lemma norm_tierd_sink_if_assign_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_sink_if_assign_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_sink_if_assign_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | | | | | |c bt bf| | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_sink_if_assign_aux after s2) in *.
    set (la := fun id0 => sc_stmt_reads_id id0 r' || after id0) in *.
    set (bt' := norm_tierd_sink_if_assign_aux la bt) in *.
    set (bf' := norm_tierd_sink_if_assign_aux la bf) in *.
    assert (IHif : sc_stmt_reads_id id (KSIf c bt' bf') = true -> sc_stmt_reads_id id (KSIf c bt bf) = true)
      by (exact (IHs1 la id)).
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    assert (Hdef : sc_stmt_reads_id id (KSSeq (KSIf c bt' bf') r') = true ->
                   sc_stmt_reads_id id (KSSeq (KSIf c bt bf) s2) = true)
      by (exact (Hseq _ _ _ _ IHif IHr')).
    revert IHif IHr' Hdef Hrd; generalize r' bt' bf'; intros r0 b1 b2 IHif IHr' Hdef Hrd.
    destruct r0 as [|lv rhs| | | | |a1 tl| | | | | | | | |]; try exact (Hdef Hrd).
    + destruct lv as [| | | |dst tdst| | | | | | | | |]; try exact (Hdef Hrd).
      destruct rhs as [| | | | |k' ty| | | | | | | |]; try exact (Hdef Hrd).
      destruct b1 as [| |k1 e1| | | | | | | | | | | | |];
        try (destruct b2 as [| |k2 e2| | | | | | | | | | | | |]; try exact (Hdef Hrd);
             destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k2) (pos_of_z k') &&
                       negb (after (pos_of_z k2)) && negb (btype_volatile tdst) &&
                       btype_eqb (clight_typeof e2) ty && btype_eqb ty tdst &&
                       negb (sc_expr_reads_id (pos_of_z k2) e2) &&
                       is_nested_if_clight _); try exact (Hdef Hrd);
             simpl in Hrd |- *;
             repeat (apply orb_true_iff in Hrd as [Hrd|Hrd]);
             try discriminate;
             apply Hdef; simpl; rewrite Hrd; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity).
      destruct (Z.gtb k1 0 && Pos.eqb (pos_of_z k1) (pos_of_z k') &&
                negb (after (pos_of_z k1)) && negb (btype_volatile tdst) &&
                btype_eqb (clight_typeof e1) ty && btype_eqb ty tdst &&
                negb (sc_expr_reads_id (pos_of_z k1) e1) &&
                is_nested_if_clight b2); [|exact (Hdef Hrd)].
      simpl in Hrd |- *;
        repeat (apply orb_true_iff in Hrd as [Hrd|Hrd]);
        try discriminate;
        apply Hdef; simpl; rewrite Hrd; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity.
    + destruct a1 as [|lv rhs| | | | | | | | | | | | | |]; try exact (Hdef Hrd).
      destruct lv as [| | | |dst tdst| | | | | | | | |]; try exact (Hdef Hrd).
      destruct rhs as [| | | | |k' ty| | | | | | | |]; try exact (Hdef Hrd).
      destruct b1 as [| |k1 e1| | | | | | | | | | | | |];
        try (destruct b2 as [| |k2 e2| | | | | | | | | | | | |]; try exact (Hdef Hrd);
             destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k2) (pos_of_z k') &&
                       negb (after (pos_of_z k2)) && negb (sc_stmt_reads_id (pos_of_z k2) tl) &&
                       negb (btype_volatile tdst) &&
                       btype_eqb (clight_typeof e2) ty && btype_eqb ty tdst &&
                       negb (sc_expr_reads_id (pos_of_z k2) e2) &&
                       is_nested_if_clight _); try exact (Hdef Hrd);
             simpl in Hrd |- *;
             repeat (apply orb_true_iff in Hrd as [Hrd|Hrd]);
             try discriminate;
             apply Hdef; simpl; rewrite Hrd; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity).
      destruct (Z.gtb k1 0 && Pos.eqb (pos_of_z k1) (pos_of_z k') &&
                negb (after (pos_of_z k1)) && negb (sc_stmt_reads_id (pos_of_z k1) tl) &&
                negb (btype_volatile tdst) &&
                btype_eqb (clight_typeof e1) ty && btype_eqb ty tdst &&
                negb (sc_expr_reads_id (pos_of_z k1) e1) &&
                is_nested_if_clight b2); [|exact (Hdef Hrd)].
      simpl in Hrd |- *;
        repeat (apply orb_true_iff in Hrd as [Hrd|Hrd]);
        try discriminate;
        apply Hdef; simpl; rewrite Hrd; repeat (rewrite orb_true_r || rewrite orb_true_l); reflexivity.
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

Lemma sink_if_assign_then_step : forall fe ge e c k k' e1 bf dst tdst ty P,
  ~ P (pos_of_z k) ->
  pos_of_z k = pos_of_z k' ->
  clight_typeof e1 = ty ->
  clight_te_sim fe ge e
    (KSIf c (KSAssign (KEVar dst tdst) e1) (KSSeq bf (KSAssign (KEVar dst tdst) (KETemp k' ty))))
    (KSSeq (KSIf c (KSSet k e1) bf) (KSAssign (KEVar dst tdst) (KETemp k' ty))) P.
Proof.
  intros fe ge e c k k' e1 bf dst tdst ty P Hnp Hkk Hte le1 le2 m tr le1' m' out Hx Hag.
  destruct (clight_te_sim_id fe ge e _ P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hx2 HagA]].
  simpl in Hx2; inv Hx2; destruct b.
  - lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H end;
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar _ _) ?loc ?ofs ?bf0,
                          Hev : Clight.eval_expr _ _ _ m (to_clight_expr e1) ?v1,
                          Hca : Cop.sem_cast _ _ _ m = Some ?v',
                          Has : Clight.assign_loc _ _ m _ _ _ _ m' |- _ =>
        inv Hlv; (set (le_k := Maps.PTree.set (pos_of_z k) v1 le0);
        exists le_k; split;
        [ simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
          [ eapply ClightBigstep.exec_Sifthenelse with (b := true);
            [eassumption | eassumption | eapply ClightBigstep.exec_Sset; exact Hev]
          | eapply ClightBigstep.exec_Sassign;
            [ (eapply Clight.eval_Evar_local; eassumption) || (eapply Clight.eval_Evar_global; eassumption)
            | apply Clight.eval_Etempvar; unfold le_k; rewrite <- Hkk, Maps.PTree.gss; reflexivity
            | simpl; rewrite to_clight_expr_typeof in Hca; exact Hca
            | exact Has ] ]
        | intros id Hid; rewrite (HagA id Hid); unfold le_k; rewrite Maps.PTree.gso;
          [reflexivity | intro Heq; subst; exact (Hnp Hid)] ]) end.
  - lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ => inv H end.
    + exists le2a; split;
        [simpl; eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | eassumption]
        |exact HagA].
    + exists le2a; split;
        [simpl; eapply ClightBigstep.exec_Sseq_2;
          [eapply ClightBigstep.exec_Sifthenelse with (b := false); eassumption | assumption]
        |exact HagA].
Qed.

Lemma sink_if_assign_else_step : forall fe ge e c k k' bt e2 dst tdst ty P,
  ~ P (pos_of_z k) ->
  pos_of_z k = pos_of_z k' ->
  clight_typeof e2 = ty ->
  clight_te_sim fe ge e
    (KSIf c (KSSeq bt (KSAssign (KEVar dst tdst) (KETemp k' ty))) (KSAssign (KEVar dst tdst) e2))
    (KSSeq (KSIf c bt (KSSet k e2)) (KSAssign (KEVar dst tdst) (KETemp k' ty))) P.
Proof.
  intros fe ge e c k k' bt e2 dst tdst ty P Hnp Hkk Hte le1 le2 m tr le1' m' out Hx Hag.
  destruct (clight_te_sim_id fe ge e _ P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hx2 HagA]].
  simpl in Hx2; inv Hx2; destruct b.
  - lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ => inv H end.
    + exists le2a; split;
        [simpl; eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | eassumption]
        |exact HagA].
    + exists le2a; split;
        [simpl; eapply ClightBigstep.exec_Sseq_2;
          [eapply ClightBigstep.exec_Sifthenelse with (b := true); eassumption | assumption]
        |exact HagA].
  - lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H end;
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar _ _) ?loc ?ofs ?bf0,
                          Hev : Clight.eval_expr _ _ _ m (to_clight_expr e2) ?v1,
                          Hca : Cop.sem_cast _ _ _ m = Some ?v',
                          Has : Clight.assign_loc _ _ m _ _ _ _ m' |- _ =>
        inv Hlv; (set (le_k := Maps.PTree.set (pos_of_z k) v1 le0);
        exists le_k; split;
        [ simpl; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
          [ eapply ClightBigstep.exec_Sifthenelse with (b := false);
            [eassumption | eassumption | eapply ClightBigstep.exec_Sset; exact Hev]
          | eapply ClightBigstep.exec_Sassign;
            [ (eapply Clight.eval_Evar_local; eassumption) || (eapply Clight.eval_Evar_global; eassumption)
            | apply Clight.eval_Etempvar; unfold le_k; rewrite <- Hkk, Maps.PTree.gss; reflexivity
            | simpl; rewrite to_clight_expr_typeof in Hca; exact Hca
            | exact Has ] ]
        | intros id Hid; rewrite (HagA id Hid); unfold le_k; rewrite Maps.PTree.gso;
          [reflexivity | intro Heq; subst; exact (Hnp Hid)] ]) end.
Qed.

Lemma seq_assoc_te_sim : forall fe ge e a b c P,
  clight_te_sim fe ge e (KSSeq (KSSeq a b) c) (KSSeq a (KSSeq b c)) P.
Proof.
  intros fe ge e a b c P le1 le2 m tr le1' m' out Hx Hag.
  destruct (clight_te_sim_id fe ge e (KSSeq (KSSeq a b) c) P _ _ _ _ _ _ _ Hx Hag) as [le2a [Hx2 HagA]].
  exists le2a; split; [|exact HagA]; simpl in Hx2 |- *; apply exec_Sseq_assoc; exact Hx2.
Qed.

Lemma norm_tierd_sink_if_assign_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_sink_if_assign_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_sink_if_assign_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_sink_if_assign_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_sink_if_assign_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| | | | | | |c bt bf| | | | | | | |]; try exact Hgen.
    cbv beta iota zeta.
    set (r' := norm_tierd_sink_if_assign_aux after s2) in *.
    set (la := fun id => sc_stmt_reads_id id r' || after id) in *.
    set (bt' := norm_tierd_sink_if_assign_aux la bt) in *.
    set (bf' := norm_tierd_sink_if_assign_aux la bf) in *.
    assert (Hbase : clight_te_sim fe ge e (KSSeq (KSIf c bt' bf') r') (KSSeq (KSIf c bt bf) s2) P)
      by exact Hgen.
    revert Hbase; generalize r' bt' bf'; intros r0 b1 b2 Hbase.
    destruct r0 as [|lv rhs| | | | |a1 tl| | | | | | | | |]; try exact Hbase.
    + destruct lv as [| | | |dst tdst| | | | | | | | |]; try exact Hbase.
      destruct rhs as [| | | | |k' ty| | | | | | | |]; try exact Hbase.
      destruct b1 as [| |k1 e1| | | | | | | | | | | | |].
      3: { cbv iota;
           match goal with |- clight_te_sim _ _ _ (if ?cond then _ else _) _ _ =>
             destruct cond eqn:Eg; [|exact Hbase] end;
           repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[_ Hkk] Haf] _] Hte] _] _] _];
           apply Pos.eqb_eq in Hkk; apply negb_true_iff in Haf; apply btype_eqb_eq in Hte;
           eapply clight_te_sim_trans; [eapply sink_if_assign_then_step; [exact (Hna _ Haf) | exact Hkk | exact Hte] | exact Hbase]. }
      all: (destruct b2 as [| |k2 e2| | | | | | | | | | | | |]; try exact Hbase;
            cbv iota;
            match goal with |- clight_te_sim _ _ _ (if ?cond then _ else _) _ _ =>
              destruct cond eqn:Eg; [|exact Hbase] end;
            repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[_ Hkk] Haf] _] Hte] _] _] _];
            apply Pos.eqb_eq in Hkk; apply negb_true_iff in Haf; apply btype_eqb_eq in Hte;
            eapply clight_te_sim_trans; [eapply sink_if_assign_else_step; [exact (Hna _ Haf) | exact Hkk | exact Hte] | exact Hbase]).
    + destruct a1 as [|lv rhs| | | | | | | | | | | | | |]; try exact Hbase.
      destruct lv as [| | | |dst tdst| | | | | | | | |]; try exact Hbase.
      destruct rhs as [| | | | |k' ty| | | | | | | |]; try exact Hbase.
      destruct b1 as [| |k1 e1| | | | | | | | | | | | |].
      3: { cbv iota;
           match goal with |- clight_te_sim _ _ _ (if ?cond then _ else _) _ _ =>
             destruct cond eqn:Eg; [|exact Hbase] end;
           repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[[_ Hkk] Haf] Hntl] _] Hte] _] _] _];
           apply Pos.eqb_eq in Hkk; apply negb_true_iff in Haf; apply negb_true_iff in Hntl; apply btype_eqb_eq in Hte;
           eapply clight_te_sim_trans;
             [eapply clight_te_sim_seq;
               [eapply sink_if_assign_then_step with (k := k1);
                 [intros [Htl|Hp]; [congruence | exact (Hna _ Haf Hp)] | exact Hkk | exact Hte]
               |apply clight_te_sim_id]
             |eapply clight_te_sim_trans; [apply seq_assoc_te_sim | exact Hbase]]. }
      all: (destruct b2 as [| |k2 e2| | | | | | | | | | | | |]; try exact Hbase;
            cbv iota;
            match goal with |- clight_te_sim _ _ _ (if ?cond then _ else _) _ _ =>
              destruct cond eqn:Eg; [|exact Hbase] end;
            repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[[_ Hkk] Haf] Hntl] _] Hte] _] _] _];
            apply Pos.eqb_eq in Hkk; apply negb_true_iff in Haf; apply negb_true_iff in Hntl; apply btype_eqb_eq in Hte;
            eapply clight_te_sim_trans;
              [eapply clight_te_sim_seq;
                [eapply sink_if_assign_else_step with (k := k2);
                  [intros [Htl|Hp]; [congruence | exact (Hna _ Haf Hp)] | exact Hkk | exact Hte]
                |apply clight_te_sim_id]
              |eapply clight_te_sim_trans; [apply seq_assoc_te_sim | exact Hbase]]).
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_sink_if_assign_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_sink_if_assign_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_sink_if_assign_aux la) cs id
                     (fun b0 H0 => norm_tierd_sink_if_assign_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_sink_if_assign_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_sink_if_assign_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_sink_if_assign_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 2. Pointer-deref struct-field chained assign (`dumper.c`, `sourcestats.c`)*)
(*    $k = e; p->f = $k; lv2 = $k  -->  p->f = e; lv2 = p->f                 *)
(* ========================================================================= *)

Definition is_ptr_field_chain_lv (field_ok : Z -> Z -> bool) (lv : clight_expr) : bool :=
  match lv with
  | KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid' false)) f ty =>
      Z.gtb p 0 && Z.eqb cid cid' && is_store_load_exact_tierd ty && field_ok cid f
  | _ => false
  end.

Lemma ptr_field_chain_lv_reads_no_id : forall field_ok lv id,
  is_ptr_field_chain_lv field_ok lv = true ->
  sc_expr_reads_id id lv = false.
Proof.
  intros field_ok lv id H.
  destruct lv as [| | | | | | | | | | |base f ty| |]; try discriminate.
  destruct base as [| | | | | |inner tb| | | | | | |]; try discriminate.
  destruct inner as [| | | |p tp| | | | | | | | |]; try discriminate.
  destruct tp as [| | | |tp0 vol1| | | |]; try discriminate.
  destruct tp0 as [| | | | | |cid vol2| |]; try discriminate.
  destruct vol1; try discriminate; destruct vol2; try discriminate.
  destruct tb as [| | | | | |cid' vol3| |]; try discriminate.
  destruct vol3; try discriminate.
  reflexivity.
Qed.

Lemma ptr_field_chain_det_and_exact :
  forall ge e le m m1 field_ok lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2,
  ptr_var_no_self_alias ge e ->
  (forall cid f co delta bf,
     Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some co ->
     Ctypes.field_offset (genv_cenv ge) (pos_of_z f) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
     field_ok cid f = true -> bf = Ctypes.Full) ->
  is_ptr_field_chain_lv field_ok lv = true ->
  Clight.eval_lvalue ge e le m (to_clight_expr lv) loc1 ofs1 bf1 ->
  Cop.sem_cast v (to_ctype (clight_typeof lv)) (to_ctype (clight_typeof lv)) m = Some v' ->
  Clight.assign_loc (genv_cenv ge) (to_ctype (clight_typeof lv)) m loc1 ofs1 bf1 v' m1 ->
  Clight.eval_lvalue ge e le m1 (to_clight_expr lv) loc2 ofs2 bf2 ->
  Clight.deref_loc (to_ctype (clight_typeof lv)) m1 loc2 ofs2 bf2 v2 ->
  v' = v /\ v2 = v.
Proof.
  intros ge e le m m1 field_ok lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2 Hnsa Hfo Hlv Hl1 Hca Has Hl2 Hdr.
  destruct lv as [| | | | | | | | | | |base f ty| |]; try discriminate.
  destruct base as [| | | | | |inner tb| | | | | | |]; try discriminate.
  destruct inner as [| | | |p tp| | | | | | | | |]; try discriminate.
  destruct tp as [| | | |tp0 vol1| | | |]; try discriminate.
  destruct tp0 as [| | | | | |cid vol2| |]; try discriminate.
  destruct vol1; try discriminate; destruct vol2; try discriminate.
  destruct tb as [| | | | | |cid' vol3| |]; try discriminate.
  destruct vol3; try discriminate.
  cbn [is_ptr_field_chain_lv] in Hlv; repeat rewrite andb_true_iff in Hlv;
    destruct Hlv as [[[_ Hcid] Hty] Hfk]; apply Z.eqb_eq in Hcid; subst cid'.
  simpl in Hl1, Hl2, Hca, Has, Hdr.
  inv Hl1; [|simpl in *; discriminate]; inv Hl2; [|simpl in *; discriminate].
  simpl in *; repeat match goal with H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => inv H end.
  lazymatch goal with
  | Hc1 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?co1,
    Hc2 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?co2 |- _ =>
    rewrite Hc1 in Hc2; inv Hc2 end.
  lazymatch goal with
  | Hf1 : Ctypes.field_offset (genv_cenv ge) (pos_of_z f) _ = Errors.OK (?d1, ?bf1a),
    Hf2 : Ctypes.field_offset (genv_cenv ge) (pos_of_z f) _ = Errors.OK (?d2, ?bf2a) |- _ =>
    assert (Hbf1 : bf1a = Ctypes.Full) by (eapply Hfo; eassumption);
    rewrite Hbf1 in Hf1; rewrite Hf1 in Hf2; inv Hf2; subst end.
  assert (Hcast : v' = v /\ Ctypes.type_is_volatile (to_ctype ty) = false /\
    exists ch, Ctypes.access_mode (to_ctype ty) = Ctypes.By_value ch /\ Val.load_result ch v = v).
  { destruct ty as [|[] [] []|[] []|[] []|? []| | | |]; simpl in Hty; try discriminate;
      unfold Cop.sem_cast in Hca; simpl in Hca; change Archi.ptr64 with true in Hca;
      destruct v; simpl in Hca; try discriminate; inv Hca;
      (split; [reflexivity | split; [reflexivity | eexists; split; [reflexivity | try reflexivity; unfold Mptr; change Archi.ptr64 with true; reflexivity]]]). }
  destruct Hcast as [Hv' [Hnv [ch [Ham Hlr]]]]; subst v'.
  inv Has; try congruence;
    lazymatch goal with Hch : Ctypes.access_mode _ = Ctypes.By_value _ |- _ => rewrite Ham in Hch; inv Hch end.
  lazymatch goal with
  | Hst : Mem.storev ?ch0 m (Vptr ?b1 ?of1) v = Some m1,
    He1 : Clight.eval_expr ge e le m (Clight.Ederef (Clight.Evar (pos_of_z p) _) _) (Vptr ?b1 ?o1),
    He2 : Clight.eval_expr ge e le m1 (Clight.Ederef (Clight.Evar (pos_of_z p) _) _) (Vptr ?b2 ?o2) |- _ =>
    assert (Hp1 : exists bp,
      (Maps.PTree.get (pos_of_z p) e = Some (bp, Ctypes.Tpointer (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr) Ctypes.noattr) \/
       (Maps.PTree.get (pos_of_z p) e = None /\ Globalenvs.Genv.find_symbol ge (pos_of_z p) = Some bp)) /\
      Mem.loadv AST.Mptr m (Vptr bp Ptrofs.zero) = Some (Vptr b1 o1))
      by (inv He1; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ m (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ m _ _ _ _ |- _ =>
            inv Hl; inv Hd; try (simpl in *; discriminate);
            lazymatch goal with Hep : Clight.eval_expr _ _ _ m (Clight.Evar (pos_of_z p) _) (Vptr b1 o1) |- _ =>
              inv Hep; lazymatch goal with Hlp : Clight.eval_lvalue _ _ _ m (Clight.Evar (pos_of_z p) _) _ _ _, Hdp : Clight.deref_loc _ m _ _ _ _ |- _ =>
                inv Hlp; (inv Hdp; try (simpl in *; discriminate);
                  lazymatch goal with Hch : Ctypes.access_mode _ = Ctypes.By_value _, Hld : Mem.loadv _ m (Vptr _ Ptrofs.zero) = Some (Vptr b1 o1) |- _ =>
                    simpl in Hch; inv Hch; ((eexists; split; [left; eassumption | exact Hld]) || (eexists; split; [right; split; eassumption | exact Hld])) end) end end end);
    assert (Hp2 : exists bp2,
      (Maps.PTree.get (pos_of_z p) e = Some (bp2, Ctypes.Tpointer (Ctypes.Tstruct (pos_of_z cid) Ctypes.noattr) Ctypes.noattr) \/
       (Maps.PTree.get (pos_of_z p) e = None /\ Globalenvs.Genv.find_symbol ge (pos_of_z p) = Some bp2)) /\
      Mem.loadv AST.Mptr m1 (Vptr bp2 Ptrofs.zero) = Some (Vptr b2 o2))
      by (inv He2; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ m1 (Clight.Ederef _ _) _ _ _, Hd : Clight.deref_loc _ m1 _ _ _ _ |- _ =>
            inv Hl; inv Hd; try (simpl in *; discriminate);
            lazymatch goal with Hep : Clight.eval_expr _ _ _ m1 (Clight.Evar (pos_of_z p) _) (Vptr b2 o2) |- _ =>
              inv Hep; lazymatch goal with Hlp : Clight.eval_lvalue _ _ _ m1 (Clight.Evar (pos_of_z p) _) _ _ _, Hdp : Clight.deref_loc _ m1 _ _ _ _ |- _ =>
                inv Hlp; (inv Hdp; try (simpl in *; discriminate);
                  lazymatch goal with Hch : Ctypes.access_mode _ = Ctypes.By_value _, Hld : Mem.loadv _ m1 (Vptr _ Ptrofs.zero) = Some (Vptr b2 o2) |- _ =>
                    simpl in Hch; inv Hch; ((eexists; split; [left; eassumption | exact Hld]) || (eexists; split; [right; split; eassumption | exact Hld])) end) end end end);
    destruct Hp1 as [bp [Hbp Hldp1]], Hp2 as [bp2 [Hbp2 Hldp2]];
    assert (Hbpeq : bp2 = bp) by (destruct Hbp as [Hb1|[Hb1a Hb1b]], Hbp2 as [Hb2|[Hb2a Hb2b]]; congruence); subst bp2;
    pose proof (Hnsa (pos_of_z p) bp _ m b1 o1 Hbp Hldp1) as Hne_b;
    unfold Mem.storev in Hst; destruct (zle (Ptrofs.unsigned of1 + size_chunk ch0) Ptrofs.modulus); [|discriminate];
    unfold Mem.loadv in Hldp1, Hldp2;
    destruct (zle (Ptrofs.unsigned Ptrofs.zero + size_chunk AST.Mptr) Ptrofs.modulus); [|discriminate];
    rewrite (Mem.load_store_other ch0 m b1 (Ptrofs.unsigned of1) v m1 Hst AST.Mptr bp (Ptrofs.unsigned Ptrofs.zero) ltac:(left; congruence)) in Hldp2;
    rewrite Hldp1 in Hldp2; inv Hldp2 end.
  split; [reflexivity|].
  inv Hdr; try congruence;
    lazymatch goal with Hch : Ctypes.access_mode _ = Ctypes.By_value _ |- _ => rewrite Ham in Hch; inv Hch end.
  lazymatch goal with Hst : Mem.store ?ch0 m ?b1 (Ptrofs.unsigned ?of1) v = Some m1,
                      Hld : Mem.loadv ?ch0 m1 (Vptr ?b1 ?of1) = Some v2 |- _ =>
    unfold Mem.loadv in Hld; destruct (zle (Ptrofs.unsigned of1 + size_chunk ch0) Ptrofs.modulus); [|discriminate];
    pose proof (Mem.load_store_same ch0 m b1 (Ptrofs.unsigned of1) v m1 Hst) as Hls;
    rewrite Hld in Hls; inv Hls; exact Hlr end.
Qed.

Fixpoint norm_tierd_chained_ptr_field_aux (field_ok : Z -> Z -> bool) (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet k e) rest =>
      let rest' := norm_tierd_chained_ptr_field_aux field_ok after rest in
      let kid := pos_of_z k in
      let ty := clight_typeof e in
      if Z.gtb k 0 && negb (after kid) && negb (sc_expr_reads_id kid e) && negb (is_pure_const_kexpr e) then
        match rest' with
        | KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSAssign lv2 (KETemp k2 ty2)) =>
            if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
               btype_eqb ty1 ty && btype_eqb ty2 ty &&
               btype_eqb (clight_typeof lv1) ty &&
               is_ptr_field_chain_lv field_ok lv1 &&
               negb (sc_expr_reads_id kid lv2) then
              KSSeq (KSAssign lv1 e) (KSAssign lv2 lv1)
            else KSSeq (KSSet k e) rest'
        | KSSeq (KSAssign lv1 (KETemp k1 ty1)) (KSSeq (KSAssign lv2 (KETemp k2 ty2)) tl) =>
            if Pos.eqb (pos_of_z k1) kid && Pos.eqb (pos_of_z k2) kid &&
               btype_eqb ty1 ty && btype_eqb ty2 ty &&
               btype_eqb (clight_typeof lv1) ty &&
               is_ptr_field_chain_lv field_ok lv1 &&
               negb (sc_expr_reads_id kid lv2) &&
               negb (sc_stmt_reads_id kid tl) then
              KSSeq (KSAssign lv1 e) (KSSeq (KSAssign lv2 lv1) tl)
            else KSSeq (KSSet k e) rest'
        | _ => KSSeq (KSSet k e) rest'
        end
      else KSSeq (KSSet k e) rest'
  | KSSeq a b =>
      let b' := norm_tierd_chained_ptr_field_aux field_ok after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_chained_ptr_field_aux field_ok la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_chained_ptr_field_aux field_ok after t) (norm_tierd_chained_ptr_field_aux field_ok after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_chained_ptr_field_aux field_ok la b) (norm_tierd_chained_ptr_field_aux field_ok la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_chained_ptr_field_aux field_ok la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_chained_ptr_field_aux field_ok after b)
  | other => other
  end.

Definition norm_tierd_chained_ptr_field_clight (field_ok : Z -> Z -> bool) (s : clight_stmt) : clight_stmt :=
  norm_tierd_chained_ptr_field_aux field_ok (fun _ => false) s.

Lemma norm_tierd_chained_ptr_field_aux_reads_sub : forall field_ok s after id,
  sc_stmt_reads_id id (norm_tierd_chained_ptr_field_aux field_ok after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros field_ok s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_chained_ptr_field_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_chained_ptr_field_aux field_ok after s2) in *.
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    cbv zeta in Hrd.
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && negb (sc_expr_reads_id (pos_of_z k) rhs) && negb (is_pure_const_kexpr rhs));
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
                is_ptr_field_chain_lv field_ok lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv2)) eqn:Eg;
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[_ _] _] _] _] Hcl] _].
      simpl in Hrd |- *; rewrite (ptr_field_chain_lv_reads_no_id field_ok lv1 id Hcl) in Hrd; simpl in Hrd.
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
                is_ptr_field_chain_lv field_ok lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv2) &&
                negb (sc_stmt_reads_id (pos_of_z k) b2)) eqn:Eg;
        [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[[_ _] _] _] _] Hcl] _] _].
      simpl in Hrd |- *; rewrite (ptr_field_chain_lv_reads_no_id field_ok lv1 id Hcl) in Hrd; simpl in Hrd.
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

Lemma norm_tierd_chained_ptr_field_aux_sound : forall fe ge e field_ok s after P,
  ptr_var_no_self_alias ge e ->
  (forall cid f co delta bf,
     Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some co ->
     Ctypes.field_offset (genv_cenv ge) (pos_of_z f) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
     field_ok cid f = true -> bf = Ctypes.Full) ->
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_chained_ptr_field_aux field_ok after s) s P.
Proof.
  intros fe ge e field_ok s; induction s using clight_stmt_ind_full; intros after P Hnsa Hfo Hna;
    cbn [norm_tierd_chained_ptr_field_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_chained_ptr_field_aux field_ok after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_chained_ptr_field_aux field_ok la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; [exact Hnsa | exact Hfo | intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]]
          |apply IHs2; [exact Hnsa | exact Hfo | exact Hna]]).
    destruct s1 as [| |k rhs| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_chained_ptr_field_aux field_ok after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet k rhs) r') (KSSeq (KSSet k rhs) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; assumption]).
    cbv zeta.
    destruct (Z.gtb k 0 && negb (after (pos_of_z k)) && negb (sc_expr_reads_id (pos_of_z k) rhs) && negb (is_pure_const_kexpr rhs)) eqn:Ek;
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
                is_ptr_field_chain_lv field_ok lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg;
        destruct Eg as [[[[[[Hk1 Hk2] Ht1] Ht2] Htlv] Hcl] Hnl2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2; apply btype_eqb_eq in Htlv;
        apply negb_true_iff in Hnl2.
      assert (Hnl1 : sc_expr_reads_id (pos_of_z k) lv1 = false)
        by (exact (ptr_field_chain_lv_reads_no_id field_ok lv1 _ Hcl)).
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
          destruct (ptr_field_chain_det_and_exact ge e le0 m m1 field_ok lv1 loc1 ofs1 bf1 loc1b ofs1b bf1b v v1' v2
                      Hnsa Hfo Hcl Hlv1 Hca1 Has1 Hlv1b Hdr1b) as [Hv1eq Hv2eq]; subst v1' v2;
          set (le_k := Maps.PTree.set (pos_of_z k) v le0);
          assert (Hag_k : te_agree_on (fun id => id <> pos_of_z k) le0 le_k)
            by (intros id Hid; unfold le_k; rewrite Maps.PTree.gso by exact Hid; reflexivity);
          assert (Hlv1k : Clight.eval_lvalue ge e le_k m (to_clight_expr lv1) loc1 ofs1 bf1)
            by (eapply (proj2 (eval_expr_te_agree ge e m le0 le_k)); [exact Hlv1 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
          assert (Hlv2k : Clight.eval_lvalue ge e le_k m1 (to_clight_expr lv2) loc2 ofs2 bf2)
            by (eapply (proj2 (eval_expr_te_agree ge e m1 le0 le_k)); [exact Hlv2 | reflexivity | intros id Hid; apply Hag_k; intro Heq; subst; congruence]);
          assert (Hr0 : ClightBigstep.exec_stmt fe ge e le_k m
                          (to_clight_stmt (norm_tierd_chained_ptr_field_aux field_ok after s2)) (E0 ** E0) le_k m' ClightBigstep.Out_normal)
            by (change (norm_tierd_chained_ptr_field_aux field_ok after s2) with r'; rewrite Er; simpl;
                rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
                [ eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv1k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                  | simpl; rewrite to_clight_expr_typeof, <- Htlv; exact Hca1
                  | rewrite to_clight_expr_typeof; exact Has1 ]
                | eapply ClightBigstep.exec_Sassign;
                  [ exact Hlv2k
                  | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                  | simpl; rewrite to_clight_expr_typeof, <- Htlv; exact Hca2
                  | exact Has2 ] ]);
          destruct (IHs2 after P Hnsa Hfo Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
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
                is_ptr_field_chain_lv field_ok lv1 &&
                negb (sc_expr_reads_id (pos_of_z k) lv2) &&
                negb (sc_stmt_reads_id (pos_of_z k) b2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg;
        destruct Eg as [[[[[[[Hk1 Hk2] Ht1] Ht2] Htlv] Hcl] Hnl2] Hnb2].
      apply Pos.eqb_eq in Hk1; apply Pos.eqb_eq in Hk2;
        apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2; apply btype_eqb_eq in Htlv;
        apply negb_true_iff in Hnl2; apply negb_true_iff in Hnb2.
      assert (Hnl1 : sc_expr_reads_id (pos_of_z k) lv1 = false)
        by (exact (ptr_field_chain_lv_reads_no_id field_ok lv1 _ Hcl)).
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
            destruct (ptr_field_chain_det_and_exact ge e le0 m m1 field_ok lv1 loc1 ofs1 bf1 loc1b ofs1b bf1b v v1' v2
                        Hnsa Hfo Hcl Hlv1 Hca1 Has1 Hlv1b Hdr1b) as [Hv1eq Hv2eq]; subst v1' v2;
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
                            (to_clight_stmt (norm_tierd_chained_ptr_field_aux field_ok after s2)) (E0 ** (E0 ** tb2)) le_t m' out)
              by (change (norm_tierd_chained_ptr_field_aux field_ok after s2) with r'; rewrite Er; simpl;
                  rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                  [ eapply ClightBigstep.exec_Sassign;
                    [ exact Hlv1k
                    | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk1, Maps.PTree.gss; reflexivity
                    | simpl; rewrite to_clight_expr_typeof, <- Htlv; exact Hca1
                    | rewrite to_clight_expr_typeof; exact Has1 ]
                  | rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
                    [ eapply ClightBigstep.exec_Sassign;
                      [ exact Hlv2k
                      | apply Clight.eval_Etempvar; unfold le_k; rewrite Hk2, Maps.PTree.gss; reflexivity
                      | simpl; rewrite to_clight_expr_typeof, <- Htlv; exact Hca2
                      | exact Has2 ]
                    | exact Hb2' ] ]);
            destruct (IHs2 after P Hnsa Hfo Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2' Hag2]];
            exists le2'; split;
            [ simpl; rewrite <- (E0_left tb2); eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sset; exact Hev | exact Hs2']
            | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
              exact (Hag2 id Hid) ] end end end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; assumption.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      try exact Hnsa; try exact Hfo;
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_chained_ptr_field_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_chained_ptr_field_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; try exact Hnsa; try exact Hfo; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_chained_ptr_field_aux field_ok la) cs id
                     (fun b0 H0 => norm_tierd_chained_ptr_field_aux_reads_sub field_ok b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_chained_ptr_field_clight_sound : forall fe ge e field_ok s le m tr le' m' out,
  ptr_var_no_self_alias ge e ->
  (forall cid f co delta bf,
     Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some co ->
     Ctypes.field_offset (genv_cenv ge) (pos_of_z f) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
     field_ok cid f = true -> bf = Ctypes.Full) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_chained_ptr_field_clight field_ok s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e field_ok s le m tr le' m' out Hnsa Hfo Hx.
  destruct (norm_tierd_chained_ptr_field_aux_sound fe ge e field_ok s (fun _ => false) (fun _ => False)
              Hnsa Hfo (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.
