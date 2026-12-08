(** * KernelSpecCompCertBridge: KernelSpec_core over upstream CompCert 3.18

    Direct bridges to [compcert.lib.{Integers,Floats}],
    [compcert.common.{Values,Memory}] and
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}] (no mirror):
    - ghost erasure over [ClightBigstep.exec_stmt] (Clight2 parameters,
      [function_entry2]): ghost blocks that only assign ghost temporaries
      can be erased anywhere a sequence starts, with the same trace, final
      memory, outcome and non-ghost temporaries ([bridge_ghost_erasure_sound]);
      a store into a ghost block leaves every non-ghost block unchanged
      ([bridge_ghost_store_frame]), a store into a non-ghost block is
      observable ([bridge_nonghost_store_observable], the effect of
      [ghost_builtin_write]);
    - frames of generated [assigns] clauses: a store leaves disjoint
      locations unchanged and an unlisted write is observable;
    - Reduc: C/ACSL [%] truncates ([Int.mods]), [1.0/3.0] and [1e308] as
      CompCert doubles lie outside their "%.12g" literals, NaN compares
      unequal to itself;
    - property consolidation over concrete Clight executions.

    Zero custom axioms; the only parameters are CompCert's
    [Events.external_functions_sem] / [inline_assembly_sem]. *)

From Stdlib Require Import ZArith Bool List QArith Qreals Reals.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Events Globalenvs Ctypes Cop Clight ClightBigstep.
From KernelSpecVerified Require Import KernelSpecTypes PropertyConsolidation ReducValue2Acsl NegativeWitnesses.
Import ListNotations.


Section GHOST_CLIGHT.

Variable ge : genv.
Variable gh : ident -> bool.

Fixpoint expr_reads_ghost (a : expr) : bool :=
  match a with
  | Etempvar id _ => gh id
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ => expr_reads_ghost a1
  | Ebinop _ a1 a2 _ => expr_reads_ghost a1 || expr_reads_ghost a2
  | _ => false
  end.

Definition agree_ng (le1 le2 : temp_env) : Prop :=
  forall id, gh id = false -> le1 ! id = le2 ! id.

Lemma agree_ng_refl : forall le, agree_ng le le.
Proof. intros le id _; reflexivity. Qed.

Lemma agree_ng_sym : forall le1 le2, agree_ng le1 le2 -> agree_ng le2 le1.
Proof. intros le1 le2 H id G; symmetry; auto. Qed.

Lemma agree_ng_trans : forall le1 le2 le3, agree_ng le1 le2 -> agree_ng le2 le3 -> agree_ng le1 le3.
Proof. intros le1 le2 le3 H1 H2 id G; rewrite H1; auto. Qed.

Lemma agree_ng_set : forall le1 le2 id v, agree_ng le1 le2 ->
  agree_ng (PTree.set id v le1) (PTree.set id v le2).
Proof.
  intros le1 le2 id v H x G; rewrite !PTree.gsspec; destruct (peq x id); auto.
Qed.

Lemma agree_ng_set_ghost : forall le id v, gh id = true -> agree_ng le (PTree.set id v le).
Proof.
  intros le id v Hg x G; rewrite PTree.gso; auto; intro; subst; congruence.
Qed.

Lemma eval_agree : forall e le1 m le2, agree_ng le1 le2 ->
  (forall a v, eval_expr ge e le1 m a v -> expr_reads_ghost a = false -> eval_expr ge e le2 m a v) /\
  (forall a b o bf, eval_lvalue ge e le1 m a b o bf -> expr_reads_ghost a = false ->
     eval_lvalue ge e le2 m a b o bf).
Proof.
  intros e le1 m le2 AG.
  apply (eval_expr_lvalue_ind ge e le1 m
    (fun a v => expr_reads_ghost a = false -> eval_expr ge e le2 m a v)
    (fun a b o bf => expr_reads_ghost a = false -> eval_lvalue ge e le2 m a b o bf));
  intros; simpl in *;
  repeat match goal with H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H end;
  try (econstructor; eauto; fail).
  - constructor. rewrite <- AG; auto.
Qed.

(** Statements made only of ghost code: assignments to ghost temporaries,
    conditionals and sequences (what [Ghost_accesses] / [Ghost_cfg] accept
    as a ghost block that writes no non-ghost lvalue and jumps nowhere). *)
Fixpoint ghost_only (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset id _ => gh id
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => ghost_only s1 && ghost_only s2
  | _ => false
  end.

(** Non-ghost base statements: they never read a ghost temporary. *)
Definition ng_base (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None => true
  | Sassign a1 a2 => negb (expr_reads_ghost a1) && negb (expr_reads_ghost a2)
  | Sset id a => negb (gh id) && negb (expr_reads_ghost a)
  | Sreturn (Some a) => negb (expr_reads_ghost a)
  | _ => false
  end.

(** Programs with ghost blocks interleaved anywhere as sequence heads. *)
Fixpoint mixed (s : statement) : bool :=
  match s with
  | Ssequence s1 s2 => (if ghost_only s1 then true else mixed s1) && mixed s2
  | Sifthenelse a s1 s2 => negb (expr_reads_ghost a) && mixed s1 && mixed s2
  | Sloop s1 s2 => mixed s1 && mixed s2
  | _ => ng_base s
  end.

Fixpoint erase (s : statement) : statement :=
  match s with
  | Ssequence s1 s2 => if ghost_only s1 then erase s2 else Ssequence (erase s1) (erase s2)
  | Sifthenelse a s1 s2 => Sifthenelse a (erase s1) (erase s2)
  | Sloop s1 s2 => Sloop (erase s1) (erase s2)
  | _ => s
  end.

Lemma ghost_only_exec : forall e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> ghost_only s = true ->
  m' = m /\ t = E0 /\ out = Out_normal /\ agree_ng le le'.
Proof.
  induction 1; simpl; intros G; try discriminate;
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H end.
  - repeat split; auto using agree_ng_refl.
  - repeat split; auto using agree_ng_set_ghost.
  - destruct IHexec_stmt1 as (-> & -> & _ & A1); auto.
    destruct IHexec_stmt2 as (-> & -> & -> & A2); auto.
    repeat split; eauto using agree_ng_trans.
  - destruct IHexec_stmt as (_ & _ & -> & _); auto; congruence.
  - apply IHexec_stmt; destruct b; auto.
Qed.

Theorem bridge_ghost_erasure_sound : forall e le1 m s t le1' m' out,
  exec_stmt function_entry2 ge e le1 m s t le1' m' out -> mixed s = true ->
  forall lx, agree_ng le1 lx ->
  exists lx', exec_stmt function_entry2 ge e lx m (erase s) t lx' m' out /\ agree_ng le1' lx'.
Proof.
  induction 1; simpl; intros M lx AG; try discriminate;
  repeat match goal with
         | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
         | H : negb _ = true |- _ => apply negb_true_iff in H
         end;
  pose proof (eval_agree e le m lx AG) as [EA EL].
  - exists lx; split; auto; constructor.
  - exists lx; split; auto; econstructor; eauto.
  - exists (PTree.set id v lx); split; auto using agree_ng_set; constructor; auto.
  - destruct (ghost_only s1) eqn:G1.
    + destruct (ghost_only_exec _ _ _ _ _ _ _ _ H G1) as (-> & -> & _ & A1).
      destruct (IHexec_stmt2 H2 lx) as (lx' & X & A2).
      { eapply agree_ng_trans; [apply agree_ng_sym; exact A1 | exact AG]. }
      exists lx'; split; auto.
    + destruct (IHexec_stmt1 H1 lx AG) as (l1 & X1 & A1).
      destruct (IHexec_stmt2 H2 l1 A1) as (l2 & X2 & A2).
      exists l2; split; auto; econstructor; eauto.
  - destruct (ghost_only s1) eqn:G1.
    + destruct (ghost_only_exec _ _ _ _ _ _ _ _ H G1) as (_ & _ & -> & _); congruence.
    + destruct (IHexec_stmt H1 lx AG) as (l1 & X1 & A1).
      exists l1; split; auto; eapply exec_Sseq_2; eauto.
  - destruct (IHexec_stmt ltac:(destruct b; auto) lx AG) as (l1 & X1 & A1).
    exists l1; split; auto; econstructor; eauto; destruct b; auto.
  - exists lx; split; auto; constructor.
  - exists lx; split; auto; constructor; auto.
  - exists lx; split; auto; constructor.
  - exists lx; split; auto; constructor.
  - destruct (IHexec_stmt H1 lx AG) as (l1 & X1 & A1).
    exists l1; split; auto; eapply exec_Sloop_stop1; eauto.
  - destruct (IHexec_stmt1 H3 lx AG) as (l1 & X1 & A1).
    destruct (IHexec_stmt2 H4 l1 A1) as (l2 & X2 & A2).
    exists l2; split; auto; eapply exec_Sloop_stop2; eauto.
  - destruct (IHexec_stmt1 H3 lx AG) as (l1 & X1 & A1).
    destruct (IHexec_stmt2 H4 l1 A1) as (l2 & X2 & A2).
    destruct (IHexec_stmt3 ltac:(simpl; rewrite H3, H4; auto) l2 A2) as (l3 & X3 & A3).
    exists l3; split; auto; eapply exec_Sloop_loop; eauto.
Qed.

End GHOST_CLIGHT.

(* ========================================================================= *)
(* Ghost memory blocks                                                       *)
(* ========================================================================= *)

Section GHOST_MEM.

Variable ce : composite_env.
Variable gb : block -> bool.

Theorem bridge_ghost_store_frame : forall ty m b ofs bf v m',
  assign_loc ce ty m b ofs bf v m' -> gb b = true ->
  Mem.unchanged_on (fun b' _ => gb b' = false) m m'.
Proof.
  intros ty m b ofs bf v m' A G; inversion A as [v0 chunk m0 Am St|b0 ofs0 bytes m0 Am Al1 Al2 Dj Lb Sb|sz sg pos width v0 m0 v1 Sbf]; subst.
  - simpl in St; match type of St with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
    eapply Mem.store_unchanged_on; [exact St|].
    intros i _ C; cbv beta in C; congruence.
  - eapply Mem.storebytes_unchanged_on; [exact Sb|].
    intros i _ C; cbv beta in C; congruence.
  - inversion Sbf as [sz0 sg1 attr sg0 pos0 width0 m1 addr c n m2 P1 P2 P3 P4 Ld St]; subst.
    simpl in St; match type of St with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
    eapply Mem.store_unchanged_on; [exact St|].
    intros i _ C; cbv beta in C; congruence.
Qed.

Theorem bridge_nonghost_store_observable : forall chunk m b ofs x y m',
  Mem.load chunk m b ofs = Some x -> Mem.store chunk m b ofs y = Some m' ->
  Val.load_result chunk y <> x -> Mem.load chunk m' b ofs <> Mem.load chunk m b ofs.
Proof.
  intros chunk m b ofs x y m' L S N; rewrite L, (Mem.load_store_same _ _ _ _ _ _ S); congruence.
Qed.

End GHOST_MEM.

(* ========================================================================= *)
(* Frames of generated assigns clauses                                       *)
(* ========================================================================= *)

Theorem bridge_assigns_frame : forall chunk m b ofs v m' chunk' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  b' <> b \/ ofs' + size_chunk chunk' <= ofs \/ ofs + size_chunk chunk <= ofs' ->
  Mem.load chunk' m' b' ofs' = Mem.load chunk' m b' ofs'.
Proof. intros; eapply Mem.load_store_other; eauto. Qed.

Theorem bridge_unassigned_write_observable : forall m b ofs x y m',
  Mem.load Mint32 m b ofs = Some (Vint x) -> Mem.store Mint32 m b ofs (Vint y) = Some m' -> x <> y ->
  Mem.load Mint32 m' b ofs <> Mem.load Mint32 m b ofs.
Proof.
  intros m b ofs x y m' L S N; rewrite L, (Mem.load_store_same _ _ _ _ _ _ S); simpl; congruence.
Qed.

(* ========================================================================= *)
(* Reduc: integers and floats                                                *)
(* ========================================================================= *)

Theorem bridge_c_mod_truncates : Int.signed (Int.mods (Int.repr (-399)) (Int.repr 4)) = -3.
Proof. reflexivity. Qed.

Theorem bridge_c_mod_floor_encoding : Int.mods (Int.repr (-399 - 1)) (Int.repr 4) = Int.zero.
Proof. reflexivity. Qed.

Theorem bridge_third_is_c_division :
  Float.to_bits (Float.div (Float.of_int (Int.repr 1)) (Float.of_int (Int.repr 3))) = Int64.repr bits_third.
Proof. vm_compute; reflexivity. Qed.

Theorem bridge_float_bound_excludes :
  (Q2R (333333333333 # 1000000000000) < B2R 53 1024 (b64 bits_third))%R.
Proof.
  destruct (b2q (b64 bits_third)) as [q|] eqn:E; [|vm_compute in E; discriminate].
  rewrite <- (b2q_exact _ _ E); apply Qlt_Rlt.
  vm_compute in E; inversion E; subst; vm_compute; reflexivity.
Qed.

Theorem bridge_1e308_above_literal : (IZR (10 ^ 308) < B2R 53 1024 (b64 bits_1e308))%R.
Proof.
  destruct (b2q (b64 bits_1e308)) as [q|] eqn:E; [|vm_compute in E; discriminate].
  rewrite <- (b2q_exact _ _ E).
  replace (IZR (10 ^ 308)) with (Q2R (inject_Z (10 ^ 308))) by (unfold Q2R; simpl; field).
  apply Qlt_Rlt; vm_compute in E; inversion E; subst; vm_compute; reflexivity.
Qed.

Theorem bridge_nan_unordered : Float.cmp Ceq (b64 bits_nan) (b64 bits_nan) = false.
Proof. vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* Consolidation over concrete Clight executions                             *)
(* ========================================================================= *)

Section CONSOLIDATION_CLIGHT.

Variable ge : genv.
Variable db : pdb.
Variable asrt : Z -> temp_env -> mem -> Prop.
Variables (e : env) (le0 : temp_env) (m0 : mem) (s : statement).

(** A property holds when its assertion holds in every final state of the
    terminating executions of [s] from [(e, le0, m0)]. *)
Definition clight_tv (p : Z) : Prop :=
  forall t le m out, exec_stmt function_entry2 ge e le0 m0 s t le m out -> asrt p le m.

Theorem bridge_consolidation_clight :
  (forall p em, In em (db_ems db p) -> em_status em = ETrue -> (forall h, In h (em_hyps em) -> clight_tv h) -> clight_tv p) ->
  (forall p em, In em (db_ems db p) -> is_false_em em = true -> (forall h, In h (em_hyps em) -> clight_tv h) -> ~ clight_tv p) ->
  (forall p, db_kind db p = KAdmitted -> clight_tv p) ->
  (forall p, db_kind db p = KUnverifiable -> db_ems db p = [] -> clight_tv p) ->
  forall p, valid_like (consolidate db p) = true ->
  forall t le m out, exec_stmt function_entry2 ge e le0 m0 s t le m out -> asrt p le m.
Proof.
  intros T F A U p V; exact (proj1 (consolidation_sound db clight_tv T F A U (S (length db)) [] p) V).
Qed.

End CONSOLIDATION_CLIGHT.
