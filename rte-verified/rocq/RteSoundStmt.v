(** * RteSoundStmt: soundness of the guards of instructions and statements

    - [rte_instr_sound]: the guards of an assignment or a call rule out
      every enabled undefined behavior of its execution.
    - [annotate_sound]: a statement annotated by [annotate] never reaches
      an enabled undefined behavior: execution stops on a failing RTE
      assertion first. The variable invariants of [var_ok] are taken as
      an invariant of the reachable states ([TCB_AUDIT.md]).
    - [annotate_land_ok] / [land_eager_fails]: CIL's lowering of [&&]
      puts the division guard of [(y != 0) && (x / y > 1)] in the branch
      that evaluates the division; placing it before the statement would
      be a false alarm for [y = 0]. *)

From Stdlib Require Import ZArith Bool List Lia QArith Wf_nat.
From compcert Require Import IEEE754_extra Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen RteStmt
  RteSoundBase RteSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Instructions                                                            *)
(* ========================================================================= *)

(** The alignment guard of a dereference [*e] (written or read). *)
Lemma align_sound : forall fl en m lv k, mem_ok m -> vars_ok en m (vars_lval lv) ->
  all_hold q_verified fl en m (rte_lchildren q_verified fl lv) ->
  all_hold q_verified fl en m (aligned_access fl lv) ->
  (exists a, eval_lval fl en m lv = Ok a) ->
  eval_align fl en m lv = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m lv k Hm Hv Hc H [a He] Ha.
  destruct lv as [[v|e] off]; cbn [eval_align] in Ha; [discriminate|].
  cbn [eval_lval eval_lhost] in He. apply bind_ok in He as ((bb & oo) & Hh & _).
  apply bind_ok in Hh as (pv & Hp & Hh). destruct pv as [| | |pb po|]; try discriminate.
  rewrite Hp in Ha; cbn [bind] in Ha.
  destruct (aligned m pb po (pointee (typeof e))) eqn:A; [discriminate|]. injection Ha as <-.
  cbn [ub_enabled]. destruct (f_pointer_alignment fl) eqn:F; auto. exfalso.
  assert (Hve : vars_ok en m (vars_exp e)) by (intros x Hx; apply Hv; cbn; apply in_or_app; auto).
  assert (All : all_hold q_verified fl en m (pointer_alignment (f_remove_trivial fl) e (typeof e))).
  { unfold aligned_access in H. destruct (host_emits_alignment e) eqn:Hem.
    - cbn [rte_lchildren rte_lhost] in Hc. apply all_hold_app in Hc as [Hc _].
      assert (I := host_alignment_incl _ _ _ _ _ _ Hem Hp). rewrite F in I; cbn [gate] in I.
      exact (all_hold_incl _ _ _ _ _ _ I Hc).
    - rewrite F in H; exact H. }
  pose proof (pointer_alignment_sound _ _ _ _ _ _ _ _ _ Hm Hve Hp All). congruence.
Qed.

Fixpoint vars_args (l : list exp) : list var :=
  match l with [] => [] | a :: l' => vars_exp a ++ vars_args l' end.

Fixpoint wf_args (l : list exp) : Prop :=
  match l with [] => True | a :: l' => wf_exp a /\ wf_args l' end.

Lemma eval_args_sound : forall fl en m l, mem_ok m -> wf_args l -> vars_ok en m (vars_args l) ->
  all_hold q_verified fl en m (rte_args q_verified fl l) ->
  forall k, eval_args fl en m l = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m l Hm; induction l as [|a l IH]; intros Hw Hv H k He; cbn [eval_args] in He.
  - discriminate.
  - destruct Hw as [Hwa Hwl]. cbn [vars_args] in Hv; apply vars_ok_app in Hv as [Hva Hvl].
    cbn [rte_args] in H; apply all_hold_app in H as [Ha Hl].
    apply bind_ub in He as [He|(v & _ & He)]; [exact (rte_exp_sound _ _ _ _ Hm Hwa Hva Ha k He)|].
    apply bind_ub in He as [He|(vs & _ & He)]; [exact (IH Hwl Hvl Hl k He)|discriminate].
Qed.

Definition wf_opt_lval (o : option lval) : Prop :=
  match o with None => True | Some lv => wf_lval lv end.

Definition vars_opt_lval (o : option lval) : list var :=
  match o with None => [] | Some lv => vars_lval lv end.

Definition wf_instr (i : instr) : Prop :=
  match i with
  | ISet lv e => wf_lval lv /\ wf_exp e
  | ICall ret fn args => wf_opt_lval ret /\ wf_exp fn /\ wf_args args
  | IDirectCall ret args => wf_opt_lval ret /\ wf_args args
  end.

Definition vars_instr (i : instr) : list var :=
  match i with
  | ISet lv e => vars_lval lv ++ vars_exp e
  | ICall ret fn args => vars_opt_lval ret ++ vars_exp fn ++ vars_args args
  | IDirectCall ret args => vars_opt_lval ret ++ vars_args args
  end.

Lemma valid_function_holds : forall fl en m fn n id,
  holds q_verified fl en m (AFunctionPointer fn n) -> eval fl en m fn = Ok (VFun id) ->
  exists n', m_fun m id = Some n' /\ Nat.eqb n n' = true.
Proof.
  intros fl en m fn n id H He. unfold holds in H; cbn [create_pred eval_pred] in H. rewrite He in H.
  injection H as H. destruct (m_fun m id) as [n'|]; [eauto|discriminate].
Qed.

(** Soundness of an lvalue write (used by assignments and call return lvalues). *)
Lemma write_sound : forall fl en m lv v, mem_ok m -> wf_lval lv -> vars_ok en m (vars_lval lv) ->
  all_hold q_verified fl en m (write_node q_verified fl lv) ->
  all_hold q_verified fl en m (rte_lchildren q_verified fl lv) ->
  forall k, write fl en m lv v = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m lv v Hm Hwl Hvl Hwn Hc k He.
  unfold write_node in Hwn; apply all_hold_app in Hwn as [Hal Hma].
  unfold write in He. apply bind_ub in He as [He|((b, o) & El & He)];
    [exact (rte_lval_sound _ _ _ _ Hm Hwl Hvl Hc k He)|].
  apply bind_ub in He as [He|([] & Ea & He)];
    [exact (align_sound _ _ _ _ _ Hm Hvl Hc Hal (ex_intro _ _ El) He)|].
  cbn [fst snd] in He.
  destruct (is_scalar (typeof_lval lv)) eqn:Sc; cbn [negb] in He; [|discriminate].
  destruct (valid_access m b o (typeof_lval lv)) eqn:V; cbn [negb] in He; [discriminate|].
  injection He as <-. cbn [ub_enabled]. destruct (f_mem_access fl) eqn:F; auto. exfalso.
  cbn [gate] in Hma.
  pose proof (lval_assertion_sound _ _ _ _ _ _ _ _ Hm Hvl Hwl El (is_scalar_not_fun _ Sc) Hma). congruence.
Qed.

(** Soundness of the guards of an instruction. *)
Theorem rte_instr_sound : forall fl en m i, mem_ok m -> wf_instr i -> vars_ok en m (vars_instr i) ->
  all_hold q_verified fl en m (rte_instr q_verified fl i) ->
  forall k, exec_instr fl en m i = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m i Hm Hw Hv H k He. destruct i as [lv e|ret fn args|ret args]; cbn [exec_instr] in He.
  - destruct Hw as [Hwl Hwe]. cbn [vars_instr] in Hv; apply vars_ok_app in Hv as [Hvl Hve].
    cbn [rte_instr] in H. apply all_hold_app in H as [Hwn H]. apply all_hold_app in H as [Hc He'].
    apply bind_ub in He as [He|(v & Ev & He)]; [exact (rte_exp_sound _ _ _ _ Hm Hwe Hve He' k He)|].
    exact (write_sound _ _ _ _ _ Hm Hwl Hvl Hwn Hc k He).
  - destruct Hw as (Hwr & Hwf & Hwa). cbn [vars_instr] in Hv; apply vars_ok_app in Hv as [Hvr Hv].
    apply vars_ok_app in Hv as [Hvf Hva].
    cbn [rte_instr] in H. apply all_hold_app in H as [Hwn H]. apply all_hold_app in H as [Hlc H].
    apply all_hold_app in H as [Hf H]. apply all_hold_app in H as [Ha Hp].
    apply bind_ub in He as [He|(f & Ef & He)]; [exact (rte_exp_sound _ _ _ _ Hm Hwf Hvf Hf k He)|].
    apply bind_ub in He as [He|(vs & _ & He)]; [exact (eval_args_sound _ _ _ _ Hm Hwa Hva Ha k He)|].
    assert (Fp : f_pointer_call fl = true ->
                 exists id n', f = VFun id /\ m_fun m id = Some n' /\ Nat.eqb (length args) n' = true).
    { intros F. rewrite F in Hp; cbn [gate] in Hp.
      specialize (Hp _ false (or_introl eq_refl)).
      destruct f as [| | | |id].
      all: try (unfold holds in Hp; cbn [create_pred eval_pred] in Hp; rewrite Ef in Hp; discriminate).
      destruct (valid_function_holds _ _ _ _ _ _ Hp Ef) as (n' & Hn & En); eauto. }
    destruct f as [| | | |id]; try (injection He as <-; cbn [ub_enabled];
      destruct (f_pointer_call fl) eqn:F; auto; destruct (Fp eq_refl) as (? & ? & HH & _); discriminate).
    destruct (m_fun m id) as [n|] eqn:Mf.
    + destruct (Nat.eqb n (length args)) eqn:Nn.
      * destruct ret as [lv|]; [|discriminate].
        exact (write_sound _ _ _ _ _ Hm Hwr Hvr Hwn Hlc k He).
      * injection He as <-; cbn [ub_enabled]. destruct (f_pointer_call fl) eqn:F; auto.
        destruct (Fp eq_refl) as (id' & n' & HH & Hm' & En). injection HH as <-.
        rewrite Mf in Hm'; injection Hm' as <-. apply Nat.eqb_eq in En; rewrite En, Nat.eqb_refl in Nn.
        discriminate.
    + injection He as <-; cbn [ub_enabled]. destruct (f_pointer_call fl) eqn:F; auto.
      destruct (Fp eq_refl) as (id' & n' & HH & Hm' & _). injection HH as <-. congruence.
  - destruct Hw as [Hwr Hwa]. cbn [vars_instr] in Hv; apply vars_ok_app in Hv as [Hvr Hva].
    cbn [rte_instr] in H. apply all_hold_app in H as [Hwn H].
    apply all_hold_app in H as [Hlc Ha].
    apply bind_ub in He as [He|(vs & _ & He)]; [exact (eval_args_sound _ _ _ _ Hm Hwa Hva Ha k He)|].
    destruct ret as [lv|]; [|discriminate].
    exact (write_sound _ _ _ _ _ Hm Hwr Hvr Hwn Hlc k He).
Qed.

(* ========================================================================= *)
(* 2. Annotated statements                                                    *)
(* ========================================================================= *)

Fixpoint wf_stmt (s : stmt) : Prop :=
  match s with
  | SSkip | SAssert _ => True
  | SInstr i => wf_instr i
  | SSeq s1 s2 => wf_stmt s1 /\ wf_stmt s2
  | SIf c s1 s2 => wf_exp c /\ wf_stmt s1 /\ wf_stmt s2
  | SLoop pre c body => wf_stmt pre /\ wf_exp c /\ wf_stmt body
  end.

Fixpoint vars_stmt (s : stmt) : list var :=
  match s with
  | SSkip | SAssert _ => []
  | SInstr i => vars_instr i
  | SSeq s1 s2 => vars_stmt s1 ++ vars_stmt s2
  | SIf c s1 s2 => vars_exp c ++ vars_stmt s1 ++ vars_stmt s2
  | SLoop pre c body => vars_stmt pre ++ vars_exp c ++ vars_stmt body
  end.

(** The RTE assertions only read the state: they either let execution go
    on in the same state, with every guard holding, or stop it. *)
Lemma exec_asserts : forall n fl en m l o, exec n fl en m (asserts q_verified l) = o ->
  (o = ONormal m /\ all_hold q_verified fl en m l) \/ o = OAssertFail \/ o = OTimeout.
Proof.
  induction n as [|n IH]; intros fl en m l o H; cbn [exec] in H; [right; right; auto|].
  destruct l as [|[a inv] l]; cbn [asserts] in H.
  - left; split; [auto|]. intros a inv Hin; destruct Hin.
  - destruct n as [|n']; cbn [exec] in H; [right; right; auto|].
    destruct (eval_pred fl en m (create_pred q_verified a)) as [[]|] eqn:P.
    + destruct (IH fl en m l o H) as [[E Hl]|[E|E]]; subst o; auto.
      left; split; auto. intros a' inv' [E2|Hin]; [injection E2 as <- <-; exact P|exact (Hl _ _ Hin)].
    + right; left; auto.
    + right; left; auto.
Qed.

Section Annot.

Variables (fl : flags) (en : env).

(** The invariant of the reachable states: the memory model is as RTE
    assumes, and instructions keep it. *)
Variable Inv : mem -> Prop.
Hypothesis Inv_ok : forall m, Inv m -> mem_ok m.
Hypothesis Inv_step : forall m i m', Inv m -> exec_instr fl en m i = Ok m' -> Inv m'.

Lemma asserts_normal : forall n m l m', exec n fl en m (asserts q_verified l) = ONormal m' ->
  m' = m /\ all_hold q_verified fl en m l.
Proof.
  intros n m l m' A. destruct (exec_asserts _ _ _ _ _ _ A) as [[E Hal]|[E|E]]; try discriminate.
  injection E as E. auto.
Qed.

Lemma asserts_not_ub : forall n m l k, exec n fl en m (asserts q_verified l) <> OUb k.
Proof.
  intros n m l k A. destruct (exec_asserts _ _ _ _ _ _ A) as [[E _]|[E|E]]; discriminate.
Qed.

Lemma exec_annot_inv : forall n s m m', Inv m ->
  exec n fl en m (annotate q_verified fl s) = ONormal m' -> Inv m'.
Proof.
  intros n; induction n as [n IH] using lt_wf_ind; intros s m m' Hi H.
  destruct n as [|n]; cbn [exec] in H; [discriminate|].
  destruct s; cbn [annotate] in H.
  - injection H as <-; auto.
  - destruct (exec n fl en m (asserts q_verified (rte_instr q_verified fl i))) as [mA| | | |] eqn:A;
      try discriminate.
    destruct (asserts_normal _ _ _ _ A) as [-> _].
    destruct n as [|n']; cbn [exec] in H; [discriminate|].
    destruct (exec_instr fl en m i) as [mB| |] eqn:X; try discriminate. injection H as <-. eauto.
  - destruct (exec n fl en m (annotate q_verified fl s1)) as [mA| | | |] eqn:A; try discriminate.
    refine (IH _ _ _ _ _ (IH _ _ _ _ _ Hi A) H); lia.
  - destruct (exec n fl en m (asserts q_verified (rte_exp q_verified fl c))) as [mA| | | |] eqn:A;
      try discriminate.
    destruct (asserts_normal _ _ _ _ A) as [-> _].
    destruct n as [|n']; cbn [exec] in H; [discriminate|].
    destruct (eval fl en m c) as [v| |]; try discriminate.
    destruct (truthy v) as [[]|]; try discriminate.
    + refine (IH _ _ _ _ _ Hi H); lia.
    + refine (IH _ _ _ _ _ Hi H); lia.
  - destruct (exec n fl en m (SSeq (annotate q_verified fl s1) (asserts q_verified (rte_exp q_verified fl c))))
      as [mA| | | |] eqn:A; try discriminate.
    assert (Hi1 : Inv mA).
    { destruct n as [|n']; cbn [exec] in A; [discriminate|].
      destruct (exec n' fl en m (annotate q_verified fl s1)) as [mP| | | |] eqn:A1; try discriminate.
      destruct (asserts_normal _ _ _ _ A) as [-> _]. refine (IH _ _ _ _ _ Hi A1); lia. }
    destruct (eval fl en mA c) as [v| |]; try discriminate.
    destruct (truthy v) as [[]|]; try (injection H as <-; auto); try discriminate.
    destruct (exec n fl en mA (annotate q_verified fl s2)) as [mB| | | |] eqn:B; try discriminate.
    assert (Hi2 : Inv mB) by (refine (IH _ _ _ _ _ Hi1 B); lia).
    change (SLoop (SSeq (annotate q_verified fl s1) (asserts q_verified (rte_exp q_verified fl c))) c
              (annotate q_verified fl s2)) with (annotate q_verified fl (SLoop s1 c s2)) in H.
    refine (IH _ _ _ _ _ Hi2 H); lia.
  - destruct (eval_pred fl en m p) as [[]|]; try discriminate. injection H as <-; auto.
Qed.

Definition vars_inv (s : stmt) : Prop := forall m, Inv m -> vars_ok en m (vars_stmt s).

Lemma vars_inv_app : forall l1 l2, (forall m, Inv m -> vars_ok en m (l1 ++ l2)) ->
  (forall m, Inv m -> vars_ok en m l1) /\ (forall m, Inv m -> vars_ok en m l2).
Proof.
  intros l1 l2 H; split; intros m Hm; destruct (proj1 (vars_ok_app en m l1 l2) (H m Hm)); auto.
Qed.

(** An annotated statement never reaches an enabled undefined behavior:
    a failing RTE assertion stops it first. *)
Theorem annotate_sound : forall n s m k, vars_inv s -> wf_stmt s -> Inv m ->
  exec n fl en m (annotate q_verified fl s) = OUb k -> ub_enabled fl k = false.
Proof.
  intros n; induction n as [n IH] using lt_wf_ind; intros s m k Hv Hw Hi H.
  destruct n as [|n]; cbn [exec] in H; [discriminate|].
  pose proof (Inv_ok m Hi) as Hm. unfold vars_inv in Hv.
  destruct s; cbn [annotate] in H; cbn [vars_stmt wf_stmt] in Hv, Hw.
  - discriminate.
  - destruct (exec n fl en m (asserts q_verified (rte_instr q_verified fl i))) as [mA| |kA| |] eqn:A;
      try discriminate.
    + destruct (asserts_normal _ _ _ _ A) as [-> Hal].
      destruct n as [|n']; cbn [exec] in H; [discriminate|].
      destruct (exec_instr fl en m i) as [mB|kB|] eqn:X; try discriminate. injection H as <-.
      exact (rte_instr_sound _ _ _ _ Hm Hw (Hv m Hi) Hal kB X).
    + exfalso; exact (asserts_not_ub _ _ _ _ A).
  - destruct Hw as [Hw1 Hw2]. apply vars_inv_app in Hv as [Hv1 Hv2].
    destruct (exec n fl en m (annotate q_verified fl s1)) as [mA| |kA| |] eqn:A; try discriminate.
    + refine (IH _ _ s2 mA k Hv2 Hw2 (exec_annot_inv _ _ _ _ Hi A) H); lia.
    + injection H as ->. refine (IH _ _ s1 m k Hv1 Hw1 Hi A); lia.
  - destruct Hw as (Hwc & Hw1 & Hw2). apply vars_inv_app in Hv as [Hvc Hv].
    apply vars_inv_app in Hv as [Hv1 Hv2].
    destruct (exec n fl en m (asserts q_verified (rte_exp q_verified fl c))) as [mA| |kA| |] eqn:A;
      try discriminate.
    + destruct (asserts_normal _ _ _ _ A) as [-> Hal].
      destruct n as [|n']; cbn [exec] in H; [discriminate|].
      destruct (eval fl en m c) as [v| kk |] eqn:Ec; try discriminate.
      * destruct (truthy v) as [[]|]; try discriminate.
        -- refine (IH _ _ s1 m k Hv1 Hw1 Hi H); lia.
        -- refine (IH _ _ s2 m k Hv2 Hw2 Hi H); lia.
      * injection H as ->. exact (rte_exp_sound _ _ _ _ Hm Hwc (Hvc m Hi) Hal k Ec).
    + exfalso; exact (asserts_not_ub _ _ _ _ A).
  - destruct Hw as (Hwp & Hwc & Hwb). apply vars_inv_app in Hv as [Hvp Hv].
    apply vars_inv_app in Hv as [Hvc Hvb].
    destruct (exec n fl en m (SSeq (annotate q_verified fl s1) (asserts q_verified (rte_exp q_verified fl c))))
      as [mA| |kA| |] eqn:A; try discriminate.
    + destruct n as [|n']; cbn [exec] in A; [discriminate|].
      destruct (exec n' fl en m (annotate q_verified fl s1)) as [mP| | | |] eqn:A1; try discriminate.
      destruct (asserts_normal _ _ _ _ A) as [-> Hal].
      assert (Hi1 : Inv mP) by (eapply exec_annot_inv; eauto).
      destruct (eval fl en mP c) as [v| kk |] eqn:Ec; try discriminate.
      * destruct (truthy v) as [[]|]; try discriminate.
        destruct (exec (S n') fl en mP (annotate q_verified fl s2)) as [mB| |kB| |] eqn:B; try discriminate.
        -- assert (Hi2 : Inv mB) by (eapply exec_annot_inv; eauto).
           change (SLoop (SSeq (annotate q_verified fl s1) (asserts q_verified (rte_exp q_verified fl c))) c
                     (annotate q_verified fl s2)) with (annotate q_verified fl (SLoop s1 c s2)) in H.
           refine (IH _ _ (SLoop s1 c s2) mB k _ _ Hi2 H); [lia| |].
           ++ intros mm Hmm. cbn [vars_stmt]. apply vars_ok_app; split; [exact (Hvp mm Hmm)|].
              apply vars_ok_app; split; [exact (Hvc mm Hmm)|exact (Hvb mm Hmm)].
           ++ cbn [wf_stmt]; auto.
        -- injection H as ->. refine (IH _ _ s2 mP k Hvb Hwb Hi1 B); lia.
      * injection H as ->. pose proof (Inv_ok mP Hi1) as Hm0.
        exact (rte_exp_sound _ _ _ _ Hm0 Hwc (Hvc mP Hi1) Hal k Ec).
    + injection H as ->. destruct n as [|n']; cbn [exec] in A; [discriminate|].
      destruct (exec n' fl en m (annotate q_verified fl s1)) as [mP| |kP| |] eqn:A1; try discriminate.
      * exfalso; exact (asserts_not_ub _ _ _ _ A).
      * injection A as ->. refine (IH _ _ s1 m k Hvp Hwp Hi A1); lia.
  - destruct (eval_pred fl en m p) as [[]|]; discriminate.
Qed.

End Annot.

(* ========================================================================= *)
(* 3. Guards of a lowered [&&] stay in their branch                           *)
(* ========================================================================= *)

(** With [x = 7], [y = 0]: the annotated lowering runs normally, while the
    guards of [x / y] placed before the whole statement fail. *)
Theorem annotate_land_ok : exists m',
  exec 20 flags_default ex_env ex_mem (annotate q_verified flags_default land_lowered) = ONormal m'.
Proof. eexists. vm_compute. reflexivity. Qed.

Theorem land_eager_fails :
  exec 20 flags_default ex_env ex_mem (land_eager q_verified flags_default) = OAssertFail.
Proof. vm_compute. reflexivity. Qed.
