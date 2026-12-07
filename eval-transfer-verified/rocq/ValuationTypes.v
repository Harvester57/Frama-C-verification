(** * ValuationTypes: syntax, concrete semantics and the [Valuation] cache.

    Foundation of [EvalTransfer_core], the verified model of Frama-C
    34.0~beta Eva's valuation-based evaluator ([engine/evaluation.ml]) and
    statement transfer ([engine/transfer_stmt.ml],
    [domains/cvalue/cvalue_transfer.ml]).

    The expression language mirrors the [Eva_ast] nodes that
    [evaluation.ml] distinguishes: integer constants, lvalues on a variable
    host ([Var]) or a memory host ([Mem]), unary and binary operators
    (arithmetic, division, comparisons) and integer casts.  Integer kinds
    carry a size in bits and a signedness; values are mathematical integers.

    Memory is a map from (base, cell offset) to a concrete cell, initialized
    ([CInt z]) or indeterminate ([CUninit]).  A pointer is the integer
    identifier of a base.  The static environment says which bases exist,
    how many cells they have, and which are [volatile]: a read of a volatile
    cell returns any value of its type, independently at every read.

    The abstract value of an integer expression is an
    [IvalVerified.IvalSpec.itv] (interval with congruence), with the
    verified forward and backward operators of [IvalVerified].  Alarms reuse
    [EngineVerified.EngineTypes.alarm_kind].

    The [Valuation] cache mirrors [Eval.record_val] of upstream
    ([eval.mli] lines 112-122): an abstract value, its [reductness]
    ([Unreduced | Reduced | Created | Dull], exactly the four constructors
    of 34.0~beta), the [volatile_expr] flag, the alarms of the evaluation,
    and the [reduction_kind] of [evaluation.ml] line 75
    ([Neither | Forward | Backward]).  For lvalue expressions the record also
    holds the evaluated location (candidate bases), as [Eval.record_loc]
    does. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
Import ListNotations.
Open Scope Z_scope.

Abbreviation itv := IvalSpec.itv.

(** ========================================================================= *)
(** Section 1: integer kinds                                                  *)
(** ========================================================================= *)

Record ikind : Type := mk_ik {
  ik_size : Z;
  ik_signed : bool
}.

Definition ik_min (k : ikind) : Z :=
  if ik_signed k then - 2 ^ (ik_size k - 1) else 0.

Definition ik_max (k : ikind) : Z :=
  if ik_signed k then 2 ^ (ik_size k - 1) - 1 else 2 ^ ik_size k - 1.

Definition in_range (k : ikind) (z : Z) : Prop := ik_min k <= z <= ik_max k.

Definition in_rangeb (k : ikind) (z : Z) : bool :=
  (ik_min k <=? z) && (z <=? ik_max k).

Definition wf_ik (k : ikind) : Prop := 1 <= ik_size k.

Definition wf_ikb (k : ikind) : bool := 1 <=? ik_size k.

(** Conversion to the kind (C99 6.3.1.3: modulo for unsigned targets; the
    modulo choice of gcc/clang for the implementation-defined signed case). *)
Definition wrap (k : ikind) (z : Z) : Z := IvalSpec.z_cast (ik_size k) (ik_signed k) z.

(** The abstract value of every value of the kind. *)
Definition range_itv (k : ikind) : itv :=
  IvalSpec.inject_range (Some (ik_min k)) (Some (ik_max k)).

(** The C [int] kind of comparison results. *)
Definition k_int : ikind := mk_ik 32 true.

Lemma in_rangeb_spec : forall k z, in_rangeb k z = true <-> in_range k z.
Proof.
  intros k z. unfold in_rangeb, in_range.
  rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma pow2_split : forall s, 1 <= s -> 2 ^ s = 2 * 2 ^ (s - 1).
Proof.
  intros s Hs. replace s with (Z.succ (s - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia. lia.
Qed.

Lemma wrap_in_range : forall k z, wf_ik k -> in_range k (wrap k z).
Proof.
  intros [s sg] z Hs. unfold wf_ik in Hs; simpl in Hs.
  unfold in_range, wrap, ik_min, ik_max, IvalSpec.z_cast; simpl.
  pose proof (pow2_split s Hs) as Hp.
  assert (Hpos : 0 < 2 ^ (s - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct sg.
  - pose proof (Z.mod_pos_bound (z + 2 ^ (s - 1)) (2 ^ s)) as Hm. lia.
  - pose proof (Z.mod_pos_bound z (2 ^ s)) as Hm. lia.
Qed.

Lemma wrap_id : forall k z, wf_ik k -> in_range k z -> wrap k z = z.
Proof.
  intros [s sg] z Hs Hr. unfold wf_ik in Hs; simpl in Hs.
  unfold in_range, wrap, ik_min, ik_max, IvalSpec.z_cast in *; simpl in *.
  pose proof (pow2_split s Hs) as Hp.
  assert (Hpos : 0 < 2 ^ (s - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct sg.
  - rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Lemma range_itv_wf : forall k, wf_ik k -> IvalSpec.wf (range_itv k).
Proof.
  intros [s sg] Hs. unfold wf_ik in Hs; simpl in Hs.
  apply IvalSpec.inject_range_wf. unfold ik_min, ik_max; simpl.
  assert (Hpos : 0 < 2 ^ (s - 1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (pow2_split s Hs). destruct sg; lia.
Qed.

Lemma range_itv_sound : forall k z, in_range k z -> IvalSpec.gamma (range_itv k) z.
Proof.
  intros k z Hr. apply IvalSpec.inject_range_sound. unfold in_range in Hr.
  simpl. lia.
Qed.

Lemma range_itv_inv : forall k z, IvalSpec.gamma (range_itv k) z -> in_range k z.
Proof.
  intros k z H. apply IvalSpec.inject_range_sound in H. simpl in H.
  unfold in_range. lia.
Qed.

(** ========================================================================= *)
(** Section 2: syntax ([Eva_ast] fragment)                                    *)
(** ========================================================================= *)

Inductive unop : Type :=
| UNeg
| UBNot
| ULNot.

Inductive binop : Type :=
| BAdd
| BSub
| BMul
| BDiv
| BMod
| BCmp (r : IvalSpec.relation).

(** [EVar x off k] is the lvalue [x.f] (cell [off] of base [x]) read at
    kind [k]; [EMem p off k] is [( *p).f]. *)
Inductive expr : Type :=
| EConst (z : Z) (k : ikind)
| EVar (x : Z) (off : Z) (k : ikind)
| EMem (p : expr) (off : Z) (k : ikind)
| EUnop (op : unop) (e : expr) (k : ikind)
| EBinop (op : binop) (e1 e2 : expr) (k : ikind)
| ECast (k : ikind) (e : expr).

Definition ekind (e : expr) : ikind :=
  match e with
  | EConst _ k | EVar _ _ k | EMem _ _ k | EUnop _ _ k | EBinop _ _ _ k | ECast k _ => k
  end.

Definition relation_eq_dec : forall r1 r2 : IvalSpec.relation, {r1 = r2} + {r1 <> r2}.
Proof. decide equality. Defined.

Definition ikind_eq_dec : forall k1 k2 : ikind, {k1 = k2} + {k1 <> k2}.
Proof. decide equality; [apply bool_dec | apply Z.eq_dec]. Defined.

Definition unop_eq_dec : forall o1 o2 : unop, {o1 = o2} + {o1 <> o2}.
Proof. decide equality. Defined.

Definition binop_eq_dec : forall o1 o2 : binop, {o1 = o2} + {o1 <> o2}.
Proof. decide equality. apply relation_eq_dec. Defined.

Definition expr_eq_dec : forall e1 e2 : expr, {e1 = e2} + {e1 <> e2}.
Proof.
  decide equality;
    first [ apply Z.eq_dec | apply ikind_eq_dec | apply unop_eq_dec | apply binop_eq_dec ].
Defined.

(** ========================================================================= *)
(** Section 3: static environment and concrete memory                        *)
(** ========================================================================= *)

Record vinfo : Type := mk_vi {
  vi_cells : Z;
  vi_volatile : bool
}.

Definition venv : Type := list (Z * vinfo).

Fixpoint vlookup (E : venv) (x : Z) : option vinfo :=
  match E with
  | [] => None
  | (y, vi) :: r => if Z.eqb x y then Some vi else vlookup r x
  end.

Definition validb (E : venv) (b off : Z) : bool :=
  match vlookup E b with
  | Some vi => (0 <=? off) && (off <? vi_cells vi)
  | None => false
  end.

Definition is_volb (E : venv) (b : Z) : bool :=
  match vlookup E b with
  | Some vi => vi_volatile vi
  | None => false
  end.

Inductive cval : Type :=
| CUninit
| CInt (z : Z).

Definition cmem : Type := Z -> Z -> cval.

Definition cstore (M : cmem) (b off : Z) (v : cval) : cmem :=
  fun b' o' => if Z.eqb b' b && Z.eqb o' off then v else M b' o'.

(** ========================================================================= *)
(** Section 4: alarms and concrete results                                    *)
(** ========================================================================= *)

(** Alarms: the Eva alarm kinds of [EngineVerified], and the overlap alarm of
    [transfer_stmt.ml] [check_overlap] ([Alarms.Overlap]). *)
Inductive alarm : Type :=
| AEva (k : EngineTypes.alarm_kind)
| AOverlap.

Definition a_div0 : alarm := AEva EngineTypes.AKDivisionByZero.
Definition a_ovf : alarm := AEva EngineTypes.AKSignedOverflow.
Definition a_mem : alarm := AEva EngineTypes.AKMemoryAccess.
Definition a_init : alarm := AEva EngineTypes.AKInitialization.

Inductive cres : Type :=
| RVal (z : Z)
| RUB (a : alarm).

(** Arithmetic result at kind [k]: signed overflow is undefined behavior,
    unsigned arithmetic wraps. *)
Definition arith (k : ikind) (r : Z) : cres :=
  if ik_signed k then (if in_rangeb k r then RVal r else RUB a_ovf) else RVal (wrap k r).

Definition eval_relb (op : IvalSpec.relation) (x y : Z) : bool :=
  match op with
  | IvalSpec.Lt => x <? y
  | IvalSpec.Le => x <=? y
  | IvalSpec.Gt => y <? x
  | IvalSpec.Ge => y <=? x
  | IvalSpec.Eq => x =? y
  | IvalSpec.Ne => negb (x =? y)
  end.

Lemma eval_relb_spec : forall op x y, eval_relb op x y = true <-> IvalSpec.eval_rel op x y.
Proof.
  intros op x y. destruct op; simpl;
    rewrite ?negb_true_iff, ?Z.ltb_lt, ?Z.leb_le, ?Z.eqb_eq, ?Z.eqb_neq; lia.
Qed.

Definition sem_unop (op : unop) (k : ikind) (z : Z) : cres :=
  match op with
  | UNeg => arith k (- z)
  | UBNot => RVal (wrap k (Z.lnot z))
  | ULNot => RVal (if Z.eqb z 0 then 1 else 0)
  end.

Definition sem_binop (op : binop) (k : ikind) (z1 z2 : Z) : cres :=
  match op with
  | BAdd => arith k (z1 + z2)
  | BSub => arith k (z1 - z2)
  | BMul => arith k (z1 * z2)
  | BDiv => if Z.eqb z2 0 then RUB a_div0 else arith k (Z.quot z1 z2)
  | BMod =>
    if Z.eqb z2 0 then RUB a_div0
    else match arith k (Z.quot z1 z2) with
         | RUB a => RUB a
         | RVal _ => arith k (Z.rem z1 z2)
         end
  | BCmp r => RVal (if eval_relb r z1 z2 then 1 else 0)
  end.

(** ========================================================================= *)
(** Section 5: concrete expression semantics                                 *)
(** ========================================================================= *)

(** A read of cell [(b, off)] at kind [k].  Volatile reads are
    nondeterministic: any value of the kind. *)
Inductive cread (E : venv) (M : cmem) (b off : Z) (k : ikind) : cres -> Prop :=
| CR_invalid :
    validb E b off = false -> cread E M b off k (RUB a_mem)
| CR_volatile : forall z,
    validb E b off = true -> is_volb E b = true -> in_range k z ->
    cread E M b off k (RVal z)
| CR_init : forall z,
    validb E b off = true -> is_volb E b = false -> M b off = CInt z ->
    cread E M b off k (RVal z)
| CR_uninit :
    validb E b off = true -> is_volb E b = false -> M b off = CUninit ->
    cread E M b off k (RUB a_init).

(** Relational semantics: every occurrence of a volatile read chooses its
    value independently.  Undefined behavior of any operand makes the
    expression undefined (C99 unsequenced evaluation). *)
Inductive ceval (E : venv) (M : cmem) : expr -> cres -> Prop :=
| CE_const : forall z k,
    ceval E M (EConst z k) (RVal z)
| CE_var : forall x off k r,
    cread E M x off k r -> ceval E M (EVar x off k) r
| CE_mem_ub : forall p off k a,
    ceval E M p (RUB a) -> ceval E M (EMem p off k) (RUB a)
| CE_mem : forall p off k b r,
    ceval E M p (RVal b) -> cread E M b off k r -> ceval E M (EMem p off k) r
| CE_unop_ub : forall op e k a,
    ceval E M e (RUB a) -> ceval E M (EUnop op e k) (RUB a)
| CE_unop : forall op e k z,
    ceval E M e (RVal z) -> ceval E M (EUnop op e k) (sem_unop op k z)
| CE_binop_ub1 : forall op e1 e2 k a,
    ceval E M e1 (RUB a) -> ceval E M (EBinop op e1 e2 k) (RUB a)
| CE_binop_ub2 : forall op e1 e2 k a,
    ceval E M e2 (RUB a) -> ceval E M (EBinop op e1 e2 k) (RUB a)
| CE_binop : forall op e1 e2 k z1 z2,
    ceval E M e1 (RVal z1) -> ceval E M e2 (RVal z2) ->
    ceval E M (EBinop op e1 e2 k) (sem_binop op k z1 z2)
| CE_cast_ub : forall k e a,
    ceval E M e (RUB a) -> ceval E M (ECast k e) (RUB a)
| CE_cast : forall k e z,
    ceval E M e (RVal z) -> ceval E M (ECast k e) (RVal (wrap k z)).

(** Determinism of an expression in a concrete state. *)
Definition det (E : venv) (M : cmem) (e : expr) : Prop :=
  forall r1 r2, ceval E M e r1 -> ceval E M e r2 -> r1 = r2.

Lemma ik_min_le_max : forall k, wf_ik k -> ik_min k <= ik_max k.
Proof.
  intros [s sg] Hs. unfold wf_ik in Hs; simpl in Hs. unfold ik_min, ik_max; simpl.
  assert (Hpos : 0 < 2 ^ (s - 1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (pow2_split s Hs). destruct sg; lia.
Qed.

Lemma cread_total : forall E M b off k, wf_ik k -> exists r, cread E M b off k r.
Proof.
  intros E M b off k Hk.
  destruct (validb E b off) eqn:Hv.
  - destruct (is_volb E b) eqn:Hvol.
    + exists (RVal (ik_min k)). apply CR_volatile; auto.
      unfold in_range. pose proof (ik_min_le_max k Hk). lia.
    + destruct (M b off) as [|z] eqn:Hm.
      * exists (RUB a_init). apply CR_uninit; auto.
      * exists (RVal z). apply CR_init; auto.
  - exists (RUB a_mem). apply CR_invalid; auto.
Qed.

(** Every kind occurring in the expression is well formed. *)
Fixpoint wf_expr (e : expr) : Prop :=
  match e with
  | EConst _ k | EVar _ _ k => wf_ik k
  | EMem p _ k | EUnop _ p k | ECast k p => wf_ik k /\ wf_expr p
  | EBinop _ e1 e2 k => wf_ik k /\ wf_expr e1 /\ wf_expr e2
  end.

Fixpoint wf_exprb (e : expr) : bool :=
  match e with
  | EConst _ k | EVar _ _ k => wf_ikb k
  | EMem p _ k | EUnop _ p k | ECast k p => wf_ikb k && wf_exprb p
  | EBinop _ e1 e2 k => wf_ikb k && wf_exprb e1 && wf_exprb e2
  end.

Lemma wf_ikb_spec : forall k, wf_ikb k = true <-> wf_ik k.
Proof. intros k. unfold wf_ikb, wf_ik. apply Z.leb_le. Qed.

Lemma wf_exprb_spec : forall e, wf_exprb e = true -> wf_expr e.
Proof.
  induction e; simpl; intros H;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
           end;
    repeat split; try (apply wf_ikb_spec; assumption); auto.
Qed.

Lemma ceval_total : forall E M e, wf_expr e -> exists r, ceval E M e r.
Proof.
  intros E M e. induction e; simpl; intros Hwf.
  - eexists. constructor.
  - destruct (cread_total E M x off k Hwf) as [r Hr]. eexists. constructor; eauto.
  - destruct Hwf as [Hk Hp]. destruct (IHe Hp) as [[b | a] Hb].
    + destruct (cread_total E M b off k Hk) as [r Hr]. eexists. eapply CE_mem; eauto.
    + eexists. apply CE_mem_ub; eauto.
  - destruct Hwf as [Hk Hp]. destruct (IHe Hp) as [[z | a] Hz].
    + eexists. apply CE_unop; eauto.
    + eexists. apply CE_unop_ub; eauto.
  - destruct Hwf as [Hk [H1 H2]].
    destruct (IHe1 H1) as [[z1 | a1] Hz1]; [| eexists; apply CE_binop_ub1; eauto].
    destruct (IHe2 H2) as [[z2 | a2] Hz2]; [| eexists; apply CE_binop_ub2; eauto].
    eexists. apply CE_binop; eauto.
  - destruct Hwf as [Hk Hp]. destruct (IHe Hp) as [[z | a] Hz].
    + eexists. apply CE_cast; eauto.
    + eexists. apply CE_cast_ub; eauto.
Qed.

(** ========================================================================= *)
(** Section 6: abstract memory                                                *)
(** ========================================================================= *)

(** An abstract cell: the abstraction of its initialized contents ([None]:
    no initialized content) and whether it may be indeterminate. *)
Record acell : Type := mk_acell {
  ac_val : option itv;
  ac_uninit : bool
}.

Definition amem : Type := Z -> Z -> acell.

Definition gamma_cell (c : acell) (v : cval) : Prop :=
  match v with
  | CUninit => ac_uninit c = true
  | CInt z => exists t, ac_val c = Some t /\ IvalSpec.gamma t z
  end.

Definition wf_cell (c : acell) : Prop :=
  match ac_val c with
  | Some t => IvalSpec.wf t
  | None => True
  end.

Definition wf_amem (S : amem) : Prop := forall b off, wf_cell (S b off).

(** Volatile cells are unconstrained: their reads are havocked anyway. *)
Definition gamma_mem (E : venv) (S : amem) (M : cmem) : Prop :=
  forall b off, validb E b off = true -> is_volb E b = false -> gamma_cell (S b off) (M b off).

Definition astore (S : amem) (b off : Z) (c : acell) : amem :=
  fun b' o' => if Z.eqb b' b && Z.eqb o' off then c else S b' o'.

Definition join_opt (a b : option itv) : option itv :=
  match a, b with
  | Some x, Some y => Some (IvalLattice.join x y)
  | Some x, None => Some x
  | None, y => y
  end.

Definition join_cell (c1 c2 : acell) : acell :=
  mk_acell (join_opt (ac_val c1) (ac_val c2)) (ac_uninit c1 || ac_uninit c2).

Definition join_amem (S1 S2 : amem) : amem := fun b o => join_cell (S1 b o) (S2 b o).

Lemma join_opt_wf : forall a b,
  wf_cell (mk_acell a false) -> wf_cell (mk_acell b false) -> wf_cell (mk_acell (join_opt a b) false).
Proof.
  intros [x|] [y|]; unfold wf_cell; simpl; intros Ha Hb; auto.
  apply IvalLattice.join_wf; auto.
Qed.

Lemma join_cell_wf : forall c1 c2, wf_cell c1 -> wf_cell c2 -> wf_cell (join_cell c1 c2).
Proof.
  intros [[x|] u1] [[y|] u2]; unfold wf_cell, join_cell; simpl; intros H1 H2; auto.
  apply IvalLattice.join_wf; auto.
Qed.

Lemma join_cell_sound_l : forall c1 c2 v,
  wf_cell c1 -> wf_cell c2 -> gamma_cell c1 v -> gamma_cell (join_cell c1 c2) v.
Proof.
  intros [[x|] u1] [[y|] u2] [|z]; unfold wf_cell, gamma_cell, join_cell; simpl;
    intros H1 H2 Hg; try (rewrite Hg; reflexivity);
    destruct Hg as [t [Ht Hz]]; try discriminate; inversion Ht; subst.
  - eexists; split; [reflexivity |]. apply IvalLattice.join_sound; auto.
  - eexists; split; [reflexivity | exact Hz].
Qed.

Lemma join_cell_sound_r : forall c1 c2 v,
  wf_cell c1 -> wf_cell c2 -> gamma_cell c2 v -> gamma_cell (join_cell c1 c2) v.
Proof.
  intros [[x|] u1] [[y|] u2] [|z]; unfold wf_cell, gamma_cell, join_cell; simpl;
    intros H1 H2 Hg; try (rewrite Hg; apply orb_true_r);
    destruct Hg as [t [Ht Hz]]; try discriminate; inversion Ht; subst.
  - eexists; split; [reflexivity |]. apply IvalLattice.join_sound; auto.
  - eexists; split; [reflexivity | exact Hz].
Qed.

Lemma join_amem_wf : forall S1 S2, wf_amem S1 -> wf_amem S2 -> wf_amem (join_amem S1 S2).
Proof. intros S1 S2 H1 H2 b o. apply join_cell_wf; auto. Qed.

Theorem join_amem_sound : forall E S1 S2 M,
  wf_amem S1 -> wf_amem S2 ->
  (gamma_mem E S1 M \/ gamma_mem E S2 M) -> gamma_mem E (join_amem S1 S2) M.
Proof.
  intros E S1 S2 M W1 W2 [H | H] b o Hv Hvol; unfold join_amem.
  - apply join_cell_sound_l; auto.
  - apply join_cell_sound_r; auto.
Qed.

Lemma astore_wf : forall S b off c, wf_amem S -> wf_cell c -> wf_amem (astore S b off c).
Proof.
  intros S b off c HS Hc b' o'. unfold astore.
  destruct (Z.eqb b' b && Z.eqb o' off); auto.
Qed.

Lemma astore_sound : forall E S M b off c v,
  gamma_mem E S M -> gamma_cell c v ->
  gamma_mem E (astore S b off c) (cstore M b off v).
Proof.
  intros E S M b off c v HS Hc b' o' Hv Hvol. unfold astore, cstore.
  destruct (Z.eqb b' b && Z.eqb o' off); auto.
Qed.

(** ========================================================================= *)
(** Section 7: the [Valuation] cache                                          *)
(** ========================================================================= *)

(** [Eval.reductness] of Frama-C 34.0~beta ([eval.mli] lines 98-102). *)
Inductive reductness : Type :=
| Unreduced
| Reduced
| Created
| Dull.

(** [reduction_kind] of [evaluation.ml] line 75. *)
Inductive reduction_kind : Type :=
| Neither
| Forward
| Backward.

Definition reductness_eqb (a b : reductness) : bool :=
  match a, b with
  | Unreduced, Unreduced | Reduced, Reduced | Created, Created | Dull, Dull => true
  | _, _ => false
  end.

Definition reduction_eqb (a b : reduction_kind) : bool :=
  match a, b with
  | Neither, Neither | Forward, Forward | Backward, Backward => true
  | _, _ => false
  end.

(** A cache record: [Eval.record_val] fused with the location record of
    lvalue expressions ([vr_loc]: the candidate bases of the location,
    empty for other expressions). *)
Record vrecord : Type := mk_vr {
  vr_value : itv;
  vr_reductness : reductness;
  vr_volatile : bool;
  vr_alarms : list alarm;
  vr_reduction : reduction_kind;
  vr_loc : list Z
}.

(** The cache is an association list; [vadd] shadows older bindings.  Every
    binding, shadowed or not, satisfies the invariant [vsound] below. *)
Definition valuation : Type := list (expr * vrecord).

Fixpoint vfind (V : valuation) (e : expr) : option vrecord :=
  match V with
  | [] => None
  | (e', r) :: V' => if expr_eq_dec e e' then Some r else vfind V' e
  end.

Definition vadd (V : valuation) (e : expr) (r : vrecord) : valuation := (e, r) :: V.

Lemma vfind_in : forall V e r, vfind V e = Some r -> In (e, r) V.
Proof.
  induction V as [| [e' r'] V IH]; simpl; intros e r H; [discriminate |].
  destruct (expr_eq_dec e e') as [-> | Hne].
  - inversion H; subst. left; reflexivity.
  - right. apply IH; exact H.
Qed.

(** [reduce_expr_recording] of [evaluation.ml] lines 268-279: volatile
    records are never updated; an [Unreduced] record becomes [Reduced]
    when the reduction is [Forward] or [Backward]. *)
Definition reduce_record (r : vrecord) (kind : reduction_kind) (v : itv) : vrecord :=
  mk_vr v
    (match vr_reductness r, kind with
     | Unreduced, Forward | Unreduced, Backward => Reduced
     | red, _ => red
     end)
    (vr_volatile r) (vr_alarms r) kind (vr_loc r).

Definition vreduce (V : valuation) (e : expr) (kind : reduction_kind) (v : itv) : valuation :=
  match vfind V e with
  | Some r => if vr_volatile r then V else vadd V e (reduce_record r kind v)
  | None => V
  end.

(** The location part of the invariant: the candidate bases of an lvalue
    record contain the base of every run that reaches a valid cell, and are
    non-volatile when the record is. *)
Definition loc_sound (E : venv) (M : cmem) (e : expr) (r : vrecord) : Prop :=
  match e with
  | EVar x off _ => vr_loc r = [x] /\ (vr_volatile r = false -> is_volb E x = false)
  | EMem p off _ =>
    (forall b, ceval E M p (RVal b) -> validb E b off = true -> In b (vr_loc r)) /\
    (vr_volatile r = false -> forall b, In b (vr_loc r) -> is_volb E b = false)
  | _ => True
  end.

(** The record invariant, for a concrete state [M]:
    - [rs_value]: every defined run of the expression is in the value;
    - [rs_alarms]: if a run is undefined, the record carries an alarm;
    - [rs_det]: a non-volatile expression is deterministic;
    - [rs_ran]: the expression has a defined run (it was evaluated on the
      path of [M]);
    - [rs_loc]: the location part above. *)
Record rsound (E : venv) (M : cmem) (e : expr) (r : vrecord) : Prop := {
  rs_wf : IvalSpec.wf (vr_value r);
  rs_value : forall z, ceval E M e (RVal z) -> IvalSpec.gamma (vr_value r) z;
  rs_alarms : forall a, ceval E M e (RUB a) -> vr_alarms r <> [];
  rs_det : vr_volatile r = false -> det E M e;
  rs_ran : exists z, ceval E M e (RVal z);
  rs_loc : loc_sound E M e r
}.

Definition vsound (E : venv) (M : cmem) (V : valuation) : Prop :=
  forall e r, In (e, r) V -> rsound E M e r.

Lemma vsound_nil : forall E M, vsound E M [].
Proof. intros E M e r H; inversion H. Qed.

Lemma vsound_add : forall E M V e r,
  vsound E M V -> rsound E M e r -> vsound E M (vadd V e r).
Proof.
  intros E M V e r HV Hr e' r' [H | H]; [inversion H; subst; exact Hr | apply HV; exact H].
Qed.

Lemma vsound_find : forall E M V e r, vsound E M V -> vfind V e = Some r -> rsound E M e r.
Proof. intros E M V e r HV H. apply HV, vfind_in; exact H. Qed.

(** A reduction of a non-volatile record is sound when the new value holds
    the unique defined result. *)
Lemma vreduce_sound : forall E M V e kind v,
  vsound E M V -> IvalSpec.wf v ->
  (forall r, vfind V e = Some r -> vr_volatile r = false ->
   forall z, ceval E M e (RVal z) -> IvalSpec.gamma v z) ->
  vsound E M (vreduce V e kind v).
Proof.
  intros E M V e kind v HV Hwf Hv. unfold vreduce.
  destruct (vfind V e) as [r|] eqn:Hf; [| exact HV].
  destruct (vr_volatile r) eqn:Hvol; [exact HV |].
  apply vsound_add; [exact HV |].
  pose proof (vsound_find _ _ _ _ _ HV Hf) as Hr.
  destruct Hr as [Hw Hval Hal Hdet Hran Hloc].
  constructor; simpl; auto.
  intros z Hz. eapply Hv; eauto.
Qed.

Lemma vfind_vreduce : forall V e kind v e',
  vfind (vreduce V e kind v) e' = None -> vfind V e' = None.
Proof.
  intros V e kind v e'. unfold vreduce.
  destruct (vfind V e) as [r|] eqn:Hf; auto.
  destruct (vr_volatile r); auto. unfold vadd; simpl.
  destruct (expr_eq_dec e' e); [discriminate | auto].
Qed.
