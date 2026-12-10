(** * EvaGapAdapterInvariants: Formal verification of remaining Track 1 adapter
    invariants for [verified_symbolic_locs.ml] and [verified_equality.ml]
    (Area 4b of EvaGap_core).

    1. Symbolic-locations adapter ([verified_symbolic_locs.ml]):
       - [Alarmset.none] soundness: returning [Alarmset.none] on a symbolic-location
         cache hit preserves concrete semantics and suppresses zero true alarms.
       - Escape-path completeness: [sl_remove_bases] on [free] and block/scope exit
         leaves zero dangling base dependencies across all stored symbolic bindings,
         preserving the [Alarmset.none] invariant after deallocation.
    2. Equality adapter ([verified_equality.ml]):
       - Full prefix-free canonical expression-key injectivity across ALL C expression
         constructs: integer/float32/float64 constants, variables, memory dereferences,
         [AddrOf], [StartOf], field/index offsets, unary ops, binary ops, and casts,
         including canonical tag separation (e.g. [_Bool] vs [unsigned char], [+0.0] vs
         [-0.0], [AddrOf] vs [StartOf] vs [Lval], [Field] vs [Index]).

    All theorems in this module are strictly axiom-free (Closed under the global context). *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Symbolic-Locations Adapter Invariants (verified_symbolic_locs.ml) *)
(** ========================================================================= *)

Fixpoint z_mem (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: tl => if Z.eqb x y then true else z_mem x tl
  end.

Lemma z_mem_iff : forall x l,
  z_mem x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y tl IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (Z.eqb_spec x y) as [-> | Hneq].
    + split; [intros _; left; reflexivity | intros _; reflexivity].
    + rewrite IH. split; [intros Hin; right; exact Hin | intros [Heq | Hin]; [congruence | exact Hin]].
Qed.

Definition z_disjoint_b (l1 l2 : list Z) : bool :=
  forallb (fun x => negb (z_mem x l2)) l1.

Lemma z_disjoint_b_spec : forall l1 l2,
  z_disjoint_b l1 l2 = true <-> (forall b, In b l1 -> ~ In b l2).
Proof.
  intros l1 l2. unfold z_disjoint_b. rewrite forallb_forall.
  split; intros H b Hb.
  - intro Hin2. specialize (H b Hb).
    apply negb_true_iff in H.
    apply z_mem_iff in Hin2. congruence.
  - apply negb_true_iff.
    destruct (z_mem b l2) eqn:Hm; [| reflexivity].
    apply z_mem_iff in Hm. exfalso. exact (H b Hb Hm).
Qed.

(** Symbolic key identifier (canonical expression hash/key) and stored binding
    in [verified_symbolic_locs.ml]. Every stored binding records:
    - [sle_key]: canonical key identifier
    - [sle_lo], [sle_hi]: abstract scalar interval enclosure
    - [sle_dep_bases]: bases read while evaluating [sle_key] (dependency zone)
    - [sle_val_bases]: pointer bases mentioned in the stored value *)
Record sl_binding : Type := mk_sl_binding {
  sle_key : Z;
  sle_lo : Z;
  sle_hi : Z;
  sle_dep_bases : list Z;
  sle_val_bases : list Z;
}.

Definition sl_state : Type := list sl_binding.

(** Concrete memory model parameterized by a set of live bases and an alarm-aware
    concrete evaluator [eval_key : Z -> option Z * bool], where [snd = true] means
    alarm-free evaluation ([Alarmset.none]) and [snd = false] means an alarm occurred. *)
Record sl_concrete_env : Type := mk_sl_concrete_env {
  sce_live_base : Z -> Prop;
  sce_eval : Z -> option Z * bool;
}.

(** Validity invariant of a single stored symbolic binding in concrete environment [env]:
    1. Every base in [sle_dep_bases] and [sle_val_bases] is currently live.
    2. Evaluating [sle_key] in [env] succeeds with [Alarmset.none] ([snd = true])
       and produces a value [v] satisfying [sle_lo <= v <= sle_hi]. *)
Definition sl_binding_sound (env : sl_concrete_env) (b : sl_binding) : Prop :=
  (forall base, In base (sle_dep_bases b) -> sce_live_base env base) /\
  (forall base, In base (sle_val_bases b) -> sce_live_base env base) /\
  exists v, sce_eval env (sle_key b) = (Some v, true) /\ sle_lo b <= v <= sle_hi b.

Definition sl_state_sound (env : sl_concrete_env) (st : sl_state) : Prop :=
  forall b, In b st -> sl_binding_sound env b.

(** Extraction query matching [verified_symbolic_locs.ml]:
    - Hit: returns [(Some (lo, hi), true)] where [true] denotes [Alarmset.none].
    - Miss: returns [(None, false)] where [false] denotes [top, Alarmset.all]. *)
Fixpoint sl_extract_with_alarms (st : sl_state) (key : Z) : option (Z * Z) * bool :=
  match st with
  | [] => (None, false)
  | b :: tl =>
      if Z.eqb (sle_key b) key then (Some (sle_lo b, sle_hi b), true)
      else sl_extract_with_alarms tl key
  end.

Theorem sl_alarmset_none_sound : forall env st key lo hi,
  sl_state_sound env st ->
  sl_extract_with_alarms st key = (Some (lo, hi), true) ->
  exists v, sce_eval env key = (Some v, true) /\ lo <= v <= hi.
Proof.
  intros env st key lo hi Hsound Hext.
  induction st as [| b tl IH]; simpl in *.
  - discriminate.
  - destruct (Z.eqb_spec (sle_key b) key) as [Heq | Hneq].
    + inversion Hext; subst; clear Hext.
      destruct (Hsound b (or_introl eq_refl)) as [_ [_ [v [Heval Hrng]]]].
      exists v; split; assumption.
    + apply IH; [intros b' Hb'; apply Hsound; right; exact Hb' | exact Hext].
Qed.

Theorem sl_extract_miss_emits_all_alarms : forall st key,
  (forall b, In b st -> sle_key b <> key) ->
  sl_extract_with_alarms st key = (None, false).
Proof.
  intros st key Hmiss. induction st as [| b tl IH]; simpl.
  - reflexivity.
  - destruct (Z.eqb_spec (sle_key b) key) as [Heq | Hneq].
    + exfalso. exact (Hmiss b (or_introl eq_refl) Heq).
    + apply IH. intros b' Hb'. apply Hmiss. right; exact Hb'.
Qed.

(** Escape-path removal matching [sl_remove_bases] on [free] and [leave_scope].
    Drops every binding mentioning any dead base in EITHER [sle_dep_bases] OR
    [sle_val_bases]. *)
Definition sl_binding_keep (dead_bases : list Z) (b : sl_binding) : bool :=
  z_disjoint_b (sle_dep_bases b) dead_bases &&
  z_disjoint_b (sle_val_bases b) dead_bases.

Definition sl_remove_bases (dead_bases : list Z) (st : sl_state) : sl_state :=
  filter (sl_binding_keep dead_bases) st.

Definition sl_free_dispatch (free_bases_opt : option (list Z)) (st : sl_state) : sl_state :=
  match free_bases_opt with
  | None => []
  | Some dead => sl_remove_bases dead st
  end.

Definition sl_leave_scope (scope_vars : list Z) (st : sl_state) : sl_state :=
  sl_remove_bases scope_vars st.

Theorem sl_remove_bases_zero_dangling : forall dead st b base,
  In b (sl_remove_bases dead st) ->
  In base dead ->
  ~ In base (sle_dep_bases b) /\ ~ In base (sle_val_bases b).
Proof.
  intros dead st b base Hin Hdead.
  unfold sl_remove_bases in Hin. apply filter_In in Hin.
  destruct Hin as [_ Hkeep]. unfold sl_binding_keep in Hkeep.
  apply andb_true_iff in Hkeep. destruct Hkeep as [Hdep Hval].
  rewrite z_disjoint_b_spec in Hdep.
  rewrite z_disjoint_b_spec in Hval.
  split; intro Hcontra; [exact (Hdep base Hcontra Hdead) | exact (Hval base Hcontra Hdead)].
Qed.

Theorem sl_remove_bases_preserves_unrelated : forall dead st b,
  In b st ->
  (forall base, In base (sle_dep_bases b) -> ~ In base dead) ->
  (forall base, In base (sle_val_bases b) -> ~ In base dead) ->
  In b (sl_remove_bases dead st).
Proof.
  intros dead st b Hin Hdep Hval.
  unfold sl_remove_bases. apply filter_In. split; [exact Hin |].
  unfold sl_binding_keep. apply andb_true_iff.
  split; apply z_disjoint_b_spec; assumption.
Qed.

Theorem sl_free_top_clears_all : forall st,
  sl_free_dispatch None st = [].
Proof.
  intro st; reflexivity.
Qed.

(** Deallocation / scope-exit soundness preservation:
    If [env'] is obtained from [env] by deallocating [dead] (preserving liveness
    of all bases outside [dead] and preserving evaluation of every key whose
    dependencies are disjoint from [dead]), then [sl_remove_bases dead st]
    preserves [sl_state_sound] -- hence [Alarmset.none] remains sound after
    [free] and [leave_scope]. *)
Theorem sl_remove_bases_preserves_soundness : forall env env' dead st,
  sl_state_sound env st ->
  (forall base, sce_live_base env base -> ~ In base dead -> sce_live_base env' base) ->
  (forall b, In b st ->
     (forall base, In base (sle_dep_bases b) -> ~ In base dead) ->
     sce_eval env' (sle_key b) = sce_eval env (sle_key b)) ->
  sl_state_sound env' (sl_remove_bases dead st).
Proof.
  intros env env' dead st Hsound Hlive Heval b Hin.
  unfold sl_remove_bases in Hin. apply filter_In in Hin.
  destruct Hin as [Hin_st Hkeep].
  unfold sl_binding_keep in Hkeep. apply andb_true_iff in Hkeep.
  destruct Hkeep as [Hdep Hval].
  rewrite z_disjoint_b_spec in Hdep.
  rewrite z_disjoint_b_spec in Hval.
  destruct (Hsound b Hin_st) as [Hbdep [Hbval [v [Hev Hrng]]]].
  repeat split.
  - intros base Hbase. apply Hlive; [apply Hbdep; exact Hbase | apply Hdep; exact Hbase].
  - intros base Hbase. apply Hlive; [apply Hbval; exact Hbase | apply Hval; exact Hbase].
  - exists v. rewrite (Heval b Hin_st Hdep). split; assumption.
Qed.

(** ========================================================================= *)
(** Part 2: Equality Adapter Expression-Key Injectivity (verified_equality.ml)*)
(** ========================================================================= *)

Inductive eqk_ty : Type :=
| EKTyInt : Z -> bool -> eqk_ty
| EKTyFloat32 : eqk_ty
| EKTyFloat64 : eqk_ty
| EKTyPtr : eqk_ty.

Inductive eqk_unop : Type :=
| EKUNeg : eqk_unop
| EKUBNot : eqk_unop
| EKULNot : eqk_unop.

Inductive eqk_binop : Type :=
| EKBPlusA : eqk_binop
| EKBMinusA : eqk_binop
| EKBMult : eqk_binop
| EKBDiv : eqk_binop
| EKBMod : eqk_binop
| EKBBAnd : eqk_binop
| EKBBOx : eqk_binop
| EKBBOr : eqk_binop
| EKBLt : eqk_binop
| EKBLe : eqk_binop
| EKBGt : eqk_binop
| EKBGe : eqk_binop
| EKBEq : eqk_binop
| EKBNe : eqk_binop
| EKBPlusPI : eqk_binop
| EKBMinusPI : eqk_binop.

Inductive eqk_offset : Type :=
| EKOffNo : eqk_offset
| EKOffField : Z -> eqk_offset -> eqk_offset
| EKOffIndex : eqk_expr -> Z -> eqk_offset -> eqk_offset

with eqk_lval : Type :=
| EKLVar : Z -> eqk_offset -> eqk_ty -> eqk_lval
| EKLMem : eqk_expr -> eqk_offset -> eqk_ty -> eqk_lval

with eqk_expr : Type :=
| EKConstInt : Z -> Z -> bool -> eqk_expr
| EKConstF32 : Z -> eqk_expr
| EKConstF64 : Z -> eqk_expr
| EKLval : eqk_lval -> eqk_expr
| EKAddrOf : eqk_lval -> eqk_expr
| EKStartOf : eqk_lval -> eqk_expr
| EKUnop : eqk_unop -> eqk_expr -> eqk_ty -> eqk_expr
| EKBinop : eqk_binop -> eqk_expr -> eqk_expr -> eqk_ty -> eqk_expr
| EKCast : eqk_ty -> eqk_expr -> eqk_expr.

Scheme eqk_expr_mut_ind := Induction for eqk_expr Sort Prop
  with eqk_lval_mut_ind := Induction for eqk_lval Sort Prop
  with eqk_offset_mut_ind := Induction for eqk_offset Sort Prop.

Combined Scheme eqk_combined_ind
  from eqk_expr_mut_ind, eqk_lval_mut_ind, eqk_offset_mut_ind.

(** Prefix-free continuation encoders (distinct leading tags per syntactic class). *)
Definition encode_bool_z (b : bool) : Z := if b then 1 else 0.

Lemma encode_bool_z_inj : forall b1 b2,
  encode_bool_z b1 = encode_bool_z b2 -> b1 = b2.
Proof.
  intros [] [] H; simpl in H; try reflexivity; discriminate.
Qed.

Definition encode_eqk_ty_k (ty : eqk_ty) (k : list Z) : list Z :=
  match ty with
  | EKTyInt w s => 30 :: w :: encode_bool_z s :: k
  | EKTyFloat32 => 31 :: k
  | EKTyFloat64 => 32 :: k
  | EKTyPtr => 33 :: k
  end.

Lemma encode_eqk_ty_k_inj : forall t1 t2 k1 k2,
  encode_eqk_ty_k t1 k1 = encode_eqk_ty_k t2 k2 ->
  t1 = t2 /\ k1 = k2.
Proof.
  intros [w1 s1 | | | ] [w2 s2 | | | ] k1 k2 H; simpl in H;
    try discriminate; inversion H; subst.
  - apply encode_bool_z_inj in H2; subst. split; reflexivity.
  - split; reflexivity.
  - split; reflexivity.
  - split; reflexivity.
Qed.

Definition encode_eqk_unop (op : eqk_unop) : Z :=
  match op with
  | EKUNeg => 40
  | EKUBNot => 41
  | EKULNot => 42
  end.

Lemma encode_eqk_unop_inj : forall o1 o2,
  encode_eqk_unop o1 = encode_eqk_unop o2 -> o1 = o2.
Proof.
  intros [] [] H; simpl in H; try reflexivity; discriminate.
Qed.

Definition encode_eqk_binop (op : eqk_binop) : Z :=
  match op with
  | EKBPlusA => 50
  | EKBMinusA => 51
  | EKBMult => 52
  | EKBDiv => 53
  | EKBMod => 54
  | EKBBAnd => 55
  | EKBBOx => 56
  | EKBBOr => 57
  | EKBLt => 58
  | EKBLe => 59
  | EKBGt => 60
  | EKBGe => 61
  | EKBEq => 62
  | EKBNe => 63
  | EKBPlusPI => 64
  | EKBMinusPI => 65
  end.

Lemma encode_eqk_binop_inj : forall o1 o2,
  encode_eqk_binop o1 = encode_eqk_binop o2 -> o1 = o2.
Proof.
  intros [] [] H; simpl in H; try reflexivity; discriminate.
Qed.

Fixpoint encode_eqk_expr_k (e : eqk_expr) (k : list Z) : list Z :=
  match e with
  | EKConstInt v w s => 0 :: v :: w :: encode_bool_z s :: k
  | EKConstF32 bits => 1 :: bits :: k
  | EKConstF64 bits => 2 :: bits :: k
  | EKLval lv => 3 :: encode_eqk_lval_k lv k
  | EKAddrOf lv => 4 :: encode_eqk_lval_k lv k
  | EKStartOf lv => 5 :: encode_eqk_lval_k lv k
  | EKUnop op sub ty =>
      6 :: encode_eqk_unop op :: encode_eqk_expr_k sub (encode_eqk_ty_k ty k)
  | EKBinop op e1 e2 ty =>
      7 :: encode_eqk_binop op ::
      encode_eqk_expr_k e1 (encode_eqk_expr_k e2 (encode_eqk_ty_k ty k))
  | EKCast dst sub =>
      8 :: encode_eqk_ty_k dst (encode_eqk_expr_k sub k)
  end

with encode_eqk_lval_k (lv : eqk_lval) (k : list Z) : list Z :=
  match lv with
  | EKLVar base off ty =>
      10 :: base :: encode_eqk_offset_k off (encode_eqk_ty_k ty k)
  | EKLMem addr off ty =>
      11 :: encode_eqk_expr_k addr (encode_eqk_offset_k off (encode_eqk_ty_k ty k))
  end

with encode_eqk_offset_k (off : eqk_offset) (k : list Z) : list Z :=
  match off with
  | EKOffNo => 20 :: k
  | EKOffField bit_off rest => 21 :: bit_off :: encode_eqk_offset_k rest k
  | EKOffIndex idx elem_bits rest =>
      22 :: elem_bits :: encode_eqk_expr_k idx (encode_eqk_offset_k rest k)
  end.

Definition encode_eqk_expr (e : eqk_expr) : list Z := encode_eqk_expr_k e [].
Definition encode_eqk_lval (lv : eqk_lval) : list Z := encode_eqk_lval_k lv [].
Definition encode_eqk_offset (off : eqk_offset) : list Z := encode_eqk_offset_k off [].

Lemma encode_eqk_prefix_free :
  (forall e1 e2 k1 k2,
     encode_eqk_expr_k e1 k1 = encode_eqk_expr_k e2 k2 -> e1 = e2 /\ k1 = k2) /\
  (forall lv1 lv2 k1 k2,
     encode_eqk_lval_k lv1 k1 = encode_eqk_lval_k lv2 k2 -> lv1 = lv2 /\ k1 = k2) /\
  (forall off1 off2 k1 k2,
     encode_eqk_offset_k off1 k1 = encode_eqk_offset_k off2 k2 -> off1 = off2 /\ k1 = k2).
Proof.
  apply eqk_combined_ind.
  - (* EKConstInt *)
    intros v1 w1 s1 e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H; subst. apply encode_bool_z_inj in H3; subst. split; reflexivity.
  - (* EKConstF32 *)
    intros b1 e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H; subst. split; reflexivity.
  - (* EKConstF64 *)
    intros b1 e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H; subst. split; reflexivity.
  - (* EKLval *)
    intros lv1 IH e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [H1].
    destruct (IH e k1 k2 H1) as [-> ->]. split; reflexivity.
  - (* EKAddrOf *)
    intros lv1 IH e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [H1].
    destruct (IH e k1 k2 H1) as [-> ->]. split; reflexivity.
  - (* EKStartOf *)
    intros lv1 IH e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [H1].
    destruct (IH e k1 k2 H1) as [-> ->]. split; reflexivity.
  - (* EKUnop *)
    intros op1 sub1 IH ty1 e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [[Hop Hsub]].
    apply encode_eqk_unop_inj in Hop; subst.
    destruct (IH e2 _ _ Hsub) as [-> Hty].
    destruct (encode_eqk_ty_k_inj _ _ _ _ Hty) as [-> ->].
    split; reflexivity.
  - (* EKBinop *)
    intros op1 a1 IHa b1 IHb ty1 e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [[Hop Hsub]].
    apply encode_eqk_binop_inj in Hop; subst.
    destruct (IHa e2_1 _ _ Hsub) as [-> Hb].
    destruct (IHb e2_2 _ _ Hb) as [-> Hty].
    destruct (encode_eqk_ty_k_inj _ _ _ _ Hty) as [-> ->].
    split; reflexivity.
  - (* EKCast *)
    intros dst1 sub1 IH e2 k1 k2 H.
    destruct e2; simpl in H; try discriminate.
    inversion H as [H1].
    destruct (encode_eqk_ty_k_inj _ _ _ _ H1) as [-> Hsub].
    destruct (IH e2 _ _ Hsub) as [-> ->].
    split; reflexivity.
  - (* EKLVar *)
    intros b1 off1 IH ty1 lv2 k1 k2 H.
    destruct lv2; simpl in H; try discriminate.
    inversion H as [[Hb Hoff]]. subst.
    destruct (IH e _ _ Hoff) as [-> Hty].
    destruct (encode_eqk_ty_k_inj _ _ _ _ Hty) as [-> ->].
    split; reflexivity.
  - (* EKLMem *)
    intros addr1 IHa off1 IHo ty1 lv2 k1 k2 H.
    destruct lv2; simpl in H; try discriminate.
    inversion H as [H1].
    destruct (IHa e _ _ H1) as [-> Hoff].
    destruct (IHo e0 _ _ Hoff) as [-> Hty].
    destruct (encode_eqk_ty_k_inj _ _ _ _ Hty) as [-> ->].
    split; reflexivity.
  - (* EKOffNo *)
    intros off2 k1 k2 H.
    destruct off2; simpl in H; try discriminate.
    inversion H; subst. split; reflexivity.
  - (* EKOffField *)
    intros bo1 rest1 IH off2 k1 k2 H.
    destruct off2; simpl in H; try discriminate.
    inversion H as [[Hbo Hr]]. subst.
    destruct (IH off2 _ _ Hr) as [-> ->].
    split; reflexivity.
  - (* EKOffIndex *)
    intros idx1 IHi eb1 rest1 IHr off2 k1 k2 H.
    destruct off2; simpl in H; try discriminate.
    inversion H as [[Heb Hi]]. subst.
    destruct (IHi e _ _ Hi) as [-> Hr].
    destruct (IHr off2 _ _ Hr) as [-> ->].
    split; reflexivity.
Qed.

(** Full expression-key injectivity across ALL C expression categories. *)
Theorem encode_eqk_expr_injective : forall e1 e2,
  encode_eqk_expr e1 = encode_eqk_expr e2 -> e1 = e2.
Proof.
  intros e1 e2 H.
  destruct (proj1 encode_eqk_prefix_free e1 e2 [] [] H) as [Heq _].
  exact Heq.
Qed.

Theorem encode_eqk_lval_injective : forall lv1 lv2,
  encode_eqk_lval lv1 = encode_eqk_lval lv2 -> lv1 = lv2.
Proof.
  intros lv1 lv2 H.
  destruct (proj1 (proj2 encode_eqk_prefix_free) lv1 lv2 [] [] H) as [Heq _].
  exact Heq.
Qed.

Theorem encode_eqk_offset_injective : forall off1 off2,
  encode_eqk_offset off1 = encode_eqk_offset off2 -> off1 = off2.
Proof.
  intros off1 off2 H.
  destruct (proj2 (proj2 encode_eqk_prefix_free) off1 off2 [] [] H) as [Heq _].
  exact Heq.
Qed.

(** Decidable canonical key equality on flat encoded keys. *)
Fixpoint zlist_eqb (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Lemma zlist_eqb_spec : forall l1 l2,
  zlist_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| x xs IH]; intros [| y ys]; simpl;
    try (split; [discriminate | discriminate]).
  - split; reflexivity.
  - rewrite andb_true_iff, Z.eqb_eq, IH.
    split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Definition eqk_expr_key_eqb (e1 e2 : eqk_expr) : bool :=
  zlist_eqb (encode_eqk_expr e1) (encode_eqk_expr e2).

Theorem eqk_expr_key_eqb_spec : forall e1 e2,
  eqk_expr_key_eqb e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2. unfold eqk_expr_key_eqb. rewrite zlist_eqb_spec.
  split; [apply encode_eqk_expr_injective | intros ->; reflexivity].
Qed.

(** Concrete canonical tag-separation corollaries. *)
Theorem encode_eqk_signed_zero_f64_distinct :
  encode_eqk_expr (EKConstF64 0) <> encode_eqk_expr (EKConstF64 9223372036854775808).
Proof.
  intro H. apply encode_eqk_expr_injective in H. discriminate.
Qed.

Theorem encode_eqk_signed_zero_f32_distinct :
  encode_eqk_expr (EKConstF32 0) <> encode_eqk_expr (EKConstF32 2147483648).
Proof.
  intro H. apply encode_eqk_expr_injective in H. discriminate.
Qed.

Theorem encode_eqk_cast_bool_vs_uchar_distinct : forall e,
  encode_eqk_expr (EKCast (EKTyInt 1 false) e) <>
  encode_eqk_expr (EKCast (EKTyInt 8 false) e).
Proof.
  intros e H. apply encode_eqk_expr_injective in H. discriminate.
Qed.

Theorem encode_eqk_addrof_startof_lval_distinct : forall lv,
  encode_eqk_expr (EKAddrOf lv) <> encode_eqk_expr (EKLval lv) /\
  encode_eqk_expr (EKStartOf lv) <> encode_eqk_expr (EKLval lv) /\
  encode_eqk_expr (EKAddrOf lv) <> encode_eqk_expr (EKStartOf lv).
Proof.
  intro lv. repeat split; intro H; apply encode_eqk_expr_injective in H; discriminate.
Qed.

Theorem encode_eqk_unop_distinct : forall op1 op2 e ty,
  op1 <> op2 ->
  encode_eqk_expr (EKUnop op1 e ty) <> encode_eqk_expr (EKUnop op2 e ty).
Proof.
  intros op1 op2 e ty Hneq H.
  apply encode_eqk_expr_injective in H. inversion H. contradiction.
Qed.

Theorem encode_eqk_binop_distinct : forall op1 op2 e1 e2 ty,
  op1 <> op2 ->
  encode_eqk_expr (EKBinop op1 e1 e2 ty) <> encode_eqk_expr (EKBinop op2 e1 e2 ty).
Proof.
  intros op1 op2 e1 e2 ty Hneq H.
  apply encode_eqk_expr_injective in H. inversion H. contradiction.
Qed.
