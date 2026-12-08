(** * EacslTyping: verified E-ACSL interval inference and number typing

    Mirrors [analyses/interval.ml] and [analyses/typing.ml] of Frama-C
    35.0~~dev E-ACSL:
    - [interval_of_term] infers a sound interval of the mathematical value of
      every integer term (arithmetic, shifts, bitwise, conditionals, [\let]);
    - [type_of_term] selects the C machine integer ([int], [long]) in which
      every subterm of a term is overflow-free, or [Gmpz] otherwise;
    - [machine_eval] executes a term in a fixed two's-complement width; the
      main theorem [type_of_term_no_overflow] states that the selected machine
      type computes the exact mathematical value.

    The module also models the operand-typing step of two code generators that
    combine an already-typed subterm with a freshly typed context:
    - [loops.ml:326-346] (bounded quantifier guard [x <= t2']);
    - [memory_translate.ml:219-267] (range size [esz * (n2 - n1 + 1)]),
    and the typing of [(real)] casts that reaches the integral-only branch of
    [translate_terms.ml:556-559]. *)

From Stdlib Require Import ZArith Bool List Lia.
From EacslVerified Require Import EacslTypes.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Section 1: Intervals                                                      *)
(** ------------------------------------------------------------------------- *)

Record itv : Type := mk_itv { ilo : Z; ihi : Z }.

Definition in_itv (i : itv) (v : Z) : Prop := ilo i <= v <= ihi i.

Definition in_itvb (i : itv) (v : Z) : bool := (ilo i <=? v) && (v <=? ihi i).

Lemma in_itvb_spec : forall i v, in_itvb i v = true <-> in_itv i v.
Proof.
  intros i v; unfold in_itvb, in_itv; rewrite andb_true_iff, !Z.leb_le; tauto.
Qed.

Definition itv_join (a b : itv) : itv :=
  mk_itv (Z.min (ilo a) (ilo b)) (Z.max (ihi a) (ihi b)).

Definition itv_of_cint (bits : Z) (signed : bool) : itv :=
  mk_itv (cint_min bits signed) (cint_max bits signed).

Definition itv_subset (a b : itv) : bool := (ilo b <=? ilo a) && (ihi a <=? ihi b).

Definition fits (i : itv) (bits : Z) (signed : bool) : bool :=
  itv_subset i (itv_of_cint bits signed).

Lemma fits_in_cint : forall i bits signed v,
  fits i bits signed = true -> in_itv i v -> in_cint bits signed v = true.
Proof.
  intros i bits signed v Hf Hv. unfold fits, itv_subset, itv_of_cint in Hf; simpl in Hf.
  apply andb_prop in Hf as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
  unfold in_itv in Hv; unfold in_cint. apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

(** Interval arithmetic. *)
Definition itv_add (a b : itv) : itv := mk_itv (ilo a + ilo b) (ihi a + ihi b).
Definition itv_sub (a b : itv) : itv := mk_itv (ilo a - ihi b) (ihi a - ilo b).
Definition itv_neg (a : itv) : itv := mk_itv (- ihi a) (- ilo a).

Definition min4 (a b c d : Z) : Z := Z.min (Z.min a b) (Z.min c d).
Definition max4 (a b c d : Z) : Z := Z.max (Z.max a b) (Z.max c d).

Definition itv_mul (a b : itv) : itv :=
  mk_itv (min4 (ilo a * ilo b) (ilo a * ihi b) (ihi a * ilo b) (ihi a * ihi b))
         (max4 (ilo a * ilo b) (ilo a * ihi b) (ihi a * ilo b) (ihi a * ihi b)).

Definition maxabs (a : itv) : Z := Z.max (Z.abs (ilo a)) (Z.abs (ihi a)).

(** Truncated division and remainder never exceed the dividend in absolute
    value. *)
Definition itv_quot (a : itv) : itv := mk_itv (- maxabs a) (maxabs a).

Definition itv_shl (a b : itv) : itv :=
  mk_itv (Z.min (ilo a * 2 ^ ilo b) (ilo a * 2 ^ ihi b))
         (Z.max (ihi a * 2 ^ ilo b) (ihi a * 2 ^ ihi b)).

Definition itv_shr (a : itv) : itv := mk_itv (Z.min (ilo a) 0) (Z.max (ihi a) 0).

Definition itv_land_nonneg (a b : itv) : itv := mk_itv 0 (Z.min (ihi a) (ihi b)).

(** Typing environment: intervals of the C variables (their declared types)
    and of the objects reachable through each pointer variable. *)
Record tenv : Type := mk_tenv {
  te_var : nat -> itv;
  te_deref : nat -> itv
}.

Definition opt_itv2 (f : itv -> itv -> option itv) (a b : option itv) : option itv :=
  match a, b with Some x, Some y => f x y | _, _ => None end.

Fixpoint interval_of_term (te : tenv) (benv : list itv) (t : term) : option itv :=
  match t with
  | TInt z => Some (mk_itv z z)
  | TVar x => Some (te_var te x)
  | TBound i => nth_error benv i
  | TNeg t1 => option_map itv_neg (interval_of_term te benv t1)
  | TBin op t1 t2 =>
      let a := interval_of_term te benv t1 in
      let b := interval_of_term te benv t2 in
      match op with
      | OAdd => opt_itv2 (fun x y => Some (itv_add x y)) a b
      | OSub => opt_itv2 (fun x y => Some (itv_sub x y)) a b
      | OMul => opt_itv2 (fun x y => Some (itv_mul x y)) a b
      | ODiv | OMod => opt_itv2 (fun x _ => Some (itv_quot x)) a b
      | OShl => opt_itv2 (fun x y => if 0 <=? ilo y then Some (itv_shl x y) else None) a b
      | OShr => opt_itv2 (fun x _ => Some (itv_shr x)) a b
      | OAnd => opt_itv2 (fun x y =>
                  if (0 <=? ilo x) && (0 <=? ilo y) then Some (itv_land_nonneg x y) else None) a b
      | OOr | OXor => None
      end
  | TDeref x _ => Some (te_deref te x)
  | TIf _ t1 t2 =>
      opt_itv2 (fun x y => Some (itv_join x y))
               (interval_of_term te benv t1) (interval_of_term te benv t2)
  | TLet t1 t2 =>
      match interval_of_term te benv t1 with
      | Some i => interval_of_term te (i :: benv) t2
      | None => None
      end
  end.

(** ------------------------------------------------------------------------- *)
(** Section 2: Soundness of the interval arithmetic                           *)
(** ------------------------------------------------------------------------- *)

Lemma mul_bounds_left : forall a b x y,
  a <= x <= b -> Z.min (a * y) (b * y) <= x * y <= Z.max (a * y) (b * y).
Proof.
  intros a b x y Hx.
  destruct (Z_le_gt_dec 0 y) as [Hy|Hy].
  - assert (a * y <= x * y) by nia. assert (x * y <= b * y) by nia.
    split; [eapply Z.le_trans; [apply Z.le_min_l | assumption]
           | eapply Z.le_trans; [eassumption | apply Z.le_max_r]].
  - assert (b * y <= x * y) by nia. assert (x * y <= a * y) by nia.
    split; [eapply Z.le_trans; [apply Z.le_min_r | assumption]
           | eapply Z.le_trans; [eassumption | apply Z.le_max_l]].
Qed.

Lemma itv_mul_sound : forall a b x y, in_itv a x -> in_itv b y -> in_itv (itv_mul a b) (x * y).
Proof.
  intros a b x y Hx Hy. unfold in_itv in *; unfold itv_mul, min4, max4; simpl.
  destruct (mul_bounds_left (ilo a) (ihi a) x y Hx) as [H1 H2].
  assert (Hl : forall c, Z.min (c * ilo b) (c * ihi b) <= c * y <= Z.max (c * ilo b) (c * ihi b)).
  { intros c. rewrite !(Z.mul_comm c). apply mul_bounds_left; exact Hy. }
  destruct (Hl (ilo a)) as [Ha1 Ha2]. destruct (Hl (ihi a)) as [Hb1 Hb2].
  split.
  - eapply Z.le_trans; [|exact H1]. apply Z.min_glb.
    + eapply Z.le_trans; [apply Z.le_min_l | exact Ha1].
    + eapply Z.le_trans; [apply Z.le_min_r | exact Hb1].
  - eapply Z.le_trans; [exact H2|]. apply Z.max_lub.
    + eapply Z.le_trans; [exact Ha2 | apply Z.le_max_l].
    + eapply Z.le_trans; [exact Hb2 | apply Z.le_max_r].
Qed.

Lemma itv_add_sound : forall a b x y, in_itv a x -> in_itv b y -> in_itv (itv_add a b) (x + y).
Proof. unfold in_itv, itv_add; simpl; intros; lia. Qed.

Lemma itv_sub_sound : forall a b x y, in_itv a x -> in_itv b y -> in_itv (itv_sub a b) (x - y).
Proof. unfold in_itv, itv_sub; simpl; intros; lia. Qed.

Lemma itv_neg_sound : forall a x, in_itv a x -> in_itv (itv_neg a) (- x).
Proof. unfold in_itv, itv_neg; simpl; intros; lia. Qed.

Lemma itv_join_sound_l : forall a b x, in_itv a x -> in_itv (itv_join a b) x.
Proof. unfold in_itv, itv_join; simpl; intros; lia. Qed.

Lemma itv_join_sound_r : forall a b x, in_itv b x -> in_itv (itv_join a b) x.
Proof. unfold in_itv, itv_join; simpl; intros; lia. Qed.

Lemma abs_le_maxabs : forall a x, in_itv a x -> Z.abs x <= maxabs a.
Proof. unfold in_itv, maxabs; intros; lia. Qed.

Lemma itv_quot_sound : forall a x y, in_itv a x -> y <> 0 -> in_itv (itv_quot a) (Z.quot x y).
Proof.
  intros a x y Hx Hy. pose proof (abs_le_maxabs a x Hx) as Hm.
  assert (Habs : Z.abs (Z.quot x y) <= Z.abs x).
  { rewrite <- Z.quot_abs by exact Hy.
    rewrite Z.quot_div_nonneg by lia.
    apply Z.div_le_upper_bound; [lia|].
    pose proof (Z.abs_nonneg x). assert (1 <= Z.abs y) by lia. nia. }
  unfold in_itv, itv_quot; simpl; lia.
Qed.

Lemma itv_rem_sound : forall a x y, in_itv a x -> y <> 0 -> in_itv (itv_quot a) (Z.rem x y).
Proof.
  intros a x y Hx Hy. pose proof (abs_le_maxabs a x Hx) as Hm.
  assert (Habs : Z.abs (Z.rem x y) <= Z.abs x).
  { rewrite <- Z.rem_abs by exact Hy. apply Z.rem_le; lia. }
  unfold in_itv, itv_quot; simpl; lia.
Qed.

Lemma pow2_mono : forall c n, 0 <= c <= n -> 2 ^ c <= 2 ^ n.
Proof. intros c n H; apply Z.pow_le_mono_r; lia. Qed.

Lemma itv_shl_sound : forall a b x n,
  in_itv a x -> in_itv b n -> 0 <= ilo b -> in_itv (itv_shl a b) (Z.shiftl x n).
Proof.
  intros a b x n Hx Hn Hc. unfold in_itv in *.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hp1 : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hc1 : 2 ^ ilo b <= 2 ^ n) by (apply pow2_mono; lia).
  assert (Hc2 : 2 ^ n <= 2 ^ ihi b) by (apply pow2_mono; lia).
  assert (Hp0 : 0 < 2 ^ ilo b) by (apply Z.pow_pos_nonneg; lia).
  unfold itv_shl; simpl. split.
  - assert (Hlo : ilo a * 2 ^ n <= x * 2 ^ n) by nia.
    destruct (Z_le_gt_dec 0 (ilo a)).
    + assert (ilo a * 2 ^ ilo b <= ilo a * 2 ^ n) by nia. lia.
    + assert (ilo a * 2 ^ ihi b <= ilo a * 2 ^ n) by nia. lia.
  - assert (Hhi : x * 2 ^ n <= ihi a * 2 ^ n) by nia.
    destruct (Z_le_gt_dec 0 (ihi a)).
    + assert (ihi a * 2 ^ n <= ihi a * 2 ^ ihi b) by nia. lia.
    + assert (ihi a * 2 ^ n <= ihi a * 2 ^ ilo b) by nia. lia.
Qed.

Lemma itv_shr_sound : forall a x n, in_itv a x -> 0 <= n -> in_itv (itv_shr a) (Z.shiftr x n).
Proof.
  intros a x n Hx Hn. unfold in_itv in *; unfold itv_shr; simpl.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z_le_gt_dec 0 x).
  - assert (0 <= x / 2 ^ n) by (apply Z.div_pos; lia).
    assert (x / 2 ^ n <= x) by (apply Z.div_le_upper_bound; nia). lia.
  - assert (x / 2 ^ n < 0) by (apply Z.div_lt_upper_bound; nia).
    assert (x <= x / 2 ^ n).
    { apply Z.div_le_lower_bound; [lia|]. nia. }
    lia.
Qed.

Lemma land_le_left : forall x y, 0 <= x -> 0 <= y -> Z.land x y <= x.
Proof.
  intros x y Hx Hy.
  replace (Z.land x y) with (Z.of_N (N.land (Z.to_N x) (Z.to_N y))).
  - rewrite <- (Z2N.id x Hx) at 2. apply N2Z.inj_le. apply N.land_le_l.
  - rewrite N2Z.inj_land, !Z2N.id by assumption. reflexivity.
Qed.

Lemma itv_land_sound : forall a b x y,
  in_itv a x -> in_itv b y -> 0 <= ilo a -> 0 <= ilo b ->
  in_itv (itv_land_nonneg a b) (Z.land x y).
Proof.
  intros a b x y Hx Hy Ha Hb. unfold in_itv in *; unfold itv_land_nonneg; simpl.
  assert (0 <= Z.land x y) by (apply Z.land_nonneg; lia).
  assert (Z.land x y <= x) by (apply land_le_left; lia).
  assert (Z.land x y <= y).
  { rewrite Z.land_comm. apply land_le_left; lia. }
  lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 3: interval_of_term_sound                                         *)
(** ------------------------------------------------------------------------- *)

(** A state agrees with a typing environment. *)
Definition state_typed (te : tenv) (s : state) : Prop :=
  (forall x, in_itv (te_var te x) (st_var s x)) /\
  (forall x esz, sem_valid_read (st_mem s) (st_ptr s x) esz = true -> 0 < esz ->
     in_itv (te_deref te x) (st_load s (st_ptr s x) esz)).

Definition env_typed (benv : list itv) (env : list Z) : Prop := Forall2 in_itv benv env.

Lemma env_typed_nth : forall benv env i b v,
  env_typed benv env -> nth_error benv i = Some b -> nth_error env i = Some v -> in_itv b v.
Proof.
  intros benv env i b v H; revert i; induction H as [|b' v' benv' env' Hbv Hrest IH]; intros i Hb Hv.
  - destruct i; discriminate.
  - destruct i as [|i]; simpl in Hb, Hv.
    + inversion Hb; inversion Hv; subst; exact Hbv.
    + exact (IH i Hb Hv).
Qed.

Lemma env_typed_nth_some : forall benv env i b,
  env_typed benv env -> nth_error benv i = Some b -> exists v, nth_error env i = Some v.
Proof.
  intros benv env i b H; revert i; induction H as [|b' v' benv' env' Hbv Hrest IH]; intros i Hb.
  - destruct i; discriminate.
  - destruct i as [|i]; simpl in *; [eauto | exact (IH i Hb)].
Qed.

Theorem interval_of_term_sound : forall te s t benv env i v,
  state_typed te s -> env_typed benv env ->
  interval_of_term te benv t = Some i -> eval_term s env t = Some v -> in_itv i v.
Proof.
  intros te s t. induction t as [z|x|k|t1 IH1|op t1 IH1 t2 IH2|x esz|c t1 IH1 t2 IH2|t1 IH1 t2 IH2];
    intros benv env i v Hs He Hi Hv; simpl in Hi, Hv.
  - inversion Hi; inversion Hv; subst. unfold in_itv; simpl; lia.
  - inversion Hi; inversion Hv; subst. apply (proj1 Hs).
  - eapply env_typed_nth; eauto.
  - destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; [|discriminate].
    destruct (eval_term s env t1) as [v1|] eqn:Hv1; [|discriminate].
    simpl in Hi, Hv; inversion Hi; inversion Hv; subst.
    apply itv_neg_sound; eapply IH1; eauto.
  - destruct (eval_term s env t1) as [a|] eqn:Ha; [|discriminate]. simpl in Hv.
    destruct (eval_term s env t2) as [b|] eqn:Hb; [|discriminate]. simpl in Hv.
    destruct (interval_of_term te benv t1) as [ia|] eqn:Hia;
      [|destruct op; simpl in Hi; discriminate].
    destruct (interval_of_term te benv t2) as [ib|] eqn:Hib;
      [|destruct op; simpl in Hi; discriminate].
    pose proof (IH1 benv env ia a Hs He Hia Ha) as HA.
    pose proof (IH2 benv env ib b Hs He Hib Hb) as HB.
    destruct op; simpl in Hi, Hv.
    + inversion Hi; inversion Hv; subst; apply itv_add_sound; assumption.
    + inversion Hi; inversion Hv; subst; apply itv_sub_sound; assumption.
    + inversion Hi; inversion Hv; subst; apply itv_mul_sound; assumption.
    + destruct (Z.eqb_spec b 0); [discriminate|].
      inversion Hi; inversion Hv; subst; apply itv_quot_sound; assumption.
    + destruct (Z.eqb_spec b 0); [discriminate|].
      inversion Hi; inversion Hv; subst; apply itv_rem_sound; assumption.
    + destruct (0 <=? ilo ib) eqn:Hc; [|discriminate]. apply Z.leb_le in Hc.
      destruct (b <? 0) eqn:Hn; [discriminate|]. apply Z.ltb_ge in Hn.
      inversion Hi; inversion Hv; subst; apply itv_shl_sound; assumption.
    + destruct (b <? 0) eqn:Hn; [discriminate|]. apply Z.ltb_ge in Hn.
      inversion Hi; inversion Hv; subst; apply itv_shr_sound; assumption.
    + destruct ((0 <=? ilo ia) && (0 <=? ilo ib)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [Hc1 Hc2]; apply Z.leb_le in Hc1; apply Z.leb_le in Hc2.
      inversion Hi; inversion Hv; subst; apply itv_land_sound; assumption.
    + discriminate.
    + discriminate.
  - inversion Hi; subst.
    destruct (sem_valid_read (st_mem s) (st_ptr s x) esz && (0 <? esz)) eqn:Hok; [|discriminate].
    apply andb_prop in Hok as [Hok1 Hok2]; apply Z.ltb_lt in Hok2.
    inversion Hv; subst. apply (proj2 Hs); assumption.
  - destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; [|discriminate].
    destruct (interval_of_term te benv t2) as [i2|] eqn:Hi2; [|discriminate].
    simpl in Hi; inversion Hi; subst.
    destruct (eval_pred s env c) as [[|]|]; [| |discriminate].
    + apply itv_join_sound_l; eapply IH1; eauto.
    + apply itv_join_sound_r; eapply IH2; eauto.
  - destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; [|discriminate].
    destruct (eval_term s env t1) as [v1|] eqn:Hv1; [|discriminate]. simpl in Hv.
    eapply IH2; [exact Hs | | exact Hi | exact Hv].
    constructor; [eapply IH1; eauto | exact He].
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 4: Number typing and the no-overflow theorem                      *)
(** ------------------------------------------------------------------------- *)

(** Every subterm of [t] (outside the boolean guards of conditionals) has an
    inferred interval contained in the [bits]/[signed] C type. *)
Fixpoint fits_all (te : tenv) (benv : list itv) (bits : Z) (signed : bool) (t : term) : bool :=
  match interval_of_term te benv t with
  | None => false
  | Some i =>
      fits i bits signed &&
      match t with
      | TInt _ | TVar _ | TBound _ | TDeref _ _ => true
      | TNeg t1 => fits_all te benv bits signed t1
      | TBin _ t1 t2 => fits_all te benv bits signed t1 && fits_all te benv bits signed t2
      | TIf _ t1 t2 => fits_all te benv bits signed t1 && fits_all te benv bits signed t2
      | TLet t1 t2 =>
          fits_all te benv bits signed t1 &&
          match interval_of_term te benv t1 with
          | Some i1 => fits_all te (i1 :: benv) bits signed t2
          | None => false
          end
      end
  end.

(** E-ACSL picks the smallest of [int], [long] in which the whole computation
    is overflow-free, and GMP otherwise. *)
Definition type_of_term (te : tenv) (benv : list itv) (t : term) : cty :=
  if fits_all te benv 32 true t then c_int
  else if fits_all te benv 64 true t then c_long
  else Gmpz.

Definition type_of_itv (o : option itv) : cty :=
  match o with
  | Some i => if fits i 32 true then c_int else if fits i 64 true then c_long else Gmpz
  | None => Gmpz
  end.

(** C99 6.5.5p6: [MIN / -1] and [MIN % -1] overflow in signed arithmetic
    (undefined behavior, SIGFPE on x86-64), although [MIN % -1 = 0]. *)
Definition is_divmod (op : binop) : bool :=
  match op with ODiv | OMod => true | _ => false end.

Definition c_div_overflow (bits : Z) (signed : bool) (op : binop) (a b : Z) : bool :=
  signed && is_divmod op && Z.eqb a (cint_min bits true) && Z.eqb b (-1).

(** Machine evaluation in a fixed two's-complement width: every intermediate
    result is reduced with [wrap] exactly as the generated C code would, and
    signed division overflow is undefined. *)
Fixpoint machine_eval (bits : Z) (signed : bool) (s : state) (env : list Z) (t : term) : option Z :=
  match t with
  | TInt z => Some (wrap bits signed z)
  | TVar x => Some (wrap bits signed (st_var s x))
  | TBound i => option_map (wrap bits signed) (nth_error env i)
  | TNeg t1 => option_map (fun v => wrap bits signed (- v)) (machine_eval bits signed s env t1)
  | TBin op t1 t2 =>
      bind_opt (machine_eval bits signed s env t1) (fun a =>
      bind_opt (machine_eval bits signed s env t2) (fun b =>
      if c_div_overflow bits signed op a b then None
      else option_map (wrap bits signed) (eval_binop op a b)))
  | TDeref x esz => option_map (wrap bits signed) (eval_term s env (TDeref x esz))
  | TIf c t1 t2 =>
      match eval_pred s env c with
      | Some true => machine_eval bits signed s env t1
      | Some false => machine_eval bits signed s env t2
      | None => None
      end
  | TLet t1 t2 =>
      bind_opt (machine_eval bits signed s env t1) (fun v => machine_eval bits signed s (v :: env) t2)
  end.

Lemma fits_all_interval : forall te benv bits signed t,
  fits_all te benv bits signed t = true ->
  exists i, interval_of_term te benv t = Some i /\ fits i bits signed = true.
Proof.
  intros te benv bits signed t H.
  destruct (interval_of_term te benv t) as [i|] eqn:Hi.
  - exists i; split; [reflexivity|].
    destruct t; cbn [fits_all] in H; rewrite Hi in H; apply andb_prop in H; tauto.
  - destruct t; cbn [fits_all] in H; rewrite Hi in H; discriminate.
Qed.

Lemma wrap_fits : forall te s benv env bits signed t i v,
  1 <= bits -> state_typed te s -> env_typed benv env ->
  interval_of_term te benv t = Some i -> fits i bits signed = true ->
  eval_term s env t = Some v -> wrap bits signed v = v.
Proof.
  intros te s benv env bits signed t i v Hb Hs He Hi Hf Hv.
  apply wrap_in_range; [exact Hb|]. eapply fits_in_cint; [exact Hf|].
  eapply interval_of_term_sound; eauto.
Qed.

Lemma no_c_div_overflow : forall te s benv env bits signed op t1 t2 i a b,
  1 <= bits -> state_typed te s -> env_typed benv env ->
  interval_of_term te benv (TBin op t1 t2) = Some i -> fits i bits signed = true ->
  eval_term s env t1 = Some a -> c_div_overflow bits signed op a b = false.
Proof.
  intros te s benv env bits signed op t1 t2 i a b Hb Hs He Hi Hf Ha.
  unfold c_div_overflow. destruct signed; [|reflexivity].
  destruct op; try reflexivity.
  all: simpl in Hi.
  all: destruct (interval_of_term te benv t1) as [ia|] eqn:Hia; [|discriminate].
  all: destruct (interval_of_term te benv t2) as [ib|]; [|discriminate].
  all: simpl in Hi; inversion Hi; subst.
  all: pose proof (interval_of_term_sound _ _ _ _ _ _ _ Hs He Hia Ha) as HA.
  all: pose proof (abs_le_maxabs _ _ HA) as Habs.
  all: unfold fits, itv_subset, itv_of_cint, itv_quot, cint_max, cint_min in Hf; simpl in Hf.
  all: apply andb_prop in Hf as [_ Hf2]; apply Z.leb_le in Hf2; simpl.
  all: destruct (Z.eqb_spec a (- 2 ^ (bits - 1))); [lia | reflexivity].
Qed.

Theorem machine_eval_exact : forall te s bits signed t benv env v,
  1 <= bits -> state_typed te s -> env_typed benv env ->
  fits_all te benv bits signed t = true ->
  eval_term s env t = Some v -> machine_eval bits signed s env t = Some v.
Proof.
  intros te s bits signed t. induction t as [z|x|k|t1 IH1|op t1 IH1 t2 IH2|x esz|c t1 IH1 t2 IH2|t1 IH1 t2 IH2];
    intros benv env v Hb Hs He Hf Hv;
    destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi Hfi]];
    pose proof (wrap_fits te s benv env bits signed _ i v Hb Hs He Hi Hfi Hv) as Hw;
    cbn [fits_all] in Hf; rewrite Hi in Hf; apply andb_prop in Hf as [_ Hf]; simpl.
  - simpl in Hv; inversion Hv; subst; rewrite Hw; reflexivity.
  - simpl in Hv; inversion Hv; subst; rewrite Hw; reflexivity.
  - simpl in Hv; rewrite Hv; simpl; rewrite Hw; reflexivity.
  - simpl in Hv. destruct (eval_term s env t1) as [v1|] eqn:Hv1; [|discriminate].
    simpl in Hv; inversion Hv; subst.
    rewrite (IH1 benv env v1 Hb Hs He Hf Hv1); simpl; rewrite Hw; reflexivity.
  - apply andb_prop in Hf as [Hf1 Hf2]. simpl in Hv.
    destruct (eval_term s env t1) as [a|] eqn:Ha; [|discriminate]; simpl in Hv.
    destruct (eval_term s env t2) as [b|] eqn:Hbb; [|discriminate]; simpl in Hv.
    rewrite (IH1 benv env a Hb Hs He Hf1 Ha), (IH2 benv env b Hb Hs He Hf2 Hbb); simpl.
    rewrite (no_c_div_overflow te s benv env bits signed op t1 t2 i a b Hb Hs He Hi Hfi Ha).
    rewrite Hv; simpl; rewrite Hw; reflexivity.
  - simpl in Hv; rewrite Hv; simpl; rewrite Hw; reflexivity.
  - apply andb_prop in Hf as [Hf1 Hf2]. simpl in Hv.
    destruct (eval_pred s env c) as [[|]|]; [eapply IH1 | eapply IH2 | discriminate]; eauto.
  - apply andb_prop in Hf as [Hf1 Hf2]. simpl in Hv.
    destruct (eval_term s env t1) as [v1|] eqn:Hv1; [|discriminate]; simpl in Hv.
    destruct (interval_of_term te benv t1) as [i1|] eqn:Hi1; [|discriminate].
    rewrite (IH1 benv env v1 Hb Hs He Hf1 Hv1); simpl.
    eapply IH2; [exact Hb | exact Hs | | exact Hf2 | exact Hv].
    constructor; [eapply interval_of_term_sound; eauto | exact He].
Qed.

Theorem type_of_term_no_overflow : forall te s t benv env bits signed v,
  state_typed te s -> env_typed benv env ->
  type_of_term te benv t = CInt bits signed ->
  eval_term s env t = Some v ->
  in_cint bits signed v = true /\ machine_eval bits signed s env t = Some v.
Proof.
  intros te s t benv env bits signed v Hs He Hty Hv.
  unfold type_of_term in Hty.
  destruct (fits_all te benv 32 true t) eqn:H32.
  - inversion Hty; subst. destruct (fits_all_interval _ _ _ _ _ H32) as [i [Hi Hf]].
    split; [eapply fits_in_cint; [exact Hf | eapply interval_of_term_sound; eauto]
           | eapply machine_eval_exact; eauto; lia].
  - destruct (fits_all te benv 64 true t) eqn:H64; [|discriminate].
    inversion Hty; subst. destruct (fits_all_interval _ _ _ _ _ H64) as [i [Hi Hf]].
    split; [eapply fits_in_cint; [exact Hf | eapply interval_of_term_sound; eauto]
           | eapply machine_eval_exact; eauto; lia].
Qed.

Theorem type_of_term_cases : forall te benv t,
  type_of_term te benv t = c_int \/ type_of_term te benv t = c_long \/ type_of_term te benv t = Gmpz.
Proof.
  intros; unfold type_of_term.
  destruct (fits_all te benv 32 true t); [auto|]. destruct (fits_all te benv 64 true t); auto.
Qed.

Theorem type_of_itv_sound : forall i v bits signed,
  in_itv i v -> type_of_itv (Some i) = CInt bits signed -> in_cint bits signed v = true.
Proof.
  intros i v bits signed Hv Hty. unfold type_of_itv in Hty.
  destruct (fits i 32 true) eqn:H32; [inversion Hty; subst; eapply fits_in_cint; eauto|].
  destruct (fits i 64 true) eqn:H64; [inversion Hty; subst; eapply fits_in_cint; eauto|discriminate].
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 5: Operand typing of code generators (verified vs upstream)       *)
(** ------------------------------------------------------------------------- *)

(** Mixing C integer kinds in one operation is an ordinary C conversion; the
    only ill-typed combination is a C integer operand of a GMP operation:
    the C value is then reinterpreted as an [mpz_t] address (undefined
    behavior, generated as [(__e_acsl_mpz_struct const * )e]). *)
Definition operand_ub (ctx operand : cty) : bool :=
  match ctx, operand with
  | Gmpz, CInt _ _ => true
  | _, _ => false
  end.

Definition operand_ok (ctx operand : cty) : bool := negb (operand_ub ctx operand).

Lemma operand_ok_refl : forall c, operand_ok c c = true.
Proof. destruct c; reflexivity. Qed.

(** Rank of the integer kinds used by the number typing. *)
Definition cty_rank (t : cty) : Z :=
  match t with
  | CInt 32 true => 0
  | CInt 64 true => 1
  | Gmpz => 2
  | _ => 3
  end.

Definition cty_join (a b : cty) : cty := if cty_rank a <? cty_rank b then b else a.

(** Integer kind of a C-typed binder ([int], [unsigned], [long long], ...). *)
Definition binder_kind (binder : option (Z * bool)) : cty :=
  match binder with
  | Some (64, _) => c_long
  | Some (32, false) => c_long
  | _ => c_int
  end.

(** Bounded quantifier [\forall ty i; l <= i <= h ==> p].
    [Typing.number_ty_bound_variable] joins the type of the interval of the
    (normalized) bounds with the binder's kind.  The counter interval
    [l .. h + 2] covers the normalized bound [h + 1] and the increment past
    it; this rule reproduces the counter types of every live probe:
    [long long] on [0 .. 10] -> [long]; [int] on [INT_MAX - 1 .. INT_MAX] ->
    [long]; [long long] on [LLONG_MAX - 1 .. LLONG_MAX - 1] -> GMP;
    [unsigned long long] on [ULLONG_MAX - 1 .. ULLONG_MAX] -> GMP. *)
Definition counter_itv (l h : itv) : itv := mk_itv (ilo l) (ihi h + 2).

Definition counter_type (binder : option (Z * bool)) (l h : itv) : cty :=
  cty_join (type_of_itv (Some (counter_itv l h))) (binder_kind binder).

(** Upstream ([loops.ml:329-346]): the guard [x <= t2'] reuses the subterm
    [t2'] of the normalized upper bound [t2' + 1] with the type it received
    in its own (bound) context, not the counter's. *)
Definition quantif_guard_types_upstream (binder : option (Z * bool)) (l h : itv) : cty * cty :=
  (counter_type binder l h, type_of_itv (Some h)).

(** Verified: the bound is coerced to the counter type before comparison. *)
Definition quantif_guard_types (binder : option (Z * bool)) (l h : itv) : cty * cty :=
  (counter_type binder l h, counter_type binder l h).

Theorem quantif_guard_types_ok : forall binder l h,
  let '(c, b) := quantif_guard_types binder l h in operand_ok c b = true.
Proof. intros; simpl; apply operand_ok_refl. Qed.

Theorem counter_holds_exit_value : forall l h v,
  ilo l <= v <= ihi h + 1 -> in_itv (counter_itv l h) v.
Proof. intros l h v Hv; unfold in_itv; simpl; lia. Qed.

(** Range size [esz * (n2 - n1 + 1)] of [\valid(p + (n1 .. n2))].  The size
    term is typed afresh; upstream re-types a clone of [n1] but keeps [n2]
    with the type of its first typing ([memory_translate.ml:219-227]). *)
Definition range_size_itv (esz : Z) (n1 n2 : itv) : itv :=
  itv_mul (mk_itv esz esz) (itv_add (itv_sub n2 n1) (mk_itv 1 1)).

Definition range_size_types_upstream (esz : Z) (n1 n2 : itv) : cty * cty * cty :=
  let ctx := type_of_itv (Some (range_size_itv esz n1 n2)) in
  (ctx, ctx, type_of_itv (Some n2)).

Definition range_size_types (esz : Z) (n1 n2 : itv) : cty * cty * cty :=
  let ctx := type_of_itv (Some (range_size_itv esz n1 n2)) in
  (ctx, ctx, ctx).

Theorem range_size_types_ok : forall esz n1 n2,
  let '(c, a, b) := range_size_types esz n1 n2 in operand_ok c a && operand_ok c b = true.
Proof. intros; simpl; rewrite operand_ok_refl; reflexivity. Qed.

Theorem range_size_itv_sound : forall esz n1 n2 a b,
  in_itv n1 a -> in_itv n2 b -> in_itv (range_size_itv esz n1 n2) (esz * (b - a + 1)).
Proof.
  intros esz n1 n2 a b Ha Hb. unfold range_size_itv.
  apply itv_mul_sound; [unfold in_itv; simpl; lia|].
  apply itv_add_sound; [apply itv_sub_sound; assumption | unfold in_itv; simpl; lia].
Qed.

(** Logic types of terms, needed for the [(real)] cast. *)
Inductive ltype : Type := LInteger | LReal.

(** Upstream typing of [(real)x op y]: the interval inference treats the cast
    as the identity on the integer interval, so when every operand is
    integer-valued ([ops_integral], e.g. [(real)a / b]) the operation receives
    a C integer type while its logic type is [real]; the translation of
    arithmetic operators then reaches [assert (is_integral t.term_type)]
    ([translate_terms.ml:556-559]), a fatal error.  A real or floating
    operand ([a * 0.5], [(double)a / b]) yields a non-integer interval and
    the rational type. *)
Definition real_binop_type_upstream (i : option itv) (lt : ltype) (ops_integral : bool) : cty :=
  match lt with
  | LReal => if ops_integral then type_of_itv i else RealQ
  | LInteger => type_of_itv i
  end.

Definition real_binop_type (i : option itv) (lt : ltype) (ops_integral : bool) : cty :=
  match lt with
  | LReal => RealQ
  | LInteger => type_of_itv i
  end.

(** Translation of an arithmetic operator: [None] encodes the fatal
    [Assertion failed] of [translate_terms.ml:557]. *)
Definition translate_arith_dispatch (ty : cty) (lt : ltype) : option cty :=
  match ty with
  | Gmpz => Some Gmpz
  | RealQ => Some RealQ
  | CInt b s => match lt with LInteger => Some (CInt b s) | LReal => None end
  | CFloat d => match lt with LInteger => Some (CFloat d) | LReal => None end
  | NanTy => None
  end.

Theorem real_binop_translation_total : forall i lt oi,
  translate_arith_dispatch (real_binop_type i lt oi) lt <> None.
Proof.
  intros i lt oi; destruct lt; simpl; [|discriminate].
  unfold type_of_itv. destruct i as [i|]; simpl; [|discriminate].
  destruct (fits i 32 true); [discriminate|]. destruct (fits i 64 true); discriminate.
Qed.

(** Upstream typing of [%] ([interval.ml:340], [Ival.c_rem]): the operation is
    typed by the interval of its result, [|r| < |divisor|], which ignores that
    the C operation itself overflows on [MIN % -1].  For [x = INT_MIN],
    [y = -1] the result interval is [[0, 0]] and the operation is emitted in
    [int]. *)
Definition itv_rem_upstream (b : itv) : itv := mk_itv (- (maxabs b - 1)) (maxabs b - 1).

Definition rem_type_upstream (ia ib : itv) : cty :=
  if fits ia 32 true && fits ib 32 true && fits (itv_rem_upstream ib) 32 true then c_int
  else if fits ia 64 true && fits ib 64 true && fits (itv_rem_upstream ib) 64 true then c_long
  else Gmpz.

(** Verified rule: the remainder is bounded by the dividend ([itv_quot]), so
    the selected type also holds [-MIN] and the C operation cannot overflow. *)
Definition rem_type (ia ib : itv) : cty :=
  if fits ia 32 true && fits ib 32 true && fits (itv_quot ia) 32 true then c_int
  else if fits ia 64 true && fits ib 64 true && fits (itv_quot ia) 64 true then c_long
  else Gmpz.

Theorem rem_type_no_div_overflow : forall ia ib a b bits signed,
  in_itv ia a -> rem_type ia ib = CInt bits signed -> c_div_overflow bits signed OMod a b = false.
Proof.
  intros ia ib a b bits signed Ha Hty. pose proof (abs_le_maxabs _ _ Ha) as Habs.
  unfold rem_type in Hty.
  destruct (fits ia 32 true && fits ib 32 true && fits (itv_quot ia) 32 true) eqn:H32.
  - inversion Hty; subst. apply andb_prop in H32 as [_ Hq].
    unfold fits, itv_subset, itv_of_cint, itv_quot, cint_max, cint_min in Hq; simpl in Hq.
    apply andb_prop in Hq as [_ Hq]; apply Z.leb_le in Hq.
    unfold c_div_overflow; simpl. destruct (Z.eqb_spec a (-2147483648)); [lia | reflexivity].
  - destruct (fits ia 64 true && fits ib 64 true && fits (itv_quot ia) 64 true) eqn:H64;
      [|discriminate].
    inversion Hty; subst. apply andb_prop in H64 as [_ Hq].
    unfold fits, itv_subset, itv_of_cint, itv_quot, cint_max, cint_min in Hq; simpl in Hq.
    apply andb_prop in Hq as [_ Hq]; apply Z.leb_le in Hq.
    unfold c_div_overflow; simpl. destruct (Z.eqb_spec a (-9223372036854775808)); [lia | reflexivity].
Qed.
