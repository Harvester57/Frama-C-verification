(** * WpArith: Verified WP [Cint] and [Cmath] Integer Arithmetic Simplifier

    Formalizes the C integer conversion/range rules of Frama-C 34.0~beta
    [wp/Cint.ml] and integer math rules of [wp/Cmath.ml]. Includes both
    verified fixed operations and faithful [_upstream] models for:
    - [Cint.downcast] skipping [to_bool] on [CBool] under [-warn-unsigned-downcast]
    - [Cmath.builtin_pow] rewriting [pow(a, 0) -> 1] and [pow(a, 1) -> a]
      without requiring [a > 0]. *)

From Stdlib Require Import ZArith Bool List Lia.
Open Scope Z_scope.

(** ** 1. C Integer Types and Exact Modular / Boolean Conversions *)

Inductive cint : Type :=
| CBool
| UInt8
| SInt8
| UInt16
| SInt16
| UInt32
| SInt32
| UInt64
| SInt64
| UInt128
| SInt128.

Definition cint_bits (iota : cint) : Z :=
  match iota with
  | CBool => 1
  | UInt8 | SInt8 => 8
  | UInt16 | SInt16 => 16
  | UInt32 | SInt32 => 32
  | UInt64 | SInt64 => 64
  | UInt128 | SInt128 => 128
  end.

Definition cint_signed (iota : cint) : bool :=
  match iota with
  | SInt8 | SInt16 | SInt32 | SInt64 | SInt128 => true
  | _ => false
  end.

Definition is_cbool (iota : cint) : bool :=
  match iota with
  | CBool => true
  | _ => false
  end.

Definition cint_min (iota : cint) : Z :=
  if cint_signed iota then - (2 ^ (cint_bits iota - 1)) else 0.

Definition cint_max (iota : cint) : Z :=
  if cint_signed iota then 2 ^ (cint_bits iota - 1) - 1
  else 2 ^ (cint_bits iota) - 1.

Definition is_cint_b (iota : cint) (x : Z) : bool :=
  Z.leb (cint_min iota) x && Z.leb x (cint_max iota).

Definition to_cint (iota : cint) (x : Z) : Z :=
  match iota with
  | CBool => if Z.eqb x 0 then 0 else 1
  | _ =>
      if cint_signed iota then
        let half := 2 ^ (cint_bits iota - 1) in
        let modulus := 2 ^ (cint_bits iota) in
        Z.modulo (x + half) modulus - half
      else
        Z.modulo x (2 ^ (cint_bits iota))
  end.

(** ** 2. Core Range and Idempotence Lemmas *)

Lemma cint_bits_pos : forall iota, 1 <= cint_bits iota.
Proof. destruct iota; simpl; lia. Qed.

Lemma cint_signed_bits : forall iota,
  cint_signed iota = true -> 2 <= cint_bits iota.
Proof. destruct iota; simpl; intro H; try discriminate; lia. Qed.

Lemma Z_pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma Z_pow2_split : forall n, 1 <= n -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof.
  intros n Hn.
  replace n with (Z.succ (n - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia.
  reflexivity.
Qed.

Lemma is_cint_b_iff : forall iota x,
  is_cint_b iota x = true <-> cint_min iota <= x <= cint_max iota.
Proof.
  intros iota x. unfold is_cint_b.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Theorem to_cint_in_range : forall iota x,
  cint_min iota <= to_cint iota x <= cint_max iota.
Proof.
  intros iota x.
  unfold cint_min, cint_max, to_cint.
  destruct iota; simpl.
  - destruct (Z.eqb x 0); lia.
  - pose proof (Z.mod_pos_bound x (2 ^ 8) (Z_pow2_pos 8 ltac:(lia))). lia.
  - pose proof (Z.mod_pos_bound (x + 2 ^ 7) (2 ^ 8) (Z_pow2_pos 8 ltac:(lia))).
    pose proof (Z_pow2_split 8 ltac:(lia)). simpl in *. lia.
  - pose proof (Z.mod_pos_bound x (2 ^ 16) (Z_pow2_pos 16 ltac:(lia))). lia.
  - pose proof (Z.mod_pos_bound (x + 2 ^ 15) (2 ^ 16) (Z_pow2_pos 16 ltac:(lia))).
    pose proof (Z_pow2_split 16 ltac:(lia)). simpl in *. lia.
  - pose proof (Z.mod_pos_bound x (2 ^ 32) (Z_pow2_pos 32 ltac:(lia))). lia.
  - pose proof (Z.mod_pos_bound (x + 2 ^ 31) (2 ^ 32) (Z_pow2_pos 32 ltac:(lia))).
    pose proof (Z_pow2_split 32 ltac:(lia)). simpl in *. lia.
  - pose proof (Z.mod_pos_bound x (2 ^ 64) (Z_pow2_pos 64 ltac:(lia))). lia.
  - pose proof (Z.mod_pos_bound (x + 2 ^ 63) (2 ^ 64) (Z_pow2_pos 64 ltac:(lia))).
    pose proof (Z_pow2_split 64 ltac:(lia)). simpl in *. lia.
  - pose proof (Z.mod_pos_bound x (2 ^ 128) (Z_pow2_pos 128 ltac:(lia))). lia.
  - pose proof (Z.mod_pos_bound (x + 2 ^ 127) (2 ^ 128) (Z_pow2_pos 128 ltac:(lia))).
    pose proof (Z_pow2_split 128 ltac:(lia)). simpl in *. lia.
Qed.

Theorem to_cint_is_cint : forall iota x,
  is_cint_b iota (to_cint iota x) = true.
Proof.
  intros iota x. apply is_cint_b_iff. apply to_cint_in_range.
Qed.

Lemma to_cint_in_range_id : forall iota x,
  cint_min iota <= x <= cint_max iota ->
  to_cint iota x = x.
Proof.
  intros iota x Hrange.
  unfold cint_min, cint_max in Hrange.
  unfold to_cint.
  destruct iota; simpl in *.
  - destruct (Z.eqb_spec x 0); lia.
  - apply Z.mod_small. lia.
  - pose proof (Z_pow2_split 8 ltac:(lia)) as Hs. simpl in Hs.
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
  - pose proof (Z_pow2_split 16 ltac:(lia)) as Hs. simpl in Hs.
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
  - pose proof (Z_pow2_split 32 ltac:(lia)) as Hs. simpl in Hs.
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
  - pose proof (Z_pow2_split 64 ltac:(lia)) as Hs. simpl in Hs.
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
  - pose proof (Z_pow2_split 128 ltac:(lia)) as Hs. simpl in Hs.
    rewrite Z.mod_small by lia. lia.
Qed.

Theorem to_cint_idempotent : forall iota x,
  to_cint iota (to_cint iota x) = to_cint iota x.
Proof.
  intros iota x. apply to_cint_in_range_id. apply to_cint_in_range.
Qed.

(** ** 3. Verified [Cint] Composition, Range, and Comparison Simplifiers *)

(** Rules A & B from [wp/Cint.ml:227-242] for [to_iota (to_iota' x)]:
    - Rule A: if [range(iota') subseteq range(iota)], drop outer [to_iota].
    - Rule B: if neither is [CBool] and [bits(iota) <= bits(iota')], drop
      inner [to_iota'] by modular absorption. *)
Definition simplify_range_comp (iota iota' : cint) (x : Z) : Z :=
  if Z.leb (cint_min iota) (cint_min iota') &&
     Z.leb (cint_max iota') (cint_max iota) then
    to_cint iota' x
  else if negb (is_cbool iota) && negb (is_cbool iota') &&
          Z.leb (cint_bits iota) (cint_bits iota') then
    to_cint iota x
  else
    to_cint iota (to_cint iota' x).

Lemma Z_mod_eq_of_diff_mul : forall a b q d,
  0 < d -> a - b = q * d -> a mod d = b mod d.
Proof.
  intros a b q d Hd Heq.
  assert (Ha : a = b + q * d) by lia.
  rewrite Ha. apply Z.mod_add. lia.
Qed.

Lemma unsigned_diff_mul : forall n x,
  0 <= n -> exists q, x mod 2 ^ n - x = q * 2 ^ n.
Proof.
  intros n x Hn.
  pose proof (Z.div_mod x (2 ^ n) ltac:(pose proof (Z_pow2_pos n Hn); lia)).
  exists (- (x / 2 ^ n)). lia.
Qed.

Lemma signed_diff_mul : forall n x,
  1 <= n -> exists q, ((x + 2 ^ (n - 1)) mod 2 ^ n - 2 ^ (n - 1)) - x = q * 2 ^ n.
Proof.
  intros n x Hn.
  pose proof (Z.div_mod (x + 2 ^ (n - 1)) (2 ^ n)
                ltac:(pose proof (Z_pow2_pos n ltac:(lia)); lia)).
  exists (- ((x + 2 ^ (n - 1)) / 2 ^ n)). lia.
Qed.

Lemma to_cint_nonbool_diff_mul : forall iota x,
  is_cbool iota = false ->
  exists q, to_cint iota x - x = q * (2 ^ cint_bits iota).
Proof.
  intros iota x Hnb.
  destruct iota; simpl in Hnb; try discriminate;
  cbv beta iota zeta delta [to_cint cint_signed cint_bits];
  try (apply unsigned_diff_mul; lia);
  apply signed_diff_mul; lia.
Qed.

Lemma to_cint_nonbool_congr : forall iota y x q,
  is_cbool iota = false ->
  y - x = q * (2 ^ cint_bits iota) ->
  to_cint iota y = to_cint iota x.
Proof.
  intros iota y x q Hnb Hdiff.
  destruct iota; simpl in Hnb; try discriminate;
  cbv beta iota zeta delta [to_cint cint_signed cint_bits] in *;
  first
    [ apply (Z_mod_eq_of_diff_mul _ _ q); [apply Z_pow2_pos; lia | exact Hdiff]
    | f_equal; apply (Z_mod_eq_of_diff_mul _ _ q); [apply Z_pow2_pos; lia | lia] ].
Qed.

Theorem simplify_range_comp_sound : forall iota iota' x,
  simplify_range_comp iota iota' x = to_cint iota (to_cint iota' x).
Proof.
  intros iota iota' x. unfold simplify_range_comp.
  destruct (Z.leb (cint_min iota) (cint_min iota') &&
            Z.leb (cint_max iota') (cint_max iota)) eqn:HruleA.
  - apply andb_true_iff in HruleA as [Hmin Hmax].
    apply Z.leb_le in Hmin. apply Z.leb_le in Hmax.
    symmetry. apply to_cint_in_range_id.
    pose proof (to_cint_in_range iota' x). lia.
  - destruct (negb (is_cbool iota) && negb (is_cbool iota') &&
              Z.leb (cint_bits iota) (cint_bits iota')) eqn:HruleB;
    [| reflexivity].
    apply andb_true_iff in HruleB as [Hnb Hbits].
    apply andb_true_iff in Hnb as [Hnb1 Hnb2].
    apply negb_true_iff in Hnb1.
    apply negb_true_iff in Hnb2.
    apply Z.leb_le in Hbits.
    pose proof (to_cint_nonbool_diff_mul iota' x Hnb2) as [q Hq].
    assert (Hpow : 2 ^ cint_bits iota' =
                   2 ^ (cint_bits iota' - cint_bits iota) * 2 ^ cint_bits iota).
    { rewrite <- Z.pow_add_r by (pose proof (cint_bits_pos iota); lia).
      f_equal. lia. }
    symmetry.
    apply (to_cint_nonbool_congr iota (to_cint iota' x) x
             (q * 2 ^ (cint_bits iota' - cint_bits iota)) Hnb1).
    rewrite Hq, Hpow. lia.
Qed.

Definition simplify_f_to_bounds (iota : cint) (lo hi x : Z) : Z :=
  if Z.leb (cint_min iota) lo && Z.leb hi (cint_max iota) then x
  else to_cint iota x.

Theorem simplify_f_to_bounds_sound : forall iota lo hi x,
  lo <= x <= hi ->
  simplify_f_to_bounds iota lo hi x = to_cint iota x.
Proof.
  intros iota lo hi x Hx. unfold simplify_f_to_bounds.
  destruct (Z.leb (cint_min iota) lo && Z.leb hi (cint_max iota)) eqn:Hb;
  [| reflexivity].
  apply andb_true_iff in Hb as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
  symmetry. apply to_cint_in_range_id. lia.
Qed.

Definition simplify_leq_lo (iota : cint) (x y : Z) : option bool :=
  if Z.leb x (cint_min iota) then Some true
  else if Z.ltb (cint_max iota) x then Some false
  else None.

Theorem simplify_leq_lo_sound : forall iota x y b,
  simplify_leq_lo iota x y = Some b ->
  Z.leb x (to_cint iota y) = b.
Proof.
  intros iota x y b Hres. unfold simplify_leq_lo in Hres.
  pose proof (to_cint_in_range iota y) as Hr.
  destruct (Z.leb_spec x (cint_min iota)) as [Hlo | Hnlo].
  - inversion Hres; subst. apply Z.leb_le. lia.
  - destruct (Z.ltb_spec (cint_max iota) x) as [Hhi | Hnhi]; try discriminate.
    inversion Hres; subst. apply Z.leb_gt. lia.
Qed.

Definition simplify_leq_hi (iota : cint) (x y : Z) : option bool :=
  if Z.leb (cint_max iota) y then Some true
  else if Z.ltb y (cint_min iota) then Some false
  else None.

Theorem simplify_leq_hi_sound : forall iota x y b,
  simplify_leq_hi iota x y = Some b ->
  Z.leb (to_cint iota x) y = b.
Proof.
  intros iota x y b Hres. unfold simplify_leq_hi in Hres.
  pose proof (to_cint_in_range iota x) as Hr.
  destruct (Z.leb_spec (cint_max iota) y) as [Hhi | Hnhi].
  - inversion Hres; subst. apply Z.leb_le. lia.
  - destruct (Z.ltb_spec y (cint_min iota)) as [Hlo | Hnlo]; try discriminate.
    inversion Hres; subst. apply Z.leb_gt. lia.
Qed.

Definition simplify_is_cint_bounds (iota : cint) (lo hi : Z) : option bool :=
  if Z.leb (cint_min iota) lo && Z.leb hi (cint_max iota) then Some true
  else if Z.ltb hi (cint_min iota) || Z.ltb (cint_max iota) lo then Some false
  else None.

Theorem simplify_is_cint_bounds_sound : forall iota lo hi x b,
  lo <= x <= hi ->
  simplify_is_cint_bounds iota lo hi = Some b ->
  is_cint_b iota x = b.
Proof.
  intros iota lo hi x b Hx Hres. unfold simplify_is_cint_bounds in Hres.
  destruct (Z.leb (cint_min iota) lo && Z.leb hi (cint_max iota)) eqn:Hin.
  - inversion Hres; subst.
    apply andb_true_iff in Hin as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
    apply is_cint_b_iff. lia.
  - destruct (Z.ltb hi (cint_min iota) || Z.ltb (cint_max iota) lo) eqn:Hout;
    try discriminate.
    inversion Hres; subst.
    apply orb_true_iff in Hout as [Hlt | Hgt].
    + apply Z.ltb_lt in Hlt.
      unfold is_cint_b. rewrite (proj2 (Z.leb_gt (cint_min iota) x) ltac:(lia)). reflexivity.
    + apply Z.ltb_lt in Hgt.
      unfold is_cint_b. rewrite (proj2 (Z.leb_gt x (cint_max iota)) ltac:(lia)), andb_false_r.
      reflexivity.
Qed.

(** ** 4. Downcast, Overflow, and Truncated C Division / Remainder *)

(** Fixed [cint_downcast]: always applies [to_cint CBool x] for [CBool],
    even when [warn_unsigned = true]. *)
Definition cint_downcast (warn_unsigned : bool) (iota : cint) (x : Z) : Z :=
  match iota with
  | CBool => to_cint CBool x
  | _ => if warn_unsigned && negb (cint_signed iota) then x else to_cint iota x
  end.

(** Upstream model of [Cint.downcast]: skips [to_bool] when
    [warn_unsigned = true] because [CBool] is treated as unsigned. *)
Definition cint_downcast_upstream (warn_unsigned : bool) (iota : cint) (x : Z) : Z :=
  if warn_unsigned && negb (cint_signed iota) then x else to_cint iota x.

Theorem cint_downcast_bool_sound : forall warn_unsigned x,
  cint_downcast warn_unsigned CBool x = to_cint CBool x.
Proof.
  intros warn_unsigned x. reflexivity.
Qed.

Definition cint_overflow (warn_flag : bool) (iota : cint) (x : Z) : Z :=
  if warn_flag then x else to_cint iota x.

Definition cint_cdiv (a b : Z) : Z := Z.quot a b.

Definition cint_cmod (a b : Z) : Z := Z.rem a b.

Theorem cint_cdiv_cmod_euclid : forall a b,
  b <> 0 ->
  a = b * cint_cdiv a b + cint_cmod a b /\
  Z.abs (cint_cmod a b) < Z.abs b.
Proof.
  intros a b Hnz. unfold cint_cdiv, cint_cmod. split.
  - apply Z.quot_rem'.
  - apply Z.rem_bound_abs. exact Hnz.
Qed.

(** ** 5. Verified [Cmath] Rules and Upstream [pow] Bug Model *)

Definition cmath_iabs (x : Z) : Z := Z.abs x.

Definition cmath_abs_eq_neg (x : Z) : bool := Z.leb x 0.

Definition cmath_abs_leq_zero (x : Z) : bool := Z.eqb x 0.

Theorem cmath_iabs_nonneg : forall x,
  0 <= cmath_iabs x.
Proof.
  intro x. unfold cmath_iabs. apply Z.abs_nonneg.
Qed.

Theorem cmath_abs_eq_neg_sound : forall x,
  Z.eqb (cmath_iabs x) (- x) = cmath_abs_eq_neg x.
Proof.
  intro x. unfold cmath_iabs, cmath_abs_eq_neg.
  destruct (Z.eqb_spec (Z.abs x) (- x));
  destruct (Z.leb_spec x 0); try reflexivity; lia.
Qed.

Theorem cmath_abs_leq_zero_sound : forall x,
  Z.leb (cmath_iabs x) 0 = cmath_abs_leq_zero x.
Proof.
  intro x. unfold cmath_iabs, cmath_abs_leq_zero.
  destruct (Z.leb_spec (Z.abs x) 0);
  destruct (Z.eqb_spec x 0); try reflexivity; lia.
Qed.

(** Fixed [cmath_pow_simp_opt]: rewrites [pow a 0 -> Some 1] and
    [pow a 1 -> Some a] ONLY when [a_pos_known = true] ([a > 0]). *)
Definition cmath_pow_simp_opt (a_pos_known : bool) (a e : Z) : option Z :=
  if a_pos_known then
    if Z.eqb e 0 then Some 1
    else if Z.eqb e 1 then Some a
    else None
  else None.

(** Faithful model of [wp/Cmath.ml:252-257]: unconditionally rewrites
    [pow a 0 -> Some 1] and [pow a 1 -> Some a] even when [a <= 0]. *)
Definition cmath_pow_simp_upstream (a e : Z) : option Z :=
  if Z.eqb e 0 then Some 1
  else if Z.eqb e 1 then Some a
  else None.

Theorem cmath_pow_simp_sound :
  forall (pow_sem : Z -> Z -> Z) (a_pos_known : bool) (a e res : Z),
    (forall x, 0 < x -> pow_sem x 0 = 1) ->
    (forall x, 0 < x -> pow_sem x 1 = x) ->
    (a_pos_known = true -> 0 < a) ->
    cmath_pow_simp_opt a_pos_known a e = Some res ->
    res = pow_sem a e.
Proof.
  intros pow_sem a_pos_known a e res Hpow0 Hpow1 Hpos Hres.
  unfold cmath_pow_simp_opt in Hres.
  destruct a_pos_known; [| discriminate].
  specialize (Hpos eq_refl).
  destruct (Z.eqb_spec e 0) as [He0 | Hne0].
  - inversion Hres; subst. symmetry. apply Hpow0. exact Hpos.
  - destruct (Z.eqb_spec e 1) as [He1 | Hne1]; [| discriminate].
    inversion Hres; subst. symmetry. apply Hpow1. exact Hpos.
Qed.

(** Polymorphic rational-exponent [pow(a, e_num / e_den)] simplifier:
    rewrites [pow a 0 -> Some one_val] and [pow a 1 -> Some base_val]
    only when [a_pos_known = true] and [e_den <> 0]. *)
Definition cmath_pow_simp_q {A : Type}
  (a_pos_known : bool) (one_val base_val : A) (e_num e_den : Z) : option A :=
  if a_pos_known && negb (Z.eqb e_den 0) then
    if Z.eqb e_num 0 then Some one_val
    else if Z.eqb e_num e_den then Some base_val
    else None
  else None.

Lemma cmath_pow_simp_opt_eq_q : forall a_pos a e,
  cmath_pow_simp_opt a_pos a e = cmath_pow_simp_q a_pos 1 a e 1.
Proof.
  intros a_pos a e. unfold cmath_pow_simp_opt, cmath_pow_simp_q.
  destruct a_pos; [| reflexivity].
  simpl. destruct (Z.eqb e 0); [reflexivity |].
  destruct (Z.eqb e 1); reflexivity.
Qed.

Theorem cmath_pow_simp_q_sound :
  forall {A V : Type} (denote : A -> V) (is_pos : V -> Prop)
    (pow_sem : V -> Z -> Z -> V)
    (a_pos_known : bool) (one_val base_val : A) (e_num e_den : Z) (res : A),
    (forall x d, is_pos x -> d <> 0 -> pow_sem x 0 d = denote one_val) ->
    (forall x d, is_pos x -> d <> 0 -> pow_sem x d d = x) ->
    (a_pos_known = true -> is_pos (denote base_val)) ->
    cmath_pow_simp_q a_pos_known one_val base_val e_num e_den = Some res ->
    denote res = pow_sem (denote base_val) e_num e_den.
Proof.
  intros A V denote is_pos pow_sem a_pos_known one_val base_val e_num e_den res
    Hpow0 Hpow1 Hpos Hres.
  unfold cmath_pow_simp_q in Hres.
  destruct a_pos_known; [| discriminate].
  specialize (Hpos eq_refl).
  destruct (Z.eqb_spec e_den 0) as [Hden0 | Hden_nz]; [simpl in Hres; discriminate |].
  simpl in Hres.
  destruct (Z.eqb_spec e_num 0) as [Hnum0 | Hnum_nz].
  - inversion Hres; subst. symmetry. apply Hpow0; assumption.
  - destruct (Z.eqb_spec e_num e_den) as [Hnum_den | Hnum_neq]; [| discriminate].
    inversion Hres; subst. symmetry. apply Hpow1; assumption.
Qed.
