(** Faithful mirror of CompCert 3.17 [lib/Floats.v] and [lib/IEEE754_extra.v]
    C99 floating-point semantics over Flocq 4.2.2 [IEEE754.Binary]
    (upstream reference: https://github.com/AbsInt/CompCert/blob/v3.17/lib/Floats.v
    and https://github.com/AbsInt/CompCert/blob/v3.17/lib/IEEE754_extra.v).

    CompCert's opam package [coq-compcert] is not available in the pinned Rocq 9.3.0
    / OCaml 5.5 switch (CompCert 3.17 targets up to Rocq 9.1). This standalone
    specification mirrors CompCert's payload-bearing [Float] ([Binary.binary_float 53 1024])
    and [Float32] ([Binary.binary_float 24 128]) modules, CompCert's [Int]/[Int64]
    32-bit/64-bit machine-integer models, C99 §6.3.1.4 conversions ([BofZ], [ZofB],
    [ZofB_range], [Bconv]), and proves the [Binary.B2BSN] abstraction homomorphism
    lemmas connecting every CompCert operation to [FvalFloat] ([BinarySingleNaN])
    with zero custom axioms and zero proof holes. *)

From Stdlib Require Import ZArith Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From FvalVerified Require Import FvalFloat.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: CompCert [Integers.comparison] and 32/64-bit machine integers     *)
(** ========================================================================= *)

(** CompCert [Integers.comparison]. *)

Inductive cc_comparison : Type :=
| Ceq : cc_comparison
| Cne : cc_comparison
| Clt : cc_comparison
| Cle : cc_comparison
| Cgt : cc_comparison
| Cge : cc_comparison.

(** Minimal faithful mirror of CompCert [Integers.Make] for 32-bit [Int] and
    64-bit [Int64] needed by CompCert [Float] / [Float32] C99 §6.3.1.4
    integer <-> float conversions. *)

Definition cc_modulus (w : Z) : Z := Z.pow 2 w.
Definition cc_half_modulus (w : Z) : Z := Z.div (cc_modulus w) 2.
Definition cc_max_unsigned (w : Z) : Z := cc_modulus w - 1.
Definition cc_max_signed (w : Z) : Z := cc_half_modulus w - 1.
Definition cc_min_signed (w : Z) : Z := - cc_half_modulus w.
Definition cc_Z_mod_modulus (w : Z) (x : Z) : Z := Z.modulo x (cc_modulus w).

Lemma cc_modulus_pos : forall w, 1 <= w -> 0 < cc_modulus w.
Proof.
  intros w Hw. unfold cc_modulus. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma cc_half_modulus_eq : forall w,
  1 <= w -> cc_half_modulus w = Z.pow 2 (w - 1).
Proof.
  intros w Hw. unfold cc_half_modulus, cc_modulus.
  replace w with (Z.succ (w - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_comm, Z.div_mul by lia.
  reflexivity.
Qed.

Lemma cc_half_modulus_pos : forall w, 1 <= w -> 0 < cc_half_modulus w.
Proof.
  intros w Hw. rewrite cc_half_modulus_eq by lia.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma cc_modulus_twice_half : forall w,
  1 <= w -> cc_modulus w = 2 * cc_half_modulus w.
Proof.
  intros w Hw. rewrite cc_half_modulus_eq by lia.
  unfold cc_modulus.
  replace w with (Z.succ (w - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma cc_Z_mod_modulus_range : forall w x,
  1 <= w -> -1 < cc_Z_mod_modulus w x < cc_modulus w.
Proof.
  intros w x Hw. unfold cc_Z_mod_modulus.
  pose proof (Z.mod_pos_bound x (cc_modulus w) (cc_modulus_pos w Hw)).
  lia.
Qed.

Record cc_int (w : Z) : Type := mk_cc_int {
  cc_intval : Z;
  cc_intrange : -1 < cc_intval < cc_modulus w
}.

Arguments mk_cc_int {w} _ _.
Arguments cc_intval {w} _.
Arguments cc_intrange {w} _.

Definition cc_unsigned {w : Z} (x : cc_int w) : Z := cc_intval x.

Definition cc_signed {w : Z} (x : cc_int w) : Z :=
  if Z.ltb (cc_unsigned x) (cc_half_modulus w)
  then cc_unsigned x
  else cc_unsigned x - cc_modulus w.

Definition cc_repr (w : Z) (Hw : 1 <= w) (x : Z) : cc_int w :=
  mk_cc_int (cc_Z_mod_modulus w x) (cc_Z_mod_modulus_range w x Hw).

Lemma cc_unsigned_range : forall w (x : cc_int w),
  0 <= cc_unsigned x < cc_modulus w.
Proof.
  intros w [v Hv]. unfold cc_unsigned; simpl. lia.
Qed.

Lemma cc_unsigned_range_2 : forall w (x : cc_int w),
  0 <= cc_unsigned x <= cc_max_unsigned w.
Proof.
  intros w x. pose proof (cc_unsigned_range w x).
  unfold cc_max_unsigned. lia.
Qed.

Lemma cc_signed_range : forall w (Hw : 1 <= w) (x : cc_int w),
  cc_min_signed w <= cc_signed x <= cc_max_signed w.
Proof.
  intros w Hw x.
  pose proof (cc_unsigned_range w x) as Hrng.
  pose proof (cc_modulus_twice_half w Hw) as H2h.
  unfold cc_signed, cc_min_signed, cc_max_signed.
  destruct (Z.ltb_spec (cc_unsigned x) (cc_half_modulus w)); lia.
Qed.

Lemma cc_unsigned_repr : forall w (Hw : 1 <= w) x,
  0 <= x <= cc_max_unsigned w ->
  cc_unsigned (cc_repr w Hw x) = x.
Proof.
  intros w Hw x Hrng.
  unfold cc_unsigned, cc_repr, cc_Z_mod_modulus; simpl.
  unfold cc_max_unsigned in Hrng.
  apply Z.mod_small. lia.
Qed.

Lemma cc_signed_repr : forall w (Hw : 1 <= w) x,
  cc_min_signed w <= x <= cc_max_signed w ->
  cc_signed (cc_repr w Hw x) = x.
Proof.
  intros w Hw x Hrng.
  pose proof (cc_modulus_pos w Hw) as Hm.
  pose proof (cc_half_modulus_pos w Hw) as Hhm.
  pose proof (cc_modulus_twice_half w Hw) as H2h.
  unfold cc_min_signed, cc_max_signed in Hrng.
  unfold cc_signed, cc_unsigned, cc_repr, cc_Z_mod_modulus; simpl.
  destruct (Z.le_gt_cases 0 x) as [Hx0 | Hxneg].
  - rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec x (cc_half_modulus w)); lia.
  - assert (Hmod : Z.modulo x (cc_modulus w) = x + cc_modulus w).
    { replace x with ((x + cc_modulus w) + (-1) * cc_modulus w) at 1 by lia.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. lia. }
    rewrite Hmod.
    destruct (Z.ltb_spec (x + cc_modulus w) (cc_half_modulus w)); lia.
Qed.

Module Int.
  Definition zwordsize : Z := 32.
  Lemma zwordsize_pos : 1 <= zwordsize. Proof. unfold zwordsize; lia. Qed.
  Definition modulus : Z := cc_modulus zwordsize.
  Definition half_modulus : Z := cc_half_modulus zwordsize.
  Definition max_unsigned : Z := cc_max_unsigned zwordsize.
  Definition max_signed : Z := cc_max_signed zwordsize.
  Definition min_signed : Z := cc_min_signed zwordsize.
  Definition int : Type := cc_int zwordsize.
  Definition unsigned : int -> Z := @cc_unsigned zwordsize.
  Definition signed : int -> Z := @cc_signed zwordsize.
  Definition repr : Z -> int := cc_repr zwordsize zwordsize_pos.
End Int.

Module Int64.
  Definition zwordsize : Z := 64.
  Lemma zwordsize_pos : 1 <= zwordsize. Proof. unfold zwordsize; lia. Qed.
  Definition modulus : Z := cc_modulus zwordsize.
  Definition half_modulus : Z := cc_half_modulus zwordsize.
  Definition max_unsigned : Z := cc_max_unsigned zwordsize.
  Definition max_signed : Z := cc_max_signed zwordsize.
  Definition min_signed : Z := cc_min_signed zwordsize.
  Definition int : Type := cc_int zwordsize.
  Definition unsigned : int -> Z := @cc_unsigned zwordsize.
  Definition signed : int -> Z := @cc_signed zwordsize.
  Definition repr : Z -> int := cc_repr zwordsize zwordsize_pos.
End Int64.

(** ========================================================================= *)
(** Part 2: CompCert [IEEE754_extra] conversions on Flocq [IEEE754.Binary]    *)
(** ========================================================================= *)

(** CompCert [IEEE754_extra.BofZ]: round an integer to IEEE-754 binary float
    under round-to-nearest-even ([mode_NE]). *)

Definition BofZ (prec emax : Z)
  (Hprec : FLX.Prec_gt_0 prec) (Hmax : Prec_lt_emax prec emax)
  (n : Z) : Binary.binary_float prec emax :=
  @Binary.binary_normalize prec emax Hprec Hmax mode_NE n 0 false.

(** CompCert [IEEE754_extra.ZofB]: truncate a finite binary float toward zero
    to [Some z], returning [None] on [±inf] and [NaN]. *)

Definition ZofB (prec emax : Z) (f : Binary.binary_float prec emax) : option Z :=
  match f with
  | Binary.B754_finite _ _ s m (Zpos e) _ =>
      Some (Zaux.cond_Zopp s (Zpos m) * Z.pow_pos 2 e)
  | Binary.B754_finite _ _ s m Z0 _ =>
      Some (Zaux.cond_Zopp s (Zpos m))
  | Binary.B754_finite _ _ s m (Zneg e) _ =>
      Some (Zaux.cond_Zopp s (Zpos m / Z.pow_pos 2 e))
  | Binary.B754_zero _ _ _ => Some 0
  | Binary.B754_infinity _ _ _ => None
  | Binary.B754_nan _ _ _ _ _ => None
  end.

(** CompCert [IEEE754_extra.ZofB_range]: C99 §6.3.1.4 guarded truncation toward
    zero, returning [None] on [NaN], [±inf], or out-of-range values. *)

Definition ZofB_range (prec emax : Z) (f : Binary.binary_float prec emax)
  (zmin zmax : Z) : option Z :=
  match ZofB prec emax f with
  | None => None
  | Some z => if Z.leb zmin z && Z.leb z zmax then Some z else None
  end.

(** CompCert [IEEE754_extra.Bconv]: IEEE-754 precision conversion between
    payload-bearing [Binary.binary_float] formats. *)

Definition Bconv (prec1 emax1 prec2 emax2 : Z)
  (Hprec2 : FLX.Prec_gt_0 prec2) (Hmax2 : Prec_lt_emax prec2 emax2)
  (conv_nan : bool -> positive ->
    { x : Binary.binary_float prec2 emax2 | Binary.is_nan prec2 emax2 x = true })
  (md : mode) (f : Binary.binary_float prec1 emax1)
  : Binary.binary_float prec2 emax2 :=
  match f with
  | Binary.B754_nan _ _ s pl _ => Binary.build_nan prec2 emax2 (conv_nan s pl)
  | Binary.B754_infinity _ _ s => Binary.B754_infinity prec2 emax2 s
  | Binary.B754_zero _ _ s => Binary.B754_zero prec2 emax2 s
  | Binary.B754_finite _ _ s m e _ =>
      @Binary.binary_normalize prec2 emax2 Hprec2 Hmax2 md
        (Zaux.cond_Zopp s (Zpos m)) e s
  end.

(** CompCert [Floats.cmp_of_comparison]: maps Flocq [Bcompare] to C99 boolean. *)

Definition cmp_of_comparison (c : cc_comparison) (x : option comparison) : bool :=
  match c with
  | Ceq => match x with Some Datatypes.Eq => true | _ => false end
  | Cne => match x with Some Datatypes.Eq => false | _ => true end
  | Clt => match x with Some Datatypes.Lt => true | _ => false end
  | Cle => match x with Some Datatypes.Lt | Some Datatypes.Eq => true | _ => false end
  | Cgt => match x with Some Datatypes.Gt => true | _ => false end
  | Cge => match x with Some Datatypes.Gt | Some Datatypes.Eq => true | _ => false end
  end.

Definition cc_to_rel (c : cc_comparison) : relation :=
  match c with
  | Ceq => Eq
  | Cne => Ne
  | Clt => Lt
  | Cle => Le
  | Cgt => Gt
  | Cge => Ge
  end.

(** ========================================================================= *)
(** Part 3: Generic [Binary.B2BSN] abstraction homomorphism lemmas            *)
(**         (quantified over arbitrary NaN payload propagation policies!)     *)
(** ========================================================================= *)

Lemma B2BSN_build_nan : forall prec emax
  (n : { x : Binary.binary_float prec emax | Binary.is_nan prec emax x = true }),
  Binary.B2BSN prec emax (Binary.build_nan prec emax n) = flt_nan prec emax.
Proof.
  intros prec emax n. reflexivity.
Qed.

Lemma B2BSN_is_nan : forall prec emax (x : Binary.binary_float prec emax),
  flt_is_nan prec emax (Binary.B2BSN prec emax x) = Binary.is_nan prec emax x.
Proof.
  intros prec emax [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_is_finite : forall prec emax (x : Binary.binary_float prec emax),
  flt_is_finite prec emax (Binary.B2BSN prec emax x) = Binary.is_finite prec emax x.
Proof.
  intros prec emax [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_Bopp : forall prec emax opp_nan (x : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (Binary.Bopp prec emax opp_nan x) =
  flt_neg prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax opp_nan [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_Babs : forall prec emax abs_nan (x : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (Binary.Babs prec emax abs_nan x) =
  flt_abs prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax abs_nan [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_Bplus : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  plus_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax
    (@Binary.Bplus prec emax (prec_gt_0_of_gt_1 prec Hprec)
      (prec_lt_emax_of_lt prec emax Hmax) plus_nan m x y) =
  flt_add prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hprec Hmax plus_nan m x y.
  unfold Binary.Bplus, flt_add.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bminus : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  minus_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax
    (@Binary.Bminus prec emax (prec_gt_0_of_gt_1 prec Hprec)
      (prec_lt_emax_of_lt prec emax Hmax) minus_nan m x y) =
  flt_sub prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hprec Hmax minus_nan m x y.
  unfold Binary.Bminus, flt_sub.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bmult : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  mult_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax
    (@Binary.Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec)
      (prec_lt_emax_of_lt prec emax Hmax) mult_nan m x y) =
  flt_mul prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hprec Hmax mult_nan m x y.
  unfold Binary.Bmult, flt_mul.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bdiv : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  div_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax
    (@Binary.Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec)
      (prec_lt_emax_of_lt prec emax Hmax) div_nan m x y) =
  flt_div prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hprec Hmax div_nan m x y.
  unfold Binary.Bdiv, flt_div.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bcompare : forall prec emax (x y : Binary.binary_float prec emax),
  Binary.Bcompare prec emax x y =
  flt_ieee_compare prec emax (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax x y. reflexivity.
Qed.

Lemma cmp_of_comparison_eq_flt_rel_eval : forall prec emax c
  (x y : Binary.binary_float prec emax),
  cmp_of_comparison c (Binary.Bcompare prec emax x y) =
  flt_rel_eval prec emax (cc_to_rel c)
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax c x y.
  unfold cmp_of_comparison, flt_rel_eval, cc_to_rel.
  rewrite B2BSN_Bcompare.
  destruct (flt_ieee_compare prec emax (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y))
    as [[] |]; destruct c; reflexivity.
Qed.

Lemma B2BSN_Bconv : forall prec1 emax1 prec2 emax2
  (Hprec2 : 1 < prec2) (Hmax2 : prec2 < emax2)
  conv_nan md (x : Binary.binary_float prec1 emax1),
  Binary.B2BSN prec2 emax2
    (Bconv prec1 emax1 prec2 emax2
      (prec_gt_0_of_gt_1 prec2 Hprec2) (prec_lt_emax_of_lt prec2 emax2 Hmax2)
      conv_nan md x) =
  flt_conv prec1 emax1 prec2 emax2 Hprec2 Hmax2 md (Binary.B2BSN prec1 emax1 x).
Proof.
  intros prec1 emax1 prec2 emax2 Hprec2 Hmax2 conv_nan md
    [s | s | s pl H | s m e H]; simpl; try reflexivity.
  unfold Binary.binary_normalize.
  apply Binary.B2BSN_BSN2B'.
Qed.

Lemma B2BSN_BofZ : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) (n : Z),
  Binary.B2BSN prec emax
    (BofZ prec emax (prec_gt_0_of_gt_1 prec Hprec)
      (prec_lt_emax_of_lt prec emax Hmax) n) =
  flt_of_Z prec emax Hprec Hmax mode_NE n.
Proof.
  intros prec emax Hprec Hmax n.
  unfold BofZ, Binary.binary_normalize, flt_of_Z.
  apply Binary.B2BSN_BSN2B'.
Qed.

Lemma ZofB_eq_flt_trunc_to_Z : forall prec emax (x : Binary.binary_float prec emax),
  ZofB prec emax x = flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax [s | s | s pl H | s m e H]; try reflexivity.
  unfold flt_trunc_to_Z, Binary.B2BSN.
  rewrite flt_trunc_to_Z_mag_eq.
  unfold scaled_int_val, ZofB.
  destruct e as [| p | p].
  - f_equal. change (Z.leb 0 0) with true. rewrite Z.pow_0_r, Z.mul_1_r. destruct s; reflexivity.
  - f_equal. change (Z.leb 0 (Z.pos p)) with true.
    change (2 ^ Z.pos p) with (Z.pow_pos 2 p).
    destruct s; unfold Zaux.cond_Zopp; lia.
  - destruct s; reflexivity.
Qed.

Lemma ZofB_range_spec : forall prec emax (x : Binary.binary_float prec emax) zmin zmax z,
  ZofB_range prec emax x zmin zmax = Some z <->
  (flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x) = Some z /\ zmin <= z <= zmax).
Proof.
  intros prec emax x zmin zmax z.
  unfold ZofB_range.
  rewrite ZofB_eq_flt_trunc_to_Z.
  destruct (flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x)) as [z0|].
  - destruct (Z.leb_spec zmin z0) as [Hlo | Hlo];
    destruct (Z.leb_spec z0 zmax) as [Hhi | Hhi]; simpl;
      split; intro Hz; try discriminate; try (inversion Hz; subst; split; [reflexivity | lia]);
      destruct Hz as [Heq Hrng]; inversion Heq; subst; try lia; reflexivity.
  - split; [discriminate | intros [H _]; discriminate].
Qed.

(** ========================================================================= *)
(** Part 4: Quiet NaN payloads matching CompCert x86-64 [Archi.v]             *)
(** ========================================================================= *)

(** IEEE-754 binary64 canonical quiet NaN payload: bit 51 set ([2^51]),
    [digits2_pos = 52 < 53] (CompCert [Archi.default_nan_64 = (true, 2^51)]). *)

Definition default_nan_pl_64 : positive := 2251799813685248%positive.

Lemma default_nan_pl_64_valid :
  Binary.nan_pl (prec_of Double) default_nan_pl_64 = true.
Proof. reflexivity. Qed.

Definition default_nan_64 :
  { x : Binary.binary_float (prec_of Double) (emax_of Double) |
    Binary.is_nan (prec_of Double) (emax_of Double) x = true } :=
  exist _ (Binary.B754_nan (prec_of Double) (emax_of Double)
             true default_nan_pl_64 default_nan_pl_64_valid) eq_refl.

(** IEEE-754 binary32 canonical quiet NaN payload: bit 22 set ([2^22]),
    [digits2_pos = 23 < 24] (CompCert [Archi.default_nan_32 = (true, 2^22)]). *)

Definition default_nan_pl_32 : positive := 4194304%positive.

Lemma default_nan_pl_32_valid :
  Binary.nan_pl (prec_of Single) default_nan_pl_32 = true.
Proof. reflexivity. Qed.

Definition default_nan_32 :
  { x : Binary.binary_float (prec_of Single) (emax_of Single) |
    Binary.is_nan (prec_of Single) (emax_of Single) x = true } :=
  exist _ (Binary.B754_nan (prec_of Single) (emax_of Single)
             true default_nan_pl_32 default_nan_pl_32_valid) eq_refl.

Definition neg_nan_64 (x : Binary.binary_float (prec_of Double) (emax_of Double)) :
  { y : Binary.binary_float (prec_of Double) (emax_of Double) |
    Binary.is_nan (prec_of Double) (emax_of Double) y = true } :=
  match x with
  | Binary.B754_nan _ _ s pl H =>
      exist _ (Binary.B754_nan (prec_of Double) (emax_of Double) (negb s) pl H) eq_refl
  | _ => default_nan_64
  end.

Definition abs_nan_64 (x : Binary.binary_float (prec_of Double) (emax_of Double)) :
  { y : Binary.binary_float (prec_of Double) (emax_of Double) |
    Binary.is_nan (prec_of Double) (emax_of Double) y = true } :=
  match x with
  | Binary.B754_nan _ _ _ pl H =>
      exist _ (Binary.B754_nan (prec_of Double) (emax_of Double) false pl H) eq_refl
  | _ => default_nan_64
  end.

Definition binop_nan_64
  (x y : Binary.binary_float (prec_of Double) (emax_of Double)) :
  { z : Binary.binary_float (prec_of Double) (emax_of Double) |
    Binary.is_nan (prec_of Double) (emax_of Double) z = true } :=
  match x, y with
  | Binary.B754_nan _ _ s pl H, _ =>
      exist _ (Binary.B754_nan (prec_of Double) (emax_of Double) s pl H) eq_refl
  | _, Binary.B754_nan _ _ s pl H =>
      exist _ (Binary.B754_nan (prec_of Double) (emax_of Double) s pl H) eq_refl
  | _, _ => default_nan_64
  end.

Definition neg_nan_32 (x : Binary.binary_float (prec_of Single) (emax_of Single)) :
  { y : Binary.binary_float (prec_of Single) (emax_of Single) |
    Binary.is_nan (prec_of Single) (emax_of Single) y = true } :=
  match x with
  | Binary.B754_nan _ _ s pl H =>
      exist _ (Binary.B754_nan (prec_of Single) (emax_of Single) (negb s) pl H) eq_refl
  | _ => default_nan_32
  end.

Definition abs_nan_32 (x : Binary.binary_float (prec_of Single) (emax_of Single)) :
  { y : Binary.binary_float (prec_of Single) (emax_of Single) |
    Binary.is_nan (prec_of Single) (emax_of Single) y = true } :=
  match x with
  | Binary.B754_nan _ _ _ pl H =>
      exist _ (Binary.B754_nan (prec_of Single) (emax_of Single) false pl H) eq_refl
  | _ => default_nan_32
  end.

Definition binop_nan_32
  (x y : Binary.binary_float (prec_of Single) (emax_of Single)) :
  { z : Binary.binary_float (prec_of Single) (emax_of Single) |
    Binary.is_nan (prec_of Single) (emax_of Single) z = true } :=
  match x, y with
  | Binary.B754_nan _ _ s pl H, _ =>
      exist _ (Binary.B754_nan (prec_of Single) (emax_of Single) s pl H) eq_refl
  | _, Binary.B754_nan _ _ s pl H =>
      exist _ (Binary.B754_nan (prec_of Single) (emax_of Single) s pl H) eq_refl
  | _, _ => default_nan_32
  end.

Definition conv_nan_32_to_64 (_ : bool) (_ : positive) :
  { z : Binary.binary_float (prec_of Double) (emax_of Double) |
    Binary.is_nan (prec_of Double) (emax_of Double) z = true } :=
  default_nan_64.

Definition conv_nan_64_to_32 (_ : bool) (_ : positive) :
  { z : Binary.binary_float (prec_of Single) (emax_of Single) |
    Binary.is_nan (prec_of Single) (emax_of Single) z = true } :=
  default_nan_32.

(** ========================================================================= *)
(** Part 5: CompCert 3.17 [Float] (binary64) and [Float32] (binary32) modules *)
(** ========================================================================= *)

Definition float : Type := Binary.binary_float (prec_of Double) (emax_of Double).
Definition float32 : Type := Binary.binary_float (prec_of Single) (emax_of Single).

Module Float.
  Definition prec : Z := prec_of Double.
  Definition emax : Z := emax_of Double.

  Definition neg (f : float) : float :=
    Binary.Bopp prec emax neg_nan_64 f.

  Definition abs (f : float) : float :=
    Binary.Babs prec emax abs_nan_64 f.

  Definition add (f1 f2 : float) : float :=
    @Binary.Bplus prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      binop_nan_64 mode_NE f1 f2.

  Definition sub (f1 f2 : float) : float :=
    @Binary.Bminus prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      binop_nan_64 mode_NE f1 f2.

  Definition mul (f1 f2 : float) : float :=
    @Binary.Bmult prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      binop_nan_64 mode_NE f1 f2.

  Definition div (f1 f2 : float) : float :=
    @Binary.Bdiv prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      binop_nan_64 mode_NE f1 f2.

  Definition cmp (c : cc_comparison) (f1 f2 : float) : bool :=
    cmp_of_comparison c (Binary.Bcompare prec emax f1 f2).

  Definition of_single (f : float32) : float :=
    Bconv (prec_of Single) (emax_of Single) prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      conv_nan_32_to_64 mode_NE f.

  Definition to_single (f : float) : float32 :=
    Bconv prec emax (prec_of Single) (emax_of Single)
      (prec_gt_0_of_gt_1 (prec_of Single) (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt (prec_of Single) (emax_of Single) (prec_of_lt_emax Single))
      conv_nan_64_to_32 mode_NE f.

  Definition of_int (n : Int.int) : float :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      (Int.signed n).

  Definition of_intu (n : Int.int) : float :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      (Int.unsigned n).

  Definition of_long (n : Int64.int) : float :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      (Int64.signed n).

  Definition of_longu (n : Int64.int) : float :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Double))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Double))
      (Int64.unsigned n).

  Definition to_int (f : float) : option Int.int :=
    option_map Int.repr (ZofB_range prec emax f Int.min_signed Int.max_signed).

  Definition to_intu (f : float) : option Int.int :=
    option_map Int.repr (ZofB_range prec emax f 0 Int.max_unsigned).

  Definition to_long (f : float) : option Int64.int :=
    option_map Int64.repr (ZofB_range prec emax f Int64.min_signed Int64.max_signed).

  Definition to_longu (f : float) : option Int64.int :=
    option_map Int64.repr (ZofB_range prec emax f 0 Int64.max_unsigned).
End Float.

Module Float32.
  Definition prec : Z := prec_of Single.
  Definition emax : Z := emax_of Single.

  Definition neg (f : float32) : float32 :=
    Binary.Bopp prec emax neg_nan_32 f.

  Definition abs (f : float32) : float32 :=
    Binary.Babs prec emax abs_nan_32 f.

  Definition add (f1 f2 : float32) : float32 :=
    @Binary.Bplus prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      binop_nan_32 mode_NE f1 f2.

  Definition sub (f1 f2 : float32) : float32 :=
    @Binary.Bminus prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      binop_nan_32 mode_NE f1 f2.

  Definition mul (f1 f2 : float32) : float32 :=
    @Binary.Bmult prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      binop_nan_32 mode_NE f1 f2.

  Definition div (f1 f2 : float32) : float32 :=
    @Binary.Bdiv prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      binop_nan_32 mode_NE f1 f2.

  Definition cmp (c : cc_comparison) (f1 f2 : float32) : bool :=
    cmp_of_comparison c (Binary.Bcompare prec emax f1 f2).

  Definition of_double (f : float) : float32 :=
    Float.to_single f.

  Definition to_double (f : float32) : float :=
    Float.of_single f.

  Definition of_int (n : Int.int) : float32 :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      (Int.signed n).

  Definition of_intu (n : Int.int) : float32 :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      (Int.unsigned n).

  Definition of_long (n : Int64.int) : float32 :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      (Int64.signed n).

  Definition of_longu (n : Int64.int) : float32 :=
    BofZ prec emax
      (prec_gt_0_of_gt_1 prec (prec_of_gt_1 Single))
      (prec_lt_emax_of_lt prec emax (prec_of_lt_emax Single))
      (Int64.unsigned n).

  Definition to_int (f : float32) : option Int.int :=
    option_map Int.repr (ZofB_range prec emax f Int.min_signed Int.max_signed).

  Definition to_intu (f : float32) : option Int.int :=
    option_map Int.repr (ZofB_range prec emax f 0 Int.max_unsigned).

  Definition to_long (f : float32) : option Int64.int :=
    option_map Int64.repr (ZofB_range prec emax f Int64.min_signed Int64.max_signed).

  Definition to_longu (f : float32) : option Int64.int :=
    option_map Int64.repr (ZofB_range prec emax f 0 Int64.max_unsigned).
End Float32.

(** ========================================================================= *)
(** Part 6: Concrete [Float] and [Float32] [B2BSN] homomorphism lemmas        *)
(** ========================================================================= *)

Lemma Float_neg_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.neg x) =
  flt_neg (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. apply B2BSN_Bopp. Qed.

Lemma Float_abs_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.abs x) =
  flt_abs (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. apply B2BSN_Babs. Qed.

Lemma Float_add_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.add x y) =
  flt_add (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. apply B2BSN_Bplus. Qed.

Lemma Float_sub_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.sub x y) =
  flt_sub (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. apply B2BSN_Bminus. Qed.

Lemma Float_mul_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.mul x y) =
  flt_mul (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. apply B2BSN_Bmult. Qed.

Lemma Float_div_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.div x y) =
  flt_div (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. apply B2BSN_Bdiv. Qed.

Lemma Float_cmp_B2BSN : forall c (x y : float),
  Float.cmp c x y =
  flt_rel_eval (prec_of Double) (emax_of Double) (cc_to_rel c)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros c x y. apply cmp_of_comparison_eq_flt_rel_eval. Qed.

Lemma Float_of_single_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_single x) =
  flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. apply B2BSN_Bconv. Qed.

Lemma Float_to_single_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float.to_single x) =
  flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. apply B2BSN_Bconv. Qed.

Lemma Float_of_int_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_int n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.signed n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float_of_intu_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_intu n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.unsigned n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float_of_long_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_long n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int64.signed n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float_of_longu_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_longu n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int64.unsigned n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float_to_int_spec : forall (x : float) (n : Int.int),
  Float.to_int x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int.signed n) /\
  Int.min_signed <= Int.signed n <= Int.max_signed.
Proof.
  intros x n H.
  unfold Float.to_int in H.
  destruct (ZofB_range Float.prec Float.emax x Int.min_signed Int.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int.signed, Int.repr.
  rewrite cc_signed_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float_to_intu_spec : forall (x : float) (n : Int.int),
  Float.to_intu x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int.unsigned n) /\
  0 <= Int.unsigned n <= Int.max_unsigned.
Proof.
  intros x n H.
  unfold Float.to_intu in H.
  destruct (ZofB_range Float.prec Float.emax x 0 Int.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int.unsigned, Int.repr.
  rewrite cc_unsigned_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float_to_long_spec : forall (x : float) (n : Int64.int),
  Float.to_long x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int64.signed n) /\
  Int64.min_signed <= Int64.signed n <= Int64.max_signed.
Proof.
  intros x n H.
  unfold Float.to_long in H.
  destruct (ZofB_range Float.prec Float.emax x Int64.min_signed Int64.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int64.signed, Int64.repr.
  rewrite cc_signed_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float_to_longu_spec : forall (x : float) (n : Int64.int),
  Float.to_longu x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int64.unsigned n) /\
  0 <= Int64.unsigned n <= Int64.max_unsigned.
Proof.
  intros x n H.
  unfold Float.to_longu in H.
  destruct (ZofB_range Float.prec Float.emax x 0 Int64.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int64.unsigned, Int64.repr.
  rewrite cc_unsigned_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float32_neg_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.neg x) =
  flt_neg (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. apply B2BSN_Bopp. Qed.

Lemma Float32_abs_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.abs x) =
  flt_abs (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. apply B2BSN_Babs. Qed.

Lemma Float32_add_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.add x y) =
  flt_add (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. apply B2BSN_Bplus. Qed.

Lemma Float32_sub_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.sub x y) =
  flt_sub (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. apply B2BSN_Bminus. Qed.

Lemma Float32_mul_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.mul x y) =
  flt_mul (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. apply B2BSN_Bmult. Qed.

Lemma Float32_div_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.div x y) =
  flt_div (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. apply B2BSN_Bdiv. Qed.

Lemma Float32_cmp_B2BSN : forall c (x y : float32),
  Float32.cmp c x y =
  flt_rel_eval (prec_of Single) (emax_of Single) (cc_to_rel c)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros c x y. apply cmp_of_comparison_eq_flt_rel_eval. Qed.

Lemma Float32_of_double_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_double x) =
  flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. apply Float_to_single_B2BSN. Qed.

Lemma Float32_to_double_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float32.to_double x) =
  flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. apply Float_of_single_B2BSN. Qed.

Lemma Float32_of_int_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_int n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.signed n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float32_of_intu_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_intu n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.unsigned n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float32_of_long_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_long n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int64.signed n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float32_of_longu_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_longu n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int64.unsigned n).
Proof. intro n. apply B2BSN_BofZ. Qed.

Lemma Float32_to_int_spec : forall (x : float32) (n : Int.int),
  Float32.to_int x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int.signed n) /\
  Int.min_signed <= Int.signed n <= Int.max_signed.
Proof.
  intros x n H.
  unfold Float32.to_int in H.
  destruct (ZofB_range Float32.prec Float32.emax x Int.min_signed Int.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int.signed, Int.repr.
  rewrite cc_signed_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float32_to_intu_spec : forall (x : float32) (n : Int.int),
  Float32.to_intu x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int.unsigned n) /\
  0 <= Int.unsigned n <= Int.max_unsigned.
Proof.
  intros x n H.
  unfold Float32.to_intu in H.
  destruct (ZofB_range Float32.prec Float32.emax x 0 Int.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int.unsigned, Int.repr.
  rewrite cc_unsigned_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float32_to_long_spec : forall (x : float32) (n : Int64.int),
  Float32.to_long x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int64.signed n) /\
  Int64.min_signed <= Int64.signed n <= Int64.max_signed.
Proof.
  intros x n H.
  unfold Float32.to_long in H.
  destruct (ZofB_range Float32.prec Float32.emax x Int64.min_signed Int64.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int64.signed, Int64.repr.
  rewrite cc_signed_repr by exact Hrng.
  split; assumption.
Qed.

Lemma Float32_to_longu_spec : forall (x : float32) (n : Int64.int),
  Float32.to_longu x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int64.unsigned n) /\
  0 <= Int64.unsigned n <= Int64.max_unsigned.
Proof.
  intros x n H.
  unfold Float32.to_longu in H.
  destruct (ZofB_range Float32.prec Float32.emax x 0 Int64.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  unfold Int64.unsigned, Int64.repr.
  rewrite cc_unsigned_repr by exact Hrng.
  split; assumption.
Qed.
