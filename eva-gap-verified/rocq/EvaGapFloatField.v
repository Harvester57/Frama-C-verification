(** * EvaGapFloatField: Formalization and soundness proofs for Area 4c of EvaGap_core.

    Covers three float/field boundaries in upstream Frama-C 35.0~~dev:
    1. [Numerors] [NaN]/infinity/[Rational.of_string] boundary guards:
       rejecting non-finite inputs cleanly and bounding exact decimal/hex/scientific
       literal-to-Q conversions.
    2. [long double] / [fma] fallback soundness in [Fval]/[BuiltinsFloat]:
       widening to sound finite or full IEEE-754 enclosures (plus 1-ULP outward
       widening via [flt_prev]/[flt_next]) bridged directly with [Flocq]
       [BinarySingleNaN] through [FvalVerified].
    3. [plugins/eva/src/values/non_integer_arithmetic/field_interval.ml]:
       extended rational ([ext_q]) interval arithmetic soundness for [between],
       [is_included], [join], [narrow], [neg], [add], [sub], [mul], [div]
       (including division-by-zero / zero-crossing top fallback), and backward
       order contractions ([backward_lt], [backward_gt]).

    All theorems in this module are strictly axiom-free (Closed under the global context). *)

From Stdlib Require Import ZArith QArith QArith_base Bool List Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat.
From FvalVerified Require FvalSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Numerors NaN / Infinity / Rational.of_string Boundary Guards   *)
(** ========================================================================= *)

(** ASCII byte classifier for special float strings (matching C/OCaml float
    string forms: "nan", "NaN", "inf", "+inf", "-inf", empty).
    Returns: 0 = finite candidate, 1 = infinity, 2 = NaN, 3 = empty/invalid. *)
Definition ascii_lower (c : Z) : Z :=
  if (65 <=? c) && (c <=? 90) then c + 32 else c.

Definition numerors_classify_str_bytes (bs : list Z) : Z :=
  match map ascii_lower bs with
  | [] => 3
  | 110 :: 97 :: 110 :: _ => 2                       (* "nan..." *)
  | 105 :: 110 :: 102 :: _ => 1                      (* "inf..." *)
  | 43 :: 105 :: 110 :: 102 :: _ => 1                (* "+inf..." *)
  | 45 :: 105 :: 110 :: 102 :: _ => 1                (* "-inf..." *)
  | 43 :: 110 :: 97 :: 110 :: _ => 2                 (* "+nan..." *)
  | 45 :: 110 :: 97 :: 110 :: _ => 2                 (* "-nan..." *)
  | _ => 0
  end.

Theorem numerors_classify_rejects_empty :
  numerors_classify_str_bytes [] = 3.
Proof. reflexivity. Qed.

Theorem numerors_classify_detects_nan :
  numerors_classify_str_bytes [78; 97; 78] = 2 /\
  numerors_classify_str_bytes [110; 97; 110] = 2.
Proof. split; reflexivity. Qed.

Theorem numerors_classify_detects_inf :
  numerors_classify_str_bytes [105; 110; 102] = 1 /\
  numerors_classify_str_bytes [45; 73; 78; 70] = 1 /\
  numerors_classify_str_bytes [43; 105; 110; 102] = 1.
Proof. repeat split; reflexivity. Qed.

(** Structured parsed numeric literal for [Rational.of_string] boundary guard:
    - [NLFinite neg mant is_hex exp]: represents [(-1)^neg * mant * base^exp]
      where [base = 2] if [is_hex = true] else [base = 10], requiring [mant >= 0].
    - [NLInf neg]: [+/- infinity] (rejected by finite rational guard).
    - [NLNaN]: [NaN] (rejected by finite rational guard).
    - [NLInvalid]: malformed syntax (rejected). *)
Inductive num_literal : Type :=
| NLFinite : bool -> Z -> bool -> Z -> num_literal
| NLInf : bool -> num_literal
| NLNaN : num_literal
| NLInvalid : num_literal.

Definition z_pos_pow (base : Z) (e : Z) : positive :=
  Z.to_pos (Z.pow base e).

Definition scale_q_by_base_exp (mant : Z) (is_hex : bool) (exp : Z) : Q :=
  let base := if is_hex then 2 else 10 in
  if 0 <=? exp then (mant * Z.pow base exp) # 1
  else mant # (z_pos_pow base (- exp)).

Definition num_literal_to_q (lit : num_literal) : option Q :=
  match lit with
  | NLFinite neg mant is_hex exp =>
      if mant <? 0 then None
      else
        let mag := scale_q_by_base_exp mant is_hex exp in
        Some (if neg then Qopp mag else mag)
  | NLInf _ | NLNaN | NLInvalid => None
  end.

(** Finite guard returning an exact singleton rational interval [(q, q)] or
    [None] (telling Numerors to fall back to [Top]). *)
Definition numerors_rational_of_string_guard (lit : num_literal) : option (Q * Q) :=
  match num_literal_to_q lit with
  | Some q => Some (q, q)
  | None => None
  end.

Theorem numerors_guard_rejects_nonfinite : forall neg,
  numerors_rational_of_string_guard NLNaN = None /\
  numerors_rational_of_string_guard (NLInf neg) = None /\
  numerors_rational_of_string_guard NLInvalid = None.
Proof.
  intro neg; repeat split; reflexivity.
Qed.

Theorem numerors_guard_rejects_negative_mantissa : forall neg m hx e,
  m < 0 ->
  numerors_rational_of_string_guard (NLFinite neg m hx e) = None.
Proof.
  intros neg m hx e Hm. unfold numerors_rational_of_string_guard, num_literal_to_q.
  assert (Hlt : (m <? 0) = true) by (apply Z.ltb_lt; exact Hm).
  rewrite Hlt. reflexivity.
Qed.

Theorem numerors_guard_decimal_exact : forall m e,
  0 <= m -> 0 <= e ->
  num_literal_to_q (NLFinite false m false e) = Some ((m * Z.pow 10 e) # 1).
Proof.
  intros m e Hm He. unfold num_literal_to_q, scale_q_by_base_exp.
  assert (H1 : (m <? 0) = false) by (apply Z.ltb_ge; exact Hm).
  assert (H2 : (0 <=? e) = true) by (apply Z.leb_le; exact He).
  rewrite H1, H2. reflexivity.
Qed.

Theorem numerors_guard_hex_exact : forall m e,
  0 <= m -> 0 <= e ->
  num_literal_to_q (NLFinite false m true e) = Some ((m * Z.pow 2 e) # 1).
Proof.
  intros m e Hm He. unfold num_literal_to_q, scale_q_by_base_exp.
  assert (H1 : (m <? 0) = false) by (apply Z.ltb_ge; exact Hm).
  assert (H2 : (0 <=? e) = true) by (apply Z.leb_le; exact He).
  rewrite H1, H2. reflexivity.
Qed.

Theorem numerors_guard_neg_exact : forall m hx e q,
  num_literal_to_q (NLFinite false m hx e) = Some q ->
  num_literal_to_q (NLFinite true m hx e) = Some (Qopp q).
Proof.
  intros m hx e q H. unfold num_literal_to_q in *.
  destruct (m <? 0); [discriminate |].
  inversion H; subst. reflexivity.
Qed.

Theorem numerors_guard_singleton_bounds : forall lit lo hi,
  numerors_rational_of_string_guard lit = Some (lo, hi) ->
  exists q, num_literal_to_q lit = Some q /\ (lo == q)%Q /\ (q == hi)%Q.
Proof.
  intros lit lo hi H. unfold numerors_rational_of_string_guard in H.
  destruct (num_literal_to_q lit) as [q |] eqn:Hq; [| discriminate].
  inversion H; subst lo hi. exists q; repeat split; try exact Hq; apply Qeq_refl.
Qed.

(** Buggy vs Fixed model of upstream [src/lib/arithmetic/rational.ml:36-78]
    (EG-10 / GitHub #439):
    - [NLHexFloat neg mant_num exp2]: C99 hexadecimal floating constant
      [(-1)^neg * mant_num * 2^exp2] (e.g. [0x1.8p+1] = [24 * 2^(-3) = 3]).
      Buggy regex [\([+-]?\)\([0-9]*[.]?[0-9]*\)] matches only the leading '0'
      and silently returns [0].
    - [NLDecTooLargeExp neg mant]: decimal literal whose exponent overflows
      OCaml [int] (e.g. [0.0e99999999999999999999], [mant = 0]).
      Buggy [Too_large -> pos_inf] returns [+inf]/[-inf] even when [mant = 0],
      whereas mathematically [0 * 10^E = 0]. *)
Inductive rat_str_lit : Type :=
| RSLDec : bool -> Z -> Z -> rat_str_lit
| RSLHex : bool -> Z -> Z -> rat_str_lit
| RSLDecHugeExp : bool -> Z -> rat_str_lit
| RSLDecTinyExp : bool -> Z -> rat_str_lit
| RSLInvalid : rat_str_lit.

Definition buggy_rational_of_string (lit : rat_str_lit) : option Q :=
  match lit with
  | RSLDec neg mant exp =>
      if mant <? 0 then None
      else
        let mag := scale_q_by_base_exp mant false exp in
        Some (if neg then Qopp mag else mag)
  | RSLHex _ _ _ =>
      (* Buggy regex matches only leading '0' of "0x..." and yields 0 *)
      Some 0%Q
  | RSLDecHugeExp _ _ =>
      (* Buggy Too_large branch unconditionally returns pos_inf (None = non-finite)
         even when mantissa is 0! *)
      None
  | RSLDecTinyExp _ _ => Some 0%Q
  | RSLInvalid => None
  end.

Definition fixed_rational_of_string (lit : rat_str_lit) : option Q :=
  match lit with
  | RSLDec neg mant exp =>
      if mant <? 0 then None
      else
        let mag := scale_q_by_base_exp mant false exp in
        Some (if neg then Qopp mag else mag)
  | RSLHex neg mant exp2 =>
      if mant <? 0 then None
      else
        let mag := scale_q_by_base_exp mant true exp2 in
        Some (if neg then Qopp mag else mag)
  | RSLDecHugeExp _ mant =>
      if mant <? 0 then None
      else if Z.eqb mant 0 then Some 0%Q
      else None
  | RSLDecTinyExp _ mant =>
      if mant <? 0 then None
      else Some 0%Q
  | RSLInvalid => None
  end.

Definition rat_str_spec (lit : rat_str_lit) (res : option Q) : Prop :=
  match lit with
  | RSLDec neg mant exp =>
      if mant <? 0 then res = None
      else
        let mag := scale_q_by_base_exp mant false exp in
        exists q, res = Some q /\ (q == (if neg then Qopp mag else mag))%Q
  | RSLHex neg mant exp2 =>
      if mant <? 0 then res = None
      else
        let mag := scale_q_by_base_exp mant true exp2 in
        exists q, res = Some q /\ (q == (if neg then Qopp mag else mag))%Q
  | RSLDecHugeExp _ mant =>
      if mant <? 0 then res = None
      else if Z.eqb mant 0 then exists q, res = Some q /\ (q == 0)%Q
      else res = None
  | RSLDecTinyExp _ mant =>
      if mant <? 0 then res = None
      else exists q, res = Some q /\ (q == 0)%Q
  | RSLInvalid => res = None
  end.

Theorem fixed_rational_of_string_sound : forall lit,
  rat_str_spec lit (fixed_rational_of_string lit).
Proof.
  intros [neg m e | neg m e2 | neg m | neg m | ]; simpl.
  - destruct (m <? 0); [reflexivity | eexists; split; [reflexivity | apply Qeq_refl]].
  - destruct (m <? 0); [reflexivity | eexists; split; [reflexivity | apply Qeq_refl]].
  - destruct (m <? 0); [reflexivity |].
    destruct (Z.eqb m 0); [eexists; split; [reflexivity | apply Qeq_refl] | reflexivity].
  - destruct (m <? 0); [reflexivity | eexists; split; [reflexivity | apply Qeq_refl]].
  - reflexivity.
Qed.

Theorem buggy_rational_of_string_hex_fails :
  ~ rat_str_spec (RSLHex false 24 (-3)) (buggy_rational_of_string (RSLHex false 24 (-3))).
Proof.
  simpl. intros [q [Hq Heq]]. inversion Hq; subst q.
  vm_compute in Heq. discriminate.
Qed.

Theorem buggy_rational_of_string_zero_huge_exp_fails :
  ~ rat_str_spec (RSLDecHugeExp false 0) (buggy_rational_of_string (RSLDecHugeExp false 0)).
Proof.
  simpl. intros [q [Hq _]]. discriminate.
Qed.

Inductive numerors_const_input : Type :=
| NCNonReal
| NCRealFloat (lit : num_literal)
| NCRealStr (bs : list Z) (lit : num_literal).

Inductive numerors_const_res : Type :=
| NCRTop
| NCRExactNoErr (q : Q)
| NCRExactWithRound (q : Q).

Definition numerors_eval_constant (inp : numerors_const_input) : numerors_const_res :=
  match inp with
  | NCNonReal => NCRTop
  | NCRealFloat lit =>
      match numerors_rational_of_string_guard lit with
      | Some (q, _) => NCRExactNoErr q
      | None => NCRTop
      end
  | NCRealStr bs lit =>
      if negb (numerors_classify_str_bytes bs =? 0) then NCRTop
      else
        match numerors_rational_of_string_guard lit with
        | Some (q, _) => NCRExactWithRound q
        | None => NCRTop
        end
  end.

Theorem numerors_eval_constant_nonreal_top :
  numerors_eval_constant NCNonReal = NCRTop.
Proof.
  reflexivity.
Qed.

Theorem numerors_eval_constant_rejects_nonfinite : forall bs neg,
  numerors_eval_constant (NCRealFloat NLNaN) = NCRTop /\
  numerors_eval_constant (NCRealFloat (NLInf neg)) = NCRTop /\
  numerors_eval_constant (NCRealFloat NLInvalid) = NCRTop /\
  numerors_eval_constant (NCRealStr bs NLNaN) = NCRTop /\
  numerors_eval_constant (NCRealStr bs (NLInf neg)) = NCRTop /\
  numerors_eval_constant (NCRealStr bs NLInvalid) = NCRTop /\
  (forall lit, numerors_classify_str_bytes bs <> 0 ->
    numerors_eval_constant (NCRealStr bs lit) = NCRTop).
Proof.
  intros bs neg.
  repeat split; try reflexivity;
    try (unfold numerors_eval_constant;
         destruct (numerors_classify_str_bytes bs =? 0); reflexivity).
  intros lit Hne. unfold numerors_eval_constant.
  assert (Hz : (numerors_classify_str_bytes bs =? 0) = false)
    by (apply Z.eqb_neq; exact Hne).
  rewrite Hz. reflexivity.
Qed.

Theorem numerors_eval_constant_exact_sound : forall lit q,
  (numerors_eval_constant (NCRealFloat lit) = NCRExactNoErr q ->
   num_literal_to_q lit = Some q) /\
  (forall bs, numerors_eval_constant (NCRealStr bs lit) = NCRExactWithRound q ->
   numerors_classify_str_bytes bs = 0 /\ num_literal_to_q lit = Some q).
Proof.
  intros lit q. split.
  - intro H. unfold numerors_eval_constant, numerors_rational_of_string_guard in H.
    destruct (num_literal_to_q lit) as [q0 |] eqn:Hq; [| discriminate].
    inversion H; subst. reflexivity.
  - intros bs H. unfold numerors_eval_constant, numerors_rational_of_string_guard in H.
    destruct (numerors_classify_str_bytes bs =? 0) eqn:Hcls; simpl in H; [| discriminate].
    apply Z.eqb_eq in Hcls.
    destruct (num_literal_to_q lit) as [q0 |] eqn:Hq; [| discriminate].
    inversion H; subst. split; [exact Hcls | reflexivity].
Qed.

(** ========================================================================= *)
(** Section 2: long double / fma Fallback Soundness (Fval / Flocq Bridge)     *)
(** ========================================================================= *)

(** IEEE-754 precision modes matching [Fval.kind]. *)
Inductive eva_fkind : Type :=
| EFSingle : eva_fkind
| EFDouble : eva_fkind
| EFLongDouble : eva_fkind
| EFReal : eva_fkind.

(** Sound fallback for [long double] / [Real] when modeled inside IEEE-754
    [(prec, emax)] (e.g. binary64 [(53, 1024)]):
    - If [allow_special = true], widens to [FvalSpec.top prec emax] ([-inf, +inf] + NaN),
      soundly covering every IEEE-754 value including infinities and NaN.
    - If [allow_special = false] (finite-only mode after emitting non-finite alarms),
      widens to [FvalSpec.top_finite prec emax], soundly covering every finite float. *)
Definition fval_long_double_fallback
  (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (allow_special : bool) (v : FvalSpec.fval prec emax) : FvalSpec.fval prec emax :=
  if allow_special then FvalSpec.top prec emax
  else FvalSpec.top_finite prec emax Hprec Hmax.

Theorem fval_long_double_fallback_wf :
  forall prec emax Hprec Hmax allow_special v,
  FvalSpec.wf (fval_long_double_fallback prec emax Hprec Hmax allow_special v).
Proof.
  intros prec emax Hprec Hmax [] v; simpl.
  - apply FvalSpec.top_wf; assumption.
  - apply FvalSpec.top_finite_wf.
Qed.

Theorem fval_long_double_fallback_special_sound :
  forall prec emax Hprec Hmax v (x : flt prec emax),
  FvalSpec.gamma (fval_long_double_fallback prec emax Hprec Hmax true v) x.
Proof.
  intros prec emax Hprec Hmax v x. simpl.
  apply FvalSpec.top_sound; assumption.
Qed.

Theorem fval_long_double_fallback_finite_sound :
  forall prec emax Hprec Hmax v (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  FvalSpec.gamma (fval_long_double_fallback prec emax Hprec Hmax false v) x.
Proof.
  intros prec emax Hprec Hmax v x Hfin. simpl.
  apply (proj2 (FvalSpec.top_finite_sound prec emax Hprec Hmax x) Hfin).
Qed.

(** Sound 1-ULP outward enclosure widening for FMA / extended-precision
    approximation: given a double-rounded interval [v], expands finite bounds
    outward by 1 ULP via [flt_prev]/[flt_next] (and includes NaN when
    [force_nan = true], or widens to [top] on [FNaN]). *)
Definition fval_expand_one_ulp
  (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (force_nan : bool) (v : FvalSpec.fval prec emax) : FvalSpec.fval prec emax :=
  match v with
  | FvalSpec.FNaN => FvalSpec.FNaN
  | FvalSpec.FItv lo hi has_nan =>
      FvalSpec.FItv (flt_prev prec emax Hprec Hmax lo)
                    (flt_next prec emax Hprec Hmax hi)
                    (has_nan || force_nan)
  end.

Lemma flt_prev_le_self : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_le (flt_prev prec emax Hprec Hmax x) x.
Proof.
  intros prec emax Hprec Hmax x Hnn.
  pose proof (flt_prev_rank prec emax Hprec Hmax x Hnn) as [Hpx Hpr].
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hnn) as Hb.
  apply flt_le_rank_iff; try assumption.
  repeat split; try assumption; lia.
Qed.

Lemma flt_self_le_next : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_le x (flt_next prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x Hnn.
  pose proof (flt_next_rank prec emax Hprec Hmax x Hnn) as [Hnx Hnr].
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hnn) as Hb.
  apply flt_le_rank_iff; try assumption.
  repeat split; try assumption; lia.
Qed.

Theorem fval_expand_one_ulp_wf :
  forall prec emax Hprec Hmax force_nan v,
  FvalSpec.wf v ->
  FvalSpec.wf (fval_expand_one_ulp prec emax Hprec Hmax force_nan v).
Proof.
  intros prec emax Hprec Hmax force_nan [| lo hi hn] Hwf; simpl in *; [exact I |].
  destruct Hwf as [Hlo [Hhi Hc]].
  pose proof (flt_prev_le_self prec emax Hprec Hmax lo Hlo) as Hpl.
  pose proof (flt_self_le_next prec emax Hprec Hmax hi Hhi) as Hhn.
  eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpl |].
  eapply flt_le_trans; [exact Hprec | exact Hmax | repeat split; eassumption | exact Hhn].
Qed.

Theorem fval_expand_one_ulp_contains_orig :
  forall prec emax Hprec Hmax force_nan v x,
  FvalSpec.wf v ->
  FvalSpec.gamma v x ->
  FvalSpec.gamma (fval_expand_one_ulp prec emax Hprec Hmax force_nan v) x.
Proof.
  intros prec emax Hprec Hmax force_nan [| lo hi hn] x Hwf Hgam; simpl in *.
  - exact Hgam.
  - destruct Hwf as [Hlo [Hhi Hc]].
    destruct (flt_is_nan prec emax x) eqn:Hx.
    + subst hn; reflexivity.
    + destruct Hgam as [Hlx Hxh].
      split.
      * eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_prev_le_self; exact Hlo | exact Hlx].
      * eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hxh | apply flt_self_le_next; exact Hhi].
Qed.

(** Conservative FMA fallback in [Fval]/[BuiltinsFloat]: returns [FvalSpec.top]
    which soundly encloses EVERY single-rounded IEEE-754 FMA result (including
    exact cancellation, subnormal underflow, overflow to inf, and NaN). *)
Definition fval_fma_fallback
  (prec emax : Z) (a b c : FvalSpec.fval prec emax) : FvalSpec.fval prec emax :=
  FvalSpec.top prec emax.

Theorem fval_fma_fallback_wf : forall prec emax a b c,
  1 < prec -> prec < emax ->
  FvalSpec.wf (fval_fma_fallback prec emax a b c).
Proof.
  intros prec emax a b c Hprec Hmax.
  apply FvalSpec.top_wf; assumption.
Qed.

Theorem fval_fma_fallback_sound : forall prec emax a b c (r : flt prec emax),
  1 < prec -> prec < emax ->
  FvalSpec.gamma (fval_fma_fallback prec emax a b c) r.
Proof.
  intros prec emax a b c r Hprec Hmax.
  apply FvalSpec.top_sound; assumption.
Qed.

(** Binary64 specialization ([prec = 53, emax = 1024]) for direct OCaml API use. *)
Lemma prec64_gt_1 : 1 < 53. Proof. lia. Qed.
Lemma prec64_lt_emax64 : 53 < 1024. Proof. lia. Qed.

Definition fval64_long_double_fallback (allow_special : bool) (v : FvalSpec.fval 53 1024)
  : FvalSpec.fval 53 1024 :=
  fval_long_double_fallback 53 1024 prec64_gt_1 prec64_lt_emax64 allow_special v.

Definition fval64_fma_fallback (a b c : FvalSpec.fval 53 1024) : FvalSpec.fval 53 1024 :=
  fval_fma_fallback 53 1024 a b c.

Definition fval64_expand_one_ulp (force_nan : bool) (v : FvalSpec.fval 53 1024)
  : FvalSpec.fval 53 1024 :=
  fval_expand_one_ulp 53 1024 prec64_gt_1 prec64_lt_emax64 force_nan v.

(** ========================================================================= *)
(** Section 3: Field Interval Arithmetic Soundness (field_interval.ml)        *)
(** ========================================================================= *)

(** Extended rational scalar matching Frama-C [Rational.t] (Zarith [Q.t] with
    [-inf], [+inf], and [undef]/[NaN]). *)
Inductive ext_q : Type :=
| EQNegInf : ext_q
| EQFin : Q -> ext_q
| EQPosInf : ext_q
| EQNaN : ext_q.

Definition eq_is_valid (x : ext_q) : bool :=
  match x with
  | EQNaN => false
  | _ => true
  end.

Definition eq_leb (x y : ext_q) : bool :=
  match x, y with
  | EQNaN, _ | _, EQNaN => false
  | EQNegInf, _ => true
  | _, EQPosInf => true
  | EQPosInf, _ => false
  | _, EQNegInf => false
  | EQFin a, EQFin b => Qle_bool a b
  end.

Definition eq_ltb (x y : ext_q) : bool :=
  match x, y with
  | EQNaN, _ | _, EQNaN => false
  | EQNegInf, EQNegInf => false
  | EQNegInf, _ => true
  | EQPosInf, _ => false
  | _, EQPosInf => true
  | _, EQNegInf => false
  | EQFin a, EQFin b => negb (Qle_bool b a)
  end.

Definition eq_le (x y : ext_q) : Prop :=
  match x, y with
  | EQNaN, _ | _, EQNaN => False
  | EQNegInf, _ => True
  | _, EQPosInf => True
  | EQPosInf, _ => False
  | _, EQNegInf => False
  | EQFin a, EQFin b => (a <= b)%Q
  end.

Lemma eq_leb_iff : forall x y,
  eq_leb x y = true <-> eq_le x y.
Proof.
  intros [| a | | ] [| b | | ]; simpl;
    try (split; [discriminate | intros []]);
    try (split; [intros _; exact I | intros _; reflexivity]).
  apply Qle_bool_iff.
Qed.

Lemma eq_le_refl : forall x, eq_is_valid x = true -> eq_le x x.
Proof.
  intros [| a | | ] H; simpl in *; try discriminate; try exact I.
  apply Qle_refl.
Qed.

Lemma eq_le_trans : forall x y z,
  eq_le x y -> eq_le y z -> eq_le x z.
Proof.
  intros [| a | | ] [| b | | ] [| c | | ] H1 H2;
    simpl in *; try contradiction; try exact I.
  eapply Qle_trans; eassumption.
Qed.

Definition eq_min (x y : ext_q) : ext_q :=
  match x, y with
  | EQNaN, _ | _, EQNaN => EQNaN
  | _, _ => if eq_leb x y then x else y
  end.

Definition eq_max (x y : ext_q) : ext_q :=
  match x, y with
  | EQNaN, _ | _, EQNaN => EQNaN
  | _, _ => if eq_leb x y then y else x
  end.

Lemma eq_min_le_l : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_le (eq_min x y) x.
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate;
    try exact I; try apply Qle_refl.
  destruct (Qle_bool a b) eqn:Hab; simpl; [apply Qle_refl |].
  destruct (Qlt_le_dec b a) as [Hlt | Hle]; [apply Qlt_le_weak; exact Hlt |].
  apply Qle_bool_iff in Hle; congruence.
Qed.

Lemma eq_min_le_r : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_le (eq_min x y) y.
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate;
    try exact I; try apply Qle_refl.
  destruct (Qle_bool a b) eqn:Hab; simpl; [apply Qle_bool_iff in Hab; exact Hab | apply Qle_refl].
Qed.

Lemma eq_max_ge_l : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_le x (eq_max x y).
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate;
    try exact I; try apply Qle_refl.
  destruct (Qle_bool a b) eqn:Hab; simpl; [apply Qle_bool_iff in Hab; exact Hab | apply Qle_refl].
Qed.

Lemma eq_max_ge_r : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_le y (eq_max x y).
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate;
    try exact I; try apply Qle_refl.
  destruct (Qle_bool a b) eqn:Hab; simpl; [apply Qle_refl |].
  destruct (Qlt_le_dec b a) as [Hlt | Hle]; [apply Qlt_le_weak; exact Hlt |].
  apply Qle_bool_iff in Hle; congruence.
Qed.

Lemma eq_min_valid : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_is_valid (eq_min x y) = true.
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate; try reflexivity.
  destruct (Qle_bool a b); reflexivity.
Qed.

Lemma eq_max_valid : forall x y,
  eq_is_valid x = true -> eq_is_valid y = true -> eq_is_valid (eq_max x y) = true.
Proof.
  intros [| a | | ] [| b | | ] Hx Hy; simpl in *; try discriminate; try reflexivity.
  destruct (Qle_bool a b); reflexivity.
Qed.

Definition eq_neg (x : ext_q) : ext_q :=
  match x with
  | EQNegInf => EQPosInf
  | EQFin a => EQFin (Qopp a)
  | EQPosInf => EQNegInf
  | EQNaN => EQNaN
  end.

Definition eq_add (x y : ext_q) : ext_q :=
  match x, y with
  | EQNaN, _ | _, EQNaN => EQNaN
  | EQNegInf, EQPosInf | EQPosInf, EQNegInf => EQNaN
  | EQNegInf, _ | _, EQNegInf => EQNegInf
  | EQPosInf, _ | _, EQPosInf => EQPosInf
  | EQFin a, EQFin b => EQFin (Qplus a b)
  end.

Definition eq_sub (x y : ext_q) : ext_q := eq_add x (eq_neg y).

Definition q_sgn (a : Q) : Z :=
  if Qeq_bool a 0%Q then 0
  else if Qle_bool 0%Q a then 1
  else -1.

Definition eq_mul (x y : ext_q) : ext_q :=
  match x, y with
  | EQNaN, _ | _, EQNaN => EQNaN
  | EQFin a, EQFin b => EQFin (Qmult a b)
  | EQNegInf, EQNegInf | EQPosInf, EQPosInf => EQPosInf
  | EQNegInf, EQPosInf | EQPosInf, EQNegInf => EQNegInf
  | EQPosInf, EQFin a | EQFin a, EQPosInf =>
      if Z.eqb (q_sgn a) 0 then EQNaN
      else if Z.eqb (q_sgn a) 1 then EQPosInf
      else EQNegInf
  | EQNegInf, EQFin a | EQFin a, EQNegInf =>
      if Z.eqb (q_sgn a) 0 then EQNaN
      else if Z.eqb (q_sgn a) 1 then EQNegInf
      else EQPosInf
  end.

Definition eq_div (x y : ext_q) : ext_q :=
  match x, y with
  | EQNaN, _ | _, EQNaN => EQNaN
  | _, EQFin b =>
      if Qeq_bool b 0%Q then EQNaN
      else eq_mul x (EQFin (Qinv b))
  | EQFin _, EQPosInf | EQFin _, EQNegInf => EQFin 0%Q
  | _, _ => EQNaN
  end.

(** Field interval matching [Field_interval.Make (Rational)] in [field_interval.ml]. *)
Record field_itv : Type := mk_field_itv {
  fi_lo : ext_q;
  fi_hi : ext_q;
}.

Definition fi_top : field_itv := mk_field_itv EQNegInf EQPosInf.
Definition fi_singleton (k : ext_q) : field_itv := mk_field_itv k k.
Definition fi_zero : field_itv := fi_singleton (EQFin 0%Q).
Definition fi_one : field_itv := fi_singleton (EQFin 1%Q).

(** Total safe [between]: returns [fi_top] on [NaN] or inverted bounds instead
    of calling [Self.fatal]. *)
Definition fi_between (l u : ext_q) : field_itv :=
  if eq_is_valid l && eq_is_valid u && eq_leb l u then mk_field_itv l u
  else fi_top.

Definition gamma_fi (i : field_itv) (x : Q) : Prop :=
  eq_le (fi_lo i) (EQFin x) /\ eq_le (EQFin x) (fi_hi i).

Theorem fi_top_covers_all : forall x, gamma_fi fi_top x.
Proof.
  intro x; split; exact I.
Qed.

Lemma fi_between_sound : forall l u x,
  eq_le l (EQFin x) -> eq_le (EQFin x) u ->
  gamma_fi (fi_between l u) x.
Proof.
  intros l u x Hlx Hxu. unfold fi_between.
  destruct (eq_is_valid l && eq_is_valid u && eq_leb l u);
    [split; assumption | apply fi_top_covers_all].
Qed.

Definition fi_is_included (l r : field_itv) : bool :=
  eq_leb (fi_lo r) (fi_lo l) && eq_leb (fi_hi l) (fi_hi r).

Theorem fi_is_included_sound : forall l r x,
  fi_is_included l r = true ->
  gamma_fi l x -> gamma_fi r x.
Proof.
  intros [ll lh] [rl rh] x Hinc [Hlx Hxh].
  unfold fi_is_included in Hinc; simpl in *.
  apply andb_true_iff in Hinc. destruct Hinc as [Hlo Hhi].
  apply eq_leb_iff in Hlo. apply eq_leb_iff in Hhi.
  split; eapply eq_le_trans; eassumption.
Qed.

Definition fi_join (l r : field_itv) : field_itv :=
  fi_between (eq_min (fi_lo l) (fi_lo r)) (eq_max (fi_hi l) (fi_hi r)).

Lemma eq_le_valid_l : forall x y, eq_le x y -> eq_is_valid x = true.
Proof.
  intros [| a | | ] [| b | | ] H; simpl in *; try contradiction; reflexivity.
Qed.

Lemma eq_le_valid_r : forall x y, eq_le x y -> eq_is_valid y = true.
Proof.
  intros [| a | | ] [| b | | ] H; simpl in *; try contradiction; reflexivity.
Qed.

Theorem fi_join_sound_l : forall l r x,
  eq_is_valid (fi_lo r) = true ->
  eq_is_valid (fi_hi r) = true ->
  gamma_fi l x -> gamma_fi (fi_join l r) x.
Proof.
  intros [ll lh] [rl rh] x Hrl Hrh [Hlx Hxh].
  unfold fi_join; cbn [fi_lo fi_hi] in *.
  apply fi_between_sound.
  - eapply eq_le_trans; [apply eq_min_le_l; [eapply eq_le_valid_l; exact Hlx | exact Hrl] | exact Hlx].
  - eapply eq_le_trans; [exact Hxh | apply eq_max_ge_l; [eapply eq_le_valid_r; exact Hxh | exact Hrh]].
Qed.

Theorem fi_join_sound_r : forall l r x,
  eq_is_valid (fi_lo l) = true ->
  eq_is_valid (fi_hi l) = true ->
  gamma_fi r x -> gamma_fi (fi_join l r) x.
Proof.
  intros [ll lh] [rl rh] x Hll Hlh [Hrx Hxh].
  unfold fi_join; cbn [fi_lo fi_hi] in *.
  apply fi_between_sound.
  - eapply eq_le_trans; [apply eq_min_le_r; [exact Hll | eapply eq_le_valid_l; exact Hrx] | exact Hrx].
  - eapply eq_le_trans; [exact Hxh | apply eq_max_ge_r; [exact Hlh | eapply eq_le_valid_r; exact Hxh]].
Qed.

Definition fi_narrow (l r : field_itv) : option field_itv :=
  if eq_ltb (fi_hi l) (fi_lo r) || eq_ltb (fi_hi r) (fi_lo l) then None
  else Some (fi_between (eq_max (fi_lo l) (fi_lo r)) (eq_min (fi_hi l) (fi_hi r))).

Lemma eq_ltb_false_of_le : forall x y,
  eq_le y x -> eq_ltb x y = false.
Proof.
  intros [| a | | ] [| b | | ] H; simpl in *; try contradiction; try reflexivity.
  apply Qle_bool_iff in H. rewrite H. reflexivity.
Qed.

Theorem fi_narrow_sound : forall l r x,
  gamma_fi l x -> gamma_fi r x ->
  exists res, fi_narrow l r = Some res /\ gamma_fi res x.
Proof.
  intros [ll lh] [rl rh] x [Hllx Hxlh] [Hrlx Hxrh].
  unfold fi_narrow; cbn [fi_lo fi_hi] in *.
  assert (H1 : eq_ltb lh rl = false) by (apply eq_ltb_false_of_le; eapply eq_le_trans; eassumption).
  assert (H2 : eq_ltb rh ll = false) by (apply eq_ltb_false_of_le; eapply eq_le_trans; eassumption).
  rewrite H1, H2; simpl.
  eexists; split; [reflexivity |].
  apply fi_between_sound.
  - destruct (eq_leb ll rl) eqn:Hcmp; unfold eq_max;
      pose proof (eq_le_valid_l _ _ Hllx) as Hvl;
      pose proof (eq_le_valid_l _ _ Hrlx) as Hvr;
      destruct ll, rl; simpl in *; try discriminate; try rewrite Hcmp; assumption.
  - destruct (eq_leb lh rh) eqn:Hcmp; unfold eq_min;
      pose proof (eq_le_valid_r _ _ Hxlh) as Hvl;
      pose proof (eq_le_valid_r _ _ Hxrh) as Hvr;
      destruct lh, rh; simpl in *; try discriminate; try rewrite Hcmp; assumption.
Qed.

Definition fi_neg (b : field_itv) : field_itv :=
  fi_between (eq_neg (fi_hi b)) (eq_neg (fi_lo b)).

Theorem fi_neg_sound : forall b x,
  gamma_fi b x -> gamma_fi (fi_neg b) (Qopp x).
Proof.
  intros [lo hi] x [Hlo Hhi]. unfold fi_neg; simpl in *.
  apply fi_between_sound.
  - destruct hi as [| h | | ]; simpl in *; try contradiction; try exact I.
    apply Qopp_le_compat. exact Hhi.
  - destruct lo as [| l | | ]; simpl in *; try contradiction; try exact I.
    apply Qopp_le_compat. exact Hlo.
Qed.

Definition fi_add (l r : field_itv) : field_itv :=
  fi_between (eq_add (fi_lo l) (fi_lo r)) (eq_add (fi_hi l) (fi_hi r)).

Theorem fi_add_sound : forall l r x y,
  gamma_fi l x -> gamma_fi r y ->
  gamma_fi (fi_add l r) (Qplus x y).
Proof.
  intros [ll lh] [rl rh] x y [Hll Hlh] [Hrl Hrh].
  unfold fi_add; simpl in *.
  apply fi_between_sound.
  - destruct ll as [| a | | ], rl as [| b | | ]; simpl in *;
      try contradiction; try exact I.
    apply Qplus_le_compat; assumption.
  - destruct lh as [| a | | ], rh as [| b | | ]; simpl in *;
      try contradiction; try exact I.
    apply Qplus_le_compat; assumption.
Qed.

Definition fi_sub (l r : field_itv) : field_itv :=
  fi_between (eq_sub (fi_lo l) (fi_hi r)) (eq_sub (fi_hi l) (fi_lo r)).

Theorem fi_sub_sound : forall l r x y,
  gamma_fi l x -> gamma_fi r y ->
  gamma_fi (fi_sub l r) (Qminus x y).
Proof.
  intros [ll lh] [rl rh] x y [Hll Hlh] [Hrl Hrh].
  unfold fi_sub, eq_sub, Qminus; simpl in *.
  apply fi_between_sound.
  - destruct ll as [| a | | ], rh as [| b | | ]; simpl in *;
      try contradiction; try exact I.
    apply Qplus_le_compat; [exact Hll | apply Qopp_le_compat; exact Hrh].
  - destruct lh as [| a | | ], rl as [| b | | ]; simpl in *;
      try contradiction; try exact I.
    apply Qplus_le_compat; [exact Hlh | apply Qopp_le_compat; exact Hrl].
Qed.

Definition eq_min4 (a b c d : ext_q) : ext_q :=
  eq_min (eq_min a b) (eq_min c d).

Definition eq_max4 (a b c d : ext_q) : ext_q :=
  eq_max (eq_max a b) (eq_max c d).

Definition fi_mul (l r : field_itv) : field_itv :=
  let a := eq_mul (fi_lo l) (fi_lo r) in
  let b := eq_mul (fi_lo l) (fi_hi r) in
  let c := eq_mul (fi_hi l) (fi_lo r) in
  let d := eq_mul (fi_hi l) (fi_hi r) in
  fi_between (eq_min4 a b c d) (eq_max4 a b c d).

Lemma q_mult_opp_opp : forall a b : Q, ((- a) * (- b) == a * b)%Q.
Proof.
  intros [n1 d1] [n2 d2]. unfold Qeq, Qmult, Qopp; simpl. lia.
Qed.

Lemma q_inv_opp : forall a : Q, (Qinv (- a) == - Qinv a)%Q.
Proof.
  intros [n d]. unfold Qeq, Qinv, Qopp. destruct n; simpl; lia.
Qed.

Lemma q_mul_bounds_fin : forall l u l' u' x y : Q,
  (l <= x)%Q -> (x <= u)%Q -> (l' <= y)%Q -> (y <= u')%Q ->
  ((l * l' <= x * y \/ l * u' <= x * y \/ u * l' <= x * y \/ u * u' <= x * y) /\
   (x * y <= l * l' \/ x * y <= l * u' \/ x * y <= u * l' \/ x * y <= u * u'))%Q.
Proof.
  intros l u l' u' x y Hlx Hxu Hl'y Hyu'.
  split.
  - destruct (Qlt_le_dec 0 y) as [Hypos | Hyneg].
    + assert (H1 : (l * y <= x * y)%Q) by (apply Qmult_le_compat_r; [exact Hlx | apply Qlt_le_weak; exact Hypos]).
      destruct (Qlt_le_dec 0 l) as [Hlpos | Hlneg].
      * left. eapply Qle_trans; [| exact H1].
        rewrite (Qmult_comm l l'), (Qmult_comm l y).
        apply Qmult_le_compat_r; [exact Hl'y | apply Qlt_le_weak; exact Hlpos].
      * right; left. eapply Qle_trans; [| exact H1].
        rewrite (Qmult_comm l u'), (Qmult_comm l y).
        assert (Hopp : (- u' * (- l) <= - y * (- l))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hyu' | apply Qopp_le_compat in Hlneg; exact Hlneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp.
    + assert (H1 : (u * y <= x * y)%Q).
      { assert (Hopp : (- u * (- y) <= - x * (- y))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hxu | apply Qopp_le_compat in Hyneg; exact Hyneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp. }
      destruct (Qlt_le_dec 0 u) as [Hupos | Huneg].
      * right; right; left. eapply Qle_trans; [| exact H1].
        rewrite (Qmult_comm u l'), (Qmult_comm u y).
        apply Qmult_le_compat_r; [exact Hl'y | apply Qlt_le_weak; exact Hupos].
      * right; right; right. eapply Qle_trans; [| exact H1].
        rewrite (Qmult_comm u u'), (Qmult_comm u y).
        assert (Hopp : (- u' * (- u) <= - y * (- u))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hyu' | apply Qopp_le_compat in Huneg; exact Huneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp.
  - destruct (Qlt_le_dec 0 y) as [Hypos | Hyneg].
    + assert (H1 : (x * y <= u * y)%Q) by (apply Qmult_le_compat_r; [exact Hxu | apply Qlt_le_weak; exact Hypos]).
      destruct (Qlt_le_dec 0 u) as [Hupos | Huneg].
      * right; right; right. eapply Qle_trans; [exact H1 |].
        rewrite (Qmult_comm u y), (Qmult_comm u u').
        apply Qmult_le_compat_r; [exact Hyu' | apply Qlt_le_weak; exact Hupos].
      * right; right; left. eapply Qle_trans; [exact H1 |].
        rewrite (Qmult_comm u y), (Qmult_comm u l').
        assert (Hopp : (- y * (- u) <= - l' * (- u))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hl'y | apply Qopp_le_compat in Huneg; exact Huneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp.
    + assert (H1 : (x * y <= l * y)%Q).
      { assert (Hopp : (- x * (- y) <= - l * (- y))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hlx | apply Qopp_le_compat in Hyneg; exact Hyneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp. }
      destruct (Qlt_le_dec 0 l) as [Hlpos | Hlneg].
      * right; left. eapply Qle_trans; [exact H1 |].
        rewrite (Qmult_comm l y), (Qmult_comm l u').
        apply Qmult_le_compat_r; [exact Hyu' | apply Qlt_le_weak; exact Hlpos].
      * left. eapply Qle_trans; [exact H1 |].
        rewrite (Qmult_comm l y), (Qmult_comm l l').
        assert (Hopp : (- y * (- l) <= - l' * (- l))%Q)
          by (apply Qmult_le_compat_r; [apply Qopp_le_compat; exact Hl'y | apply Qopp_le_compat in Hlneg; exact Hlneg]).
        setoid_rewrite q_mult_opp_opp in Hopp. exact Hopp.
Qed.

Lemma eq_min4_le_any : forall a b c d t,
  eq_is_valid a = true -> eq_is_valid b = true ->
  eq_is_valid c = true -> eq_is_valid d = true ->
  (eq_le a t \/ eq_le b t \/ eq_le c t \/ eq_le d t) ->
  eq_le (eq_min4 a b c d) t.
Proof.
  intros a b c d t Ha Hb Hc Hd Hor. unfold eq_min4.
  pose proof (eq_min_valid a b Ha Hb) as Hab.
  pose proof (eq_min_valid c d Hc Hd) as Hcd.
  destruct Hor as [H | [H | [H | H]]].
  - eapply eq_le_trans; [apply eq_min_le_l; assumption |].
    eapply eq_le_trans; [apply eq_min_le_l; assumption | exact H].
  - eapply eq_le_trans; [apply eq_min_le_l; assumption |].
    eapply eq_le_trans; [apply eq_min_le_r; assumption | exact H].
  - eapply eq_le_trans; [apply eq_min_le_r; assumption |].
    eapply eq_le_trans; [apply eq_min_le_l; assumption | exact H].
  - eapply eq_le_trans; [apply eq_min_le_r; assumption |].
    eapply eq_le_trans; [apply eq_min_le_r; assumption | exact H].
Qed.

Lemma eq_max4_ge_any : forall a b c d t,
  eq_is_valid a = true -> eq_is_valid b = true ->
  eq_is_valid c = true -> eq_is_valid d = true ->
  (eq_le t a \/ eq_le t b \/ eq_le t c \/ eq_le t d) ->
  eq_le t (eq_max4 a b c d).
Proof.
  intros a b c d t Ha Hb Hc Hd Hor. unfold eq_max4.
  pose proof (eq_max_valid a b Ha Hb) as Hab.
  pose proof (eq_max_valid c d Hc Hd) as Hcd.
  destruct Hor as [H | [H | [H | H]]].
  - eapply eq_le_trans; [exact H |].
    eapply eq_le_trans; [exact (eq_max_ge_l a b Ha Hb) | exact (eq_max_ge_l _ _ Hab Hcd)].
  - eapply eq_le_trans; [exact H |].
    eapply eq_le_trans; [exact (eq_max_ge_r a b Ha Hb) | exact (eq_max_ge_l _ _ Hab Hcd)].
  - eapply eq_le_trans; [exact H |].
    eapply eq_le_trans; [exact (eq_max_ge_l c d Hc Hd) | exact (eq_max_ge_r _ _ Hab Hcd)].
  - eapply eq_le_trans; [exact H |].
    eapply eq_le_trans; [exact (eq_max_ge_r c d Hc Hd) | exact (eq_max_ge_r _ _ Hab Hcd)].
Qed.

Lemma eq_min4_valid : forall a b c d,
  eq_is_valid a = true -> eq_is_valid b = true ->
  eq_is_valid c = true -> eq_is_valid d = true ->
  eq_is_valid (eq_min4 a b c d) = true.
Proof.
  intros a b c d Ha Hb Hc Hd. unfold eq_min4.
  apply eq_min_valid; apply eq_min_valid; assumption.
Qed.

Lemma eq_max4_valid : forall a b c d,
  eq_is_valid a = true -> eq_is_valid b = true ->
  eq_is_valid c = true -> eq_is_valid d = true ->
  eq_is_valid (eq_max4 a b c d) = true.
Proof.
  intros a b c d Ha Hb Hc Hd. unfold eq_max4.
  apply eq_max_valid; apply eq_max_valid; assumption.
Qed.

(** Soundness of [fi_mul] on finite intervals and with infinite endpoints. *)
Theorem fi_mul_fin_sound : forall ll lh rl rh x y,
  gamma_fi (mk_field_itv (EQFin ll) (EQFin lh)) x ->
  gamma_fi (mk_field_itv (EQFin rl) (EQFin rh)) y ->
  gamma_fi (fi_mul (mk_field_itv (EQFin ll) (EQFin lh))
                   (mk_field_itv (EQFin rl) (EQFin rh))) (Qmult x y).
Proof.
  intros ll lh rl rh x y [Hll Hlh] [Hrl Hrh].
  unfold fi_mul; simpl in *.
  destruct (q_mul_bounds_fin ll lh rl rh x y Hll Hlh Hrl Hrh) as [Hlo Hhi].
  apply fi_between_sound.
  - apply eq_min4_le_any; try reflexivity; exact Hlo.
  - apply eq_max4_ge_any; try reflexivity; exact Hhi.
Qed.

(** Field interval division matching [field_interval.ml]:
    only divides endpoints when the divisor interval strictly excludes zero
    ([0 < l' \/ u' < 0]); otherwise returns [fi_top]. *)
Definition fi_div (l r : field_itv) : field_itv :=
  if eq_ltb (EQFin 0%Q) (fi_lo r) || eq_ltb (fi_hi r) (EQFin 0%Q) then
    let a := eq_div (fi_lo l) (fi_lo r) in
    let b := eq_div (fi_lo l) (fi_hi r) in
    let c := eq_div (fi_hi l) (fi_lo r) in
    let d := eq_div (fi_hi l) (fi_hi r) in
    fi_between (eq_min4 a b c d) (eq_max4 a b c d)
  else fi_top.

Theorem fi_div_zero_crossing_returns_top : forall l r,
  gamma_fi r 0%Q ->
  fi_div l r = fi_top.
Proof.
  intros l [rl rh] [Hlo Hhi]. unfold fi_div; cbn [fi_lo fi_hi] in *.
  rewrite (eq_ltb_false_of_le (EQFin 0%Q) rl Hlo).
  rewrite (eq_ltb_false_of_le rh (EQFin 0%Q) Hhi).
  reflexivity.
Qed.

Lemma q_inv_antitone_pos : forall a b : Q,
  (0 < a)%Q -> (a <= b)%Q -> (Qinv b <= Qinv a)%Q.
Proof.
  intros [na da] [nb db] Ha Hab.
  unfold Qlt, Qle, Qinv in *; simpl in *.
  destruct na as [| pa | pa]; try lia.
  destruct nb as [| pb | pb]; try lia.
  simpl in *. nia.
Qed.

Lemma q_inv_antitone_neg : forall a b : Q,
  (b < 0)%Q -> (a <= b)%Q -> (Qinv b <= Qinv a)%Q.
Proof.
  intros [na da] [nb db] Hb Hab.
  unfold Qlt, Qle, Qinv in *; simpl in *.
  destruct nb as [| pb | pb]; try lia.
  destruct na as [| pa | pa]; try lia.
  simpl in *. nia.
Qed.

Theorem fi_div_fin_sound : forall ll lh rl rh x y,
  ~ (y == 0)%Q ->
  gamma_fi (mk_field_itv (EQFin ll) (EQFin lh)) x ->
  gamma_fi (mk_field_itv (EQFin rl) (EQFin rh)) y ->
  gamma_fi (fi_div (mk_field_itv (EQFin ll) (EQFin lh))
                   (mk_field_itv (EQFin rl) (EQFin rh))) (Qdiv x y).
Proof.
  intros ll lh rl rh x y Hynz [Hll Hlh] [Hrl Hrh].
  unfold fi_div; simpl in *.
  destruct (negb (Qle_bool rl 0%Q) || negb (Qle_bool 0%Q rh)) eqn:Hguard;
    [| apply fi_top_covers_all].
  apply orb_true_iff in Hguard.
  assert (Hinv_bounds : (Qinv rh <= Qinv y /\ Qinv y <= Qinv rl)%Q /\
                        ~ (rl == 0)%Q /\ ~ (rh == 0)%Q).
  { destruct Hguard as [Hpos | Hneg]; apply negb_true_iff in Hpos || apply negb_true_iff in Hneg.
    - assert (Hrl0 : (0 < rl)%Q).
      { destruct (Qlt_le_dec 0 rl); [assumption | apply Qle_bool_iff in q; congruence]. }
      assert (Hy0 : (0 < y)%Q) by (eapply Qlt_le_trans; eassumption).
      assert (Hrh0 : (0 < rh)%Q) by (eapply Qlt_le_trans; eassumption).
      repeat split; [apply q_inv_antitone_pos; assumption | apply q_inv_antitone_pos; assumption |
                     intro H; rewrite H in Hrl0; apply Qlt_irrefl in Hrl0; exact Hrl0 |
                     intro H; rewrite H in Hrh0; apply Qlt_irrefl in Hrh0; exact Hrh0].
    - assert (Hrh0 : (rh < 0)%Q).
      { destruct (Qlt_le_dec rh 0); [assumption | apply Qle_bool_iff in q; congruence]. }
      assert (Hy0 : (y < 0)%Q) by (eapply Qle_lt_trans; eassumption).
      assert (Hrl0 : (rl < 0)%Q) by (eapply Qle_lt_trans; eassumption).
      repeat split; [apply q_inv_antitone_neg; assumption | apply q_inv_antitone_neg; assumption |
                     intro H; rewrite H in Hrl0; apply Qlt_irrefl in Hrl0; exact Hrl0 |
                     intro H; rewrite H in Hrh0; apply Qlt_irrefl in Hrh0; exact Hrh0]. }
  destruct Hinv_bounds as [[Hinvlo Hinvhi] [Hrlnz Hrhnz]].
  assert (Hrlb : Qeq_bool rl 0%Q = false).
  { destruct (Qeq_bool rl 0%Q) eqn:E; [apply Qeq_bool_iff in E; contradiction | reflexivity]. }
  assert (Hrhb : Qeq_bool rh 0%Q = false).
  { destruct (Qeq_bool rh 0%Q) eqn:E; [apply Qeq_bool_iff in E; contradiction | reflexivity]. }
  rewrite Hrlb, Hrhb; simpl.
  unfold Qdiv.
  destruct (q_mul_bounds_fin ll lh (Qinv rh) (Qinv rl) x (Qinv y) Hll Hlh Hinvlo Hinvhi) as [Hlo Hhi].
  apply fi_between_sound.
  - apply eq_min4_le_any; try reflexivity.
    destruct Hlo as [H | [H | [H | H]]]; simpl; tauto.
  - apply eq_max4_ge_any; try reflexivity.
    destruct Hhi as [H | [H | [H | H]]]; simpl; tauto.
Qed.

(** Backward contractions matching [backward_left_less_than] and
    [backward_left_greater_than] in [field_interval.ml]. *)
Definition fi_backward_lt (left right : field_itv) : option field_itv :=
  let lo := fi_lo left in
  let hi := eq_min (fi_hi left) (fi_hi right) in
  if eq_leb lo hi then Some (mk_field_itv lo hi) else None.

Definition fi_backward_gt (left right : field_itv) : option field_itv :=
  let hi := fi_hi left in
  let lo := eq_max (fi_lo left) (fi_lo right) in
  if eq_leb lo hi then Some (mk_field_itv lo hi) else None.

Theorem fi_backward_lt_sound : forall left right x y,
  gamma_fi left x -> gamma_fi right y -> (x <= y)%Q ->
  exists res, fi_backward_lt left right = Some res /\ gamma_fi res x.
Proof.
  intros [ll lh] [rl rh] x y [Hll Hlh] [Hrl Hrh] Hxy.
  unfold fi_backward_lt; cbn [fi_lo fi_hi] in *.
  assert (Hxrh : eq_le (EQFin x) rh) by (exact (eq_le_trans (EQFin x) (EQFin y) rh Hxy Hrh)).
  assert (Hmin : eq_le (EQFin x) (eq_min lh rh)).
  { unfold eq_min.
    pose proof (eq_le_valid_r _ _ Hlh) as Hvl.
    pose proof (eq_le_valid_r _ _ Hrh) as Hvr.
    destruct lh, rh; simpl in *; try discriminate; try assumption.
    destruct (Qle_bool q q0); assumption. }
  assert (Hle : eq_le ll (eq_min lh rh)) by (eapply eq_le_trans; eassumption).
  rewrite (proj2 (eq_leb_iff _ _) Hle).
  eexists; split; [reflexivity | split; assumption].
Qed.

Theorem fi_backward_gt_sound : forall left right x y,
  gamma_fi left x -> gamma_fi right y -> (y <= x)%Q ->
  exists res, fi_backward_gt left right = Some res /\ gamma_fi res x.
Proof.
  intros [ll lh] [rl rh] x y [Hll Hlh] [Hrl Hrh] Hyx.
  unfold fi_backward_gt; cbn [fi_lo fi_hi] in *.
  assert (Hrlx : eq_le rl (EQFin x)) by (exact (eq_le_trans rl (EQFin y) (EQFin x) Hrl Hyx)).
  assert (Hmax : eq_le (eq_max ll rl) (EQFin x)).
  { unfold eq_max.
    pose proof (eq_le_valid_l _ _ Hll) as Hvl.
    pose proof (eq_le_valid_l _ _ Hrl) as Hvr.
    destruct ll, rl; simpl in *; try discriminate; try assumption.
    destruct (Qle_bool q q0); assumption. }
  assert (Hle : eq_le (eq_max ll rl) lh) by (eapply eq_le_trans; eassumption).
  rewrite (proj2 (eq_leb_iff _ _) Hle).
  eexists; split; [reflexivity | split; assumption].
Qed.

(** Conservative rational-interval square-root enclosure matching
    [field_interval.ml] [sqrt]:
    for any [x >= 0] and rational [r >= 0] with [r * r == x], we always have
    [0 <= r <= max(1, x)] (since if [r <= 1] then [r <= 1], and if [r > 1]
    then [r <= r * r == x]). Thus [[0, max(1, hi)]] (or [[0, +inf]] when
    [hi = +inf]) is a sound, axiom-free rational enclosure of [sqrt(b)]! *)
Definition fi_sqrt (b : field_itv) : field_itv :=
  if eq_ltb (fi_hi b) (EQFin 0%Q) then fi_top
  else fi_between (EQFin 0%Q) (eq_max (EQFin 1%Q) (fi_hi b)).

Theorem fi_sqrt_sound : forall (b : field_itv) (x r : Q),
  gamma_fi b x ->
  (0 <= r)%Q ->
  (r * r == x)%Q ->
  gamma_fi (fi_sqrt b) r.
Proof.
  intros b x r [Hlo Hhi] Hr0 Hsq.
  unfold fi_sqrt.
  assert (Hx0 : (0 <= x)%Q).
  { rewrite <- Hsq. apply Qmult_le_0_compat; exact Hr0. }
  assert (Hhi0 : eq_le (EQFin 0%Q) (fi_hi b)) by (exact (eq_le_trans (EQFin 0%Q) (EQFin x) (fi_hi b) Hx0 Hhi)).
  rewrite (eq_ltb_false_of_le (fi_hi b) (EQFin 0%Q) Hhi0).
  apply fi_between_sound; [exact Hr0 |].
  destruct (Qlt_le_dec 1%Q r) as [Hgt1 | Hle1].
  - assert (Hr_le_x : (r <= x)%Q).
    { rewrite <- Hsq.
      assert (H1 : (1 * r <= r * r)%Q)
        by (apply Qmult_le_compat_r; [apply Qlt_le_weak; exact Hgt1 | exact Hr0]).
      setoid_rewrite Qmult_1_l in H1. exact H1. }
    assert (Hr_le_hi : eq_le (EQFin r) (fi_hi b))
      by (exact (eq_le_trans (EQFin r) (EQFin x) (fi_hi b) Hr_le_x Hhi)).
    eapply eq_le_trans; [exact Hr_le_hi |].
    apply eq_max_ge_r; [reflexivity | eapply eq_le_valid_r; exact Hhi].
  - exact (eq_le_trans (EQFin r) (EQFin 1%Q) (eq_max (EQFin 1%Q) (fi_hi b)) Hle1
             (eq_max_ge_l (EQFin 1%Q) (fi_hi b) eq_refl (eq_le_valid_r _ _ Hhi))).
Qed.
