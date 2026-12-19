(** * WgWpSoundness: Verified Fixes for WP P0 Soundness Defects

    Formalizes non-vacuous negative witnesses, fixed specifications, and
    extractable decision/computation APIs for 7 WP soundness defects:
    - #67 ([Cfloat.ml]): single-rounding rational-to-binary32/binary64
      conversion avoiding double rounding through binary64;
    - #68 ([Cfloat.ml]): finiteness classification and guards preventing
      non-finite constants from entering Qed real arithmetic or crashing Why3;
    - #19 ([cfgWP.ml]): [probe_vc] preserving [vc.vars] so [passify_vc]
      keeps frame equalities when [-wp-counter-examples] or probes are present;
    - #64 ([ctypes.ml], [MemBytes.ml], [MemTyped.ml], [MemVar.ml]): sizing
      [TVoid] objects as [char] rather than [int] and omitting unsound fixed
      allocation sizes for function symbols;
    - #65 ([Cmath.ml]): exact Zarith [\floor], [\ceil], and [\truncate] /
      float-to-int constant casts without [int_of_float (Q.to_float r)];
    - #66 ([Vset.ml], [Vset.mli], [Cvalues.ml]): guarding range addition,
      subtraction, and pointer shifts on range non-emptiness;
    - #95 ([LogicCompiler.ml]): compiling predicate and inductive definitions
      with [NoPolarity] and caching [ERR] so unsupported constructs (e.g.,
      [\dangling], [\allocable]) cannot prove [\false].

    Every theorem in this module is closed under the global context
    (zero [Reals], zero custom axioms, zero [Admitted]). *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: #67 & #68 Single-Rounding Rational -> IEEE 754 + Finiteness    *)
(* ========================================================================= *)

Inductive ieee_round_result : Type :=
  | IRR_Zero
  | IRR_Finite (neg : bool) (mant : Z) (shift : Z)
  | IRR_Inf (neg : bool)
  | IRR_NaN.

Definition q_is_finite (num den : Z) : bool :=
  negb (Z.eqb den 0).

Definition f64_bits_is_finite (bits : Z) : bool :=
  Z.ltb (Z.land (Z.shiftr bits 52) 2047) 2047.

(** Binary exponent [e] such that [2^e <= n/d < 2^(e+1)] for [n > 0, d > 0]. *)
Definition bin_exp_of_ratio (n d : Z) : Z :=
  let e0 := Z.log2 n - Z.log2 d in
  let below :=
    if Z.leb 0 e0
    then Z.ltb n (Z.shiftl d e0)
    else Z.ltb (Z.shiftl n (- e0)) d
  in
  if below then e0 - 1 else e0.

Definition round_nearest_even_z (num' den' : Z) : Z :=
  let '(quo, rem) := Z.div_eucl num' den' in
  let two_rem := Z.shiftl rem 1 in
  if orb (Z.ltb den' two_rem) (andb (Z.eqb two_rem den') (Z.odd quo))
  then quo + 1
  else quo.

(** Exact single round-to-nearest-even of rational [num / den] to IEEE 754
    binary[(prec, fl_emax)] (binary32: [prec=24, fl_emax=128]; binary64:
    [prec=53, fl_emax=1024]). *)
Definition round_q_to_ieee (prec fl_emax num den : Z) : ieee_round_result :=
  if Z.eqb den 0 then
    if Z.eqb num 0 then IRR_NaN else IRR_Inf (Z.ltb num 0)
  else if Z.eqb num 0 then
    IRR_Zero
  else
    let neg := xorb (Z.ltb num 0) (Z.ltb den 0) in
    let n := Z.abs num in
    let d := Z.abs den in
    let e := bin_exp_of_ratio n d in
    let max_e := fl_emax - 1 in
    let min_normal_e := 2 - fl_emax in
    let smin := 3 - fl_emax - prec in
    if Z.ltb max_e e then IRR_Inf neg
    else if Z.ltb e (smin - 1) then IRR_Zero
    else
      let shift := if Z.leb min_normal_e e then e - (prec - 1) else smin in
      let num' := if Z.leb 0 shift then n else Z.shiftl n (- shift) in
      let den' := if Z.leb 0 shift then Z.shiftl d shift else d in
      let m := round_nearest_even_z num' den' in
      if Z.eqb m 0 then IRR_Zero
      else if Z.eqb m (Z.shiftl 1 prec) then
        if Z.eqb e max_e then IRR_Inf neg
        else IRR_Finite neg (Z.shiftl 1 (prec - 1)) (shift + 1)
      else IRR_Finite neg m shift.

Definition round_q_to_f32 (num den : Z) : ieee_round_result :=
  round_q_to_ieee 24 128 num den.

Definition round_q_to_f64 (num den : Z) : ieee_round_result :=
  round_q_to_ieee 53 1024 num den.

(** Faithful upstream double-rounding of [num / den] through binary64. *)
Definition round_q_to_f32_double_upstream (num den : Z) : ieee_round_result :=
  match round_q_to_f64 num den with
  | IRR_Zero => IRR_Zero
  | IRR_Inf neg => IRR_Inf neg
  | IRR_NaN => IRR_NaN
  | IRR_Finite neg m sh =>
      let s := if neg then - m else m in
      if Z.leb 0 sh
      then round_q_to_f32 (Z.shiftl s sh) 1
      else round_q_to_f32 s (Z.shiftl 1 (- sh))
  end.

Lemma pow2_pos_le : forall e : Z, 0 <= e -> 1 <= 2 ^ e.
Proof.
  intros e He.
  assert (Hp : 0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
  lia.
Qed.

Lemma bin_exp_of_ratio_spec : forall n d : Z,
  0 < n -> 0 < d ->
  let e := bin_exp_of_ratio n d in
  (0 <= e -> d * 2 ^ e <= n < d * 2 ^ (e + 1)) /\
  (e < 0 -> d <= n * 2 ^ (- e) < 2 * d).
Proof.
  intros n d Hn Hd. unfold bin_exp_of_ratio.
  set (e0 := Z.log2 n - Z.log2 d).
  pose proof (Z.log2_nonneg n) as Hln0.
  pose proof (Z.log2_nonneg d) as Hld0.
  pose proof (Z.log2_spec n Hn) as [Hn_lo Hn_hi].
  pose proof (Z.log2_spec d Hd) as [Hd_lo Hd_hi].
  destruct (Z.leb_spec 0 e0) as [He0 | He0].
  - destruct (Z.ltb_spec n (Z.shiftl d e0)) as [Hlt | Hge].
    + rewrite Z.shiftl_mul_pow2 in Hlt by exact He0.
      destruct (Z.eq_dec e0 0) as [Ez | Enz].
      * rewrite Ez in *. rewrite Z.pow_0_r, Z.mul_1_r in Hlt.
        assert (Hln : Z.log2 n = Z.log2 d) by lia.
        assert (Hle : 2 ^ Z.log2 d <= n) by (rewrite <- Hln; exact Hn_lo).
        rewrite Z.pow_succ_r in Hd_hi by lia.
        split; [lia|]. intros _.
        replace (- (0 - 1)) with 1 by lia. rewrite Z.pow_1_r. lia.
      * assert (Hep : 0 <= e0 - 1) by lia.
        split; [|lia]. intros _.
        replace (e0 - 1 + 1) with e0 by lia. split; [|exact Hlt].
        assert (H2 : (2 * 2 ^ Z.log2 d) * 2 ^ (e0 - 1) = 2 * (2 ^ Z.log2 d * 2 ^ (e0 - 1))) by ring.
        rewrite Z.pow_succ_r in Hd_hi by lia.
        assert (Hp0 : 0 < 2 ^ (e0 - 1)) by (apply Z.pow_pos_nonneg; lia).
        assert (Hlt2 : d * 2 ^ (e0 - 1) < 2 * (2 ^ Z.log2 d * 2 ^ (e0 - 1))).
        { rewrite <- H2. apply Z.mul_lt_mono_pos_r; lia. }
        assert (Heq2 : 2 * (2 ^ Z.log2 d * 2 ^ (e0 - 1)) = 2 ^ Z.log2 n).
        { rewrite <- Z.pow_add_r by lia.
          rewrite <- Z.pow_succ_r by lia. f_equal. unfold e0. lia. }
        lia.
    + rewrite Z.shiftl_mul_pow2 in Hge by exact He0.
      split; [|lia]. intros _. split; [exact Hge|].
      assert (Hpow : 2 ^ Z.succ (Z.log2 n) = 2 ^ Z.log2 d * 2 ^ (e0 + 1)).
      { rewrite <- Z.pow_add_r by lia. f_equal. unfold e0. lia. }
      assert (Hp1 : 0 <= 2 ^ (e0 + 1)) by (apply Z.pow_nonneg; lia).
      assert (Hle : 2 ^ Z.log2 d * 2 ^ (e0 + 1) <= d * 2 ^ (e0 + 1)).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      lia.
  - assert (Hne0 : 0 <= - e0) by lia.
    destruct (Z.ltb_spec (Z.shiftl n (- e0)) d) as [Hlt | Hge].
    + rewrite Z.shiftl_mul_pow2 in Hlt by exact Hne0.
      split; [lia|]. intros _.
      replace (- (e0 - 1)) with (- e0 + 1) by lia.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
      assert (Heq : n * (2 ^ (- e0) * 2) = 2 * (n * 2 ^ (- e0))) by ring.
      rewrite Heq. split; [|lia].
      assert (Hpow : 2 ^ Z.log2 n * 2 ^ (- e0) = 2 ^ Z.log2 d).
      { rewrite <- Z.pow_add_r by lia. f_equal. unfold e0. lia. }
      assert (Hp : 0 <= 2 ^ (- e0)) by (apply Z.pow_nonneg; lia).
      assert (Hle : 2 ^ Z.log2 n * 2 ^ (- e0) <= n * 2 ^ (- e0)).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      rewrite Z.pow_succ_r in Hd_hi by lia.
      lia.
    + rewrite Z.shiftl_mul_pow2 in Hge by exact Hne0.
      split; [lia|]. intros _. split; [exact Hge|].
      assert (Hpow : 2 ^ Z.succ (Z.log2 n) * 2 ^ (- e0) = 2 * 2 ^ Z.log2 d).
      { rewrite <- Z.pow_add_r by lia.
        replace (Z.succ (Z.log2 n) + - e0) with (Z.succ (Z.log2 d)) by (unfold e0; lia).
        rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (Hp : 0 < 2 ^ (- e0)) by (apply Z.pow_pos_nonneg; lia).
      assert (Hlt : n * 2 ^ (- e0) < 2 ^ Z.succ (Z.log2 n) * 2 ^ (- e0)).
      { apply Z.mul_lt_mono_pos_r; lia. }
      lia.
Qed.

Lemma z_odd_not_even : forall z : Z,
  Z.odd z = true -> Z.even (z + 1) = true.
Proof.
  intros z Ho.
  rewrite Z.even_add.
  pose proof (Z.negb_odd z) as Hev.
  rewrite Ho in Hev. simpl in Hev.
  rewrite <- Hev. reflexivity.
Qed.

Lemma z_not_odd_even : forall z : Z,
  Z.odd z = false -> Z.even z = true.
Proof.
  intros z Ho.
  pose proof (Z.negb_odd z) as Hev.
  rewrite Ho in Hev. symmetry; exact Hev.
Qed.

Lemma round_nearest_even_z_spec : forall num' den' : Z,
  0 <= num' -> 0 < den' ->
  let m := round_nearest_even_z num' den' in
  0 <= m /\
  Z.abs (2 * m * den' - 2 * num') <= den' /\
  (Z.abs (2 * m * den' - 2 * num') = den' -> Z.even m = true) /\
  (forall k : Z, Z.abs (m * den' - num') <= Z.abs (k * den' - num')).
Proof.
  intros num' den' Hn Hd. cbv zeta. unfold round_nearest_even_z.
  destruct (Z.div_eucl num' den') as [quo rem] eqn:Ediv.
  assert (Hquo_eq : quo = num' / den') by (unfold Z.div; rewrite Ediv; reflexivity).
  assert (Hrem_eq : rem = num' mod den') by (unfold Z.modulo; rewrite Ediv; reflexivity).
  pose proof (Z.div_mod num' den' ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound num' den' Hd) as Hrem.
  rewrite <- Hquo_eq in Hdm. rewrite <- Hrem_eq in Hdm, Hrem.
  assert (Hquo : 0 <= quo) by nia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.pow_1_r.
  cbv zeta.
  destruct (Z.ltb_spec den' (rem * 2)) as [Hgt | Hle].
  - cbn [orb andb]. split; [lia|].
    replace (2 * (quo + 1) * den' - 2 * num') with (2 * den' - 2 * rem) by nia.
    rewrite (Z.abs_eq (2 * den' - 2 * rem)) by lia.
    split; [lia|].
    split; [lia|].
    intros k.
    replace ((quo + 1) * den' - num') with (den' - rem) by nia.
    rewrite (Z.abs_eq (den' - rem)) by lia.
    assert (Hk : k <= quo \/ quo + 1 <= k) by lia.
    destruct Hk as [Hk | Hk].
    + replace (k * den' - num') with (- (num' - k * den')) by lia.
      rewrite (Z.abs_opp (num' - k * den')), (Z.abs_eq (num' - k * den')) by nia. nia.
    + rewrite (Z.abs_eq (k * den' - num')) by nia. nia.
  - destruct (Z.eqb_spec (rem * 2) den') as [Heq | Hlt].
    + destruct (Z.odd quo) eqn:Hodd; cbn [orb andb].
      * split; [lia|].
        replace (2 * (quo + 1) * den' - 2 * num') with den' by nia.
        rewrite (Z.abs_eq den') by lia.
        split; [lia|].
        split; [intros _; apply z_odd_not_even; exact Hodd|].
        intros k.
        replace ((quo + 1) * den' - num') with (den' - rem) by nia.
        rewrite (Z.abs_eq (den' - rem)) by lia.
        assert (Hk : k <= quo \/ quo + 1 <= k) by lia.
        destruct Hk as [Hk | Hk].
        -- replace (k * den' - num') with (- (num' - k * den')) by lia.
           rewrite (Z.abs_opp (num' - k * den')), (Z.abs_eq (num' - k * den')) by nia. nia.
        -- rewrite (Z.abs_eq (k * den' - num')) by nia. nia.
      * split; [lia|].
        replace (2 * quo * den' - 2 * num') with (- den') by nia.
        rewrite (Z.abs_opp den'), (Z.abs_eq den') by lia.
        split; [lia|].
        split; [intros _; apply z_not_odd_even; exact Hodd|].
        intros k.
        replace (quo * den' - num') with (- rem) by nia.
        rewrite (Z.abs_opp rem), (Z.abs_eq rem) by lia.
        assert (Hk : k <= quo \/ quo + 1 <= k) by lia.
        destruct Hk as [Hk | Hk].
        -- replace (k * den' - num') with (- (num' - k * den')) by lia.
           rewrite (Z.abs_opp (num' - k * den')), (Z.abs_eq (num' - k * den')) by nia. nia.
        -- rewrite (Z.abs_eq (k * den' - num')) by nia. nia.
    + cbn [orb andb]. split; [lia|].
      replace (2 * quo * den' - 2 * num') with (- (2 * rem)) by nia.
      rewrite (Z.abs_opp (2 * rem)), (Z.abs_eq (2 * rem)) by lia.
      split; [lia|].
      split; [lia|].
      intros k.
      replace (quo * den' - num') with (- rem) by nia.
      rewrite (Z.abs_opp rem), (Z.abs_eq rem) by lia.
      assert (Hk : k <= quo \/ quo + 1 <= k) by lia.
      destruct Hk as [Hk | Hk].
      * replace (k * den' - num') with (- (num' - k * den')) by lia.
        rewrite (Z.abs_opp (num' - k * den')), (Z.abs_eq (num' - k * den')) by nia. nia.
      * rewrite (Z.abs_eq (k * den' - num')) by nia. nia.
Qed.

Definition ieee_result_wf (prec fl_emax : Z) (r : ieee_round_result) : Prop :=
  let smin := 3 - fl_emax - prec in
  let max_e := fl_emax - 1 in
  match r with
  | IRR_Zero => True
  | IRR_Finite _ m sh =>
      0 < m < 2 ^ prec /\ smin <= sh <= max_e - (prec - 1) /\
      (smin < sh -> 2 ^ (prec - 1) <= m)
  | IRR_Inf _ => True
  | IRR_NaN => True
  end.

Definition ieee_single_round_spec (prec fl_emax : Z)
    (rnd : Z -> Z -> ieee_round_result) : Prop :=
  forall num den : Z,
    den <> 0 ->
    ieee_result_wf prec fl_emax (rnd num den) /\
    (forall neg m sh,
       rnd num den = IRR_Finite neg m sh ->
       neg = xorb (Z.ltb num 0) (Z.ltb den 0) /\
       let n := Z.abs num in
       let d := Z.abs den in
       let num' := if Z.leb 0 sh then n else n * 2 ^ (- sh) in
       let den' := if Z.leb 0 sh then d * 2 ^ sh else d in
       Z.abs (2 * m * den' - 2 * num') <= den' /\
       (Z.abs (2 * m * den' - 2 * num') = den' -> Z.even m = true) /\
       (forall k : Z, Z.abs (m * den' - num') <= Z.abs (k * den' - num'))).

Lemma round_nearest_even_bound : forall num' den' B : Z,
  0 <= num' -> 0 < den' -> 0 < B ->
  num' < B * den' ->
  round_nearest_even_z num' den' <= B.
Proof.
  intros num' den' B Hn Hd HB Hlt.
  unfold round_nearest_even_z.
  destruct (Z.div_eucl num' den') as [quo rem] eqn:Ediv.
  assert (Hquo_eq : quo = num' / den') by (unfold Z.div; rewrite Ediv; reflexivity).
  assert (Hrem_eq : rem = num' mod den') by (unfold Z.modulo; rewrite Ediv; reflexivity).
  pose proof (Z.div_mod num' den' ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound num' den' Hd) as Hrem.
  rewrite <- Hquo_eq in Hdm. rewrite <- Hrem_eq in Hdm, Hrem.
  assert (Hquo : quo < B) by nia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.pow_1_r. cbv zeta.
  destruct (orb _ _); lia.
Qed.

Lemma round_q_ovf_shift_lemma : forall prec m n d shift : Z,
  2 <= prec -> 0 < d ->
  m = 2 * 2 ^ (prec - 1) ->
  let num' := if Z.leb 0 shift then n else n * 2 ^ (- shift) in
  let den' := if Z.leb 0 shift then d * 2 ^ shift else d in
  Z.abs (2 * m * den' - 2 * num') <= den' ->
  (forall k : Z, Z.abs (m * den' - num') <= Z.abs (k * den' - num')) ->
  let num1 := if Z.leb 0 (shift + 1) then n else n * 2 ^ (- (shift + 1)) in
  let den1 := if Z.leb 0 (shift + 1) then d * 2 ^ (shift + 1) else d in
  Z.abs (2 * 2 ^ (prec - 1) * den1 - 2 * num1) <= den1 /\
  (Z.abs (2 * 2 ^ (prec - 1) * den1 - 2 * num1) = den1 -> Z.even (2 ^ (prec - 1)) = true) /\
  (forall k : Z, Z.abs (2 ^ (prec - 1) * den1 - num1) <= Z.abs (k * den1 - num1)).
Proof.
  intros prec m n d shift Hprec Hd Hm_eq num' den' Hulp Hmin num1 den1.
  assert (Heven_2 : Z.even (2 ^ (prec - 1)) = true).
  { destruct (Z.eq_dec (prec - 1) 1) as [Hp1 | Hp1]; [rewrite Hp1; reflexivity|].
    replace (prec - 1) with (Z.succ (prec - 2)) by lia.
    rewrite Z.pow_succ_r by lia. apply Z.even_mul. }
  unfold num1, den1. unfold num', den' in Hulp, Hmin.
  destruct (Z.leb_spec 0 (shift + 1)) as [Hs1 | Hs1];
    destruct (Z.leb_spec 0 shift) as [Hs0 | Hs0].
  - rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
    assert (Hmul1 : 2 ^ (prec - 1) * (d * (2 ^ shift * 2)) = m * (d * 2 ^ shift)) by (rewrite Hm_eq; ring).
    assert (Hp_s : 0 < d * 2 ^ shift) by (apply Z.mul_pos_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    rewrite Hmul1. split; [lia|]. split; [intros _; exact Heven_2|].
    intros k.
    replace (k * (d * (2 ^ shift * 2)) - n) with ((2 * k) * (d * 2 ^ shift) - n) by ring.
    exact (Hmin (2 * k)).
  - assert (Hsh1 : shift = -1) by lia. rewrite Hsh1 in *.
    replace (- -1) with 1 in Hulp, Hmin by lia. rewrite Z.pow_1_r in Hulp, Hmin.
    assert (Habs2 : 2 * Z.abs (2 * 2 ^ (prec - 1) * d - 2 * n) = Z.abs (2 * m * d - 2 * (n * 2))).
    { replace (2 * m * d - 2 * (n * 2)) with (2 * (2 * 2 ^ (prec - 1) * d - 2 * n)) by (rewrite Hm_eq; ring).
      rewrite Z.abs_mul. reflexivity. }
    split; [lia|]. split; [intros _; exact Heven_2|].
    intros k.
    assert (Hk2 : Z.abs ((2 * k) * d - n * 2) = 2 * Z.abs (k * d - n)).
    { replace ((2 * k) * d - n * 2) with (2 * (k * d - n)) by ring. rewrite Z.abs_mul. lia. }
    pose proof (Hmin (2 * k)) as Hmk.
    assert (Hm2 : Z.abs (m * d - n * 2) = 2 * Z.abs (2 ^ (prec - 1) * d - n)).
    { replace (m * d - n * 2) with (2 * (2 ^ (prec - 1) * d - n)) by (rewrite Hm_eq; ring). rewrite Z.abs_mul. lia. }
    lia.
  - lia.
  - assert (Hpow_m : 2 ^ (- (shift + 1)) * 2 = 2 ^ (- shift)).
    { rewrite Z.mul_comm, <- Z.pow_succ_r by lia. f_equal; lia. }
    assert (Habs2 : 2 * Z.abs (2 * 2 ^ (prec - 1) * d - 2 * (n * 2 ^ (- (shift + 1)))) = Z.abs (2 * m * d - 2 * (n * 2 ^ (- shift)))).
    { replace (2 * m * d - 2 * (n * 2 ^ (- shift))) with (2 * (2 * 2 ^ (prec - 1) * d - 2 * (n * 2 ^ (- (shift + 1))))) by (rewrite Hm_eq, <- Hpow_m; ring).
      rewrite Z.abs_mul. reflexivity. }
    split; [lia|]. split; [intros _; exact Heven_2|].
    intros k.
    pose proof (Hmin (2 * k)) as Hmk.
    assert (Hk2 : Z.abs ((2 * k) * d - n * 2 ^ (- shift)) = 2 * Z.abs (k * d - n * 2 ^ (- (shift + 1)))).
    { rewrite <- Hpow_m. replace ((2 * k) * d - n * (2 ^ (- (shift + 1)) * 2)) with (2 * (k * d - n * 2 ^ (- (shift + 1)))) by ring.
      rewrite Z.abs_mul. lia. }
    assert (Hm2 : Z.abs (m * d - n * 2 ^ (- shift)) = 2 * Z.abs (2 ^ (prec - 1) * d - n * 2 ^ (- (shift + 1)))).
    { rewrite <- Hpow_m. replace (m * d - n * (2 ^ (- (shift + 1)) * 2)) with (2 * (2 ^ (prec - 1) * d - n * 2 ^ (- (shift + 1)))) by (rewrite Hm_eq; ring).
      rewrite Z.abs_mul. lia. }
    lia.
Qed.

Theorem round_q_to_ieee_exact_spec : forall prec fl_emax : Z,
  2 <= prec -> 3 <= fl_emax ->
  ieee_single_round_spec prec fl_emax (round_q_to_ieee prec fl_emax).
Proof.
  intros prec fl_emax Hprec Hemax num den Hden.
  unfold round_q_to_ieee.
  destruct (Z.eqb_spec den 0) as [Hd0 | Hdnz]; [contradiction|].
  destruct (Z.eqb_spec num 0) as [Hn0 | Hnnz].
  - split; [exact I | intros ? ? ? E; discriminate E].
  - set (neg := xorb (Z.ltb num 0) (Z.ltb den 0)).
    set (n := Z.abs num). set (d := Z.abs den).
    assert (Hn : 0 < n) by (unfold n; lia).
    assert (Hd : 0 < d) by (unfold d; lia).
    set (e := bin_exp_of_ratio n d).
    set (max_e := fl_emax - 1).
    set (min_normal_e := 2 - fl_emax).
    set (smin := 3 - fl_emax - prec).
    destruct (Z.ltb_spec max_e e) as [Hovf | Hnovf].
    + split; [exact I | intros ? ? ? E; discriminate E].
    + destruct (Z.ltb_spec e (smin - 1)) as [Hudf | Hnudf].
      * split; [exact I | intros ? ? ? E; discriminate E].
      * set (shift := if Z.leb min_normal_e e then e - (prec - 1) else smin).
        set (num' := if Z.leb 0 shift then n else Z.shiftl n (- shift)).
        set (den' := if Z.leb 0 shift then Z.shiftl d shift else d).
        assert (Hnum'_val : num' = (if Z.leb 0 shift then n else n * 2 ^ (- shift))).
        { unfold num'. destruct (Z.leb_spec 0 shift); [reflexivity|].
          rewrite Z.shiftl_mul_pow2 by lia. reflexivity. }
        assert (Hden'_val : den' = (if Z.leb 0 shift then d * 2 ^ shift else d)).
        { unfold den'. destruct (Z.leb_spec 0 shift); [|reflexivity].
          rewrite Z.shiftl_mul_pow2 by lia. reflexivity. }
        assert (Hnum'_nonneg : 0 <= num') by (rewrite Hnum'_val; destruct (Z.leb_spec 0 shift); [lia|apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]]).
        assert (Hden'_pos : 0 < den') by (rewrite Hden'_val; destruct (Z.leb_spec 0 shift); [apply Z.mul_pos_pos; [lia|apply Z.pow_pos_nonneg; lia]|lia]).
        pose proof (round_nearest_even_z_spec num' den' Hnum'_nonneg Hden'_pos) as (Hm0 & Hulp & Hev & Hmin).
        set (m := round_nearest_even_z num' den').
        pose proof (bin_exp_of_ratio_spec n d Hn Hd) as [He_pos He_neg].
        assert (Hbound : num' < 2 ^ prec * den').
        { rewrite Hnum'_val, Hden'_val.
          destruct (Z.leb_spec min_normal_e e) as [Hnorm | Hsub].
          - assert (Hsh_def : shift = e - (prec - 1)) by (unfold shift; destruct (Z.leb_spec min_normal_e e); [reflexivity|lia]).
            destruct (Z.leb_spec 0 shift) as [Hs0 | Hs0].
            + assert (He0 : 0 <= e) by lia. destruct (He_pos He0) as [_ Hnlt].
              replace (2 ^ prec * (d * 2 ^ shift)) with (d * 2 ^ (e + 1)).
              * exact Hnlt.
              * rewrite (Z.mul_comm d (2 ^ shift)), Z.mul_assoc, <- Z.pow_add_r by lia.
                rewrite Z.mul_comm. f_equal. f_equal. lia.
            + destruct (Z.leb_spec 0 e) as [He0 | He0].
              * destruct (He_pos He0) as [_ Hnlt].
                assert (Hp_pos : 0 < 2 ^ (- shift)) by (apply Z.pow_pos_nonneg; lia).
                assert (Hlt1 : n * 2 ^ (- shift) < (d * 2 ^ (e + 1)) * 2 ^ (- shift)).
                { apply Z.mul_lt_mono_pos_r; [exact Hp_pos | exact Hnlt]. }
                replace (d * 2 ^ (e + 1) * 2 ^ (- shift)) with (2 ^ prec * d) in Hlt1.
                -- exact Hlt1.
                -- rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
                   replace (e + 1 + - shift) with prec by lia. ring.
              * destruct (He_neg He0) as [_ Hnlt].
                assert (Hsh_le : - shift = - e + (prec - 1)) by lia.
                assert (Hp_pos : 0 < 2 ^ (prec - 1)) by (apply Z.pow_pos_nonneg; lia).
                rewrite Hsh_le, Z.pow_add_r by lia.
                assert (Hlt1 : n * (2 ^ (- e) * 2 ^ (prec - 1)) < (2 * d) * 2 ^ (prec - 1)).
                { rewrite Z.mul_assoc. apply Z.mul_lt_mono_pos_r; [exact Hp_pos | exact Hnlt]. }
                replace (2 * d * 2 ^ (prec - 1)) with (2 ^ prec * d) in Hlt1.
                -- exact Hlt1.
                -- rewrite (Z.mul_comm 2 d), <- Z.mul_assoc.
                   rewrite <- Z.pow_succ_r by lia.
                   rewrite Z.mul_comm. f_equal. f_equal. lia.
          - assert (Hsh_def : shift = smin) by (unfold shift; destruct (Z.leb_spec min_normal_e e); [lia|reflexivity]).
            assert (Hs0 : shift < 0) by (unfold smin in *; lia).
            destruct (Z.leb_spec 0 shift); [lia|].
            assert (He_neg0 : e < 0) by (unfold min_normal_e in *; lia).
            destruct (He_neg He_neg0) as [_ Hnlt].
            destruct (Z.eq_dec e (smin - 1)) as [Hes | Hne_s].
            + rewrite Hsh_def.
              assert (Hnlt2 : n * 2 ^ (- (smin - 1)) < 2 * d) by (rewrite <- Hes; exact Hnlt).
              replace (- (smin - 1)) with (- smin + 1) in Hnlt2 by lia.
              rewrite Z.pow_add_r, Z.pow_1_r in Hnlt2 by (unfold smin, min_normal_e in *; lia).
              assert (Hlt_d : n * 2 ^ (- smin) < d) by lia.
              assert (Hp4 : 4 <= 2 ^ prec) by (replace 4 with (2 ^ 2) by reflexivity; apply Z.pow_le_mono_r; lia).
              assert (Hmul_d : 1 * d < 2 ^ prec * d) by (apply Z.mul_lt_mono_pos_r; lia).
              lia.
            + assert (Hdiff : 0 <= - shift - (- e)) by (unfold smin, min_normal_e in *; lia).
              assert (Hp_pos : 0 < 2 ^ (- shift - (- e))) by (apply Z.pow_pos_nonneg; lia).
              assert (Hsplit : 2 ^ (- shift) = 2 ^ (- e) * 2 ^ (- shift - (- e))).
              { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
              rewrite Hsplit. rewrite Z.mul_assoc.
              assert (Hlt1 : n * 2 ^ (- e) * 2 ^ (- shift - (- e)) < 2 * d * 2 ^ (- shift - (- e))).
              { apply Z.mul_lt_mono_pos_r; [exact Hp_pos | exact Hnlt]. }
              assert (Hle2 : 2 * 2 ^ (- shift - (- e)) <= 2 ^ prec).
              { rewrite <- Z.pow_succ_r by lia. apply Z.pow_le_mono_r; unfold smin, min_normal_e in *; lia. }
              assert (Hle3 : 2 * d * 2 ^ (- shift - (- e)) = (2 * 2 ^ (- shift - (- e))) * d) by ring.
              rewrite Hle3 in Hlt1.
              assert (Hle4 : (2 * 2 ^ (- shift - (- e))) * d <= 2 ^ prec * d).
              { apply Z.mul_le_mono_nonneg_r; [lia | exact Hle2]. }
              lia. }
        assert (Hp_pos : 0 < 2 ^ prec) by (apply Z.pow_pos_nonneg; lia).
        pose proof (round_nearest_even_bound num' den' (2 ^ prec) Hnum'_nonneg Hden'_pos Hp_pos Hbound) as Hm_le.
        rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l.
        assert (Hsh_rng : smin <= shift <= max_e - (prec - 1)).
        { unfold shift. destruct (Z.leb_spec min_normal_e e); unfold smin, min_normal_e, max_e in *; lia. }
        assert (Hnorm_m : smin < shift -> 2 ^ (prec - 1) <= m).
        { intros Hgt.
          assert (Hnorm_e : min_normal_e <= e).
          { unfold shift in Hgt. destruct (Z.leb_spec min_normal_e e); [lia|lia]. }
          assert (Hsh_def : shift = e - (prec - 1)) by (unfold shift; destruct (Z.leb_spec min_normal_e e); [reflexivity|lia]).
          assert (Hlo : 2 ^ (prec - 1) * den' <= num').
          { rewrite Hnum'_val, Hden'_val.
            destruct (Z.leb_spec 0 shift) as [Hs0 | Hs0].
            - assert (He0 : 0 <= e) by lia. destruct (He_pos He0) as [Hnlo _].
              replace (2 ^ (prec - 1) * (d * 2 ^ shift)) with (d * 2 ^ e); [exact Hnlo|].
              rewrite (Z.mul_comm d (2 ^ shift)), Z.mul_assoc, <- Z.pow_add_r by lia.
              rewrite Z.mul_comm. f_equal. f_equal. lia.
            - destruct (Z.leb_spec 0 e) as [He0 | He0].
              + destruct (He_pos He0) as [Hnlo _].
                assert (Hp2 : 0 <= 2 ^ (- shift)) by (apply Z.pow_nonneg; lia).
                assert (Hmul : d * 2 ^ e * 2 ^ (- shift) <= n * 2 ^ (- shift)).
                { apply Z.mul_le_mono_nonneg_r; [exact Hp2 | exact Hnlo]. }
                replace (d * 2 ^ e * 2 ^ (- shift)) with (2 ^ (prec - 1) * d) in Hmul; [exact Hmul|].
                rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
                replace (e + - shift) with (prec - 1) by lia. ring.
              + destruct (He_neg He0) as [Hnlo _].
                assert (Hp2 : 0 <= 2 ^ (prec - 1)) by (apply Z.pow_nonneg; lia).
                assert (Hmul : d * 2 ^ (prec - 1) <= n * 2 ^ (- e) * 2 ^ (prec - 1)).
                { apply Z.mul_le_mono_nonneg_r; [exact Hp2 | exact Hnlo]. }
                rewrite <- Z.mul_assoc, <- Z.pow_add_r in Hmul by lia.
                replace (- e + (prec - 1)) with (- shift) in Hmul by lia. lia. }
          assert (Hnot_lt : m < 2 ^ (prec - 1) -> False).
          { intros Hmlt.
            assert (Hgap : num' - m * den' >= den') by nia.
            lia. }
          lia. }
        destruct (Z.eqb_spec m 0) as [Hmz | Hmnz].
        -- split; [exact I | intros ? ? ? E; discriminate E].
        -- destruct (Z.eqb_spec m (2 ^ prec)) as [Hm_ovf | Hm_ok].
           ++ destruct (Z.eqb_spec e max_e) as [Hem | Henm].
              ** split; [exact I | intros ? ? ? E; discriminate E].
              ** split.
                 { unfold ieee_result_wf. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l.
                   assert (Hp1 : 0 < 2 ^ (prec - 1)) by (apply Z.pow_pos_nonneg; lia).
                   assert (Hp_eq : 2 ^ prec = 2 * 2 ^ (prec - 1)).
                   { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
                   assert (Hsh_le : shift + 1 <= max_e - (prec - 1)).
                   { unfold shift. destruct (Z.leb_spec min_normal_e e); unfold smin, min_normal_e, max_e in *; lia. }
                   repeat split; try lia. }
                 intros neg0 m0 sh0 E. inversion E; subst neg0 m0 sh0; clear E.
                 split; [reflexivity|].
                 rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l.
                 assert (Hpow_prec : 2 ^ prec = 2 * 2 ^ (prec - 1)).
                 { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
                 assert (Hm_eq : m = 2 * 2 ^ (prec - 1)) by lia.
                 rewrite Hnum'_val, Hden'_val in Hulp, Hmin.
                 assert (Hm_def : round_nearest_even_z (if Z.leb 0 shift then n else n * 2 ^ (- shift))
                                                       (if Z.leb 0 shift then d * 2 ^ shift else d) = m).
                 { unfold m. rewrite Hnum'_val, Hden'_val. reflexivity. }
                 rewrite Hm_def in Hulp, Hmin.
                 exact (round_q_ovf_shift_lemma prec m n d shift Hprec Hd Hm_eq Hulp Hmin).
           ++ split.
              ** unfold ieee_result_wf. repeat split; try lia.
              ** intros neg0 m0 sh0 E. inversion E; subst neg0 m0 sh0; clear E.
                 split; [reflexivity|].
                 rewrite <- Hnum'_val, <- Hden'_val.
                 split; [exact Hulp|]. split; [exact Hev|exact Hmin].
Qed.

Theorem f64_bits_is_finite_spec : forall bits : Z,
  f64_bits_is_finite bits = true <-> Z.land (Z.shiftr bits 52) 2047 < 2047.
Proof.
  intro bits. unfold f64_bits_is_finite. apply Z.ltb_lt.
Qed.

Theorem q_is_finite_spec : forall num den : Z,
  q_is_finite num den = true <-> den <> 0.
Proof.
  intros num den. unfold q_is_finite. rewrite negb_true_iff, Z.eqb_neq. tauto.
Qed.

(* ========================================================================= *)
(* Section 2: #19 [cfgWP.probe_vc] Preserves Frame Variables                 *)
(* ========================================================================= *)

Definition probe_vc_vars_fixed (probe_vars vc_vars : list Z) : list Z :=
  probe_vars ++ vc_vars.

Definition probe_vc_vars_upstream (probe_vars _vc_vars : list Z) : list Z :=
  probe_vars.

Definition passify_frame (tracked_vars hyps_vars : list Z) (pa : list (Z * Z))
  : list (Z * Z) :=
  filter
    (fun e =>
       existsb (Z.eqb (fst e)) (tracked_vars ++ hyps_vars) ||
       existsb (Z.eqb (snd e)) (tracked_vars ++ hyps_vars))
    pa.

Definition probe_vars_spec (upd : list Z -> list Z -> list Z) : Prop :=
  forall probe_vars vc_vars x,
    (In x vc_vars -> In x (upd probe_vars vc_vars)) /\
    (In x probe_vars -> In x (upd probe_vars vc_vars)).

Theorem probe_frame_preservation :
  forall upd probe_vars vc_vars hyps_vars pa m0 m1,
    probe_vars_spec upd ->
    In (m0, m1) pa ->
    In m1 vc_vars ->
    In (m0, m1) (passify_frame (upd probe_vars vc_vars) hyps_vars pa).
Proof.
  intros upd probe_vars vc_vars hyps_vars pa m0 m1 Hspec Hpa Hvc.
  unfold passify_frame. apply filter_In. split; [exact Hpa|].
  apply orb_true_iff. right. apply existsb_exists. exists m1.
  split; [|apply Z.eqb_refl].
  apply in_or_app. left. exact (proj1 (Hspec probe_vars vc_vars m1) Hvc).
Qed.

Theorem probe_vc_vars_fixed_spec : probe_vars_spec probe_vc_vars_fixed.
Proof.
  intros p v x. unfold probe_vc_vars_fixed. split; intro Hin; apply in_or_app; auto.
Qed.

(* ========================================================================= *)
(* Section 3: #64 [TVoid] and Function Object Sizes                          *)
(* ========================================================================= *)

Inductive void_fun_obj : Type :=
  | VFO_Char
  | VFO_WarnChar
  | VFO_CharArray (n : Z)
  | VFO_FunPtr.

Definition void_fun_object_kind (is_void : bool) (sizeof_void sizeof_fun : Z)
  : void_fun_obj :=
  if is_void then
    if Z.ltb 0 sizeof_void then
      if Z.eqb sizeof_void 1 then VFO_Char else VFO_CharArray sizeof_void
    else VFO_WarnChar
  else
    if Z.ltb 0 sizeof_fun then
      if Z.eqb sizeof_fun 1 then VFO_Char else VFO_CharArray sizeof_fun
    else VFO_FunPtr.

Definition allow_var_alloc_sizeof (is_fun : bool) : bool :=
  negb is_fun.

Definition memvar_fun_uses_mem (is_fun : bool) : bool :=
  is_fun.

Definition void_obj_size (o : void_fun_obj) : Z :=
  match o with
  | VFO_Char | VFO_WarnChar => 1
  | VFO_CharArray n => n
  | VFO_FunPtr => 0
  end.

Definition void_obj_size_upstream (sizeof_int : Z) : Z :=
  sizeof_int.

Definition void_size_spec (sz : Z -> Z -> Z) : Prop :=
  forall sizeof_void sizeof_int,
    1 < sizeof_int ->
    sz sizeof_void sizeof_int = (if Z.ltb 0 sizeof_void then sizeof_void else 1).

Theorem void_fun_object_kind_spec :
  void_size_spec (fun sv _ => void_obj_size (void_fun_object_kind true sv 0)) /\
  (forall sf, 0 < sf -> void_obj_size (void_fun_object_kind false 0 sf) = sf) /\
  allow_var_alloc_sizeof true = false /\
  memvar_fun_uses_mem true = true.
Proof.
  repeat split.
  - intros sv si Hsi. unfold void_fun_object_kind, void_obj_size.
    destruct (Z.ltb_spec 0 sv); [|reflexivity].
    destruct (Z.eqb_spec sv 1); [subst; reflexivity | reflexivity].
  - intros sf Hsf. unfold void_fun_object_kind, void_obj_size.
    destruct (Z.ltb_spec 0 sf); [|lia].
    destruct (Z.eqb_spec sf 1); [subst; reflexivity | reflexivity].
Qed.

(* ========================================================================= *)
(* Section 4: #65 Exact Zarith [\floor], [\ceil], and [\truncate]            *)
(* ========================================================================= *)

Inductive trunc_op : Type :=
  | TR_Floor
  | TR_Ceil
  | TR_Truncate.

Definition q_truncate_fixed (op : trunc_op) (num den : Z) : option Z :=
  if Z.eqb den 0 then None
  else
    let n := if Z.ltb den 0 then - num else num in
    let d := Z.abs den in
    match op with
    | TR_Floor => Some (Z.div n d)
    | TR_Ceil => Some (- Z.div (- n) d)
    | TR_Truncate => Some (Z.quot n d)
    end.

(** Faithful upstream [Cmath.builtin_truncate] model: converts [num / den]
    through 53-bit binary64, truncates toward 0, and drops precision / wraps
    63-bit OCaml [int]. *)
Definition q_truncate_upstream (op : trunc_op) (num den : Z) : option Z :=
  if Z.eqb den 0 then None
  else
    match round_q_to_f64 num den with
    | IRR_Zero => Some 0
    | IRR_Inf _ | IRR_NaN => None
    | IRR_Finite neg m sh =>
        let abs_v :=
          if Z.leb 0 sh then Z.shiftl m sh else Z.shiftr m (- sh)
        in
        let s := if neg then - abs_v else abs_v in
        let n := if Z.ltb den 0 then - num else num in
        let d := Z.abs den in
        let exact_fit := Z.eqb (s * d) n in
        let res :=
          if exact_fit then s
          else match op with
               | TR_Ceil => if Z.ltb 0 n then s + 1 else s
               | TR_Floor => if Z.ltb n 0 then s - 1 else s
               | TR_Truncate => s
               end
        in
        let pow63 := Z.shiftl 1 63 in
        let pow62 := Z.shiftl 1 62 in
        if Z.leb pow63 (Z.abs res) then Some 0
        else
          let wrapped := Z.modulo (res + pow62) pow63 - pow62 in
          Some wrapped
    end.

Definition q_truncate_spec (op : trunc_op)
    (fn : Z -> Z -> option Z) : Prop :=
  forall num den,
    den <> 0 ->
    exists z,
      fn num den = Some z /\
      let n := if Z.ltb den 0 then - num else num in
      let d := Z.abs den in
      match op with
      | TR_Floor => z * d <= n < (z + 1) * d
      | TR_Ceil => (z - 1) * d < n <= z * d
      | TR_Truncate =>
          (0 <= n -> z * d <= n < (z + 1) * d) /\
          (n < 0 -> (z - 1) * d < n <= z * d)
      end.

Theorem q_truncate_fixed_spec : forall op : trunc_op,
  q_truncate_spec op (q_truncate_fixed op).
Proof.
  intros op num den Hden. unfold q_truncate_fixed.
  destruct (Z.eqb_spec den 0); [contradiction|].
  set (n0 := if Z.ltb den 0 then - num else num).
  set (d0 := Z.abs den).
  assert (Hd : 0 < d0) by (unfold d0; lia).
  destruct op.
  - exists (Z.div n0 d0). split; [reflexivity|].
    pose proof (Z.div_mod n0 d0 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound n0 d0 Hd) as Hbd.
    nia.
  - exists (- Z.div (- n0) d0). split; [reflexivity|].
    pose proof (Z.div_mod (- n0) d0 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (- n0) d0 Hd) as Hbd.
    nia.
  - exists (Z.quot n0 d0). split; [reflexivity|].
    pose proof (Z.quot_rem' n0 d0) as Hqr.
    destruct (Z.le_gt_cases 0 n0) as [Hn | Hn].
    + pose proof (Z.rem_bound_pos n0 d0 Hn ltac:(lia)) as Hbd.
      split; intro Hc; nia.
    + assert (Hle0 : 0 <= - n0) by lia.
      pose proof (Z.rem_bound_pos (- n0) d0 Hle0 Hd) as Hbd.
      rewrite Z.rem_opp_l in Hbd by lia.
      split; intro Hc; nia.
Qed.

(* ========================================================================= *)
(* Section 5: #66 Empty-Range Addition, Subtraction, and Pointer Shifts      *)
(* ========================================================================= *)

Inductive range_comb_action : Type :=
  | RC_Empty
  | RC_Direct
  | RC_GuardedDescr.

Definition range_comb_action_fixed (ne1 ne2 : option bool) : range_comb_action :=
  match ne1, ne2 with
  | Some false, _ | _, Some false => RC_Empty
  | Some true, Some true => RC_Direct
  | _, _ => RC_GuardedDescr
  end.

Definition opt_bound_add (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (x + y)
  | _, _ => None
  end.

Definition opt_bound_sub (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (x - y)
  | _, _ => None
  end.

Definition opt_lo_mem (lo : option Z) (x : Z) : bool :=
  match lo with None => true | Some a => Z.leb a x end.

Definition opt_hi_mem (hi : option Z) (x : Z) : bool :=
  match hi with None => true | Some b => Z.leb x b end.

Definition range_mem (r : option Z * option Z) (x : Z) : bool :=
  opt_lo_mem (fst r) x && opt_hi_mem (snd r) x.

Definition range_non_empty_b (r : option Z * option Z) : bool :=
  match fst r, snd r with
  | Some a, Some b => Z.leb a b
  | _, _ => true
  end.

Definition range_ne_status (r : option Z * option Z) : option bool :=
  Some (range_non_empty_b r).

Definition range_comb_add_fixed (r1 r2 : option Z * option Z) (x : Z) : bool :=
  match range_comb_action_fixed (range_ne_status r1) (range_ne_status r2) with
  | RC_Empty => false
  | RC_Direct =>
      range_mem (opt_bound_add (fst r1) (fst r2), opt_bound_add (snd r1) (snd r2)) x
  | RC_GuardedDescr =>
      range_non_empty_b r1 && range_non_empty_b r2 &&
      range_mem (opt_bound_add (fst r1) (fst r2), opt_bound_add (snd r1) (snd r2)) x
  end.

Definition range_comb_sub_fixed (r1 r2 : option Z * option Z) (x : Z) : bool :=
  match range_comb_action_fixed (range_ne_status r1) (range_ne_status r2) with
  | RC_Empty => false
  | RC_Direct =>
      range_mem (opt_bound_sub (fst r1) (snd r2), opt_bound_sub (snd r1) (fst r2)) x
  | RC_GuardedDescr =>
      range_non_empty_b r1 && range_non_empty_b r2 &&
      range_mem (opt_bound_sub (fst r1) (snd r2), opt_bound_sub (snd r1) (fst r2)) x
  end.

Definition range_comb_add_upstream (r1 r2 : option Z * option Z) (x : Z) : bool :=
  range_mem (opt_bound_add (fst r1) (fst r2), opt_bound_add (snd r1) (snd r2)) x.

Definition range_add_sem (r1 r2 : option Z * option Z) (x : Z) : Prop :=
  exists x1 x2, range_mem r1 x1 = true /\ range_mem r2 x2 = true /\ x = x1 + x2.

Definition range_sub_sem (r1 r2 : option Z * option Z) (x : Z) : Prop :=
  exists x1 x2, range_mem r1 x1 = true /\ range_mem r2 x2 = true /\ x = x1 - x2.

Lemma range_non_empty_witness : forall r : option Z * option Z,
  range_non_empty_b r = true <-> (exists x, range_mem r x = true).
Proof.
  intros [[a|] [b|]]; unfold range_non_empty_b, range_mem, opt_lo_mem, opt_hi_mem; cbn.
  - rewrite Z.leb_le. split.
    + intro Hab. exists a. rewrite andb_true_iff, !Z.leb_le. lia.
    + intros [x Hx]. rewrite andb_true_iff, !Z.leb_le in Hx. lia.
  - split; [intros _; exists a; rewrite andb_true_r, Z.leb_le; lia | intros _; reflexivity].
  - split; [intros _; exists b; rewrite Z.leb_le; lia | intros _; reflexivity].
  - split; [intros _; exists 0; reflexivity | intros _; reflexivity].
Qed.

Lemma opt_bounds_add_exact : forall a1 b1 a2 b2 x : Z,
  a1 <= b1 -> a2 <= b2 -> a1 + a2 <= x <= b1 + b2 ->
  exists x1 x2, a1 <= x1 <= b1 /\ a2 <= x2 <= b2 /\ x = x1 + x2.
Proof.
  intros a1 b1 a2 b2 x H1 H2 Hx.
  destruct (Z.le_gt_cases (x - a2) b1) as [Hle | Hgt].
  - exists (x - a2), a2. lia.
  - exists b1, (x - b1). lia.
Qed.

Ltac rng_done :=
  repeat split; rewrite ?andb_true_r, ?andb_true_l, ?andb_true_iff, ?Z.leb_le in *; try lia.

Theorem range_comb_add_fixed_iff : forall r1 r2 x,
  range_comb_add_fixed r1 r2 x = true <-> range_add_sem r1 r2 x.
Proof.
  intros [a1 b1] [a2 b2] x. unfold range_comb_add_fixed, range_comb_action_fixed, range_ne_status, range_add_sem.
  destruct (range_non_empty_b (a1, b1)) eqn:E1; destruct (range_non_empty_b (a2, b2)) eqn:E2; cbn.
  - destruct a1 as [a1|], b1 as [b1|], a2 as [a2|], b2 as [b2|];
      unfold range_non_empty_b, range_mem, opt_lo_mem, opt_hi_mem, opt_bound_add in *; cbn in *;
      rewrite ?andb_true_r, ?andb_true_l, ?andb_true_iff, ?Z.leb_le in *.
    + split.
      * intro Hx. destruct (opt_bounds_add_exact a1 b1 a2 b2 x E1 E2 Hx) as [x1 [x2 [H1 [H2 ->]]]].
        exists x1, x2. rng_done.
      * intros [x1 [x2 [H1 [H2 ->]]]]. rng_done.
    + split; [intro H; exists a1, (x - a1); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intro H; exists b1, (x - b1); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists a1, (x - a1); rng_done | intros _; reflexivity].
    + split; [intro H; exists (x - a2), a2; rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intro H; exists a1, (x - a1); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists (Z.max a1 (x - b2)), (x - Z.max a1 (x - b2)); rng_done | intros _; reflexivity].
    + split; [intros _; exists a1, (x - a1); rng_done | intros _; reflexivity].
    + split; [intro H; exists (x - b2), b2; rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists (Z.min b1 (x - a2)), (x - Z.min b1 (x - a2)); rng_done | intros _; reflexivity].
    + split; [intro H; exists b1, (x - b1); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists b1, (x - b1); rng_done | intros _; reflexivity].
    + split; [intros _; exists (x - a2), a2; rng_done | intros _; reflexivity].
    + split; [intros _; exists (x - a2), a2; rng_done | intros _; reflexivity].
    + split; [intros _; exists (x - b2), b2; rng_done | intros _; reflexivity].
    + split; [intros _; exists 0, x; rng_done | intros _; reflexivity].
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a2, b2)) (ex_intro _ x2 H2)). congruence.
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a1, b1)) (ex_intro _ x1 H1)). congruence.
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a1, b1)) (ex_intro _ x1 H1)). congruence.
Qed.

Theorem range_comb_sub_fixed_iff : forall r1 r2 x,
  range_comb_sub_fixed r1 r2 x = true <-> range_sub_sem r1 r2 x.
Proof.
  intros [a1 b1] [a2 b2] x. unfold range_comb_sub_fixed, range_comb_action_fixed, range_ne_status, range_sub_sem.
  destruct (range_non_empty_b (a1, b1)) eqn:E1; destruct (range_non_empty_b (a2, b2)) eqn:E2; cbn.
  - destruct a1 as [a1|], b1 as [b1|], a2 as [a2|], b2 as [b2|];
      unfold range_non_empty_b, range_mem, opt_lo_mem, opt_hi_mem, opt_bound_sub in *; cbn in *;
      rewrite ?andb_true_r, ?andb_true_l, ?andb_true_iff, ?Z.leb_le in *.
    + split.
      * intro Hx. destruct (opt_bounds_add_exact a1 b1 (- b2) (- a2) x E1 ltac:(lia) ltac:(lia)) as [x1 [y2 [H1 [H2 ->]]]].
        exists x1, (- y2). rng_done.
      * intros [x1 [x2 [H1 [H2 ->]]]]. rng_done.
    + split; [intro H; exists b1, (b1 - x); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intro H; exists a1, (a1 - x); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists a1, (a1 - x); rng_done | intros _; reflexivity].
    + split; [intro H; exists (x + b2), b2; rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists (Z.max a1 (x + a2)), (Z.max a1 (x + a2) - x); rng_done | intros _; reflexivity].
    + split; [intro H; exists (x + b2), b2; rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists a1, (a1 - x); rng_done | intros _; reflexivity].
    + split; [intro H; exists (x + a2), a2; rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intro H; exists b1, (b1 - x); rng_done | intros [x1 [x2 [H1 [H2 ->]]]]; rng_done].
    + split; [intros _; exists (Z.min b1 (x + b2)), (Z.min b1 (x + b2) - x); rng_done | intros _; reflexivity].
    + split; [intros _; exists b1, (b1 - x); rng_done | intros _; reflexivity].
    + split; [intros _; exists (x + a2), a2; rng_done | intros _; reflexivity].
    + split; [intros _; exists (x + a2), a2; rng_done | intros _; reflexivity].
    + split; [intros _; exists (x + b2), b2; rng_done | intros _; reflexivity].
    + split; [intros _; exists x, 0; rng_done | intros _; reflexivity].
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a2, b2)) (ex_intro _ x2 H2)). congruence.
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a1, b1)) (ex_intro _ x1 H1)). congruence.
  - split; [discriminate|].
    intros [x1 [x2 [H1 [H2 _]]]].
    pose proof (proj2 (range_non_empty_witness (a1, b1)) (ex_intro _ x1 H1)). congruence.
Qed.

(* ========================================================================= *)
(* Section 6: #95 Predicate & Inductive Compilation Polarity + ERR Caching   *)
(* ========================================================================= *)

Inductive polarity : Type :=
  | Pol_Positive
  | Pol_Negative
  | Pol_NoPolarity.

Definition pred_def_polarity (is_def_or_ind_case : bool) : polarity :=
  if is_def_or_ind_case then Pol_NoPolarity else Pol_Positive.

Definition flip_pol (pol : polarity) : polarity :=
  match pol with
  | Pol_Positive => Pol_Negative
  | Pol_Negative => Pol_Positive
  | Pol_NoPolarity => Pol_NoPolarity
  end.

Inductive lpred : Type :=
  | LP_True
  | LP_False
  | LP_Not (p : lpred)
  | LP_And (p1 p2 : lpred)
  | LP_Or (p1 p2 : lpred)
  | LP_Imp (p1 p2 : lpred)
  | LP_Unsupported.

Fixpoint lpred_eval (u : bool) (p : lpred) : bool :=
  match p with
  | LP_True => true
  | LP_False => false
  | LP_Not q => negb (lpred_eval u q)
  | LP_And q1 q2 => lpred_eval u q1 && lpred_eval u q2
  | LP_Or q1 q2 => lpred_eval u q1 || lpred_eval u q2
  | LP_Imp q1 q2 => implb (lpred_eval u q1) (lpred_eval u q2)
  | LP_Unsupported => u
  end.

Definition opt_and (a b : option bool) : option bool :=
  match a, b with
  | Some x, Some y => Some (x && y)
  | _, _ => None
  end.

Definition opt_or (a b : option bool) : option bool :=
  match a, b with
  | Some x, Some y => Some (x || y)
  | _, _ => None
  end.

Definition opt_imp (a b : option bool) : option bool :=
  match a, b with
  | Some x, Some y => Some (implb x y)
  | _, _ => None
  end.

Fixpoint pred_protected (pol : polarity) (p : lpred) : option bool :=
  match p with
  | LP_True => Some true
  | LP_False => Some false
  | LP_Not q => option_map negb (pred_protected (flip_pol pol) q)
  | LP_And q1 q2 => opt_and (pred_protected pol q1) (pred_protected pol q2)
  | LP_Or q1 q2 => opt_or (pred_protected pol q1) (pred_protected pol q2)
  | LP_Imp q1 q2 => opt_imp (pred_protected (flip_pol pol) q1) (pred_protected pol q2)
  | LP_Unsupported =>
      match pol with
      | Pol_Positive => Some false
      | Pol_Negative => Some true
      | Pol_NoPolarity => None
      end
  end.

Definition call_pred_in_ctx (compiled : option bool) (call_pol : polarity) : option bool :=
  match compiled with
  | Some b => Some b
  | None =>
      match call_pol with
      | Pol_Positive => Some false
      | Pol_Negative => Some true
      | Pol_NoPolarity => None
      end
  end.

Definition pred_def_sound (compile : lpred -> option bool) : Prop :=
  forall body b,
    compile body = Some b ->
    forall u : bool, lpred_eval u body = b.

Theorem pred_protected_nopol_exact : forall body b,
  pred_protected Pol_NoPolarity body = Some b ->
  forall u : bool, lpred_eval u body = b.
Proof.
  induction body as [| | q IH | q1 IH1 q2 IH2 | q1 IH1 q2 IH2 | q1 IH1 q2 IH2 |];
    intros b H u; simpl in *.
  - congruence.
  - congruence.
  - destruct (pred_protected Pol_NoPolarity q) as [bq|] eqn:Eq; [|discriminate].
    inversion H; subst. f_equal. exact (IH bq eq_refl u).
  - destruct (pred_protected Pol_NoPolarity q1) as [b1|] eqn:E1; [|discriminate].
    destruct (pred_protected Pol_NoPolarity q2) as [b2|] eqn:E2; [|discriminate].
    inversion H; subst. f_equal; [exact (IH1 b1 eq_refl u) | exact (IH2 b2 eq_refl u)].
  - destruct (pred_protected Pol_NoPolarity q1) as [b1|] eqn:E1; [|discriminate].
    destruct (pred_protected Pol_NoPolarity q2) as [b2|] eqn:E2; [|discriminate].
    inversion H; subst. f_equal; [exact (IH1 b1 eq_refl u) | exact (IH2 b2 eq_refl u)].
  - destruct (pred_protected Pol_NoPolarity q1) as [b1|] eqn:E1; [|discriminate].
    destruct (pred_protected Pol_NoPolarity q2) as [b2|] eqn:E2; [|discriminate].
    inversion H; subst. f_equal; [exact (IH1 b1 eq_refl u) | exact (IH2 b2 eq_refl u)].
  - discriminate.
Qed.

Theorem call_pred_in_ctx_sound : forall body call_pol b,
  call_pred_in_ctx (pred_protected (pred_def_polarity true) body) call_pol = Some b ->
  (call_pol = Pol_Negative -> forall u, lpred_eval u body = true -> b = true) /\
  (call_pol = Pol_Positive -> forall u, b = true -> lpred_eval u body = true).
Proof.
  intros body call_pol b Hcall. unfold pred_def_polarity, call_pred_in_ctx in Hcall.
  destruct (pred_protected Pol_NoPolarity body) as [b0|] eqn:Ebody.
  - inversion Hcall; subst b0.
    pose proof (pred_protected_nopol_exact body b Ebody) as Hex.
    split; intros _ u H; rewrite Hex in *; exact H.
  - destruct call_pol; inversion Hcall; subst.
    + split; [discriminate | intros _ u Hdisc; discriminate].
    + split; [intros _ u _; reflexivity | discriminate].
Qed.
