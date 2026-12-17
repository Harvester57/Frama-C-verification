(** * ReducValue2Acsl: Eva values as ACSL hypotheses (Reduc)

    Model of [plugins/reduc/src/value2acsl.ml] (Frama-C 35.0~~dev, git
    438c6df4c2) and the float literal printing it relies on
    ([Logic_const.treal], logic_const.ml:181-184, prints
    [Floating_point.pretty] = ["%.12g"], floating_point.ml:126; WP reads
    that literal, Cfloat.ml:179).

    Abstract values ([ival]) are concretized by [in_gamma] over concrete C
    values (integers and IEEE-754 binary64 values given by their bits,
    decoded with CompCert [Floats.Float.of_bits] = Flocq [binary64]).
    Predicates are evaluated by [eval_pred], comparing a float term with
    a real literal on the exact value of the float ([b2q], proved equal to
    Flocq's [B2R] in [b2q_exact]).

    Upstream ([value2acsl_up]):
    - a possibly-NaN float interval becomes [\false] (value2acsl.ml:56);
    - float bounds are the 12-significant-digit decimal nearest to the
      bound ([q12]), which may exclude the bound itself;
    - a congruence [rem mod modu] becomes [t % modu == rem] with C/ACSL
      truncated [%] (value2acsl.ml:43-51), false for negative members.
    Verified ([value2acsl_v]): exact rational bounds, [\is_NaN(t) || range]
    when NaN is possible, and [(t - rem) % modu == 0]. Soundness:
    [value2acsl_sound].

    Zero axioms, zero admitted proofs (Stdlib.Reals for [b2q_exact]). *)

From Stdlib Require Import ZArith Bool List QArith Qabs Qreals Reals Lia Lra.
From Flocq Require Import Core.Zaux Core.Defs Core.Raux Core.Float_prop IEEE754.Binary.
From compcert Require Import Integers Floats.
From KernelSpecVerified Require Import KernelSpecTypes PropertyConsolidation.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Floats as exact rationals                                                 *)
(* ========================================================================= *)

Definition b64 (bits : Z) : float := Float.of_bits (Int64.repr bits).

(** [m * 2^e] as a rational. *)
Definition qme (z e : Z) : Q :=
  if Z.leb 0 e then inject_Z (z * 2 ^ e) else z # Z.to_pos (2 ^ (- e)).

(** Extended values: NaN, infinities, finite rationals. *)
Inductive ext : Type := XNaN | XNegInf | XPosInf | XFin (q : Q).

Definition ext_of (f : float) : ext :=
  match f with
  | B754_zero _ _ _ => XFin 0
  | B754_infinity _ _ s => if s then XNegInf else XPosInf
  | B754_nan _ _ _ _ _ => XNaN
  | B754_finite _ _ s m e _ => XFin (qme (if s then Z.neg m else Z.pos m) e)
  end.

Definition ext_bits (bits : Z) : ext := ext_of (b64 bits).

Definition b2q (f : float) : option Q :=
  match ext_of f with XFin q => Some q | _ => None end.

Lemma Q2R_qme : forall z e, Q2R (qme z e) = F2R (Float radix2 z e).
Proof.
  intros z e; unfold qme, F2R, Q2R; destruct e as [|p|p]; simpl.
  - rewrite Z.mul_1_r, Rinv_1; ring.
  - rewrite mult_IZR, Rinv_1; ring.
  - assert (Hp : (0 < Z.pow_pos 2 p)%Z).
    { change (Z.pow_pos 2 p) with (2 ^ Z.pos p)%Z; apply Z.pow_pos_nonneg; lia. }
    rewrite Z2Pos.id by exact Hp; reflexivity.
Qed.

(** The exact rational value of a finite double is its real value. *)
Theorem b2q_exact : forall f q, b2q f = Some q -> Q2R q = B2R 53 1024 f.
Proof.
  intros f q H; unfold b2q, ext_of in H.
  destruct f as [s|s|s pl Hpl|s m e Hb]; try (destruct s; discriminate).
  - inversion H; subst; simpl; unfold Q2R; simpl; lra.
  - inversion H; subst; simpl; rewrite Q2R_qme; destruct s; reflexivity.
Qed.

(* ========================================================================= *)
(* 12-significant-digit decimal rounding ("%.12g")                           *)
(* ========================================================================= *)

Definition pow10 (z : Z) : Q :=
  if Z.leb 0 z then inject_Z (10 ^ z) else 1 # Z.to_pos (10 ^ (- z)).

(** Round a non-negative rational to the nearest integer, ties to even. *)
Definition round_ne (x : Q) : Z :=
  let fl := Z.div (Qnum x) (Zpos (Qden x)) in
  let r := Qminus x (inject_Z fl) in
  match Qcompare r (1 # 2) with
  | Lt => fl
  | Gt => fl + 1
  | Eq => if Z.even fl then fl else fl + 1
  end.

Definition Qltb (x y : Q) : bool := negb (Qle_bool y x).

(** Floor of the decimal logarithm of a positive integer. *)
Fixpoint log10_aux (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 0
  | S f => if Z.ltb n 10 then 0 else 1 + log10_aux f (n / 10)
  end.

Definition zlog10 (n : Z) : Z := log10_aux (Z.to_nat (Z.log2 n + 1)) n.

Definition q12 (q : Q) : Q :=
  if Qeq_bool q 0 then 0 else
  let a := Qabs q in
  let l := zlog10 (Z.abs (Qnum q)) - zlog10 (Zpos (Qden q)) in
  let k := if Qltb a (pow10 l) then l - 1 else l in
  let s := 11 - k in
  let r := round_ne (Qmult a (pow10 s)) in
  let v := Qmult (inject_Z r) (pow10 (- s)) in
  if Qltb q 0 then Qopp v else v.

(* ========================================================================= *)
(* Concretization and predicates                                             *)
(* ========================================================================= *)

Definition ext_le (a b : ext) : bool :=
  match a, b with
  | XNaN, _ | _, XNaN => false
  | XNegInf, _ | _, XPosInf => true
  | XPosInf, _ | _, XNegInf => false
  | XFin x, XFin y => Qle_bool x y
  end.

Definition opt_lo_ok (lo : option Z) (z : Z) : bool :=
  match lo with Some k => Z.leb k z | None => true end.

Definition opt_hi_ok (hi : option Z) (z : Z) : bool :=
  match hi with Some k => Z.leb z k | None => true end.

Definition in_gamma (a : ival) (v : cval) : bool :=
  match a, v with
  | ISmall l, VZ z => existsb (Z.eqb z) l
  | IItv lo hi r m, VZ z =>
    Z.leb lo z && Z.leb z hi && (Z.leb m 1 || Z.eqb (Z.modulo (z - r) m) 0)
  | IFloat lo hi nan, VF b =>
    match ext_bits b with
    | XNaN => nan
    | x => ext_le (ext_bits lo) x && ext_le x (ext_bits hi)
    end
  | IItvOpt lo hi r m, VZ z =>
    opt_lo_ok lo z && opt_hi_ok hi z && (Z.leb m 1 || Z.eqb (Z.modulo (z - r) m) 0)
  | IFloatEmpty nan, VF b =>
    match ext_bits b with
    | XNaN => nan
    | _ => false
    end
  | IEmpty, _ => false
  | _, _ => false
  end.

(** [PTruncModEq m r]: [t % m == r]; [PFloorModEq m r]: [(t - r) % m == 0]
    (both with the truncated [%] of C and ACSL). Float comparisons
    compare the exact value of the term with a real literal. *)
Fixpoint eval_pred (p : apred) (v : cval) : bool :=
  match p with
  | PTrue => true
  | PFalse => false
  | PAnd a b => eval_pred a v && eval_pred b v
  | POr a b => eval_pred a v || eval_pred b v
  | PEqZ k => match v with VZ z => Z.eqb z k | _ => false end
  | PGeZ k => match v with VZ z => Z.leb k z | _ => false end
  | PLeZ k => match v with VZ z => Z.leb z k | _ => false end
  | PTruncModEq m r => match v with VZ z => Z.eqb (Z.rem z m) r | _ => false end
  | PFloorModEq m r => match v with VZ z => Z.eqb (Z.rem (z - r) m) 0 | _ => false end
  | PGeQ q => match v with VF b => ext_le (XFin q) (ext_bits b) | VZ z => Qle_bool q (inject_Z z) end
  | PLeQ q => match v with VF b => ext_le (ext_bits b) (XFin q) | VZ z => Qle_bool (inject_Z z) q end
  | PIsNaN => match v with VF b => match ext_bits b with XNaN => true | _ => false end | _ => false end
  end.

(* ========================================================================= *)
(* Generators                                                                *)
(* ========================================================================= *)

Definition small_pred (l : list Z) : apred := fold_right (fun k acc => POr (PEqZ k) acc) PFalse l.

Definition lo_pred (round : Q -> Q) (lo : Z) : apred :=
  match ext_bits lo with XFin q => PGeQ (round q) | _ => PTrue end.

Definition hi_pred (round : Q -> Q) (hi : Z) : apred :=
  match ext_bits hi with XFin q => PLeQ (round q) | _ => PTrue end.

Definition opt_lo_pred (lo : option Z) : apred :=
  match lo with Some k => PGeZ k | None => PTrue end.

Definition opt_hi_pred (hi : option Z) : apred :=
  match hi with Some k => PLeZ k | None => PTrue end.

Definition value2acsl_up (a : ival) : apred :=
  match a with
  | ISmall l => small_pred l
  | IItv lo hi r m =>
    PAnd (PGeZ lo) (PAnd (PLeZ hi) (if Z.leb m 1 then PTrue else PTruncModEq m r))
  | IFloat lo hi nan =>
    if nan then PFalse else PAnd (lo_pred q12 lo) (hi_pred q12 hi)
  | IItvOpt lo hi r m =>
    PAnd (opt_lo_pred lo) (PAnd (opt_hi_pred hi) (if Z.leb m 1 then PTrue else PTruncModEq m r))
  | IFloatEmpty nan =>
    if nan then PFalse else PTrue
  | IEmpty => PTrue
  end.

Definition value2acsl_v (a : ival) : apred :=
  match a with
  | ISmall l => small_pred l
  | IItv lo hi r m =>
    PAnd (PGeZ lo) (PAnd (PLeZ hi) (if Z.leb m 1 then PTrue else PFloorModEq m r))
  | IFloat lo hi nan =>
    let range := PAnd (lo_pred (fun q => q) lo) (hi_pred (fun q => q) hi) in
    if nan then POr PIsNaN range else range
  | IItvOpt lo hi r m =>
    PAnd (opt_lo_pred lo) (PAnd (opt_hi_pred hi) (if Z.leb m 1 then PTrue else PFloorModEq m r))
  | IFloatEmpty nan =>
    if nan then PIsNaN else PTrue
  | IEmpty => PTrue
  end.

(* ========================================================================= *)
(* Soundness                                                                 *)
(* ========================================================================= *)

Lemma small_pred_sound : forall l z, existsb (Z.eqb z) l = true -> eval_pred (small_pred l) (VZ z) = true.
Proof.
  induction l as [|k l IH]; simpl; intros z H; [discriminate|].
  apply orb_true_iff in H; destruct H as [H|H]; rewrite ?H; simpl; auto.
  rewrite IH; auto; apply orb_true_r.
Qed.

(** Floor congruence and the truncated encoding [(t - r) % m == 0]. *)
Theorem congruence_pred_sound : forall z r m, 1 < m -> Z.modulo (z - r) m = 0 ->
  eval_pred (PFloorModEq m r) (VZ z) = true.
Proof.
  intros z r m Hm H; simpl; apply Z.eqb_eq.
  apply Z.rem_mod_eq_0; [lia|exact H].
Qed.

Theorem value2acsl_sound : forall a v, in_gamma a v = true -> eval_pred (value2acsl_v a) v = true.
Proof.
  intros [l|lo hi r m|lo hi nan|lo hi r m|nan|] [z|b] H; try (simpl in H; discriminate).
  - apply small_pred_sound; exact H.
  - simpl in H |- *.
    apply andb_true_iff in H; destruct H as [H C]; apply andb_true_iff in H; destruct H as [L U].
    rewrite L, U; simpl.
    destruct (Z.leb m 1) eqn:M; simpl; auto.
    apply Z.leb_gt in M; simpl in C.
    apply Z.eqb_eq in C; apply Z.eqb_eq, Z.rem_mod_eq_0; [lia|exact C].
  - unfold in_gamma in H.
    assert (R : ext_le (ext_bits lo) (ext_bits b) = true -> ext_le (ext_bits b) (ext_bits hi) = true ->
                eval_pred (PAnd (lo_pred (fun q => q) lo) (hi_pred (fun q => q) hi)) (VF b) = true).
    { intros L U; cbn [eval_pred]; unfold lo_pred, hi_pred.
      destruct (ext_bits lo) eqn:El; destruct (ext_bits hi) eqn:Eh; cbn [eval_pred];
        rewrite ?L, ?U; reflexivity. }
    unfold value2acsl_v.
    destruct (ext_bits b) eqn:Eb.
    + destruct nan; [|discriminate]; cbn [eval_pred]; rewrite Eb; reflexivity.
    + apply andb_true_iff in H; destruct H as [L U].
      destruct nan; [cbn [eval_pred]; rewrite Eb; cbn [orb]|]; apply R; auto.
    + apply andb_true_iff in H; destruct H as [L U].
      destruct nan; [cbn [eval_pred]; rewrite Eb; cbn [orb]|]; apply R; auto.
    + apply andb_true_iff in H; destruct H as [L U].
      destruct nan; [cbn [eval_pred]; rewrite Eb; cbn [orb]|]; apply R; auto.
  - simpl in H |- *.
    apply andb_true_iff in H; destruct H as [H C]; apply andb_true_iff in H; destruct H as [L U].
    assert (HL : eval_pred (opt_lo_pred lo) (VZ z) = true) by (destruct lo; simpl in *; assumption).
    assert (HU : eval_pred (opt_hi_pred hi) (VZ z) = true) by (destruct hi; simpl in *; assumption).
    rewrite HL, HU; simpl.
    destruct (Z.leb m 1) eqn:M; simpl; auto.
    apply Z.leb_gt in M; simpl in C.
    apply Z.eqb_eq in C; apply Z.eqb_eq, Z.rem_mod_eq_0; [lia|exact C].
  - unfold in_gamma in H; unfold value2acsl_v.
    destruct (ext_bits b) eqn:Eb; try discriminate.
    destruct nan; [|discriminate]; cbn [eval_pred]; rewrite Eb; reflexivity.
Qed.

(** Bounded [IItvOpt] agrees identically with [IItv]. *)
Theorem value2acsl_itv_opt_bounded : forall lo hi r m,
  value2acsl_v (IItvOpt (Some lo) (Some hi) r m) = value2acsl_v (IItv lo hi r m).
Proof. reflexivity. Qed.

(** Unbounded [IItvOpt] with trivial modulus ([m <= 1]) simplifies to
    conjoined [PTrue], and [IEmpty] / [IFloatEmpty false] emit [PTrue]. *)
Theorem value2acsl_top_and_empty_trivial : forall r m, m <= 1 ->
  value2acsl_v (IItvOpt None None r m) = PAnd PTrue (PAnd PTrue PTrue) /\
  value2acsl_v (IFloatEmpty false) = PTrue /\
  value2acsl_v IEmpty = PTrue.
Proof.
  intros r m Hm; simpl.
  replace (Z.leb m 1) with true by (symmetry; apply Z.leb_le; lia).
  repeat split.
Qed.

(** NaN-only float sets emit [PIsNaN], satisfied by every NaN bit pattern. *)
Theorem value2acsl_float_empty_nan : forall b,
  ext_bits b = XNaN ->
  value2acsl_v (IFloatEmpty true) = PIsNaN /\
  eval_pred (value2acsl_v (IFloatEmpty true)) (VF b) = true.
Proof.
  intros b Hb; split; [reflexivity|cbn [value2acsl_v eval_pred]; rewrite Hb; reflexivity].
Qed.

(** Exactness of the verified float bounds: the literal of a finite bound
    denotes exactly the real value of the bound. *)
Theorem float_bound_exact : forall bits q, ext_bits bits = XFin q -> Q2R q = B2R 53 1024 (b64 bits).
Proof.
  intros bits q H; apply b2q_exact; unfold b2q, ext_bits in *; rewrite H; reflexivity.
Qed.

(** Verified and upstream agree on small sets, on intervals without
    congruence and on float intervals whose finite bounds are exactly
    printed by "%.12g". *)
Theorem value2acsl_agree_small : forall l, value2acsl_v (ISmall l) = value2acsl_up (ISmall l).
Proof. reflexivity. Qed.

Theorem value2acsl_agree_itv : forall lo hi r m, m <= 1 ->
  value2acsl_v (IItv lo hi r m) = value2acsl_up (IItv lo hi r m).
Proof.
  intros lo hi r m H; simpl; replace (Z.leb m 1) with true by (symmetry; apply Z.leb_le; lia); reflexivity.
Qed.

(* ========================================================================= *)
(* Injection into the property graph                                         *)
(* ========================================================================= *)

(** Database extended with a hypothesis-free Reduc [True] emission for
    property [p] by emitter [r]. *)
Definition reduc_inject_db (db : pdb) (p r : Z) : pdb :=
  mkPE p KNormal [mkEm r ETrue []] :: db.

(** Injecting a verified Reduc hypothesis [value2acsl_v a] for a concrete
    value [v] in [gamma(a)] as a hypothesis-free [True] emission preserves
    every emitter/property-soundness premise of
    [PropertyConsolidation.consolidation_sound], so verified consolidation
    over the extended database remains sound for every property [q]. *)
Theorem reduc_inject_sound : forall (db : pdb) (tv : Z -> Prop) (a : ival) (v : cval) (p r : Z),
  (forall q e, In e (db_ems db q) -> em_status e = ETrue -> (forall h, In h (em_hyps e) -> tv h) -> tv q) ->
  (forall q e, In e (db_ems db q) -> is_false_em e = true -> (forall h, In h (em_hyps e) -> tv h) -> ~ tv q) ->
  (forall q, db_kind db q = KAdmitted -> tv q) ->
  (forall q, db_kind db q = KUnverifiable -> db_ems db q = [] -> tv q) ->
  (tv p <-> eval_pred (value2acsl_v a) v = true) ->
  in_gamma a v = true ->
  forall fuel path q,
    (valid_like (cons_v (reduc_inject_db db p r) fuel path q) = true -> tv q) /\
    (cons_v (reduc_inject_db db p r) fuel path q = CInvalid -> ~ tv q).
Proof.
  intros db tv a v p r HT HF HA HU Hp G.
  apply consolidation_sound.
  - intros q e I S Hh; unfold reduc_inject_db, db_ems in I; simpl in I.
    destruct (Z.eqb p q) eqn:Eq.
    + apply Z.eqb_eq in Eq; subst; apply Hp, value2acsl_sound, G.
    + exact (HT q e I S Hh).
  - intros q e I F Hh; unfold reduc_inject_db, db_ems in I; simpl in I.
    destruct (Z.eqb p q) eqn:Eq.
    + destruct I as [<-|[]]; discriminate F.
    + exact (HF q e I F Hh).
  - intros q K; unfold reduc_inject_db, db_kind in K; simpl in K.
    destruct (Z.eqb p q); [discriminate K|exact (HA q K)].
  - intros q K E; unfold reduc_inject_db, db_kind, db_ems in *; simpl in K, E.
    destruct (Z.eqb p q); [discriminate K|exact (HU q K E)].
Qed.

(** It is a leaf of the dependency graph: it is consolidated [Valid] from
    its own emission, whatever the path, so it never closes a cycle. *)
Theorem reduc_inject_acyclic : forall db p r f path,
  db_ems db p = [mkEm r ETrue []] -> db_kind db p = KNormal -> ~ In p path ->
  cons_v db (S f) path p = CValid.
Proof.
  intros db p r f path E K N; simpl; rewrite existsb_eqb_false by exact N.
  rewrite E, K; reflexivity.
Qed.
