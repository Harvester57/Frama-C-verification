(** * EvalExprs: abstract evaluation of Clight expressions

    Abstract evaluation of [Clight.expr] (values, lvalues, casts, backward
    reduction on conditions) over the verified [cval] domain and the
    verified memory model, packaged as the instance [engine_eval_ops] of
    [EngineTypes.eval_ops], and proved sound against upstream CompCert
    [Clight.eval_expr], [Clight.eval_lvalue], [Cop.sem_cast] and
    [Cop.bool_val].  Unsupported cases return sound over-approximations
    ([cv_top], the top location, status [STUnknown]). *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Memdata Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From Flocq Require Binary IEEE754.Bits.
From IvalVerified Require IvalSpec IvalCompCertBridge.
From FvalVerified Require FvalFloat FvalSpec FvalArith FvalCast FvalApi
  FvalCompCertBridge.
From OffsetmapVerified Require Import BitVal VOrUninit.
From OffsetmapVerified Require OffsetmapCompCertBridge.
From CvalueVerified Require IvalUnified CvalTypes CvalSpec CvalLattice
  CvalPointerArith CvalForwardBackward CvalApi CvalCompCertBridge
  CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require LocationsSpec LmapModel ModelCompCertBridge.
From EngineVerified Require Import EngineTypes AlarmsetSpec.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation ctop := CvalSpec.cv_top.
Local Abbreviation c2i := CvalPointerArith.cv_cast_int_to_int.
Local Abbreviation fbi := (CvalForwardBackward.forward_binop_int engine_sc).
Local Abbreviation inj := CvalSpec.cv_inject_int.
Local Abbreviation CCInt := CvalTypes.CCInt.
Local Abbreviation zcast := IvalSpec.z_cast.
Local Abbreviation ik := CvalTypes.mk_ikind.

(** ========================================================================= *)
(** Section 1: Readings of machine integers                                   *)
(** ========================================================================= *)

Lemma sc_ge1 : 1 <= engine_sc.
Proof. cbv. congruence. Qed.

Lemma sc_ge0 : 0 <= engine_sc.
Proof. cbv. congruence. Qed.

Lemma ctop_wf : wfc ctop.
Proof. apply CvalSpec.cv_top_wf. Qed.

Lemma inj_wf : forall z, wfc (inj z).
Proof. intros z. apply CvalSpec.cv_inject_int_wf. apply sc_ge1. Qed.

Lemma inj_g : forall z, gcv (inj z) (CCInt z).
Proof. intros z. apply CvalSpec.cv_inject_int_sound. reflexivity. Qed.

Lemma gcc_ctop : forall sg v, v <> Vundef -> gcc sg ctop v.
Proof.
  intros sg v H. destruct v; unfold CvalCompCertBridge.gamma_cc_val.
  - congruence.
  - apply CvalSpec.cv_top_sound. exact I.
  - apply CvalSpec.cv_top_sound. exact I.
  - apply CvalSpec.cv_top_sound. exact I.
  - apply CvalSpec.cv_top_sound. exact I.
  - apply CvalSpec.cv_top_sound. unfold engine_bm. lia.
Qed.

Lemma gcc_def : forall sg cv v, gcc sg cv v -> v <> Vundef.
Proof. intros sg cv v H E. subst v. exact H. Qed.

Definition rd32 (sg : bool) (i : int) : Z :=
  if sg then Int.signed i else Int.unsigned i.

Definition rd64 (sg : bool) (i : int64) : Z :=
  if sg then Int64.signed i else Int64.unsigned i.

Lemma gcc_vint : forall sg cv i, gcc sg cv (Vint i) = gcv cv (CCInt (rd32 sg i)).
Proof. reflexivity. Qed.

Lemma gcc_vlong : forall sg cv i, gcc sg cv (Vlong i) = gcv cv (CCInt (rd64 sg i)).
Proof. reflexivity. Qed.

Lemma rd32_repr : forall sg z, rd32 sg (Int.repr z) = zcast 32 sg z.
Proof.
  intros sg z. destruct sg.
  - apply CvalCompCertBridge.int_signed_repr_z_cast.
  - apply CvalCompCertBridge.int_unsigned_repr_z_cast.
Qed.

Lemma rd64_repr : forall sg z, rd64 sg (Int64.repr z) = zcast 64 sg z.
Proof.
  intros sg z. destruct sg.
  - apply CvalCompCertBridge.int64_signed_repr_z_cast.
  - apply CvalCompCertBridge.int64_unsigned_repr_z_cast.
Qed.

Lemma repr_rd32 : forall sg i, Int.repr (rd32 sg i) = i.
Proof. intros sg i. destruct sg; [apply Int.repr_signed | apply Int.repr_unsigned]. Qed.

Lemma repr_rd64 : forall sg i, Int64.repr (rd64 sg i) = i.
Proof. intros sg i. destruct sg; [apply Int64.repr_signed | apply Int64.repr_unsigned]. Qed.

Lemma rd32_zero : forall sg, rd32 sg Int.zero = 0.
Proof. intros sg. destruct sg; reflexivity. Qed.

Lemma rd32_one : forall sg, rd32 sg Int.one = 1.
Proof. intros sg. destruct sg; reflexivity. Qed.

Lemma rd64_zero : forall sg, rd64 sg Int64.zero = 0.
Proof. intros sg. destruct sg; reflexivity. Qed.

Lemma gcc_repr32 : forall sg cv z,
  gcv cv (CCInt (zcast 32 sg z)) -> gcc sg cv (Vint (Int.repr z)).
Proof. intros sg cv z H. rewrite gcc_vint, rd32_repr. exact H. Qed.

Lemma gcc_repr64 : forall sg cv z,
  gcv cv (CCInt (zcast 64 sg z)) -> gcc sg cv (Vlong (Int64.repr z)).
Proof. intros sg cv z H. rewrite gcc_vlong, rd64_repr. exact H. Qed.

Lemma c2i_wf : forall w sg cv, wfc cv -> wfc (c2i w sg cv).
Proof. intros. apply CvalPointerArith.cv_cast_int_to_int_wf. assumption. Qed.

Lemma c2i_g : forall w sg cv z,
  wfc cv -> 1 <= w -> gcv cv (CCInt z) -> gcv (c2i w sg cv) (CCInt (zcast w sg z)).
Proof.
  intros. eapply CvalPointerArith.cv_cast_int_to_int_sound_int; eassumption.
Qed.

(** Reread: the same machine integer read at another signedness. *)
Definition rr (w : Z) (from to : bool) (cv : acv) : acv :=
  if Bool.eqb from to then cv else c2i w to cv.

Lemma rr_wf : forall w f t cv, wfc cv -> wfc (rr w f t cv).
Proof.
  intros w f t cv H. unfold rr. destruct (Bool.eqb f t); auto using c2i_wf.
Qed.

Lemma rr32 : forall f t cv i,
  wfc cv -> gcc f cv (Vint i) -> gcc t (rr 32 f t cv) (Vint i).
Proof.
  intros f t cv i Hw H. unfold rr. destruct (Bool.eqb f t) eqn:E.
  - apply eqb_prop in E. subst. exact H.
  - rewrite <- (repr_rd32 f i). apply gcc_repr32.
    rewrite gcc_vint in H. apply c2i_g; auto. lia.
Qed.

Lemma rr64 : forall f t cv i,
  wfc cv -> gcc f cv (Vlong i) -> gcc t (rr 64 f t cv) (Vlong i).
Proof.
  intros f t cv i Hw H. unfold rr. destruct (Bool.eqb f t) eqn:E.
  - apply eqb_prop in E. subst. exact H.
  - rewrite <- (repr_rd64 f i). apply gcc_repr64.
    rewrite gcc_vlong in H. apply c2i_g; auto. lia.
Qed.

Lemma rr_ptr : forall w f t cv b o,
  wfc cv -> 1 <= w -> gcc f cv (Vptr b o) -> gcc t (rr w f t cv) (Vptr b o).
Proof.
  intros w f t cv b o Hw H1 H. unfold rr. destruct (Bool.eqb f t).
  - exact H.
  - eapply CvalPointerArith.cv_cast_int_to_int_sound_ptr; eassumption.
Qed.

(** The abstract boolean [{0, 1}]. *)
Definition bool01 : acv :=
  CvalForwardBackward.cv_of_ctruth engine_sc CvalTypes.CTUnknown.

Lemma bool01_wf : wfc bool01.
Proof. apply CvalForwardBackward.cv_of_ctruth_wf. Qed.

Lemma bool01_g : forall b : bool, gcv bool01 (CCInt (if b then 1 else 0)).
Proof.
  intros b. apply CvalForwardBackward.cv_of_ctruth_sound; intros; discriminate.
Qed.

Lemma gcc_of_bool : forall sg cv (b : bool),
  gcv cv (CCInt (if b then 1 else 0)) -> gcc sg cv (Val.of_bool b).
Proof.
  intros sg cv b H. destruct b; unfold Val.of_bool, Vtrue, Vfalse;
    rewrite gcc_vint; [rewrite rd32_one | rewrite rd32_zero]; exact H.
Qed.

Lemma bool01_vint : forall sg i,
  i = Int.zero \/ i = Int.one -> gcc sg bool01 (Vint i).
Proof.
  intros sg i [E | E]; subst; rewrite gcc_vint.
  - rewrite rd32_zero. apply (bool01_g false).
  - rewrite rd32_one. apply (bool01_g true).
Qed.

Lemma of_bool_def : forall b, Val.of_bool b <> Vundef.
Proof. intros b. destruct b; discriminate. Qed.

Definition sgb (s : signedness) : bool :=
  match s with Signed => true | Unsigned => false end.

Lemma sg_tint : forall sz s a, sg_of_type (Tint sz s a) = sgb s.
Proof. intros sz s a. destruct s; reflexivity. Qed.

Lemma sg_tlong : forall s a, sg_of_type (Tlong s a) = sgb s.
Proof. intros s a. destruct s; reflexivity. Qed.

(** ========================================================================= *)
(** Section 1b: Integer ranges and floating-point values                      *)
(** ========================================================================= *)

(** Range tests by inclusion in an integer range (directly computable). *)
Definition rng_cval (mn mx : option Z) : acv :=
  CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.inject_range mn mx))].

Definition cv_bounds (c : acv) : option (option Z * option Z) :=
  match c with
  | CvalTypes.CVMap m =>
      match CvalTypes.map_lookup 0 m with
      | Some (CvalTypes.ITop t) => Some (IvalSpec.min t, IvalSpec.max t)
      | Some (CvalTypes.ISet (x :: xs)) =>
          Some (Some (fold_right Z.min x xs), Some (fold_right Z.max x xs))
      | _ => None
      end
  | _ => None
  end.

Lemma fold_min_le : forall xs x z,
  In z (x :: xs) -> fold_right Z.min x xs <= z <= fold_right Z.max x xs.
Proof.
  induction xs as [| y ys IH]; intros x z H; cbn [fold_right].
  - destruct H as [<- | []]. lia.
  - destruct H as [<- | [<- | H]].
    + pose proof (IH x x (or_introl eq_refl)). lia.
    + lia.
    + pose proof (IH x z (or_intror H)). lia.
Qed.

Lemma cv_bounds_sound : forall c lo hi z,
  cv_bounds c = Some (lo, hi) -> gcv c (CCInt z) ->
  IvalSpec.bound_le lo z /\ IvalSpec.bound_ge hi z.
Proof.
  intros c lo hi z B G. destruct c as [bs o | m]; cbn [cv_bounds] in B; [discriminate B|].
  cbn [CvalTypes.gamma_cval] in G. change CvalTypes.base_null with 0 in G.
  destruct (CvalTypes.map_lookup 0 m) as [iv|]; [|discriminate B].
  destruct iv as [s | f | f | t]; try discriminate B.
  - destruct s as [| x xs]; [discriminate B|]. injection B as <- <-.
    cbn [CvalTypes.gamma_ival] in G. cbn [IvalSpec.bound_le IvalSpec.bound_ge].
    apply fold_min_le. exact G.
  - injection B as <- <-. cbn [CvalTypes.gamma_ival] in G.
    destruct G as (A & B & _). split; assumption.
Qed.

Lemma rng_cval_wf : forall mn mx,
  match mn, mx with Some a, Some b => a <= b | _, _ => True end ->
  wfc (rng_cval mn mx).
Proof.
  intros mn mx Hb. unfold rng_cval. cbn [CvalTypes.wf_cval map fst].
  split; [unfold CvalTypes.sorted_strict; exact I |].
  constructor; [| constructor]. unfold CvalTypes.wf_cval_entry; simpl.
  split; [lia | split; [apply IvalSpec.inject_range_wf; exact Hb
                       | split; [exact I | intro; lia]]].
Qed.

Lemma rng_cval_g : forall mn mx z,
  IvalSpec.bound_le mn z -> IvalSpec.bound_ge mx z -> gcv (rng_cval mn mx) (CCInt z).
Proof.
  intros mn mx z A B. unfold rng_cval. cbn [CvalTypes.gamma_cval].
  unfold CvalTypes.map_lookup; simpl.
  apply IvalSpec.inject_range_sound. split; assumption.
Qed.

Definition in_rng (mn mx : option Z) (c : acv) : bool :=
  CvalLattice.cv_is_included c (rng_cval mn mx).

Lemma in_rng_sound : forall mn mx c z,
  match mn, mx with Some a, Some b => a <= b | _, _ => True end ->
  wfc c -> in_rng mn mx c = true -> gcv c (CCInt z) ->
  IvalSpec.bound_le mn z /\ IvalSpec.bound_ge mx z.
Proof.
  intros mn mx c z Hb W H G. unfold in_rng in H.
  assert (Wr : wfc (rng_cval mn mx)).
  { unfold rng_cval. cbn [CvalTypes.wf_cval map fst].
    split; [unfold CvalTypes.sorted_strict; exact I |].
    constructor; [| constructor]. unfold CvalTypes.wf_cval_entry; simpl.
    split; [lia | split; [apply IvalSpec.inject_range_wf; exact Hb
                         | split; [exact I | intro; lia]]]. }
  pose proof (CvalLattice.cv_is_included_sound _ _ _ W Wr H _ G) as X.
  unfold rng_cval in X. cbn [CvalTypes.gamma_cval] in X.
  unfold CvalTypes.map_lookup in X; simpl in X.
  apply IvalSpec.inject_range_sound in X. exact X.
Qed.

Definition zval (sg : bool) (v : val) : option Z :=
  match v with
  | Vint n => Some (rd32 sg n)
  | Vlong n => Some (rd64 sg n)
  | _ => None
  end.

Lemma gcc_zval : forall sg cv v z,
  zval sg v = Some z -> (gcc sg cv v <-> gcv cv (CCInt z)).
Proof.
  intros sg cv v z H. destruct v; inversion H; subst; split; intro X; exact X.
Qed.

(** A value included in an integer range is never a pointer.  (It may be
    the float [+0.0], which the integer [0] also denotes.) *)
Lemma in_rng_not_ptr : forall mn mx c sg b i,
  match mn, mx with Some a, Some b => a <= b | _, _ => True end ->
  wfc c -> in_rng mn mx c = true -> gcc sg c (Vptr b i) -> False.
Proof.
  intros mn mx c sg b i Hb W H G. unfold in_rng in H.
  pose proof (CvalLattice.cv_is_included_sound _ _ _ W (rng_cval_wf mn mx Hb) H
                (CvalTypes.CCPtr (engine_bm b) (Ptrofs.unsigned i)) G) as Y.
  unfold rng_cval in Y. cbn [CvalTypes.gamma_cval] in Y. destruct Y as [_ Y].
  unfold engine_bm, CvalTypes.map_lookup in Y; simpl in Y. exact Y.
Qed.

Lemma rd32_pos : forall s s' i, 0 <= rd32 s i <= 2147483647 -> rd32 s' i = rd32 s i.
Proof.
  intros s s' i H. assert (M : Int.max_signed = 2147483647) by reflexivity.
  assert (E : Int.signed i = Int.unsigned i).
  { destruct s; unfold rd32 in H; apply Int.signed_eq_unsigned.
    - apply Int.signed_positive. lia.
    - lia. }
  destruct s, s'; unfold rd32; congruence.
Qed.

Lemma rd64_pos : forall s s' i, 0 <= rd64 s i <= 2147483647 -> rd64 s' i = rd64 s i.
Proof.
  intros s s' i H. assert (M : Int64.max_signed = 9223372036854775807) by reflexivity.
  assert (E : Int64.signed i = Int64.unsigned i).
  { destruct s; unfold rd64 in H; apply Int64.signed_eq_unsigned.
    - apply Int64.signed_positive. lia.
    - lia. }
  destruct s, s'; unfold rd64; congruence.
Qed.

(** Small non-negative integers read the same signed and unsigned. *)
Definition small_pos (c : acv) : bool := in_rng (Some 0) (Some 2147483647) c.

Lemma small_pos_reread : forall s s' c v,
  wfc c -> small_pos c = true -> gcc s c v -> gcc s' c v.
Proof.
  intros s s' c v W H G.
  assert (Hb : 0 <= 2147483647) by lia.
  destruct v; try exact G.
  - destruct (in_rng_sound (Some 0) (Some 2147483647) c _ Hb W H G) as [A B].
    cbn [IvalSpec.bound_le IvalSpec.bound_ge] in A, B.
    rewrite gcc_vint in *. rewrite (rd32_pos s s'); [exact G | unfold rd32; lia].
  - destruct (in_rng_sound (Some 0) (Some 2147483647) c _ Hb W H G) as [A B].
    cbn [IvalSpec.bound_le IvalSpec.bound_ge] in A, B.
    rewrite gcc_vlong in *. rewrite (rd64_pos s s'); [exact G | unfold rd64; lia].
Qed.


Definition cmp_of (op : binary_operation) : option comparison :=
  match op with
  | Oeq => Some Ceq
  | One => Some Cne
  | Olt => Some Clt
  | Ogt => Some Cgt
  | Ole => Some Cle
  | Oge => Some Cge
  | _ => None
  end.

(** Floating-point abstract values: a [cval] holding one float interval
    ([FvalSpec.fval]) at the null base.  Any other shape is read as top. *)
Local Abbreviation fx64 := CvalCompCertBridge.cv_extract_f64.
Local Abbreviation fx32 := CvalCompCertBridge.cv_extract_f32.
Local Abbreviation fj64 := CvalSpec.cv_inject_float64.
Local Abbreviation fj32 := CvalSpec.cv_inject_float32.
Local Abbreviation Dbl := FvalFloat.Double.
Local Abbreviation Sgl := FvalFloat.Single.
Local Abbreviation fv64 := (FvalSpec.fval 53 1024).
Local Abbreviation fv32 := (FvalSpec.fval 24 128).
Local Abbreviation g64 := FvalCompCertBridge.gamma_cc64.
Local Abbreviation g32 := FvalCompCertBridge.gamma_cc32.

Lemma p64 : 1 < 53 /\ 53 < 1024.
Proof. lia. Qed.

Lemma p32 : 1 < 24 /\ 24 < 128.
Proof. lia. Qed.

Lemma fx64_wf : forall c fv, wfc c -> fx64 c = Some fv -> FvalSpec.wf fv.
Proof.
  intros c fv W E. destruct c as [bs o | [| [b iv] [| p r]]]; try discriminate E;
    destruct iv; try discriminate E.
  simpl in E. destruct (b =? CvalTypes.base_null); [|discriminate E].
  injection E as <-. destruct W as [_ F]. inversion F as [| ? ? K _]; subst.
  destruct K as (_ & Wi & _). exact Wi.
Qed.

Lemma fx32_wf : forall c fv, wfc c -> fx32 c = Some fv -> FvalSpec.wf fv.
Proof.
  intros c fv W E. destruct c as [bs o | [| [b iv] [| p r]]]; try discriminate E;
    destruct iv; try discriminate E.
  simpl in E. destruct (b =? CvalTypes.base_null); [|discriminate E].
  injection E as <-. destruct W as [_ F]. inversion F as [| ? ? K _]; subst.
  destruct K as (_ & Wi & _). exact Wi.
Qed.

Lemma fx64_g : forall sg c fv x,
  wfc c -> fx64 c = Some fv -> gcc sg c (Vfloat x) -> g64 fv x.
Proof.
  intros sg c fv x W E G.
  exact (proj2 (CvalCompCertBridge.cv_extract_f64_spec engine_sc c fv x W E G)).
Qed.

Lemma fx32_g : forall sg c fv x,
  wfc c -> fx32 c = Some fv -> gcc sg c (Vsingle x) -> g32 fv x.
Proof.
  intros sg c fv x W E G.
  exact (proj2 (CvalCompCertBridge.cv_extract_f32_spec engine_sc c fv x W E G)).
Qed.

Lemma fj64_wf : forall fv : fv64, FvalSpec.wf fv -> wfc (fj64 fv).
Proof. intros fv H. apply CvalSpec.cv_inject_float64_wf. exact H. Qed.

Lemma fj32_wf : forall fv : fv32, FvalSpec.wf fv -> wfc (fj32 fv).
Proof. intros fv H. apply CvalSpec.cv_inject_float32_wf. exact H. Qed.

Lemma fj64_g : forall sg (fv : fv64) x, g64 fv x -> gcc sg (fj64 fv) (Vfloat x).
Proof.
  intros sg fv x H. apply (proj2 (CvalSpec.cv_inject_float64_sound fv _)). exact H.
Qed.

Lemma fj32_g : forall sg (fv : fv32) x, g32 fv x -> gcc sg (fj32 fv) (Vsingle x).
Proof.
  intros sg fv x H. apply (proj2 (CvalSpec.cv_inject_float32_sound fv _)). exact H.
Qed.

(** Exact bit-level conversion from CompCert [float]/[float32] to
    [FvalFloat.flt], replacing direct [Binary.B2BSN] calls in extracted
    code so [BinarySingleNaN.B754_finite] is unreachable in OCaml extraction. *)
Definition b64_to_flt (f : float) : FvalFloat.flt 53 1024 :=
  IvalUnified.flt64_of_bits (Bits.bits_of_b64 f).

Definition b32_to_flt (f : float32) : FvalFloat.flt 24 128 :=
  IvalUnified.flt32_of_bits (Bits.bits_of_b32 f).

Theorem b64_to_flt_eq_B2BSN : forall f : float,
  b64_to_flt f = Binary.B2BSN 53 1024 f.
Proof.
  intros f. unfold b64_to_flt, IvalUnified.flt64_of_bits.
  f_equal.
  exact (Bits.binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl f).
Qed.

Theorem b32_to_flt_eq_B2BSN : forall f : float32,
  b32_to_flt f = Binary.B2BSN 24 128 f.
Proof.
  intros f. unfold b32_to_flt, IvalUnified.flt32_of_bits.
  f_equal.
  exact (Bits.binary_float_of_bits_of_binary_float 23 8 eq_refl eq_refl eq_refl f).
Qed.

Theorem b64_to_flt_of_bits : forall b : Z,
  0 <= b < IvalUnified.f64_mod_bits ->
  b64_to_flt (Float.of_bits (Int64.repr b)) = IvalUnified.flt64_of_bits b.
Proof.
  intros b Hb.
  rewrite b64_to_flt_eq_B2BSN.
  unfold IvalUnified.flt64_of_bits.
  assert (H : Float.of_bits (Int64.repr b) =
              Bits.b64_of_bits (Int64.unsigned (Int64.repr b))) by reflexivity.
  rewrite H, Int64.unsigned_repr.
  - reflexivity.
  - unfold Int64.max_unsigned, Int64.modulus, IvalUnified.f64_mod_bits in *.
    change (two_power_nat Int64.wordsize) with 18446744073709551616. lia.
Qed.

Theorem b32_to_flt_of_bits : forall b : Z,
  0 <= b < IvalUnified.f32_mod_bits ->
  b32_to_flt (Float32.of_bits (Int.repr b)) = IvalUnified.flt32_of_bits b.
Proof.
  intros b Hb.
  rewrite b32_to_flt_eq_B2BSN.
  unfold IvalUnified.flt32_of_bits.
  assert (H : Float32.of_bits (Int.repr b) =
              Bits.b32_of_bits (Int.unsigned (Int.repr b))) by reflexivity.
  rewrite H, Int.unsigned_repr.
  - reflexivity.
  - unfold Int.max_unsigned, Int.modulus, IvalUnified.f32_mod_bits in *.
    change (two_power_nat Int.wordsize) with 4294967296. lia.
Qed.

(** Constants. *)
Definition fconst64 (f : float) : acv :=
  fj64 (FvalSpec.singleton 53 1024 (b64_to_flt f)).

Definition fconst32 (f : float32) : acv :=
  fj32 (FvalSpec.singleton 24 128 (b32_to_flt f)).

Lemma fconst64_wf : forall f, wfc (fconst64 f).
Proof. intros f. apply fj64_wf. apply FvalSpec.singleton_wf; lia. Qed.

Lemma fconst32_wf : forall f, wfc (fconst32 f).
Proof. intros f. apply fj32_wf. apply FvalSpec.singleton_wf; lia. Qed.

Lemma fconst64_g : forall sg f, gcc sg (fconst64 f) (Vfloat f).
Proof.
  intros sg f. apply fj64_g.
  unfold FvalCompCertBridge.gamma_cc64.
  rewrite <- b64_to_flt_eq_B2BSN.
  apply (proj2 (FvalSpec.singleton_sound 53 1024 _ _ (proj1 p64) (proj2 p64))).
  reflexivity.
Qed.

Lemma fconst32_g : forall sg f, gcc sg (fconst32 f) (Vsingle f).
Proof.
  intros sg f. apply fj32_g.
  unfold FvalCompCertBridge.gamma_cc32.
  rewrite <- b32_to_flt_eq_B2BSN.
  apply (proj2 (FvalSpec.singleton_sound 24 128 _ _ (proj1 p32) (proj2 p32))).
  reflexivity.
Qed.

(** Continuations from a float abstract value. *)
Definition of64 (k : fv64 -> acv) (c : acv) : acv :=
  match fx64 c with Some a => k a | None => ctop end.

Definition of32 (k : fv32 -> acv) (c : acv) : acv :=
  match fx32 c with Some a => k a | None => ctop end.

Lemma of64_wf : forall k c,
  (forall a, FvalSpec.wf a -> wfc (k a)) -> wfc c -> wfc (of64 k c).
Proof.
  intros k c Hk W. unfold of64. destruct (fx64 c) as [a|] eqn:E; [|apply ctop_wf].
  apply Hk. eapply fx64_wf; eauto.
Qed.

Lemma of32_wf : forall k c,
  (forall a, FvalSpec.wf a -> wfc (k a)) -> wfc c -> wfc (of32 k c).
Proof.
  intros k c Hk W. unfold of32. destruct (fx32 c) as [a|] eqn:E; [|apply ctop_wf].
  apply Hk. eapply fx32_wf; eauto.
Qed.

Lemma of64_g : forall k c sg sgo x v,
  (forall a, FvalSpec.wf a -> g64 a x -> gcc sgo (k a) v) ->
  wfc c -> gcc sg c (Vfloat x) -> v <> Vundef -> gcc sgo (of64 k c) v.
Proof.
  intros k c sg sgo x v Hk W G D. unfold of64.
  destruct (fx64 c) as [a|] eqn:E; [|apply gcc_ctop; exact D].
  apply Hk; [eapply fx64_wf; eauto | eapply fx64_g; eauto].
Qed.

Lemma of32_g : forall k c sg sgo x v,
  (forall a, FvalSpec.wf a -> g32 a x -> gcc sgo (k a) v) ->
  wfc c -> gcc sg c (Vsingle x) -> v <> Vundef -> gcc sgo (of32 k c) v.
Proof.
  intros k c sg sgo x v Hk W G D. unfold of32.
  destruct (fx32 c) as [a|] eqn:E; [|apply gcc_ctop; exact D].
  apply Hk; [eapply fx32_wf; eauto | eapply fx32_g; eauto].
Qed.

(** Integer to float: the integer bounds are converted. *)
Definition ob_ok (lo hi : option Z) : bool :=
  match lo, hi with Some a, Some b => a <=? b | _, _ => true end.

Lemma ob_ok_true : forall lo hi,
  ob_ok lo hi = true ->
  match lo with
  | Some a => match hi with Some b => a <= b | None => True end
  | None => True
  end.
Proof.
  intros lo hi H. destruct lo, hi; cbn in *; auto. apply Z.leb_le. exact H.
Qed.

Definition i2f64 (c : acv) : acv :=
  match cv_bounds c with
  | Some (lo, hi) =>
      if ob_ok lo hi then fj64 (FvalApi.cast_int_to_float Dbl lo hi) else ctop
  | None => ctop
  end.

Definition i2f32 (c : acv) : acv :=
  match cv_bounds c with
  | Some (lo, hi) =>
      if ob_ok lo hi then fj32 (FvalApi.cast_int_to_float Sgl lo hi) else ctop
  | None => ctop
  end.

Lemma i2f64_wf : forall c, wfc (i2f64 c).
Proof.
  intros c. unfold i2f64. destruct (cv_bounds c) as [[lo hi]|]; [|apply ctop_wf].
  destruct (ob_ok lo hi) eqn:O; [|apply ctop_wf].
  apply fj64_wf. apply FvalCast.cast_int_to_float_wf. apply ob_ok_true. exact O.
Qed.

Lemma i2f32_wf : forall c, wfc (i2f32 c).
Proof.
  intros c. unfold i2f32. destruct (cv_bounds c) as [[lo hi]|]; [|apply ctop_wf].
  destruct (ob_ok lo hi) eqn:O; [|apply ctop_wf].
  apply fj32_wf. apply FvalCast.cast_int_to_float_wf. apply ob_ok_true. exact O.
Qed.

Lemma i2f64_g : forall c z sgo x,
  gcv c (CCInt z) ->
  (forall lo hi, IvalSpec.bound_le lo z -> IvalSpec.bound_ge hi z ->
     g64 (FvalApi.cast_int_to_float Dbl lo hi) x) ->
  gcc sgo (i2f64 c) (Vfloat x).
Proof.
  intros c z sgo x G H. unfold i2f64.
  destruct (cv_bounds c) as [[lo hi]|] eqn:B; [|apply gcc_ctop; discriminate].
  destruct (ob_ok lo hi); [|apply gcc_ctop; discriminate].
  destruct (cv_bounds_sound _ _ _ _ B G) as [A1 A2].
  apply fj64_g. apply H; assumption.
Qed.

Lemma i2f32_g : forall c z sgo x,
  gcv c (CCInt z) ->
  (forall lo hi, IvalSpec.bound_le lo z -> IvalSpec.bound_ge hi z ->
     g32 (FvalApi.cast_int_to_float Sgl lo hi) x) ->
  gcc sgo (i2f32 c) (Vsingle x).
Proof.
  intros c z sgo x G H. unfold i2f32.
  destruct (cv_bounds c) as [[lo hi]|] eqn:B; [|apply gcc_ctop; discriminate].
  destruct (ob_ok lo hi); [|apply gcc_ctop; discriminate].
  destruct (cv_bounds_sound _ _ _ _ B G) as [A1 A2].
  apply fj32_g. apply H; assumption.
Qed.

(** Float to integer: the truncated bounds, as an integer range. *)
Definition zrange (r : FvalSpec.or_bottom (Z * Z)) : acv :=
  match r with
  | FvalSpec.Value (lo, hi) =>
      if lo <=? hi then rng_cval (Some lo) (Some hi) else ctop
  | FvalSpec.Bottom => ctop
  end.

Lemma zrange_wf : forall r, wfc (zrange r).
Proof.
  intros r. unfold zrange. destruct r as [| [lo hi]]; [apply ctop_wf|].
  destruct (Z.leb_spec lo hi); [|apply ctop_wf]. apply rng_cval_wf. assumption.
Qed.

Lemma zrange_g : forall r z,
  (exists lo hi, r = FvalSpec.Value (lo, hi) /\ lo <= z <= hi) ->
  gcv (zrange r) (CCInt z).
Proof.
  intros r z (lo & hi & -> & H). unfold zrange.
  destruct (Z.leb_spec lo hi); [|lia]. apply rng_cval_g; cbn; lia.
Qed.

Definition f2z64 (signed : bool) (size : Z) (a : fv64) : acv :=
  zrange (FvalApi.cast_float_to_int Dbl signed size a).

Definition f2z32 (signed : bool) (size : Z) (a : fv32) : acv :=
  zrange (FvalApi.cast_float_to_int Sgl signed size a).

(** ========================================================================= *)
(** Section 2: Casts                                                          *)
(** ========================================================================= *)

Definition cast_int_abs (sz : intsize) (si : signedness) (s sgo : bool)
    (cv : acv) : acv :=
  match sz with
  | I8 => rr 32 (sgb si) sgo (c2i 8 (sgb si) cv)
  | I16 => rr 32 (sgb si) sgo (c2i 16 (sgb si) cv)
  | I32 => rr 32 s sgo cv
  | IBool => bool01
  end.

Lemma cast_int_abs_wf : forall sz si s sgo cv,
  wfc cv -> wfc (cast_int_abs sz si s sgo cv).
Proof.
  intros sz si s sgo cv H. destruct sz; unfold cast_int_abs;
    auto using rr_wf, c2i_wf, bool01_wf.
Qed.

Lemma sign_ext_g : forall n s cv i,
  1 <= n <= 32 -> wfc cv -> gcc s cv (Vint i) ->
  gcc true (c2i n true cv) (Vint (Int.sign_ext n i)).
Proof.
  intros n s cv i Hn Hw H. rewrite gcc_vint in *.
  destruct (IvalCompCertBridge.compcert_int_sign_ext_eq_z_cast n i Hn) as [A B].
  unfold rd32 at 1.
  destruct s; [rewrite B | rewrite A]; apply c2i_g; auto; lia.
Qed.

Lemma zero_ext_g : forall n s cv i,
  1 <= n <= 32 -> wfc cv -> gcc s cv (Vint i) ->
  gcc false (c2i n false cv) (Vint (Int.zero_ext n i)).
Proof.
  intros n s cv i Hn Hw H. rewrite gcc_vint in *.
  destruct (IvalCompCertBridge.compcert_int_zero_ext_eq_z_cast n i Hn) as [A B].
  unfold rd32 at 1.
  destruct s; [rewrite B | rewrite A]; apply c2i_g; auto; lia.
Qed.

Lemma cast_int_abs_sound : forall sz si s sgo cv i,
  wfc cv -> gcc s cv (Vint i) ->
  gcc sgo (cast_int_abs sz si s sgo cv) (Vint (cast_int_int sz si i)).
Proof.
  intros sz si s sgo cv i Hw H. destruct sz; unfold cast_int_abs; simpl.
  - destruct si; apply rr32; auto using c2i_wf.
    + eapply sign_ext_g; eauto. lia.
    + eapply zero_ext_g; eauto. lia.
  - destruct si; apply rr32; auto using c2i_wf.
    + eapply sign_ext_g; eauto. lia.
    + eapply zero_ext_g; eauto. lia.
  - apply rr32; auto.
  - apply bool01_vint. destruct (Int.eq i Int.zero); auto.
Qed.

Definition abs_cast (t1 t2 : type) (cv : acv) : acv :=
  let s1 := sg_of_type t1 in
  let s2 := sg_of_type t2 in
  match classify_cast t1 t2 with
  | cast_case_pointer => rr 64 s1 s2 cv
  | cast_case_l2l => rr 64 s1 s2 cv
  | cast_case_i2i sz2 si2 => cast_int_abs sz2 si2 s1 s2 cv
  | cast_case_i2l si1 => c2i 64 s2 (rr 32 s1 (sgb si1) cv)
  | cast_case_l2i sz2 si2 =>
      cast_int_abs sz2 si2 false s2 (c2i 32 false (rr 64 s1 false cv))
  | cast_case_i2bool => bool01
  | cast_case_l2bool => bool01
  | cast_case_f2bool => bool01
  | cast_case_s2bool => bool01
  | cast_case_f2f => cv
  | cast_case_s2s => cv
  | cast_case_f2s => of64 (fun a => fj32 (FvalApi.forward_cast Dbl Sgl a)) cv
  | cast_case_s2f => of32 (fun a => fj64 (FvalApi.forward_cast Sgl Dbl a)) cv
  | cast_case_i2f si1 => i2f64 (rr 32 s1 (sgb si1) cv)
  | cast_case_i2s si1 => i2f32 (rr 32 s1 (sgb si1) cv)
  | cast_case_l2f si1 => i2f64 (rr 64 s1 (sgb si1) cv)
  | cast_case_l2s si1 => i2f32 (rr 64 s1 (sgb si1) cv)
  | cast_case_f2i sz2 si2 =>
      cast_int_abs sz2 si2 (sgb si2) s2 (of64 (f2z64 (sgb si2) 32) cv)
  | cast_case_s2i sz2 si2 =>
      cast_int_abs sz2 si2 (sgb si2) s2 (of32 (f2z32 (sgb si2) 32) cv)
  | cast_case_f2l si2 => rr 64 (sgb si2) s2 (of64 (f2z64 (sgb si2) 64) cv)
  | cast_case_s2l si2 => rr 64 (sgb si2) s2 (of32 (f2z32 (sgb si2) 64) cv)
  | cast_case_struct _ _ => cv
  | cast_case_union _ _ => cv
  | _ => ctop
  end.

Lemma abs_cast_wf : forall t1 t2 cv, wfc cv -> wfc (abs_cast t1 t2 cv).
Proof.
  intros t1 t2 cv H. unfold abs_cast.
  assert (F64 : forall sg sz, wfc (of64 (f2z64 sg sz) cv))
    by (intros; apply of64_wf; [intros; apply zrange_wf | exact H]).
  assert (F32 : forall sg sz, wfc (of32 (f2z32 sg sz) cv))
    by (intros; apply of32_wf; [intros; apply zrange_wf | exact H]).
  destruct (classify_cast t1 t2);
    auto using rr_wf, c2i_wf, bool01_wf, cast_int_abs_wf, ctop_wf, i2f64_wf, i2f32_wf.
  - apply of64_wf; [|exact H]. intros a Wa. apply fj32_wf.
    apply (FvalApi.forward_cast_wf Dbl Sgl). exact Wa.
  - apply of32_wf; [|exact H]. intros a Wa. apply fj64_wf.
    apply (FvalApi.forward_cast_wf Sgl Dbl). exact Wa.
Qed.

(** Soundness of the float casts. *)
Lemma f2s_g : forall s1 sgo cv f,
  wfc cv -> gcc s1 cv (Vfloat f) ->
  gcc sgo (of64 (fun a => fj32 (FvalApi.forward_cast Dbl Sgl a)) cv)
    (Vsingle (Float.to_single f)).
Proof.
  intros s1 sgo cv f W G. eapply of64_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. apply fj32_g.
  apply FvalCompCertBridge.compcert_float_to_single_forward_sound. exact Ga.
Qed.

Lemma s2f_g : forall s1 sgo cv f,
  wfc cv -> gcc s1 cv (Vsingle f) ->
  gcc sgo (of32 (fun a => fj64 (FvalApi.forward_cast Sgl Dbl a)) cv)
    (Vfloat (Float.of_single f)).
Proof.
  intros s1 sgo cv f W G. eapply of32_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. apply fj64_g.
  apply FvalCompCertBridge.compcert_float_of_single_forward_sound. exact Ga.
Qed.

Lemma i2f_g : forall si s1 sgo cv i,
  wfc cv -> gcc s1 cv (Vint i) ->
  gcc sgo (i2f64 (rr 32 s1 (sgb si) cv)) (Vfloat (cast_int_float si i)).
Proof.
  intros si s1 sgo cv i W G. apply (rr32 s1 (sgb si)) in G; [|exact W].
  rewrite gcc_vint in G. eapply i2f64_g; [exact G|].
  intros lo hi A B. destruct si; cbn [sgb rd32 cast_int_float] in *.
  - apply FvalCompCertBridge.compcert_float_of_int_sound; assumption.
  - apply FvalCompCertBridge.compcert_float_of_intu_sound; assumption.
Qed.

Lemma i2s_g : forall si s1 sgo cv i,
  wfc cv -> gcc s1 cv (Vint i) ->
  gcc sgo (i2f32 (rr 32 s1 (sgb si) cv)) (Vsingle (cast_int_single si i)).
Proof.
  intros si s1 sgo cv i W G. apply (rr32 s1 (sgb si)) in G; [|exact W].
  rewrite gcc_vint in G. eapply i2f32_g; [exact G|].
  intros lo hi A B. destruct si; cbn [sgb rd32 cast_int_single] in *.
  - apply FvalCompCertBridge.compcert_float32_of_int_sound; assumption.
  - apply FvalCompCertBridge.compcert_float32_of_intu_sound; assumption.
Qed.

Lemma l2f_g : forall si s1 sgo cv i,
  wfc cv -> gcc s1 cv (Vlong i) ->
  gcc sgo (i2f64 (rr 64 s1 (sgb si) cv)) (Vfloat (cast_long_float si i)).
Proof.
  intros si s1 sgo cv i W G. apply (rr64 s1 (sgb si)) in G; [|exact W].
  rewrite gcc_vlong in G. eapply i2f64_g; [exact G|].
  intros lo hi A B. destruct si; cbn [sgb rd64 cast_long_float] in *.
  - apply FvalCompCertBridge.compcert_float_of_long_sound; assumption.
  - apply FvalCompCertBridge.compcert_float_of_longu_sound; assumption.
Qed.

Lemma l2s_g : forall si s1 sgo cv i,
  wfc cv -> gcc s1 cv (Vlong i) ->
  gcc sgo (i2f32 (rr 64 s1 (sgb si) cv)) (Vsingle (cast_long_single si i)).
Proof.
  intros si s1 sgo cv i W G. apply (rr64 s1 (sgb si)) in G; [|exact W].
  rewrite gcc_vlong in G. eapply i2f32_g; [exact G|].
  intros lo hi A B. destruct si; cbn [sgb rd64 cast_long_single] in *.
  - apply FvalCompCertBridge.compcert_float32_of_long_sound; assumption.
  - apply FvalCompCertBridge.compcert_float32_of_longu_sound; assumption.
Qed.

Lemma f2i_g : forall si s1 cv f i,
  wfc cv -> gcc s1 cv (Vfloat f) -> cast_float_int si f = Some i ->
  gcc (sgb si) (of64 (f2z64 (sgb si) 32) cv) (Vint i).
Proof.
  intros si s1 cv f i W G H. eapply of64_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. rewrite gcc_vint. apply zrange_g.
  destruct si; cbn [sgb rd32 cast_float_int] in *.
  - exact (FvalCompCertBridge.compcert_float_to_int_sound a f i Wa Ga H).
  - exact (FvalCompCertBridge.compcert_float_to_intu_sound a f i Wa Ga H).
Qed.

Lemma s2i_g : forall si s1 cv f i,
  wfc cv -> gcc s1 cv (Vsingle f) -> cast_single_int si f = Some i ->
  gcc (sgb si) (of32 (f2z32 (sgb si) 32) cv) (Vint i).
Proof.
  intros si s1 cv f i W G H. eapply of32_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. rewrite gcc_vint. apply zrange_g.
  destruct si; cbn [sgb rd32 cast_single_int] in *.
  - exact (FvalCompCertBridge.compcert_float32_to_int_sound a f i Wa Ga H).
  - exact (FvalCompCertBridge.compcert_float32_to_intu_sound a f i Wa Ga H).
Qed.

Lemma f2l_g : forall si s1 cv f i,
  wfc cv -> gcc s1 cv (Vfloat f) -> cast_float_long si f = Some i ->
  gcc (sgb si) (of64 (f2z64 (sgb si) 64) cv) (Vlong i).
Proof.
  intros si s1 cv f i W G H. eapply of64_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. rewrite gcc_vlong. apply zrange_g.
  destruct si; cbn [sgb rd64 cast_float_long] in *.
  - exact (FvalCompCertBridge.compcert_float_to_long_sound a f i Wa Ga H).
  - exact (FvalCompCertBridge.compcert_float_to_longu_sound a f i Wa Ga H).
Qed.

Lemma s2l_g : forall si s1 cv f i,
  wfc cv -> gcc s1 cv (Vsingle f) -> cast_single_long si f = Some i ->
  gcc (sgb si) (of32 (f2z32 (sgb si) 64) cv) (Vlong i).
Proof.
  intros si s1 cv f i W G H. eapply of32_g; [| exact W | exact G | discriminate].
  intros a Wa Ga. rewrite gcc_vlong. apply zrange_g.
  destruct si; cbn [sgb rd64 cast_single_long] in *.
  - exact (FvalCompCertBridge.compcert_float32_to_long_sound a f i Wa Ga H).
  - exact (FvalCompCertBridge.compcert_float32_to_longu_sound a f i Wa Ga H).
Qed.

Lemma sem_cast_defined : forall v t1 t2 m v',
  v <> Vundef -> sem_cast v t1 t2 m = Some v' -> v' <> Vundef.
Proof.
  intros v t1 t2 m v' Hv H. unfold sem_cast in H.
  destruct (classify_cast t1 t2); destruct v; try congruence;
    repeat match type of H with
           | context [match ?x with _ => _ end] => destruct x; try discriminate H
           end;
    inversion H; subst; discriminate.
Qed.

Lemma i2l_g : forall si s1 s2 cv i,
  wfc cv -> gcc s1 cv (Vint i) ->
  gcc s2 (c2i 64 s2 (rr 32 s1 (sgb si) cv)) (Vlong (cast_int_long si i)).
Proof.
  intros si s1 s2 cv i Hw H.
  apply (rr32 s1 (sgb si)) in H; auto. rewrite gcc_vint in H. rewrite gcc_vlong.
  replace (rd64 s2 (cast_int_long si i)) with (zcast 64 s2 (rd32 (sgb si) i)).
  - apply c2i_g; auto using rr_wf. lia.
  - unfold cast_int_long. destruct si; cbn [sgb rd32]; symmetry; apply rd64_repr.
Qed.

Lemma l2i_g : forall s1 cv i,
  wfc cv -> gcc s1 cv (Vlong i) ->
  gcc false (c2i 32 false (rr 64 s1 false cv))
    (Vint (Int.repr (Int64.unsigned i))).
Proof.
  intros s1 cv i Hw H.
  apply (rr64 s1 false) in H; auto. rewrite gcc_vlong in H.
  apply gcc_repr32. apply c2i_g; auto using rr_wf. lia.
Qed.

Lemma abs_cast_sound : forall t1 t2 cv v v' m,
  wfc cv -> gcc (sg_of_type t1) cv v -> sem_cast v t1 t2 m = Some v' ->
  gcc (sg_of_type t2) (abs_cast t1 t2 cv) v'.
Proof.
  intros t1 t2 cv v v' m Hw Hg Hc.
  assert (Hd : v' <> Vundef).
  { eapply sem_cast_defined; [|exact Hc]. eapply gcc_def; eauto. }
  unfold abs_cast. unfold sem_cast in Hc.
  assert (F64 : forall sg sz, wfc (of64 (f2z64 sg sz) cv))
    by (intros; apply of64_wf; [intros; apply zrange_wf | exact Hw]).
  assert (F32 : forall sg sz, wfc (of32 (f2z32 sg sz) cv))
    by (intros; apply of32_wf; [intros; apply zrange_wf | exact Hw]).
  destruct (classify_cast t1 t2); try (apply gcc_ctop; exact Hd);
    destruct v; try discriminate Hc;
    first
      [ match type of Hc with
        | match cast_float_int ?si ?f with _ => _ end = _ =>
            destruct (cast_float_int si f) eqn:CF; [|discriminate Hc];
            injection Hc as <-; apply cast_int_abs_sound;
            [apply F64 | eapply f2i_g; eassumption]
        | match cast_single_int ?si ?f with _ => _ end = _ =>
            destruct (cast_single_int si f) eqn:CF; [|discriminate Hc];
            injection Hc as <-; apply cast_int_abs_sound;
            [apply F32 | eapply s2i_g; eassumption]
        | match cast_float_long ?si ?f with _ => _ end = _ =>
            destruct (cast_float_long si f) eqn:CF; [|discriminate Hc];
            injection Hc as <-; apply rr64;
            [apply F64 | eapply f2l_g; eassumption]
        | match cast_single_long ?si ?f with _ => _ end = _ =>
            destruct (cast_single_long si f) eqn:CF; [|discriminate Hc];
            injection Hc as <-; apply rr64;
            [apply F32 | eapply s2l_g; eassumption]
        end
      | repeat match type of Hc with
               | context [match ?x with _ => _ end] => destruct x; try discriminate Hc
               end;
        inversion Hc; subst; clear Hc;
        first [ exact Hg
              | apply bool01_vint; auto; fail
              | apply rr64; assumption
              | apply rr_ptr; [assumption | lia | assumption]
              | apply cast_int_abs_sound; assumption
              | apply i2l_g; assumption
              | apply cast_int_abs_sound;
                [apply c2i_wf; apply rr_wf; assumption | apply l2i_g; assumption]
              | exact (f2s_g _ _ _ _ Hw Hg)
              | exact (s2f_g _ _ _ _ Hw Hg)
              | apply i2f_g; assumption
              | apply i2s_g; assumption
              | apply l2f_g; assumption
              | apply l2s_g; assumption ] ].
Qed.

(** ========================================================================= *)
(** Section 3: Integer arithmetic                                             *)
(** ========================================================================= *)

Lemma int_res : forall sgo op c1 c2 z1 z2 r zr,
  wfc c1 -> wfc c2 -> gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) ->
  CvalForwardBackward.eval_binop_int_cond op z1 z2 ->
  CvalForwardBackward.eval_binop_int op (ik 32 sgo) z1 z2 = zcast 32 sgo zr ->
  r = Int.repr zr ->
  gcc sgo (fbi op (ik 32 sgo) c1 c2) (Vint r).
Proof.
  intros sgo op c1 c2 z1 z2 r zr W1 W2 G1 G2 Hc He Hr. subst r.
  apply gcc_repr32. rewrite <- He.
  apply CvalForwardBackward.forward_binop_int_sound_int; auto. simpl. lia.
Qed.

Lemma long_res : forall sgo op c1 c2 z1 z2 r zr,
  wfc c1 -> wfc c2 -> gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) ->
  CvalForwardBackward.eval_binop_int_cond op z1 z2 ->
  CvalForwardBackward.eval_binop_int op (ik 64 sgo) z1 z2 = zcast 64 sgo zr ->
  r = Int64.repr zr ->
  gcc sgo (fbi op (ik 64 sgo) c1 c2) (Vlong r).
Proof.
  intros sgo op c1 c2 z1 z2 r zr W1 W2 G1 G2 Hc He Hr. subst r.
  apply gcc_repr64. rewrite <- He.
  apply CvalForwardBackward.forward_binop_int_sound_int; auto. simpl. lia.
Qed.

Lemma add_rd : forall s x y, Int.add x y = Int.repr (rd32 s x + rd32 s y).
Proof. intros s x y. destruct s; [apply Int.add_signed | reflexivity]. Qed.

Lemma sub_rd : forall s x y, Int.sub x y = Int.repr (rd32 s x - rd32 s y).
Proof. intros s x y. destruct s; [apply Int.sub_signed | reflexivity]. Qed.

Lemma mul_rd : forall s x y, Int.mul x y = Int.repr (rd32 s x * rd32 s y).
Proof. intros s x y. destruct s; [apply Int.mul_signed | reflexivity]. Qed.

Lemma add_rd64 : forall s x y, Int64.add x y = Int64.repr (rd64 s x + rd64 s y).
Proof. intros s x y. destruct s; [apply Int64.add_signed | reflexivity]. Qed.

Lemma sub_rd64 : forall s x y, Int64.sub x y = Int64.repr (rd64 s x - rd64 s y).
Proof. intros s x y. destruct s; [apply Int64.sub_signed | reflexivity]. Qed.

Lemma mul_rd64 : forall s x y, Int64.mul x y = Int64.repr (rd64 s x * rd64 s y).
Proof. intros s x y. destruct s; [apply Int64.mul_signed | reflexivity]. Qed.

Lemma divu_rd : forall x y, Int.unsigned y <> 0 ->
  Int.divu x y = Int.repr (Z.quot (Int.unsigned x) (Int.unsigned y)).
Proof.
  intros x y H. unfold Int.divu. f_equal. symmetry.
  pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
  apply Z.quot_div_nonneg; lia.
Qed.

Lemma modu_rd : forall x y, Int.unsigned y <> 0 ->
  Int.modu x y = Int.repr (Z.rem (Int.unsigned x) (Int.unsigned y)).
Proof.
  intros x y H. unfold Int.modu. f_equal. symmetry.
  pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
  apply Z.rem_mod_nonneg; lia.
Qed.

Lemma divu_rd64 : forall x y, Int64.unsigned y <> 0 ->
  Int64.divu x y = Int64.repr (Z.quot (Int64.unsigned x) (Int64.unsigned y)).
Proof.
  intros x y H. unfold Int64.divu. f_equal. symmetry.
  pose proof (Int64.unsigned_range x). pose proof (Int64.unsigned_range y).
  apply Z.quot_div_nonneg; lia.
Qed.

Lemma modu_rd64 : forall x y, Int64.unsigned y <> 0 ->
  Int64.modu x y = Int64.repr (Z.rem (Int64.unsigned x) (Int64.unsigned y)).
Proof.
  intros x y H. unfold Int64.modu. f_equal. symmetry.
  pose proof (Int64.unsigned_range x). pose proof (Int64.unsigned_range y).
  apply Z.rem_mod_nonneg; lia.
Qed.

Lemma int_eq_false_rd : forall s x,
  Int.eq x Int.zero = false -> rd32 s x <> 0.
Proof.
  intros s x E Hz. assert (x = Int.zero).
  { rewrite <- (repr_rd32 s x), Hz. reflexivity. }
  subst. rewrite Int.eq_true in E. discriminate.
Qed.

Lemma int64_eq_false_rd : forall s x,
  Int64.eq x Int64.zero = false -> rd64 s x <> 0.
Proof.
  intros s x E Hz. assert (x = Int64.zero).
  { rewrite <- (repr_rd64 s x), Hz. reflexivity. }
  subst. rewrite Int64.eq_true in E. discriminate.
Qed.

Lemma int_eq_rd : forall s x y, Int.eq x y = (rd32 s x =? rd32 s y).
Proof.
  intros s x y. destruct s; unfold rd32;
    [rewrite Int.signed_eq | unfold Int.eq]; destruct zeq; symmetry;
    first [apply Z.eqb_eq | apply Z.eqb_neq]; assumption.
Qed.

Lemma int_lt_rd : forall x y, Int.lt x y = (Int.signed x <? Int.signed y).
Proof.
  intros x y. unfold Int.lt. destruct zlt; symmetry;
    [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma int_ltu_rd : forall x y, Int.ltu x y = (Int.unsigned x <? Int.unsigned y).
Proof.
  intros x y. unfold Int.ltu. destruct zlt; symmetry;
    [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma int64_eq_rd : forall s x y, Int64.eq x y = (rd64 s x =? rd64 s y).
Proof.
  intros s x y. destruct s; unfold rd64;
    [rewrite Int64.signed_eq | unfold Int64.eq]; destruct zeq; symmetry;
    first [apply Z.eqb_eq | apply Z.eqb_neq]; assumption.
Qed.

Lemma int64_lt_rd : forall x y, Int64.lt x y = (Int64.signed x <? Int64.signed y).
Proof.
  intros x y. unfold Int64.lt. destruct zlt; symmetry;
    [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma int64_ltu_rd : forall x y,
  Int64.ltu x y = (Int64.unsigned x <? Int64.unsigned y).
Proof.
  intros x y. unfold Int64.ltu. destruct zlt; symmetry;
    [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma cmp_rd : forall c sg n1 n2,
  (match sg with Signed => Int.cmp c n1 n2 | Unsigned => Int.cmpu c n1 n2 end) =
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c)
    (rd32 (sgb sg) n1) (rd32 (sgb sg) n2).
Proof.
  intros c sg n1 n2. destruct sg.
  - destruct c; simpl; rewrite ?int_lt_rd, ?(int_eq_rd true); unfold rd32;
      rewrite ?Z.leb_antisym; reflexivity.
  - destruct c; simpl; rewrite ?int_ltu_rd, ?(int_eq_rd false); unfold rd32;
      rewrite ?Z.leb_antisym; reflexivity.
Qed.

Lemma cmp_rd64 : forall c sg n1 n2,
  (match sg with Signed => Int64.cmp c n1 n2 | Unsigned => Int64.cmpu c n1 n2 end) =
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c)
    (rd64 (sgb sg) n1) (rd64 (sgb sg) n2).
Proof.
  intros c sg n1 n2. destruct sg.
  - destruct c; simpl; rewrite ?int64_lt_rd, ?(int64_eq_rd true); unfold rd64;
      rewrite ?Z.leb_antisym; reflexivity.
  - destruct c; simpl; rewrite ?int64_ltu_rd, ?(int64_eq_rd false); unfold rd64;
      rewrite ?Z.leb_antisym; reflexivity.
Qed.

Definition cmp_bop (c : comparison) : CvalTypes.binop :=
  match c with
  | Ceq => CvalTypes.BEq
  | Cne => CvalTypes.BNe
  | Clt => CvalTypes.BLt
  | Cle => CvalTypes.BLe
  | Cgt => CvalTypes.BGt
  | Cge => CvalTypes.BGe
  end.

Lemma cmp_ok : forall c sgo w c1 c2 z1 z2,
  wfc c1 -> wfc c2 -> 1 <= w -> gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) ->
  gcc sgo (fbi (cmp_bop c) (ik w sgo) c1 c2)
    (Val.of_bool
       (CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c) z1 z2)).
Proof.
  intros c sgo w c1 c2 z1 z2 W1 W2 Hw G1 G2. apply gcc_of_bool.
  replace (if CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c) z1 z2
           then 1 else 0)
    with (CvalForwardBackward.eval_binop_int (cmp_bop c) (ik w sgo) z1 z2)
    by (destruct c; reflexivity).
  apply CvalForwardBackward.forward_binop_int_sound_int; auto.
  destruct c; exact I.
Qed.

Lemma cmp_ok32 : forall c sg sgo c1 c2 n1 n2,
  wfc c1 -> wfc c2 ->
  gcc (sgb sg) c1 (Vint n1) -> gcc (sgb sg) c2 (Vint n2) ->
  gcc sgo (fbi (cmp_bop c) (ik 32 sgo) c1 c2)
    (Val.of_bool (match sg with
                  | Signed => Int.cmp c n1 n2
                  | Unsigned => Int.cmpu c n1 n2
                  end)).
Proof.
  intros c sg sgo c1 c2 n1 n2 W1 W2 G1 G2. rewrite cmp_rd.
  rewrite gcc_vint in G1, G2. apply cmp_ok; auto. lia.
Qed.

Lemma cmp_ok64 : forall c sg sgo c1 c2 n1 n2,
  wfc c1 -> wfc c2 ->
  gcc (sgb sg) c1 (Vlong n1) -> gcc (sgb sg) c2 (Vlong n2) ->
  gcc sgo (fbi (cmp_bop c) (ik 64 sgo) c1 c2)
    (Val.of_bool (match sg with
                  | Signed => Int64.cmp c n1 n2
                  | Unsigned => Int64.cmpu c n1 n2
                  end)).
Proof.
  intros c sg sgo c1 c2 n1 n2 W1 W2 G1 G2. rewrite cmp_rd64.
  rewrite gcc_vlong in G1, G2. apply cmp_ok; auto. lia.
Qed.

(** Abstract arithmetic at width [w]; the operands are read at signedness
    [s] (the signedness of the usual arithmetic conversion), the result is
    read at signedness [sgo]. *)
Definition abs_arith (w : Z) (s sgo : bool) (op : binary_operation)
    (c1 c2 : acv) : acv :=
  match op with
  | Oadd => fbi CvalTypes.BPlusA (ik w sgo) c1 c2
  | Osub => fbi CvalTypes.BMinusA (ik w sgo) c1 c2
  | Omul => fbi CvalTypes.BMult (ik w sgo) c1 c2
  | Odiv => fbi CvalTypes.BDiv (ik w sgo) c1 c2
  | Omod => fbi CvalTypes.BMod (ik w sgo) c1 c2
  | Oand => fbi CvalTypes.BBAnd (ik w sgo) (rr w s false c1) (rr w s false c2)
  | Oor => fbi CvalTypes.BBOr (ik w sgo) (rr w s false c1) (rr w s false c2)
  | Oxor => fbi CvalTypes.BBXor (ik w sgo) (rr w s false c1) (rr w s false c2)
  | Oeq => fbi (cmp_bop Ceq) (ik w sgo) c1 c2
  | One => fbi (cmp_bop Cne) (ik w sgo) c1 c2
  | Olt => fbi (cmp_bop Clt) (ik w sgo) c1 c2
  | Ogt => fbi (cmp_bop Cgt) (ik w sgo) c1 c2
  | Ole => fbi (cmp_bop Cle) (ik w sgo) c1 c2
  | Oge => fbi (cmp_bop Cge) (ik w sgo) c1 c2
  | Oshl => ctop
  | Oshr => ctop
  end.

Lemma abs_arith_wf : forall w s sgo op c1 c2,
  wfc c1 -> wfc c2 -> wfc (abs_arith w s sgo op c1 c2).
Proof.
  intros w s sgo op c1 c2 W1 W2. destruct op; unfold abs_arith;
    auto using ctop_wf, rr_wf, CvalForwardBackward.forward_binop_int_wf.
Qed.

(** The integer cases of the Clight binary operations, as selected by
    [Cop.sem_binarith] (proof-side reformulation; the link with
    [Cop.sem_binary_operation] is lemma [binop_int_inv]). *)
Definition sem_i32 (op : binary_operation) (sg : signedness) (n1 n2 : int)
    : option val :=
  match op with
  | Oadd => Some (Vint (Int.add n1 n2))
  | Osub => Some (Vint (Int.sub n1 n2))
  | Omul => Some (Vint (Int.mul n1 n2))
  | Odiv =>
      match sg with
      | Signed =>
          if Int.eq n2 Int.zero
          || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone
          then None else Some (Vint (Int.divs n1 n2))
      | Unsigned =>
          if Int.eq n2 Int.zero then None else Some (Vint (Int.divu n1 n2))
      end
  | Omod =>
      match sg with
      | Signed =>
          if Int.eq n2 Int.zero
          || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone
          then None else Some (Vint (Int.mods n1 n2))
      | Unsigned =>
          if Int.eq n2 Int.zero then None else Some (Vint (Int.modu n1 n2))
      end
  | Oand => Some (Vint (Int.and n1 n2))
  | Oor => Some (Vint (Int.or n1 n2))
  | Oxor => Some (Vint (Int.xor n1 n2))
  | Oeq => Some (Val.of_bool (match sg with Signed => Int.cmp Ceq n1 n2 | Unsigned => Int.cmpu Ceq n1 n2 end))
  | One => Some (Val.of_bool (match sg with Signed => Int.cmp Cne n1 n2 | Unsigned => Int.cmpu Cne n1 n2 end))
  | Olt => Some (Val.of_bool (match sg with Signed => Int.cmp Clt n1 n2 | Unsigned => Int.cmpu Clt n1 n2 end))
  | Ogt => Some (Val.of_bool (match sg with Signed => Int.cmp Cgt n1 n2 | Unsigned => Int.cmpu Cgt n1 n2 end))
  | Ole => Some (Val.of_bool (match sg with Signed => Int.cmp Cle n1 n2 | Unsigned => Int.cmpu Cle n1 n2 end))
  | Oge => Some (Val.of_bool (match sg with Signed => Int.cmp Cge n1 n2 | Unsigned => Int.cmpu Cge n1 n2 end))
  | Oshl => None
  | Oshr => None
  end.

Definition sem_i64 (op : binary_operation) (sg : signedness) (n1 n2 : int64)
    : option val :=
  match op with
  | Oadd => Some (Vlong (Int64.add n1 n2))
  | Osub => Some (Vlong (Int64.sub n1 n2))
  | Omul => Some (Vlong (Int64.mul n1 n2))
  | Odiv =>
      match sg with
      | Signed =>
          if Int64.eq n2 Int64.zero
          || Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone
          then None else Some (Vlong (Int64.divs n1 n2))
      | Unsigned =>
          if Int64.eq n2 Int64.zero then None else Some (Vlong (Int64.divu n1 n2))
      end
  | Omod =>
      match sg with
      | Signed =>
          if Int64.eq n2 Int64.zero
          || Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone
          then None else Some (Vlong (Int64.mods n1 n2))
      | Unsigned =>
          if Int64.eq n2 Int64.zero then None else Some (Vlong (Int64.modu n1 n2))
      end
  | Oand => Some (Vlong (Int64.and n1 n2))
  | Oor => Some (Vlong (Int64.or n1 n2))
  | Oxor => Some (Vlong (Int64.xor n1 n2))
  | Oeq => Some (Val.of_bool (match sg with Signed => Int64.cmp Ceq n1 n2 | Unsigned => Int64.cmpu Ceq n1 n2 end))
  | One => Some (Val.of_bool (match sg with Signed => Int64.cmp Cne n1 n2 | Unsigned => Int64.cmpu Cne n1 n2 end))
  | Olt => Some (Val.of_bool (match sg with Signed => Int64.cmp Clt n1 n2 | Unsigned => Int64.cmpu Clt n1 n2 end))
  | Ogt => Some (Val.of_bool (match sg with Signed => Int64.cmp Cgt n1 n2 | Unsigned => Int64.cmpu Cgt n1 n2 end))
  | Ole => Some (Val.of_bool (match sg with Signed => Int64.cmp Cle n1 n2 | Unsigned => Int64.cmpu Cle n1 n2 end))
  | Oge => Some (Val.of_bool (match sg with Signed => Int64.cmp Cge n1 n2 | Unsigned => Int64.cmpu Cge n1 n2 end))
  | Oshl => None
  | Oshr => None
  end.

Lemma arith32_ok : forall op sg sgo c1 c2 n1 n2 v,
  wfc c1 -> wfc c2 ->
  gcc (sgb sg) c1 (Vint n1) -> gcc (sgb sg) c2 (Vint n2) ->
  sem_i32 op sg n1 n2 = Some v ->
  gcc sgo (abs_arith 32 (sgb sg) sgo op c1 c2) v.
Proof.
  intros op sg sgo c1 c2 n1 n2 v W1 W2 G1 G2 H.
  pose proof G1 as H1. pose proof G2 as H2. rewrite gcc_vint in H1, H2.
  destruct op; unfold abs_arith; unfold sem_i32 in H;
    try discriminate H;
    try (injection H as <-;
         first [apply (cmp_ok32 Ceq) | apply (cmp_ok32 Cne) | apply (cmp_ok32 Clt)
               | apply (cmp_ok32 Cgt) | apply (cmp_ok32 Cle) | apply (cmp_ok32 Cge)];
         assumption).
  - inversion H; subst v.
    eapply int_res; eauto; [exact I | reflexivity | apply add_rd].
  - inversion H; subst v.
    eapply int_res; eauto; [exact I | reflexivity | apply sub_rd].
  - inversion H; subst v.
    eapply int_res; eauto; [exact I | reflexivity | apply mul_rd].
  - destruct sg.
    + destruct (Int.eq n2 Int.zero) eqn:E; try discriminate H.
      destruct (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone);
        try discriminate H.
      inversion H; subst v.
      eapply int_res; eauto; [|reflexivity|reflexivity].
      simpl. apply (int_eq_false_rd true). exact E.
    + destruct (Int.eq n2 Int.zero) eqn:E; try discriminate H.
      inversion H; subst v.
      eapply int_res; eauto; [|reflexivity|].
      * simpl. apply (int_eq_false_rd false). exact E.
      * apply divu_rd. apply (int_eq_false_rd false). exact E.
  - destruct sg.
    + destruct (Int.eq n2 Int.zero) eqn:E; try discriminate H.
      destruct (Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone);
        try discriminate H.
      inversion H; subst v.
      eapply int_res; eauto; [|reflexivity|reflexivity].
      simpl. apply (int_eq_false_rd true). exact E.
    + destruct (Int.eq n2 Int.zero) eqn:E; try discriminate H.
      inversion H; subst v.
      eapply int_res; eauto; [|reflexivity|].
      * simpl. apply (int_eq_false_rd false). exact E.
      * apply modu_rd. apply (int_eq_false_rd false). exact E.
  - inversion H; subst v.
    eapply int_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr32 _ false _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
  - inversion H; subst v.
    eapply int_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr32 _ false _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
  - inversion H; subst v.
    eapply int_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr32 _ false _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
Qed.

Lemma arith64_ok : forall op sg sgo c1 c2 n1 n2 v,
  wfc c1 -> wfc c2 ->
  gcc (sgb sg) c1 (Vlong n1) -> gcc (sgb sg) c2 (Vlong n2) ->
  sem_i64 op sg n1 n2 = Some v ->
  gcc sgo (abs_arith 64 (sgb sg) sgo op c1 c2) v.
Proof.
  intros op sg sgo c1 c2 n1 n2 v W1 W2 G1 G2 H.
  pose proof G1 as H1. pose proof G2 as H2. rewrite gcc_vlong in H1, H2.
  destruct op; unfold abs_arith; unfold sem_i64 in H;
    try discriminate H;
    try (injection H as <-;
         first [apply (cmp_ok64 Ceq) | apply (cmp_ok64 Cne) | apply (cmp_ok64 Clt)
               | apply (cmp_ok64 Cgt) | apply (cmp_ok64 Cle) | apply (cmp_ok64 Cge)];
         assumption).
  - inversion H; subst v.
    eapply long_res; eauto; [exact I | reflexivity | apply add_rd64].
  - inversion H; subst v.
    eapply long_res; eauto; [exact I | reflexivity | apply sub_rd64].
  - inversion H; subst v.
    eapply long_res; eauto; [exact I | reflexivity | apply mul_rd64].
  - destruct sg.
    + destruct (Int64.eq n2 Int64.zero) eqn:E; try discriminate H.
      destruct (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone);
        try discriminate H.
      inversion H; subst v.
      eapply long_res; eauto; [|reflexivity|reflexivity].
      simpl. apply (int64_eq_false_rd true). exact E.
    + destruct (Int64.eq n2 Int64.zero) eqn:E; try discriminate H.
      inversion H; subst v.
      eapply long_res; eauto; [|reflexivity|].
      * simpl. apply (int64_eq_false_rd false). exact E.
      * apply divu_rd64. apply (int64_eq_false_rd false). exact E.
  - destruct sg.
    + destruct (Int64.eq n2 Int64.zero) eqn:E; try discriminate H.
      destruct (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone);
        try discriminate H.
      inversion H; subst v.
      eapply long_res; eauto; [|reflexivity|reflexivity].
      simpl. apply (int64_eq_false_rd true). exact E.
    + destruct (Int64.eq n2 Int64.zero) eqn:E; try discriminate H.
      inversion H; subst v.
      eapply long_res; eauto; [|reflexivity|].
      * simpl. apply (int64_eq_false_rd false). exact E.
      * apply modu_rd64. apply (int64_eq_false_rd false). exact E.
  - inversion H; subst v.
    eapply long_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr64 _ false _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
  - inversion H; subst v.
    eapply long_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr64 _ false _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
  - inversion H; subst v.
    eapply long_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr64 _ false _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
      | exact I | reflexivity | reflexivity].
Qed.

(** ========================================================================= *)
(** Section 4: Dispatch of the Clight binary operations                       *)
(** ========================================================================= *)

Lemma binarith_i : forall si sl sf ss v1 t1 v2 t2 m sg v,
  classify_binarith t1 t2 = bin_case_i sg ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tint I32 sg noattr) m = Some (Vint n1) /\
    sem_cast v2 t2 (Tint I32 sg noattr) m = Some (Vint n2) /\
    si sg n1 n2 = Some v.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m sg v Hc H.
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H.
  cbn [binarith_type] in H.
  destruct (sem_cast v1 t1 (Tint I32 sg noattr) m) as [x1|]; try discriminate H.
  destruct (sem_cast v2 t2 (Tint I32 sg noattr) m) as [x2|]; try discriminate H.
  destruct x1; try discriminate H. destruct x2; try discriminate H.
  eauto.
Qed.

Lemma binarith_l : forall si sl sf ss v1 t1 v2 t2 m sg v,
  classify_binarith t1 t2 = bin_case_l sg ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tlong sg noattr) m = Some (Vlong n1) /\
    sem_cast v2 t2 (Tlong sg noattr) m = Some (Vlong n2) /\
    sl sg n1 n2 = Some v.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m sg v Hc H.
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H.
  cbn [binarith_type] in H.
  destruct (sem_cast v1 t1 (Tlong sg noattr) m) as [x1|]; try discriminate H.
  destruct (sem_cast v2 t2 (Tlong sg noattr) m) as [x2|]; try discriminate H.
  destruct x1; try discriminate H. destruct x2; try discriminate H.
  eauto.
Qed.

Lemma binarith_P : forall (P : val -> Prop) si sl sf ss v1 t1 v2 t2 m v,
  (forall sg a b r, si sg a b = Some r -> P r) ->
  (forall sg a b r, sl sg a b = Some r -> P r) ->
  (forall a b r, sf a b = Some r -> P r) ->
  (forall a b r, ss a b = Some r -> P r) ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = Some v -> P v.
Proof.
  intros P si sl sf ss v1 t1 v2 t2 m v Hi Hl Hf Hs H.
  unfold sem_binarith in H. cbv zeta in H.
  destruct (sem_cast v1 t1 _ m) as [x1|]; try discriminate H.
  destruct (sem_cast v2 t2 _ m) as [x2|]; try discriminate H.
  destruct (classify_binarith t1 t2); try discriminate H;
    destruct x1; try discriminate H; destruct x2; try discriminate H; eauto.
Qed.

Definition arith_ok (op : binary_operation) (t1 t2 : type) : bool :=
  match op with
  | Oadd => match classify_add t1 t2 with add_default => true | _ => false end
  | Osub => match classify_sub t1 t2 with sub_default => true | _ => false end
  | Oshl => false
  | Oshr => false
  | Oeq | One | Olt | Ogt | Ole | Oge =>
      match classify_cmp t1 t2 with cmp_default => true | _ => false end
  | _ => true
  end.

Definition is_cmp (op : binary_operation) : bool :=
  match op with
  | Oeq | One | Olt | Ogt | Ole | Oge => true
  | _ => false
  end.

Ltac unf_sem H :=
  try unfold sem_add in H; try unfold sem_sub in H; try unfold sem_mul in H;
  try unfold sem_div in H; try unfold sem_mod in H; try unfold sem_and in H;
  try unfold sem_or in H; try unfold sem_xor in H; try unfold sem_cmp in H.

Lemma binop_int_inv : forall ce op v1 t1 v2 t2 m sg v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_i sg ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tint I32 sg noattr) m = Some (Vint n1) /\
    sem_cast v2 t2 (Tint I32 sg noattr) m = Some (Vint n2) /\
    sem_i32 op sg n1 n2 = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m sg v A C H.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation in H;
    try discriminate A; unf_sem H;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    exact (binarith_i _ _ _ _ _ _ _ _ _ _ _ C H).
Qed.

Lemma binop_long_inv : forall ce op v1 t1 v2 t2 m sg v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_l sg ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tlong sg noattr) m = Some (Vlong n1) /\
    sem_cast v2 t2 (Tlong sg noattr) m = Some (Vlong n2) /\
    sem_i64 op sg n1 n2 = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m sg v A C H.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation in H;
    try discriminate A; unf_sem H;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    exact (binarith_l _ _ _ _ _ _ _ _ _ _ _ C H).
Qed.

(** ** Floating-point binary operations *)

Definition sem_f64 (op : binary_operation) (f1 f2 : float) : option val :=
  match op with
  | Oadd => Some (Vfloat (Float.add f1 f2))
  | Osub => Some (Vfloat (Float.sub f1 f2))
  | Omul => Some (Vfloat (Float.mul f1 f2))
  | Odiv => Some (Vfloat (Float.div f1 f2))
  | Oeq => Some (Val.of_bool (Float.cmp Ceq f1 f2))
  | One => Some (Val.of_bool (Float.cmp Cne f1 f2))
  | Olt => Some (Val.of_bool (Float.cmp Clt f1 f2))
  | Ogt => Some (Val.of_bool (Float.cmp Cgt f1 f2))
  | Ole => Some (Val.of_bool (Float.cmp Cle f1 f2))
  | Oge => Some (Val.of_bool (Float.cmp Cge f1 f2))
  | _ => None
  end.

Definition sem_f32 (op : binary_operation) (f1 f2 : float32) : option val :=
  match op with
  | Oadd => Some (Vsingle (Float32.add f1 f2))
  | Osub => Some (Vsingle (Float32.sub f1 f2))
  | Omul => Some (Vsingle (Float32.mul f1 f2))
  | Odiv => Some (Vsingle (Float32.div f1 f2))
  | Oeq => Some (Val.of_bool (Float32.cmp Ceq f1 f2))
  | One => Some (Val.of_bool (Float32.cmp Cne f1 f2))
  | Olt => Some (Val.of_bool (Float32.cmp Clt f1 f2))
  | Ogt => Some (Val.of_bool (Float32.cmp Cgt f1 f2))
  | Ole => Some (Val.of_bool (Float32.cmp Cle f1 f2))
  | Oge => Some (Val.of_bool (Float32.cmp Cge f1 f2))
  | _ => None
  end.

Lemma binarith_f : forall si sl sf ss v1 t1 v2 t2 m v,
  classify_binarith t1 t2 = bin_case_f ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tfloat F64 noattr) m = Some (Vfloat n1) /\
    sem_cast v2 t2 (Tfloat F64 noattr) m = Some (Vfloat n2) /\
    sf n1 n2 = Some v.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m v Hc H.
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H.
  cbn [binarith_type] in H.
  destruct (sem_cast v1 t1 (Tfloat F64 noattr) m) as [x1|]; try discriminate H.
  destruct (sem_cast v2 t2 (Tfloat F64 noattr) m) as [x2|]; try discriminate H.
  destruct x1; try discriminate H. destruct x2; try discriminate H.
  eauto.
Qed.

Lemma binarith_s : forall si sl sf ss v1 t1 v2 t2 m v,
  classify_binarith t1 t2 = bin_case_s ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tfloat F32 noattr) m = Some (Vsingle n1) /\
    sem_cast v2 t2 (Tfloat F32 noattr) m = Some (Vsingle n2) /\
    ss n1 n2 = Some v.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m v Hc H.
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H.
  cbn [binarith_type] in H.
  destruct (sem_cast v1 t1 (Tfloat F32 noattr) m) as [x1|]; try discriminate H.
  destruct (sem_cast v2 t2 (Tfloat F32 noattr) m) as [x2|]; try discriminate H.
  destruct x1; try discriminate H. destruct x2; try discriminate H.
  eauto.
Qed.

Lemma binop_f_inv : forall ce op v1 t1 v2 t2 m v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_f ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tfloat F64 noattr) m = Some (Vfloat n1) /\
    sem_cast v2 t2 (Tfloat F64 noattr) m = Some (Vfloat n2) /\
    sem_f64 op n1 n2 = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m v A C H.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation in H;
    try discriminate A; unf_sem H;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    exact (binarith_f _ _ _ _ _ _ _ _ _ _ C H).
Qed.

Lemma binop_s_inv : forall ce op v1 t1 v2 t2 m v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_s ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists n1 n2,
    sem_cast v1 t1 (Tfloat F32 noattr) m = Some (Vsingle n1) /\
    sem_cast v2 t2 (Tfloat F32 noattr) m = Some (Vsingle n2) /\
    sem_f32 op n1 n2 = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m v A C H.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation in H;
    try discriminate A; unf_sem H;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    exact (binarith_s _ _ _ _ _ _ _ _ _ _ C H).
Qed.

Local Abbreviation tru := (CvalForwardBackward.cv_of_ctruth engine_sc).
Local Abbreviation crl := CvalCompCertBridge.cc_to_crel.

Definition fbin64 (op : binary_operation) (c1 c2 : acv) : option acv :=
  match op with
  | Oadd => Some (CvalCompCertBridge.cv_add_f64 c1 c2)
  | Osub => Some (CvalCompCertBridge.cv_sub_f64 c1 c2)
  | Omul => Some (CvalCompCertBridge.cv_mul_f64 c1 c2)
  | Odiv => Some (CvalCompCertBridge.cv_div_f64 c1 c2)
  | _ =>
      match cmp_of op with
      | Some c => Some (tru (CvalCompCertBridge.cv_forward_comp_f64 (crl c) c1 c2))
      | None => None
      end
  end.

Definition fbin32 (op : binary_operation) (c1 c2 : acv) : option acv :=
  match op with
  | Oadd => Some (CvalCompCertBridge.cv_add_f32 c1 c2)
  | Osub => Some (CvalCompCertBridge.cv_sub_f32 c1 c2)
  | Omul => Some (CvalCompCertBridge.cv_mul_f32 c1 c2)
  | Odiv => Some (CvalCompCertBridge.cv_div_f32 c1 c2)
  | _ =>
      match cmp_of op with
      | Some c => Some (tru (CvalCompCertBridge.cv_forward_comp_f32 (crl c) c1 c2))
      | None => None
      end
  end.

Lemma lift64_wf : forall f c1 c2,
  (forall a b : fv64, FvalSpec.wf a -> FvalSpec.wf b -> FvalSpec.wf (f a b)) ->
  wfc c1 -> wfc c2 -> wfc (CvalCompCertBridge.cv_lift_binop_f64 f c1 c2).
Proof.
  intros f c1 c2 Hf W1 W2. unfold CvalCompCertBridge.cv_lift_binop_f64.
  destruct (_ || _); [apply CvalSpec.cv_bottom_wf|].
  destruct (fx64 c1) as [a|] eqn:E1; [|apply ctop_wf].
  destruct (fx64 c2) as [b|] eqn:E2; [|apply ctop_wf].
  apply (fj64_wf (f a b)).
  apply Hf; [exact (fx64_wf _ _ W1 E1) | exact (fx64_wf _ _ W2 E2)].
Qed.

Lemma lift32_wf : forall f c1 c2,
  (forall a b : fv32, FvalSpec.wf a -> FvalSpec.wf b -> FvalSpec.wf (f a b)) ->
  wfc c1 -> wfc c2 -> wfc (CvalCompCertBridge.cv_lift_binop_f32 f c1 c2).
Proof.
  intros f c1 c2 Hf W1 W2. unfold CvalCompCertBridge.cv_lift_binop_f32.
  destruct (_ || _); [apply CvalSpec.cv_bottom_wf|].
  destruct (fx32 c1) as [a|] eqn:E1; [|apply ctop_wf].
  destruct (fx32 c2) as [b|] eqn:E2; [|apply ctop_wf].
  apply (fj32_wf (f a b)).
  apply Hf; [exact (fx32_wf _ _ W1 E1) | exact (fx32_wf _ _ W2 E2)].
Qed.

Lemma fbin64_wf : forall op c1 c2 cv,
  wfc c1 -> wfc c2 -> fbin64 op c1 c2 = Some cv -> wfc cv.
Proof.
  intros op c1 c2 cv W1 W2 H.
  destruct op; cbn [fbin64 cmp_of] in H; try discriminate H; injection H as <-;
    try apply CvalForwardBackward.cv_of_ctruth_wf;
    (apply lift64_wf; [|exact W1 | exact W2]); intros a b Wa Wb.
  - apply FvalArith.add_wf; assumption.
  - apply FvalArith.sub_wf; assumption.
  - apply FvalArith.mul_wf; assumption.
  - apply FvalArith.div_wf; assumption.
Qed.

Lemma fbin32_wf : forall op c1 c2 cv,
  wfc c1 -> wfc c2 -> fbin32 op c1 c2 = Some cv -> wfc cv.
Proof.
  intros op c1 c2 cv W1 W2 H.
  destruct op; cbn [fbin32 cmp_of] in H; try discriminate H; injection H as <-;
    try apply CvalForwardBackward.cv_of_ctruth_wf;
    (apply lift32_wf; [|exact W1 | exact W2]); intros a b Wa Wb.
  - apply FvalArith.add_wf; assumption.
  - apply FvalArith.sub_wf; assumption.
  - apply FvalArith.mul_wf; assumption.
  - apply FvalArith.div_wf; assumption.
Qed.

Lemma tru_g : forall sgo t (b : bool),
  CvalCompCertBridge.ctruth_agrees_bool t b -> gcc sgo (tru t) (Val.of_bool b).
Proof.
  intros sgo t b H. apply gcc_of_bool.
  apply CvalForwardBackward.cv_of_ctruth_sound; intros E; rewrite E in H; exact H.
Qed.

Lemma fbin64_sound : forall op s1 s2 sgo c1 c2 f1 f2 v cv,
  wfc c1 -> wfc c2 -> gcc s1 c1 (Vfloat f1) -> gcc s2 c2 (Vfloat f2) ->
  sem_f64 op f1 f2 = Some v -> fbin64 op c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros op s1 s2 sgo c1 c2 f1 f2 v cv W1 W2 G1 G2 Hs H.
  destruct op; cbn [fbin64 cmp_of sem_f64] in *; try discriminate H;
    injection H as <-; injection Hs as <-;
    try (match goal with
         | |- context [Float.cmp ?c _ _] =>
             apply tru_g;
             exact (proj1 (CvalCompCertBridge.compcert_val_cmpf_sound engine_sc
                             engine_bm c c1 c2 f1 f2 W1 W2 G1 G2))
         end).
  - exact (CvalCompCertBridge.compcert_val_addf_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_subf_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_mulf_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_divf_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
Qed.

Lemma fbin32_sound : forall op s1 s2 sgo c1 c2 f1 f2 v cv,
  wfc c1 -> wfc c2 -> gcc s1 c1 (Vsingle f1) -> gcc s2 c2 (Vsingle f2) ->
  sem_f32 op f1 f2 = Some v -> fbin32 op c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros op s1 s2 sgo c1 c2 f1 f2 v cv W1 W2 G1 G2 Hs H.
  destruct op; cbn [fbin32 cmp_of sem_f32] in *; try discriminate H;
    injection H as <-; injection Hs as <-;
    try (match goal with
         | |- context [Float32.cmp ?c _ _] =>
             apply tru_g;
             exact (proj1 (CvalCompCertBridge.compcert_val_cmpfs_sound engine_sc
                             engine_bm c c1 c2 f1 f2 W1 W2 G1 G2))
         end).
  - exact (CvalCompCertBridge.compcert_val_addfs_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_subfs_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_mulfs_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
  - exact (CvalCompCertBridge.compcert_val_divfs_sound engine_sc engine_bm c1 c2 f1 f2 W1 W2 G1 G2).
Qed.

Lemma sem_cmp_bool : forall c v1 t1 v2 t2 m v,
  sem_cmp c v1 t1 v2 t2 m = Some v -> exists b, v = Val.of_bool b.
Proof.
  intros c v1 t1 v2 t2 m v H. unfold sem_cmp in H.
  destruct (classify_cmp t1 t2).
  6: { eapply (binarith_P (fun r => exists b, r = Val.of_bool b)); [ .. | exact H];
       cbv beta; intros;
       match goal with X : Some _ = Some _ |- _ => inversion X end; eauto. }
  all: unfold cmp_ptr, option_map in H;
    repeat match type of H with
           | context [match ?x with _ => _ end] => destruct x; try discriminate H
           end;
    inversion H; eauto.
Qed.

Lemma cmp_op_bool : forall ce op v1 t1 v2 t2 m v,
  is_cmp op = true -> sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists b, v = Val.of_bool b.
Proof.
  intros ce op v1 t1 v2 t2 m v K H.
  destruct op; try discriminate K; exact (sem_cmp_bool _ _ _ _ _ _ _ H).
Qed.

(** ** Shifts *)

Definition shift_core (w1 w2 : Z) (op : binary_operation) (s s1 s2 sgo : bool)
    (c1 c2 : acv) : acv :=
  match op with
  | Oshl =>
      fbi CvalTypes.BShiftlt (ik w1 sgo) (rr w1 s1 false c1) (rr w2 s2 false c2)
  | _ =>
      fbi CvalTypes.BShiftrt (ik w1 sgo) (rr w1 s1 s c1) (rr w2 s2 false c2)
  end.

Definition abs_shift (op : binary_operation) (t1 t2 : type) (sgo : bool)
    (c1 c2 : acv) : option acv :=
  match classify_shift t1 t2 with
  | shift_case_ii sg =>
      Some (shift_core 32 32 op (sgb sg) (sg_of_type t1) (sg_of_type t2) sgo c1 c2)
  | shift_case_ll sg =>
      Some (shift_core 64 64 op (sgb sg) (sg_of_type t1) (sg_of_type t2) sgo c1 c2)
  | shift_case_li sg =>
      Some (shift_core 64 32 op (sgb sg) (sg_of_type t1) (sg_of_type t2) sgo c1 c2)
  | shift_case_il sg =>
      Some (shift_core 32 64 op (sgb sg) (sg_of_type t1) (sg_of_type t2) sgo c1 c2)
  | _ => None
  end.

Lemma abs_shift_wf : forall op t1 t2 sgo c1 c2 cv,
  wfc c1 -> wfc c2 -> abs_shift op t1 t2 sgo c1 c2 = Some cv -> wfc cv.
Proof.
  intros op t1 t2 sgo c1 c2 cv W1 W2 H. unfold abs_shift in H.
  destruct (classify_shift t1 t2); try discriminate H; injection H as <-;
    unfold shift_core; destruct op;
    auto using rr_wf, CvalForwardBackward.forward_binop_int_wf.
Qed.

Lemma int_in_int64 : forall i, 0 <= Int.unsigned i <= Int64.max_unsigned.
Proof.
  intros i. pose proof (Int.unsigned_range_2 i).
  assert (Int.max_unsigned <= Int64.max_unsigned) by (vm_compute; congruence).
  lia.
Qed.

Lemma shl_li : forall l i,
  Int64.shl l (Int64.repr (Int.unsigned i)) =
  Int64.repr (Z.shiftl (Int64.unsigned l) (Int.unsigned i)).
Proof.
  intros l i. unfold Int64.shl. rewrite Int64.unsigned_repr; [reflexivity|].
  apply int_in_int64.
Qed.

Lemma shr_li : forall l i,
  Int64.shr l (Int64.repr (Int.unsigned i)) =
  Int64.repr (Z.shiftr (Int64.signed l) (Int.unsigned i)).
Proof.
  intros l i. unfold Int64.shr. rewrite Int64.unsigned_repr; [reflexivity|].
  apply int_in_int64.
Qed.

Lemma shru_li : forall l i,
  Int64.shru l (Int64.repr (Int.unsigned i)) =
  Int64.repr (Z.shiftr (Int64.unsigned l) (Int.unsigned i)).
Proof.
  intros l i. unfold Int64.shru. rewrite Int64.unsigned_repr; [reflexivity|].
  apply int_in_int64.
Qed.

Lemma loword_small : forall l,
  Int64.ltu l (Int64.repr 32) = true ->
  Int.unsigned (Int64.loword l) = Int64.unsigned l.
Proof.
  intros l H. unfold Int64.ltu in H.
  destruct (zlt (Int64.unsigned l) (Int64.unsigned (Int64.repr 32))) as [L|];
    [|discriminate H].
  change (Int64.unsigned (Int64.repr 32)) with 32 in L.
  unfold Int64.loword. apply Int.unsigned_repr.
  pose proof (Int64.unsigned_range l).
  assert (32 <= Int.max_unsigned) by (vm_compute; congruence). lia.
Qed.

Lemma abs_shl_sound : forall t1 t2 sgo c1 c2 v1 v2 v cv,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_shl v1 t1 v2 t2 = Some v ->
  abs_shift Oshl t1 t2 sgo c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros t1 t2 sgo c1 c2 v1 v2 v cv W1 W2 G1 G2 H Ha.
  unfold sem_shl, sem_shift in H. unfold abs_shift in Ha.
  destruct (classify_shift t1 t2) as [sg | sg | sg | sg | ];
    try discriminate Ha; injection Ha as <-; unfold shift_core;
    destruct v1 as [| i1 | l1 | f1 | f1 | b1 o1]; try discriminate H;
    destruct v2 as [| i2 | l2 | f2 | f2 | b2 o2]; try discriminate H;
    match type of H with
    | (if ?x then _ else _) = _ => destruct x eqn:L; try discriminate H
    end; injection H as <-.
  - eapply int_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr32 _ false _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
      | simpl; pose proof (Int.unsigned_range i2); lia
      | reflexivity | reflexivity].
  - eapply long_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr64 _ false _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
      | simpl; pose proof (Int64.unsigned_range l2); lia
      | reflexivity | reflexivity].
  - eapply int_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr32 _ false _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
      | simpl; pose proof (Int64.unsigned_range l2); lia
      | reflexivity
      | unfold Int.shl; rewrite (loword_small _ L); reflexivity].
  - eapply long_res;
      [apply rr_wf; exact W1 | apply rr_wf; exact W2
      | exact (rr64 _ false _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
      | simpl; pose proof (Int.unsigned_range i2); lia
      | reflexivity | apply shl_li].
Qed.

Lemma abs_shr_sound : forall t1 t2 sgo c1 c2 v1 v2 v cv,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_shr v1 t1 v2 t2 = Some v ->
  abs_shift Oshr t1 t2 sgo c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros t1 t2 sgo c1 c2 v1 v2 v cv W1 W2 G1 G2 H Ha.
  unfold sem_shr, sem_shift in H. unfold abs_shift in Ha.
  destruct (classify_shift t1 t2) as [sg | sg | sg | sg | ];
    try discriminate Ha; injection Ha as <-; unfold shift_core;
    destruct v1 as [| i1 | l1 | f1 | f1 | b1 o1]; try discriminate H;
    destruct v2 as [| i2 | l2 | f2 | f2 | b2 o2]; try discriminate H;
    match type of H with
    | (if ?x then _ else _) = _ => destruct x eqn:L; try discriminate H
    end; injection H as <-.
  - destruct sg;
      (eapply int_res;
        [apply rr_wf; exact W1 | apply rr_wf; exact W2
        | exact (rr32 _ _ _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
        | simpl; pose proof (Int.unsigned_range i2); lia
        | reflexivity | reflexivity]).
  - destruct sg;
      (eapply long_res;
        [apply rr_wf; exact W1 | apply rr_wf; exact W2
        | exact (rr64 _ _ _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
        | simpl; pose proof (Int64.unsigned_range l2); lia
        | reflexivity | reflexivity]).
  - destruct sg;
      (eapply int_res;
        [apply rr_wf; exact W1 | apply rr_wf; exact W2
        | exact (rr32 _ _ _ _ W1 G1) | exact (rr64 _ false _ _ W2 G2)
        | simpl; pose proof (Int64.unsigned_range l2); lia
        | reflexivity
        | first [ unfold Int.shr; rewrite (loword_small _ L); reflexivity
                | unfold Int.shru; rewrite (loword_small _ L); reflexivity ]]).
  - destruct sg;
      (eapply long_res;
        [apply rr_wf; exact W1 | apply rr_wf; exact W2
        | exact (rr64 _ _ _ _ W1 G1) | exact (rr32 _ false _ _ W2 G2)
        | simpl; pose proof (Int.unsigned_range i2); lia
        | reflexivity | first [apply shr_li | apply shru_li]]).
Qed.

(** ** Pointer arithmetic

    [p + i] and [p - i] scale the index by the size of the pointed type and
    add it to the offsets of every base ([cv_add_untyped]).  CompCert
    computes the offset modulo [2^64]: the abstract result is kept only
    when every abstract offset lies in [[0, 2^64 - 1]], so that no
    wraparound is possible; otherwise the result is top. *)

Definition ptr_max : Z := 18446744073709551615.

Lemma ptr_max_ptrofs : Ptrofs.max_unsigned = ptr_max.
Proof. reflexivity. Qed.

Lemma ptr_max_int64 : Int64.max_unsigned = ptr_max.
Proof. reflexivity. Qed.

Definition iv_in (lo hi : Z) (iv : CvalTypes.ival) : bool :=
  match IvalSpec.min (CvalSpec.ival_to_itv_over iv),
        IvalSpec.max (CvalSpec.ival_to_itv_over iv) with
  | Some a, Some b => (lo <=? a) && (b <=? hi)
  | _, _ => false
  end.

Lemma iv_in_sound : forall lo hi iv z,
  CvalTypes.wf_ival engine_sc iv -> iv_in lo hi iv = true ->
  CvalTypes.gamma_ival iv (CvalTypes.CSInt z) -> lo <= z <= hi.
Proof.
  intros lo hi iv z W H G. unfold iv_in in H.
  destruct (CvalSpec.ival_to_itv_over_sound engine_sc iv z W G) as (A & B & _).
  destruct (IvalSpec.min (CvalSpec.ival_to_itv_over iv)) as [a|]; [|discriminate H].
  destruct (IvalSpec.max (CvalSpec.ival_to_itv_over iv)) as [b|]; [|discriminate H].
  apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. cbn in A, B. lia.
Qed.

Lemma map_lookup_in : forall b mp iv,
  CvalTypes.map_lookup b mp = Some iv -> In (b, iv) mp.
Proof.
  induction mp as [| [k v] mp IH]; intros iv H; cbn [CvalTypes.map_lookup] in H.
  - discriminate H.
  - destruct (k =? b) eqn:E.
    + apply Z.eqb_eq in E. inversion H; subst. left. reflexivity.
    + destruct (b <? k); [discriminate H|]. right. auto.
Qed.

(** Every offset of every base (the null base included) is in
    [[0, 2^64 - 1]]. *)
Definition offs_ok (c : acv) : bool :=
  match c with
  | CvalTypes.CVMap m => forallb (fun kv => iv_in 0 ptr_max (snd kv)) m
  | CvalTypes.CVTop _ _ => false
  end.

Lemma offs_ok_lookup : forall m k iv z,
  Forall (CvalTypes.wf_cval_entry engine_sc) m ->
  forallb (fun kv => iv_in 0 ptr_max (snd kv)) m = true ->
  CvalTypes.map_lookup k m = Some iv ->
  CvalTypes.gamma_ival iv (CvalTypes.CSInt z) -> 0 <= z <= ptr_max.
Proof.
  intros m k iv z F H L G. apply map_lookup_in in L.
  rewrite forallb_forall in H. pose proof (H _ L) as Hi. cbn [snd] in Hi.
  rewrite Forall_forall in F. destruct (F _ L) as (_ & W & _).
  eapply iv_in_sound; eauto.
Qed.

Lemma offs_ok_int : forall c z,
  wfc c -> offs_ok c = true -> gcv c (CCInt z) -> 0 <= z <= ptr_max.
Proof.
  intros c z W H G. destruct c as [bs o | m]; [discriminate H|].
  destruct W as [_ F]. cbn [offs_ok] in H. cbn [CvalTypes.gamma_cval] in G.
  destruct (CvalTypes.map_lookup CvalTypes.base_null m) as [iv|] eqn:L; [|contradiction].
  eapply offs_ok_lookup; eauto.
Qed.

Lemma offs_ok_ptr : forall c b z,
  wfc c -> offs_ok c = true -> gcv c (CvalTypes.CCPtr b z) -> 0 <= z <= ptr_max.
Proof.
  intros c b z W H G. destruct c as [bs o | m]; [discriminate H|].
  destruct W as [_ F]. cbn [offs_ok] in H. cbn [CvalTypes.gamma_cval] in G.
  destruct G as [_ G].
  destruct (CvalTypes.map_lookup b m) as [iv|] eqn:L; [|contradiction].
  eapply offs_ok_lookup; eauto.
Qed.

(** A singleton offset [{a}] is given the modulus [m] (remainder
    [a mod m]): the sum with an index scaled by [m] then keeps the
    congruence of the scaled index ([IvalArith.add] takes the gcd of the
    moduli, and a plain singleton has modulus 1). *)
Definition sharp_iv (m : Z) (iv : CvalTypes.ival) : CvalTypes.ival :=
  match IvalSpec.min (CvalSpec.ival_to_itv_over iv),
        IvalSpec.max (CvalSpec.ival_to_itv_over iv) with
  | Some a, Some b =>
      if (a =? b) && (0 <? m)
      then CvalTypes.ITop (IvalSpec.mk_itv (Some a) (Some a) (a mod m) m)
      else iv
  | _, _ => iv
  end.

Definition sharpen (m : Z) (p : acv) : acv :=
  match p with
  | CvalTypes.CVMap mp =>
      CvalTypes.CVMap (CvalPointerArith.cv_map_values (fun _ iv => sharp_iv m iv) mp)
  | CvalTypes.CVTop _ _ => p
  end.

Lemma sharp_iv_wf : forall m k iv,
  CvalTypes.wf_cval_entry engine_sc (k, iv) ->
  CvalTypes.wf_cval_entry engine_sc (k, sharp_iv m iv).
Proof.
  intros m k iv H. unfold sharp_iv.
  destruct (IvalSpec.min (CvalSpec.ival_to_itv_over iv)) as [a|]; [|exact H].
  destruct (IvalSpec.max (CvalSpec.ival_to_itv_over iv)) as [b|]; [|exact H].
  destruct ((a =? b) && (0 <? m)) eqn:E; [|exact H].
  apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E.
  destruct H as (Hk & _ & _ & _). unfold CvalTypes.wf_cval_entry. cbn [fst snd].
  split; [exact Hk|]. split; [|split; [exact I | intro; exact I]].
  cbn [CvalTypes.wf_ival]. unfold IvalSpec.wf. cbn.
  pose proof (Z.mod_pos_bound a m E). repeat split; lia.
Qed.

Lemma sharp_iv_g : forall m iv z,
  CvalTypes.wf_ival engine_sc iv ->
  CvalTypes.gamma_ival iv (CvalTypes.CSInt z) ->
  CvalTypes.gamma_ival (sharp_iv m iv) (CvalTypes.CSInt z).
Proof.
  intros m iv z W G. unfold sharp_iv.
  destruct (CvalSpec.ival_to_itv_over_sound engine_sc iv z W G) as (A & B & _).
  destruct (IvalSpec.min (CvalSpec.ival_to_itv_over iv)) as [a|]; [|exact G].
  destruct (IvalSpec.max (CvalSpec.ival_to_itv_over iv)) as [b|]; [|exact G].
  destruct ((a =? b) && (0 <? m)) eqn:E; [|exact G].
  apply andb_prop in E. destruct E as [E _]. apply Z.eqb_eq in E. subst b.
  cbn in A, B. assert (z = a) by lia. subst z.
  cbn [CvalTypes.gamma_ival]. unfold IvalSpec.gamma. cbn. repeat split; lia.
Qed.

Lemma sharpen_wf : forall m p, wfc p -> wfc (sharpen m p).
Proof.
  intros m p W. destruct p as [bs o | mp]; [exact W|].
  destruct W as [S F]. cbn [sharpen CvalTypes.wf_cval]. split.
  - rewrite CvalPointerArith.cv_map_values_keys. exact S.
  - apply CvalPointerArith.cv_map_values_Forall; [|exact F].
    intros k iv H. apply sharp_iv_wf. exact H.
Qed.

Lemma sharpen_lookup : forall m mp k iv z,
  Forall (CvalTypes.wf_cval_entry engine_sc) mp ->
  CvalTypes.map_lookup k mp = Some iv ->
  CvalTypes.gamma_ival iv (CvalTypes.CSInt z) ->
  match CvalTypes.map_lookup k
          (CvalPointerArith.cv_map_values (fun _ iv => sharp_iv m iv) mp) with
  | Some iv' => CvalTypes.gamma_ival iv' (CvalTypes.CSInt z)
  | None => False
  end.
Proof.
  intros m mp k iv z F L G.
  rewrite CvalPointerArith.cv_map_values_lookup, L.
  apply sharp_iv_g; [|exact G].
  apply map_lookup_in in L. rewrite Forall_forall in F.
  destruct (F _ L) as (_ & W & _). exact W.
Qed.

Lemma sharpen_int : forall m p z,
  wfc p -> gcv p (CCInt z) -> gcv (sharpen m p) (CCInt z).
Proof.
  intros m p z W G. destruct p as [bs o | mp]; [exact G|].
  destruct W as [_ F]. cbn [sharpen CvalTypes.gamma_cval] in *.
  destruct (CvalTypes.map_lookup CvalTypes.base_null mp) as [iv|] eqn:L; [|contradiction].
  eapply sharpen_lookup; eauto.
Qed.

Lemma sharpen_ptr : forall m p b z,
  wfc p -> gcv p (CvalTypes.CCPtr b z) -> gcv (sharpen m p) (CvalTypes.CCPtr b z).
Proof.
  intros m p b z W G. destruct p as [bs o | mp]; [exact G|].
  destruct W as [_ F]. cbn [sharpen CvalTypes.gamma_cval] in *.
  destruct G as [Hb G]. split; [exact Hb|].
  destruct (CvalTypes.map_lookup b mp) as [iv|] eqn:L; [|contradiction].
  eapply sharpen_lookup; eauto.
Qed.

(** [p + f * idx]: [p] is read unsigned, the result is read at [sgo]. *)
Definition ptr_add (f : Z) (p idx : acv) : acv :=
  CvalPointerArith.cv_add_untyped f (sharpen (Z.abs f) p) idx.

Definition ptr_arith (f : Z) (sgo : bool) (p idx : acv) : acv :=
  if offs_ok (ptr_add f p idx) then rr 64 false sgo (ptr_add f p idx) else ctop.

Lemma ptr_add_wf : forall f p idx, wfc p -> wfc idx -> wfc (ptr_add f p idx).
Proof.
  intros f p idx W1 W2. unfold ptr_add.
  apply CvalPointerArith.cv_add_untyped_wf; auto using sharpen_wf.
Qed.

Lemma ptr_arith_wf : forall f sgo p idx,
  wfc p -> wfc idx -> wfc (ptr_arith f sgo p idx).
Proof.
  intros f sgo p idx W1 W2. unfold ptr_arith.
  destruct (offs_ok _); [|apply ctop_wf].
  apply rr_wf. apply ptr_add_wf; assumption.
Qed.

Lemma ptr_arith_ptr : forall f sgo p idx b o z,
  wfc p -> wfc idx -> gcc false p (Vptr b o) -> gcv idx (CCInt z) ->
  gcc sgo (ptr_arith f sgo p idx)
    (Vptr b (Ptrofs.repr (Ptrofs.unsigned o + f * z))).
Proof.
  intros f sgo p idx b o z W1 W2 G1 G2. unfold ptr_arith.
  destruct (offs_ok _) eqn:E; [|apply gcc_ctop; discriminate].
  pose proof (ptr_add_wf f p idx W1 W2) as W.
  pose proof (CvalPointerArith.cv_add_untyped_sound_ptr_int engine_sc f _ idx _ _ z
                (sharpen_wf (Z.abs f) p W1) W2
                (sharpen_ptr (Z.abs f) p _ _ W1 G1) G2) as G.
  fold (ptr_add f p idx) in G.
  pose proof (offs_ok_ptr _ _ _ W E G) as R.
  apply rr_ptr; [exact W | lia |].
  cbn [CvalCompCertBridge.gamma_cc_val].
  rewrite Ptrofs.unsigned_repr by (rewrite ptr_max_ptrofs; exact R). exact G.
Qed.

Lemma ptr_arith_long : forall f sgo p idx n z,
  wfc p -> wfc idx -> gcc false p (Vlong n) -> gcv idx (CCInt z) ->
  gcc sgo (ptr_arith f sgo p idx)
    (Vlong (Int64.repr (Int64.unsigned n + f * z))).
Proof.
  intros f sgo p idx n z W1 W2 G1 G2. unfold ptr_arith.
  destruct (offs_ok _) eqn:E; [|apply gcc_ctop; discriminate].
  pose proof (ptr_add_wf f p idx W1 W2) as W.
  rewrite gcc_vlong in G1. cbn [rd64] in G1.
  pose proof (CvalPointerArith.cv_add_untyped_sound_int engine_sc f _ idx _ z
                (sharpen_wf (Z.abs f) p W1) W2
                (sharpen_int (Z.abs f) p _ W1 G1) G2) as G.
  fold (ptr_add f p idx) in G.
  pose proof (offs_ok_int _ _ W E G) as R.
  apply rr64; [exact W|].
  rewrite gcc_vlong. cbn [rd64].
  rewrite Int64.unsigned_repr by (rewrite ptr_max_int64; exact R). exact G.
Qed.

Lemma ptrofs_add_mul : forall o sz z,
  Ptrofs.add o (Ptrofs.mul (Ptrofs.repr sz) (Ptrofs.repr z)) =
  Ptrofs.repr (Ptrofs.unsigned o + sz * z).
Proof.
  intros o sz z. unfold Ptrofs.add, Ptrofs.mul. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_refl|].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma ptrofs_sub_mul : forall o sz z,
  Ptrofs.sub o (Ptrofs.mul (Ptrofs.repr sz) (Ptrofs.repr z)) =
  Ptrofs.repr (Ptrofs.unsigned o + (- sz) * z).
Proof.
  intros o sz z. unfold Ptrofs.sub, Ptrofs.mul. apply Ptrofs.eqm_samerepr.
  replace (Ptrofs.unsigned o + - sz * z) with (Ptrofs.unsigned o - sz * z) by lia.
  apply Ptrofs.eqm_sub; [apply Ptrofs.eqm_refl|].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma int64_add_mul : forall o sz z,
  Int64.add o (Int64.mul (Int64.repr sz) (Int64.repr z)) =
  Int64.repr (Int64.unsigned o + sz * z).
Proof.
  intros o sz z. unfold Int64.add, Int64.mul. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; [apply Int64.eqm_refl|].
  eapply Int64.eqm_trans; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  apply Int64.eqm_mult; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma int64_sub_mul : forall o sz z,
  Int64.sub o (Int64.mul (Int64.repr sz) (Int64.repr z)) =
  Int64.repr (Int64.unsigned o + (- sz) * z).
Proof.
  intros o sz z. unfold Int64.sub, Int64.mul. apply Int64.eqm_samerepr.
  replace (Int64.unsigned o + - sz * z) with (Int64.unsigned o - sz * z) by lia.
  apply Int64.eqm_sub; [apply Int64.eqm_refl|].
  eapply Int64.eqm_trans; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  apply Int64.eqm_mult; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma ptrofs_of_int_rd : forall si i,
  ptrofs_of_int si i = Ptrofs.repr (rd32 (sgb si) i).
Proof. intros si i. destruct si; reflexivity. Qed.

Lemma cast_int_long_rd : forall si i,
  cast_int_long si i = Int64.repr (rd32 (sgb si) i).
Proof. intros si i. destruct si; reflexivity. Qed.

Lemma ptrofs_of_int64_rd : forall s n,
  Ptrofs.of_int64 n = Ptrofs.repr (rd64 s n).
Proof.
  intros s n. unfold Ptrofs.of_int64. destruct s; [|reflexivity].
  apply Ptrofs.eqm_samerepr. unfold Ptrofs.eqm.
  rewrite (Ptrofs.modulus_eq64 eq_refl).
  apply Int64.eqm_sym. apply Int64.eqm_signed_unsigned.
Qed.

(** The four pointer cases of [Cop.sem_add]. *)
Definition abs_padd (ce : composite_env) (t1 t2 : type) (sgo : bool)
    (c1 c2 : acv) : option acv :=
  match classify_add t1 t2 with
  | add_case_pi ty si =>
      Some (ptr_arith (sizeof ce ty) sgo (rr 64 (sg_of_type t1) false c1)
              (rr 32 (sg_of_type t2) (sgb si) c2))
  | add_case_pl ty =>
      Some (ptr_arith (sizeof ce ty) sgo (rr 64 (sg_of_type t1) false c1) c2)
  | add_case_ip si ty =>
      Some (ptr_arith (sizeof ce ty) sgo (rr 64 (sg_of_type t2) false c2)
              (rr 32 (sg_of_type t1) (sgb si) c1))
  | add_case_lp ty =>
      Some (ptr_arith (sizeof ce ty) sgo (rr 64 (sg_of_type t2) false c2) c1)
  | add_default => None
  end.

(** The pointer-minus-integer cases of [Cop.sem_sub]. *)
Definition abs_psub (ce : composite_env) (t1 t2 : type) (sgo : bool)
    (c1 c2 : acv) : option acv :=
  match classify_sub t1 t2 with
  | sub_case_pi ty si =>
      Some (ptr_arith (- sizeof ce ty) sgo (rr 64 (sg_of_type t1) false c1)
              (rr 32 (sg_of_type t2) (sgb si) c2))
  | sub_case_pl ty =>
      Some (ptr_arith (- sizeof ce ty) sgo (rr 64 (sg_of_type t1) false c1) c2)
  | _ => None
  end.

Lemma abs_padd_wf : forall ce t1 t2 sgo c1 c2 cv,
  wfc c1 -> wfc c2 -> abs_padd ce t1 t2 sgo c1 c2 = Some cv -> wfc cv.
Proof.
  intros ce t1 t2 sgo c1 c2 cv W1 W2 H. unfold abs_padd in H.
  destruct (classify_add t1 t2); try discriminate H; injection H as <-;
    apply ptr_arith_wf; auto using rr_wf.
Qed.

Lemma abs_psub_wf : forall ce t1 t2 sgo c1 c2 cv,
  wfc c1 -> wfc c2 -> abs_psub ce t1 t2 sgo c1 c2 = Some cv -> wfc cv.
Proof.
  intros ce t1 t2 sgo c1 c2 cv W1 W2 H. unfold abs_psub in H.
  destruct (classify_sub t1 t2); try discriminate H; injection H as <-;
    apply ptr_arith_wf; auto using rr_wf.
Qed.

Lemma padd_int_sound : forall ce ty si sgo s1 s2 c1 c2 v1 v2 v,
  wfc c1 -> wfc c2 -> gcc s1 c1 v1 -> gcc s2 c2 v2 ->
  sem_add_ptr_int ce ty si v1 v2 = Some v ->
  gcc sgo (ptr_arith (sizeof ce ty) sgo (rr 64 s1 false c1) (rr 32 s2 (sgb si) c2)) v.
Proof.
  intros ce ty si sgo s1 s2 c1 c2 v1 v2 v W1 W2 G1 G2 H.
  unfold sem_add_ptr_int in H.
  destruct v1 as [| n1 | n1 | f1 | f1 | b1 o1]; try discriminate H;
    destruct v2 as [| n2 | n2 | f2 | f2 | b2 o2]; try discriminate H;
    cbn in H; try discriminate H; injection H as <-;
    pose proof (rr32 s2 (sgb si) _ _ W2 G2) as X2; rewrite gcc_vint in X2.
  - rewrite cast_int_long_rd, int64_add_mul.
    apply ptr_arith_long; auto using rr_wf. apply rr64; assumption.
  - rewrite ptrofs_of_int_rd, ptrofs_add_mul.
    apply ptr_arith_ptr; auto using rr_wf. apply rr_ptr; [assumption | lia | assumption].
Qed.

Lemma padd_long_sound : forall ce ty sgo s1 s2 c1 c2 v1 v2 v,
  wfc c1 -> wfc c2 -> gcc s1 c1 v1 -> gcc s2 c2 v2 ->
  sem_add_ptr_long ce ty v1 v2 = Some v ->
  gcc sgo (ptr_arith (sizeof ce ty) sgo (rr 64 s1 false c1) c2) v.
Proof.
  intros ce ty sgo s1 s2 c1 c2 v1 v2 v W1 W2 G1 G2 H.
  unfold sem_add_ptr_long in H.
  destruct v1 as [| n1 | n1 | f1 | f1 | b1 o1]; try discriminate H;
    destruct v2 as [| n2 | n2 | f2 | f2 | b2 o2]; try discriminate H;
    cbn in H; try discriminate H; injection H as <-;
    pose proof G2 as X2; rewrite gcc_vlong in X2.
  - rewrite <- (repr_rd64 s2 n2) at 1. rewrite int64_add_mul.
    apply ptr_arith_long; auto using rr_wf. apply rr64; assumption.
  - rewrite (ptrofs_of_int64_rd s2), ptrofs_add_mul.
    apply ptr_arith_ptr; auto using rr_wf. apply rr_ptr; [assumption | lia | assumption].
Qed.

Lemma abs_padd_sound : forall ce t1 t2 sgo c1 c2 v1 v2 v m cv,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_add ce v1 t1 v2 t2 m = Some v ->
  abs_padd ce t1 t2 sgo c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros ce t1 t2 sgo c1 c2 v1 v2 v m cv W1 W2 G1 G2 H Ha.
  unfold sem_add in H. unfold abs_padd in Ha.
  destruct (classify_add t1 t2); try discriminate Ha; injection Ha as <-.
  - eapply padd_int_sound; eauto.
  - eapply padd_long_sound; eauto.
  - eapply padd_int_sound; eauto.
  - eapply padd_long_sound; eauto.
Qed.

Lemma abs_psub_sound : forall ce t1 t2 sgo c1 c2 v1 v2 v m cv,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_sub ce v1 t1 v2 t2 m = Some v ->
  abs_psub ce t1 t2 sgo c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros ce t1 t2 sgo c1 c2 v1 v2 v m cv W1 W2 G1 G2 H Ha.
  unfold sem_sub in H. unfold abs_psub in Ha.
  destruct (classify_sub t1 t2) as [ty si | ty | ty |]; try discriminate Ha;
    injection Ha as <-;
    destruct v1 as [| n1 | n1 | f1 | f1 | b1 o1]; try discriminate H;
    destruct v2 as [| n2 | n2 | f2 | f2 | b2 o2]; try discriminate H;
    cbn in H; try discriminate H; injection H as <-.
  - pose proof (rr32 _ (sgb si) _ _ W2 G2) as X2. rewrite gcc_vint in X2.
    rewrite cast_int_long_rd, int64_sub_mul.
    apply ptr_arith_long; auto using rr_wf. apply rr64; assumption.
  - pose proof (rr32 _ (sgb si) _ _ W2 G2) as X2. rewrite gcc_vint in X2.
    rewrite ptrofs_of_int_rd, ptrofs_sub_mul.
    apply ptr_arith_ptr; auto using rr_wf. apply rr_ptr; [assumption | lia | assumption].
  - pose proof G2 as X2. rewrite gcc_vlong in X2.
    rewrite <- (repr_rd64 (sg_of_type t2) n2) at 1. rewrite int64_sub_mul.
    apply ptr_arith_long; auto using rr_wf. apply rr64; assumption.
  - pose proof G2 as X2. rewrite gcc_vlong in X2.
    rewrite (ptrofs_of_int64_rd (sg_of_type t2)), ptrofs_sub_mul.
    apply ptr_arith_ptr; auto using rr_wf. apply rr_ptr; [assumption | lia | assumption].
Qed.

(** ** Binary operations *)

Definition abs_binop (ce : composite_env) (op : binary_operation)
    (t1 t2 : type) (sgo : bool) (c1 c2 : acv) : option acv :=
  if arith_ok op t1 t2 then
    match classify_binarith t1 t2 with
    | bin_case_i sg =>
        Some (abs_arith 32 (sgb sg) sgo op
                (abs_cast t1 (Tint I32 sg noattr) c1)
                (abs_cast t2 (Tint I32 sg noattr) c2))
    | bin_case_l sg =>
        Some (abs_arith 64 (sgb sg) sgo op
                (abs_cast t1 (Tlong sg noattr) c1)
                (abs_cast t2 (Tlong sg noattr) c2))
    | bin_case_f =>
        fbin64 op (abs_cast t1 (Tfloat F64 noattr) c1)
          (abs_cast t2 (Tfloat F64 noattr) c2)
    | bin_case_s =>
        fbin32 op (abs_cast t1 (Tfloat F32 noattr) c1)
          (abs_cast t2 (Tfloat F32 noattr) c2)
    | bin_default => if is_cmp op then Some bool01 else None
    end
  else
    match op with
    | Oshl => abs_shift op t1 t2 sgo c1 c2
    | Oshr => abs_shift op t1 t2 sgo c1 c2
    | Oadd => abs_padd ce t1 t2 sgo c1 c2
    | Osub => abs_psub ce t1 t2 sgo c1 c2
    | _ => if is_cmp op then Some bool01 else None
    end.

Lemma abs_binop_wf : forall ce op t1 t2 sgo c1 c2 cv,
  wfc c1 -> wfc c2 -> abs_binop ce op t1 t2 sgo c1 c2 = Some cv -> wfc cv.
Proof.
  intros ce op t1 t2 sgo c1 c2 cv W1 W2 H. unfold abs_binop in H.
  destruct (arith_ok op t1 t2).
  - destruct (classify_binarith t1 t2);
      try (injection H as <-; apply abs_arith_wf; apply abs_cast_wf; assumption);
      try (eapply fbin64_wf; [| | exact H]; apply abs_cast_wf; assumption);
      try (eapply fbin32_wf; [| | exact H]; apply abs_cast_wf; assumption);
      destruct (is_cmp op); try discriminate H; injection H as <-; apply bool01_wf.
  - destruct op; cbn [is_cmp] in H; try discriminate H;
      try (eapply abs_shift_wf; [exact W1 | exact W2 | exact H]);
      try (eapply abs_padd_wf; [exact W1 | exact W2 | exact H]);
      try (eapply abs_psub_wf; [exact W1 | exact W2 | exact H]);
      injection H as <-; apply bool01_wf.
Qed.

Lemma abs_binop_sound : forall ce op t1 t2 sgo c1 c2 v1 v2 v m cv,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  abs_binop ce op t1 t2 sgo c1 c2 = Some cv -> gcc sgo cv v.
Proof.
  intros ce op t1 t2 sgo c1 c2 v1 v2 v m cv W1 W2 G1 G2 H Ha.
  unfold abs_binop in Ha. destruct (arith_ok op t1 t2) eqn:A.
  - destruct (classify_binarith t1 t2) as [sg | sg | | | ] eqn:C.
    + injection Ha as <-.
      destruct (binop_int_inv _ _ _ _ _ _ _ _ _ A C H) as (n1 & n2 & E1 & E2 & E).
      pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
      pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
      rewrite sg_tint in X1, X2.
      eapply arith32_ok; eauto using abs_cast_wf.
    + injection Ha as <-.
      destruct (binop_long_inv _ _ _ _ _ _ _ _ _ A C H) as (n1 & n2 & E1 & E2 & E).
      pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
      pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
      rewrite sg_tlong in X1, X2.
      eapply arith64_ok; eauto using abs_cast_wf.
    + destruct (binop_f_inv _ _ _ _ _ _ _ _ A C H) as (n1 & n2 & E1 & E2 & E).
      pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
      pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
      eapply fbin64_sound; [| | exact X1 | exact X2 | exact E | exact Ha];
        apply abs_cast_wf; assumption.
    + destruct (binop_s_inv _ _ _ _ _ _ _ _ A C H) as (n1 & n2 & E1 & E2 & E).
      pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
      pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
      eapply fbin32_sound; [| | exact X1 | exact X2 | exact E | exact Ha];
        apply abs_cast_wf; assumption.
    + destruct (is_cmp op) eqn:K; try discriminate Ha; injection Ha as <-.
      destruct (cmp_op_bool _ _ _ _ _ _ _ _ K H) as [b ->].
      apply gcc_of_bool, bool01_g.
  - destruct op; cbn [is_cmp] in Ha; unfold sem_binary_operation in H;
      try discriminate Ha;
      try (eapply abs_shl_sound; [exact W1 | exact W2 | exact G1 | exact G2 | exact H | exact Ha]);
      try (eapply abs_shr_sound; [exact W1 | exact W2 | exact G1 | exact G2 | exact H | exact Ha]);
      try (eapply abs_padd_sound; [exact W1 | exact W2 | exact G1 | exact G2 | exact H | exact Ha]);
      try (eapply abs_psub_sound; [exact W1 | exact W2 | exact G1 | exact G2 | exact H | exact Ha]);
      injection Ha as <-;
      destruct (sem_cmp_bool _ _ _ _ _ _ _ H) as [b ->];
      apply gcc_of_bool, bool01_g.
Qed.

(** ** Unary operations *)

(** Logical negation of an integer: [1] on surely zero, [0] on surely
    non-zero (also when the value is a pointer), [{0,1}] otherwise. *)
Definition notb (c : acv) : acv :=
  if in_rng (Some 0) (Some 0) c then inj 1
  else if in_rng (Some 1) None c || in_rng None (Some (-1)) c then inj 0
  else bool01.

Lemma notb_wf : forall c, wfc (notb c).
Proof.
  intros c. unfold notb.
  repeat match goal with |- wfc (if ?x then _ else _) => destruct x end;
    auto using inj_wf, bool01_wf.
Qed.

Lemma notb_z : forall sgo c z (bz : bool),
  wfc c -> gcv c (CCInt z) -> (bz = true <-> z = 0) ->
  gcc sgo (notb c) (Val.of_bool bz).
Proof.
  intros sgo c z bz W G Hz. apply gcc_of_bool. unfold notb.
  destruct (in_rng (Some 0) (Some 0) c) eqn:A.
  - assert (Hb : 0 <= 0) by lia.
    destruct (in_rng_sound (Some 0) (Some 0) c z Hb W A G) as [L U].
    cbn [IvalSpec.bound_le IvalSpec.bound_ge] in L, U.
    assert (E : bz = true) by (apply Hz; lia). rewrite E. apply inj_g.
  - destruct (in_rng (Some 1) None c || in_rng None (Some (-1)) c) eqn:B;
      [|apply bool01_g].
    assert (N : z <> 0).
    { apply orb_true_iff in B. destruct B as [B | B].
      - destruct (in_rng_sound (Some 1) None c z I W B G) as [L _].
        cbn [IvalSpec.bound_le] in L. lia.
      - destruct (in_rng_sound None (Some (-1)) c z I W B G) as [_ U].
        cbn [IvalSpec.bound_ge] in U. lia. }
    assert (E : bz = false).
    { destruct bz; [|reflexivity]. exfalso. apply N. apply Hz. reflexivity. }
    rewrite E. apply inj_g.
Qed.

Lemma notb_i : forall s sgo c n,
  wfc c -> gcc s c (Vint n) -> gcc sgo (notb c) (Val.of_bool (Int.eq n Int.zero)).
Proof.
  intros s sgo c n W G. rewrite gcc_vint in G.
  eapply notb_z; [exact W | exact G |]. split; intro H.
  - apply Int.same_if_eq in H. subst n. apply rd32_zero.
  - destruct (Int.eq n Int.zero) eqn:E; [reflexivity|].
    exfalso. exact (int_eq_false_rd s n E H).
Qed.

Lemma notb_l : forall s sgo c n,
  wfc c -> gcc s c (Vlong n) -> gcc sgo (notb c) (Val.of_bool (Int64.eq n Int64.zero)).
Proof.
  intros s sgo c n W G. rewrite gcc_vlong in G.
  eapply notb_z; [exact W | exact G |]. split; intro H.
  - apply Int64.same_if_eq in H. subst n. apply rd64_zero.
  - destruct (Int64.eq n Int64.zero) eqn:E; [reflexivity|].
    exfalso. exact (int64_eq_false_rd s n E H).
Qed.

Lemma notb_p : forall s sgo c b o,
  wfc c -> gcc s c (Vptr b o) -> gcc sgo (notb c) (Val.of_bool false).
Proof.
  intros s sgo c b o W G. apply gcc_of_bool. unfold notb.
  destruct (in_rng (Some 0) (Some 0) c) eqn:A.
  - exfalso. assert (Hb : 0 <= 0) by lia.
    exact (in_rng_not_ptr (Some 0) (Some 0) c s b o Hb W A G).
  - destruct (_ || _); [apply inj_g | apply (bool01_g false)].
Qed.

Definition abs_unop (op : unary_operation) (t1 : type) (sgo : bool) (c : acv)
    : acv :=
  let s1 := sg_of_type t1 in
  match op with
  | Onotbool =>
      match classify_bool t1 with
      | bool_case_i => notb c
      | bool_case_l => notb c
      | _ => bool01
      end
  | Onotint =>
      match classify_notint t1 with
      | notint_case_i _ =>
          fbi CvalTypes.BBXor (ik 32 sgo) (rr 32 s1 false c)
            (inj (Int.unsigned Int.mone))
      | notint_case_l _ =>
          fbi CvalTypes.BBXor (ik 64 sgo) (rr 64 s1 false c)
            (inj (Int64.unsigned Int64.mone))
      | notint_default => ctop
      end
  | Oneg =>
      match classify_neg t1 with
      | neg_case_i _ => fbi CvalTypes.BMinusA (ik 32 sgo) (inj 0) c
      | neg_case_l _ => fbi CvalTypes.BMinusA (ik 64 sgo) (inj 0) c
      | neg_case_f => of64 (fun a => fj64 (FvalApi.neg a)) c
      | neg_case_s => of32 (fun a => fj32 (FvalArith.neg 24 128 a)) c
      | neg_default => ctop
      end
  | Oabsfloat =>
      match classify_neg t1 with
      | neg_case_f => of64 (fun a => fj64 (FvalApi.abs Dbl a)) c
      | _ => ctop
      end
  end.

Lemma abs_unop_wf : forall op t1 sgo c, wfc c -> wfc (abs_unop op t1 sgo c).
Proof.
  intros op t1 sgo c W. unfold abs_unop. destruct op.
  - destruct (classify_bool t1); auto using bool01_wf, notb_wf.
  - destruct (classify_notint t1);
      auto using ctop_wf, rr_wf, inj_wf, CvalForwardBackward.forward_binop_int_wf.
  - destruct (classify_neg t1);
      auto using ctop_wf, inj_wf, CvalForwardBackward.forward_binop_int_wf.
    + apply of64_wf; [|exact W]. intros a Wa. apply fj64_wf.
      apply FvalArith.neg_wf; [lia | lia | exact Wa].
    + apply of32_wf; [|exact W]. intros a Wa. apply fj32_wf.
      apply FvalArith.neg_wf; [lia | lia | exact Wa].
  - destruct (classify_neg t1); try apply ctop_wf.
    apply of64_wf; [|exact W]. intros a Wa. apply fj64_wf.
    apply FvalArith.abs_wf;
      [apply (FvalFloat.prec_of_gt_1 Dbl) | apply (FvalFloat.prec_of_lt_emax Dbl) | exact Wa].
Qed.

Lemma sem_unop_defined : forall op v ty m v',
  sem_unary_operation op v ty m = Some v' -> v' <> Vundef.
Proof.
  intros op v ty m v' H.
  destruct op; unfold sem_unary_operation in H;
    try unfold sem_notbool in H; try unfold option_map in H;
    try unfold sem_notint in H; try unfold sem_neg in H;
    try unfold sem_absfloat in H;
    repeat match type of H with
           | context [match ?x with _ => _ end] => destruct x; try discriminate H
           end;
    inversion H; subst; try discriminate; apply of_bool_def.
Qed.

Lemma abs_unop_sound : forall op t1 sgo c v1 v m,
  wfc c -> gcc (sg_of_type t1) c v1 ->
  sem_unary_operation op v1 t1 m = Some v ->
  gcc sgo (abs_unop op t1 sgo c) v.
Proof.
  intros op t1 sgo c v1 v m W G H.
  assert (Hd : v <> Vundef) by (eapply sem_unop_defined; eauto).
  destruct op; unfold sem_unary_operation in H; unfold abs_unop.
  - unfold sem_notbool in H.
    destruct (bool_val v1 t1 m) as [b0|] eqn:B; try discriminate H.
    injection H as <-. unfold bool_val in B.
    destruct (classify_bool t1); try (apply gcc_of_bool, bool01_g).
    + destruct v1; try discriminate B.
      injection B as <-. rewrite negb_involutive. eapply notb_i; eauto.
    + destruct v1; try discriminate B.
      * injection B as <-. rewrite negb_involutive. eapply notb_l; eauto.
      * simpl in B.
        destruct (Mem.weak_valid_pointer m b (Ptrofs.unsigned i)); try discriminate B.
        injection B as <-. eapply notb_p; eauto.
  - unfold sem_notint in H.
    destruct (classify_notint t1); try (apply gcc_ctop; exact Hd);
      destruct v1; try discriminate H; injection H as <-.
    + eapply int_res;
        [apply rr_wf; exact W | apply inj_wf
        | exact (rr32 _ false _ _ W G) | apply inj_g
        | exact I | reflexivity | reflexivity].
    + eapply long_res;
        [apply rr_wf; exact W | apply inj_wf
        | exact (rr64 _ false _ _ W G) | apply inj_g
        | exact I | reflexivity | reflexivity].
  - unfold sem_neg in H.
    destruct (classify_neg t1); try (apply gcc_ctop; exact Hd);
      destruct v1; try discriminate H; injection H as <-.
    + rewrite gcc_vint in G.
      eapply int_res; [apply inj_wf | exact W | apply inj_g | exact G
                      | exact I | reflexivity | ].
      rewrite <- Int.sub_zero_r, (sub_rd (sg_of_type t1)), rd32_zero. reflexivity.
    + eapply of64_g; [| exact W | exact G | discriminate].
      intros a Wa Ga. apply fj64_g.
      apply FvalCompCertBridge.compcert_float_neg_sound; assumption.
    + eapply of32_g; [| exact W | exact G | discriminate].
      intros a Wa Ga. apply fj32_g.
      apply FvalCompCertBridge.compcert_float32_neg_sound; assumption.
    + rewrite gcc_vlong in G.
      eapply long_res; [apply inj_wf | exact W | apply inj_g | exact G
                       | exact I | reflexivity | ].
      rewrite <- Int64.sub_zero_r, (sub_rd64 (sg_of_type t1)), rd64_zero. reflexivity.
  - unfold sem_absfloat in H.
    destruct (classify_neg t1); try (apply gcc_ctop; exact Hd).
    destruct v1; try discriminate H; injection H as <-.
    eapply of64_g; [| exact W | exact G | discriminate].
    intros a Wa Ga. apply fj64_g.
    apply FvalCompCertBridge.compcert_float_abs_sound; assumption.
Qed.

(** ** Definedness of the results *)

Ltac def_small :=
  try (match goal with X : None = Some _ |- _ => discriminate X end);
  repeat match goal with
         | X : context [match ?x with _ => _ end] |- _ =>
             destruct x; try discriminate X
         end;
  match goal with X : Some _ = Some _ |- _ => inversion X end;
  try discriminate; try apply of_bool_def.

Ltac def_fin H :=
  repeat match type of H with
         | context [match ?x with _ => _ end] => destruct x; try discriminate H
         end;
  first [ eapply (binarith_P (fun r => r <> Vundef)); [ .. | exact H];
          cbv beta; intros; def_small
        | inversion H; subst; try discriminate;
          unfold Vptrofs; destruct Archi.ptr64; discriminate ].

Lemma sem_binop_defined : forall ce op v1 t1 v2 t2 m v,
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v -> v <> Vundef.
Proof.
  intros ce op v1 t1 v2 t2 m v H.
  destruct (is_cmp op) eqn:K.
  - destruct (cmp_op_bool _ _ _ _ _ _ _ _ K H) as [b ->]. apply of_bool_def.
  - destruct op; try discriminate K; unfold sem_binary_operation in H; unf_sem H;
      try unfold sem_shl in H; try unfold sem_shr in H; try unfold sem_shift in H;
      try unfold sem_add_ptr_int in H; try unfold sem_add_ptr_long in H;
      def_fin H.
Qed.

Lemma sem_cast_undef : forall t1 t2 m v',
  sem_cast Vundef t1 t2 m = Some v' -> v' = Vundef.
Proof.
  intros t1 t2 m v' H. unfold sem_cast in H.
  destruct (classify_cast t1 t2); try discriminate H;
    inversion H; reflexivity.
Qed.

Lemma binarith_undef : forall si sl sf ss v1 t1 v2 t2 m,
  v1 = Vundef \/ v2 = Vundef ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = None.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m H. unfold sem_binarith. cbv zeta.
  destruct (sem_cast v1 t1 _ m) as [x1|] eqn:E1; [|reflexivity].
  destruct (sem_cast v2 t2 _ m) as [x2|] eqn:E2; [|reflexivity].
  destruct H as [H | H]; subst.
  - apply sem_cast_undef in E1. subst.
    destruct (classify_binarith t1 t2); reflexivity.
  - apply sem_cast_undef in E2. subst.
    destruct (classify_binarith t1 t2); destruct x1; reflexivity.
Qed.

Ltac und_fin H :=
  repeat match type of H with
         | context [match ?x with _ => _ end] =>
             first [ is_var x | is_const x
                   | match x with
                     | classify_cmp _ _ => idtac
                     | classify_add _ _ => idtac
                     | classify_sub _ _ => idtac
                     | classify_shift _ _ => idtac
                     end ];
             destruct x; cbv beta iota in H; try discriminate H
         end;
  first [ discriminate H
        | rewrite binarith_undef in H; [discriminate H | auto] ].

Ltac und_unf H :=
  unfold sem_binary_operation in H; unf_sem H;
  try unfold sem_shl in H; try unfold sem_shr in H; try unfold sem_shift in H;
  try unfold sem_add_ptr_int in H; try unfold sem_add_ptr_long in H;
  try unfold cmp_ptr in H; try unfold option_map in H;
  try unfold Val.cmplu_bool in H; try unfold Val.cmpu_bool in H;
  try unfold Vptrofs in H.

Lemma sem_binop_args_def : forall ce op v1 t1 v2 t2 m v,
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  v1 <> Vundef /\ v2 <> Vundef.
Proof.
  intros ce op v1 t1 v2 t2 m v H. split; intro E; subst.
  - destruct op; und_unf H; und_fin H.
  - destruct op; und_unf H; und_fin H.
Qed.

Lemma sem_unop_arg_def : forall op v1 ty m v,
  sem_unary_operation op v1 ty m = Some v -> v1 <> Vundef.
Proof.
  intros op v1 ty m v H E. subst.
  destruct op; unfold sem_unary_operation in H;
    try unfold sem_notbool in H; try unfold option_map in H;
    try unfold bool_val in H;
    try unfold sem_notint in H; try unfold sem_neg in H;
    try unfold sem_absfloat in H;
    repeat match type of H with
           | context [match ?x with _ => _ end] =>
               first [ is_var x | is_const x
                     | match x with
                       | classify_bool _ => idtac
                       | classify_notint _ => idtac
                       | classify_neg _ => idtac
                       end ];
               destruct x; cbv beta iota in H; try discriminate H
           end;
    discriminate H.
Qed.

(** ========================================================================= *)
(** Section 5: Alarms                                                         *)
(** ========================================================================= *)

Definition al1 (k : alarm_kind) (site : Z) (s : alarm_status) : alarmset :=
  as_singleton s (alarm_key k site).

Lemma al1_wf : forall k site s, wf_alarmset (al1 k site s).
Proof. intros. apply as_singleton_wf. Qed.

Lemma al1_find : forall k site s, as_find (alarm_key k site) (al1 k site s) = s.
Proof.
  intros. unfold al1. rewrite as_singleton_find, Z.eqb_refl. reflexivity.
Qed.

(** Alarms of the parts of one evaluation are merged with [Alarmset.combine]
    (as in Frama-C's evaluation monad): an alarm absent from a closed set is
    [STTrue] and does not weaken the status of the other side, so a sure
    alarm ([STFalse]) stays sure.  On sets that are not closed the merge
    falls back to "every alarm may arise". *)
Definition al_merge (a b : alarmset) : alarmset :=
  match a, b with
  | ASJust _, ASJust _ => as_combine a b
  | _, _ => as_all
  end.

Lemma al_merge_wf : forall a b,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset (al_merge a b).
Proof.
  intros a b Wa Wb. unfold al_merge.
  destruct a, b; auto using as_combine_wf, as_all_wf.
Qed.

(** A merged alarm is [STTrue] only when it is [STTrue] on both sides. *)
Lemma al_merge_true : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  as_find k (al_merge a b) = STTrue ->
  as_find k a = STTrue /\ as_find k b = STTrue.
Proof.
  intros a b k Wa Wb H.
  destruct a as [ma | ma], b as [mb | mb]; cbn [al_merge] in H;
    try (rewrite as_all_find in H; discriminate H).
  rewrite as_combine_find in H by assumption.
  unfold as_find. cbn [as_get as_default] in *.
  assert (Na : forall p, am_find k ma = Some p -> p <> STTrue).
  { intros p E. destruct Wa as [S F]. cbn [as_get as_default] in S, F.
    apply am_find_In in E; [| exact S].
    rewrite Forall_forall in F. exact (F (k, p) E). }
  assert (Nb : forall q, am_find k mb = Some q -> q <> STTrue).
  { intros q E. destruct Wb as [S F]. cbn [as_get as_default] in S, F.
    apply am_find_In in E; [| exact S].
    rewrite Forall_forall in F. exact (F (k, q) E). }
  destruct (am_find k ma) as [p |]; destruct (am_find k mb) as [q |].
  - specialize (Na p eq_refl). specialize (Nb q eq_refl).
    destruct p, q; cbn in H; try discriminate H; congruence.
  - specialize (Na p eq_refl). congruence.
  - specialize (Nb q eq_refl). congruence.
  - split; reflexivity.
Qed.

Definition st_of_atruth (t : CvalTypes.atruth acv) : alarm_status :=
  match t with
  | CvalTypes.TTrue => STTrue
  | CvalTypes.TFalse => STFalse
  | CvalTypes.TUnknown _ => STUnknown
  end.

Definition min_s (w : Z) : Z := - 2 ^ (w - 1).
Definition max_s (w : Z) : Z := 2 ^ (w - 1) - 1.

(** The mathematical (unwrapped) result of [+ - *]. *)
Definition ovf_math (op : binary_operation) (c1 c2 : acv) : acv :=
  match op with
  | Oadd => CvalPointerArith.cv_add_untyped 1 c1 c2
  | Osub => CvalPointerArith.cv_add_untyped (-1) c1 c2
  | _ => CvalPointerArith.cv_mul c1 c2
  end.

Definition zmath (op : binary_operation) (z1 z2 : Z) : Z :=
  match op with
  | Oadd => z1 + z2
  | Osub => z1 - z2
  | _ => z1 * z2
  end.

(** [STTrue]: every integer of [c] is in [lo, hi]; [STFalse]: none is. *)
Definition bounded_status (lo hi : Z) (c : acv) : alarm_status :=
  if hi <? lo then STUnknown
  else if in_rng (Some lo) (Some hi) c then STTrue
  else if in_rng (Some (hi + 1)) None c || in_rng None (Some (lo - 1)) c then STFalse
  else STUnknown.

(** Signed division overflows only for [min / -1]. *)
Definition div_ovf_status (w : Z) (c1 c2 : acv) : alarm_status :=
  if in_rng (Some (min_s w + 1)) None c1
     || in_rng (Some 0) None c2 || in_rng None (Some (-2)) c2
  then STTrue else STUnknown.

Definition ovf_status (w : Z) (op : binary_operation) (c1 c2 : acv) : alarm_status :=
  bounded_status (min_s w) (max_s w) (ovf_math op c1 c2).

Definition nz_status (c2 : acv) : alarm_status :=
  st_of_atruth (CvalForwardBackward.assume_non_zero engine_sc c2).

Definition arith_alarms (w : Z) (sg : signedness) (site : Z)
    (op : binary_operation) (c1 c2 : acv) : alarmset :=
  match op with
  | Oadd | Osub | Omul =>
      match sg with
      | Signed => al1 AKSignedOverflow site (ovf_status w op c1 c2)
      | Unsigned => as_none
      end
  | Odiv | Omod =>
      al_merge (al1 AKDivisionByZero site (nz_status c2))
        (match sg with
         | Signed => al1 AKSignedOverflow site (div_ovf_status w c1 c2)
         | Unsigned => as_none
         end)
  | _ => as_none
  end.

(** Unary minus at a signed type overflows on the minimum: [0 - c]. *)
Definition unop_alarms (site : Z) (op : unary_operation) (t1 : type) (c : acv)
    : alarmset :=
  match op with
  | Oneg =>
      match classify_neg t1 with
      | neg_case_i Signed => al1 AKSignedOverflow site (ovf_status 32 Osub (inj 0) c)
      | neg_case_l Signed => al1 AKSignedOverflow site (ovf_status 64 Osub (inj 0) c)
      | _ => as_none
      end
  | _ => as_none
  end.

Lemma unop_alarms_wf : forall site op t1 c, wf_alarmset (unop_alarms site op t1 c).
Proof.
  intros. unfold unop_alarms. destruct op; auto using as_none_wf.
  destruct (classify_neg t1) as [s | | | s |]; try destruct s;
    auto using al1_wf, as_none_wf.
Qed.

Definition shift_status (hi : Z) (c2 : acv) : alarm_status :=
  bounded_status 0 hi c2.

Definition shift_alarms (site : Z) (t1 t2 : type) (c2 : acv) : alarmset :=
  let s2 := sg_of_type t2 in
  match classify_shift t1 t2 with
  | shift_case_ii _ => al1 AKShift site (shift_status 31 (rr 32 s2 false c2))
  | shift_case_ll _ => al1 AKShift site (shift_status 63 (rr 64 s2 false c2))
  | shift_case_il _ => al1 AKShift site (shift_status 31 (rr 64 s2 false c2))
  | shift_case_li _ => al1 AKShift site (shift_status 63 (rr 32 s2 false c2))
  | shift_default => as_none
  end.

(** Left shift of a negative value at a signed type is undefined in C
    (Clight computes the wrapped result): [STTrue] when the left operand
    is surely non-negative, [STFalse] when it is surely negative. *)
Definition nonneg_status (c : acv) : alarm_status :=
  if in_rng (Some 0) None c then STTrue
  else if in_rng None (Some (-1)) c then STFalse
  else STUnknown.

Lemma nonneg_status_true : forall c z,
  wfc c -> nonneg_status c = STTrue -> gcv c (CCInt z) -> 0 <= z.
Proof.
  intros c z W H G. unfold nonneg_status in H.
  destruct (in_rng (Some 0) None c) eqn:A.
  - destruct (in_rng_sound (Some 0) None c z I W A G) as [L _].
    cbn [IvalSpec.bound_le] in L. exact L.
  - destruct (in_rng None (Some (-1)) c); discriminate H.
Qed.

Definition shl_neg_alarms (site : Z) (t1 t2 : type) (c1 : acv) : alarmset :=
  let s1 := sg_of_type t1 in
  match classify_shift t1 t2 with
  | shift_case_ii Signed => al1 AKShift site (nonneg_status (rr 32 s1 true c1))
  | shift_case_il Signed => al1 AKShift site (nonneg_status (rr 32 s1 true c1))
  | shift_case_ll Signed => al1 AKShift site (nonneg_status (rr 64 s1 true c1))
  | shift_case_li Signed => al1 AKShift site (nonneg_status (rr 64 s1 true c1))
  | _ => as_none
  end.

Lemma shl_neg_alarms_wf : forall site t1 t2 c1,
  wf_alarmset (shl_neg_alarms site t1 t2 c1).
Proof.
  intros. unfold shl_neg_alarms.
  destruct (classify_shift t1 t2) as [s | s | s | s |]; try destruct s;
    auto using al1_wf, as_none_wf.
Qed.

(** A float result is surely finite (neither NaN nor an infinity) when its
    interval has no NaN flag and no infinite bound.  Clight computes with
    NaN and infinities, so this status never reduces the value. *)
Definition fin64 (a : fv64) : bool :=
  negb (FvalSpec.contains_nan 53 1024 a
        || FvalSpec.contains_pos_infinity 53 1024 a
        || FvalSpec.contains_neg_infinity 53 1024 a).

Definition fin32 (a : fv32) : bool :=
  negb (FvalSpec.contains_nan 24 128 a
        || FvalSpec.contains_pos_infinity 24 128 a
        || FvalSpec.contains_neg_infinity 24 128 a).

Definition fin_status (r : option acv) : alarm_status :=
  match r with
  | Some c =>
      match fx64 c with
      | Some a => if fin64 a then STTrue else STUnknown
      | None =>
          match fx32 c with
          | Some a => if fin32 a then STTrue else STUnknown
          | None => STUnknown
          end
      end
  | None => STUnknown
  end.

Lemma fin64_sound : forall (a : fv64) x,
  FvalSpec.wf a -> g64 a x -> fin64 a = true ->
  FvalFloat.flt_is_nan 53 1024 (Binary.B2BSN 53 1024 x) = false /\
  Binary.B2BSN 53 1024 x <> FvalFloat.flt_pos_inf 53 1024 /\
  Binary.B2BSN 53 1024 x <> FvalFloat.flt_neg_inf 53 1024.
Proof.
  intros a x W G F. unfold fin64 in F. apply negb_true_iff in F.
  apply orb_false_iff in F. destruct F as [F N]. apply orb_false_iff in F.
  destruct F as [Nn P]. split; [|split].
  - destruct (FvalFloat.flt_is_nan 53 1024 (Binary.B2BSN 53 1024 x)) eqn:E; [|reflexivity].
    unfold FvalCompCertBridge.gamma_cc64 in G. destruct a as [| lo hi hn].
    + discriminate Nn.
    + cbn in G, Nn. change (FvalFloat.prec_of Dbl) with 53 in G.
      change (FvalFloat.emax_of Dbl) with 1024 in G. rewrite E in G. congruence.
  - intro E. unfold FvalCompCertBridge.gamma_cc64 in G.
    change (FvalFloat.prec_of Dbl) with 53 in G.
    change (FvalFloat.emax_of Dbl) with 1024 in G. rewrite E in G.
    apply (FvalSpec.contains_pos_infinity_sound 53 1024 a (proj1 p64) (proj2 p64) W) in G.
    congruence.
  - intro E. unfold FvalCompCertBridge.gamma_cc64 in G.
    change (FvalFloat.prec_of Dbl) with 53 in G.
    change (FvalFloat.emax_of Dbl) with 1024 in G. rewrite E in G.
    apply (FvalSpec.contains_neg_infinity_sound 53 1024 a (proj1 p64) (proj2 p64) W) in G.
    congruence.
Qed.

Lemma fin_status_true : forall sg c x,
  wfc c -> gcc sg c (Vfloat x) -> fin_status (Some c) = STTrue ->
  FvalFloat.flt_is_nan 53 1024 (Binary.B2BSN 53 1024 x) = false /\
  Binary.B2BSN 53 1024 x <> FvalFloat.flt_pos_inf 53 1024 /\
  Binary.B2BSN 53 1024 x <> FvalFloat.flt_neg_inf 53 1024.
Proof.
  intros sg c x W G H. unfold fin_status in H.
  destruct (fx64 c) as [a|] eqn:E.
  - destruct (fin64 a) eqn:F; [|discriminate H].
    eapply fin64_sound; [eapply fx64_wf; eauto | eapply fx64_g; eauto | exact F].
  - destruct (fx32 c) as [a|] eqn:E2; [|discriminate H].
    exfalso. destruct c as [bs o | [| [b iv] [| p r]]]; try discriminate E2;
      destruct iv; try discriminate E2.
    simpl in E2. destruct (Z.eqb_spec b CvalTypes.base_null) as [-> |]; [|discriminate E2].
    exact G.
Qed.

Definition binop_alarms (site : Z) (op : binary_operation) (t1 t2 : type)
    (c1 c2 : acv) : alarmset :=
  if arith_ok op t1 t2 then
    match classify_binarith t1 t2 with
    | bin_case_i sg =>
        arith_alarms 32 sg site op
          (abs_cast t1 (Tint I32 sg noattr) c1) (abs_cast t2 (Tint I32 sg noattr) c2)
    | bin_case_l sg =>
        arith_alarms 64 sg site op
          (abs_cast t1 (Tlong sg noattr) c1) (abs_cast t2 (Tlong sg noattr) c2)
    | bin_case_f =>
        if is_cmp op then as_none
        else al1 AKIsNanOrInfinite site
               (fin_status (fbin64 op (abs_cast t1 (Tfloat F64 noattr) c1)
                              (abs_cast t2 (Tfloat F64 noattr) c2)))
    | bin_case_s =>
        if is_cmp op then as_none
        else al1 AKIsNanOrInfinite site
               (fin_status (fbin32 op (abs_cast t1 (Tfloat F32 noattr) c1)
                              (abs_cast t2 (Tfloat F32 noattr) c2)))
    | bin_default => as_none
    end
  else
    match op with
    | Oshl => al_merge (shift_alarms site t1 t2 c2) (shl_neg_alarms site t1 t2 c1)
    | Oshr => shift_alarms site t1 t2 c2
    | Oadd => as_none
    | Osub => as_none
    | _ => al1 AKPointerComparison site STUnknown
    end.

Lemma arith_alarms_wf : forall w sg site op c1 c2,
  wf_alarmset (arith_alarms w sg site op c1 c2).
Proof.
  intros. unfold arith_alarms.
  destruct op; destruct sg; auto using al1_wf, as_none_wf, al_merge_wf.
Qed.

Lemma shift_alarms_wf : forall site t1 t2 c2, wf_alarmset (shift_alarms site t1 t2 c2).
Proof.
  intros. unfold shift_alarms.
  destruct (classify_shift t1 t2); auto using al1_wf, as_none_wf.
Qed.

Lemma binop_alarms_wf : forall site op t1 t2 c1 c2,
  wf_alarmset (binop_alarms site op t1 t2 c1 c2).
Proof.
  intros. unfold binop_alarms. destruct (arith_ok op t1 t2).
  - destruct (classify_binarith t1 t2); try destruct (is_cmp op);
      auto using al1_wf, as_none_wf, arith_alarms_wf.
  - destruct op;
      auto using al1_wf, as_none_wf, shift_alarms_wf, al_merge_wf, shl_neg_alarms_wf.
Qed.

Definition cast_alarms (site : Z) (t1 t2 : type) : alarmset :=
  match classify_cast t1 t2 with
  | cast_case_f2i _ _ => al1 AKFloatToInt site STUnknown
  | cast_case_s2i _ _ => al1 AKFloatToInt site STUnknown
  | cast_case_f2l _ => al1 AKFloatToInt site STUnknown
  | cast_case_s2l _ => al1 AKFloatToInt site STUnknown
  | _ => as_none
  end.

Lemma cast_alarms_wf : forall site t1 t2, wf_alarmset (cast_alarms site t1 t2).
Proof.
  intros. unfold cast_alarms.
  destruct (classify_cast t1 t2); auto using al1_wf, as_none_wf.
Qed.

(** ========================================================================= *)
(** Section 6: Results, temporaries, locations and memory reads               *)
(** ========================================================================= *)

(** An evaluation result: abstract value, definedness flag (the value is
    surely not [Vundef]) and alarms. *)
Definition res : Type := (acv * bool * alarmset)%type.

Definition rsound (sg : bool) (c : acv) (d : bool) (v : val) : Prop :=
  wfc c /\ (if d then gcc sg c v else v = Vundef \/ gcc sg c v).

Definition res_ok (sg : bool) (r : res) (v : val) : Prop :=
  rsound sg (fst (fst r)) (snd (fst r)) v /\ wf_alarmset (snd r).

Lemma rsound_weak : forall sg c d v, rsound sg c d v -> v = Vundef \/ gcc sg c v.
Proof. intros sg c d v [_ H]. destruct d; auto. Qed.

Lemma rsound_strong : forall sg c d v,
  rsound sg c d v -> v <> Vundef -> gcc sg c v.
Proof. intros sg c d v [_ H] Hv. destruct d; auto. destruct H; congruence. Qed.

Lemma rsound_top : forall sg v, rsound sg ctop false v.
Proof.
  intros sg v. split; [apply ctop_wf|]. destruct (Val.eq v Vundef); [left; assumption|].
  right. apply gcc_ctop. assumption.
Qed.

Lemma res_ok_def : forall sg c al v,
  wfc c -> gcc sg c v -> wf_alarmset al -> res_ok sg (c, true, al) v.
Proof. intros. split; [split|]; assumption. Qed.

Lemma res_ok_top : forall sg al v,
  v <> Vundef -> wf_alarmset al -> res_ok sg (ctop, true, al) v.
Proof. intros. apply res_ok_def; auto using ctop_wf, gcc_ctop. Qed.

Definition find_temp (tm : temp_map) (id : ident) (sgo : bool) : acv * bool :=
  match am_find (Z.pos id) tm with
  | Some tv =>
      ((if Bool.eqb (tv_signed tv) sgo || small_pos (tv_val tv)
        then tv_val tv else ctop), true)
  | None => (ctop, false)
  end.

Lemma find_temp_ok : forall tm le id sgo v,
  wf_temps tm -> gamma_temps tm le -> le ! id = Some v ->
  res_ok sgo (fst (find_temp tm id sgo), snd (find_temp tm id sgo), as_none) v.
Proof.
  intros tm le id sgo v [S F] Gt Hv. unfold find_temp.
  destruct (am_find (Z.pos id) tm) as [tv|] eqn:E; cbn [fst snd].
  - pose proof (Gt id tv v E Hv) as G. unfold gamma_tval in G.
    apply am_find_In in E; [|exact S].
    rewrite Forall_forall in F. apply F in E. cbn [fst snd] in E. destruct E as [_ W].
    unfold wf_tval in W.
    destruct (Bool.eqb (tv_signed tv) sgo) eqn:B; cbn [orb].
    + apply eqb_prop in B. subst. apply res_ok_def; auto using as_none_wf.
    + destruct (small_pos (tv_val tv)) eqn:P.
      * apply res_ok_def; [exact W | | apply as_none_wf].
        eapply small_pos_reread; eauto.
      * apply res_ok_top; [eapply gcc_def; eauto | apply as_none_wf].
  - split; [apply rsound_top | apply as_none_wf].
Qed.

(** Address of a named C variable. *)
Definition lv_var (ax : actx) (id : ident) : acv :=
  match am_find (Z.pos id) (ax_vars ax) with
  | Some b =>
      if 0 <? b then CvalSpec.cv_inject_ptr b (CvalTypes.ISet [0]) else ctop
  | None => ctop
  end.

Lemma lv_var_ok : forall ge ax e id l,
  ctx_ok ge ax e ->
  ((exists ty, e ! id = Some (l, ty)) \/
   (e ! id = None /\ Genv.find_symbol ge id = Some l)) ->
  wfc (lv_var ax id) /\ gcv (lv_var ax id) (CvalTypes.CCPtr (Z.pos l) 0).
Proof.
  intros ge ax e id l [_ Hc] H. unfold lv_var.
  assert (T : wfc ctop /\ gcv ctop (CvalTypes.CCPtr (Z.pos l) 0)).
  { split; [apply ctop_wf|].
    apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos l) 0)). reflexivity. }
  destruct (am_find (Z.pos id) (ax_vars ax)) as [b|] eqn:E; [|exact T].
  destruct (0 <? b) eqn:P; [|exact T].
  pose proof (Hc id b l E H). subst b. split.
  - apply CvalSpec.cv_inject_ptr_wf. split; [exact I | exact sc_ge1].
  - apply CvalSpec.cv_inject_ptr_sound; [reflexivity|]. simpl. left. reflexivity.
Qed.

(** Pointer values as memory locations. *)
Definition addr_fold (mp : list (Z * CvalTypes.ival)) : addr_bits :=
  fold_right
    (fun kv acc =>
       let t := CvalSpec.ival_to_itv_over (snd kv) in
       LocationsSpec.ab_add (fst kv)
         (IRange (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t))
         acc)
    LocationsSpec.ab_bottom mp.

Definition addr_of_cval (p : acv) : addr_bits :=
  match p with
  | CvalTypes.CVTop _ _ => LocationsSpec.ab_top
  | CvalTypes.CVMap mp => addr_fold mp
  end.

Lemma addr_fold_wf : forall mp,
  Forall (CvalTypes.wf_cval_entry engine_sc) mp -> wf_addr (addr_fold mp).
Proof.
  induction 1 as [| kv mp Hkv _ IH]; cbn [addr_fold fold_right].
  - apply LocationsSpec.ab_bottom_wf.
  - destruct Hkv as (Hk & Hw & _).
    apply LocationsSpec.ab_add_wf; [exact Hk | | exact IH].
    apply CvalOffsetmapBridge.itv_wf_to_ival_in.
    eapply CvalSpec.ival_to_itv_over_wf. exact Hw.
Qed.

Lemma addr_fold_sound : forall mp b iv o,
  Forall (CvalTypes.wf_cval_entry engine_sc) mp ->
  In (b, iv) mp -> CvalTypes.gamma_ival iv (CvalTypes.CSInt o) ->
  gamma_addr (addr_fold mp) b o.
Proof.
  induction 1 as [| kv mp Hkv Hmp IH]; intros Hin Hg; [contradiction|].
  cbn [addr_fold fold_right]. fold (addr_fold mp).
  destruct Hin as [E | Hin].
  - subst kv. destruct Hkv as (Hk & Hw & _). cbn [fst snd] in *.
    apply LocationsSpec.ab_add_new; [exact Hk | apply addr_fold_wf; exact Hmp |].
    apply CvalOffsetmapBridge.itv_gamma_to_ival_in.
    eapply CvalSpec.ival_to_itv_over_sound; eauto.
  - apply LocationsSpec.ab_add_keep; [apply addr_fold_wf; exact Hmp | auto].
Qed.

Lemma addr_of_cval_wf : forall p, wfc p -> wf_addr (addr_of_cval p).
Proof.
  intros p W. destruct p as [bs o | mp]; cbn [addr_of_cval].
  - apply LocationsSpec.ab_top_wf.
  - destruct W as [_ F]. apply addr_fold_wf. exact F.
Qed.

Lemma addr_of_cval_sound : forall p b o,
  wfc p -> gcv p (CvalTypes.CCPtr b o) -> gamma_addr (addr_of_cval p) b o.
Proof.
  intros p b o W G. destruct p as [bs org | mp]; cbn [addr_of_cval].
  - destruct G as [Hb _]. apply (LocationsSpec.loc_top_full b o). lia.
  - destruct W as [_ F]. destruct G as [Hb G].
    destruct (CvalTypes.map_lookup b mp) as [iv|] eqn:E; [|contradiction].
    eapply addr_fold_sound; eauto. apply map_lookup_in. exact E.
Qed.

Definition loc_of_ptr (p : acv) (bits : Z) : location :=
  {| loc_addr := LocationsSpec.ab_of_bytes (addr_of_cval p);
     loc_size := SValue bits |}.

Lemma loc_of_ptr_wf : forall p bits, wfc p -> 0 <= bits -> wf_loc (loc_of_ptr p bits).
Proof.
  intros p bits W Hb. split; cbn [loc_of_ptr loc_addr loc_size].
  - apply LocationsSpec.ab_of_bytes_wf. apply addr_of_cval_wf. exact W.
  - exact Hb.
Qed.

Lemma loc_of_ptr_sound : forall p bits b o,
  wfc p -> gcv p (CvalTypes.CCPtr b o) -> gamma_loc (loc_of_ptr p bits) b (8 * o).
Proof.
  intros p bits b o W G. unfold gamma_loc. cbn [loc_of_ptr loc_addr].
  apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ (addr_of_cval_wf _ W))).
  apply addr_of_cval_sound; assumption.
Qed.

(** Memory reads.  Integer chunks of 8, 16 and 32 bits are read precisely:
    [chunk_info] gives the size in bits and the extension applied by the
    CompCert load. *)
Definition chunk_info (chunk : memory_chunk) : option (Z * intsize * signedness) :=
  match chunk with
  | Mint8signed => Some (8, I8, Signed)
  | Mint8unsigned => Some (8, I8, Unsigned)
  | Mint16signed => Some (16, I16, Signed)
  | Mint16unsigned => Some (16, I16, Unsigned)
  | Mint32 => Some (32, I32, Signed)
  | _ => None
  end.

Definition read_vou (ax : actx) (mem : model) (p : acv) (bits : Z) : v_or_uninit :=
  LmapModel.m_find_indeterminate (ax_menv ax)
    OffsetmapCompCertBridge.cc_le false mem (loc_of_ptr p bits).

Definition read_int (ax : actx) (mem : model) (sgo : bool) (p : acv)
    (bits : Z) (sz : intsize) (si : signedness) : acv :=
  match mem with
  | MTop => ctop
  | _ =>
      cast_int_abs sz si true sgo
        (c2i 32 true (CvalOffsetmapBridge.cval_of_vou (read_vou ax mem p bits)))
  end.

(** The value read is surely initialized and holds no pointer fragment. *)
Definition read_def (ax : actx) (mem : model) (p : acv) (bits : Z) : bool :=
  match mem with
  | MTop => false
  | _ =>
      v_init (vou_flags (read_vou ax mem p bits))
      && negb (v_esc (vou_flags (read_vou ax mem p bits)))
  end.

Definition read_status (ax : actx) (p : acv) (bits : Z) : alarm_status :=
  if LocationsSpec.loc_is_valid (ax_menv ax) AKRead (loc_of_ptr p bits)
  then STTrue else STUnknown.

(** 64-bit reads ([long long] and, with 64-bit pointers, pointer-typed
    cells).  The CompCert load of a [Mint64] chunk may rebuild a pointer
    from fragments, so the abstract integer is used only when the abstract
    content is surely initialized and holds no pointer fragment; the
    definedness flag is that same condition. *)
Definition read_long (ax : actx) (mem : model) (sgo : bool) (p : acv) : acv :=
  if read_def ax mem p 64
  then c2i 64 sgo (CvalOffsetmapBridge.cval_of_vou (read_vou ax mem p 64))
  else ctop.

(** Reads that are not 8/16/32-bit integers: [Mint64] is precise, [Mbool]
    has the value of an unsigned byte (its definedness is not tracked: a
    byte other than 0 and 1 loads as [Vundef]), the others (floats: the
    memory model stores no floating-point content) are top. *)
Definition read_other (ax : actx) (mem : model) (sgo : bool) (p : acv)
    (chunk : memory_chunk) : acv * bool :=
  match chunk with
  | Mint64 => (read_long ax mem sgo p, read_def ax mem p 64)
  | Mbool => (read_int ax mem sgo p 8 I8 Unsigned, false)
  | _ => (ctop, false)
  end.

Definition ev_read (ax : actx) (site : Z) (mem : model) (ty : type) (p : acv)
    (al : alarmset) : res :=
  match access_mode ty with
  | By_value chunk =>
      match chunk_info chunk with
      | Some (bits, sz, si) =>
          (read_int ax mem (sg_of_type ty) p bits sz si,
           read_def ax mem p bits,
           al_merge al (al1 AKMemoryAccess site (read_status ax p bits)))
      | None =>
          (fst (read_other ax mem (sg_of_type ty) p chunk),
           snd (read_other ax mem (sg_of_type ty) p chunk),
           al_merge al
             (al1 AKMemoryAccess site (read_status ax p (8 * size_chunk chunk))))
      end
  | By_reference => (p, true, al)
  | By_copy => (p, true, al)
  | By_nothing => (ctop, false, al)
  end.

Lemma read_vou_wf : forall ax mem p bits,
  wf_model (ax_menv ax) mem ->
  wfc (c2i 32 true (CvalOffsetmapBridge.cval_of_vou (read_vou ax mem p bits))).
Proof.
  intros ax mem p bits W. apply c2i_wf.
  apply CvalOffsetmapBridge.cval_of_vou_wf; [exact sc_ge1|].
  apply LmapModel.m_find_indeterminate_wf. exact W.
Qed.

Lemma read_int_wf : forall ax mem sgo p bits sz si,
  wf_model (ax_menv ax) mem -> wfc (read_int ax mem sgo p bits sz si).
Proof.
  intros ax mem sgo p bits sz si W. unfold read_int.
  destruct mem; try apply ctop_wf; (apply cast_int_abs_wf; apply read_vou_wf; exact W).
Qed.

Lemma load_int_cases : forall chunk m b o v x,
  chunk_info chunk = Some x ->
  Mem.load chunk m b o = Some v -> v = Vundef \/ exists i, v = Vint i.
Proof.
  intros chunk m b o v x CI H. apply Mem.load_type in H.
  destruct chunk; try discriminate CI;
    destruct v; simpl in H; eauto; try contradiction;
    try (unfold Archi.ptr64 in H; discriminate H); discriminate H.
Qed.

Lemma load_live : forall chunk m blk o v cs,
  live_all m cs -> Mem.load chunk m blk o = Some v -> cs_live cs (Z.pos blk) = true.
Proof.
  intros chunk m blk o v cs L H. apply L; [reflexivity|].
  apply Mem.load_valid_access in H.
  eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [exact H | constructor].
Qed.

(** [chunk_info] extended with [Mbool] (an unsigned byte), for the value
    part of the reads. *)
Definition chunk_rd (chunk : memory_chunk) : option (Z * intsize * signedness) :=
  match chunk with
  | Mbool => Some (8, I8, Unsigned)
  | _ => chunk_info chunk
  end.

Lemma chunk_info_rd : forall chunk x, chunk_info chunk = Some x -> chunk_rd chunk = Some x.
Proof. intros chunk x H. destruct chunk; try discriminate H; exact H. Qed.

Lemma read_core : forall ax mem p sgo m blk ofs i cs chunk bits sz si,
  chunk_rd chunk = Some (bits, sz, si) ->
  wf_actx ax -> wf_model (ax_menv ax) mem -> wfc p ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) (Ptrofs.unsigned ofs)) ->
  ModelCompCertBridge.match_cstate m cs ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  live_all m cs ->
  gamma_model (ax_menv ax) OffsetmapCompCertBridge.cc_le mem cs ->
  Mem.load chunk m blk (Ptrofs.unsigned ofs) = Some (Vint i) ->
  gcc sgo
    (cast_int_abs sz si true sgo
       (c2i 32 true (CvalOffsetmapBridge.cval_of_vou (read_vou ax mem p bits))))
    (Vint i).
Proof.
  intros ax mem p sgo m blk ofs i cs chunk bits sz si CI [We _] Wm Wp Gp Mc Me Lv Gm Hl.
  assert (LIVE : cs_live cs (Z.pos blk) = true) by (eapply load_live; eauto).
  assert (GL : forall b, gamma_loc (loc_of_ptr p b) (Z.pos blk) (8 * Ptrofs.unsigned ofs))
    by (intros b; apply loc_of_ptr_sound; assumption).
  assert (WL : forall b, 0 <= b -> wf_loc (loc_of_ptr p b))
    by (intros b Hb; apply loc_of_ptr_wf; assumption).
  assert (K : exists n, gamma_vou_val (read_vou ax mem p bits) (CV_int n) /\
                        cast_int_int sz si (Int.repr n) = i).
  { unfold read_vou.
    destruct chunk; try discriminate CI; injection CI as <- <- <-.
    - destruct (ModelCompCertBridge.compcert_load_bool_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 8) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 8 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 8) eq_refl Hl) as [_ [(n & Gn & En) _]].
      exists n. split; [exact Gn | exact En].
    - destruct (ModelCompCertBridge.compcert_load_int8signed_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 8) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 8 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 8) eq_refl Hl) as [(n & Gn & En) _].
      exists n. split; [exact Gn | exact En].
    - destruct (ModelCompCertBridge.compcert_load_int8unsigned_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 8) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 8 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 8) eq_refl Hl) as [(n & Gn & En) _].
      exists n. split; [exact Gn | exact En].
    - destruct (ModelCompCertBridge.compcert_load_int16signed_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 16) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 16 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 16) eq_refl Hl) as [(n & Gn & En) _].
      exists n. split; [exact Gn | exact En].
    - destruct (ModelCompCertBridge.compcert_load_int16unsigned_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 16) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 16 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 16) eq_refl Hl) as [(n & Gn & En) _].
      exists n. split; [exact Gn | exact En].
    - destruct (ModelCompCertBridge.compcert_load_int32_m_find_sound false
                  (ax_menv ax) mem (loc_of_ptr p 32) cs m (Z.pos blk)
                  (Ptrofs.unsigned ofs) i We Wm (WL 32 ltac:(lia)) Gm Mc Me
                  eq_refl LIVE (GL 32) eq_refl Hl) as [(n & Gn & En) _].
      exists n. split; [exact Gn | exact En]. }
  destruct K as (n & Gn & <-).
  apply cast_int_abs_sound; [apply read_vou_wf; exact Wm |].
  apply gcc_repr32. apply c2i_g.
  - apply CvalOffsetmapBridge.cval_of_vou_wf; [exact sc_ge1|].
    apply LmapModel.m_find_indeterminate_wf. exact Wm.
  - lia.
  - apply CvalOffsetmapBridge.cval_of_vou_sound_int. exact Gn.
Qed.

(** Definedness: a load that returns [Vundef] met an undefined byte or a
    pointer fragment, and the flags of the abstract value record it. *)
Lemma proj_bytes_none_in : forall vl,
  proj_bytes vl = None ->
  exists mv, In mv vl /\
    (mv = Undef \/ exists fv q idx, mv = Fragment fv q idx).
Proof.
  induction vl as [| a vl IH]; cbn [proj_bytes]; intros H; [discriminate H|].
  destruct a as [| b | fv q idx].
  - exists Undef. split; [left; reflexivity | left; reflexivity].
  - destruct (proj_bytes vl); [discriminate H|].
    destruct (IH eq_refl) as (mv & Hin & Hmv). exists mv. split; [right; exact Hin | exact Hmv].
  - exists (Fragment fv q idx). split; [left; reflexivity | right; eauto].
Qed.

Lemma getN_in : forall n p c mv,
  In mv (Mem.getN n p c) ->
  exists j, 0 <= j < Z.of_nat n /\ ZMap.get (p + j) c = mv.
Proof.
  induction n as [| n IH]; cbn [Mem.getN]; intros p c mv H; [contradiction|].
  destruct H as [<- | H].
  - exists 0. split; [lia | f_equal; lia].
  - apply IH in H. destruct H as (j & Hj & E). exists (j + 1). split; [lia|].
    rewrite <- E. f_equal. lia.
Qed.

Lemma decode_undef : forall chunk vl x,
  chunk_info chunk = Some x -> decode_val chunk vl = Vundef -> proj_bytes vl = None.
Proof.
  intros chunk vl x CI H. unfold decode_val in H.
  destruct (proj_bytes vl); [|reflexivity].
  destruct chunk; try discriminate CI; discriminate H.
Qed.

(** Bytes that do not all project to plain bytes contain an undefined byte
    or a pointer fragment, and the flags of the abstract content read at
    that location record it. *)
Lemma noproj_flags : forall ax mem p m blk o cs chunk vl,
  wf_actx ax -> wf_model (ax_menv ax) mem -> wfc p ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  ModelCompCertBridge.match_cstate m cs ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  live_all m cs ->
  gamma_model (ax_menv ax) OffsetmapCompCertBridge.cc_le mem cs ->
  cs_live cs (Z.pos blk) = true ->
  Mem.loadbytes m blk o (size_chunk chunk) = Some vl ->
  proj_bytes vl = None ->
  v_init (vou_flags (read_vou ax mem p (8 * size_chunk chunk))) = false \/
  v_esc (vou_flags (read_vou ax mem p (8 * size_chunk chunk))) = true.
Proof.
  intros ax mem p m blk o cs chunk vl [We _] Wm Wp Gp Mc Me Lv Gm LIVE Hlb Hd.
  assert (GL : forall b, gamma_loc (loc_of_ptr p b) (Z.pos blk) (8 * o))
    by (intros b; apply loc_of_ptr_sound; assumption).
  assert (WL : forall b, 0 <= b -> wf_loc (loc_of_ptr p b))
    by (intros b Hb; apply loc_of_ptr_wf; assumption).
  destruct (proj_bytes_none_in vl Hd) as (mv & Hin & Hmv).
  assert (J : exists j, 0 <= j < Z.of_nat (Z.to_nat (size_chunk chunk)) /\
                        ZMap.get (o + j) (PMap.get blk (Mem.mem_contents m)) = mv).
  { destruct (ModelCompCertBridge.loadbytes_contents _ _ _ _ _ Hlb) as [_ Hvl].
    rewrite Hvl in Hin. apply getN_in. exact Hin. }
  destruct J as (j & Hj & Hget). unfold read_vou.
  set (n := Z.to_nat (size_chunk chunk)) in *.
  assert (N : (0 < n)%nat) by (subst n; destruct chunk; cbn; lia).
  assert (E : Z.of_nat n = size_chunk chunk) by (subst n; destruct chunk; reflexivity).
  rewrite <- E in Hlb |- *.
  destruct Hmv as [-> | (fv & q & idx & ->)].
  - left.
    exact (proj2 (ModelCompCertBridge.compcert_loadbytes_undef_flag_sound
                    OffsetmapCompCertBridge.cc_le false (ax_menv ax) mem
                    (loc_of_ptr p (8 * Z.of_nat n))
                    cs m (Z.pos blk) o n vl j
                    N We Wm (WL (8 * Z.of_nat n) ltac:(lia)) Gm Mc Me eq_refl LIVE
                    (GL _) eq_refl Hlb Hj Hget)).
  - right.
    exact (proj2 (ModelCompCertBridge.compcert_loadbytes_fragment_flag_sound
                    OffsetmapCompCertBridge.cc_le false (ax_menv ax) mem
                    (loc_of_ptr p (8 * Z.of_nat n))
                    cs m (Z.pos blk) o n vl j fv q idx
                    N We Wm (WL (8 * Z.of_nat n) ltac:(lia)) Gm Mc Me eq_refl LIVE
                    (GL _) eq_refl Hlb Hj Hget)).
Qed.

Lemma load_undef_flags : forall ax mem p m blk o cs chunk bits sz si,
  chunk_info chunk = Some (bits, sz, si) ->
  wf_actx ax -> wf_model (ax_menv ax) mem -> wfc p ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  ModelCompCertBridge.match_cstate m cs ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  live_all m cs ->
  gamma_model (ax_menv ax) OffsetmapCompCertBridge.cc_le mem cs ->
  Mem.load chunk m blk o = Some Vundef ->
  v_init (vou_flags (read_vou ax mem p bits)) = false \/
  v_esc (vou_flags (read_vou ax mem p bits)) = true.
Proof.
  intros ax mem p m blk o cs chunk bits sz si CI Wax Wm Wp Gp Mc Me Lv Gm Hl.
  assert (LIVE : cs_live cs (Z.pos blk) = true) by (eapply load_live; eauto).
  destruct (Mem.load_loadbytes _ _ _ _ _ Hl) as (vl & Hlb & Hd).
  symmetry in Hd. apply (decode_undef _ _ _ CI) in Hd.
  assert (SZ : bits = 8 * size_chunk chunk).
  { destruct chunk; try discriminate CI; injection CI as <- _ _; reflexivity. }
  subst bits. eapply noproj_flags; eauto.
Qed.

Lemma proj_bytes_no_frag : forall vl bl,
  proj_bytes vl = Some bl -> OffsetmapCompCertBridge.no_fragments vl.
Proof.
  induction vl as [| a vl IH]; intros bl H; [constructor|].
  cbn [proj_bytes] in H. destruct a as [| b | fv q idx]; try discriminate H.
  destruct (proj_bytes vl) as [bl'|]; [|discriminate H].
  constructor; [exact I | eapply IH; reflexivity].
Qed.

Lemma read_long_core : forall ax mem p sgo m blk ofs v cs,
  wf_actx ax -> wf_model (ax_menv ax) mem -> wfc p ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) (Ptrofs.unsigned ofs)) ->
  ModelCompCertBridge.match_cstate m cs ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  live_all m cs ->
  gamma_model (ax_menv ax) OffsetmapCompCertBridge.cc_le mem cs ->
  Mem.load Mint64 m blk (Ptrofs.unsigned ofs) = Some v ->
  v_init (vou_flags (read_vou ax mem p 64))
  && negb (v_esc (vou_flags (read_vou ax mem p 64))) = true ->
  gcc sgo (c2i 64 sgo (CvalOffsetmapBridge.cval_of_vou (read_vou ax mem p 64))) v.
Proof.
  intros ax mem p sgo m blk ofs v cs Wax Wm Wp Gp Mc Me Lv Gm Hl D.
  assert (LIVE : cs_live cs (Z.pos blk) = true) by (eapply load_live; eauto).
  destruct (Mem.load_loadbytes _ _ _ _ _ Hl) as (vl & Hlb & Hd).
  destruct (proj_bytes vl) as [bl|] eqn:PB.
  2: { exfalso.
       destruct (noproj_flags ax mem p m blk _ cs Mint64 vl Wax Wm Wp Gp Mc Me Lv Gm
                   LIVE Hlb PB) as [F | F];
         change (8 * size_chunk Mint64) with 64 in F; rewrite F in D;
         [discriminate D | rewrite andb_false_r in D; discriminate D]. }
  assert (NF : OffsetmapCompCertBridge.no_fragments
                 (Mem.getN 8%nat (Ptrofs.unsigned ofs)
                    (PMap.get blk (Mem.mem_contents m)))).
  { destruct (ModelCompCertBridge.loadbytes_contents _ _ _ _ _ Hlb) as [_ Hvl].
    change (Z.to_nat (size_chunk Mint64)) with 8%nat in Hvl. rewrite <- Hvl.
    eapply proj_bytes_no_frag; eauto. }
  assert (Hv : v = Vlong (Int64.repr (decode_int bl))).
  { rewrite Hd. unfold decode_val. rewrite PB. reflexivity. }
  clear Hd. subst v. destruct Wax as [We _].
  destruct (ModelCompCertBridge.compcert_load_int64_m_find_sound false
              (ax_menv ax) mem (loc_of_ptr p 64) cs m (Z.pos blk)
              (Ptrofs.unsigned ofs) _ We Wm
              (loc_of_ptr_wf p 64 Wp ltac:(lia)) Gm Mc Me eq_refl LIVE
              (loc_of_ptr_sound p 64 _ _ Wp Gp) eq_refl NF Hl) as [(n & Gn & En) _].
  rewrite <- En. apply gcc_repr64. apply c2i_g.
  - apply CvalOffsetmapBridge.cval_of_vou_wf; [exact sc_ge1|].
    apply LmapModel.m_find_indeterminate_wf. exact Wm.
  - lia.
  - apply CvalOffsetmapBridge.cval_of_vou_sound_int. exact Gn.
Qed.

Lemma read_other_sound : forall ax mem p sgo m blk ofs v chunk,
  chunk_info chunk = None ->
  wf_actx ax -> wf_model (ax_menv ax) mem -> gamma_mem (ax_menv ax) mem m ->
  wfc p -> gcv p (CvalTypes.CCPtr (Z.pos blk) (Ptrofs.unsigned ofs)) ->
  Mem.load chunk m blk (Ptrofs.unsigned ofs) = Some v ->
  rsound sgo (fst (read_other ax mem sgo p chunk))
    (snd (read_other ax mem sgo p chunk)) v.
Proof.
  intros ax mem p sgo m blk ofs v chunk CI Wax Wm Gm Wp Gp Hl.
  assert (T : v = Vundef \/ gcc sgo ctop v).
  { destruct (Val.eq v Vundef); [left; assumption | right; apply gcc_ctop; assumption]. }
  destruct chunk; try discriminate CI; cbn [read_other fst snd];
    try (split; [apply ctop_wf | exact T]).
  - (* Mbool *)
    split; [apply read_int_wf; exact Wm|].
    pose proof (Mem.load_type _ _ _ _ _ Hl) as Ht.
    destruct v as [| i | | | | ]; simpl in Ht; try contradiction;
      try discriminate Ht; try (unfold Archi.ptr64 in Ht; discriminate Ht);
      [left; reflexivity | right].
    unfold read_int.
    destruct mem as [| | mm]; try (apply gcc_ctop; discriminate);
      (destruct Gm as (cs & Mc & Me & Lv & Gmod);
       eapply (read_core _ _ _ _ _ _ _ _ _ Mbool); eauto; reflexivity).
  - (* Mint64 *)
    unfold read_long. split.
    + destruct (read_def ax mem p 64); [|apply ctop_wf].
      apply c2i_wf. apply CvalOffsetmapBridge.cval_of_vou_wf; [exact sc_ge1|].
      apply LmapModel.m_find_indeterminate_wf. exact Wm.
    + destruct (read_def ax mem p 64) eqn:D; [|exact T].
      unfold read_def in D.
      destruct mem as [| | mm]; try discriminate D;
        (destruct Gm as (cs & Mc & Me & Lv & Gmod);
         eapply read_long_core; eauto).
Qed.

Lemma ev_read_sound : forall ax site mem ty p al m blk ofs v,
  wf_actx ax -> wf_model (ax_menv ax) mem -> gamma_mem (ax_menv ax) mem m ->
  wfc p -> gcv p (CvalTypes.CCPtr (Z.pos blk) (Ptrofs.unsigned ofs)) ->
  wf_alarmset al ->
  deref_loc ty m blk ofs Full v ->
  res_ok (sg_of_type ty) (ev_read ax site mem ty p al) v.
Proof.
  intros ax site mem ty p al m blk ofs v Wax Wm Gm Wp Gp Wal Hd.
  unfold ev_read. inversion Hd; subst;
    match goal with E : access_mode ty = _ |- _ => rewrite E end.
  - assert (Wr : forall s, wf_alarmset (al_merge al (al1 AKMemoryAccess site s))).
    { intros s. apply al_merge_wf; [exact Wal | apply al1_wf]. }
    match goal with L : Mem.loadv _ _ _ = Some _ |- _ => simpl in L; rename L into Hl end.
    destruct (zle _ _); [|discriminate Hl].
    destruct (chunk_info chunk) as [[[bits sz] si] |] eqn:CI;
      [| split; [cbn [fst snd]; eapply read_other_sound; eauto | apply Wr]].
    split; [|apply Wr]. cbn [fst snd].
    split; [apply read_int_wf; exact Wm|].
    destruct (load_int_cases _ _ _ _ _ _ CI Hl) as [-> | [i ->]].
    + destruct (read_def ax mem p bits) eqn:D; [exfalso | left; reflexivity].
      unfold read_def in D.
      destruct mem as [| | mm]; try discriminate D;
        (destruct Gm as (cs & Mc & Me & Lv & Gmod);
         destruct (load_undef_flags _ _ _ _ _ _ _ _ _ _ _ CI Wax Wm Wp Gp Mc Me Lv Gmod Hl)
           as [F | F]; rewrite F in D;
         [ discriminate D | rewrite andb_false_r in D; discriminate D ]).
    + assert (G : gcc (sg_of_type ty) (read_int ax mem (sg_of_type ty) p bits sz si) (Vint i)).
      { unfold read_int.
        destruct mem as [| | mm]; try (apply gcc_ctop; discriminate);
          (destruct Gm as (cs & Mc & Me & Lv & Gmod);
           eapply read_core; eauto using chunk_info_rd). }
      destruct (read_def ax mem p bits); [exact G | right; exact G].
  - apply res_ok_def; assumption.
  - apply res_ok_def; assumption.
Qed.

(** ========================================================================= *)
(** Section 7: The evaluator                                                  *)
(** ========================================================================= *)

(** Pointer denoted by an lvalue, given the evaluator of its
    sub-expressions. *)
(** Byte offset of field [i] of the struct or union type [t1], when the
    composite is known and the field is not a bit-field. *)
Definition fld_ofs (ce : composite_env) (t1 : type) (i : ident) : option Z :=
  match t1 with
  | Tstruct id _ =>
      match ce ! id with
      | Some co =>
          match field_offset ce i (co_members co) with
          | Errors.OK (delta, Full) => Some delta
          | _ => None
          end
      | None => None
      end
  | Tunion id _ =>
      match ce ! id with
      | Some co =>
          match union_field_offset ce i (co_members co) with
          | Errors.OK (delta, Full) => Some delta
          | _ => None
          end
      | None => None
      end
  | _ => None
  end.

(** Address of field [i] of the composite at address [c1]. *)
Definition fld_ptr (ce : composite_env) (t1 : type) (i : ident) (c1 : acv)
    : option acv :=
  match fld_ofs ce t1 i with
  | Some delta =>
      Some (ptr_arith 1 false (rr 64 (sg_of_type t1) false c1) (inj delta))
  | None => None
  end.

Lemma fld_ptr_wf : forall ce t1 i c1 p,
  wfc c1 -> fld_ptr ce t1 i c1 = Some p -> wfc p.
Proof.
  intros ce t1 i c1 p W H. unfold fld_ptr in H.
  destruct (fld_ofs ce t1 i); [|discriminate H]. injection H as <-.
  apply ptr_arith_wf; [apply rr_wf; exact W | apply inj_wf].
Qed.

Lemma ptrofs_add_repr : forall o d,
  Ptrofs.add o (Ptrofs.repr d) = Ptrofs.repr (Ptrofs.unsigned o + 1 * d).
Proof.
  intros o d. rewrite Ptrofs.add_unsigned. apply Ptrofs.eqm_samerepr.
  rewrite Z.mul_1_l. apply Ptrofs.eqm_add; [apply Ptrofs.eqm_refl|].
  apply Ptrofs.eqm_sym. apply Ptrofs.eqm_unsigned_repr.
Qed.

Lemma fld_ptr_g : forall ce t1 i c1 p delta b o,
  wfc c1 -> gcc (sg_of_type t1) c1 (Vptr b o) ->
  fld_ofs ce t1 i = Some delta -> fld_ptr ce t1 i c1 = Some p ->
  gcc false p (Vptr b (Ptrofs.add o (Ptrofs.repr delta))).
Proof.
  intros ce t1 i c1 p delta b o W G E H. unfold fld_ptr in H. rewrite E in H.
  injection H as <-. rewrite ptrofs_add_repr.
  apply ptr_arith_ptr; [apply rr_wf; exact W | apply inj_wf | | apply inj_g].
  apply rr_ptr; [exact W | lia | exact G].
Qed.

Lemma fld_ofs_struct : forall ce id att i co delta bf d,
  ce ! id = Some co -> field_offset ce i (co_members co) = Errors.OK (delta, bf) ->
  fld_ofs ce (Tstruct id att) i = Some d -> d = delta /\ bf = Full.
Proof.
  intros ce id att i co delta bf d Hc Hf H. cbn [fld_ofs] in H.
  rewrite Hc, Hf in H. destruct bf; [|discriminate H].
  injection H as <-. split; reflexivity.
Qed.

Lemma fld_ofs_union : forall ce id att i co delta bf d,
  ce ! id = Some co ->
  union_field_offset ce i (co_members co) = Errors.OK (delta, bf) ->
  fld_ofs ce (Tunion id att) i = Some d -> d = delta /\ bf = Full.
Proof.
  intros ce id att i co delta bf d Hc Hf H. cbn [fld_ofs] in H.
  rewrite Hc, Hf in H. destruct bf; [|discriminate H].
  injection H as <-. split; reflexivity.
Qed.

Definition lv_ptr (ax : actx) (ev : expr -> res) (a : expr) : acv * alarmset :=
  match a with
  | Evar id _ => (lv_var ax id, as_none)
  | Ederef a1 _ => (fst (fst (ev a1)), snd (ev a1))
  | Efield a1 i _ =>
      (match fld_ptr (ax_cenv ax) (typeof a1) i (fst (fst (ev a1))) with
       | Some p => p
       | None => ctop
       end, snd (ev a1))
  | _ => (ctop, as_none)
  end.

Definition binop_val (ce : composite_env) (op : binary_operation)
    (t1 t2 : type) (sgo : bool) (c1 c2 : acv) : acv :=
  match abs_binop ce op t1 t2 sgo c1 c2 with
  | Some c => c
  | None => ctop
  end.

Fixpoint ev_i (ax : actx) (site : Z) (tm : temp_map) (mem : model) (a : expr)
    {struct a} : res :=
  match a with
  | Econst_int i ty => (inj (rd32 (sg_of_type ty) i), true, as_none)
  | Econst_float f _ => (fconst64 f, true, as_none)
  | Econst_single f _ => (fconst32 f, true, as_none)
  | Econst_long i ty => (inj (rd64 (sg_of_type ty) i), true, as_none)
  | Evar id ty => ev_read ax site mem ty (lv_var ax id) as_none
  | Etempvar id ty =>
      (fst (find_temp tm id (sg_of_type ty)), snd (find_temp tm id (sg_of_type ty)),
       as_none)
  | Ederef a1 ty =>
      ev_read ax site mem ty (fst (fst (ev_i ax site tm mem a1)))
        (snd (ev_i ax site tm mem a1))
  | Eaddrof a1 ty =>
      (fst (lv_ptr ax (ev_i ax site tm mem) a1), true,
       snd (lv_ptr ax (ev_i ax site tm mem) a1))
  | Eunop op a1 ty =>
      (abs_unop op (typeof a1) (sg_of_type ty) (fst (fst (ev_i ax site tm mem a1))),
       true,
       al_merge (snd (ev_i ax site tm mem a1))
         (unop_alarms site op (typeof a1) (fst (fst (ev_i ax site tm mem a1)))))
  | Ebinop op a1 a2 ty =>
      (binop_val (ax_cenv ax) op (typeof a1) (typeof a2) (sg_of_type ty)
         (fst (fst (ev_i ax site tm mem a1))) (fst (fst (ev_i ax site tm mem a2))),
       true,
       al_merge
         (al_merge (snd (ev_i ax site tm mem a1)) (snd (ev_i ax site tm mem a2)))
         (binop_alarms site op (typeof a1) (typeof a2)
            (fst (fst (ev_i ax site tm mem a1))) (fst (fst (ev_i ax site tm mem a2)))))
  | Ecast a1 ty =>
      (abs_cast (typeof a1) ty (fst (fst (ev_i ax site tm mem a1))),
       snd (fst (ev_i ax site tm mem a1)),
       al_merge (snd (ev_i ax site tm mem a1)) (cast_alarms site (typeof a1) ty))
  | Efield a1 i ty =>
      match fld_ptr (ax_cenv ax) (typeof a1) i (fst (fst (ev_i ax site tm mem a1))) with
      | Some p => ev_read ax site mem ty p (snd (ev_i ax site tm mem a1))
      | None =>
          (ctop, false,
           al_merge (snd (ev_i ax site tm mem a1)) (al1 AKMemoryAccess site STUnknown))
      end
  | Esizeof _ _ => (ctop, true, as_none)
  | Ealignof _ _ => (ctop, true, as_none)
  end.

Definition lv_ok (ax : actx) (ev : expr -> res) (a : expr) (b : block)
    (o : ptrofs) (bf : bitfield) : Prop :=
  wfc (fst (lv_ptr ax ev a)) /\
  wf_alarmset (snd (lv_ptr ax ev a)) /\
  gcv (fst (lv_ptr ax ev a)) (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o)) /\
  match a with
  | Efield a1 i _ =>
      match fld_ofs (ax_cenv ax) (typeof a1) i with
      | Some _ => bf = Full
      | None => True
      end
  | _ => bf = Full
  end.

Lemma vptrofs_def : forall n, Vptrofs n <> Vundef.
Proof. intros n. unfold Vptrofs. destruct Archi.ptr64; discriminate. Qed.

Lemma ev_i_sound : forall ge ax site tm mem e le m,
  wf_actx ax -> wf_temps tm -> wf_model (ax_menv ax) mem ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_mem (ax_menv ax) mem m ->
  (forall a v, eval_expr ge e le m a v ->
     res_ok (sg_of_type (typeof a)) (ev_i ax site tm mem a) v) /\
  (forall a b o bf, eval_lvalue ge e le m a b o bf ->
     lv_ok ax (ev_i ax site tm mem) a b o bf).
Proof.
  intros ge ax site tm mem e le m Wax Wt Wm Hctx Gt Gm.
  apply eval_expr_lvalue_ind.
  - (* Econst_int *)
    intros i ty. cbn [ev_i typeof].
    apply res_ok_def; [apply inj_wf | rewrite gcc_vint; apply inj_g | apply as_none_wf].
  - intros f ty. cbn [ev_i].
    apply res_ok_def; [apply fconst64_wf | apply fconst64_g | apply as_none_wf].
  - intros f ty. cbn [ev_i].
    apply res_ok_def; [apply fconst32_wf | apply fconst32_g | apply as_none_wf].
  - intros i ty. cbn [ev_i typeof].
    apply res_ok_def; [apply inj_wf | rewrite gcc_vlong; apply inj_g | apply as_none_wf].
  - (* Etempvar *)
    intros id ty v Hv. cbn [ev_i typeof]. eapply find_temp_ok; eauto.
  - (* Eaddrof *)
    intros a ty loc ofs _ (W & Wal & G & _). cbn [ev_i].
    apply res_ok_def; [exact W | exact G | exact Wal].
  - (* Eunop *)
    intros op a ty v1 v _ [R Wal] Hs. cbn [ev_i typeof].
    pose proof (rsound_strong _ _ _ _ R (sem_unop_arg_def _ _ _ _ _ Hs)) as G.
    apply res_ok_def; [apply abs_unop_wf; exact (proj1 R) |
                       | apply al_merge_wf; [exact Wal | apply unop_alarms_wf]].
    eapply abs_unop_sound; [exact (proj1 R) | exact G | exact Hs].
  - (* Ebinop *)
    intros op a1 a2 ty v1 v2 v _ [R1 Wal1] _ [R2 Wal2] Hs. cbn [ev_i typeof].
    destruct (sem_binop_args_def _ _ _ _ _ _ _ _ Hs) as [D1 D2].
    pose proof (rsound_strong _ _ _ _ R1 D1) as G1.
    pose proof (rsound_strong _ _ _ _ R2 D2) as G2.
    rewrite <- (proj1 Hctx) in Hs.
    apply res_ok_def.
    + unfold binop_val.
      destruct (abs_binop (ax_cenv ax) op (typeof a1) (typeof a2) (sg_of_type ty) _ _) eqn:E;
        [eapply abs_binop_wf; [exact (proj1 R1) | exact (proj1 R2) | exact E]
        | apply ctop_wf].
    + unfold binop_val.
      destruct (abs_binop (ax_cenv ax) op (typeof a1) (typeof a2) (sg_of_type ty) _ _) eqn:E.
      * eapply abs_binop_sound;
          [exact (proj1 R1) | exact (proj1 R2) | exact G1 | exact G2 | exact Hs | exact E].
      * apply gcc_ctop. eapply sem_binop_defined; eauto.
    + apply al_merge_wf; [apply al_merge_wf; assumption | apply binop_alarms_wf].
  - (* Ecast *)
    intros a ty v1 v _ [[W G] Wal] Hs. cbn [ev_i typeof].
    split; [split|]; cbn [fst snd].
    + apply abs_cast_wf. exact W.
    + destruct (snd (fst (ev_i ax site tm mem a))).
      * eapply abs_cast_sound; eauto.
      * destruct G as [-> | G].
        -- left. eapply sem_cast_undef; eauto.
        -- right. eapply abs_cast_sound; eauto.
    + apply al_merge_wf; [exact Wal | apply cast_alarms_wf].
  - intros ty1 ty. cbn [ev_i]. apply res_ok_top; [apply vptrofs_def | apply as_none_wf].
  - intros ty1 ty. cbn [ev_i]. apply res_ok_top; [apply vptrofs_def | apply as_none_wf].
  - (* Elvalue *)
    intros a loc ofs bf v Hl (W & Wal & G & Bf) Hd.
    destruct a; try (inversion Hl; fail); cbn [ev_i typeof]; cbn [lv_ptr fst snd] in *.
    + subst bf. eapply ev_read_sound; eauto.
    + subst bf. eapply ev_read_sound; eauto.
    + match goal with
      | |- context [fld_ptr ?ce ?t ?i ?c] =>
          destruct (fld_ptr ce t i c) as [p|] eqn:E
      end.
      * assert (bf = Full).
        { revert Bf E. unfold fld_ptr. destruct (fld_ofs _ _ _); intros Bf E;
            [exact Bf | discriminate E]. }
        subst bf. eapply ev_read_sound; eauto.
      * split; [apply rsound_top|]. cbn [snd].
        apply al_merge_wf; [exact Wal | apply al1_wf].
  - (* Evar local *)
    intros id l ty He. unfold lv_ok. cbn [lv_ptr fst snd].
    destruct (lv_var_ok ge ax e id l Hctx) as [W G]; [left; eauto|].
    rewrite Ptrofs.unsigned_zero. auto using as_none_wf.
  - intros id l ty He Hf. unfold lv_ok. cbn [lv_ptr fst snd].
    destruct (lv_var_ok ge ax e id l Hctx) as [W G]; [right; auto|].
    rewrite Ptrofs.unsigned_zero. auto using as_none_wf.
  - (* Ederef *)
    intros a ty l ofs _ [R Wal]. unfold lv_ok. cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    split; [exact (proj1 R) | split; [exact Wal | split; [exact G | reflexivity]]].
  - (* Efield struct *)
    intros a i ty l ofs id co att delta bf _ [R Wal] Hty Hco Hfo. unfold lv_ok.
    cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    rewrite <- (proj1 Hctx) in Hco, Hfo.
    destruct (fld_ofs (ax_cenv ax) (typeof a) i) as [d|] eqn:Eo.
    + pose proof Eo as Eo'. rewrite Hty in Eo'.
      destruct (fld_ofs_struct _ _ _ _ _ _ _ _ Hco Hfo Eo') as [-> ->].
      destruct (fld_ptr (ax_cenv ax) (typeof a) i (fst (fst (ev_i ax site tm mem a))))
        as [p|] eqn:Ep; [|unfold fld_ptr in Ep; rewrite Eo in Ep; discriminate Ep].
      split; [exact (fld_ptr_wf _ _ _ _ _ (proj1 R) Ep)
             | split; [exact Wal | split; [|reflexivity]]].
      exact (fld_ptr_g _ _ _ _ _ _ _ _ (proj1 R) G Eo Ep).
    + unfold fld_ptr. rewrite Eo.
      split; [apply ctop_wf | split; [exact Wal | split; [|exact I]]].
      apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos l) _)). reflexivity.
  - (* Efield union *)
    intros a i ty l ofs id co att delta bf _ [R Wal] Hty Hco Hfo. unfold lv_ok.
    cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    rewrite <- (proj1 Hctx) in Hco, Hfo.
    destruct (fld_ofs (ax_cenv ax) (typeof a) i) as [d|] eqn:Eo.
    + pose proof Eo as Eo'. rewrite Hty in Eo'.
      destruct (fld_ofs_union _ _ _ _ _ _ _ _ Hco Hfo Eo') as [-> ->].
      destruct (fld_ptr (ax_cenv ax) (typeof a) i (fst (fst (ev_i ax site tm mem a))))
        as [p|] eqn:Ep; [|unfold fld_ptr in Ep; rewrite Eo in Ep; discriminate Ep].
      split; [exact (fld_ptr_wf _ _ _ _ _ (proj1 R) Ep)
             | split; [exact Wal | split; [|reflexivity]]].
      exact (fld_ptr_g _ _ _ _ _ _ _ _ (proj1 R) G Eo Ep).
    + unfold fld_ptr. rewrite Eo.
      split; [apply ctop_wf | split; [exact Wal | split; [|exact I]]].
      apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos l) _)). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 8: Backward reduction on conditions                               *)
(** ========================================================================= *)

(** Backward reduction of an integer against a comparison: the left
    operand is clipped to the bounds allowed by the right operand.  The
    definition is directly computable (inclusion test, bounds, ranges);
    [cv_bounds] and [rng_cval] are in Section 1b. *)
Definition omax (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (Z.max x y)
  | Some x, None => Some x
  | None, y => y
  end.

Definition omin (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (Z.min x y)
  | Some x, None => Some x
  | None, y => y
  end.

Definition rng_empty (a b : option Z) : bool :=
  match a, b with
  | Some x, Some y => y <? x
  | _, _ => false
  end.

Definition inr (mn mx : option Z) (z : Z) : bool :=
  match mn with Some a => a <=? z | None => true end
  && match mx with Some b => z <=? b | None => true end.

Lemma omax_le : forall a b z,
  IvalSpec.bound_le a z -> IvalSpec.bound_le b z -> IvalSpec.bound_le (omax a b) z.
Proof. intros [a|] [b|] z; cbn; intros; try assumption; lia. Qed.

Lemma omin_ge : forall a b z,
  IvalSpec.bound_ge a z -> IvalSpec.bound_ge b z -> IvalSpec.bound_ge (omin a b) z.
Proof. intros [a|] [b|] z; cbn; intros; try assumption; lia. Qed.

Lemma rng_empty_false : forall a b z,
  IvalSpec.bound_le a z -> IvalSpec.bound_ge b z -> rng_empty a b = false.
Proof.
  intros [a|] [b|] z; cbn; intros; try reflexivity. apply Z.ltb_ge. lia.
Qed.

Lemma inr_true : forall mn mx z,
  IvalSpec.bound_le mn z -> IvalSpec.bound_ge mx z -> inr mn mx z = true.
Proof.
  intros [a|] [b|] z; cbn; intros; unfold inr;
    repeat (apply andb_true_intro; split); try reflexivity;
    apply Z.leb_le; assumption.
Qed.

(** The integers of [c] that lie between [mn] and [mx]. *)
Definition clip (mn mx : option Z) (c : acv) : acv :=
  if in_rng mn mx c then c
  else
    match c with
    | CvalTypes.CVMap [(k, CvalTypes.ISet s)] =>
        if k =? 0 then
          match filter (inr mn mx) s with
          | [] => CvalTypes.CVMap []
          | x :: xs =>
              rng_cval (Some (fold_right Z.min x xs)) (Some (fold_right Z.max x xs))
          end
        else c
    | CvalTypes.CVMap [(k, CvalTypes.ITop t)] =>
        if k =? 0 then
          if rng_empty (omax mn (IvalSpec.min t)) (omin mx (IvalSpec.max t))
          then CvalTypes.CVMap []
          else rng_cval (omax mn (IvalSpec.min t)) (omin mx (IvalSpec.max t))
        else c
    | _ => c
    end.

Lemma cbot_wf : wfc (CvalTypes.CVMap []).
Proof. cbn. split; [exact I | constructor]. Qed.

Lemma clip_wf : forall mn mx c, wfc c -> wfc (clip mn mx c).
Proof.
  intros mn mx c W. unfold clip.
  destruct (in_rng mn mx c); [exact W|].
  destruct c as [bs o | m]; [exact W|].
  destruct m as [| [k iv] [| e m']]; try exact W; try (destruct iv; exact W).
  destruct iv as [s | f | f | t]; try exact W; destruct (k =? 0); try exact W.
  - destruct (filter (inr mn mx) s) as [| x xs]; [apply cbot_wf|].
    apply rng_cval_wf. pose proof (fold_min_le xs x x (or_introl eq_refl)). lia.
  - destruct (rng_empty (omax mn (IvalSpec.min t)) (omin mx (IvalSpec.max t))) eqn:E;
      [apply cbot_wf|].
    apply rng_cval_wf.
    destruct (omax mn (IvalSpec.min t)) as [x|], (omin mx (IvalSpec.max t)) as [y|];
      try exact I.
    cbn [rng_empty] in E. apply Z.ltb_ge in E. exact E.
Qed.

Lemma clip_g : forall mn mx c z,
  gcv c (CCInt z) -> IvalSpec.bound_le mn z -> IvalSpec.bound_ge mx z ->
  gcv (clip mn mx c) (CCInt z).
Proof.
  intros mn mx c z G A B. unfold clip.
  destruct (in_rng mn mx c); [exact G|].
  destruct c as [bs o | m]; [exact G|].
  destruct m as [| [k iv] [| e m']]; try exact G; try (destruct iv; exact G).
  destruct iv as [s | f | f | t]; try exact G;
    destruct (Z.eqb_spec k 0) as [-> | N]; try exact G.
  - assert (H : In z (filter (inr mn mx) s)).
    { apply filter_In. split; [exact G | apply inr_true; assumption]. }
    destruct (filter (inr mn mx) s) as [| x xs]; [destruct H|].
    apply fold_min_le in H. apply rng_cval_g; cbn; lia.
  - assert (G' : IvalSpec.gamma t z) by exact G.
    destruct G' as (A' & B' & _).
    rewrite (rng_empty_false _ _ z (omax_le _ _ _ A A') (omin_ge _ _ _ B B')).
    apply rng_cval_g; [apply omax_le | apply omin_ge]; assumption.
Qed.

(** [c1 <> v]: only a bound of [c1] equal to [v] can be removed. *)
Definition ne_clip (v : Z) (c1 : acv) : acv :=
  match cv_bounds c1 with
  | Some (lo, hi) =>
      if match lo with Some l => l =? v | None => false end
      then clip (Some (v + 1)) None c1
      else if match hi with Some h => h =? v | None => false end
      then clip None (Some (v - 1)) c1
      else c1
  | None => c1
  end.

Definition bw (r : CvalTypes.crel) (c1 c2 : acv) : acv :=
  match cv_bounds c2 with
  | Some (lo2, hi2) =>
      match r with
      | CvalTypes.CLt => clip None (option_map Z.pred hi2) c1
      | CvalTypes.CLe => clip None hi2 c1
      | CvalTypes.CGt => clip (option_map Z.succ lo2) None c1
      | CvalTypes.CGe => clip lo2 None c1
      | CvalTypes.CEq => clip lo2 hi2 c1
      | CvalTypes.CNe =>
          match lo2, hi2 with
          | Some v, Some v' => if v =? v' then ne_clip v c1 else c1
          | _, _ => c1
          end
      end
  | None => c1
  end.

Lemma bw_wf : forall r c1 c2, wfc c1 -> wfc c2 -> wfc (bw r c1 c2).
Proof.
  intros r c1 c2 W1 W2. unfold bw.
  destruct (cv_bounds c2) as [[lo2 hi2] |]; [|exact W1].
  destruct r; auto using clip_wf.
  destruct lo2 as [v|]; [|exact W1]. destruct hi2 as [v'|]; [|exact W1].
  destruct (v =? v'); [|exact W1]. unfold ne_clip.
  destruct (cv_bounds c1) as [[lo hi] |]; [|exact W1].
  repeat match goal with |- wfc (if ?x then _ else _) => destruct x end;
    auto using clip_wf.
Qed.

Lemma bw_g : forall r c1 c2 z1 z2,
  wfc c1 -> wfc c2 -> gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) ->
  CvalTypes.eval_crel r z1 z2 -> gcv (bw r c1 c2) (CCInt z1).
Proof.
  intros r c1 c2 z1 z2 W1 W2 G1 G2 R. unfold bw.
  destruct (cv_bounds c2) as [[lo2 hi2] |] eqn:B2; [|exact G1].
  destruct (cv_bounds_sound _ _ _ _ B2 G2) as [L2 H2].
  unfold CvalTypes.eval_crel in R.
  destruct r; cbn in R;
    try (apply clip_g; [exact G1 | | ]; cbn; try exact I;
         destruct lo2, hi2; cbn in *; lia).
  destruct lo2 as [v|]; [|exact G1]. destruct hi2 as [v'|]; [|exact G1].
  destruct (Z.eqb_spec v v') as [<- | N]; [|exact G1].
  cbn in L2, H2. unfold ne_clip.
  destruct (cv_bounds c1) as [[lo hi] |] eqn:B1; [|exact G1].
  destruct (cv_bounds_sound _ _ _ _ B1 G1) as [L1 H1].
  destruct (match lo with Some l => l =? v | None => false end) eqn:E1.
  { destruct lo as [l|]; [|discriminate E1]. apply Z.eqb_eq in E1. subst l.
    apply clip_g; [exact G1 | cbn in *; lia | exact I]. }
  destruct (match hi with Some h => h =? v | None => false end) eqn:E2.
  { destruct hi as [h|]; [|discriminate E2]. apply Z.eqb_eq in E2. subst h.
    apply clip_g; [exact G1 | exact I | cbn in *; lia]. }
  exact G1.
Qed.

Lemma gcc_gcv : forall sg cv v, gcc sg cv v -> exists c, gcv cv c.
Proof. intros sg cv v H. destruct v; simpl in H; eauto. contradiction. Qed.

Definition upd_temp (tm : temp_map) (id : ident) (sg : bool) (cv : acv)
    (mem : model) (al : alarmset) : abs_state :=
  if CvalSpec.cv_is_bottom cv then ASBottom
  else ASState (am_add (Z.pos id) (mk_tval sg cv) tm) mem al.

(** Reduce the value of temporary [id] with [f] (which receives the
    signedness recorded for the temporary). *)
Definition red_temp (tm : temp_map) (mem : model) (al : alarmset) (id : ident)
    (f : bool -> acv -> acv) : abs_state :=
  match am_find (Z.pos id) tm with
  | Some tv => upd_temp tm id (tv_signed tv) (f (tv_signed tv) (tv_val tv)) mem al
  | None => ASState tm mem al
  end.

Lemma red_temp_sound : forall ax tm mem al id f e le m v,
  wf_state ax (ASState tm mem al) ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  le ! id = Some v ->
  (forall sg cv, wfc cv -> gcc sg cv v -> wfc (f sg cv) /\ gcc sg (f sg cv) v) ->
  wf_state ax (red_temp tm mem al id f) /\
  gamma_state ax (red_temp tm mem al id f) (mk_conc e le m).
Proof.
  intros ax tm mem al id f e le m v Wst Gst Hv Hf.
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  unfold red_temp.
  destruct (am_find (Z.pos id) tm) as [tv|] eqn:E; [|split; assumption].
  pose proof (Gt id tv v E Hv) as G. unfold gamma_tval in G.
  destruct Wt as [S F].
  assert (W : wfc (tv_val tv)).
  { pose proof E as E'. apply am_find_In in E'; [|exact S].
    rewrite Forall_forall in F. apply F in E'. apply E'. }
  destruct (Hf _ _ W G) as [W' G'].
  unfold upd_temp.
  destruct (CvalSpec.cv_is_bottom (f (tv_signed tv) (tv_val tv))) eqn:B.
  - exfalso. destruct (gcc_gcv _ _ _ G') as [c Hc].
    exact (CvalSpec.cv_is_bottom_sound _ B c Hc).
  - split.
    + split; [|split; assumption].
      split; [apply am_add_sorted; exact S|].
      rewrite Forall_forall in *. intros [k t] Hin.
      apply am_find_In in Hin; [|apply am_add_sorted; exact S].
      rewrite am_find_add in Hin by exact S.
      destruct (Z.pos id =? k) eqn:K.
      * inversion Hin; subst t. apply Z.eqb_eq in K. subst k.
        cbn [fst snd]. split; [reflexivity | exact W'].
      * apply am_find_In in Hin; [|exact S]. apply F in Hin. exact Hin.
    + split; [|exact Gm]. intros id' tv' v' E' Hv'.
      rewrite am_find_add in E' by exact S.
      destruct (Z.pos id =? Z.pos id') eqn:K.
      * apply Z.eqb_eq in K. inversion K; subst id'. inversion E'; subst tv'.
        cbn [cc_temps] in Hv'. rewrite Hv in Hv'. inversion Hv'; subst v'. exact G'.
      * exact (Gt id' tv' v' E' Hv').
Qed.

Definition is_int32 (t : type) : bool :=
  match t with Tint I32 _ _ => true | _ => false end.

Definition is_long (t : type) : bool :=
  match t with Tlong _ _ => true | _ => false end.

Definition as_temp (a : expr) : option (ident * type) :=
  match a with Etempvar id t => Some (id, t) | _ => None end.

Lemma as_temp_inv : forall a id t, as_temp a = Some (id, t) -> a = Etempvar id t.
Proof. intros a id t H. destruct a; inversion H; reflexivity. Qed.

Lemma eval_tempvar_inv : forall ge e le m id t v,
  eval_expr ge e le m (Etempvar id t) v -> le ! id = Some v.
Proof.
  intros ge e le m id t v H. inversion H; subst; auto.
  match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion X end.
Qed.

Ltac zb :=
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  simpl; try reflexivity; try lia.

Lemma crel_bool_neg : forall c x y,
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel (negate_comparison c)) x y =
  negb (CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c) x y).
Proof. intros c x y. destruct c; simpl; zb. Qed.

Lemma crel_bool_swap : forall c x y,
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel (swap_comparison c)) y x =
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c) x y.
Proof. intros c x y. destruct c; simpl; zb. Qed.

Lemma crel_of_bool : forall c x y b,
  CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c) x y = b ->
  CvalTypes.eval_crel
    (CvalCompCertBridge.cc_to_crel (if b then c else negate_comparison c)) x y.
Proof.
  intros c x y b H. apply CvalTypes.eval_crel_bool_spec. destruct b.
  - exact H.
  - rewrite crel_bool_neg, H. reflexivity.
Qed.

Lemma crel_swap : forall c x y,
  CvalTypes.eval_crel (CvalCompCertBridge.cc_to_crel c) x y ->
  CvalTypes.eval_crel (CvalCompCertBridge.cc_to_crel (swap_comparison c)) y x.
Proof.
  intros c x y H. apply CvalTypes.eval_crel_bool_spec.
  rewrite crel_bool_swap. apply CvalTypes.eval_crel_bool_spec. exact H.
Qed.

Lemma bool_val_of_bool : forall c ty m b,
  bool_val (Val.of_bool c) ty m = Some b -> b = c.
Proof.
  intros c ty m b H. unfold bool_val in H.
  destruct (classify_bool ty); destruct c; simpl in H; inversion H; reflexivity.
Qed.

Definition red_sides (ax : actx) (tm : temp_map) (mem : model) (al : alarmset)
    (isty : type -> bool) (tc : type) (sg : bool) (c' : comparison)
    (a1 a2 : expr) : abs_state :=
  match as_temp a1 with
  | Some (id, t1) =>
      if isty t1 then
        red_temp tm mem al id
          (fun s cv =>
             if Bool.eqb s sg then
               bw (CvalCompCertBridge.cc_to_crel c') cv
                 (abs_cast (typeof a2) tc (fst (fst (ev_i ax 0 tm mem a2))))
             else cv)
      else ASState tm mem al
  | None =>
      match as_temp a2 with
      | Some (id, t2) =>
          if isty t2 then
            red_temp tm mem al id
              (fun s cv =>
                 if Bool.eqb s sg then
                   bw (CvalCompCertBridge.cc_to_crel (swap_comparison c')) cv
                     (abs_cast (typeof a1) tc (fst (fst (ev_i ax 0 tm mem a1))))
                 else cv)
          else ASState tm mem al
      | None => ASState tm mem al
      end
  end.

(** Backward reduction of a float temporary against a comparison whose
    truth value is [b].  The comparison is never negated: when [b] is
    [false] the "false" reduction is used, which keeps NaN for
    [< <= > >= ==] (and the "true" reduction keeps NaN for [!=]). *)
Definition bwf64 (b : bool) (c : comparison) (cv other : acv) : acv :=
  if b then CvalPointerArith.cv_backward_comp_float64_left_true (crl c) cv other
  else CvalPointerArith.cv_backward_comp_float64_left_false (crl c) cv other.

Definition bwf32 (b : bool) (c : comparison) (cv other : acv) : acv :=
  if b then CvalPointerArith.cv_backward_comp_float32_left_true (crl c) cv other
  else CvalPointerArith.cv_backward_comp_float32_left_false (crl c) cv other.

Lemma bwf64_ok : forall b c s1 s2 cv other f1 f2,
  wfc cv -> wfc other ->
  gcc s1 cv (Vfloat f1) -> gcc s2 other (Vfloat f2) -> Float.cmp c f1 f2 = b ->
  wfc (bwf64 b c cv other) /\ gcc s1 (bwf64 b c cv other) (Vfloat f1).
Proof.
  intros b c s1 s2 cv other f1 f2 W1 W2 G1 G2 E.
  assert (X : FvalFloat.flt_rel_eval 53 1024 (CvalTypes.crel_to_fval (crl c))
                (Binary.B2BSN 53 1024 f1) (Binary.B2BSN 53 1024 f2) = b).
  { rewrite CvalCompCertBridge.cc_to_crel_fval, <- E. symmetry.
    exact (FvalCompCertBridge.Float_cmp_B2BSN c f1 f2). }
  unfold bwf64. destruct b; split.
  - apply CvalPointerArith.cv_backward_comp_float64_left_true_wf; assumption.
  - exact (CvalPointerArith.cv_backward_comp_float64_left_true_sound engine_sc
             (crl c) cv other _ _ W1 W2 G1 G2 X).
  - apply CvalPointerArith.cv_backward_comp_float64_left_false_wf; assumption.
  - exact (CvalPointerArith.cv_backward_comp_float64_left_false_sound engine_sc
             (crl c) cv other _ _ W1 W2 G1 G2 X).
Qed.

Lemma bwf32_ok : forall b c s1 s2 cv other f1 f2,
  wfc cv -> wfc other ->
  gcc s1 cv (Vsingle f1) -> gcc s2 other (Vsingle f2) -> Float32.cmp c f1 f2 = b ->
  wfc (bwf32 b c cv other) /\ gcc s1 (bwf32 b c cv other) (Vsingle f1).
Proof.
  intros b c s1 s2 cv other f1 f2 W1 W2 G1 G2 E.
  assert (X : FvalFloat.flt_rel_eval 24 128 (CvalTypes.crel_to_fval (crl c))
                (Binary.B2BSN 24 128 f1) (Binary.B2BSN 24 128 f2) = b).
  { rewrite CvalCompCertBridge.cc_to_crel_fval, <- E. symmetry.
    exact (FvalCompCertBridge.Float32_cmp_B2BSN c f1 f2). }
  unfold bwf32. destruct b; split.
  - apply CvalPointerArith.cv_backward_comp_float32_left_true_wf; assumption.
  - exact (CvalPointerArith.cv_backward_comp_float32_left_true_sound engine_sc
             (crl c) cv other _ _ W1 W2 G1 G2 X).
  - apply CvalPointerArith.cv_backward_comp_float32_left_false_wf; assumption.
  - exact (CvalPointerArith.cv_backward_comp_float32_left_false_sound engine_sc
             (crl c) cv other _ _ W1 W2 G1 G2 X).
Qed.

Definition is_f64 (t : type) : bool :=
  match t with Tfloat F64 _ => true | _ => false end.

Definition is_f32 (t : type) : bool :=
  match t with Tfloat F32 _ => true | _ => false end.

Lemma cast_f64_id : forall m t v v',
  is_f64 t = true -> sem_cast v t (Tfloat F64 noattr) m = Some v' -> v = v'.
Proof.
  intros m t v v' Ht H. destruct t; try discriminate Ht.
  destruct f; try discriminate Ht.
  unfold sem_cast in H. simpl in H.
  destruct v; try discriminate H. inversion H. reflexivity.
Qed.

Lemma cast_f32_id : forall m t v v',
  is_f32 t = true -> sem_cast v t (Tfloat F32 noattr) m = Some v' -> v = v'.
Proof.
  intros m t v v' Ht H. destruct t; try discriminate Ht.
  destruct f; try discriminate Ht.
  unfold sem_cast in H. simpl in H.
  destruct v; try discriminate H. inversion H. reflexivity.
Qed.

(** Reduction of whichever side is a temporary of the operation type,
    with a reducer for the left side and one for the right side. *)
Definition red_sides_g (ax : actx) (tm : temp_map) (mem : model) (al : alarmset)
    (isty : type -> bool) (tc : type) (fl fr : acv -> acv -> acv)
    (a1 a2 : expr) : abs_state :=
  match as_temp a1 with
  | Some (id, t1) =>
      if isty t1 then
        red_temp tm mem al id
          (fun _ cv =>
             fl cv (abs_cast (typeof a2) tc (fst (fst (ev_i ax 0 tm mem a2)))))
      else ASState tm mem al
  | None =>
      match as_temp a2 with
      | Some (id, t2) =>
          if isty t2 then
            red_temp tm mem al id
              (fun _ cv =>
                 fr cv (abs_cast (typeof a1) tc (fst (fst (ev_i ax 0 tm mem a1)))))
          else ASState tm mem al
      | None => ASState tm mem al
      end
  end.

Lemma red_sides_g_sound :
  forall ge ax e le m tm mem al isty tc fl fr a1 a2 v1 v2 v1' v2',
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  eval_expr ge e le m a1 v1 -> eval_expr ge e le m a2 v2 ->
  v1 <> Vundef -> v2 <> Vundef ->
  sem_cast v1 (typeof a1) tc m = Some v1' ->
  sem_cast v2 (typeof a2) tc m = Some v2' ->
  (forall t v v', isty t = true -> sem_cast v t tc m = Some v' -> v = v') ->
  (forall s cv o, wfc cv -> wfc o -> gcc s cv v1' -> gcc (sg_of_type tc) o v2' ->
     wfc (fl cv o) /\ gcc s (fl cv o) v1') ->
  (forall s cv o, wfc cv -> wfc o -> gcc s cv v2' -> gcc (sg_of_type tc) o v1' ->
     wfc (fr cv o) /\ gcc s (fr cv o) v2') ->
  wf_state ax (red_sides_g ax tm mem al isty tc fl fr a1 a2) /\
  gamma_state ax (red_sides_g ax tm mem al isty tc fl fr a1 a2) (mk_conc e le m).
Proof.
  intros ge ax e le m tm mem al isty tc fl fr a1 a2 v1 v2 v1' v2'
    Wax Wst Hctx Gst Ev1 Ev2 D1 D2 C1 C2 Hty Hl Hr.
  assert (Triv : wf_state ax (ASState tm mem al) /\
                 gamma_state ax (ASState tm mem al) (mk_conc e le m))
    by (split; assumption).
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  destruct (ev_i_sound ge ax 0 tm mem e le m Wax Wt Wm Hctx Gt Gm) as [Sound _].
  pose proof (Sound _ _ Ev1) as [R1 _]. pose proof (Sound _ _ Ev2) as [R2 _].
  pose proof (rsound_strong _ _ _ _ R1 D1) as G1.
  pose proof (rsound_strong _ _ _ _ R2 D2) as G2.
  pose proof (abs_cast_sound _ _ _ _ _ _ (proj1 R1) G1 C1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ (proj1 R2) G2 C2) as X2.
  unfold red_sides_g.
  destruct (as_temp a1) as [[id t1]|] eqn:A1.
  - apply as_temp_inv in A1. subst a1. destruct (isty t1) eqn:I1; [|exact Triv].
    cbn [typeof] in C1.
    assert (v1 = v1') by (eapply Hty; eauto). subst v1'.
    apply eval_tempvar_inv in Ev1.
    eapply red_temp_sound; eauto.
    intros s cv Wcv Gcv. apply Hl; auto. apply abs_cast_wf. exact (proj1 R2).
  - destruct (as_temp a2) as [[id t2]|] eqn:A2; [|exact Triv].
    apply as_temp_inv in A2. subst a2. destruct (isty t2) eqn:I2; [|exact Triv].
    cbn [typeof] in C2.
    assert (v2 = v2') by (eapply Hty; eauto). subst v2'.
    apply eval_tempvar_inv in Ev2.
    eapply red_temp_sound; eauto.
    intros s cv Wcv Gcv. apply Hr; auto. apply abs_cast_wf. exact (proj1 R1).
Qed.

Definition red_cmp (ax : actx) (b : bool) (op : binary_operation) (a1 a2 : expr)
    (tm : temp_map) (mem : model) (al : alarmset) : abs_state :=
  match cmp_of op with
  | Some c =>
      if arith_ok op (typeof a1) (typeof a2) then
        match classify_binarith (typeof a1) (typeof a2) with
        | bin_case_i s =>
            red_sides ax tm mem al is_int32 (Tint I32 s noattr) (sgb s)
              (if b then c else negate_comparison c) a1 a2
        | bin_case_l s =>
            red_sides ax tm mem al is_long (Tlong s noattr) (sgb s)
              (if b then c else negate_comparison c) a1 a2
        | bin_case_f =>
            red_sides_g ax tm mem al is_f64 (Tfloat F64 noattr)
              (bwf64 b c) (bwf64 b (swap_comparison c)) a1 a2
        | bin_case_s =>
            red_sides_g ax tm mem al is_f32 (Tfloat F32 noattr)
              (bwf32 b c) (bwf32 b (swap_comparison c)) a1 a2
        | _ => ASState tm mem al
        end
      else ASState tm mem al
  | None => ASState tm mem al
  end.

Fixpoint ev_red (ax : actx) (b : bool) (a : expr) (tm : temp_map) (mem : model)
    (al : alarmset) {struct a} : abs_state :=
  match a with
  | Etempvar id ty =>
      match classify_bool ty with
      | bool_case_i =>
          red_temp tm mem al id
            (fun _ cv =>
               bw (if b then CvalTypes.CNe else CvalTypes.CEq) cv (inj 0))
      | bool_case_l =>
          (* a [long] temporary may hold a pointer, which is "true" *)
          red_temp tm mem al id
            (fun _ cv =>
               if b then
                 if in_rng None None cv then bw CvalTypes.CNe cv (inj 0) else cv
               else bw CvalTypes.CEq cv (inj 0))
      | _ => ASState tm mem al
      end
  | Eunop op a1 _ =>
      match op with
      | Onotbool => ev_red ax (negb b) a1 tm mem al
      | _ => ASState tm mem al
      end
  | Ebinop op a1 a2 _ => red_cmp ax b op a1 a2 tm mem al
  | _ => ASState tm mem al
  end.

Lemma red_sides_sound :
  forall ge ax e le m tm mem al isty tc sg c' a1 a2 v1 v2 v1' v2' z1 z2,
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  eval_expr ge e le m a1 v1 -> eval_expr ge e le m a2 v2 ->
  v1 <> Vundef -> v2 <> Vundef ->
  sem_cast v1 (typeof a1) tc m = Some v1' ->
  sem_cast v2 (typeof a2) tc m = Some v2' ->
  sg_of_type tc = sg ->
  zval sg v1' = Some z1 -> zval sg v2' = Some z2 ->
  (forall t v v', isty t = true -> sem_cast v t tc m = Some v' ->
                  zval sg v' <> None -> v = v') ->
  CvalTypes.eval_crel (CvalCompCertBridge.cc_to_crel c') z1 z2 ->
  wf_state ax (red_sides ax tm mem al isty tc sg c' a1 a2) /\
  gamma_state ax (red_sides ax tm mem al isty tc sg c' a1 a2) (mk_conc e le m).
Proof.
  intros ge ax e le m tm mem al isty tc sg c' a1 a2 v1 v2 v1' v2' z1 z2
    Wax Wst Hctx Gst Ev1 Ev2 D1 D2 C1 C2 Hsg Z1 Z2 Hty Hrel.
  assert (Triv : wf_state ax (ASState tm mem al) /\
                 gamma_state ax (ASState tm mem al) (mk_conc e le m))
    by (split; assumption).
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  destruct (ev_i_sound ge ax 0 tm mem e le m Wax Wt Wm Hctx Gt Gm) as [Sound _].
  pose proof (Sound _ _ Ev1) as [R1 _]. pose proof (Sound _ _ Ev2) as [R2 _].
  pose proof (rsound_strong _ _ _ _ R1 D1) as G1.
  pose proof (rsound_strong _ _ _ _ R2 D2) as G2.
  pose proof (abs_cast_sound _ _ _ _ _ _ (proj1 R1) G1 C1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ (proj1 R2) G2 C2) as X2.
  rewrite Hsg in X1, X2.
  apply (proj1 (gcc_zval _ _ _ _ Z1)) in X1.
  apply (proj1 (gcc_zval _ _ _ _ Z2)) in X2.
  unfold red_sides.
  destruct (as_temp a1) as [[id t1]|] eqn:A1.
  - apply as_temp_inv in A1. subst a1. destruct (isty t1) eqn:I1; [|exact Triv].
    cbn [typeof] in C1.
    assert (v1 = v1') by (eapply Hty; eauto; rewrite Z1; discriminate). subst v1'.
    apply eval_tempvar_inv in Ev1.
    eapply red_temp_sound; eauto.
    intros s cv Wcv Gcv. destruct (Bool.eqb s sg) eqn:B; [|split; assumption].
    apply eqb_prop in B. subst s.
    assert (Wc : wfc (abs_cast (typeof a2) tc (fst (fst (ev_i ax 0 tm mem a2)))))
      by (apply abs_cast_wf; exact (proj1 R2)).
    split; [apply bw_wf; assumption|].
    apply (proj2 (gcc_zval _ _ _ _ Z1)).
    eapply bw_g; [exact Wcv | exact Wc | | exact X2 | exact Hrel].
    apply (proj1 (gcc_zval _ _ _ _ Z1)). exact Gcv.
  - destruct (as_temp a2) as [[id t2]|] eqn:A2; [|exact Triv].
    apply as_temp_inv in A2. subst a2. destruct (isty t2) eqn:I2; [|exact Triv].
    cbn [typeof] in C2.
    assert (v2 = v2') by (eapply Hty; eauto; rewrite Z2; discriminate). subst v2'.
    apply eval_tempvar_inv in Ev2.
    eapply red_temp_sound; eauto.
    intros s cv Wcv Gcv. destruct (Bool.eqb s sg) eqn:B; [|split; assumption].
    apply eqb_prop in B. subst s.
    assert (Wc : wfc (abs_cast (typeof a1) tc (fst (fst (ev_i ax 0 tm mem a1)))))
      by (apply abs_cast_wf; exact (proj1 R1)).
    split; [apply bw_wf; assumption|].
    apply (proj2 (gcc_zval _ _ _ _ Z2)).
    eapply bw_g; [exact Wcv | exact Wc | | exact X1 | apply crel_swap; exact Hrel].
    apply (proj1 (gcc_zval _ _ _ _ Z2)). exact Gcv.
Qed.

Lemma cast_i32_id : forall s m t v v',
  is_int32 t = true -> sem_cast v t (Tint I32 s noattr) m = Some v' ->
  zval (sgb s) v' <> None -> v = v'.
Proof.
  intros s m t v v' Ht H _. destruct t; try discriminate Ht.
  destruct i; try discriminate Ht.
  unfold sem_cast in H. simpl in H.
  destruct v; try discriminate H. inversion H. reflexivity.
Qed.

Lemma cast_long_id : forall s m t v v',
  is_long t = true -> sem_cast v t (Tlong s noattr) m = Some v' ->
  zval (sgb s) v' <> None -> v = v'.
Proof.
  intros s m t v v' Ht H _. destruct t; try discriminate Ht.
  unfold sem_cast in H. simpl in H.
  destruct v; try discriminate H; inversion H; reflexivity.
Qed.

Lemma red_cmp_sound : forall ge ax e le m tm mem al b op a1 a2 ty v1 v2 v,
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  eval_expr ge e le m a1 v1 -> eval_expr ge e le m a2 v2 ->
  sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v ->
  bool_val v ty m = Some b ->
  wf_state ax (red_cmp ax b op a1 a2 tm mem al) /\
  gamma_state ax (red_cmp ax b op a1 a2 tm mem al) (mk_conc e le m).
Proof.
  intros ge ax e le m tm mem al b op a1 a2 ty v1 v2 v
    Wax Wst Hctx Gst Ev1 Ev2 Hs Hb.
  assert (Triv : wf_state ax (ASState tm mem al) /\
                 gamma_state ax (ASState tm mem al) (mk_conc e le m))
    by (split; assumption).
  unfold red_cmp.
  destruct (cmp_of op) as [c|] eqn:Co; [|exact Triv].
  destruct (arith_ok op (typeof a1) (typeof a2)) eqn:A; [|exact Triv].
  destruct (sem_binop_args_def _ _ _ _ _ _ _ _ Hs) as [D1 D2].
  destruct (classify_binarith (typeof a1) (typeof a2)) as [s | s | | | ] eqn:C;
    try exact Triv.
  - destruct (binop_int_inv _ _ _ _ _ _ _ _ _ A C Hs) as (n1 & n2 & E1 & E2 & E).
    assert (Hv : v = Val.of_bool
                       (CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c)
                          (rd32 (sgb s) n1) (rd32 (sgb s) n2))).
    { rewrite <- cmp_rd.
      destruct op; try discriminate Co; inversion Co; subst c;
        unfold sem_i32 in E; injection E as <-; reflexivity. }
    subst v. apply bool_val_of_bool in Hb.
    eapply (red_sides_sound ge ax e le m tm mem al is_int32 (Tint I32 s noattr)
              (sgb s) _ a1 a2 v1 v2 (Vint n1) (Vint n2) _ _
              Wax Wst Hctx Gst Ev1 Ev2 D1 D2 E1 E2 (sg_tint _ _ _)
              eq_refl eq_refl (cast_i32_id s m)).
    apply crel_of_bool. symmetry. exact Hb.
  - destruct (binop_long_inv _ _ _ _ _ _ _ _ _ A C Hs) as (n1 & n2 & E1 & E2 & E).
    assert (Hv : v = Val.of_bool
                       (CvalTypes.eval_crel_bool (CvalCompCertBridge.cc_to_crel c)
                          (rd64 (sgb s) n1) (rd64 (sgb s) n2))).
    { rewrite <- cmp_rd64.
      destruct op; try discriminate Co; inversion Co; subst c;
        unfold sem_i64 in E; injection E as <-; reflexivity. }
    subst v. apply bool_val_of_bool in Hb.
    eapply (red_sides_sound ge ax e le m tm mem al is_long (Tlong s noattr)
              (sgb s) _ a1 a2 v1 v2 (Vlong n1) (Vlong n2) _ _
              Wax Wst Hctx Gst Ev1 Ev2 D1 D2 E1 E2 (sg_tlong _ _)
              eq_refl eq_refl (cast_long_id s m)).
    apply crel_of_bool. symmetry. exact Hb.
  - destruct (binop_f_inv _ _ _ _ _ _ _ _ A C Hs) as (n1 & n2 & E1 & E2 & E).
    assert (Hv : v = Val.of_bool (Float.cmp c n1 n2)).
    { destruct op; try discriminate Co; inversion Co; subst c;
        cbn [sem_f64] in E; injection E as <-; reflexivity. }
    subst v. apply bool_val_of_bool in Hb.
    eapply (red_sides_g_sound ge ax e le m tm mem al is_f64 (Tfloat F64 noattr)
              _ _ a1 a2 v1 v2 (Vfloat n1) (Vfloat n2)
              Wax Wst Hctx Gst Ev1 Ev2 D1 D2 E1 E2 (cast_f64_id m)).
    + intros s cv o Wcv Wo Gc Go.
      eapply bwf64_ok; [exact Wcv | exact Wo | exact Gc | exact Go | symmetry; exact Hb].
    + intros s cv o Wcv Wo Gc Go.
      eapply bwf64_ok; [exact Wcv | exact Wo | exact Gc | exact Go |].
      rewrite Float.cmp_swap. symmetry. exact Hb.
  - destruct (binop_s_inv _ _ _ _ _ _ _ _ A C Hs) as (n1 & n2 & E1 & E2 & E).
    assert (Hv : v = Val.of_bool (Float32.cmp c n1 n2)).
    { destruct op; try discriminate Co; inversion Co; subst c;
        cbn [sem_f32] in E; injection E as <-; reflexivity. }
    subst v. apply bool_val_of_bool in Hb.
    eapply (red_sides_g_sound ge ax e le m tm mem al is_f32 (Tfloat F32 noattr)
              _ _ a1 a2 v1 v2 (Vsingle n1) (Vsingle n2)
              Wax Wst Hctx Gst Ev1 Ev2 D1 D2 E1 E2 (cast_f32_id m)).
    + intros s cv o Wcv Wo Gc Go.
      eapply bwf32_ok; [exact Wcv | exact Wo | exact Gc | exact Go | symmetry; exact Hb].
    + intros s cv o Wcv Wo Gc Go.
      eapply bwf32_ok; [exact Wcv | exact Wo | exact Gc | exact Go |].
      rewrite Float32.cmp_swap. symmetry. exact Hb.
Qed.

Lemma ev_red_sound : forall a ge ax e le m tm mem al v b,
  wf_actx ax -> wf_state ax (ASState tm mem al) -> ctx_ok ge ax e ->
  gamma_state ax (ASState tm mem al) (mk_conc e le m) ->
  eval_expr ge e le m a v ->
  bool_val v (typeof a) m = Some b ->
  wf_state ax (ev_red ax b a tm mem al) /\
  gamma_state ax (ev_red ax b a tm mem al) (mk_conc e le m).
Proof.
  induction a as [ ci cty | cf cty | cf cty | ci cty | vid vty | id0 t0
                 | a IHa dty | a IHa aty | u a IHa uty
                 | bo a1 IHa1 a2 IHa2 bty | a IHa cty | a IHa fid fty
                 | sty1 sty | sty1 sty ];
    intros ge ax e le m tm mem al v b Wax Wst Hctx Gst Ev Hb;
    cbn [ev_red]; try (split; assumption).
  - (* Etempvar *)
    cbn [typeof] in Hb.
    destruct (classify_bool t0) eqn:Cb; try (split; assumption).
    + apply eval_tempvar_inv in Ev.
      unfold bool_val in Hb. rewrite Cb in Hb.
      destruct v as [| i0 | | | | ]; simpl in Hb; try discriminate Hb.
      injection Hb as <-.
      eapply red_temp_sound; eauto.
      intros s cv Wcv Gcv. split; [apply bw_wf; [exact Wcv | apply inj_wf]|].
      rewrite gcc_vint in *.
      eapply bw_g; [exact Wcv | apply inj_wf | exact Gcv | apply inj_g |].
      destruct (Int.eq i0 Int.zero) eqn:Ez; cbn [negb].
      * apply Int.same_if_eq in Ez. subst. rewrite rd32_zero. reflexivity.
      * apply (int_eq_false_rd s). exact Ez.
    + apply eval_tempvar_inv in Ev.
      unfold bool_val in Hb. rewrite Cb in Hb.
      destruct v as [| | i0 | | | b0 o0 ]; simpl in Hb; try discriminate Hb.
      * injection Hb as <-.
        eapply red_temp_sound; eauto.
        intros s cv Wcv Gcv.
        destruct (Int64.eq i0 Int64.zero) eqn:Ez; cbn [negb].
        -- split; [apply bw_wf; [exact Wcv | apply inj_wf]|].
           rewrite gcc_vlong in *.
           eapply bw_g; [exact Wcv | apply inj_wf | exact Gcv | apply inj_g |].
           apply Int64.same_if_eq in Ez. subst. rewrite rd64_zero. reflexivity.
        -- destruct (in_rng None None cv); [|split; assumption].
           split; [apply bw_wf; [exact Wcv | apply inj_wf]|].
           rewrite gcc_vlong in *.
           eapply bw_g; [exact Wcv | apply inj_wf | exact Gcv | apply inj_g |].
           apply (int64_eq_false_rd s). exact Ez.
      * destruct (Mem.weak_valid_pointer m b0 (Ptrofs.unsigned o0));
          try discriminate Hb.
        injection Hb as <-.
        eapply red_temp_sound; eauto.
        intros s cv Wcv Gcv.
        destruct (in_rng None None cv) eqn:R; [|split; assumption].
        exfalso. exact (in_rng_not_ptr None None cv s b0 o0 I Wcv R Gcv).
  - (* Eunop *)
    destruct u; try (split; assumption).
    inversion Ev; subst;
      [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion X end].
    match goal with X : sem_unary_operation _ _ _ _ = Some _ |- _ =>
      unfold sem_unary_operation, sem_notbool in X; rename X into Hs end.
    destruct (bool_val v1 (typeof a) m) as [b1|] eqn:B1; [|discriminate Hs].
    simpl in Hs. injection Hs as <-. cbn [typeof] in Hb.
    apply bool_val_of_bool in Hb. subst b.
    eapply IHa; eauto. rewrite B1. rewrite negb_involutive. reflexivity.
  - (* Ebinop *)
    inversion Ev; subst;
      [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion X end].
    eapply red_cmp_sound; eauto.
Qed.

(** ========================================================================= *)
(** Section 9: The [eval_ops] instance and its soundness                      *)
(** ========================================================================= *)

Definition engine_ev_expr (ax : actx) (site : Z) (a : expr) (st : abs_state)
    : acv * alarmset :=
  match st with
  | ASBottom => (ctop, as_none)
  | ASState tm mem _ =>
      (fst (fst (ev_i ax site tm mem a)),
       al_merge
         (al1 AKInitialization site
            (if snd (fst (ev_i ax site tm mem a)) then STTrue else STUnknown))
         (snd (ev_i ax site tm mem a)))
  end.

Definition engine_ev_lvalue (ax : actx) (site : Z) (a : expr) (st : abs_state)
    : location * alarmset :=
  match st with
  | ASBottom => (LocationsSpec.loc_top, as_none)
  | ASState tm mem _ =>
      ({| loc_addr :=
            LocationsSpec.ab_of_bytes
              (addr_of_cval (fst (lv_ptr ax (ev_i ax site tm mem) a)));
          loc_size := SValue (8 * sizeof (ax_cenv ax) (typeof a)) |},
       snd (lv_ptr ax (ev_i ax site tm mem) a))
  end.

Definition engine_ev_cast (ax : actx) (site : Z) (t1 t2 : type) (cv : acv)
    : acv * alarmset :=
  (abs_cast t1 t2 cv, cast_alarms site t1 t2).

Definition engine_ev_reduce (ax : actx) (b : bool) (a : expr) (st : abs_state)
    : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem al => ev_red ax b a tm mem al
  end.

Definition engine_eval_ops : eval_ops :=
  mk_eval_ops engine_ev_expr engine_ev_lvalue engine_ev_cast engine_ev_reduce.

Theorem engine_ev_expr_sound : ev_expr_sound engine_eval_ops.
Proof.
  intros ge ax site st e le m a v Wax Wst Hctx Gst Ev.
  destruct st as [| tm mem al]; [contradiction|].
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  destruct (ev_i_sound ge ax site tm mem e le m Wax Wt Wm Hctx Gt Gm) as [S _].
  destruct (S _ _ Ev) as [R Wa].
  cbn [ev_expr engine_eval_ops engine_ev_expr fst snd].
  split; [exact (proj1 R)|]. split.
  - apply al_merge_wf; [apply al1_wf | exact Wa].
  - eapply rsound_weak; exact R.
Qed.

Theorem engine_ev_expr_defined : ev_expr_defined engine_eval_ops.
Proof.
  intros ge ax site st e le m a v Wax Wst Hctx Gst Ev Hf.
  destruct st as [| tm mem al]; [contradiction|].
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  destruct (ev_i_sound ge ax site tm mem e le m Wax Wt Wm Hctx Gt Gm) as [S _].
  destruct (S _ _ Ev) as [[W G] Wa].
  cbn [ev_expr engine_eval_ops engine_ev_expr fst snd] in Hf.
  apply al_merge_true in Hf; [|apply al1_wf | exact Wa].
  destruct Hf as [Hf _]. rewrite al1_find in Hf.
  destruct (snd (fst (ev_i ax site tm mem a))); [|discriminate Hf].
  eapply gcc_def; eauto.
Qed.

Theorem engine_ev_lvalue_sound : ev_lvalue_sound engine_eval_ops.
Proof.
  intros ge ax site st e le m a blk ofs bf Wax Wst Hctx Gst Ev.
  destruct st as [| tm mem al]; [contradiction|].
  pose proof Wst as (Wt & Wm & Wal). pose proof Gst as (Gt & Gm).
  destruct (ev_i_sound ge ax site tm mem e le m Wax Wt Wm Hctx Gt Gm) as [_ S].
  destruct (S _ _ _ _ Ev) as (W & Wa & G & _).
  cbn [ev_lvalue engine_eval_ops engine_ev_lvalue fst snd].
  split; [|split; [exact Wa|]].
  - split; cbn [loc_addr loc_size].
    + apply LocationsSpec.ab_of_bytes_wf. apply addr_of_cval_wf. exact W.
    + pose proof (sizeof_pos (ax_cenv ax) (typeof a)). lia.
  - unfold gamma_loc. cbn [loc_addr].
    apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ (addr_of_cval_wf _ W))).
    apply addr_of_cval_sound; assumption.
Qed.

Theorem engine_ev_cast_sound : ev_cast_sound engine_eval_ops.
Proof.
  intros ax site t1 t2 cv v v' m Wax W G Hc.
  cbn [ev_cast engine_eval_ops engine_ev_cast fst snd].
  split; [apply abs_cast_wf; exact W|]. split; [apply cast_alarms_wf|].
  destruct G as [-> | G].
  - left. eapply sem_cast_undef; eauto.
  - right. eapply abs_cast_sound; eauto.
Qed.

Theorem engine_ev_reduce_sound : ev_reduce_sound engine_eval_ops.
Proof.
  intros ge ax st e le m a v b Wax Wst Hctx Gst Ev Hb.
  destruct st as [| tm mem al]; [contradiction|].
  cbn [ev_reduce engine_eval_ops engine_ev_reduce].
  eapply ev_red_sound; eauto.
Qed.

Theorem engine_eval_ops_sound : eval_ops_sound engine_eval_ops.
Proof.
  split; [exact engine_ev_expr_sound|].
  split; [exact engine_ev_lvalue_sound|].
  split; [exact engine_ev_cast_sound|].
  split; [exact engine_ev_reduce_sound | exact engine_ev_expr_defined].
Qed.

(** ========================================================================= *)
(** Section 10: Progress (no alarm implies no undefined behaviour)            *)
(** ========================================================================= *)

Lemma binarith_i_intro : forall si sl sf ss v1 t1 v2 t2 m sg n1 n2,
  classify_binarith t1 t2 = bin_case_i sg ->
  sem_cast v1 t1 (Tint I32 sg noattr) m = Some (Vint n1) ->
  sem_cast v2 t2 (Tint I32 sg noattr) m = Some (Vint n2) ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = si sg n1 n2.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m sg n1 n2 C E1 E2.
  unfold sem_binarith. cbv zeta. rewrite C. cbn [binarith_type].
  rewrite E1, E2. reflexivity.
Qed.

Lemma binarith_l_intro : forall si sl sf ss v1 t1 v2 t2 m sg n1 n2,
  classify_binarith t1 t2 = bin_case_l sg ->
  sem_cast v1 t1 (Tlong sg noattr) m = Some (Vlong n1) ->
  sem_cast v2 t2 (Tlong sg noattr) m = Some (Vlong n2) ->
  sem_binarith si sl sf ss v1 t1 v2 t2 m = sl sg n1 n2.
Proof.
  intros si sl sf ss v1 t1 v2 t2 m sg n1 n2 C E1 E2.
  unfold sem_binarith. cbv zeta. rewrite C. cbn [binarith_type].
  rewrite E1, E2. reflexivity.
Qed.

Ltac unf_sem_goal :=
  try unfold sem_add; try unfold sem_sub; try unfold sem_mul;
  try unfold sem_div; try unfold sem_mod; try unfold sem_and;
  try unfold sem_or; try unfold sem_xor; try unfold sem_cmp.

Lemma binop_int_intro : forall ce op v1 t1 v2 t2 m sg n1 n2 v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_i sg ->
  sem_cast v1 t1 (Tint I32 sg noattr) m = Some (Vint n1) ->
  sem_cast v2 t2 (Tint I32 sg noattr) m = Some (Vint n2) ->
  sem_i32 op sg n1 n2 = Some v ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m sg n1 n2 v A C E1 E2 R.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation;
    try discriminate A; unf_sem_goal;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    rewrite (binarith_i_intro _ _ _ _ _ _ _ _ _ _ _ _ C E1 E2); exact R.
Qed.

Lemma binop_long_intro : forall ce op v1 t1 v2 t2 m sg n1 n2 v,
  arith_ok op t1 t2 = true -> classify_binarith t1 t2 = bin_case_l sg ->
  sem_cast v1 t1 (Tlong sg noattr) m = Some (Vlong n1) ->
  sem_cast v2 t2 (Tlong sg noattr) m = Some (Vlong n2) ->
  sem_i64 op sg n1 n2 = Some v ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v.
Proof.
  intros ce op v1 t1 v2 t2 m sg n1 n2 v A C E1 E2 R.
  destruct op; unfold arith_ok in A; unfold sem_binary_operation;
    try discriminate A; unf_sem_goal;
    repeat match type of A with
           | context [match ?x with _ => _ end] => destruct x; try discriminate A
           end;
    rewrite (binarith_l_intro _ _ _ _ _ _ _ _ _ _ _ _ C E1 E2); exact R.
Qed.

Lemma nz_true : forall c z,
  wfc c -> nz_status c = STTrue -> gcv c (CCInt z) -> z <> 0.
Proof.
  intros c z W H G. unfold nz_status in H.
  pose proof (CvalForwardBackward.assume_non_zero_sound engine_sc c sc_ge0 W) as S.
  destruct (CvalForwardBackward.assume_non_zero engine_sc c); try discriminate H.
  exact (S _ G).
Qed.

Lemma st_bounded : forall lo hi c z,
  wfc c -> bounded_status lo hi c = STTrue ->
  gcv c (CCInt z) -> lo <= z <= hi.
Proof.
  intros lo hi c z W H G. unfold bounded_status in H.
  destruct (Z.ltb_spec hi lo) as [|L]; [discriminate H|].
  destruct (in_rng (Some lo) (Some hi) c) eqn:E.
  - exact (in_rng_sound (Some lo) (Some hi) c z L W E G).
  - destruct (in_rng (Some (hi + 1)) None c || in_rng None (Some (lo - 1)) c);
      discriminate H.
Qed.

(** [STFalse] is emitted only when the property surely fails. *)
Lemma st_bounded_false : forall lo hi c z,
  wfc c -> bounded_status lo hi c = STFalse ->
  gcv c (CCInt z) -> ~ (lo <= z <= hi).
Proof.
  intros lo hi c z W H G. unfold bounded_status in H.
  destruct (Z.ltb_spec hi lo) as [|L]; [discriminate H|].
  destruct (in_rng (Some lo) (Some hi) c); [discriminate H|].
  destruct (in_rng (Some (hi + 1)) None c) eqn:E1.
  - pose proof (in_rng_sound (Some (hi + 1)) None c z I W E1 G) as [B _].
    cbn in B. lia.
  - destruct (in_rng None (Some (lo - 1)) c) eqn:E2; [|discriminate H].
    pose proof (in_rng_sound None (Some (lo - 1)) c z I W E2 G) as [_ B].
    cbn in B. lia.
Qed.

Lemma ovf_div_true : forall w c1 c2 z1 z2,
  wfc c1 -> wfc c2 -> div_ovf_status w c1 c2 = STTrue ->
  gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) -> ~ (z1 = min_s w /\ z2 = -1).
Proof.
  intros w c1 c2 z1 z2 W1 W2 H G1 G2 [E1 E2]. subst.
  unfold div_ovf_status in H.
  destruct (in_rng (Some (min_s w + 1)) None c1) eqn:A.
  { pose proof (in_rng_sound (Some (min_s w + 1)) None _ _ I W1 A G1) as [B _]. cbn in B. lia. }
  destruct (in_rng (Some 0) None c2) eqn:A2.
  { pose proof (in_rng_sound (Some 0) None _ _ I W2 A2 G2) as [B _]. cbn in B. lia. }
  destruct (in_rng None (Some (-2)) c2) eqn:A3; [|discriminate H].
  pose proof (in_rng_sound None (Some (-2)) _ _ I W2 A3 G2) as [_ B]. cbn in B. lia.
Qed.

Lemma ovf_math_wf : forall op c1 c2, wfc c1 -> wfc c2 -> wfc (ovf_math op c1 c2).
Proof.
  intros op c1 c2 W1 W2. unfold ovf_math.
  destruct op; auto using CvalPointerArith.cv_add_untyped_wf, CvalPointerArith.cv_mul_wf.
Qed.

Lemma ovf_math_g : forall op c1 c2 z1 z2,
  wfc c1 -> wfc c2 -> gcv c1 (CCInt z1) -> gcv c2 (CCInt z2) ->
  gcv (ovf_math op c1 c2) (CCInt (zmath op z1 z2)).
Proof.
  intros op c1 c2 z1 z2 W1 W2 G1 G2.
  assert (M : gcv (CvalPointerArith.cv_mul c1 c2) (CCInt (z1 * z2)))
    by (eapply CvalPointerArith.cv_mul_sound_int; eassumption).
  destruct op; unfold ovf_math, zmath; try exact M.
  - replace (z1 + z2) with (z1 + 1 * z2) by lia.
    eapply CvalPointerArith.cv_add_untyped_sound_int; eassumption.
  - replace (z1 - z2) with (z1 + -1 * z2) by lia.
    eapply CvalPointerArith.cv_add_untyped_sound_int; eassumption.
Qed.

(** Integer division and remainder at type [int]: when the division-by-zero
    and overflow alarms are both [STTrue], the Clight operation is defined. *)
Theorem ev_progress_div_int : forall ce site op t1 t2 c1 c2 v1 v2 m sg n1 n2,
  op = Odiv \/ op = Omod ->
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  classify_binarith t1 t2 = bin_case_i sg ->
  sem_cast v1 t1 (Tint I32 sg noattr) m = Some (Vint n1) ->
  sem_cast v2 t2 (Tint I32 sg noattr) m = Some (Vint n2) ->
  as_find (alarm_key AKDivisionByZero site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  as_find (alarm_key AKSignedOverflow site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  exists v, sem_binary_operation ce op v1 t1 v2 t2 m = Some v.
Proof.
  intros ce site op t1 t2 c1 c2 v1 v2 m sg n1 n2 Hop W1 W2 G1 G2 C E1 E2 Hz Ho.
  assert (A : arith_ok op t1 t2 = true) by (destruct Hop as [-> | ->]; reflexivity).
  unfold binop_alarms in Hz, Ho. rewrite A, C in Hz, Ho.
  pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
  rewrite sg_tint in X1, X2. rewrite gcc_vint in X1, X2.
  pose proof (abs_cast_wf t1 (Tint I32 sg noattr) c1 W1) as W1'.
  pose proof (abs_cast_wf t2 (Tint I32 sg noattr) c2 W2) as W2'.
  set (c1' := abs_cast t1 (Tint I32 sg noattr) c1) in *.
  set (c2' := abs_cast t2 (Tint I32 sg noattr) c2) in *.
  set (ovp := match sg with
              | Signed => al1 AKSignedOverflow site (div_ovf_status 32 c1' c2')
              | Unsigned => as_none
              end).
  assert (AA : arith_alarms 32 sg site op c1' c2' =
               al_merge (al1 AKDivisionByZero site (nz_status c2')) ovp)
    by (destruct Hop as [-> | ->]; reflexivity).
  rewrite AA in Hz, Ho.
  assert (Wb : wf_alarmset ovp) by (unfold ovp; destruct sg; auto using al1_wf, as_none_wf).
  apply al_merge_true in Hz; [|apply al1_wf | exact Wb].
  apply al_merge_true in Ho; [|apply al1_wf | exact Wb].
  destruct Hz as [Hz _]. destruct Ho as [_ Ho]. rewrite al1_find in Hz.
  pose proof (nz_true _ _ W2' Hz X2) as NZ.
  assert (EZ : Int.eq n2 Int.zero = false).
  { destruct (Int.eq n2 Int.zero) eqn:E; [|reflexivity].
    apply Int.same_if_eq in E. subst n2. rewrite rd32_zero in NZ. congruence. }
  assert (R : exists v, sem_i32 op sg n1 n2 = Some v).
  { unfold ovp in Ho. destruct sg.
    - rewrite al1_find in Ho.
      pose proof (ovf_div_true 32 _ _ _ _ W1' W2' Ho X1 X2) as NO.
      assert (EO : Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone = false).
      { destruct (Int.eq n1 (Int.repr Int.min_signed)) eqn:Ea; [|reflexivity].
        destruct (Int.eq n2 Int.mone) eqn:Eb; [|reflexivity].
        exfalso. apply NO. apply Int.same_if_eq in Ea. apply Int.same_if_eq in Eb.
        subst. split; vm_compute; reflexivity. }
      destruct Hop as [-> | ->]; unfold sem_i32; rewrite EZ, EO; simpl; eauto.
    - destruct Hop as [-> | ->]; unfold sem_i32; rewrite EZ; eauto. }
  destruct R as [v R]. exists v. eapply binop_int_intro; eauto.
Qed.

(** Integer division and remainder at type [long]. *)
Theorem ev_progress_div_long : forall ce site op t1 t2 c1 c2 v1 v2 m sg n1 n2,
  op = Odiv \/ op = Omod ->
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  classify_binarith t1 t2 = bin_case_l sg ->
  sem_cast v1 t1 (Tlong sg noattr) m = Some (Vlong n1) ->
  sem_cast v2 t2 (Tlong sg noattr) m = Some (Vlong n2) ->
  as_find (alarm_key AKDivisionByZero site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  as_find (alarm_key AKSignedOverflow site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  exists v, sem_binary_operation ce op v1 t1 v2 t2 m = Some v.
Proof.
  intros ce site op t1 t2 c1 c2 v1 v2 m sg n1 n2 Hop W1 W2 G1 G2 C E1 E2 Hz Ho.
  assert (A : arith_ok op t1 t2 = true) by (destruct Hop as [-> | ->]; reflexivity).
  unfold binop_alarms in Hz, Ho. rewrite A, C in Hz, Ho.
  pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
  rewrite sg_tlong in X1, X2. rewrite gcc_vlong in X1, X2.
  pose proof (abs_cast_wf t1 (Tlong sg noattr) c1 W1) as W1'.
  pose proof (abs_cast_wf t2 (Tlong sg noattr) c2 W2) as W2'.
  set (c1' := abs_cast t1 (Tlong sg noattr) c1) in *.
  set (c2' := abs_cast t2 (Tlong sg noattr) c2) in *.
  set (ovp := match sg with
              | Signed => al1 AKSignedOverflow site (div_ovf_status 64 c1' c2')
              | Unsigned => as_none
              end).
  assert (AA : arith_alarms 64 sg site op c1' c2' =
               al_merge (al1 AKDivisionByZero site (nz_status c2')) ovp)
    by (destruct Hop as [-> | ->]; reflexivity).
  rewrite AA in Hz, Ho.
  assert (Wb : wf_alarmset ovp) by (unfold ovp; destruct sg; auto using al1_wf, as_none_wf).
  apply al_merge_true in Hz; [|apply al1_wf | exact Wb].
  apply al_merge_true in Ho; [|apply al1_wf | exact Wb].
  destruct Hz as [Hz _]. destruct Ho as [_ Ho]. rewrite al1_find in Hz.
  pose proof (nz_true _ _ W2' Hz X2) as NZ.
  assert (EZ : Int64.eq n2 Int64.zero = false).
  { destruct (Int64.eq n2 Int64.zero) eqn:E; [|reflexivity].
    apply Int64.same_if_eq in E. subst n2. rewrite rd64_zero in NZ. congruence. }
  assert (R : exists v, sem_i64 op sg n1 n2 = Some v).
  { unfold ovp in Ho. destruct sg.
    - rewrite al1_find in Ho.
      pose proof (ovf_div_true 64 _ _ _ _ W1' W2' Ho X1 X2) as NO.
      assert (EO : Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone = false).
      { destruct (Int64.eq n1 (Int64.repr Int64.min_signed)) eqn:Ea; [|reflexivity].
        destruct (Int64.eq n2 Int64.mone) eqn:Eb; [|reflexivity].
        exfalso. apply NO. apply Int64.same_if_eq in Ea. apply Int64.same_if_eq in Eb.
        subst. split; vm_compute; reflexivity. }
      destruct Hop as [-> | ->]; unfold sem_i64; rewrite EZ, EO; simpl; eauto.
    - destruct Hop as [-> | ->]; unfold sem_i64; rewrite EZ; eauto. }
  destruct R as [v R]. exists v. eapply binop_long_intro; eauto.
Qed.

(** Shifts: when the shift alarm is [STTrue], the Clight shift is defined. *)
Theorem ev_progress_shift_int : forall ce site op t1 t2 c1 c2 i1 i2 m sg,
  op = Oshl \/ op = Oshr ->
  wfc c2 -> gcc (sg_of_type t2) c2 (Vint i2) ->
  classify_shift t1 t2 = shift_case_ii sg ->
  as_find (alarm_key AKShift site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  exists v, sem_binary_operation ce op (Vint i1) t1 (Vint i2) t2 m = Some v.
Proof.
  intros ce site op t1 t2 c1 c2 i1 i2 m sg Hop W2 G2 Cs Hf.
  assert (A : arith_ok op t1 t2 = false) by (destruct Hop as [-> | ->]; reflexivity).
  unfold binop_alarms in Hf. rewrite A in Hf.
  assert (Hf' : as_find (alarm_key AKShift site) (shift_alarms site t1 t2 c2) = STTrue)
    by (destruct Hop as [-> | ->];
        [exact (proj1 (al_merge_true _ _ _ (shift_alarms_wf _ _ _ _)
                         (shl_neg_alarms_wf _ _ _ _) Hf))
        | exact Hf]).
  unfold shift_alarms in Hf'. rewrite Cs in Hf'. rewrite al1_find in Hf'.
  pose proof (rr32 _ false _ _ W2 G2) as X. rewrite gcc_vint in X.
  unfold shift_status in Hf'.
  pose proof (st_bounded _ _ _ _ (rr_wf _ _ _ _ W2) Hf' X) as B.
  assert (L : Int.ltu i2 Int.iwordsize = true).
  { unfold Int.ltu.
    destruct (zlt (Int.unsigned i2) (Int.unsigned Int.iwordsize)) as [|N]; [reflexivity|].
    exfalso. change (Int.unsigned Int.iwordsize) with 32 in N. unfold rd32 in B. lia. }
  destruct Hop as [-> | ->]; unfold sem_binary_operation;
    try unfold sem_shl; try unfold sem_shr; unfold sem_shift;
    rewrite Cs, L; eauto.
Qed.

Theorem ev_progress_shift_long : forall ce site op t1 t2 c1 c2 i1 i2 m sg,
  op = Oshl \/ op = Oshr ->
  wfc c2 -> gcc (sg_of_type t2) c2 (Vlong i2) ->
  classify_shift t1 t2 = shift_case_ll sg ->
  as_find (alarm_key AKShift site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  exists v, sem_binary_operation ce op (Vlong i1) t1 (Vlong i2) t2 m = Some v.
Proof.
  intros ce site op t1 t2 c1 c2 i1 i2 m sg Hop W2 G2 Cs Hf.
  assert (A : arith_ok op t1 t2 = false) by (destruct Hop as [-> | ->]; reflexivity).
  unfold binop_alarms in Hf. rewrite A in Hf.
  assert (Hf' : as_find (alarm_key AKShift site) (shift_alarms site t1 t2 c2) = STTrue)
    by (destruct Hop as [-> | ->];
        [exact (proj1 (al_merge_true _ _ _ (shift_alarms_wf _ _ _ _)
                         (shl_neg_alarms_wf _ _ _ _) Hf))
        | exact Hf]).
  unfold shift_alarms in Hf'. rewrite Cs in Hf'. rewrite al1_find in Hf'.
  pose proof (rr64 _ false _ _ W2 G2) as X. rewrite gcc_vlong in X.
  unfold shift_status in Hf'.
  pose proof (st_bounded _ _ _ _ (rr_wf _ _ _ _ W2) Hf' X) as B.
  assert (L : Int64.ltu i2 Int64.iwordsize = true).
  { unfold Int64.ltu.
    destruct (zlt (Int64.unsigned i2) (Int64.unsigned Int64.iwordsize)) as [|N];
      [reflexivity|].
    exfalso. change (Int64.unsigned Int64.iwordsize) with 64 in N. unfold rd64 in B. lia. }
  destruct Hop as [-> | ->]; unfold sem_binary_operation;
    try unfold sem_shl; try unfold sem_shr; unfold sem_shift;
    rewrite Cs, L; eauto.
Qed.

(** Signed [+ - *]: the Clight value wraps; when the overflow alarm is
    [STTrue], the mathematical result is in range. *)
Theorem ev_progress_overflow_int : forall site op t1 t2 c1 c2 v1 v2 m n1 n2,
  op = Oadd \/ op = Osub \/ op = Omul -> arith_ok op t1 t2 = true ->
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  classify_binarith t1 t2 = bin_case_i Signed ->
  sem_cast v1 t1 (Tint I32 Signed noattr) m = Some (Vint n1) ->
  sem_cast v2 t2 (Tint I32 Signed noattr) m = Some (Vint n2) ->
  as_find (alarm_key AKSignedOverflow site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  Int.min_signed <= zmath op (Int.signed n1) (Int.signed n2) <= Int.max_signed.
Proof.
  intros site op t1 t2 c1 c2 v1 v2 m n1 n2 Hop A W1 W2 G1 G2 C E1 E2 Hf.
  unfold binop_alarms in Hf. rewrite A, C in Hf.
  pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
  rewrite sg_tint in X1, X2. rewrite gcc_vint in X1, X2.
  pose proof (abs_cast_wf t1 (Tint I32 Signed noattr) c1 W1) as W1'.
  pose proof (abs_cast_wf t2 (Tint I32 Signed noattr) c2 W2) as W2'.
  set (c1' := abs_cast t1 (Tint I32 Signed noattr) c1) in *.
  set (c2' := abs_cast t2 (Tint I32 Signed noattr) c2) in *.
  assert (AA : arith_alarms 32 Signed site op c1' c2' =
               al1 AKSignedOverflow site (ovf_status 32 op c1' c2'))
    by (destruct Hop as [-> | [-> | ->]]; reflexivity).
  rewrite AA, al1_find in Hf. unfold ovf_status in Hf.
  pose proof (st_bounded _ _ _ _ (ovf_math_wf op _ _ W1' W2') Hf
                (ovf_math_g op _ _ _ _ W1' W2' X1 X2)) as B.
  exact B.
Qed.

Theorem ev_progress_overflow_long : forall site op t1 t2 c1 c2 v1 v2 m n1 n2,
  op = Oadd \/ op = Osub \/ op = Omul -> arith_ok op t1 t2 = true ->
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  classify_binarith t1 t2 = bin_case_l Signed ->
  sem_cast v1 t1 (Tlong Signed noattr) m = Some (Vlong n1) ->
  sem_cast v2 t2 (Tlong Signed noattr) m = Some (Vlong n2) ->
  as_find (alarm_key AKSignedOverflow site) (binop_alarms site op t1 t2 c1 c2) = STTrue ->
  Int64.min_signed <= zmath op (Int64.signed n1) (Int64.signed n2) <= Int64.max_signed.
Proof.
  intros site op t1 t2 c1 c2 v1 v2 m n1 n2 Hop A W1 W2 G1 G2 C E1 E2 Hf.
  unfold binop_alarms in Hf. rewrite A, C in Hf.
  pose proof (abs_cast_sound _ _ _ _ _ _ W1 G1 E1) as X1.
  pose proof (abs_cast_sound _ _ _ _ _ _ W2 G2 E2) as X2.
  rewrite sg_tlong in X1, X2. rewrite gcc_vlong in X1, X2.
  pose proof (abs_cast_wf t1 (Tlong Signed noattr) c1 W1) as W1'.
  pose proof (abs_cast_wf t2 (Tlong Signed noattr) c2 W2) as W2'.
  set (c1' := abs_cast t1 (Tlong Signed noattr) c1) in *.
  set (c2' := abs_cast t2 (Tlong Signed noattr) c2) in *.
  assert (AA : arith_alarms 64 Signed site op c1' c2' =
               al1 AKSignedOverflow site (ovf_status 64 op c1' c2'))
    by (destruct Hop as [-> | [-> | ->]]; reflexivity).
  rewrite AA, al1_find in Hf. unfold ovf_status in Hf.
  pose proof (st_bounded _ _ _ _ (ovf_math_wf op _ _ W1' W2') Hf
                (ovf_math_g op _ _ _ _ W1' W2' X1 X2)) as B.
  exact B.
Qed.

(** Memory reads: when the location is valid for reading, the CompCert load
    of an aligned access to a live block is defined. *)
Theorem ev_progress_load : forall ax p chunk m blk o cs,
  wfc p -> gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  cs_live cs (Z.pos blk) = true ->
  (align_chunk chunk | o) ->
  read_status ax p (OffsetmapCompCertBridge.size_chunk_bits chunk) = STTrue ->
  exists v, Mem.load chunk m blk o = Some v.
Proof.
  intros ax p chunk m blk o cs W G Me L Al H. unfold read_status in H.
  match type of H with (if ?x then _ else _) = _ => destruct x eqn:V end;
    [|discriminate H].
  assert (Wl : wf_loc (loc_of_ptr p (OffsetmapCompCertBridge.size_chunk_bits chunk))).
  { apply loc_of_ptr_wf; [exact W|]. destruct chunk; cbv; congruence. }
  destruct (ModelCompCertBridge.compcert_loc_is_valid_valid_access
              (ax_menv ax) m cs AKRead _ (Z.pos blk) o chunk
              (or_introl eq_refl) Me Wl V eq_refl
              (loc_of_ptr_sound _ _ _ _ W G) eq_refl L Al) as [VA _].
  apply Mem.valid_access_load. exact VA.
Qed.

(** The memory-access alarm returned by the evaluator for a 32-bit read. *)
Theorem ev_progress_read_int32 : forall ax site mem ty p al m blk o cs,
  access_mode ty = By_value Mint32 ->
  wfc p -> wf_alarmset al ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  ModelCompCertBridge.match_env (ax_menv ax) m cs ->
  cs_live cs (Z.pos blk) = true ->
  (align_chunk Mint32 | o) ->
  as_find (alarm_key AKMemoryAccess site) (snd (ev_read ax site mem ty p al)) = STTrue ->
  exists v, Mem.load Mint32 m blk o = Some v.
Proof.
  intros ax site mem ty p al m blk o cs Ha W Wal G Me L Al H.
  unfold ev_read in H. rewrite Ha in H. cbn [chunk_info snd] in H.
  apply al_merge_true in H; [|exact Wal | apply al1_wf].
  destruct H as [_ H]. rewrite al1_find in H.
  exact (ev_progress_load ax p Mint32 m blk o cs W G Me L Al H).
Qed.
