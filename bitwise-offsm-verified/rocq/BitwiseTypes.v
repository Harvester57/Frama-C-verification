(** * BitwiseTypes: Core types, well-formedness, and bit/byte concretizations
    for Frama-C 34.0~beta Eva's [Offsm_value] and [Offsm_domain] ([bitwise]).

    Composes read-only on [IvalVerified], [FvalVerified], [OffsetmapVerified],
    [CvalueVerified], and [ModelVerified]. Every type is non-dependent for
    clean OCaml extraction with zero [Obj.magic] and zero [assert false]. *)

From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Core algebraic types for [Offsm_value] and [Offsm_domain]      *)
(** ========================================================================= *)

Inductive offsm_or_top : Type :=
| O (om : offsetmap)
| Top.

Inductive shift_dir : Type :=
| SLeft
| SRight.

Inductive bw_unop : Type :=
| BwBNot
| BwNeg
| BwLNot.

Inductive bw_binop : Type :=
| BwShiftlt
| BwShiftrt
| BwBAnd
| BwBOr
| BwBXor
| BwPlusA
| BwMinusA
| BwEq
| BwNe
| BwLt
| BwLe
| BwGt
| BwGe.

Inductive scalar_type : Type :=
| STInt (st_bits : Z) (st_signed : bool)
| STPtr (st_bits : Z)
| STFloat (st_double : bool).

Inductive bit_info : Type :=
| BitZero
| BitOne
| BitZeroOne.

Definition slice_eqb (s1 s2 : slice) : bool :=
  Z.eqb (sl_lo s1) (sl_lo s2) &&
  Z.eqb (sl_hi s1) (sl_hi s2) &&
  Z.eqb (sl_rem s1) (sl_rem s2) &&
  Z.eqb (sl_modu s1) (sl_modu s2) &&
  vou_eqb (sl_val s1) (sl_val s2).

Fixpoint om_eqb (m1 m2 : offsetmap) : bool :=
  match m1, m2 with
  | [], [] => true
  | s1 :: t1, s2 :: t2 => slice_eqb s1 s2 && om_eqb t1 t2
  | _, _ => false
  end.

Definition offsm_or_top_eqb (o1 o2 : offsm_or_top) : bool :=
  match o1, o2 with
  | Top, Top => true
  | O m1, O m2 => om_eqb m1 m2
  | _, _ => false
  end.

Lemma slice_eqb_iff : forall s1 s2, slice_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [lo1 hi1 r1 m1 v1] [lo2 hi2 r2 m2 v2].
  unfold slice_eqb; simpl.
  rewrite !andb_true_iff, !Z.eqb_eq, vou_eqb_iff.
  split.
  - intros ((((-> & ->) & ->) & ->) & ->). reflexivity.
  - intro H. inversion H; repeat split.
Qed.

Lemma om_eqb_iff : forall m1 m2, om_eqb m1 m2 = true <-> m1 = m2.
Proof.
  induction m1 as [| s1 t1 IH]; intros [| s2 t2]; simpl;
    try (split; [discriminate | congruence]);
    try (split; [intros _; reflexivity | intros _; reflexivity]).
  rewrite andb_true_iff, slice_eqb_iff, IH.
  split.
  - intros [-> ->]. reflexivity.
  - intro H. inversion H; split; reflexivity.
Qed.

Lemma offsm_or_top_eqb_iff : forall o1 o2,
  offsm_or_top_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [m1 |] [m2 |]; simpl; try (split; [discriminate | congruence]);
    try (split; [intro; reflexivity | intro; reflexivity]).
  rewrite om_eqb_iff. split.
  - intros ->. reflexivity.
  - intros H. inversion H. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Well-formedness and bit/integer/byte concretization            *)
(** ========================================================================= *)

Definition wf_offsm_val (w : Z) (v : offsm_or_top) : Prop :=
  match v with
  | Top => 0 <= w
  | O om => 0 < w /\ wf_offsetmap om /\ om_size om = w
  end.

Definition cw_all_init (w : Z) (cw : cword) : Prop :=
  forall k, 0 <= k < w -> exists b, cw k = CB_bit b.

Definition cw_of_Z_endian (le : bool) (w z : Z) : cword :=
  fun k => CB_bit (Z.testbit z (bit_pos le w k)).

(** Bit-vector concretization of [offsm_or_top] at width [w] and endianness [le].
    [Top] accepts any bit vector (including uninitialized/escaping bits);
    [O om] accepts bit vectors in [gamma_offsetmap le om] on [[0 .. w-1]]. *)
Definition gamma_offsm_val (le : bool) (w : Z) (v : offsm_or_top) (cw : cword) : Prop :=
  match v with
  | Top => True
  | O om => gamma_offsetmap le om (fun k => if (0 <=? k) && (k <? w) then cw k else CB_bit false)
  end.

(** Integer concretization of [offsm_or_top] at width [w] and signedness [signed]. *)
Definition gamma_offsm_int (le : bool) (w : Z) (signed : bool) (v : offsm_or_top) (z : Z) : Prop :=
  0 < w /\
  (if signed then - (Z.pow 2 (w - 1)) <= z < Z.pow 2 (w - 1)
   else 0 <= z < Z.pow 2 w) /\
  gamma_offsm_val le w v (cw_of_Z_endian le w z).

(** Byte-list concretization (each byte [b] in [0..255], [w = 8 * Z.of_nat (length bs)]).
    Byte [i] occupies bits [8*i .. 8*i+7], with bit [j] within byte [i] mapped via
    [bit_pos le 8 j] so little-endian and big-endian byte/bit layouts match CompCert. *)
Definition cw_of_bytes (le : bool) (bs : list Z) : cword :=
  fun k =>
    let idx := Z.to_nat (k / 8) in
    let b := nth idx bs 0 in
    CB_bit (Z.testbit b (bit_pos le 8 (k mod 8))).

Definition bytes_wf (bs : list Z) : Prop :=
  Forall (fun b => 0 <= b < 256) bs.

Definition gamma_offsm_bytes (le : bool) (w : Z) (v : offsm_or_top) (bs : list Z) : Prop :=
  bytes_wf bs /\
  w = 8 * Z.of_nat (length bs) /\
  gamma_offsm_val le w v (cw_of_bytes le bs).

(** ========================================================================= *)
(** Section 3: Initialization / Escaping Contract ([offsm_domain.ml])         *)
(** ========================================================================= *)

(** In [offsm_domain.ml:19-43], [Default_offsetmap.default_contents = Lmap.Top
    V_Or_Uninitialized.top], and the domain intentionally ignores initialization
    and danglingness alarms.  Crucially, [Top] (= [vou_top] everywhere) permits
    uninitialized and escaping bits ([v_init = false], [v_esc = true]), while
    values synthesized by [Offsm_value.inject] / [default] carry
    [vou_initialized] ([v_init = true, v_esc = false]). *)

Definition bw_default_vou : v_or_uninit := vou_top.

Lemma bw_default_vou_wf : wf_vou bw_default_vou.
Proof. exact vou_top_wf. Qed.

Lemma bw_default_vou_isotropic : vou_is_isotropic bw_default_vou = true.
Proof. reflexivity. Qed.

Lemma gamma_bit_bw_default : forall b, gamma_bit bw_default_vou b.
Proof. intros [| |]; simpl; reflexivity || exact I. Qed.

Lemma gamma_v_bw_default : forall le w cw, gamma_v le w bw_default_vou cw.
Proof.
  intros le w cw. simpl. intros k _. apply gamma_bit_bw_default.
Qed.

(** ========================================================================= *)
(** Section 4: Foundational lemmas                                            *)
(** ========================================================================= *)

Lemma gamma_offsetmap_ext_bw : forall le om M1 M2,
  (forall p, M1 p = M2 p) ->
  gamma_offsetmap le om M1 ->
  gamma_offsetmap le om M2.
Proof.
  intros le om M1 M2 Hext Hg. unfold gamma_offsetmap in *.
  eapply Forall_impl; [| exact Hg]. intros s Hs.
  eapply gamma_slice_ext; [intros p _; apply Hext | exact Hs].
Qed.

Lemma gamma_offsetmap_ext_bounds : forall le w om M1 M2,
  wf_offsetmap om -> om_size om = w ->
  (forall p, 0 <= p < w -> M1 p = M2 p) ->
  gamma_offsetmap le om M1 ->
  gamma_offsetmap le om M2.
Proof.
  intros le w om M1 M2 Hwf Hsz Hext Hg. unfold gamma_offsetmap in *.
  rewrite Forall_forall in *. intros s Hin.
  eapply gamma_slice_ext; [| apply Hg; exact Hin].
  intros p Hp.
  destruct (wf_slices_from_in_bounds 0 om s Hwf Hin) as (_ & Hlo & Hhi).
  unfold om_size in Hsz. apply Hext. lia.
Qed.

Theorem wf_offsm_val_top : forall w, 0 <= w -> wf_offsm_val w Top.
Proof. intros w Hw. exact Hw. Qed.

Theorem gamma_offsm_val_top : forall le w cw, gamma_offsm_val le w Top cw.
Proof. intros; exact I. Qed.

Theorem gamma_offsm_val_ext : forall le w v cw1 cw2,
  (forall k, 0 <= k < w -> cw1 k = cw2 k) ->
  gamma_offsm_val le w v cw1 ->
  gamma_offsm_val le w v cw2.
Proof.
  intros le w [om |] cw1 cw2 Hext Hg; [| exact I].
  unfold gamma_offsm_val in *.
  apply (gamma_offsetmap_ext_bw le om
           (fun k => if (0 <=? k) && (k <? w) then cw1 k else CB_bit false)
           (fun k => if (0 <=? k) && (k <? w) then cw2 k else CB_bit false));
    [| exact Hg].
  intros p.
  destruct ((0 <=? p) && (p <? w)) eqn:Hin; [| reflexivity].
  apply andb_true_iff in Hin; destruct Hin as [H0 Hlt].
  apply Z.leb_le in H0; apply Z.ltb_lt in Hlt.
  apply Hext; lia.
Qed.

Lemma bit_pos_le_true : forall w k, 0 <= k < w -> bit_pos true w k = k.
Proof.
  intros w k Hk. unfold bit_pos. reflexivity.
Qed.

Lemma bit_pos_le_false : forall w k, 0 <= k < w -> bit_pos false w k = w - 1 - k.
Proof.
  intros w k Hk. unfold bit_pos. reflexivity.
Qed.

Lemma bit_pos_inj : forall le w k1 k2,
  0 <= k1 < w -> 0 <= k2 < w ->
  bit_pos le w k1 = bit_pos le w k2 -> k1 = k2.
Proof.
  intros [] w k1 k2 H1 H2 Heq; unfold bit_pos in Heq; lia.
Qed.

Theorem cw_of_Z_endian_init : forall le w z,
  cw_all_init w (cw_of_Z_endian le w z).
Proof.
  intros le w z k Hk. unfold cw_of_Z_endian. eexists; reflexivity.
Qed.

Theorem gamma_offsm_val_of_offsetmap : forall le w om M,
  wf_offsetmap om -> om_size om = w -> 0 < w ->
  gamma_offsetmap le om M ->
  gamma_offsm_val le w (O om) (mem_read_slice M 0).
Proof.
  intros le w om M Hwf Hsz Hw Hg.
  unfold gamma_offsm_val, mem_read_slice.
  eapply gamma_offsetmap_ext_bounds; [exact Hwf | exact Hsz | | exact Hg].
  intros p Hp.
  replace ((0 <=? p) && (p <? w)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  f_equal; lia.
Qed.

Theorem gamma_offsetmap_of_offsm_val : forall le w om cw,
  wf_offsetmap om -> om_size om = w -> 0 < w ->
  gamma_offsm_val le w (O om) cw ->
  gamma_offsetmap le om (fun k => if (0 <=? k) && (k <? w) then cw k else CB_bit false).
Proof.
  intros le w om cw Hwf Hsz Hw Hg. exact Hg.
Qed.

Theorem cw_of_bytes_8bit_le : forall b j,
  0 <= j < 8 ->
  cw_of_bytes true [b] j = CB_bit (Z.testbit b j).
Proof.
  intros b j Hj. unfold cw_of_bytes.
  replace (j / 8) with 0 by (symmetry; apply Z.div_small; lia).
  replace (j mod 8) with j by (symmetry; apply Z.mod_small; lia).
  simpl. unfold bit_pos. reflexivity.
Qed.

Theorem cw_of_bytes_8bit_be : forall b j,
  0 <= j < 8 ->
  cw_of_bytes false [b] j = CB_bit (Z.testbit b (7 - j)).
Proof.
  intros b j Hj. unfold cw_of_bytes.
  replace (j / 8) with 0 by (symmetry; apply Z.div_small; lia).
  replace (j mod 8) with j by (symmetry; apply Z.mod_small; lia).
  simpl. unfold bit_pos. reflexivity.
Qed.
