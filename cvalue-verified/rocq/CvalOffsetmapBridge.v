(** End-to-end M4 composition bridge connecting verified [Cvalue_core] ([cval])
    to verified [Offsetmap_core] ([VOrUninit], [OffsetmapSpec], [OffsetmapRead],
    [OffsetmapWrite]).

    1. Defines [cval_or_uninit] ([cval] paired with [VOrUninit.v_flags = {v_init; v_esc}]),
       its well-formedness, and its value-level and bit/word-level concretization.
    2. Proves all [OFFSETMAP_VALUE] / [Offsetmap_lattice_with_isotropy.S] soundness laws
       on [cval_or_uninit]: lattice ([is_included], [join], [narrow], [widen] preserving
       flags) and isotropy/bit-slice operations ([topify], [anisotropic_cast],
       [extract_bits], [shift_bits], [merge_distinct_bits], [merge_neutral_element]).
    3. Defines the scalar embedding homomorphism [vou_of_cval] / [cval_of_vou]
       (and flag-preserving [vou_of_cvou] / [cvou_of_vou]) between [Cvalue_core] and
       [Offsetmap_core.VOrUninit], proving concretization preservation across
       [OffsetmapRead.om_find] and [OffsetmapWrite.om_update].

    100% discrete proofs: every theorem is [Closed under the global context]
    with 0 [Admitted] and 0 custom axioms. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalLattice IvalBitwise.
From OffsetmapVerified Require Import
  BitVal TrOffset VOrUninit OffsetmapSpec OffsetmapRead OffsetmapWrite.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: [cval_or_uninit] definition, well-formedness, and concretization  *)
(** ========================================================================= *)

Record cval_or_uninit : Type := mk_cvou {
  cvou_flags : VOrUninit.v_flags;
  cvou_val   : cval
}.

Definition wf_cvou (sc : Z) (v : cval_or_uninit) : Prop :=
  wf_cval sc (cvou_val v).

Inductive cvou_conc : Type :=
| CVOU_val (c : cval_conc)
| CVOU_uninit
| CVOU_esc.

Definition gamma_cvou_val (v : cval_or_uninit) (c : cvou_conc) : Prop :=
  match c with
  | CVOU_uninit => v_init (cvou_flags v) = false
  | CVOU_esc => v_esc (cvou_flags v) = true
  | CVOU_val x => gamma_cval (cvou_val v) x
  end.

Definition cv_is_zero_like (v : cval) : bool :=
  match v with
  | CVMap [(b, iv)] => Z.eqb b base_null && ival_is_zero_b iv
  | _ => false
  end.

Definition gamma_cvou_bit (v : cval_or_uninit) (b : cbit) : Prop :=
  match b with
  | CB_uninit => v_init (cvou_flags v) = false
  | CB_esc => v_esc (cvou_flags v) = true
  | CB_bit bit =>
      if cv_is_bottom (cvou_val v) then Logic.False
      else if cv_is_zero_like (cvou_val v) then bit = false
      else Logic.True
  end.

Definition gamma_cvou_word (le : bool) (w : Z) (v : cval_or_uninit) (cw : cword) : Prop :=
  if cv_is_isotropic (cvou_val v) then
    forall k, 0 <= k < w -> gamma_cvou_bit v (cw k)
  else
    exists z,
      gamma_cval (cvou_val v) (CCInt z) /\
      forall k, 0 <= k < w ->
        match cw k with
        | CB_bit bit => bit = Z.testbit z (bit_pos le w k)
        | CB_uninit => v_init (cvou_flags v) = false
        | CB_esc => v_esc (cvou_flags v) = true
        end.

Definition gamma_cvou_word_conflated (le : bool) (w : Z) (v : cval_or_uninit) (cw : cword) : Prop :=
  (cword_has_uninit w cw /\ v_init (cvou_flags v) = false /\
   (cword_has_esc w cw -> v_esc (cvou_flags v) = true)) \/
  (cword_has_esc w cw /\ v_esc (cvou_flags v) = true /\
   (cword_has_uninit w cw -> v_init (cvou_flags v) = false)) \/
  gamma_cvou_word le w v cw.

(** Canonical constructors and basic predicates. *)

Definition cvou_bottom : cval_or_uninit :=
  mk_cvou (mk_v_flags true false) cv_bottom.

Definition cvou_uninitialized : cval_or_uninit :=
  mk_cvou (mk_v_flags false false) cv_bottom.

Definition cvou_zero : cval_or_uninit :=
  mk_cvou (mk_v_flags true false) cv_singleton_zero.

Definition cvou_top : cval_or_uninit :=
  mk_cvou (mk_v_flags false true) cv_top.

Definition cvou_merge_neutral_element : cval_or_uninit := cvou_zero.

Definition cvou_is_bottom (v : cval_or_uninit) : bool :=
  cv_is_bottom (cvou_val v) && v_init (cvou_flags v) && negb (v_esc (cvou_flags v)).

Definition cvou_is_isotropic (v : cval_or_uninit) : bool :=
  cv_is_isotropic (cvou_val v).

Theorem cvou_bottom_wf : forall sc, wf_cvou sc cvou_bottom.
Proof. intro sc. apply cv_bottom_wf. Qed.

Theorem cvou_uninitialized_wf : forall sc, wf_cvou sc cvou_uninitialized.
Proof. intro sc. apply cv_bottom_wf. Qed.

Theorem cvou_zero_wf : forall sc, 1 <= sc -> wf_cvou sc cvou_zero.
Proof. intros sc Hsc. apply cv_singleton_zero_wf; exact Hsc. Qed.

Theorem cvou_top_wf : forall sc, wf_cvou sc cvou_top.
Proof. intro sc. apply cv_top_wf. Qed.

Theorem cvou_is_bottom_sound : forall v c,
  cvou_is_bottom v = true -> ~ gamma_cvou_val v c.
Proof.
  intros [[init esc] cv] [x | | ] Hb Hg; unfold cvou_is_bottom in Hb; simpl in *.
  - rewrite !andb_true_iff in Hb. destruct Hb as [[Hcv _] _].
    eapply cv_is_bottom_sound; eassumption.
  - rewrite !andb_true_iff in Hb. destruct Hb as [[_ Hi] _]. congruence.
  - rewrite !andb_true_iff, negb_true_iff in Hb. destruct Hb as [_ He]. congruence.
Qed.

(** ========================================================================= *)
(** Part 2: Flag algebra & [OFFSETMAP_VALUE] lattice laws on [cval_or_uninit] *)
(** ========================================================================= *)

Definition flags_is_included (f1 f2 : v_flags) : bool :=
  implb (v_init f2) (v_init f1) && implb (v_esc f1) (v_esc f2).

Definition flags_join (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2).

Definition flags_narrow (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 || v_init f2) (v_esc f1 && v_esc f2).

Definition cvou_is_included (v1 v2 : cval_or_uninit) : bool :=
  flags_is_included (cvou_flags v1) (cvou_flags v2) &&
  cv_is_included (cvou_val v1) (cvou_val v2).

Definition cvou_join (sc : Z) (v1 v2 : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (flags_join (cvou_flags v1) (cvou_flags v2))
          (cv_join sc (cvou_val v1) (cvou_val v2)).

Definition cvou_narrow (v1 v2 : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (flags_narrow (cvou_flags v1) (cvou_flags v2))
          (cv_narrow (cvou_val v1) (cvou_val v2)).

(** Sound widening preserving both [v_init] and [v_esc] flags (fixes the
    upstream Frama-C widen flag bug in [V_Or_Uninitialized.widen]). *)
Definition cvou_widen (sc : Z) (hints : list Z) (v1 v2 : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (flags_join (cvou_flags v1) (cvou_flags v2))
          (cv_widen sc hints (cvou_val v1) (cvou_val v2)).

Theorem cvou_is_included_sound : forall sc v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  cvou_is_included v1 v2 = true ->
  gamma_cvou_val v1 c -> gamma_cvou_val v2 c.
Proof.
  intros sc [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hinc Hg;
    unfold cvou_is_included, flags_is_included in Hinc; simpl in *;
    rewrite !andb_true_iff in Hinc; destruct Hinc as [[Hi He] Hcv].
  - exact (cv_is_included_sound sc cv1 cv2 H1 H2 Hcv x Hg).
  - subst i1. destruct i2; simpl in Hi; congruence.
  - subst e1. destruct e2; simpl in He; congruence.
Qed.

Theorem cvou_join_wf : forall sc v1 v2,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  wf_cvou sc (cvou_join sc v1 v2).
Proof.
  intros sc v1 v2 H1 H2. apply cv_join_wf; assumption.
Qed.

Theorem cvou_join_sound_l : forall sc v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v1 c -> gamma_cvou_val (cvou_join sc v1 v2) c.
Proof.
  intros sc [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hg; simpl in *.
  - exact (cv_join_sound sc cv1 cv2 H1 H2 x (or_introl Hg)).
  - rewrite Hg; reflexivity.
  - rewrite Hg; reflexivity.
Qed.

Theorem cvou_join_sound_r : forall sc v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v2 c -> gamma_cvou_val (cvou_join sc v1 v2) c.
Proof.
  intros sc [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hg; simpl in *.
  - exact (cv_join_sound sc cv1 cv2 H1 H2 x (or_intror Hg)).
  - rewrite Hg, andb_false_r; reflexivity.
  - rewrite Hg, orb_true_r; reflexivity.
Qed.

Theorem cvou_narrow_wf : forall sc v1 v2,
  0 <= sc -> wf_cvou sc v1 -> wf_cvou sc v2 ->
  wf_cvou sc (cvou_narrow v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2. apply cv_narrow_wf; assumption.
Qed.

Theorem cvou_narrow_sound : forall sc v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v1 c -> gamma_cvou_val v2 c ->
  gamma_cvou_val (cvou_narrow v1 v2) c.
Proof.
  intros sc [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hg1 Hg2; simpl in *.
  - exact (cv_narrow_sound sc cv1 cv2 H1 H2 x Hg1 Hg2).
  - rewrite Hg1, Hg2; reflexivity.
  - rewrite Hg1, Hg2; reflexivity.
Qed.

Theorem cvou_widen_wf : forall sc hints v1 v2,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  wf_cvou sc (cvou_widen sc hints v1 v2).
Proof.
  intros sc hints v1 v2 H1 H2. apply cv_widen_wf; assumption.
Qed.

Theorem cvou_widen_sound_l : forall sc hints v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v1 c -> gamma_cvou_val (cvou_widen sc hints v1 v2) c.
Proof.
  intros sc hints [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hg; simpl in *.
  - exact (cv_widen_sound sc hints cv1 cv2 H1 H2 x (or_introl Hg)).
  - rewrite Hg; reflexivity.
  - rewrite Hg; reflexivity.
Qed.

Theorem cvou_widen_sound_r : forall sc hints v1 v2 c,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v2 c -> gamma_cvou_val (cvou_widen sc hints v1 v2) c.
Proof.
  intros sc hints [[i1 e1] cv1] [[i2 e2] cv2] [x | | ] H1 H2 Hg; simpl in *.
  - exact (cv_widen_sound sc hints cv1 cv2 H1 H2 x (or_intror Hg)).
  - rewrite Hg, andb_false_r; reflexivity.
  - rewrite Hg, orb_true_r; reflexivity.
Qed.

Theorem cvou_widen_preserves_flags : forall sc hints v1 v2,
  cvou_flags (cvou_widen sc hints v1 v2) = flags_join (cvou_flags v1) (cvou_flags v2).
Proof. intros sc hints v1 v2; reflexivity. Qed.

(** ========================================================================= *)
(** Part 3: [Offsetmap_lattice_with_isotropy.S] bit-slice & isotropy laws     *)
(** ========================================================================= *)

Definition cvou_topify (v : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (cvou_flags v) (cv_topify_with_origin 0 (cvou_val v)).

Definition cvou_anisotropic_cast (size : Z) (v : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (cvou_flags v) (cv_anisotropic_cast size (cvou_val v)).

Definition cvou_extract_bits (le : bool) (start stop size : Z) (v : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (cvou_flags v) (cv_extract_bits le start stop size (cvou_val v)).

Definition cvou_shift_bits (shift : Z) (v : cval_or_uninit) : cval_or_uninit :=
  mk_cvou (cvou_flags v) (cv_shift_bits shift (cvou_val v)).

Definition cvou_merge_distinct_bits (le : bool) (v1 v2 : cval_or_uninit) : cval_or_uninit :=
  if cvou_is_bottom v1 || cvou_is_bottom v2 then cvou_bottom
  else
    mk_cvou (flags_join (cvou_flags v1) (cvou_flags v2))
            (cv_merge_distinct_bits le (cvou_val v1) (cvou_val v2)).

Theorem cvou_topify_wf : forall sc v,
  wf_cvou sc v -> wf_cvou sc (cvou_topify v).
Proof. intros sc v Hwf. apply cv_topify_with_origin_wf; exact Hwf. Qed.

Theorem cvou_topify_isotropic : forall v,
  cvou_is_isotropic (cvou_topify v) = true.
Proof. intro v. apply cv_topify_with_origin_isotropic. Qed.

Theorem cvou_topify_sound : forall sc v c,
  wf_cvou sc v -> gamma_cvou_val v c -> gamma_cvou_val (cvou_topify v) c.
Proof.
  intros sc [f cv] [x | | ] Hwf Hg; simpl in *; try exact Hg.
  apply (cv_topify_with_origin_sound sc); assumption.
Qed.

Theorem cvou_anisotropic_cast_wf : forall sc size v,
  wf_cvou sc v -> wf_cvou sc (cvou_anisotropic_cast size v).
Proof. intros sc size v Hwf. apply cv_anisotropic_cast_wf; exact Hwf. Qed.

Theorem cvou_anisotropic_cast_isotropic : forall size v,
  cvou_is_isotropic v = true -> cvou_anisotropic_cast size v = v.
Proof.
  intros size [f cv] Hiso. unfold cvou_anisotropic_cast; simpl.
  f_equal. apply cv_anisotropic_cast_isotropic; exact Hiso.
Qed.

Theorem cvou_anisotropic_cast_sound : forall sc size v c,
  wf_cvou sc v -> gamma_cvou_val v c -> gamma_cvou_val (cvou_anisotropic_cast size v) c.
Proof.
  intros sc size [f cv] [x | | ] Hwf Hg; simpl in *; try exact Hg.
  apply (cv_anisotropic_cast_sound sc); assumption.
Qed.

Theorem cvou_extract_bits_wf : forall sc le start stop size v,
  wf_cvou sc v -> wf_cvou sc (cvou_extract_bits le start stop size v).
Proof. intros sc le start stop size v Hwf. apply cv_extract_bits_wf; exact Hwf. Qed.

Theorem cvou_extract_bits_isotropic : forall le start stop size v,
  cvou_is_isotropic v = true -> cvou_extract_bits le start stop size v = v.
Proof.
  intros le start stop size [f cv] Hiso. unfold cvou_extract_bits; simpl.
  f_equal. apply cv_extract_bits_isotropic; exact Hiso.
Qed.

Theorem cvou_extract_bits_sound_int : forall sc start stop size v z,
  wf_cvou sc v -> 0 <= start -> start <= stop ->
  gamma_cvou_val v (CVOU_val (CCInt z)) ->
  gamma_cvou_val (cvou_extract_bits true start stop size v)
                 (CVOU_val (CCInt (IvalBitwise.z_extract_bits start stop z))).
Proof.
  intros sc start stop size [f cv] z Hwf Hs Hle Hg; simpl in *.
  apply (cv_extract_bits_sound_int sc); assumption.
Qed.

Theorem cvou_shift_bits_wf : forall sc shift v,
  wf_cvou sc v -> wf_cvou sc (cvou_shift_bits shift v).
Proof. intros sc shift v Hwf. apply cv_shift_bits_wf; exact Hwf. Qed.

Theorem cvou_shift_bits_isotropic : forall shift v,
  cvou_is_isotropic v = true -> cvou_shift_bits shift v = v.
Proof.
  intros shift [f cv] Hiso. unfold cvou_shift_bits; simpl.
  f_equal. apply cv_shift_bits_isotropic; exact Hiso.
Qed.

Theorem cvou_shift_bits_sound_int : forall sc shift v z,
  wf_cvou sc v -> 0 <= shift ->
  gamma_cvou_val v (CVOU_val (CCInt z)) ->
  gamma_cvou_val (cvou_shift_bits shift v) (CVOU_val (CCInt (Z.shiftl z shift))).
Proof.
  intros sc shift [f cv] z Hwf Hsh Hg; simpl in *.
  apply (cv_shift_bits_sound_int sc); assumption.
Qed.

Theorem cvou_merge_neutral_element_wf : forall sc,
  1 <= sc -> wf_cvou sc cvou_merge_neutral_element.
Proof. intros sc Hsc. apply cvou_zero_wf; exact Hsc. Qed.

Theorem cvou_merge_neutral_element_isotropic :
  cvou_is_isotropic cvou_merge_neutral_element = true.
Proof. reflexivity. Qed.

Theorem cvou_merge_distinct_bits_neutral_l : forall le v,
  cvou_is_bottom v = false ->
  cvou_merge_distinct_bits le cvou_merge_neutral_element v = v.
Proof.
  intros le [[init esc] cv] Hnb.
  unfold cvou_merge_distinct_bits.
  change (cvou_is_bottom cvou_merge_neutral_element) with false.
  rewrite Hnb. simpl.
  unfold flags_join; simpl.
  rewrite cv_merge_distinct_bits_neutral_l. reflexivity.
Qed.

Theorem cvou_merge_distinct_bits_neutral_r : forall le v,
  cvou_is_bottom v = false ->
  cvou_merge_distinct_bits le v cvou_merge_neutral_element = v.
Proof.
  intros le [[init esc] cv] Hnb.
  unfold cvou_merge_distinct_bits.
  change (cvou_is_bottom cvou_merge_neutral_element) with false.
  rewrite Hnb. simpl.
  unfold flags_join; simpl.
  rewrite andb_true_r, orb_false_r.
  rewrite cv_merge_distinct_bits_neutral_r. reflexivity.
Qed.

Theorem cvou_merge_distinct_bits_wf : forall sc le v1 v2,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  wf_cvou sc (cvou_merge_distinct_bits le v1 v2).
Proof.
  intros sc le v1 v2 H1 H2. unfold cvou_merge_distinct_bits.
  destruct (cvou_is_bottom v1 || cvou_is_bottom v2);
    [apply cvou_bottom_wf | apply cv_merge_distinct_bits_wf; assumption].
Qed.

Theorem cvou_merge_distinct_bits_sound_int : forall sc le v1 v2 z1 z2,
  wf_cvou sc v1 -> wf_cvou sc v2 ->
  gamma_cvou_val v1 (CVOU_val (CCInt z1)) ->
  gamma_cvou_val v2 (CVOU_val (CCInt z2)) ->
  gamma_cvou_val (cvou_merge_distinct_bits le v1 v2) (CVOU_val (CCInt (Z.lor z1 z2))).
Proof.
  intros sc le v1 v2 z1 z2 H1 H2 Hg1 Hg2.
  unfold cvou_merge_distinct_bits.
  destruct (cvou_is_bottom v1) eqn:Hb1; [exfalso; eapply cvou_is_bottom_sound; eauto |].
  destruct (cvou_is_bottom v2) eqn:Hb2; [exfalso; eapply cvou_is_bottom_sound; eauto |].
  simpl. apply (cv_merge_distinct_bits_sound_int sc); assumption.
Qed.

(** ========================================================================= *)
(** Part 4: Scalar embedding homomorphism between [Cvalue_core] and           *)
(**         [Offsetmap_core.VOrUninit]                                        *)
(** ========================================================================= *)

Definition v_scalar_of_cval (cv : cval) : v_scalar :=
  if cv_is_bottom cv then VBot
  else if cv_is_zero cv then VZero
  else
    match cv with
    | CVMap [(b, iv)] =>
        if Z.eqb b base_null && ival_is_int_only_b iv then
          let t := ival_to_itv_over iv in
          mk_v_int (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t)
        else VTop
    | _ => VTop
    end.

Definition vou_of_cval (cv : cval) : v_or_uninit :=
  mk_vou (mk_v_flags true false) (v_scalar_of_cval cv).

Definition vou_of_cvou (v : cval_or_uninit) : v_or_uninit :=
  mk_vou (cvou_flags v) (v_scalar_of_cval (cvou_val v)).

Definition cval_of_v_scalar (s : v_scalar) : cval :=
  match s with
  | VBot => cv_bottom
  | VZero => cv_singleton_zero
  | VInt lo hi rem modu => CVMap [(base_null, ITop (IvalSpec.mk_itv lo hi rem modu))]
  | VTop => cv_top
  end.

Definition cval_of_vou (v : v_or_uninit) : cval :=
  cval_of_v_scalar (vou_val v).

Definition cvou_of_vou (v : v_or_uninit) : cval_or_uninit :=
  mk_cvou (vou_flags v) (cval_of_vou v).

(** Helper: [IvalSpec.wf] implies [BitVal.wf_ival_in] and [IvalSpec.gamma] implies [BitVal.gamma_ival_in]. *)
Lemma itv_wf_to_ival_in : forall t,
  IvalSpec.wf t ->
  wf_ival_in (IRange (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t)).
Proof.
  intros [lo hi r m] (Hm & [Hr1 Hr2] & Hlo & Hhi & Hord).
  unfold wf_ival_in; simpl in *.
  repeat split; assumption.
Qed.

Lemma ival_in_wf_to_itv : forall lo hi r m,
  wf_ival_in (IRange lo hi r m) ->
  IvalSpec.wf (IvalSpec.mk_itv lo hi r m).
Proof.
  intros lo hi r m (Hm & [Hr1 Hr2] & Hlo & Hhi & Hord).
  unfold IvalSpec.wf; simpl in *.
  repeat split; assumption.
Qed.

Lemma itv_gamma_to_ival_in : forall t z,
  IvalSpec.gamma t z ->
  gamma_ival_in (IRange (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t)) z.
Proof.
  intros [lo hi r m] z (Hlo & Hhi & Hmod).
  unfold gamma_ival_in, BitVal.bound_le, BitVal.bound_ge;
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  repeat split; assumption.
Qed.

Lemma ival_in_gamma_to_itv : forall lo hi r m z,
  gamma_ival_in (IRange lo hi r m) z ->
  IvalSpec.gamma (IvalSpec.mk_itv lo hi r m) z.
Proof.
  intros lo hi r m z (Hlo & Hhi & Hmod).
  unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge;
  unfold BitVal.bound_le, BitVal.bound_ge in *; simpl in *.
  repeat split; assumption.
Qed.

Theorem vou_of_cval_wf : forall sc cv,
  wf_cval sc cv -> wf_vou (vou_of_cval cv).
Proof.
  intros sc cv Hwf. unfold vou_of_cval, wf_vou, v_scalar_of_cval; simpl.
  destruct (cv_is_bottom cv); [exact I |].
  destruct (cv_is_zero cv); [exact I |].
  destruct cv as [bs org | [| [b iv] [| p r]]]; try exact I.
  destruct (Z.eqb b base_null && ival_is_int_only_b iv); [| exact I].
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv.
  apply mk_v_int_wf. apply itv_wf_to_ival_in.
  apply (ival_to_itv_over_wf sc); exact Hwiv.
Qed.

Theorem vou_of_cvou_wf : forall sc v,
  wf_cvou sc v -> wf_vou (vou_of_cvou v).
Proof.
  intros sc [f cv] Hwf. exact (vou_of_cval_wf sc cv Hwf).
Qed.

Theorem cval_of_vou_wf : forall sc v,
  1 <= sc -> wf_vou v -> wf_cval sc (cval_of_vou v).
Proof.
  intros sc [f [| | lo hi r m |]] Hsc Hwf; unfold cval_of_vou, cval_of_v_scalar; cbn [vou_val].
  - apply cv_bottom_wf.
  - apply cv_singleton_zero_wf; exact Hsc.
  - unfold wf_cval. simpl map. unfold sorted_strict.
    split; [exact I |].
    apply Forall_cons; [| apply Forall_nil].
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [apply ival_in_wf_to_itv; exact Hwf | split; [exact I | intro; lia]]].
  - apply cv_top_wf.
Qed.

Theorem cvou_of_vou_wf : forall sc v,
  1 <= sc -> wf_vou v -> wf_cvou sc (cvou_of_vou v).
Proof.
  intros sc v Hsc Hwf. apply cval_of_vou_wf; assumption.
Qed.

(** Isotropy preservation across the embedding. *)
Theorem vou_of_cval_isotropic : forall cv,
  cv_is_isotropic cv = true -> vou_is_isotropic (vou_of_cval cv) = true.
Proof.
  intros [bs org | [| [b iv] [| p r]]] Hiso; simpl in *; try reflexivity; try discriminate.
  rewrite andb_true_iff, Z.eqb_eq in Hiso. destruct Hiso as [-> Hzero].
  unfold vou_of_cval, vou_is_isotropic, v_scalar_of_cval; simpl.
  destruct iv as [[| z [| z2 zs]] | fv | fv | [lo hi rem modu]]; simpl in *; try discriminate.
  - rewrite Z.eqb_eq in Hzero; subst z. reflexivity.
  - destruct lo as [a|], hi as [b|]; try discriminate.
    rewrite andb_true_iff, !Z.eqb_eq in Hzero. destruct Hzero as [-> ->].
    unfold mk_v_int; simpl. reflexivity.
Qed.

Theorem vou_of_cvou_isotropic : forall v,
  cvou_is_isotropic v = true -> vou_is_isotropic (vou_of_cvou v) = true.
Proof.
  intros [f cv] Hiso. exact (vou_of_cval_isotropic cv Hiso).
Qed.

Theorem cvou_of_vou_isotropic : forall v,
  vou_is_isotropic v = true -> cvou_is_isotropic (cvou_of_vou v) = true.
Proof.
  intros [f [| | lo hi r m |]] Hiso; simpl in *; reflexivity || discriminate.
Qed.

(** Value-level concretization preservation (homomorphism). *)
Theorem vou_of_cval_sound_int : forall sc cv z,
  wf_cval sc cv ->
  gamma_cval cv (CCInt z) ->
  gamma_vou_val (vou_of_cval cv) (VOrUninit.CV_int z).
Proof.
  intros sc cv z Hwf Hg.
  unfold vou_of_cval, v_scalar_of_cval; simpl.
  destruct (cv_is_bottom cv) eqn:Hb.
  - exfalso. eapply cv_is_bottom_sound; eauto.
  - destruct (cv_is_zero cv) eqn:Hz.
    + simpl. apply (cv_is_zero_int cv z Hz Hg).
    + destruct cv as [bs org | [| [b iv] [| p r]]]; try exact I.
      destruct (Z.eqb b base_null && ival_is_int_only_b iv) eqn:Hc; [| exact I].
      rewrite andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [-> _].
      destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
      destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
      change (gamma_vou_val (mk_vou (mk_v_flags true false)
                (mk_v_int (IvalSpec.min (ival_to_itv_over iv))
                          (IvalSpec.max (ival_to_itv_over iv))
                          (IvalSpec.rem (ival_to_itv_over iv))
                          (IvalSpec.modu (ival_to_itv_over iv))))
                (VOrUninit.CV_int z)).
      apply mk_v_int_gamma_val. simpl.
      apply itv_gamma_to_ival_in.
      apply (ival_to_itv_over_sound sc); assumption.
Qed.

Theorem cval_of_vou_sound_int : forall v z,
  gamma_vou_val v (VOrUninit.CV_int z) ->
  gamma_cval (cval_of_vou v) (CCInt z).
Proof.
  intros [f [| | lo hi r m |]] z Hg; simpl in *.
  - contradiction.
  - left; congruence.
  - apply ival_in_gamma_to_itv; exact Hg.
  - exact I.
Qed.

Theorem vou_of_cvou_sound_val : forall sc v z,
  wf_cvou sc v ->
  gamma_cvou_val v (CVOU_val (CCInt z)) ->
  gamma_vou_val (vou_of_cvou v) (VOrUninit.CV_int z).
Proof.
  intros sc [f cv] z Hwf Hg.
  exact (vou_of_cval_sound_int sc cv z Hwf Hg).
Qed.

Theorem vou_of_cvou_sound_uninit : forall v,
  gamma_cvou_val v CVOU_uninit ->
  gamma_vou_val (vou_of_cvou v) VOrUninit.CV_uninit.
Proof. intros [f cv] H; exact H. Qed.

Theorem vou_of_cvou_sound_esc : forall v,
  gamma_cvou_val v CVOU_esc ->
  gamma_vou_val (vou_of_cvou v) VOrUninit.CV_esc.
Proof. intros [f cv] H; exact H. Qed.

Theorem cvou_of_vou_sound_int : forall v z,
  gamma_vou_val v (VOrUninit.CV_int z) ->
  gamma_cvou_val (cvou_of_vou v) (CVOU_val (CCInt z)).
Proof.
  intros v z H. apply cval_of_vou_sound_int; exact H.
Qed.

Theorem cvou_of_vou_sound_uninit : forall v,
  gamma_vou_val v VOrUninit.CV_uninit ->
  gamma_cvou_val (cvou_of_vou v) CVOU_uninit.
Proof. intros [f s] H; exact H. Qed.

Theorem cvou_of_vou_sound_esc : forall v,
  gamma_vou_val v VOrUninit.CV_esc ->
  gamma_cvou_val (cvou_of_vou v) CVOU_esc.
Proof. intros [f s] H; exact H. Qed.

Theorem cvou_roundtrip_sound_int : forall sc v z,
  wf_cvou sc v ->
  gamma_cvou_val v (CVOU_val (CCInt z)) ->
  gamma_cvou_val (cvou_of_vou (vou_of_cvou v)) (CVOU_val (CCInt z)).
Proof.
  intros sc v z Hwf Hg.
  apply cvou_of_vou_sound_int.
  apply (vou_of_cvou_sound_val sc); assumption.
Qed.

(** Word-level concretization bridge between [gamma_cvou_word] and [VOrUninit.gamma_v]. *)

Lemma gamma_cvou_word_to_vou : forall sc le w v cw,
  wf_cvou sc v ->
  gamma_cvou_word le w v cw ->
  gamma_v le w (vou_of_cvou v) cw.
Proof.
  intros sc le w [f cv] cw Hwf Hg.
  unfold gamma_cvou_word in Hg; simpl in Hg.
  destruct (cv_is_isotropic cv) eqn:Hiso.
  - unfold vou_of_cvou, v_scalar_of_cval; cbn [cvou_val cvou_flags].
    destruct (cv_is_bottom cv) eqn:Hb.
    + simpl. intros k Hk. specialize (Hg k Hk).
      unfold gamma_cvou_bit in Hg; simpl in Hg. rewrite Hb in Hg.
      destruct (cw k); exact Hg.
    + destruct (cv_is_zero cv) eqn:Hz.
      * simpl. intros k Hk. specialize (Hg k Hk).
        unfold gamma_cvou_bit in Hg; simpl in Hg. rewrite Hb in Hg.
        assert (Hzl : cv_is_zero_like cv = true).
        { destruct cv as [bs org | [| [b [[| x [| y ys]] | fv | fv | it]] [| p r]]];
            simpl in *; try discriminate.
          rewrite andb_true_iff, !Z.eqb_eq in Hz. destruct Hz as [-> ->]. reflexivity. }
        rewrite Hzl in Hg. destruct (cw k); exact Hg.
      * destruct cv as [bs org | [| [b iv] [| p r]]]; simpl in *;
          try (intros k Hk; specialize (Hg k Hk); unfold gamma_cvou_bit in Hg; simpl in Hg;
               destruct (cw k); [exact I | exact Hg | exact Hg]).
        rewrite andb_true_iff, Z.eqb_eq in Hiso. destruct Hiso as [-> Hzero].
        destruct (Z.eqb base_null base_null && ival_is_int_only_b iv) eqn:Hc;
          [| intros k Hk; specialize (Hg k Hk); unfold gamma_cvou_bit in Hg; simpl in Hg;
             destruct (cw k); [exact I | exact Hg | exact Hg]].
        destruct iv as [[| x [| y ys]] | fv | fv | [lo hi rem modu]]; simpl in *; try discriminate.
        -- rewrite Z.eqb_eq in Hzero; subst x. discriminate.
        -- destruct lo as [a|], hi as [b|]; try discriminate.
           rewrite andb_true_iff, !Z.eqb_eq in Hzero. destruct Hzero as [-> ->].
           unfold mk_v_int; simpl.
           intros k Hk. specialize (Hg k Hk). unfold gamma_cvou_bit in Hg; simpl in Hg.
           destruct (cw k); exact Hg.
  - destruct Hg as [z [Hz Hbits]].
    unfold vou_of_cvou, v_scalar_of_cval; cbn [cvou_val cvou_flags].
    destruct (cv_is_bottom cv) eqn:Hb.
    + exfalso; eapply cv_is_bottom_sound; eauto.
    + destruct (cv_is_zero cv) eqn:Hz0.
      * pose proof (cv_is_zero_int cv z Hz0 Hz) as ->.
        simpl. intros k Hk. specialize (Hbits k Hk).
        destruct (cw k) as [bit | |]; [rewrite Z.bits_0 in Hbits; exact Hbits | exact Hbits | exact Hbits].
      * destruct cv as [bs org | [| [b iv] [| p r]]];
          try (simpl; intros k Hk; specialize (Hbits k Hk); destruct (cw k); [exact I | exact Hbits | exact Hbits]).
        destruct (Z.eqb b base_null && ival_is_int_only_b iv) eqn:Hc;
          [| simpl; intros k Hk; specialize (Hbits k Hk); destruct (cw k); [exact I | exact Hbits | exact Hbits]].
        rewrite andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [-> _].
        destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
        destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hz.
        apply mk_v_int_gamma_v.
        -- apply itv_wf_to_ival_in, (ival_to_itv_over_wf sc); exact Hwiv.
        -- simpl. exists z. split.
           ++ apply itv_gamma_to_ival_in, (ival_to_itv_over_sound sc); assumption.
           ++ exact Hbits.
Qed.

Lemma gamma_vou_to_cvou_word : forall le w v cw,
  gamma_v le w v cw ->
  gamma_cvou_word le w (cvou_of_vou v) cw.
Proof.
  intros le w [f [| | lo hi r m |]] cw Hg;
    unfold gamma_cvou_word, cvou_of_vou, cval_of_vou, cval_of_v_scalar;
    cbn [vou_val vou_flags cvou_val cvou_flags cv_is_isotropic] in *.
  - intros k Hk. specialize (Hg k Hk). destruct (cw k); exact Hg.
  - intros k Hk. specialize (Hg k Hk). destruct (cw k); exact Hg.
  - change (Z.eqb base_null base_null && ival_is_zero_b (ITop (IvalSpec.mk_itv lo hi r m)))
      with (ival_is_zero_b (ITop (IvalSpec.mk_itv lo hi r m))).
    destruct (ival_is_zero_b (ITop (IvalSpec.mk_itv lo hi r m))) eqn:Hz0.
    + destruct lo as [a|], hi as [b|]; simpl in Hz0; try discriminate.
      rewrite andb_true_iff, !Z.eqb_eq in Hz0. destruct Hz0 as [-> ->].
      destruct Hg as [n [Hn Hbits]].
      assert (Hn0 : n = 0) by (simpl in Hn; lia). subst n.
      intros k Hk. specialize (Hbits k Hk). unfold gamma_cvou_bit; simpl.
      destruct (cw k) as [bit | |]; [rewrite Z.bits_0 in Hbits; exact Hbits | exact Hbits | exact Hbits].
    + destruct Hg as [n [Hn Hbits]].
      exists n. split; [simpl; apply ival_in_gamma_to_itv; exact Hn | exact Hbits].
  - intros k Hk. specialize (Hg k Hk). destruct (cw k); exact Hg.
Qed.

Lemma gamma_vou_conflated_to_cvou_word : forall le w v cw,
  gamma_v_conflated le w v cw ->
  gamma_cvou_word_conflated le w (cvou_of_vou v) cw.
Proof.
  intros le w v cw [Hu | [He | Hg]].
  - left; exact Hu.
  - right; left; exact He.
  - right; right; apply gamma_vou_to_cvou_word; exact Hg.
Qed.

(** ========================================================================= *)
(** Part 5: End-to-end composition with [OffsetmapRead.om_find] and           *)
(**         [OffsetmapWrite.om_update]                                        *)
(** ========================================================================= *)

Definition cvou_om_find (le conflate_bottom : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (m : offsetmap) : cval_or_uninit :=
  cvou_of_vou (OffsetmapRead.om_find le conflate_bottom validity offsets size m).

Definition cvou_om_update (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : cval_or_uninit) (plevel : Z)
  (m : offsetmap) : BitVal.or_bottom offsetmap :=
  OffsetmapWrite.om_update le exact validity offsets size (vou_of_cvou v) plevel m.

Theorem cvou_om_find_wf : forall sc le cb validity offsets size m,
  1 <= sc -> wf_offsetmap m ->
  wf_cvou sc (cvou_om_find le cb validity offsets size m).
Proof.
  intros sc le cb validity offsets size m Hsc Hwf.
  apply cvou_of_vou_wf; [exact Hsc |].
  apply OffsetmapRead.om_find_wf; exact Hwf.
Qed.

Theorem cvou_om_find_sound : forall le (cb : bool) validity offsets size m M o,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  if cb then
    gamma_cvou_word_conflated le size (cvou_om_find le true validity offsets size m) (mem_read_slice M o)
  else
    gamma_cvou_word le size (cvou_om_find le false validity offsets size m) (mem_read_slice M o).
Proof.
  intros le cb validity offsets size m M o Hwf Hwiv Hwval Hg Hgo Hva Ho Hbound.
  pose proof (OffsetmapRead.om_find_sound le cb validity offsets size m M o
                Hwf Hwiv Hwval Hg Hgo Hva Ho Hbound) as Hfind.
  destruct cb.
  - apply gamma_vou_conflated_to_cvou_word; exact Hfind.
  - apply gamma_vou_to_cvou_word; exact Hfind.
Qed.

Theorem cvou_om_update_wf : forall sc le exact validity offsets size v plevel m m',
  wf_offsetmap m -> wf_cvou sc v ->
  cvou_om_update le exact validity offsets size v plevel m = BitVal.Value m' ->
  wf_offsetmap m' /\ om_size m' = om_size m.
Proof.
  intros sc le exact validity offsets size v plevel m m' Hwf Hwv Heq.
  eapply OffsetmapWrite.om_update_wf; [exact Hwf | apply (vou_of_cvou_wf sc); exact Hwv | exact Heq].
Qed.

Theorem cvou_om_update_sound : forall sc le exact validity offsets size v plevel m M o cw,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_cvou sc v ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  gamma_cvou_word le size v cw ->
  exists m',
    cvou_om_update le exact validity offsets size v plevel m = BitVal.Value m' /\
    gamma_offsetmap le m' (mem_write_slice M o size cw).
Proof.
  intros sc le exact validity offsets size v plevel m M o cw
    Hwf Hwiv Hwval Hwv Hg Hgo Hva Ho Hbound Hcw.
  apply OffsetmapWrite.om_update_sound;
    try assumption.
  - apply (vou_of_cvou_wf sc); exact Hwv.
  - apply (gamma_cvou_word_to_vou sc); assumption.
Qed.

(** End-to-end write-then-read composition theorem closing the verified stack
    from raw concrete memory bits through [OffsetmapWrite.om_update],
    [OffsetmapRead.om_find], and [Cvalue_core.cval_or_uninit]. *)
Theorem cvou_om_write_then_read_sound :
  forall sc le exact (cb : bool) validity offsets size v plevel m M o cw,
    1 <= sc ->
    wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_cvou sc v ->
    gamma_offsetmap le m M ->
    gamma_ival_in offsets o ->
    valid_access validity o size ->
    0 <= o -> o + size <= om_size m ->
    gamma_cvou_word le size v cw ->
    exists m',
      cvou_om_update le exact validity offsets size v plevel m = BitVal.Value m' /\
      wf_offsetmap m' /\
      wf_cvou sc (cvou_om_find le cb validity offsets size m') /\
      (if cb then
         gamma_cvou_word_conflated le size (cvou_om_find le true validity offsets size m')
                                   (mem_read_slice (mem_write_slice M o size cw) o)
       else
         gamma_cvou_word le size (cvou_om_find le false validity offsets size m')
                         (mem_read_slice (mem_write_slice M o size cw) o)).
Proof.
  intros sc le exact cb validity offsets size v plevel m M o cw
    Hsc Hwf Hwiv Hwval Hwv Hg Hgo Hva Ho Hbound Hcw.
  destruct (cvou_om_update_sound sc le exact validity offsets size v plevel m M o cw
              Hwf Hwiv Hwval Hwv Hg Hgo Hva Ho Hbound Hcw) as [m' [Hupd Hgm']].
  destruct (cvou_om_update_wf sc le exact validity offsets size v plevel m m' Hwf Hwv Hupd)
    as [Hwfm' Hszm'].
  exists m'. repeat split; try assumption.
  - apply cvou_om_find_wf; assumption.
  - apply cvou_om_find_sound; try assumption; lia.
Qed.
