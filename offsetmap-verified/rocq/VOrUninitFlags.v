From Stdlib Require Import ZArith Lia Bool.
From OffsetmapVerified Require Import BitVal VOrUninit.
Open Scope Z_scope.

(** Lightweight flag-only lattice and transfer functions for Frama-C
    [Cvalue.V_Or_Uninitialized], operating directly on [v_flags] without
    allocating dummy [v_or_uninit] / [VZero] wrappers.

    Every operation matches the exact flag projection of [VOrUninit] and
    [cvalue.ml::V_Or_Uninitialized] (while preserving the bug #6 [widen] fix
    and formalizing strong vs weak [unspecify_escaping_locals]). *)

(** ========================================================================= *)
(** 1. Flag-level concretization                                              *)
(** ========================================================================= *)

(** Flag-level bit concretization (for indeterminateness flags):
    - [CB_uninit] is allowed iff [v_init f = false]
    - [CB_esc] is allowed iff [v_esc f = true]
    - [CB_bit _] is always allowed at the flag layer (value layer constrains bits). *)
Definition gamma_flags_bit (f : v_flags) (b : cbit) : Prop :=
  match b with
  | CB_bit _ => True
  | CB_uninit => v_init f = false
  | CB_esc => v_esc f = true
  end.

Definition gamma_flags_word (w : Z) (f : v_flags) (cw : cword) : Prop :=
  forall k, 0 <= k < w -> gamma_flags_bit f (cw k).

Lemma gamma_bit_implies_flags : forall v b,
  gamma_bit v b -> gamma_flags_bit (vou_flags v) b.
Proof.
  intros [f s] [bit | | ] H; simpl in *; [exact I | exact H | exact H].
Qed.

Lemma gamma_v_implies_flags_word : forall le w v cw,
  gamma_v le w v cw -> gamma_flags_word w (vou_flags v) cw.
Proof.
  intros le w v cw H k Hk.
  apply gamma_bit_implies_flags.
  eapply gamma_v_implies_bits; eassumption.
Qed.

(** ========================================================================= *)
(** 2. Flag-only constructors, predicates, lattice ops, and transfers         *)
(** ========================================================================= *)

Definition vou_flags_make (initialized escaping : bool) : v_flags :=
  mk_v_flags initialized escaping.

Definition vou_flags_bottom : v_flags := mk_v_flags true false.
Definition vou_flags_uninitialized : v_flags := mk_v_flags false false.
Definition vou_flags_top : v_flags := mk_v_flags false true.

Definition vou_flags_is_initialized (f : v_flags) : bool :=
  v_init f.

Definition vou_flags_is_noesc (f : v_flags) : bool :=
  negb (v_esc f).

Definition vou_flags_is_indeterminate (f : v_flags) : bool :=
  negb (v_init f) || v_esc f.

Definition vou_flags_is_bottom (f : v_flags) (v_is_bot : bool) : bool :=
  v_is_bot && v_init f && negb (v_esc f).

Definition vou_flags_cardinal_zero_or_one (f : v_flags) (v_is_bot v_card01 : bool) : bool :=
  if v_init f && negb (v_esc f) then v_card01
  else if negb (v_init f) && v_esc f then false
  else v_is_bot.

Definition vou_flags_is_included (f1 f2 : v_flags) : bool :=
  implb (v_init f2) (v_init f1) && implb (v_esc f1) (v_esc f2).

Definition vou_flags_join (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2).

Definition vou_flags_narrow (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 || v_init f2) (v_esc f1 && v_esc f2).

Definition vou_flags_link (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2).

Definition vou_flags_meet (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 || v_init f2) (v_esc f1 && v_esc f2).

(** Verified widening on flags (fixes Frama-C bug #6 by joining both sides' flags). *)
Definition vou_flags_widen (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2).

Definition vou_flags_reduce_by_initializedness (pos : bool) (f : v_flags) : v_flags :=
  if pos then mk_v_flags true (v_esc f)
  else mk_v_flags (v_init f) false.

Definition vou_flags_reduce_by_danglingness (pos : bool) (f : v_flags) : v_flags :=
  if pos then mk_v_flags true (v_esc f)
  else mk_v_flags (v_init f) false.

Definition vou_flags_remove_indeterminateness (_ : v_flags) : v_flags :=
  mk_v_flags true false.

Definition vou_flags_extract_bits (f : v_flags) : v_flags := f.

Definition vou_flags_shift_bits (f : v_flags) : v_flags := f.

Definition vou_flags_merge_distinct_bits (f1 f2 : v_flags) : v_flags :=
  mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2).

Definition vou_flags_anisotropic_cast (f : v_flags) : v_flags := f.

(** Exact model of [cvalue.ml::V_Or_Uninitialized.unspecify_escaping_locals]:
    When [removed = true] (some local base was removed from the underlying value):
    - adds the escaping flag ([v_esc := true]) while preserving [v_init],
    - selects the filtered value [v'] iff [exact = true] (strong escaping);
      otherwise keeps the original [v] (weak escaping).
    When [removed = false], keeps flags and original value unchanged.
    Returns [(new_flags, use_filtered_value)]. *)
Definition vou_flags_unspecify_escaping_locals (exact removed : bool) (f : v_flags)
  : v_flags * bool :=
  if removed then
    (mk_v_flags (v_init f) true, exact)
  else
    (f, false).

(** ========================================================================= *)
(** 3. Lattice laws and bit-level soundness theorems                          *)
(** ========================================================================= *)

Theorem vou_flags_make_accessors : forall init esc,
  vou_flags_is_initialized (vou_flags_make init esc) = init /\
  vou_flags_is_noesc (vou_flags_make init esc) = negb esc /\
  vou_flags_is_indeterminate (vou_flags_make init esc) = (negb init || esc).
Proof.
  intros [] []; repeat split; reflexivity.
Qed.

Theorem vou_flags_is_included_refl : forall f,
  vou_flags_is_included f f = true.
Proof.
  intros [[] []]; reflexivity.
Qed.

Theorem vou_flags_is_included_trans : forall f1 f2 f3,
  vou_flags_is_included f1 f2 = true ->
  vou_flags_is_included f2 f3 = true ->
  vou_flags_is_included f1 f3 = true.
Proof.
  intros [[] []] [[] []] [[] []]; simpl; intros H1 H2; try reflexivity; discriminate.
Qed.

Theorem vou_flags_is_included_antisym : forall f1 f2,
  vou_flags_is_included f1 f2 = true ->
  vou_flags_is_included f2 f1 = true ->
  f1 = f2.
Proof.
  intros [[] []] [[] []]; simpl; intros H1 H2; try reflexivity; discriminate.
Qed.

Theorem vou_flags_is_included_iff : forall f1 f2,
  vou_flags_is_included f1 f2 = true <->
  (forall b, gamma_flags_bit f1 b -> gamma_flags_bit f2 b).
Proof.
  intros [i1 e1] [i2 e2].
  split.
  - intros Hincl [bit | | ] Hb; simpl in *.
    + exact I.
    + destruct i1, i2, e1, e2; simpl in *; try reflexivity; discriminate.
    + destruct i1, i2, e1, e2; simpl in *; try reflexivity; discriminate.
  - intros H.
    pose proof (H CB_uninit) as Hu.
    pose proof (H CB_esc) as He.
    simpl in Hu, He.
    destruct i1, i2, e1, e2; simpl in *; try reflexivity;
      try (specialize (Hu eq_refl); discriminate);
      try (specialize (He eq_refl); discriminate).
Qed.

Theorem vou_flags_join_lub : forall f1 f2 f,
  vou_flags_is_included (vou_flags_join f1 f2) f =
  (vou_flags_is_included f1 f && vou_flags_is_included f2 f).
Proof.
  intros [[] []] [[] []] [[] []]; reflexivity.
Qed.

Theorem vou_flags_join_sound : forall f1 f2 b,
  (gamma_flags_bit f1 b \/ gamma_flags_bit f2 b) ->
  gamma_flags_bit (vou_flags_join f1 f2) b.
Proof.
  intros [[] []] [[] []] [bit | | ] [H | H]; simpl in *; try exact I; try reflexivity; discriminate.
Qed.

Theorem vou_flags_narrow_glb : forall f1 f2 f,
  vou_flags_is_included f (vou_flags_narrow f1 f2) =
  (vou_flags_is_included f f1 && vou_flags_is_included f f2).
Proof.
  intros [[] []] [[] []] [[] []]; reflexivity.
Qed.

Theorem vou_flags_narrow_sound : forall f1 f2 b,
  gamma_flags_bit f1 b -> gamma_flags_bit f2 b ->
  gamma_flags_bit (vou_flags_narrow f1 f2) b.
Proof.
  intros [[] []] [[] []] [bit | | ] H1 H2; simpl in *; try exact I; try reflexivity; discriminate.
Qed.

Theorem vou_flags_link_eq_join : forall f1 f2,
  vou_flags_link f1 f2 = vou_flags_join f1 f2.
Proof.
  intros f1 f2; reflexivity.
Qed.

Theorem vou_flags_meet_eq_narrow : forall f1 f2,
  vou_flags_meet f1 f2 = vou_flags_narrow f1 f2.
Proof.
  intros f1 f2; reflexivity.
Qed.

Theorem vou_flags_widen_overapprox_join : forall f1 f2,
  vou_flags_is_included (vou_flags_join f1 f2) (vou_flags_widen f1 f2) = true.
Proof.
  intros [[] []] [[] []]; reflexivity.
Qed.

Theorem vou_flags_widen_sound : forall f1 f2 b,
  (gamma_flags_bit f1 b \/ gamma_flags_bit f2 b) ->
  gamma_flags_bit (vou_flags_widen f1 f2) b.
Proof.
  intros f1 f2 b H. apply vou_flags_join_sound; exact H.
Qed.

Theorem vou_flags_merge_distinct_bits_sound : forall f1 f2 b1 b2,
  gamma_flags_bit f1 b1 -> gamma_flags_bit f2 b2 ->
  gamma_flags_bit (vou_flags_merge_distinct_bits f1 f2) (cbit_merge b1 b2).
Proof.
  intros [[] []] [[] []] [x | | ] [y | | ] H1 H2; simpl in *;
    try exact I; try reflexivity; discriminate.
Qed.

Theorem vou_flags_reduce_by_initializedness_sound : forall (pos : bool) f b,
  gamma_flags_bit f b ->
  (if pos then b <> CB_uninit else b = CB_uninit) ->
  gamma_flags_bit (vou_flags_reduce_by_initializedness pos f) b.
Proof.
  intros [] [[] []] [x | | ] Hb Hcond; simpl in *;
    try exact I; try reflexivity; try discriminate; try contradiction.
Qed.

Theorem vou_flags_reduce_by_danglingness_sound : forall (pos : bool) f b,
  gamma_flags_bit f b ->
  (if pos then b = CB_esc else b <> CB_esc) ->
  gamma_flags_bit (vou_flags_reduce_by_danglingness pos f) b.
Proof.
  intros [] [[] []] [x | | ] Hb Hcond; simpl in *;
    try exact I; try reflexivity; try discriminate; try contradiction.
Qed.

Theorem vou_flags_remove_indeterminateness_sound : forall f b,
  gamma_flags_bit f b ->
  (exists bit, b = CB_bit bit) ->
  gamma_flags_bit (vou_flags_remove_indeterminateness f) b.
Proof.
  intros f b _ [bit ->]. exact I.
Qed.

Theorem vou_flags_unspecify_escaping_locals_sound : forall exact removed f f' use_v' b,
  vou_flags_unspecify_escaping_locals exact removed f = (f', use_v') ->
  (gamma_flags_bit f b -> gamma_flags_bit f' b) /\
  (removed = true -> gamma_flags_bit f' CB_esc) /\
  (use_v' = true -> exact = true /\ removed = true).
Proof.
  intros exact removed [i e] f' use_v' b Heq.
  unfold vou_flags_unspecify_escaping_locals in Heq.
  destruct removed; inversion Heq; subst; clear Heq.
  - split.
    + destruct b; simpl; intro H; [exact I | exact H | reflexivity].
    + split; [intros _; reflexivity | intros ->; split; reflexivity].
  - split; [intro H; exact H | split; [discriminate | discriminate]].
Qed.

(** ========================================================================= *)
(** 4. Exact projection correspondence with [VOrUninit.vou_*]                 *)
(** ========================================================================= *)

Theorem vou_flags_proj_is_bottom : forall v,
  vou_is_bottom v =
  vou_flags_is_bottom (vou_flags v) (match vou_val v with VBot => true | _ => false end).
Proof.
  intros [[i e] [| | lo hi r m |]]; simpl;
    destruct i, e; reflexivity.
Qed.

Theorem vou_flags_proj_cardinal_zero_or_one : forall v,
  vou_cardinal_zero_or_one v =
  vou_flags_cardinal_zero_or_one (vou_flags v)
    (match vou_val v with VBot => true | _ => false end)
    (match vou_val v with
     | VBot => true
     | VZero => true
     | VInt (Some a) (Some b) _ _ => Z.eqb a b
     | _ => false
     end).
Proof.
  intros [[i e] [| | [a|] [b|] r m |]]; simpl;
    destruct i, e; simpl; reflexivity.
Qed.

Theorem vou_flags_proj_is_included : forall v1 v2,
  vou_is_bottom v1 = false ->
  vou_is_included v1 v2 =
  (vou_flags_is_included (vou_flags v1) (vou_flags v2) &&
   v_scalar_is_included (vou_val v1) (vou_val v2)).
Proof.
  intros [f1 s1] [f2 s2] Hnb.
  unfold vou_is_included. rewrite Hnb. reflexivity.
Qed.

Theorem vou_flags_proj_join : forall v1 v2,
  vou_flags (vou_join v1 v2) = vou_flags_join (vou_flags v1) (vou_flags v2).
Proof.
  intros [[i1 e1] s1] [[i2 e2] s2].
  unfold vou_join, vou_flags_join.
  destruct (vou_is_bottom (mk_vou (mk_v_flags i1 e1) s1)) eqn:Hb1.
  - apply vou_is_bottom_spec in Hb1; simpl in Hb1; destruct Hb1 as (Hi1 & He1 & _); subst.
    destruct i2, e2; reflexivity.
  - destruct (vou_is_bottom (mk_vou (mk_v_flags i2 e2) s2)) eqn:Hb2.
    + apply vou_is_bottom_spec in Hb2; simpl in Hb2; destruct Hb2 as (Hi2 & He2 & _); subst.
      destruct i1, e1; reflexivity.
    + reflexivity.
Qed.

Theorem vou_flags_proj_narrow : forall v1 v2,
  vou_flags (vou_narrow v1 v2) = vou_flags_narrow (vou_flags v1) (vou_flags v2).
Proof.
  intros [f1 s1] [f2 s2]. reflexivity.
Qed.

Theorem vou_flags_proj_widen : forall v1 v2,
  vou_flags (vou_widen v1 v2) = vou_flags_widen (vou_flags v1) (vou_flags v2).
Proof.
  intros [[i1 e1] s1] [[i2 e2] s2].
  unfold vou_widen, vou_flags_widen.
  destruct (vou_is_bottom (mk_vou (mk_v_flags i1 e1) s1)) eqn:Hb1.
  - apply vou_is_bottom_spec in Hb1; simpl in Hb1; destruct Hb1 as (Hi1 & He1 & _); subst.
    destruct i2, e2; reflexivity.
  - destruct (vou_is_bottom (mk_vou (mk_v_flags i2 e2) s2)) eqn:Hb2.
    + apply vou_is_bottom_spec in Hb2; simpl in Hb2; destruct Hb2 as (Hi2 & He2 & _); subst.
      destruct i1, e1; reflexivity.
    + reflexivity.
Qed.

Theorem vou_flags_proj_reduce_by_initializedness : forall pos v,
  vou_flags (vou_reduce_by_initializedness pos v) =
  vou_flags_reduce_by_initializedness pos (vou_flags v).
Proof.
  intros [] [[i e] s]; simpl; [reflexivity | destruct i; reflexivity].
Qed.

Theorem vou_flags_proj_reduce_by_danglingness : forall pos v,
  vou_flags (vou_reduce_by_danglingness pos v) =
  vou_flags_reduce_by_danglingness pos (vou_flags v).
Proof.
  intros [] [[i e] s]; simpl; [destruct e; reflexivity | reflexivity].
Qed.

Theorem vou_flags_proj_remove_indeterminateness : forall v,
  vou_flags (vou_remove_indeterminateness v) =
  vou_flags_remove_indeterminateness (vou_flags v).
Proof.
  intros [f s]; reflexivity.
Qed.

Theorem vou_flags_proj_extract_bits : forall le start stop size v,
  vou_flags (vou_extract_bits le start stop size v) =
  vou_flags_extract_bits (vou_flags v).
Proof.
  intros le start stop size [f [| | [a|] [b|] r m |]]; unfold vou_extract_bits, vou_flags_extract_bits; simpl;
    try reflexivity;
    destruct ((start <? 0) || (stop <? start) || (size <=? stop)); try reflexivity.
  destruct ((extract_shift le start stop size =? 0) && (0 <=? a) && (b <? 2 ^ (stop - start + 1))); try reflexivity.
  destruct (Z.shiftr a (extract_shift le start stop size) / 2 ^ (stop - start + 1) =?
            Z.shiftr b (extract_shift le start stop size) / 2 ^ (stop - start + 1)); reflexivity.
Qed.

Theorem vou_flags_proj_shift_bits : forall sh v,
  vou_flags (vou_shift_bits sh v) =
  vou_flags_shift_bits (vou_flags v).
Proof.
  intros sh [f [| | lo hi r m |]]; unfold vou_shift_bits, vou_flags_shift_bits; simpl;
    destruct (sh <? 0); simpl; try reflexivity;
    destruct (sh =? 0); simpl; reflexivity.
Qed.

Theorem vou_flags_proj_merge_distinct_bits : forall cb v1 v2,
  vou_is_bottom v1 = false ->
  vou_is_bottom v2 = false ->
  vou_flags (vou_merge_distinct_bits cb v1 v2) =
  vou_flags_merge_distinct_bits (vou_flags v1) (vou_flags v2).
Proof.
  intros cb [f1 s1] [f2 s2] Hb1 Hb2.
  unfold vou_merge_distinct_bits, vou_flags_merge_distinct_bits.
  rewrite Hb1, Hb2; simpl.
  destruct s1 as [| | [a1|] hi1 r1 m1 |]; destruct s2 as [| | [a2|] hi2 r2 m2 |]; simpl;
    try reflexivity.
  destruct ((0 <=? a1) && (0 <=? a2)); reflexivity.
Qed.

Theorem vou_flags_proj_anisotropic_cast : forall size v,
  vou_flags (vou_anisotropic_cast size v) =
  vou_flags_anisotropic_cast (vou_flags v).
Proof.
  intros size [f [| | lo hi r m |]]; unfold vou_anisotropic_cast, vou_flags_anisotropic_cast; simpl;
    try reflexivity.
  destruct (size <=? 0); reflexivity.
Qed.

Theorem vou_flags_uninitialized_proj :
  vou_flags_uninitialized = vou_flags vou_uninitialized.
Proof.
  reflexivity.
Qed.

Theorem vou_flags_uninitialized_sound : forall w cw,
  (forall k, 0 <= k < w -> cw k = CB_uninit) ->
  gamma_flags_word w vou_flags_uninitialized cw.
Proof.
  intros w cw H k Hk.
  rewrite H by exact Hk.
  reflexivity.
Qed.

Theorem vou_flags_top_proj :
  vou_flags_top = vou_flags vou_top.
Proof.
  reflexivity.
Qed.

Theorem vou_flags_top_sound : forall w cw,
  gamma_flags_word w vou_flags_top cw.
Proof.
  intros w cw k _.
  destruct (cw k); [exact I | reflexivity | reflexivity].
Qed.
