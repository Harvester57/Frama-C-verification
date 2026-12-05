From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal.
Import ListNotations.
Open Scope Z_scope.

(** Abstract bit-value lattice with isotropy and initialized/escaping flags,
    mirroring Frama-C Cvalue.V_Or_Uninitialized and fixing the widen flag bug. *)

Record v_flags : Type := mk_v_flags {
  v_init : bool;
  v_esc  : bool
}.

Inductive v_scalar : Type :=
| VBot
| VZero
| VInt (lo hi : option Z) (rem modu : Z)
| VTop.

Record v_or_uninit : Type := mk_vou {
  vou_flags : v_flags;
  vou_val   : v_scalar
}.

(** Decidable structural equality (for Offsetmap slice coalescing). *)

Definition opt_Z_eqb (x y : option Z) : bool :=
  match x, y with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Lemma opt_Z_eqb_iff : forall x y, opt_Z_eqb x y = true <-> x = y.
Proof.
  intros [a|] [b|]; simpl; try (split; [discriminate | congruence]).
  - rewrite Z.eqb_eq. split; intro H; congruence.
  - split; intro H; reflexivity.
Qed.

Definition v_flags_eqb (f1 f2 : v_flags) : bool :=
  Bool.eqb (v_init f1) (v_init f2) && Bool.eqb (v_esc f1) (v_esc f2).

Lemma v_flags_eqb_iff : forall f1 f2, v_flags_eqb f1 f2 = true <-> f1 = f2.
Proof.
  intros [i1 e1] [i2 e2]. unfold v_flags_eqb; simpl.
  rewrite andb_true_iff, !Bool.eqb_true_iff.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Definition v_scalar_eqb (s1 s2 : v_scalar) : bool :=
  match s1, s2 with
  | VBot, VBot => true
  | VZero, VZero => true
  | VTop, VTop => true
  | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 =>
      opt_Z_eqb lo1 lo2 && opt_Z_eqb hi1 hi2 && Z.eqb r1 r2 && Z.eqb m1 m2
  | _, _ => false
  end.

Lemma v_scalar_eqb_iff : forall s1 s2, v_scalar_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [| | lo1 hi1 r1 m1 |] [| | lo2 hi2 r2 m2 |]; simpl;
    try (split; [discriminate | congruence]);
    try (split; [intros _; reflexivity | intros _; reflexivity]).
  rewrite !andb_true_iff, !opt_Z_eqb_iff, !Z.eqb_eq.
  split.
  - intros (((-> & ->) & ->) & ->). reflexivity.
  - intro H; inversion H; repeat split.
Qed.

Definition vou_eqb (v1 v2 : v_or_uninit) : bool :=
  v_flags_eqb (vou_flags v1) (vou_flags v2) && v_scalar_eqb (vou_val v1) (vou_val v2).

Lemma vou_eqb_iff : forall v1 v2, vou_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [f1 s1] [f2 s2]. unfold vou_eqb; simpl.
  rewrite andb_true_iff, v_flags_eqb_iff, v_scalar_eqb_iff.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

(** Well-formedness and concretization semantics. *)

Definition wf_v_scalar (s : v_scalar) : Prop :=
  match s with
  | VBot | VZero | VTop => True
  | VInt lo hi rem modu => wf_ival_in (IRange lo hi rem modu)
  end.

Definition wf_vou (v : v_or_uninit) : Prop :=
  wf_v_scalar (vou_val v).

Definition gamma_bit (v : v_or_uninit) (b : cbit) : Prop :=
  match b with
  | CB_uninit => v_init (vou_flags v) = false
  | CB_esc => v_esc (vou_flags v) = true
  | CB_bit bit =>
      match vou_val v with
      | VBot => False
      | VZero => bit = false
      | VInt _ _ _ _ => True
      | VTop => True
      end
  end.

Definition gamma_v (le : bool) (w : Z) (v : v_or_uninit) (cw : cword) : Prop :=
  match vou_val v with
  | VBot | VZero | VTop =>
      forall k, 0 <= k < w -> gamma_bit v (cw k)
  | VInt lo hi rem modu =>
      exists n,
        gamma_ival_in (IRange lo hi rem modu) n /\
        forall k, 0 <= k < w ->
          match cw k with
          | CB_bit bit => bit = Z.testbit n (bit_pos le w k)
          | CB_uninit => v_init (vou_flags v) = false
          | CB_esc => v_esc (vou_flags v) = true
          end
  end.

(** Conflated-bottom word concretization (for scalar reads with conflate_bottom = true,
    where any uninitialized or escaping bit makes the read indeterminate). *)

Definition gamma_v_conflated (le : bool) (w : Z) (v : v_or_uninit) (cw : cword) : Prop :=
  (cword_has_uninit w cw /\ v_init (vou_flags v) = false /\
   (cword_has_esc w cw -> v_esc (vou_flags v) = true)) \/
  (cword_has_esc w cw /\ v_esc (vou_flags v) = true /\
   (cword_has_uninit w cw -> v_init (vou_flags v) = false)) \/
  gamma_v le w v cw.

(** Value-level concretization (for typed narrow and value-level lattice laws). *)

Inductive cval : Type :=
| CV_int (n : Z)
| CV_uninit
| CV_esc.

Definition gamma_vou_val (v : v_or_uninit) (cv : cval) : Prop :=
  match cv with
  | CV_uninit => v_init (vou_flags v) = false
  | CV_esc => v_esc (vou_flags v) = true
  | CV_int n =>
      match vou_val v with
      | VBot => False
      | VZero => n = 0
      | VInt lo hi rem modu => gamma_ival_in (IRange lo hi rem modu) n
      | VTop => True
      end
  end.

(** Canonical constructors and basic predicates. *)

Definition mk_v_int (lo hi : option Z) (rem modu : Z) : v_scalar :=
  match lo, hi with
  | Some a, Some b => if Z.eqb a 0 && Z.eqb b 0 then VZero else VInt (Some a) (Some b) rem modu
  | None, None => if Z.eqb modu 1 then VTop else VInt None None rem modu
  | _, _ => VInt lo hi rem modu
  end.

Arguments mk_v_int : simpl never.

Definition vou_bottom : v_or_uninit := mk_vou (mk_v_flags true false) VBot.
Definition vou_uninitialized : v_or_uninit := mk_vou (mk_v_flags false false) VBot.
Definition vou_zero : v_or_uninit := mk_vou (mk_v_flags true false) VZero.
Definition vou_top : v_or_uninit := mk_vou (mk_v_flags false true) VTop.
Definition vou_merge_neutral_element : v_or_uninit := vou_zero.

Definition vou_singleton (z : Z) : v_or_uninit :=
  mk_vou (mk_v_flags true false) (mk_v_int (Some z) (Some z) 0 1).

Definition vou_of_ival (iv : ival_in) : v_or_uninit :=
  match iv with
  | IBot => vou_bottom
  | IRange lo hi rem modu => mk_vou (mk_v_flags true false) (mk_v_int lo hi rem modu)
  end.

Definition vou_is_bottom (v : v_or_uninit) : bool :=
  match vou_val v with
  | VBot => v_init (vou_flags v) && negb (v_esc (vou_flags v))
  | _ => false
  end.

Definition vou_is_isotropic (v : v_or_uninit) : bool :=
  match vou_val v with
  | VBot | VZero | VTop => true
  | VInt _ _ _ _ => false
  end.

Definition vou_topify (v : v_or_uninit) : v_or_uninit :=
  match vou_val v with
  | VInt _ _ _ _ => mk_vou (vou_flags v) VTop
  | _ => v
  end.

Definition vou_anisotropic_cast (size : Z) (v : v_or_uninit) : v_or_uninit :=
  if vou_is_isotropic v then v
  else if size <=? 0 then vou_topify v
  else v.

(** Basic well-formedness and concretization lemmas. *)

Theorem vou_bottom_wf : wf_vou vou_bottom.
Proof. exact I. Qed.

Theorem vou_uninitialized_wf : wf_vou vou_uninitialized.
Proof. exact I. Qed.

Theorem vou_zero_wf : wf_vou vou_zero.
Proof. exact I. Qed.

Theorem vou_top_wf : wf_vou vou_top.
Proof. exact I. Qed.

Lemma mk_v_int_wf : forall lo hi rem modu,
  wf_ival_in (IRange lo hi rem modu) ->
  wf_v_scalar (mk_v_int lo hi rem modu).
Proof.
  intros [a|] [b|] rem modu Hwf; unfold mk_v_int; simpl in *; try exact Hwf.
  - destruct ((a =? 0) && (b =? 0)); [exact I | exact Hwf].
  - destruct (Z.eqb modu 1); [exact I | exact Hwf].
Qed.

Theorem vou_singleton_wf : forall z, wf_vou (vou_singleton z).
Proof.
  intro z. apply mk_v_int_wf. apply wf_ival_in_singleton.
Qed.

Theorem vou_of_ival_wf : forall iv, wf_ival_in iv -> wf_vou (vou_of_ival iv).
Proof.
  intros [| lo hi rem modu] Hwf; [exact I | apply mk_v_int_wf; exact Hwf].
Qed.

Lemma gamma_v_eq_on : forall le w v cw1 cw2,
  cword_eq_on w cw1 cw2 ->
  gamma_v le w v cw1 ->
  gamma_v le w v cw2.
Proof.
  intros le w [f [| | lo hi r m |]] cw1 cw2 Heq H; simpl in *.
  - intros k Hk. rewrite <- Heq by exact Hk. apply H; exact Hk.
  - intros k Hk. rewrite <- Heq by exact Hk. apply H; exact Hk.
  - destruct H as [n [Hn Hk]]. exists n. split; [exact Hn |].
    intros k Hkr. rewrite <- Heq by exact Hkr. apply Hk; exact Hkr.
  - intros k Hk. rewrite <- Heq by exact Hk. apply H; exact Hk.
Qed.

Lemma gamma_v_conflated_eq_on : forall le w v cw1 cw2,
  cword_eq_on w cw1 cw2 ->
  gamma_v_conflated le w v cw1 ->
  gamma_v_conflated le w v cw2.
Proof.
  intros le w v cw1 cw2 Heq H.
  assert (Hu : cword_has_uninit w cw1 <-> cword_has_uninit w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Heq by exact Hk | rewrite Heq by exact Hk]; exact Hc. }
  assert (He : cword_has_esc w cw1 <-> cword_has_esc w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Heq by exact Hk | rewrite Heq by exact Hk]; exact Hc. }
  destruct H as [(Hu1 & Hi & Hesc) | [(He1 & Hesc & Hiu) | Hgv]].
  - left. repeat split; [apply Hu; exact Hu1 | exact Hi | intro; apply Hesc; apply He; assumption].
  - right; left. repeat split; [apply He; exact He1 | exact Hesc | intro; apply Hiu; apply Hu; assumption].
  - right; right. eapply gamma_v_eq_on; eassumption.
Qed.

Lemma gamma_v_implies_bits : forall le w v cw k,
  gamma_v le w v cw -> 0 <= k < w -> gamma_bit v (cw k).
Proof.
  intros le w [f [| | lo hi r m |]] cw k H Hk; simpl in *;
    try (apply H; exact Hk).
  destruct H as [n [_ Hbits]]. specialize (Hbits k Hk).
  destruct (cw k); [exact I | exact Hbits | exact Hbits].
Qed.

Lemma gamma_v_isotropic_iff : forall le w v cw,
  vou_is_isotropic v = true ->
  (gamma_v le w v cw <-> forall k, 0 <= k < w -> gamma_bit v (cw k)).
Proof.
  intros le w [f [| | lo hi r m |]] cw Hiso; simpl in *; try discriminate; tauto.
Qed.

Lemma gamma_v_to_conflated : forall le w v cw,
  gamma_v le w v cw -> gamma_v_conflated le w v cw.
Proof.
  intros le w v cw H. right; right; exact H.
Qed.

Lemma gamma_v_conflated_all_bits : forall le w v cw,
  cword_all_bits w cw ->
  (gamma_v_conflated le w v cw <-> gamma_v le w v cw).
Proof.
  intros le w v cw Hall.
  split; [| apply gamma_v_to_conflated].
  intros [[[k [Hk Hu]] _] | [[[k [Hk He]] _] | Hgv]].
  - destruct (Hall k Hk) as [b Hb]. congruence.
  - destruct (Hall k Hk) as [b Hb]. congruence.
  - exact Hgv.
Qed.

Lemma mk_v_int_gamma_v : forall le w f lo hi rem modu cw,
  wf_ival_in (IRange lo hi rem modu) ->
  gamma_v le w (mk_vou f (VInt lo hi rem modu)) cw ->
  gamma_v le w (mk_vou f (mk_v_int lo hi rem modu)) cw.
Proof.
  intros le w f lo hi rem modu cw Hwf H.
  unfold mk_v_int.
  destruct lo as [a|], hi as [b|]; simpl in *; try exact H.
  - destruct ((a =? 0) && (b =? 0)) eqn:E0; [| exact H].
    apply andb_true_iff in E0; destruct E0 as [Ea Eb].
    apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb.
    destruct H as [n [Hn Hbits]].
    assert (Hn0 : n = 0) by (simpl in Hn; lia). subst n.
    intros k Hk. specialize (Hbits k Hk).
    destruct (cw k); [| exact Hbits | exact Hbits].
    rewrite Z.bits_0 in Hbits. exact Hbits.
  - destruct (Z.eqb modu 1); [| exact H].
    destruct H as [n [_ Hbits]].
    intros k Hk. specialize (Hbits k Hk).
    destruct (cw k); [exact I | exact Hbits | exact Hbits].
Qed.

Lemma mk_v_int_gamma_val : forall f lo hi rem modu cv,
  gamma_vou_val (mk_vou f (VInt lo hi rem modu)) cv ->
  gamma_vou_val (mk_vou f (mk_v_int lo hi rem modu)) cv.
Proof.
  intros f lo hi rem modu [n | | ] H; unfold mk_v_int; simpl in *; try exact H.
  destruct lo as [a|], hi as [b|]; simpl in *; try exact H.
  - destruct ((a =? 0) && (b =? 0)) eqn:E0; [| exact H].
    apply andb_true_iff in E0; destruct E0 as [Ea Eb].
    apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; lia.
  - destruct (Z.eqb modu 1); [exact I | exact H].
Qed.

Lemma vou_is_bottom_spec : forall v,
  vou_is_bottom v = true <->
  (v_init (vou_flags v) = true /\ v_esc (vou_flags v) = false /\ vou_val v = VBot).
Proof.
  intros [[init esc] [| | lo hi r m |]]; simpl;
    try (split; [discriminate | intros (_ & _ & H); discriminate]).
  destruct init, esc; simpl; split; try discriminate; try (intros [H1 [H2 _]]; discriminate); auto.
Qed.

Theorem vou_is_bottom_empty : forall v le w cw,
  0 < w -> vou_is_bottom v = true -> ~ gamma_v le w v cw.
Proof.
  intros v le w cw Hw Hbot Hgv.
  apply vou_is_bottom_spec in Hbot.
  destruct v as [[init esc] s]; simpl in *.
  destruct Hbot as (Hi & He & Hs); subst.
  specialize (Hgv 0 (ltac:(lia))).
  destruct (cw 0); simpl in Hgv; congruence || exact Hgv.
Qed.

Theorem vou_is_bottom_empty_conflated : forall v le w cw,
  0 < w -> vou_is_bottom v = true -> ~ gamma_v_conflated le w v cw.
Proof.
  intros v le w cw Hw Hbot Hc.
  pose proof Hbot as Hbot'.
  apply vou_is_bottom_spec in Hbot'.
  destruct Hbot' as (Hi & He & Hs).
  destruct Hc as [(_ & Hif & _) | [(_ & Hef & _) | Hgv]].
  - congruence.
  - congruence.
  - exact (vou_is_bottom_empty v le w cw Hw Hbot Hgv).
Qed.

Theorem vou_topify_wf : forall v, wf_vou v -> wf_vou (vou_topify v).
Proof.
  intros [f [| | lo hi r m |]] Hwf; simpl in *; exact I.
Qed.

Theorem vou_topify_isotropic : forall v, vou_is_isotropic (vou_topify v) = true.
Proof.
  intros [f [| | lo hi r m |]]; reflexivity.
Qed.

Theorem vou_topify_sound : forall le w v cw,
  gamma_v le w v cw -> gamma_v le w (vou_topify v) cw.
Proof.
  intros le w [f [| | lo hi r m |]] cw H; simpl in *; try exact H.
  destruct H as [n [_ Hbits]].
  intros k Hk. specialize (Hbits k Hk).
  destruct (cw k); [exact I | exact Hbits | exact Hbits].
Qed.

Theorem vou_anisotropic_cast_wf : forall size v,
  wf_vou v -> wf_vou (vou_anisotropic_cast size v).
Proof.
  intros size v Hwf. unfold vou_anisotropic_cast.
  destruct (vou_is_isotropic v); [exact Hwf |].
  destruct (size <=? 0); [apply vou_topify_wf; exact Hwf | exact Hwf].
Qed.

Theorem vou_anisotropic_cast_sound : forall le size v cw,
  gamma_v le size v cw -> gamma_v le size (vou_anisotropic_cast size v) cw.
Proof.
  intros le size v cw H. unfold vou_anisotropic_cast.
  destruct (vou_is_isotropic v); [exact H |].
  destruct (size <=? 0); [apply vou_topify_sound; exact H | exact H].
Qed.

(** Bit extraction (exact on singletons and non-wrapping ranges, sound everywhere). *)

Definition vou_extract_bits (le : bool) (start stop size : Z) (v : v_or_uninit) : v_or_uninit :=
  match vou_val v with
  | VBot | VZero | VTop => v
  | VInt lo hi rem modu =>
      if (start <? 0) || (stop <? start) || (size <=? stop) then
        mk_vou (vou_flags v) VTop
      else
        let w := stop - start + 1 in
        let sh := extract_shift le start stop size in
        let m2 := 2 ^ w in
        match lo, hi with
        | Some a, Some b =>
            if Z.eqb sh 0 && (0 <=? a) && (b <? m2) then
              mk_vou (vou_flags v) (mk_v_int (Some a) (Some b) rem modu)
            else
              let qlo := Z.shiftr a sh in
              let qhi := Z.shiftr b sh in
              if Z.eqb (qlo / m2) (qhi / m2) then
                mk_vou (vou_flags v) (mk_v_int (Some (qlo mod m2)) (Some (qhi mod m2)) 0 1)
              else
                mk_vou (vou_flags v) (mk_v_int (Some 0) (Some (m2 - 1)) 0 1)
        | _, _ =>
            mk_vou (vou_flags v) (mk_v_int (Some 0) (Some (m2 - 1)) 0 1)
        end
  end.

Lemma shiftr_le_mono : forall a b sh,
  0 <= sh -> a <= b -> Z.shiftr a sh <= Z.shiftr b sh.
Proof.
  intros a b sh Hsh Hab.
  rewrite !Z.shiftr_div_pow2 by exact Hsh.
  apply Z.div_le_mono; [apply Z.pow_pos_nonneg; lia | exact Hab].
Qed.

Lemma mod_le_same_quot : forall a b m,
  0 < m -> a <= b -> a / m = b / m -> a mod m <= b mod m.
Proof.
  intros a b m Hm Hab Hq.
  pose proof (Z.div_mod a m (ltac:(lia))).
  pose proof (Z.div_mod b m (ltac:(lia))).
  nia.
Qed.

Theorem vou_extract_bits_wf : forall le start stop size v,
  wf_vou v -> wf_vou (vou_extract_bits le start stop size v).
Proof.
  intros le start stop size [f [| | lo hi r m |]] Hwf; unfold vou_extract_bits, wf_vou in *; try exact I.
  simpl vou_val in *.
  destruct ((start <? 0) || (stop <? start) || (size <=? stop)) eqn:Hbad; [exact I |].
  apply orb_false_iff in Hbad; destruct Hbad as [Hbad1 Hsz].
  apply orb_false_iff in Hbad1; destruct Hbad1 as [Hs Hss].
  apply Z.ltb_ge in Hs; apply Z.ltb_ge in Hss; apply Z.leb_gt in Hsz.
  assert (Hm2 : 0 < 2 ^ (stop - start + 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hsh : 0 <= extract_shift le start stop size) by (destruct le; unfold extract_shift; lia).
  destruct lo as [a|], hi as [b|]; try (apply mk_v_int_wf; simpl; repeat split; try lia; apply Z.mod_1_r).
  destruct Hwf as (Hm & Hr & Ha & Hb & Hab).
  destruct ((extract_shift le start stop size =? 0) && (0 <=? a) && (b <? 2 ^ (stop - start + 1))) eqn:Hnoop.
  - apply mk_v_int_wf. simpl. repeat split; lia || assumption.
  - destruct (Z.shiftr a (extract_shift le start stop size) / 2 ^ (stop - start + 1) =?
              Z.shiftr b (extract_shift le start stop size) / 2 ^ (stop - start + 1)) eqn:Hq.
    + apply Z.eqb_eq in Hq.
      apply mk_v_int_wf. simpl. repeat split; try lia; try apply Z.mod_1_r.
      * pose proof (Z.mod_pos_bound (Z.shiftr a (extract_shift le start stop size)) (2 ^ (stop - start + 1)) Hm2).
        pose proof (Z.mod_pos_bound (Z.shiftr b (extract_shift le start stop size)) (2 ^ (stop - start + 1)) Hm2).
        apply mod_le_same_quot; [exact Hm2 | apply shiftr_le_mono; assumption | exact Hq].
    + apply mk_v_int_wf. simpl. repeat split; try lia; apply Z.mod_1_r.
Qed.

Theorem vou_extract_bits_sound : forall le start stop size v cw,
  wf_vou v ->
  0 <= start -> start <= stop -> stop < size ->
  gamma_v le size v cw ->
  gamma_v le (stop - start + 1) (vou_extract_bits le start stop size v) (cword_slice cw start).
Proof.
  intros le start stop size [f [| | lo hi r m |]] cw Hwf Hs Hss Hsz Hgv; unfold vou_extract_bits; simpl vou_val; simpl vou_flags.
  - intros j Hj. unfold cword_slice. apply Hgv. lia.
  - intros j Hj. unfold cword_slice. apply Hgv. lia.
  - replace ((start <? 0) || (stop <? start) || (size <=? stop)) with false.
    2:{ symmetry. apply orb_false_iff; split; [apply orb_false_iff; split |];
        first [apply Z.ltb_ge; lia | apply Z.leb_gt; lia]. }
    destruct Hgv as [n [Hn Hbits]].
    set (w := stop - start + 1).
    set (sh := extract_shift le start stop size).
    set (m2 := 2 ^ w).
    assert (Hm2 : 0 < m2) by (unfold m2, w; apply Z.pow_pos_nonneg; lia).
    assert (Hsh : 0 <= sh) by (destruct le; unfold sh, extract_shift; lia).
    assert (Hext_bits : forall j, 0 <= j < w ->
      match cword_slice cw start j with
      | CB_bit bit => bit = Z.testbit (extract_int le start stop size n) (bit_pos le w j)
      | CB_uninit => v_init f = false
      | CB_esc => v_esc f = true
      end).
    { intros j Hj. unfold cword_slice.
      specialize (Hbits (start + j) (ltac:(lia))).
      destruct (cw (start + j)); [| exact Hbits | exact Hbits].
      rewrite Hbits. symmetry. apply extract_int_testbit; assumption. }
    assert (Hext_range : 0 <= extract_int le start stop size n < m2)
      by (apply extract_int_range; exact Hss).
    destruct lo as [a|], hi as [b|].
    + destruct Hwf as (Hm & Hr & Ha & Hb & Hab).
      destruct Hn as (Han & Hnb & Hnm).
      destruct ((sh =? 0) && (0 <=? a) && (b <? m2)) eqn:Hnoop.
      * apply andb_true_iff in Hnoop; destruct Hnoop as [Hnoop1 Hbm2].
        apply andb_true_iff in Hnoop1; destruct Hnoop1 as [Hsh0 Ha0].
        apply Z.eqb_eq in Hsh0; apply Z.leb_le in Ha0; apply Z.ltb_lt in Hbm2.
        apply mk_v_int_gamma_v; [simpl; repeat split; lia || assumption |].
        exists n. split; [simpl; repeat split; lia || assumption |].
        intros j Hj.
        assert (Hext_id : extract_int le start stop size n = n).
        { unfold extract_int. fold sh w m2. rewrite Hsh0, Z.shiftr_0_r.
          apply Z.mod_small. simpl in Han, Hnb; lia. }
        rewrite <- Hext_id. apply Hext_bits; exact Hj.
      * destruct (Z.shiftr a sh / m2 =? Z.shiftr b sh / m2) eqn:Hq.
        -- apply Z.eqb_eq in Hq.
           assert (Hqle : Z.shiftr a sh <= Z.shiftr n sh /\ Z.shiftr n sh <= Z.shiftr b sh).
           { split; apply shiftr_le_mono; simpl in Han, Hnb; lia || assumption. }
           assert (Hqeq1 : Z.shiftr a sh / m2 = Z.shiftr n sh / m2).
           { assert (Z.shiftr a sh / m2 <= Z.shiftr n sh / m2) by (apply Z.div_le_mono; lia).
             assert (Z.shiftr n sh / m2 <= Z.shiftr b sh / m2) by (apply Z.div_le_mono; lia).
             lia. }
           assert (Hlo_le : Z.shiftr a sh mod m2 <= Z.shiftr n sh mod m2)
             by (apply mod_le_same_quot; [exact Hm2 | lia | exact Hqeq1]).
           assert (Hhi_le : Z.shiftr n sh mod m2 <= Z.shiftr b sh mod m2)
             by (apply mod_le_same_quot; [exact Hm2 | lia | lia]).
           apply mk_v_int_gamma_v.
           { simpl. repeat split; try lia; try apply Z.mod_1_r. }
           exists (extract_int le start stop size n).
           split; [simpl; unfold extract_int; fold sh w m2; repeat split; try lia; apply Z.mod_1_r | exact Hext_bits].
        -- apply mk_v_int_gamma_v.
           { simpl. repeat split; try lia; apply Z.mod_1_r. }
           exists (extract_int le start stop size n).
           split; [simpl; repeat split; try lia; apply Z.mod_1_r | exact Hext_bits].
    + apply mk_v_int_gamma_v; [simpl; repeat split; try lia; apply Z.mod_1_r |].
      exists (extract_int le start stop size n).
      split; [simpl; repeat split; try lia; apply Z.mod_1_r | exact Hext_bits].
    + apply mk_v_int_gamma_v; [simpl; repeat split; try lia; apply Z.mod_1_r |].
      exists (extract_int le start stop size n).
      split; [simpl; repeat split; try lia; apply Z.mod_1_r | exact Hext_bits].
    + apply mk_v_int_gamma_v; [simpl; repeat split; try lia; apply Z.mod_1_r |].
      exists (extract_int le start stop size n).
      split; [simpl; repeat split; try lia; apply Z.mod_1_r | exact Hext_bits].
  - intros j Hj. unfold cword_slice. apply Hgv. lia.
Qed.

Lemma vou_extract_bits_bounds : forall le start stop size v lo hi r m,
  wf_vou v ->
  0 <= start -> start <= stop -> stop < size ->
  vou_val (vou_extract_bits le start stop size v) = VInt lo hi r m ->
  exists a b, lo = Some a /\ hi = Some b /\ 0 <= a /\ b < 2 ^ (stop - start + 1).
Proof.
  intros le start stop size [f [| | lo0 hi0 r0 m0 |]] lo hi r m Hwf Hs Hss Hsz Heq;
    unfold vou_extract_bits in Heq; simpl in Heq; try discriminate.
  replace ((start <? 0) || (stop <? start) || (size <=? stop)) with false in Heq.
  2:{ symmetry. apply orb_false_iff; split; [apply orb_false_iff; split |];
      first [apply Z.ltb_ge; lia | apply Z.leb_gt; lia]. }
  set (w := stop - start + 1) in *.
  set (sh := extract_shift le start stop size) in *.
  set (m2 := 2 ^ w) in *.
  assert (Hm2 : 0 < m2) by (unfold m2, w; apply Z.pow_pos_nonneg; lia).
  assert (Hmk : forall a b r' m',
    0 <= a -> b < m2 -> mk_v_int (Some a) (Some b) r' m' = VInt lo hi r m ->
    exists a' b', lo = Some a' /\ hi = Some b' /\ 0 <= a' /\ b' < m2).
  { intros a b r' m' Ha Hb Hmk.
    unfold mk_v_int in Hmk.
    destruct ((a =? 0) && (b =? 0)); [discriminate |].
    inversion Hmk; subst. exists a, b. repeat split; assumption. }
  destruct lo0 as [a|], hi0 as [b|];
    try (eapply Hmk; [| | exact Heq]; lia).
  destruct ((sh =? 0) && (0 <=? a) && (b <? m2)) eqn:Hnoop.
  - apply andb_true_iff in Hnoop; destruct Hnoop as [Hnoop1 Hbm2].
    apply andb_true_iff in Hnoop1; destruct Hnoop1 as [_ Ha0].
    apply Z.leb_le in Ha0; apply Z.ltb_lt in Hbm2.
    eapply Hmk; [| | exact Heq]; [exact Ha0 | exact Hbm2].
  - destruct (Z.shiftr a sh / m2 =? Z.shiftr b sh / m2) eqn:Hq.
    + pose proof (Z.mod_pos_bound (Z.shiftr a sh) m2 Hm2).
      pose proof (Z.mod_pos_bound (Z.shiftr b sh) m2 Hm2).
      eapply Hmk; [| | exact Heq]; lia.
    + eapply Hmk; [| | exact Heq]; lia.
Qed.

(** Bit shifting (left-shifting integer value by sh >= 0 bits). *)

Definition opt_mul (p : Z) (o : option Z) : option Z :=
  match o with
  | None => None
  | Some a => Some (a * p)
  end.

Definition vou_shift_bits (sh : Z) (v : v_or_uninit) : v_or_uninit :=
  if sh <? 0 then vou_topify v
  else if Z.eqb sh 0 then v
  else
    match vou_val v with
    | VBot | VZero | VTop => v
    | VInt lo hi rem modu =>
        let p := 2 ^ sh in
        mk_vou (vou_flags v) (mk_v_int (opt_mul p lo) (opt_mul p hi) (rem * p) (modu * p))
    end.

Theorem vou_shift_bits_wf : forall sh v,
  wf_vou v -> wf_vou (vou_shift_bits sh v).
Proof.
  intros sh [f s] Hwf. unfold vou_shift_bits.
  destruct (sh <? 0) eqn:Hlt; [apply vou_topify_wf; exact Hwf |].
  destruct (sh =? 0) eqn:Heq; [exact Hwf |].
  apply Z.ltb_ge in Hlt.
  destruct s as [| | lo hi r m |]; simpl in *; try exact I.
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hlh).
  set (p := 2 ^ sh).
  assert (Hp : 0 < p) by (unfold p; apply Z.pow_pos_nonneg; lia).
  apply mk_v_int_wf. simpl.
  repeat split; try nia.
  - destruct lo as [a|]; simpl; [| exact I].
    rewrite Z.mul_mod_distr_r by lia. rewrite Hlo. reflexivity.
  - destruct hi as [b|]; simpl; [| exact I].
    rewrite Z.mul_mod_distr_r by lia. rewrite Hhi. reflexivity.
  - destruct lo as [a|], hi as [b|]; simpl; try exact I; nia.
Qed.

(** Masked word concretization with decidable boolean masks for OffsetmapRead. *)

Definition gamma_v_masked (le : bool) (w : Z) (P : Z -> bool) (v : v_or_uninit) (cw : cword) : Prop :=
  match vou_val v with
  | VBot | VZero | VTop =>
      (forall k, 0 <= k < w -> P k = true -> gamma_bit v (cw k)) /\
      (forall k, 0 <= k < w -> P k = false -> cw k = CB_bit false)
  | VInt lo hi rem modu =>
      exists n,
        gamma_ival_in (IRange lo hi rem modu) n /\
        0 <= n < 2 ^ w /\
        (forall k, 0 <= k < w -> P k = false ->
           cw k = CB_bit false /\ Z.testbit n (bit_pos le w k) = false) /\
        (forall k, 0 <= k < w -> P k = true ->
           match cw k with
           | CB_bit bit => bit = Z.testbit n (bit_pos le w k)
           | CB_uninit => v_init (vou_flags v) = false
           | CB_esc => v_esc (vou_flags v) = true
           end)
  end.

Definition gamma_v_masked_conflated (le : bool) (w : Z) (P : Z -> bool) (v : v_or_uninit) (cw : cword) : Prop :=
  (forall k, 0 <= k < w -> P k = false -> cw k = CB_bit false) /\
  ((cword_has_uninit w cw /\ v_init (vou_flags v) = false /\
    (cword_has_esc w cw -> v_esc (vou_flags v) = true)) \/
   (cword_has_esc w cw /\ v_esc (vou_flags v) = true /\
    (cword_has_uninit w cw -> v_init (vou_flags v) = false)) \/
   gamma_v_masked le w P v cw).

Lemma gamma_v_masked_to_conflated : forall le w P v cw,
  gamma_v_masked le w P v cw -> gamma_v_masked_conflated le w P v cw.
Proof.
  intros le w P [f [| | lo hi r m |]] cw H; simpl in *.
  - split; [exact (proj2 H) | right; right; exact H].
  - split; [exact (proj2 H) | right; right; exact H].
  - destruct H as (n & Hn & Hrng & Hout & Hin).
    split; [intros k Hk Hp; exact (proj1 (Hout k Hk Hp)) |].
    right; right. exists n. exact (conj Hn (conj Hrng (conj Hout Hin))).
  - split; [exact (proj2 H) | right; right; exact H].
Qed.

Lemma gamma_v_masked_full : forall le w P v cw,
  (forall k, 0 <= k < w -> P k = true) ->
  gamma_v_masked le w P v cw ->
  gamma_v le w v cw.
Proof.
  intros le w P [f [| | lo hi r m |]] cw Hfull H; simpl in *.
  - intros k Hk. apply (proj1 H); [exact Hk | apply Hfull; exact Hk].
  - intros k Hk. apply (proj1 H); [exact Hk | apply Hfull; exact Hk].
  - destruct H as [n [Hn [_ [_ Hbits]]]].
    exists n. split; [exact Hn |].
    intros k Hk. apply Hbits; [exact Hk | apply Hfull; exact Hk].
  - intros k Hk. apply (proj1 H); [exact Hk | apply Hfull; exact Hk].
Qed.

Lemma gamma_v_masked_conflated_full : forall le w P v cw,
  (forall k, 0 <= k < w -> P k = true) ->
  gamma_v_masked_conflated le w P v cw ->
  gamma_v_conflated le w v cw.
Proof.
  intros le w P v cw Hfull [_ [Hu | [He | Hm]]].
  - left; exact Hu.
  - right; left; exact He.
  - right; right. eapply gamma_v_masked_full; eassumption.
Qed.

Lemma gamma_v_masked_neutral : forall le w,
  gamma_v_masked le w (fun _ => false) vou_merge_neutral_element cword_zero.
Proof.
  intros le w. simpl. split; [intros k _ H; discriminate | intros k _ _; reflexivity].
Qed.

Lemma gamma_v_masked_place : forall le a b w_dst v cw,
  wf_vou v ->
  0 <= a -> a <= b -> b < w_dst ->
  (match vou_val v with
   | VInt lo hi _ _ =>
       exists lo_z hi_z, lo = Some lo_z /\ hi = Some hi_z /\ 0 <= lo_z /\ hi_z < 2 ^ (b - a + 1)
   | _ => True
   end) ->
  gamma_v le (b - a + 1) v cw ->
  gamma_v_masked le w_dst (fun k => (a <=? k) && (k <=? b))
    (vou_shift_bits (place_shift le a b w_dst) v) (cword_place a b cw).
Proof.
  intros le a b w_dst [f s] cw Hwf Ha Hab Hb Hrng Hgv.
  set (sh := place_shift le a b w_dst).
  assert (Hsh : 0 <= sh) by (destruct le; unfold sh, place_shift; lia).
  assert (Hout : forall k, 0 <= k < w_dst -> (a <=? k) && (k <=? b) = false -> cword_place a b cw k = CB_bit false).
  { intros k Hk Hnot. unfold cword_place. rewrite Hnot. reflexivity. }
  assert (Hin : forall k, (a <=? k) && (k <=? b) = true -> cword_place a b cw k = cw (k - a)).
  { intros k Hk. unfold cword_place. rewrite Hk. reflexivity. }
  assert (Hin_rng : forall k, (a <=? k) && (k <=? b) = true -> a <= k <= b).
  { intros k Hk. apply andb_true_iff in Hk. destruct Hk as [H1 H2].
    apply Z.leb_le in H1; apply Z.leb_le in H2; lia. }
  unfold vou_shift_bits. fold sh.
  replace (sh <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hsh).
  destruct s as [| | lo hi r m |].
  - destruct (sh =? 0); simpl in *;
      (split; [intros k _ Hk; rewrite Hin by exact Hk; pose proof (Hin_rng k Hk); apply Hgv; lia | exact Hout]).
  - destruct (sh =? 0); simpl in *;
      (split; [intros k _ Hk; rewrite Hin by exact Hk; pose proof (Hin_rng k Hk); apply Hgv; lia | exact Hout]).
  - destruct Hrng as (lo_z & hi_z & -> & -> & Hlo0 & Hhi_lt).
    destruct Hgv as [n [Hn Hbits]].
    assert (Hn_rng : 0 <= n < 2 ^ (b - a + 1)) by (simpl in Hn; lia).
    set (n' := Z.shiftl n sh).
    assert (Hn'_eq : n' = n * 2 ^ sh) by (unfold n'; apply Z.shiftl_mul_pow2; exact Hsh).
    assert (Hn'_rng : 0 <= n' < 2 ^ w_dst).
    { rewrite Hn'_eq.
      assert (Hpow_le : 2 ^ (b - a + 1) * 2 ^ sh <= 2 ^ w_dst).
      { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; [lia | destruct le; unfold sh, place_shift; lia]. }
      assert (0 < 2 ^ sh) by (apply Z.pow_pos_nonneg; lia).
      nia. }
    assert (Hn'_bits : forall k, 0 <= k < w_dst -> (a <=? k) && (k <=? b) = false ->
      Z.testbit n' (bit_pos le w_dst k) = false).
    { intros k Hk Hnot.
      pose proof (cword_place_of_Z le a b w_dst n Ha Hab Hb Hn_rng k Hk) as Hcp.
      unfold cword_place, cword_of_Z in Hcp. rewrite Hnot in Hcp.
      inversion Hcp. unfold n', sh. congruence. }
    assert (Hn'_in : forall k, 0 <= k < w_dst -> (a <=? k) && (k <=? b) = true ->
      Z.testbit n' (bit_pos le w_dst k) = Z.testbit n (bit_pos le (b - a + 1) (k - a))).
    { intros k Hk Hkab.
      pose proof (cword_place_of_Z le a b w_dst n Ha Hab Hb Hn_rng k Hk) as Hcp.
      unfold cword_place, cword_of_Z in Hcp. rewrite Hkab in Hcp.
      inversion Hcp. unfold n', sh. congruence. }
    destruct (sh =? 0) eqn:Hsh0.
    + apply Z.eqb_eq in Hsh0.
      simpl. exists n'.
      assert (Hn'n : n' = n) by (unfold n'; rewrite Hsh0, Z.shiftl_0_r; reflexivity).
      split; [rewrite Hn'n; exact Hn | split; [exact Hn'_rng | split]].
      * intros k Hk Hnot. split; [apply Hout; assumption | apply Hn'_bits; assumption].
      * intros k Hk Hkab. rewrite Hin by exact Hkab. pose proof (Hin_rng k Hkab).
        specialize (Hbits (k - a) (ltac:(lia))).
        destruct (cw (k - a)); [rewrite Hbits, Hn'_in by assumption; reflexivity | exact Hbits | exact Hbits].
    + simpl in Hwf. destruct Hwf as (Hm & Hr & Hlo_m & Hhi_m & Hlh).
      set (p := 2 ^ sh).
      assert (Hp : 0 < p) by (unfold p; apply Z.pow_pos_nonneg; lia).
      assert (Hn'_gamma : gamma_ival_in (IRange (Some (lo_z * p)) (Some (hi_z * p)) (r * p) (m * p)) n').
      { simpl in *. destruct Hn as (H1 & H2 & H3). rewrite Hn'_eq. fold p.
        repeat split; try nia.
        rewrite Z.mul_mod_distr_r by lia. rewrite H3. reflexivity. }
      assert (Hgoal_vint : gamma_v_masked le w_dst (fun k => (a <=? k) && (k <=? b))
        (mk_vou f (VInt (Some (lo_z * p)) (Some (hi_z * p)) (r * p) (m * p))) (cword_place a b cw)).
      { simpl. exists n'. split; [exact Hn'_gamma | split; [exact Hn'_rng | split]].
        - intros k Hk Hnot. split; [apply Hout; assumption | apply Hn'_bits; assumption].
        - intros k Hk Hkab. rewrite Hin by exact Hkab. pose proof (Hin_rng k Hkab).
          specialize (Hbits (k - a) (ltac:(lia))).
          destruct (cw (k - a)); [rewrite Hbits, Hn'_in by assumption; reflexivity | exact Hbits | exact Hbits]. }
      simpl vou_val; simpl vou_flags; fold p; unfold opt_mul, mk_v_int.
      destruct ((lo_z * p =? 0) && (hi_z * p =? 0)) eqn:E0; [| exact Hgoal_vint].
      apply andb_true_iff in E0; destruct E0 as [Elo Ehi].
      apply Z.eqb_eq in Elo; apply Z.eqb_eq in Ehi.
      simpl. split; [| exact Hout].
      intros k Hk Hkab.
      assert (Hn'0 : n' = 0) by (simpl in Hn'_gamma; lia).
      rewrite Hin by exact Hkab. pose proof (Hin_rng k Hkab).
      specialize (Hbits (k - a) (ltac:(lia))).
      destruct (cw (k - a)); [| exact Hbits | exact Hbits].
      rewrite Hbits. rewrite <- Hn'_in by assumption. rewrite Hn'0, Z.bits_0. reflexivity.
  - destruct (sh =? 0); simpl in *;
      (split; [intros k _ Hk; rewrite Hin by exact Hk; pose proof (Hin_rng k Hk); apply Hgv; lia | exact Hout]).
Qed.

(** Disjoint-bit merging (with conflate_bottom true/false). *)

Definition opt_add (o1 o2 : option Z) : option Z :=
  match o1, o2 with
  | Some a, Some b => Some (a + b)
  | _, _ => None
  end.

Definition vou_merge_distinct_bits (conflate_bottom : bool) (v1 v2 : v_or_uninit) : v_or_uninit :=
  if vou_is_bottom v1 || vou_is_bottom v2 then vou_bottom
  else
    let f := mk_v_flags (v_init (vou_flags v1) && v_init (vou_flags v2))
                        (v_esc (vou_flags v1) || v_esc (vou_flags v2)) in
    match vou_val v1, vou_val v2 with
    | VBot, s2 => mk_vou f (if conflate_bottom then VBot else s2)
    | s1, VBot => mk_vou f (if conflate_bottom then VBot else s1)
    | VZero, s2 => mk_vou f s2
    | s1, VZero => mk_vou f s1
    | VTop, _ | _, VTop => mk_vou f VTop
    | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 =>
        match lo1, lo2 with
        | Some a1, Some a2 =>
            if (0 <=? a1) && (0 <=? a2) then
              let m := Z.gcd m1 m2 in
              let r := (r1 + r2) mod m in
              mk_vou f (mk_v_int (Some (a1 + a2)) (opt_add hi1 hi2) r m)
            else mk_vou f VTop
        | _, _ => mk_vou f VTop
        end
    end.

Lemma Z_gcd_pos_l : forall a b, 0 < a -> 0 < Z.gcd a b.
Proof.
  intros a b Ha.
  pose proof (Z.gcd_nonneg a b).
  destruct (Z.eq_dec (Z.gcd a b) 0) as [H0 | Hnz]; [| lia].
  pose proof (Z.gcd_eq_0_l a b H0). lia.
Qed.

Lemma Z_mod_gcd_l : forall x m1 m2,
  0 < m1 -> 0 < m2 ->
  (x mod m1) mod (Z.gcd m1 m2) = x mod (Z.gcd m1 m2).
Proof.
  intros x m1 m2 Hm1 Hm2.
  set (g := Z.gcd m1 m2).
  assert (Hg : 0 < g) by (unfold g; apply Z_gcd_pos_l; exact Hm1).
  destruct (Z.gcd_divide_l m1 m2) as [q Hq]. fold g in Hq.
  rewrite Z.div_mod with (a := x) (b := m1) at 2 by lia.
  set (xd := x / m1). set (xm := x mod m1).
  fold g. rewrite Hq.
  replace (q * g * xd + xm) with (xm + (q * xd) * g) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma Z_mod_gcd_r : forall x m1 m2,
  0 < m1 -> 0 < m2 ->
  (x mod m2) mod (Z.gcd m1 m2) = x mod (Z.gcd m1 m2).
Proof.
  intros x m1 m2 Hm1 Hm2.
  rewrite Z.gcd_comm. apply Z_mod_gcd_l; assumption.
Qed.

Theorem vou_merge_distinct_bits_wf : forall cb v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_merge_distinct_bits cb v1 v2).
Proof.
  intros cb [f1 s1] [f2 s2] H1 H2.
  unfold vou_merge_distinct_bits.
  destruct (vou_is_bottom (mk_vou f1 s1) || vou_is_bottom (mk_vou f2 s2)); [exact I |].
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |];
    simpl in *; try exact I; try exact H1; try exact H2;
    try (destruct cb; exact I || assumption).
  destruct lo1 as [a1|]; [| exact I].
  destruct lo2 as [a2|]; [| exact I].
  destruct ((0 <=? a1) && (0 <=? a2)); [| exact I].
  destruct H1 as (Hm1 & Hr1 & Ha1 & Hhi1 & Hlh1).
  destruct H2 as (Hm2 & Hr2 & Ha2 & Hhi2 & Hlh2).
  set (g := Z.gcd m1 m2).
  assert (Hg : 0 < g) by (unfold g; apply Z_gcd_pos_l; exact Hm1).
  apply mk_v_int_wf. simpl.
  split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
  - unfold g. rewrite Z.add_mod by lia.
    rewrite <- (Z_mod_gcd_l a1 m1 m2 Hm1 Hm2), Ha1.
    rewrite <- (Z_mod_gcd_r a2 m1 m2 Hm1 Hm2), Ha2.
    rewrite <- Z.add_mod by lia. reflexivity.
  - destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I.
    unfold g. rewrite Z.add_mod by lia.
    rewrite <- (Z_mod_gcd_l b1 m1 m2 Hm1 Hm2), Hhi1.
    rewrite <- (Z_mod_gcd_r b2 m1 m2 Hm1 Hm2), Hhi2.
    rewrite <- Z.add_mod by lia. reflexivity.
  - destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I; lia.
Qed.

Lemma disjoint_masked_land_0 : forall le w (P1 P2 : Z -> bool) n1 n2,
  0 <= w ->
  (forall k, 0 <= k < w -> P1 k = true -> P2 k = false) ->
  0 <= n1 < 2 ^ w -> 0 <= n2 < 2 ^ w ->
  (forall k, 0 <= k < w -> P1 k = false -> Z.testbit n1 (bit_pos le w k) = false) ->
  (forall k, 0 <= k < w -> P2 k = false -> Z.testbit n2 (bit_pos le w k) = false) ->
  Z.land n1 n2 = 0.
Proof.
  intros le w P1 P2 n1 n2 Hw Hdisj Hn1 Hn2 H1 H2.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_ge_dec i w) as [Hlt | Hge].
  - set (k := bit_pos le w i).
    assert (Hk : 0 <= k < w) by (apply bit_pos_range; lia).
    assert (Hbk : bit_pos le w k = i) by (unfold k; apply bit_pos_involutive).
    destruct (P1 k) eqn:Ep1.
    + specialize (Hdisj k Hk Ep1).
      specialize (H2 k Hk Hdisj). rewrite Hbk in H2.
      rewrite H2, andb_false_r. reflexivity.
    + specialize (H1 k Hk Ep1). rewrite Hbk in H1.
      rewrite H1. reflexivity.
  - rewrite (testbit_nonneg_above n1 w i Hn1 Hw (ltac:(lia))). reflexivity.
Qed.

Lemma gamma_v_masked_VBot_nonempty : forall le w P f cw,
  (exists k, 0 <= k < w /\ P k = true) ->
  gamma_v_masked le w P (mk_vou f VBot) cw ->
  (cword_has_uninit w cw /\ v_init f = false) \/
  (cword_has_esc w cw /\ v_esc f = true).
Proof.
  intros le w P f cw [k [Hk Hpk]] [Hin _].
  specialize (Hin k Hk Hpk).
  destruct (cw k) eqn:Hck; simpl in Hin.
  - contradiction.
  - left. split; [exists k; split; assumption | exact Hin].
  - right. split; [exists k; split; assumption | exact Hin].
Qed.

Lemma gamma_v_masked_flags : forall le w P v cw,
  gamma_v_masked le w P v cw ->
  (cword_has_uninit w cw -> v_init (vou_flags v) = false) /\
  (cword_has_esc w cw -> v_esc (vou_flags v) = true).
Proof.
  intros le w P [f s] cw H.
  split; intros [k [Hk Hc]].
  - destruct (P k) eqn:Hpk.
    + destruct s as [| | lo hi r m |]; simpl in H.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as (n & _ & _ & _ & Hin). specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
    + destruct s as [| | lo hi r m |]; simpl in H.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
      * destruct H as (n & _ & _ & Hout & _). destruct (Hout k Hk Hpk) as [Hcw _]. congruence.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
  - destruct (P k) eqn:Hpk.
    + destruct s as [| | lo hi r m |]; simpl in H.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as (n & _ & _ & _ & Hin). specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
      * destruct H as [Hin _]. specialize (Hin k Hk Hpk). rewrite Hc in Hin. exact Hin.
    + destruct s as [| | lo hi r m |]; simpl in H.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
      * destruct H as (n & _ & _ & Hout & _). destruct (Hout k Hk Hpk) as [Hcw _]. congruence.
      * destruct H as [_ Hout]. specialize (Hout k Hk Hpk). congruence.
Qed.

Lemma cword_merge_disjoint_at : forall w (P1 P2 : Z -> bool) cw1 cw2 k,
  0 <= k < w ->
  (forall j, 0 <= j < w -> P1 j = true -> P2 j = false) ->
  (forall j, 0 <= j < w -> P1 j = false -> cw1 j = CB_bit false) ->
  (forall j, 0 <= j < w -> P2 j = false -> cw2 j = CB_bit false) ->
  cword_merge cw1 cw2 k =
  if P1 k then cw1 k else if P2 k then cw2 k else CB_bit false.
Proof.
  intros w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2.
  unfold cword_merge.
  destruct (P1 k) eqn:Ep1.
  - rewrite Hout2 by (try exact Hk; apply Hdisj; assumption).
    apply cbit_merge_false_r.
  - rewrite Hout1 by assumption.
    destruct (P2 k) eqn:Ep2.
    + apply cbit_merge_false_l.
    + rewrite Hout2 by assumption. reflexivity.
Qed.

Theorem vou_merge_distinct_bits_false_sound : forall le w (P1 P2 : Z -> bool) v1 v2 cw1 cw2,
  wf_vou v1 -> wf_vou v2 ->
  0 <= w ->
  (forall k, 0 <= k < w -> P1 k = true -> P2 k = false) ->
  (vou_is_bottom v1 = true -> exists k, 0 <= k < w /\ P1 k = true) ->
  (vou_is_bottom v2 = true -> exists k, 0 <= k < w /\ P2 k = true) ->
  gamma_v_masked le w P1 v1 cw1 ->
  gamma_v_masked le w P2 v2 cw2 ->
  gamma_v_masked le w (fun k => P1 k || P2 k)
    (vou_merge_distinct_bits false v1 v2) (cword_merge cw1 cw2).
Proof.
  intros le w P1 P2 [f1 s1] [f2 s2] cw1 cw2 Hwf1 Hwf2 Hw Hdisj Hne1 Hne2 H1 H2.
  unfold vou_merge_distinct_bits.
  destruct (vou_is_bottom (mk_vou f1 s1)) eqn:Hb1.
  { exfalso. destruct (Hne1 eq_refl) as [k [Hk Hpk]].
    apply vou_is_bottom_spec in Hb1; simpl in Hb1. destruct Hb1 as (Hi & He & Hs); subst s1.
    destruct H1 as [Hin _]. specialize (Hin k Hk Hpk).
    destruct (cw1 k); simpl in Hin; congruence || exact Hin. }
  destruct (vou_is_bottom (mk_vou f2 s2)) eqn:Hb2.
  { exfalso. destruct (Hne2 eq_refl) as [k [Hk Hpk]].
    apply vou_is_bottom_spec in Hb2; simpl in Hb2. destruct Hb2 as (Hi & He & Hs); subst s2.
    destruct H2 as [Hin _]. specialize (Hin k Hk Hpk).
    destruct (cw2 k); simpl in Hin; congruence || exact Hin. }
  simpl orb.
  assert (Hout1 : forall k, 0 <= k < w -> P1 k = false -> cw1 k = CB_bit false).
  { destruct s1; simpl in H1; try exact (proj2 H1).
    destruct H1 as (n & _ & _ & Ho & _). intros k Hk Hp; exact (proj1 (Ho k Hk Hp)). }
  assert (Hout2 : forall k, 0 <= k < w -> P2 k = false -> cw2 k = CB_bit false).
  { destruct s2; simpl in H2; try exact (proj2 H2).
    destruct H2 as (n & _ & _ & Ho & _). intros k Hk Hp; exact (proj1 (Ho k Hk Hp)). }
  assert (Hm_at : forall k, 0 <= k < w ->
    cword_merge cw1 cw2 k = if P1 k then cw1 k else if P2 k then cw2 k else CB_bit false)
    by (intros k Hk; apply (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2)).
  assert (Hout_m : forall k, 0 <= k < w -> P1 k || P2 k = false -> cword_merge cw1 cw2 k = CB_bit false).
  { intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
    rewrite Hm_at by exact Hk. rewrite Ep1, Ep2. reflexivity. }
  set (f := mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2)).
  assert (Hflag_u1 : v_init f1 = false -> v_init f = false) by (unfold f; simpl; intro H; rewrite H; reflexivity).
  assert (Hflag_u2 : v_init f2 = false -> v_init f = false) by (unfold f; simpl; intro H; rewrite H, andb_false_r; reflexivity).
  assert (Hflag_e1 : v_esc f1 = true -> v_esc f = true) by (unfold f; simpl; intro H; rewrite H; reflexivity).
  assert (Hflag_e2 : v_esc f2 = true -> v_esc f = true) by (unfold f; simpl; intro H; rewrite H, orb_true_r; reflexivity).
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |]; simpl in *.
  - (* VBot, VBot *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. specialize (proj1 H2 k Hk Hor). rewrite Hor.
      destruct (cw2 k); simpl; auto.
  - (* VBot, VZero *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; intuition auto.
    + simpl in Hor. specialize (proj1 H2 k Hk Hor). rewrite Hor.
      destruct (cw2 k); simpl; auto.
  - (* VBot, VInt *)
    destruct H2 as (n2 & Hn2 & Hrng2 & Hout2' & Hin2).
    exists n2. split; [exact Hn2 | split; [exact Hrng2 | split]].
    + intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
      split; [apply Hout_m; [exact Hk | rewrite Ep1, Ep2; reflexivity] | exact (proj2 (Hout2' k Hk Ep2))].
    + intros k Hk Hor. rewrite Hm_at by exact Hk.
      destruct (P1 k) eqn:Ep1.
      * specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; intuition auto.
      * simpl in Hor. rewrite Hor. specialize (Hin2 k Hk Hor).
        destruct (cw2 k); simpl; auto.
  - (* VBot, VTop *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; intuition auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
      destruct (cw2 k); simpl; auto.
  - (* VZero, VBot *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
      destruct (cw2 k); simpl; intuition auto.
  - (* VZero, VZero *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
      destruct (cw2 k); simpl; auto.
  - (* VZero, VInt *)
    destruct H2 as (n2 & Hn2 & Hrng2 & Hout2' & Hin2).
    exists n2. split; [exact Hn2 | split; [exact Hrng2 | split]].
    + intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
      split; [apply Hout_m; [exact Hk | rewrite Ep1, Ep2; reflexivity] | exact (proj2 (Hout2' k Hk Ep2))].
    + intros k Hk Hor. rewrite Hm_at by exact Hk.
      destruct (P1 k) eqn:Ep1.
      * specialize (proj1 H1 k Hk Ep1).
        pose proof (Hdisj k Hk Ep1) as Ep2.
        pose proof (proj2 (Hout2' k Hk Ep2)) as Hbit0.
        destruct (cw1 k); simpl in *; [intro H; subst; symmetry; exact Hbit0 | auto | auto].
      * simpl in Hor. rewrite Hor. specialize (Hin2 k Hk Hor).
        destruct (cw2 k); simpl; auto.
  - (* VZero, VTop *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
      destruct (cw2 k); simpl; auto.
  - (* VInt, VBot *)
    destruct H1 as (n1 & Hn1 & Hrng1 & Hout1' & Hin1).
    exists n1. split; [exact Hn1 | split; [exact Hrng1 | split]].
    + intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
      split; [apply Hout_m; [exact Hk | rewrite Ep1, Ep2; reflexivity] | exact (proj2 (Hout1' k Hk Ep1))].
    + intros k Hk Hor. rewrite Hm_at by exact Hk.
      destruct (P1 k) eqn:Ep1.
      * specialize (Hin1 k Hk Ep1). destruct (cw1 k); simpl; auto.
      * simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
        destruct (cw2 k); simpl; intuition auto.
  - (* VInt, VZero *)
    destruct H1 as (n1 & Hn1 & Hrng1 & Hout1' & Hin1).
    exists n1. split; [exact Hn1 | split; [exact Hrng1 | split]].
    + intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
      split; [apply Hout_m; [exact Hk | rewrite Ep1, Ep2; reflexivity] | exact (proj2 (Hout1' k Hk Ep1))].
    + intros k Hk Hor. rewrite Hm_at by exact Hk.
      destruct (P1 k) eqn:Ep1.
      * specialize (Hin1 k Hk Ep1). destruct (cw1 k); simpl; auto.
      * simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor).
        pose proof (proj2 (Hout1' k Hk Ep1)) as Hbit0.
        destruct (cw2 k); simpl in *; [intro H; subst; symmetry; exact Hbit0 | auto | auto].
  - (* VInt, VInt *)
    destruct H1 as (n1 & Hn1 & Hrng1 & Hout1' & Hin1).
    destruct H2 as (n2 & Hn2 & Hrng2 & Hout2' & Hin2).
    assert (Htop : gamma_v_masked le w (fun k => P1 k || P2 k) (mk_vou f VTop) (cword_merge cw1 cw2)).
    { simpl. split; [| exact Hout_m].
      intros k Hk Hor. rewrite Hm_at by exact Hk.
      destruct (P1 k) eqn:Ep1.
      - specialize (Hin1 k Hk Ep1). destruct (cw1 k); simpl; auto.
      - simpl in Hor. rewrite Hor. specialize (Hin2 k Hk Hor). destruct (cw2 k); simpl; auto. }
    destruct lo1 as [a1|]; [| exact Htop].
    destruct lo2 as [a2|]; [| exact Htop].
    destruct ((0 <=? a1) && (0 <=? a2)) eqn:Hnn; [| exact Htop].
    apply andb_true_iff in Hnn; destruct Hnn as [Ha1 Ha2].
    apply Z.leb_le in Ha1; apply Z.leb_le in Ha2.
    assert (Hland : Z.land n1 n2 = 0).
    { apply disjoint_masked_land_0 with le w P1 P2; try assumption.
      - intros k Hk Hp; exact (proj2 (Hout1' k Hk Hp)).
      - intros k Hk Hp; exact (proj2 (Hout2' k Hk Hp)). }
    assert (Hlor_add : Z.lor n1 n2 = n1 + n2) by (apply Z_lor_add_disjoint; lia || exact Hland).
    assert (Hn_rng : 0 <= n1 + n2 < 2 ^ w).
    { rewrite <- Hlor_add. split; [apply Z.lor_nonneg; lia |].
      destruct (Z.eq_dec (Z.lor n1 n2) 0) as [-> | Hnz].
      - apply Z.pow_pos_nonneg; lia.
      - apply Z.log2_lt_pow2; [pose proof (Z.lor_nonneg n1 n2); lia |].
        destruct (Z_lt_ge_dec (Z.log2 (Z.lor n1 n2)) w); [exact l |].
        exfalso.
        pose proof (Z.bit_log2 (Z.lor n1 n2) (ltac:(pose proof (Z.lor_nonneg n1 n2); lia))) as Htopbit.
        rewrite Z.lor_spec in Htopbit.
        rewrite (testbit_nonneg_above n1 w (Z.log2 (Z.lor n1 n2)) Hrng1 Hw (ltac:(lia))) in Htopbit.
        rewrite (testbit_nonneg_above n2 w (Z.log2 (Z.lor n1 n2)) Hrng2 Hw (ltac:(lia))) in Htopbit.
        discriminate. }
    destruct Hwf1 as (Hm1 & Hr1 & _ & _ & _).
    destruct Hwf2 as (Hm2 & Hr2 & _ & _ & _).
    destruct Hn1 as (H1lo & H1hi & H1mod).
    destruct Hn2 as (H2lo & H2hi & H2mod).
    set (g := Z.gcd m1 m2).
    assert (Hg : 0 < g) by (unfold g; apply Z_gcd_pos_l; exact Hm1).
    assert (Hn_gamma : gamma_ival_in (IRange (Some (a1 + a2)) (opt_add hi1 hi2) ((r1 + r2) mod g) g) (n1 + n2)).
    { simpl in *. repeat split; [lia | destruct hi1, hi2; simpl in *; lia || exact I |].
      unfold g. rewrite Z.add_mod by lia.
      rewrite <- (Z_mod_gcd_l n1 m1 m2 Hm1 Hm2), H1mod.
      rewrite <- (Z_mod_gcd_r n2 m1 m2 Hm1 Hm2), H2mod.
      rewrite <- Z.add_mod by lia. reflexivity. }
    assert (Hvint : gamma_v_masked le w (fun k => P1 k || P2 k)
      (mk_vou f (VInt (Some (a1 + a2)) (opt_add hi1 hi2) ((r1 + r2) mod g) g)) (cword_merge cw1 cw2)).
    { simpl. exists (n1 + n2). split; [exact Hn_gamma | split; [exact Hn_rng | split]].
      - intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
        split; [apply Hout_m; [exact Hk | rewrite Ep1, Ep2; reflexivity] |].
        rewrite <- Hlor_add, Z.lor_spec.
        rewrite (proj2 (Hout1' k Hk Ep1)), (proj2 (Hout2' k Hk Ep2)). reflexivity.
      - intros k Hk Hor. rewrite Hm_at by exact Hk.
        destruct (P1 k) eqn:Ep1.
        + specialize (Hin1 k Hk Ep1).
          pose proof (Hdisj k Hk Ep1) as Ep2.
          pose proof (proj2 (Hout2' k Hk Ep2)) as Hbit2.
          destruct (cw1 k); [| auto | auto].
          rewrite Hin1, <- Hlor_add, Z.lor_spec, Hbit2, orb_false_r. reflexivity.
        + simpl in Hor. rewrite Hor.
          specialize (Hin2 k Hk Hor).
          pose proof (proj2 (Hout1' k Hk Ep1)) as Hbit1.
          destruct (cw2 k); [| auto | auto].
          rewrite Hin2, <- Hlor_add, Z.lor_spec, Hbit1. reflexivity. }
    unfold mk_v_int.
    destruct (opt_add hi1 hi2) as [b|] eqn:Ehi; [| exact Hvint].
    destruct ((a1 + a2 =? 0) && (b =? 0)) eqn:E0; [| exact Hvint].
    apply andb_true_iff in E0; destruct E0 as [Eaa Ebb].
    apply Z.eqb_eq in Eaa; apply Z.eqb_eq in Ebb.
    simpl. split; [| exact Hout_m].
    intros k Hk Hor.
    destruct Hvint as (nn & Hnn' & _ & _ & Hin_v).
    assert (Hnn0 : nn = 0) by (simpl in Hnn'; lia). subst nn.
    specialize (Hin_v k Hk Hor).
    destruct (cword_merge cw1 cw2 k); simpl in *; [rewrite Z.bits_0 in Hin_v; exact Hin_v | exact Hin_v | exact Hin_v].
  - (* VInt, VTop *)
    destruct H1 as (n1 & _ & _ & _ & Hin1).
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (Hin1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor). destruct (cw2 k); simpl; auto.
  - (* VTop, VBot *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor). destruct (cw2 k); simpl; intuition auto.
  - (* VTop, VZero *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor). destruct (cw2 k); simpl; auto.
  - (* VTop, VInt *)
    destruct H2 as (n2 & _ & _ & _ & Hin2).
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (Hin2 k Hk Hor). destruct (cw2 k); simpl; auto.
  - (* VTop, VTop *)
    split; [| exact Hout_m].
    intros k Hk Hor. rewrite Hm_at by exact Hk.
    destruct (P1 k) eqn:Ep1.
    + specialize (proj1 H1 k Hk Ep1). destruct (cw1 k); simpl; auto.
    + simpl in Hor. rewrite Hor. specialize (proj1 H2 k Hk Hor). destruct (cw2 k); simpl; auto.
Qed.

Lemma cword_has_uninit_merge : forall w (P1 P2 : Z -> bool) cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = true -> P2 k = false) ->
  (forall k, 0 <= k < w -> P1 k = false -> cw1 k = CB_bit false) ->
  (forall k, 0 <= k < w -> P2 k = false -> cw2 k = CB_bit false) ->
  (cword_has_uninit w (cword_merge cw1 cw2) <-> cword_has_uninit w cw1 \/ cword_has_uninit w cw2).
Proof.
  intros w P1 P2 cw1 cw2 Hdisj Hout1 Hout2.
  split.
  - intros [k [Hk Hc]].
    rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2) in Hc.
    destruct (P1 k); [left; exists k; split; assumption |].
    destruct (P2 k); [right; exists k; split; assumption | discriminate].
  - intros [[k [Hk Hc]] | [k [Hk Hc]]].
    + exists k; split; [exact Hk |].
      rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2).
      destruct (P1 k) eqn:Ep1; [exact Hc | pose proof (Hout1 k Hk Ep1); congruence].
    + exists k; split; [exact Hk |].
      rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2).
      destruct (P2 k) eqn:Ep2; [| pose proof (Hout2 k Hk Ep2); congruence].
      destruct (P1 k) eqn:Ep1; [specialize (Hdisj k Hk Ep1); congruence | exact Hc].
Qed.

Lemma cword_has_esc_merge : forall w (P1 P2 : Z -> bool) cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = true -> P2 k = false) ->
  (forall k, 0 <= k < w -> P1 k = false -> cw1 k = CB_bit false) ->
  (forall k, 0 <= k < w -> P2 k = false -> cw2 k = CB_bit false) ->
  (cword_has_esc w (cword_merge cw1 cw2) <-> cword_has_esc w cw1 \/ cword_has_esc w cw2).
Proof.
  intros w P1 P2 cw1 cw2 Hdisj Hout1 Hout2.
  split.
  - intros [k [Hk Hc]].
    rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2) in Hc.
    destruct (P1 k); [left; exists k; split; assumption |].
    destruct (P2 k); [right; exists k; split; assumption | discriminate].
  - intros [[k [Hk Hc]] | [k [Hk Hc]]].
    + exists k; split; [exact Hk |].
      rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2).
      destruct (P1 k) eqn:Ep1; [exact Hc | pose proof (Hout1 k Hk Ep1); congruence].
    + exists k; split; [exact Hk |].
      rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2).
      destruct (P2 k) eqn:Ep2; [| pose proof (Hout2 k Hk Ep2); congruence].
      destruct (P1 k) eqn:Ep1; [specialize (Hdisj k Hk Ep1); congruence | exact Hc].
Qed.

Theorem vou_merge_distinct_bits_true_sound : forall le w (P1 P2 : Z -> bool) v1 v2 cw1 cw2,
  wf_vou v1 -> wf_vou v2 ->
  0 <= w ->
  (forall k, 0 <= k < w -> P1 k = true -> P2 k = false) ->
  (vou_val v1 = VBot -> exists k, 0 <= k < w /\ P1 k = true) ->
  (vou_val v2 = VBot -> exists k, 0 <= k < w /\ P2 k = true) ->
  gamma_v_masked_conflated le w P1 v1 cw1 ->
  gamma_v_masked_conflated le w P2 v2 cw2 ->
  gamma_v_masked_conflated le w (fun k => P1 k || P2 k)
    (vou_merge_distinct_bits true v1 v2) (cword_merge cw1 cw2).
Proof.
  intros le w P1 P2 v1 v2 cw1 cw2 Hwf1 Hwf2 Hw Hdisj Hne1 Hne2 [Hout1 H1] [Hout2 H2].
  assert (Hout_m : forall k, 0 <= k < w -> P1 k || P2 k = false -> cword_merge cw1 cw2 k = CB_bit false).
  { intros k Hk Hor. apply orb_false_iff in Hor; destruct Hor as [Ep1 Ep2].
    rewrite (cword_merge_disjoint_at w P1 P2 cw1 cw2 k Hk Hdisj Hout1 Hout2).
    rewrite Ep1, Ep2. reflexivity. }
  assert (Hfl1 : (cword_has_uninit w cw1 -> v_init (vou_flags v1) = false) /\
                 (cword_has_esc w cw1 -> v_esc (vou_flags v1) = true)).
  { destruct H1 as [(Hu & Hi & He) | [(He & Hesc & Hu) | Hm]].
    - split; [intros _; exact Hi | exact He].
    - split; [exact Hu | intros _; exact Hesc].
    - apply gamma_v_masked_flags with le P1; exact Hm. }
  assert (Hfl2 : (cword_has_uninit w cw2 -> v_init (vou_flags v2) = false) /\
                 (cword_has_esc w cw2 -> v_esc (vou_flags v2) = true)).
  { destruct H2 as [(Hu & Hi & He) | [(He & Hesc & Hu) | Hm]].
    - split; [intros _; exact Hi | exact He].
    - split; [exact Hu | intros _; exact Hesc].
    - apply gamma_v_masked_flags with le P2; exact Hm. }
  assert (Hnotbot1 : vou_is_bottom v1 = false).
  { destruct (vou_is_bottom v1) eqn:Hb; [| reflexivity].
    exfalso. apply vou_is_bottom_spec in Hb. destruct Hb as (Hi & He & Hs).
    destruct H1 as [(_ & Hif & _) | [(_ & Hef & _) | Hm]]; [congruence | congruence |].
    destruct v1 as [f1 s1]; simpl in *; subst s1.
    destruct (gamma_v_masked_VBot_nonempty le w P1 f1 cw1 (Hne1 eq_refl) Hm) as [[_ Hif] | [_ Hef]]; congruence. }
  assert (Hnotbot2 : vou_is_bottom v2 = false).
  { destruct (vou_is_bottom v2) eqn:Hb; [| reflexivity].
    exfalso. apply vou_is_bottom_spec in Hb. destruct Hb as (Hi & He & Hs).
    destruct H2 as [(_ & Hif & _) | [(_ & Hef & _) | Hm]]; [congruence | congruence |].
    destruct v2 as [f2 s2]; simpl in *; subst s2.
    destruct (gamma_v_masked_VBot_nonempty le w P2 f2 cw2 (Hne2 eq_refl) Hm) as [[_ Hif] | [_ Hef]]; congruence. }
  assert (Hflags_res : vou_flags (vou_merge_distinct_bits true v1 v2) =
    mk_v_flags (v_init (vou_flags v1) && v_init (vou_flags v2))
               (v_esc (vou_flags v1) || v_esc (vou_flags v2))).
  { unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2. simpl.
    destruct (vou_val v1), (vou_val v2); simpl; try reflexivity.
    destruct lo, lo0; try reflexivity. destruct ((0 <=? z) && (0 <=? z0)); reflexivity. }
  assert (Hhu_m : cword_has_uninit w (cword_merge cw1 cw2) ->
    v_init (vou_flags (vou_merge_distinct_bits true v1 v2)) = false).
  { intro Hu. rewrite Hflags_res; simpl.
    apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2) in Hu.
    destruct Hu as [Hu1 | Hu2].
    - rewrite (proj1 Hfl1 Hu1). reflexivity.
    - rewrite (proj1 Hfl2 Hu2), andb_false_r. reflexivity. }
  assert (Hhe_m : cword_has_esc w (cword_merge cw1 cw2) ->
    v_esc (vou_flags (vou_merge_distinct_bits true v1 v2)) = true).
  { intro He. rewrite Hflags_res; simpl.
    apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2) in He.
    destruct He as [He1 | He2].
    - rewrite (proj2 Hfl1 He1). reflexivity.
    - rewrite (proj2 Hfl2 He2), orb_true_r. reflexivity. }
  split; [exact Hout_m |].
  destruct H1 as [(Hu1 & _ & _) | [(He1 & _ & _) | Hm1]].
  - left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
    { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). left; exact Hu1. }
    repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
  - right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
    { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). left; exact He1. }
    repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
  - destruct H2 as [(Hu2 & _ & _) | [(He2 & _ & _) | Hm2]].
    + left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
      { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact Hu2. }
      repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
    + right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
      { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact He2. }
      repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
    + (* Both Hm1 and Hm2 hold! Check if either scalar is VBot *)
      destruct (vou_val v1) eqn:Es1.
      * destruct v1 as [f1 s1]; simpl in Es1; subst s1.
        destruct (gamma_v_masked_VBot_nonempty le w P1 f1 cw1 (Hne1 eq_refl) Hm1) as [[Hu1 _] | [He1 _]].
        -- left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
           { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). left; exact Hu1. }
           repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
        -- right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
           { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). left; exact He1. }
           repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
      * destruct (vou_val v2) eqn:Es2.
        -- destruct v2 as [f2 s2]; simpl in Es2; subst s2.
           destruct (gamma_v_masked_VBot_nonempty le w P2 f2 cw2 (Hne2 eq_refl) Hm2) as [[Hu2 _] | [He2 _]].
           ++ left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
              { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact Hu2. }
              repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
           ++ right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
              { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact He2. }
              repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
      * destruct (vou_val v2) eqn:Es2.
        -- destruct v2 as [f2 s2]; simpl in Es2; subst s2.
           destruct (gamma_v_masked_VBot_nonempty le w P2 f2 cw2 (Hne2 eq_refl) Hm2) as [[Hu2 _] | [He2 _]].
           ++ left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
              { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact Hu2. }
              repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
           ++ right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
              { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact He2. }
              repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
      * destruct (vou_val v2) eqn:Es2.
        -- destruct v2 as [f2 s2]; simpl in Es2; subst s2.
           destruct (gamma_v_masked_VBot_nonempty le w P2 f2 cw2 (Hne2 eq_refl) Hm2) as [[Hu2 _] | [He2 _]].
           ++ left. assert (Hum : cword_has_uninit w (cword_merge cw1 cw2)).
              { apply (cword_has_uninit_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact Hu2. }
              repeat split; [exact Hum | apply Hhu_m; exact Hum | exact Hhe_m].
           ++ right; left. assert (Hem : cword_has_esc w (cword_merge cw1 cw2)).
              { apply (cword_has_esc_merge w P1 P2 cw1 cw2 Hdisj Hout1 Hout2). right; exact He2. }
              repeat split; [exact Hem | apply Hhe_m; exact Hem | exact Hhu_m].
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
        -- right; right.
           replace (vou_merge_distinct_bits true v1 v2) with (vou_merge_distinct_bits false v1 v2).
           ++ apply vou_merge_distinct_bits_false_sound; try assumption;
              intro Hb; [congruence | congruence].
           ++ unfold vou_merge_distinct_bits. rewrite Hnotbot1, Hnotbot2, Es1, Es2. reflexivity.
Qed.

(** Lattice operations: is_included, join, narrow, narrow_reinterpret, widen. *)

Definition bound_le_b (lo : option Z) (z : Z) : bool :=
  match lo with None => true | Some a => a <=? z end.

Definition bound_ge_b (hi : option Z) (z : Z) : bool :=
  match hi with None => true | Some b => z <=? b end.

Definition opt_lo_ge (lo1 lo2 : option Z) : bool :=
  match lo1, lo2 with
  | _, None => true
  | None, Some _ => false
  | Some a1, Some a2 => a2 <=? a1
  end.

Definition opt_hi_le (hi1 hi2 : option Z) : bool :=
  match hi1, hi2 with
  | _, None => true
  | None, Some _ => false
  | Some b1, Some b2 => b1 <=? b2
  end.

Definition v_scalar_is_included (s1 s2 : v_scalar) : bool :=
  match s1, s2 with
  | VBot, _ => true
  | _, VTop => true
  | VZero, VZero => true
  | VZero, VInt lo hi rem _ => bound_le_b lo 0 && bound_ge_b hi 0 && Z.eqb rem 0
  | VInt lo1 hi1 _ _, VZero =>
      match lo1, hi1 with Some a, Some b => Z.eqb a 0 && Z.eqb b 0 | _, _ => false end
  | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 =>
      opt_lo_ge lo1 lo2 && opt_hi_le hi1 hi2 &&
      Z.eqb (m1 mod m2) 0 && Z.eqb (r1 mod m2) r2
  | _, _ => false
  end.

Definition vou_is_included (v1 v2 : v_or_uninit) : bool :=
  if vou_is_bottom v1 then true
  else
    implb (v_init (vou_flags v2)) (v_init (vou_flags v1)) &&
    implb (v_esc (vou_flags v1)) (v_esc (vou_flags v2)) &&
    v_scalar_is_included (vou_val v1) (vou_val v2).

Lemma mod_div_compat : forall x r1 m1 r2 m2,
  0 < m1 -> 0 < m2 -> 0 <= r2 < m2 ->
  m1 mod m2 = 0 -> r1 mod m2 = r2 -> x mod m1 = r1 ->
  x mod m2 = r2.
Proof.
  intros x r1 m1 r2 m2 Hm1 Hm2 Hr2 Hdiv Hrm Hx.
  assert (Hm1_eq : m1 = (m1 / m2) * m2).
  { pose proof (Z.div_mod m1 m2 (ltac:(lia))). lia. }
  rewrite Z.div_mod with (a := x) (b := m1) by lia.
  set (xd := x / m1).
  rewrite Hx, Hm1_eq.
  replace ((m1 / m2) * m2 * xd + r1) with (r1 + ((m1 / m2) * xd) * m2) by lia.
  rewrite Z.mod_add by lia. exact Hrm.
Qed.

Theorem vou_is_included_sound_bit : forall v1 v2 b,
  wf_vou v1 -> wf_vou v2 ->
  vou_is_isotropic v1 = true ->
  vou_is_included v1 v2 = true ->
  gamma_bit v1 b -> gamma_bit v2 b.
Proof.
  intros [f1 s1] [f2 s2] b Hwf1 Hwf2 Hiso1 Hinc Hb.
  unfold vou_is_included in Hinc.
  destruct (vou_is_bottom (mk_vou f1 s1)) eqn:Hbot.
  - apply vou_is_bottom_spec in Hbot; simpl in Hbot.
    destruct Hbot as (Hi & He & Hs); subst s1.
    destruct b; simpl in Hb; congruence || contradiction.
  - apply andb_true_iff in Hinc; destruct Hinc as [Hfl Hsc].
    apply andb_true_iff in Hfl; destruct Hfl as [Hinit Hesc].
    destruct b as [bit | |]; simpl in *.
    + destruct s1, s2; simpl in *; try discriminate; try contradiction; try exact I; try exact Hb.
    + destruct (v_init f2); [rewrite Hb in Hinit; discriminate | reflexivity].
    + rewrite Hb in Hesc. destruct (v_esc f2); [reflexivity | discriminate].
Qed.

Theorem vou_is_included_sound : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 ->
  0 < w ->
  vou_is_included v1 v2 = true ->
  gamma_v le w v1 cw -> gamma_v le w v2 cw.
Proof.
  intros le w [f1 s1] [f2 s2] cw Hwf1 Hwf2 Hw Hinc Hgv.
  unfold vou_is_included in Hinc.
  destruct (vou_is_bottom (mk_vou f1 s1)) eqn:Hbot.
  - exfalso. exact (vou_is_bottom_empty _ le w cw Hw Hbot Hgv).
  - apply andb_true_iff in Hinc; destruct Hinc as [Hfl Hsc].
    apply andb_true_iff in Hfl; destruct Hfl as [Hinit Hesc].
    simpl in Hinit, Hesc.
    assert (Hi_imp : v_init f1 = false -> v_init f2 = false)
      by (destruct (v_init f1), (v_init f2); simpl in Hinit; intro H; congruence).
    assert (He_imp : v_esc f1 = true -> v_esc f2 = true)
      by (destruct (v_esc f1), (v_esc f2); simpl in Hesc; intro H; congruence).
    destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |];
      simpl in *; try discriminate.
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto.
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto || contradiction.
    + destruct (wf_ival_in_inhabited lo2 hi2 r2 m2 Hwf2) as [n Hn].
      exists n. split; [exact Hn |].
      intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; [contradiction | auto | auto].
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto || contradiction.
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto.
    + rewrite !andb_true_iff, Z.eqb_eq in Hsc. destruct Hsc as [[Hlo Hhi] Hr2].
      exists 0. split.
      * repeat split; [destruct lo2; simpl in *; try exact I; apply Z.leb_le in Hlo; lia
                      | destruct hi2; simpl in *; try exact I; apply Z.leb_le in Hhi; lia
                      | destruct Hwf2 as (Hm2 & _); rewrite Z.mod_0_l by lia; lia].
      * intros k Hk. specialize (Hgv k Hk).
        destruct (cw k); simpl in *; [subst; rewrite Z.bits_0; reflexivity | auto | auto].
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto.
    + destruct lo1 as [a|], hi1 as [b|]; try discriminate.
      apply andb_true_iff in Hsc; destruct Hsc as [Ha Hb].
      apply Z.eqb_eq in Ha; apply Z.eqb_eq in Hb.
      destruct Hgv as [n [Hn Hbits]].
      assert (Hn0 : n = 0) by (simpl in Hn; lia). subst n.
      intros k Hk. specialize (Hbits k Hk).
      destruct (cw k); simpl in *; [rewrite Z.bits_0 in Hbits; exact Hbits | auto | auto].
    + rewrite !andb_true_iff, !Z.eqb_eq in Hsc. destruct Hsc as (((Hlo & Hhi) & Hmdiv) & Hrdiv).
      destruct Hwf1 as (Hm1 & Hr1 & _).
      destruct Hwf2 as (Hm2 & Hr2 & _).
      destruct Hgv as [n [(H1lo & H1hi & H1mod) Hbits]].
      exists n. split.
      * repeat split.
        -- destruct lo1, lo2; simpl in *; try exact I; try discriminate; apply Z.leb_le in Hlo; lia.
        -- destruct hi1, hi2; simpl in *; try exact I; try discriminate; apply Z.leb_le in Hhi; lia.
        -- apply (mod_div_compat n r1 m1 r2 m2 Hm1 Hm2 Hr2 Hmdiv Hrdiv H1mod).
      * intros k Hk. specialize (Hbits k Hk). destruct (cw k); [exact Hbits | auto | auto].
    + destruct Hgv as [n [_ Hbits]].
      intros k Hk. specialize (Hbits k Hk). destruct (cw k); simpl in *; auto.
    + intros k Hk. specialize (Hgv k Hk). destruct (cw k); simpl in *; auto.
Qed.

Theorem vou_is_included_sound_conflated : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 ->
  0 < w ->
  vou_is_included v1 v2 = true ->
  gamma_v_conflated le w v1 cw -> gamma_v_conflated le w v2 cw.
Proof.
  intros le w v1 v2 cw Hwf1 Hwf2 Hw Hinc Hc.
  unfold vou_is_included in Hinc.
  destruct (vou_is_bottom v1) eqn:Hbot.
  - exfalso. exact (vou_is_bottom_empty_conflated v1 le w cw Hw Hbot Hc).
  - apply andb_true_iff in Hinc; destruct Hinc as [Hfl Hsc].
    apply andb_true_iff in Hfl; destruct Hfl as [Hinit Hesc].
    assert (Hi_imp : v_init (vou_flags v1) = false -> v_init (vou_flags v2) = false)
      by (destruct (v_init (vou_flags v1)), (v_init (vou_flags v2)); simpl in Hinit; intro H; congruence).
    assert (He_imp : v_esc (vou_flags v1) = true -> v_esc (vou_flags v2) = true)
      by (destruct (v_esc (vou_flags v1)), (v_esc (vou_flags v2)); simpl in Hesc; intro H; congruence).
    destruct Hc as [(Hu & Hi & He) | [(He & Hesc' & Hu) | Hgv]].
    + left. repeat split; auto.
    + right; left. repeat split; auto.
    + right; right. apply vou_is_included_sound with v1; try assumption.
      unfold vou_is_included. rewrite Hbot, Hinit, Hesc, Hsc. reflexivity.
Qed.

Theorem vou_is_included_refl : forall v,
  wf_vou v -> vou_is_included v v = true.
Proof.
  intros [[init esc] [| | lo hi r m |]] Hwf; unfold vou_is_included; simpl.
  - destruct init, esc; reflexivity.
  - destruct init, esc; reflexivity.
  - destruct init, esc; simpl; destruct Hwf as (Hm & Hr & _);
      rewrite !andb_true_iff; repeat split;
      first [destruct lo; simpl; [apply Z.leb_le; lia | reflexivity]
            | destruct hi; simpl; [apply Z.leb_le; lia | reflexivity]
            | apply Z.eqb_eq; apply Z.mod_same; lia
            | apply Z.eqb_eq; apply Z.mod_small; lia].
  - destruct init, esc; reflexivity.
Qed.

(** Join (sound over-approximation of union). *)

Definition opt_min (o1 o2 : option Z) : option Z :=
  match o1, o2 with
  | Some a, Some b => Some (Z.min a b)
  | _, _ => None
  end.

Definition opt_max (o1 o2 : option Z) : option Z :=
  match o1, o2 with
  | Some a, Some b => Some (Z.max a b)
  | _, _ => None
  end.

Definition v_int_join (lo1 hi1 : option Z) (r1 m1 : Z) (lo2 hi2 : option Z) (r2 m2 : Z) : v_scalar :=
  let g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2)) in
  let r := r1 mod g in
  mk_v_int (opt_min lo1 lo2) (opt_max hi1 hi2) r g.

Definition v_scalar_join (s1 s2 : v_scalar) : v_scalar :=
  match s1, s2 with
  | VBot, s | s, VBot => s
  | VTop, _ | _, VTop => VTop
  | VZero, VZero => VZero
  | VZero, VInt lo hi r m | VInt lo hi r m, VZero =>
      v_int_join (Some 0) (Some 0) 0 1 lo hi r m
  | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 =>
      v_int_join lo1 hi1 r1 m1 lo2 hi2 r2 m2
  end.

Definition vou_join (v1 v2 : v_or_uninit) : v_or_uninit :=
  if vou_is_bottom v1 then v2
  else if vou_is_bottom v2 then v1
  else
    mk_vou
      (mk_v_flags (v_init (vou_flags v1) && v_init (vou_flags v2))
                  (v_esc (vou_flags v1) || v_esc (vou_flags v2)))
      (v_scalar_join (vou_val v1) (vou_val v2)).

Lemma gcd3_pos : forall m1 m2 d,
  0 < m1 -> 0 < m2 -> 0 < Z.gcd (Z.gcd m1 m2) d.
Proof.
  intros m1 m2 d Hm1 Hm2.
  assert (Hg12 : 0 < Z.gcd m1 m2) by (apply Z_gcd_pos_l; exact Hm1).
  apply Z_gcd_pos_l; exact Hg12.
Qed.

Lemma gcd3_mod_l : forall x m1 m2 d,
  0 < m1 -> 0 < m2 ->
  (x mod m1) mod (Z.gcd (Z.gcd m1 m2) d) = x mod (Z.gcd (Z.gcd m1 m2) d).
Proof.
  intros x m1 m2 d Hm1 Hm2.
  set (g12 := Z.gcd m1 m2).
  set (g := Z.gcd g12 d).
  assert (Hg12 : 0 < g12) by (unfold g12; apply Z_gcd_pos_l; exact Hm1).
  assert (Hg : 0 < g) by (unfold g; apply Z_gcd_pos_l; exact Hg12).
  destruct (Z.gcd_divide_l m1 m2) as [q1 Hq1]. fold g12 in Hq1.
  destruct (Z.gcd_divide_l g12 d) as [q2 Hq2]. fold g in Hq2.
  rewrite Z.div_mod with (a := x) (b := m1) at 2 by lia.
  set (xd := x / m1). set (xm := x mod m1).
  fold g12 g. rewrite Hq1, Hq2.
  replace (q1 * (q2 * g) * xd + xm) with (xm + (q1 * q2 * xd) * g) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma gcd3_mod_r : forall x m1 m2 d,
  0 < m1 -> 0 < m2 ->
  (x mod m2) mod (Z.gcd (Z.gcd m1 m2) d) = x mod (Z.gcd (Z.gcd m1 m2) d).
Proof.
  intros x m1 m2 d Hm1 Hm2.
  rewrite Z.gcd_comm with (n := m1) (m := m2).
  apply gcd3_mod_l; assumption.
Qed.

Lemma gcd3_rem_eq : forall r1 r2 m1 m2,
  0 < m1 -> 0 < m2 ->
  r2 mod (Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))) =
  r1 mod (Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
Proof.
  intros r1 r2 m1 m2 Hm1 Hm2.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  destruct (Z.gcd_divide_r (Z.gcd m1 m2) (Z.abs (r1 - r2))) as [q Hq]. fold g in Hq.
  assert (Hdiff : r1 - r2 = (if r1 <? r2 then -q else q) * g).
  { destruct (r1 <? r2) eqn:Hlt; [apply Z.ltb_lt in Hlt; rewrite Z.abs_neq in Hq by lia | apply Z.ltb_ge in Hlt; rewrite Z.abs_eq in Hq by lia]; nia. }
  fold g.
  replace r1 with (r2 + (if r1 <? r2 then -q else q) * g) at 1 by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma v_int_join_wf : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  wf_v_scalar (v_int_join lo1 hi1 r1 m1 lo2 hi2 r2 m2).
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 (Hm1 & Hr1 & Hlo1 & Hhi1 & Hlh1) (Hm2 & Hr2 & Hlo2 & Hhi2 & Hlh2).
  unfold v_int_join.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  apply mk_v_int_wf. simpl.
  split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
  - destruct lo1 as [a1|], lo2 as [a2|]; simpl; try exact I.
    destruct (Z.min_dec a1 a2) as [-> | ->].
    + unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1. reflexivity.
    + unfold g; rewrite <- (gcd3_mod_r a2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo2.
      apply gcd3_rem_eq; assumption.
  - destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I.
    destruct (Z.max_dec b1 b2) as [-> | ->].
    + unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1. reflexivity.
    + unfold g; rewrite <- (gcd3_mod_r b2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi2.
      apply gcd3_rem_eq; assumption.
  - destruct lo1, lo2, hi1, hi2; simpl in *; try exact I; lia.
Qed.

Theorem vou_join_wf : forall v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_join v1 v2).
Proof.
  intros [f1 s1] [f2 s2] H1 H2. unfold vou_join.
  destruct (vou_is_bottom (mk_vou f1 s1)); [exact H2 |].
  destruct (vou_is_bottom (mk_vou f2 s2)); [exact H1 |].
  destruct s1, s2; simpl in *; try exact I; try exact H1; try exact H2;
    apply v_int_join_wf; try assumption;
    (simpl; repeat split; try lia; apply Z.mod_1_r).
Qed.

Lemma v_scalar_is_included_mk_v_int_r : forall s lo hi r m,
  wf_v_scalar s -> wf_ival_in (IRange lo hi r m) ->
  v_scalar_is_included s (VInt lo hi r m) = true ->
  v_scalar_is_included s (mk_v_int lo hi r m) = true.
Proof.
  intros s [a|] [b|] r m Hws Hwf Hinc; unfold mk_v_int; simpl in *; try exact Hinc.
  - destruct ((a =? 0) && (b =? 0)) eqn:E0; [| exact Hinc].
    apply andb_true_iff in E0; destruct E0 as [Ea Eb].
    apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; subst.
    destruct s as [| | lo1 hi1 r1 m1 |]; simpl in *; try reflexivity; try discriminate.
    rewrite !andb_true_iff in Hinc. destruct Hinc as (((Hlo & Hhi) & _) & _).
    destruct lo1 as [a1|], hi1 as [b1|]; simpl in *; try discriminate.
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    destruct Hws as (_ & _ & _ & _ & Hlh).
    apply andb_true_iff; split; apply Z.eqb_eq; lia.
  - destruct (Z.eqb m 1); [| exact Hinc].
    destruct s; reflexivity.
Qed.

Lemma v_scalar_is_included_mk_v_int_both : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  v_scalar_is_included (VInt lo1 hi1 r1 m1) (VInt lo2 hi2 r2 m2) = true ->
  v_scalar_is_included (mk_v_int lo1 hi1 r1 m1) (mk_v_int lo2 hi2 r2 m2) = true.
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 Hwf1 Hwf2 Hinc.
  assert (Hrhs : v_scalar_is_included (VInt lo1 hi1 r1 m1) (mk_v_int lo2 hi2 r2 m2) = true)
    by (apply v_scalar_is_included_mk_v_int_r; assumption).
  unfold mk_v_int at 1.
  destruct lo1 as [a|], hi1 as [b|]; try exact Hrhs.
  - destruct ((a =? 0) && (b =? 0)) eqn:E0; [| exact Hrhs].
    apply andb_true_iff in E0; destruct E0 as [Ea Eb].
    apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; subst.
    destruct Hwf1 as (Hm1 & Hr1 & H0m & _). simpl in H0m. rewrite Z.mod_0_l in H0m by lia. subst r1.
    destruct (mk_v_int lo2 hi2 r2 m2) as [| | lo' hi' r' m' |] eqn:Erhs;
      try reflexivity; try discriminate.
    unfold v_scalar_is_included in Hrhs.
    rewrite !andb_true_iff, !Z.eqb_eq in Hrhs. destruct Hrhs as (((Hlo & Hhi) & Hmdiv) & Hrdiv).
    pose proof (mk_v_int_wf lo2 hi2 r2 m2 Hwf2) as Hwfr. rewrite Erhs in Hwfr.
    destruct Hwfr as (Hm' & Hr' & _). rewrite Z.mod_0_l in Hrdiv by lia.
    simpl. rewrite !andb_true_iff, Z.eqb_eq. repeat split.
    + destruct lo'; simpl in *; exact Hlo.
    + destruct hi'; simpl in *; exact Hhi.
    + lia.
  - destruct (Z.eqb m1 1) eqn:Hm1; [| exact Hrhs].
    apply Z.eqb_eq in Hm1; subst m1.
    simpl in Hinc. rewrite !andb_true_iff, !Z.eqb_eq in Hinc. destruct Hinc as (((Hlo & Hhi) & Hmdiv) & Hrdiv).
    destruct lo2; try discriminate; destruct hi2; try discriminate.
    destruct Hwf2 as (Hm2 & Hr2 & _).
    assert (Hm2_1 : m2 = 1).
    { destruct (Z.eq_dec m2 1); [exact e |].
      rewrite Z.mod_small in Hmdiv by lia. discriminate. }
    subst m2. unfold mk_v_int. simpl. reflexivity.
Qed.

Lemma v_int_join_incl_l : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  v_scalar_is_included (VInt lo1 hi1 r1 m1) (v_int_join lo1 hi1 r1 m1 lo2 hi2 r2 m2) = true.
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 H1 H2.
  destruct H1 as (Hm1 & Hr1 & Hlo1 & Hhi1 & Hlh1).
  destruct H2 as (Hm2 & Hr2 & Hlo2 & Hhi2 & Hlh2).
  unfold v_int_join.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  apply v_scalar_is_included_mk_v_int_r.
  - repeat split; lia || assumption.
  - pose proof (v_int_join_wf lo1 hi1 r1 m1 lo2 hi2 r2 m2
      (conj Hm1 (conj Hr1 (conj Hlo1 (conj Hhi1 Hlh1))))
      (conj Hm2 (conj Hr2 (conj Hlo2 (conj Hhi2 Hlh2))))).
    split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
    + destruct lo1 as [a1|], lo2 as [a2|]; simpl; try exact I.
      destruct (Z.min_dec a1 a2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r a2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo2; apply gcd3_rem_eq; assumption].
    + destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I.
      destruct (Z.max_dec b1 b2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r b2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi2; apply gcd3_rem_eq; assumption].
    + destruct lo1, lo2, hi1, hi2; simpl in *; try exact I; lia.
  - simpl. rewrite !andb_true_iff, !Z.eqb_eq. repeat split.
    + destruct lo1, lo2; simpl; try reflexivity; apply Z.leb_le; lia.
    + destruct hi1, hi2; simpl; try reflexivity; apply Z.leb_le; lia.
    + unfold g; rewrite <- (gcd3_mod_l m1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Z.mod_same by lia. apply Z.mod_0_l; lia.
Qed.

Lemma v_int_join_incl_r : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  v_scalar_is_included (VInt lo2 hi2 r2 m2) (v_int_join lo1 hi1 r1 m1 lo2 hi2 r2 m2) = true.
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 H1 H2.
  destruct H1 as (Hm1 & Hr1 & Hlo1 & Hhi1 & Hlh1).
  destruct H2 as (Hm2 & Hr2 & Hlo2 & Hhi2 & Hlh2).
  unfold v_int_join.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  apply v_scalar_is_included_mk_v_int_r.
  - repeat split; lia || assumption.
  - split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
    + destruct lo1 as [a1|], lo2 as [a2|]; simpl; try exact I.
      destruct (Z.min_dec a1 a2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r a2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo2; apply gcd3_rem_eq; assumption].
    + destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I.
      destruct (Z.max_dec b1 b2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r b2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi2; apply gcd3_rem_eq; assumption].
    + destruct lo1, lo2, hi1, hi2; simpl in *; try exact I; lia.
  - simpl. rewrite !andb_true_iff, !Z.eqb_eq. repeat split.
    + destruct lo1, lo2; simpl; try reflexivity; apply Z.leb_le; lia.
    + destruct hi1, hi2; simpl; try reflexivity; apply Z.leb_le; lia.
    + unfold g; rewrite <- (gcd3_mod_r m2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Z.mod_same by lia. apply Z.mod_0_l; lia.
    + apply gcd3_rem_eq; assumption.
Qed.

Lemma v_scalar_join_incl_l : forall s1 s2,
  wf_v_scalar s1 -> wf_v_scalar s2 ->
  v_scalar_is_included s1 (v_scalar_join s1 s2) = true.
Proof.
  intros s1 s2 H1 H2.
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |]; simpl in *;
    try reflexivity.
  - (* VZero, VInt *)
    unfold v_int_join.
    set (g := Z.gcd (Z.gcd 1 m2) (Z.abs (0 - r2))).
    assert (Hg1 : g = 1) by (unfold g; rewrite Z.gcd_1_l, Z.gcd_1_l; reflexivity).
    rewrite Hg1, Z.mod_1_r.
    change (v_scalar_is_included VZero (mk_v_int (opt_min (Some 0) lo2) (opt_max (Some 0) hi2) 0 1) = true).
    apply v_scalar_is_included_mk_v_int_r; [exact I | |].
    + simpl; repeat split; try lia;
        [destruct lo2; simpl; [apply Z.mod_1_r | exact I]
        | destruct hi2; simpl; [apply Z.mod_1_r | exact I]
        | destruct lo2, hi2; simpl in *; try exact I; lia].
    + simpl. rewrite !andb_true_iff. repeat split;
        [destruct lo2; simpl; [apply Z.leb_le; lia | reflexivity]
        | destruct hi2; simpl; [apply Z.leb_le; lia | reflexivity]].
  - (* VInt, VBot *)
    destruct H1 as (Hm1 & Hr1 & _).
    rewrite !andb_true_iff; repeat split;
      first [destruct lo1; simpl; [apply Z.leb_le; lia | reflexivity]
            | destruct hi1; simpl; [apply Z.leb_le; lia | reflexivity]
            | apply Z.eqb_eq; apply Z.mod_same; lia
            | apply Z.eqb_eq; apply Z.mod_small; lia].
  - (* VInt, VZero *)
    apply v_int_join_incl_r; [simpl; repeat split; try lia; apply Z.mod_1_r | exact H1].
  - (* VInt, VInt *)
    apply v_int_join_incl_l; assumption.
Qed.

Lemma v_scalar_join_incl_r : forall s1 s2,
  wf_v_scalar s1 -> wf_v_scalar s2 ->
  v_scalar_is_included s2 (v_scalar_join s1 s2) = true.
Proof.
  intros s1 s2 H1 H2.
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |]; simpl in *;
    try reflexivity.
  - (* VBot, VInt *)
    destruct H2 as (Hm2 & Hr2 & _).
    rewrite !andb_true_iff; repeat split;
      first [destruct lo2; simpl; [apply Z.leb_le; lia | reflexivity]
            | destruct hi2; simpl; [apply Z.leb_le; lia | reflexivity]
            | apply Z.eqb_eq; apply Z.mod_same; lia
            | apply Z.eqb_eq; apply Z.mod_small; lia].
  - (* VZero, VInt *)
    apply v_int_join_incl_r; [simpl; repeat split; try lia; apply Z.mod_1_r | exact H2].
  - (* VInt, VZero *)
    unfold v_int_join.
    set (g := Z.gcd (Z.gcd 1 m1) (Z.abs (0 - r1))).
    assert (Hg1 : g = 1) by (unfold g; rewrite Z.gcd_1_l, Z.gcd_1_l; reflexivity).
    rewrite Hg1, Z.mod_1_r.
    change (v_scalar_is_included VZero (mk_v_int (opt_min (Some 0) lo1) (opt_max (Some 0) hi1) 0 1) = true).
    apply v_scalar_is_included_mk_v_int_r; [exact I | |].
    + simpl; repeat split; try lia;
        [destruct lo1; simpl; [apply Z.mod_1_r | exact I]
        | destruct hi1; simpl; [apply Z.mod_1_r | exact I]
        | destruct lo1, hi1; simpl in *; try exact I; lia].
    + simpl. rewrite !andb_true_iff. repeat split;
        [destruct lo1; simpl; [apply Z.leb_le; lia | reflexivity]
        | destruct hi1; simpl; [apply Z.leb_le; lia | reflexivity]].
  - (* VInt, VInt *)
    apply v_int_join_incl_r; assumption.
Qed.

Theorem vou_join_incl_l : forall v1 v2,
  wf_vou v1 -> wf_vou v2 ->
  vou_is_included v1 (vou_join v1 v2) = true.
Proof.
  intros v1 v2 H1 H2. unfold vou_join.
  destruct (vou_is_bottom v1) eqn:Hb1.
  - unfold vou_is_included. rewrite Hb1. reflexivity.
  - destruct (vou_is_bottom v2) eqn:Hb2.
    + apply vou_is_included_refl; exact H1.
    + unfold vou_is_included. rewrite Hb1. simpl.
      rewrite !andb_true_iff. repeat split.
      * destruct (v_init (vou_flags v1)), (v_init (vou_flags v2)); reflexivity.
      * destruct (v_esc (vou_flags v1)), (v_esc (vou_flags v2)); reflexivity.
      * apply v_scalar_join_incl_l; assumption.
Qed.

Theorem vou_join_incl_r : forall v1 v2,
  wf_vou v1 -> wf_vou v2 ->
  vou_is_included v2 (vou_join v1 v2) = true.
Proof.
  intros v1 v2 H1 H2. unfold vou_join.
  destruct (vou_is_bottom v1) eqn:Hb1.
  - apply vou_is_included_refl; exact H2.
  - destruct (vou_is_bottom v2) eqn:Hb2.
    + unfold vou_is_included. rewrite Hb2. reflexivity.
    + unfold vou_is_included. rewrite Hb2. simpl.
      rewrite !andb_true_iff. repeat split.
      * destruct (v_init (vou_flags v1)), (v_init (vou_flags v2)); reflexivity.
      * destruct (v_esc (vou_flags v1)), (v_esc (vou_flags v2)); reflexivity.
      * apply v_scalar_join_incl_r; assumption.
Qed.

Theorem vou_join_sound_l : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v le w v1 cw -> gamma_v le w (vou_join v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hgv.
  eapply vou_is_included_sound; [exact H1 | apply vou_join_wf; assumption | exact Hw | apply vou_join_incl_l; assumption | exact Hgv].
Qed.

Theorem vou_join_sound_r : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v le w v2 cw -> gamma_v le w (vou_join v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hgv.
  eapply vou_is_included_sound; [exact H2 | apply vou_join_wf; assumption | exact Hw | apply vou_join_incl_r; assumption | exact Hgv].
Qed.

Theorem vou_join_sound_conflated_l : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v_conflated le w v1 cw -> gamma_v_conflated le w (vou_join v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hc.
  eapply vou_is_included_sound_conflated; [exact H1 | apply vou_join_wf; assumption | exact Hw | apply vou_join_incl_l; assumption | exact Hc].
Qed.

Theorem vou_join_sound_conflated_r : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v_conflated le w v2 cw -> gamma_v_conflated le w (vou_join v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hc.
  eapply vou_is_included_sound_conflated; [exact H2 | apply vou_join_wf; assumption | exact Hw | apply vou_join_incl_r; assumption | exact Hc].
Qed.

(** Narrow (typed value intersection) and narrow_reinterpret (bit-level intersection). *)

Definition opt_max_lo (lo1 lo2 : option Z) : option Z :=
  match lo1, lo2 with
  | Some a1, Some a2 => Some (Z.max a1 a2)
  | Some a, None | None, Some a => Some a
  | None, None => None
  end.

Definition opt_min_hi (hi1 hi2 : option Z) : option Z :=
  match hi1, hi2 with
  | Some b1, Some b2 => Some (Z.min b1 b2)
  | Some b, None | None, Some b => Some b
  | None, None => None
  end.

Definition v_int_narrow (lo1 hi1 : option Z) (r1 m1 : Z) (lo2 hi2 : option Z) (r2 m2 : Z) : v_scalar :=
  let g := Z.gcd m1 m2 in
  if negb (Z.eqb ((r1 - r2) mod g) 0) then VBot
  else
    let '(r, m) := if m2 <=? m1 then (r1, m1) else (r2, m2) in
    let lo := match opt_max_lo lo1 lo2 with None => None | Some a => Some (round_up_mod a r m) end in
    let hi := match opt_min_hi hi1 hi2 with None => None | Some b => Some (round_down_mod b r m) end in
    match lo, hi with
    | Some a, Some b => if b <? a then VBot else mk_v_int (Some a) (Some b) r m
    | _, _ => mk_v_int lo hi r m
    end.

Definition v_scalar_narrow (s1 s2 : v_scalar) : v_scalar :=
  match s1, s2 with
  | VBot, _ | _, VBot => VBot
  | VTop, s | s, VTop => s
  | VZero, VZero => VZero
  | VZero, VInt lo hi r _ | VInt lo hi r _, VZero =>
      if bound_le_b lo 0 && bound_ge_b hi 0 && Z.eqb r 0 then VZero else VBot
  | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 =>
      v_int_narrow lo1 hi1 r1 m1 lo2 hi2 r2 m2
  end.

Definition vou_narrow (v1 v2 : v_or_uninit) : v_or_uninit :=
  mk_vou
    (mk_v_flags (v_init (vou_flags v1) || v_init (vou_flags v2))
                (v_esc (vou_flags v1) && v_esc (vou_flags v2)))
    (v_scalar_narrow (vou_val v1) (vou_val v2)).

Lemma v_int_narrow_wf : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  wf_v_scalar (v_int_narrow lo1 hi1 r1 m1 lo2 hi2 r2 m2).
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 (Hm1 & Hr1 & _) (Hm2 & Hr2 & _).
  unfold v_int_narrow.
  destruct (negb (((r1 - r2) mod Z.gcd m1 m2) =? 0)); [exact I |].
  assert (Hrm : forall r m, 0 < m -> 0 <= r < m ->
    wf_v_scalar (let lo := match opt_max_lo lo1 lo2 with None => None | Some a => Some (round_up_mod a r m) end in
                 let hi := match opt_min_hi hi1 hi2 with None => None | Some b => Some (round_down_mod b r m) end in
                 match lo, hi with
                 | Some a, Some b => if b <? a then VBot else mk_v_int (Some a) (Some b) r m
                 | _, _ => mk_v_int lo hi r m
                 end)).
  { intros r m Hm Hr.
    destruct (opt_max_lo lo1 lo2) as [a|], (opt_min_hi hi1 hi2) as [b|]; cbv zeta iota.
    - destruct (round_down_mod b r m <? round_up_mod a r m) eqn:Hlt; [exact I |].
      apply Z.ltb_ge in Hlt. apply mk_v_int_wf.
      simpl. repeat split; try lia;
        [apply round_up_mod_mod; assumption | apply round_down_mod_mod; assumption].
    - apply mk_v_int_wf. simpl. repeat split; try lia; apply round_up_mod_mod; assumption.
    - apply mk_v_int_wf. simpl. repeat split; try lia; apply round_down_mod_mod; assumption.
    - apply mk_v_int_wf. simpl. repeat split; try lia. }
  destruct (m2 <=? m1); apply Hrm; assumption.
Qed.

Theorem vou_narrow_wf : forall v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_narrow v1 v2).
Proof.
  intros [f1 s1] [f2 s2] H1 H2. unfold vou_narrow; simpl.
  destruct s1, s2; simpl in *; try exact I; try exact H1; try exact H2.
  - destruct (bound_le_b lo 0 && bound_ge_b hi 0 && (rem =? 0)); exact I.
  - destruct (bound_le_b lo 0 && bound_ge_b hi 0 && (rem =? 0)); exact I.
  - apply v_int_narrow_wf; assumption.
Qed.

Theorem vou_narrow_sound_val : forall v1 v2 cv,
  wf_vou v1 -> wf_vou v2 ->
  gamma_vou_val v1 cv -> gamma_vou_val v2 cv ->
  gamma_vou_val (vou_narrow v1 v2) cv.
Proof.
  intros [f1 s1] [f2 s2] [n | | ] H1 H2 Hv1 Hv2; simpl in *.
  - destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |];
      simpl in *; try contradiction; try exact I; try exact Hv1; try exact Hv2.
    + subst n. destruct Hv2 as (Hlo & Hhi & Hmod).
      assert (Hcond : bound_le_b lo2 0 && bound_ge_b hi2 0 && (r2 =? 0) = true).
      { destruct H2 as (Hm2 & _). rewrite Z.mod_0_l in Hmod by lia.
        rewrite !andb_true_iff, Z.eqb_eq. repeat split;
          [destruct lo2; simpl in *; [apply Z.leb_le; lia | reflexivity]
          | destruct hi2; simpl in *; [apply Z.leb_le; lia | reflexivity]
          | lia]. }
      rewrite Hcond. reflexivity.
    + subst n. destruct Hv1 as (Hlo & Hhi & Hmod).
      assert (Hcond : bound_le_b lo1 0 && bound_ge_b hi1 0 && (r1 =? 0) = true).
      { destruct H1 as (Hm1 & _). rewrite Z.mod_0_l in Hmod by lia.
        rewrite !andb_true_iff, Z.eqb_eq. repeat split;
          [destruct lo1; simpl in *; [apply Z.leb_le; lia | reflexivity]
          | destruct hi1; simpl in *; [apply Z.leb_le; lia | reflexivity]
          | lia]. }
      rewrite Hcond. reflexivity.
    + unfold v_int_narrow.
      destruct H1 as (Hm1 & Hr1 & _). destruct H2 as (Hm2 & Hr2 & _).
      destruct Hv1 as (H1lo & H1hi & H1mod). destruct Hv2 as (H2lo & H2hi & H2mod).
      set (g := Z.gcd m1 m2).
      assert (Hg : 0 < g) by (unfold g; apply Z_gcd_pos_l; exact Hm1).
      assert (Hdiff0 : (r1 - r2) mod g = 0).
      { unfold g. rewrite Zminus_mod.
        rewrite <- H1mod, <- H2mod.
        rewrite (Z_mod_gcd_l n m1 m2 Hm1 Hm2).
        rewrite (Z_mod_gcd_r n m1 m2 Hm1 Hm2).
        fold g. replace (n mod g - n mod g) with 0 by lia.
        apply Z.mod_0_l; lia. }
      rewrite Hdiff0, Z.eqb_refl. simpl.
      assert (Hstep : forall r m, 0 < m -> 0 <= r < m -> n mod m = r ->
        gamma_vou_val
          (mk_vou (mk_v_flags (v_init f1 || v_init f2) (v_esc f1 && v_esc f2))
            (let lo := match opt_max_lo lo1 lo2 with None => None | Some a => Some (round_up_mod a r m) end in
             let hi := match opt_min_hi hi1 hi2 with None => None | Some b => Some (round_down_mod b r m) end in
             match lo, hi with
             | Some a, Some b => if b <? a then VBot else mk_v_int (Some a) (Some b) r m
             | _, _ => mk_v_int lo hi r m
             end)) (CV_int n)).
      { intros r m Hm Hr Hnm.
        assert (Hlo_n : bound_le (match opt_max_lo lo1 lo2 with None => None | Some a => Some (round_up_mod a r m) end) n).
        { destruct lo1 as [a1|], lo2 as [a2|]; simpl in *; try exact I;
            apply round_up_mod_least; try assumption; lia. }
        assert (Hhi_n : bound_ge (match opt_min_hi hi1 hi2 with None => None | Some b => Some (round_down_mod b r m) end) n).
        { destruct hi1 as [b1|], hi2 as [b2|]; simpl in *; try exact I;
            apply round_down_mod_greatest; try assumption; lia. }
        destruct (opt_max_lo lo1 lo2) as [a|] eqn:Elo, (opt_min_hi hi1 hi2) as [b|] eqn:Ehi; cbv zeta iota.
        - replace (round_down_mod b r m <? round_up_mod a r m) with false
            by (symmetry; apply Z.ltb_ge; simpl in Hlo_n, Hhi_n; lia).
          apply mk_v_int_gamma_val. simpl. repeat split; assumption.
        - apply mk_v_int_gamma_val. simpl. repeat split; assumption.
        - apply mk_v_int_gamma_val. simpl. repeat split; assumption.
        - apply mk_v_int_gamma_val. simpl. repeat split; assumption. }
      destruct (m2 <=? m1); apply Hstep; assumption.
  - rewrite Hv1, Hv2. reflexivity.
  - rewrite Hv1, Hv2. reflexivity.
Qed.

Theorem vou_narrow_sound_isotropic : forall le w v1 v2 cw,
  vou_is_isotropic v1 = true -> vou_is_isotropic v2 = true ->
  gamma_v le w v1 cw -> gamma_v le w v2 cw ->
  gamma_v le w (vou_narrow v1 v2) cw.
Proof.
  intros le w [f1 s1] [f2 s2] cw Hiso1 Hiso2 H1 H2.
  destruct s1; try discriminate; destruct s2; try discriminate; simpl in *;
    intros k Hk; specialize (H1 k Hk); specialize (H2 k Hk);
    destruct (cw k); simpl in *;
    try (rewrite H1, H2; reflexivity); try contradiction; try exact H1; try exact H2; exact I.
Qed.

(** Bit-level narrow_reinterpret: unconditionally sound on gamma_v for any le, w > 0! *)

Definition vou_narrow_reinterpret (le : bool) (w : Z) (v1 v2 : v_or_uninit) : v_or_uninit :=
  let f := mk_v_flags (v_init (vou_flags v1) || v_init (vou_flags v2))
                      (v_esc (vou_flags v1) && v_esc (vou_flags v2)) in
  if vou_is_isotropic v1 && vou_is_isotropic v2 then vou_narrow v1 v2
  else if (w <=? 0) then mk_vou f VTop
  else if v_init f && negb (v_esc f) then
    vou_narrow (vou_extract_bits le 0 (w - 1) w v1) (vou_extract_bits le 0 (w - 1) w v2)
  else
    match vou_val v1, vou_val v2 with
    | VBot, _ | _, VBot => mk_vou f VBot
    | VZero, _ | _, VZero => mk_vou f VZero
    | _, _ => mk_vou f VTop
    end.

Theorem vou_narrow_reinterpret_wf : forall le w v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_narrow_reinterpret le w v1 v2).
Proof.
  intros le w v1 v2 H1 H2. unfold vou_narrow_reinterpret.
  destruct (vou_is_isotropic v1 && vou_is_isotropic v2); [apply vou_narrow_wf; assumption |].
  destruct (w <=? 0); [exact I |].
  simpl v_init; simpl v_esc.
  destruct ((v_init (vou_flags v1) || v_init (vou_flags v2)) &&
            negb (v_esc (vou_flags v1) && v_esc (vou_flags v2))).
  - apply vou_narrow_wf; apply vou_extract_bits_wf; assumption.
  - destruct (vou_val v1), (vou_val v2); exact I.
Qed.

Lemma cword_of_Z_inj_mod : forall le w n1 n2,
  0 < w ->
  0 <= n1 < 2 ^ w -> 0 <= n2 < 2 ^ w ->
  (forall k, 0 <= k < w -> Z.testbit n1 (bit_pos le w k) = Z.testbit n2 (bit_pos le w k)) ->
  n1 = n2.
Proof.
  intros le w n1 n2 Hw Hn1 Hn2 Hbits.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z_lt_ge_dec i w) as [Hlt | Hge].
  - specialize (Hbits (bit_pos le w i) (bit_pos_range le w i (ltac:(lia)))).
    rewrite bit_pos_involutive in Hbits. exact Hbits.
  - rewrite (testbit_nonneg_above n1 w i Hn1 (ltac:(lia)) (ltac:(lia))).
    rewrite (testbit_nonneg_above n2 w i Hn2 (ltac:(lia)) (ltac:(lia))).
    reflexivity.
Qed.

Theorem vou_narrow_reinterpret_sound : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 ->
  0 < w ->
  gamma_v le w v1 cw -> gamma_v le w v2 cw ->
  gamma_v le w (vou_narrow_reinterpret le w v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hgv1 Hgv2.
  unfold vou_narrow_reinterpret.
  destruct (vou_is_isotropic v1 && vou_is_isotropic v2) eqn:Hiso.
  { apply andb_true_iff in Hiso; destruct Hiso as [Hi1 Hi2].
    apply vou_narrow_sound_isotropic; assumption. }
  replace (w <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hw).
  set (f := mk_v_flags (v_init (vou_flags v1) || v_init (vou_flags v2))
                       (v_esc (vou_flags v1) && v_esc (vou_flags v2))).
  assert (Hflag_bits : forall k, 0 <= k < w ->
    match cw k with
    | CB_bit _ => True
    | CB_uninit => v_init f = false
    | CB_esc => v_esc f = true
    end).
  { intros k Hk.
    pose proof (gamma_v_implies_bits le w v1 cw k Hgv1 Hk) as Hb1.
    pose proof (gamma_v_implies_bits le w v2 cw k Hgv2 Hk) as Hb2.
    destruct (cw k); simpl in *; [exact I | unfold f; simpl; rewrite Hb1, Hb2; reflexivity
                                          | unfold f; simpl; rewrite Hb1, Hb2; reflexivity]. }
  destruct (v_init f && negb (v_esc f)) eqn:Hclean.
  - apply andb_true_iff in Hclean; destruct Hclean as [Hf_init Hf_esc].
    apply negb_true_iff in Hf_esc.
    assert (Hall : cword_all_bits w cw).
    { intros k Hk. specialize (Hflag_bits k Hk).
      destruct (cw k) as [b | |]; [exists b; reflexivity | congruence | congruence]. }
    pose proof (vou_extract_bits_sound le 0 (w - 1) w v1 cw H1 (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) Hgv1) as He1.
    pose proof (vou_extract_bits_sound le 0 (w - 1) w v2 cw H2 (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) Hgv2) as He2.
    replace (w - 1 - 0 + 1) with w in He1, He2 by lia.
    assert (Hsl : cword_eq_on w (cword_slice cw 0) cw) by (intros k _; unfold cword_slice; f_equal; lia).
    apply (gamma_v_eq_on le w _ _ cw Hsl) in He1.
    apply (gamma_v_eq_on le w _ _ cw Hsl) in He2.
    set (e1 := vou_extract_bits le 0 (w - 1) w v1) in *.
    set (e2 := vou_extract_bits le 0 (w - 1) w v2) in *.
    assert (Hwe1 : wf_vou e1) by (apply vou_extract_bits_wf; exact H1).
    assert (Hwe2 : wf_vou e2) by (apply vou_extract_bits_wf; exact H2).
    assert (Hext_Z : forall e, wf_vou e ->
      (match vou_val e with VInt lo hi _ _ => exists a b, lo = Some a /\ hi = Some b /\ 0 <= a /\ b < 2 ^ w | _ => True end) ->
      gamma_v le w e cw ->
      exists n, 0 <= n < 2 ^ w /\ gamma_vou_val e (CV_int n) /\ cword_eq_on w cw (cword_of_Z le w n)).
    { intros [fe se] Hwe Hbr Hge.
      destruct se as [| | lo hi r m |]; simpl in *.
      - exfalso. destruct (Hall 0 (ltac:(lia))) as [b Hb].
        specialize (Hge 0 (ltac:(lia))). rewrite Hb in Hge. exact Hge.
      - exists 0. repeat split; [lia | apply Z.pow_pos_nonneg; lia |].
        intros k Hk. destruct (Hall k Hk) as [b Hb].
        specialize (Hge k Hk). rewrite Hb in Hge. simpl in Hge. subst b.
        unfold cword_of_Z. rewrite Z.bits_0. exact Hb.
      - destruct Hbr as (a & b & -> & -> & Ha0 & Hblt).
        destruct Hge as [n [Hn Hbits]]. exists n.
        split; [simpl in Hn; lia | split; [exact Hn |]].
        intros k Hk. destruct (Hall k Hk) as [bit Hbit].
        specialize (Hbits k Hk). rewrite Hbit in Hbits. subst bit.
        unfold cword_of_Z. exact Hbit.
      - (* VTop: build integer from cw *)
        assert (HmkZ : forall (m : nat), Z.of_nat m <= w -> exists n, 0 <= n < 2 ^ (Z.of_nat m) /\
          forall j, 0 <= j < Z.of_nat m ->
            cw (bit_pos le w j) = CB_bit (Z.testbit n j)).
        { induction m as [| m' IH]; intro Hmw.
          - exists 0. split; [simpl; lia | intros j Hj; lia].
          - destruct (IH (ltac:(lia))) as [n0 [Hn0 Hjn0]].
            assert (Hbp : 0 <= bit_pos le w (Z.of_nat m') < w) by (apply bit_pos_range; lia).
            destruct (Hall _ Hbp) as [bit Hbit].
            exists (if bit then n0 + 2 ^ (Z.of_nat m') else n0).
            assert (Hpow : 0 < 2 ^ (Z.of_nat m')) by (apply Z.pow_pos_nonneg; lia).
            assert (HpowS : 2 ^ (Z.of_nat (S m')) = 2 ^ (Z.of_nat m') + 2 ^ (Z.of_nat m')).
            { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
            split; [destruct bit; lia |].
            intros j Hj.
            destruct (Z.eq_dec j (Z.of_nat m')) as [-> | Hneq].
            + rewrite Hbit. f_equal. destruct bit.
              * replace (n0 + 2 ^ Z.of_nat m') with (Z.lor n0 (Z.shiftl 1 (Z.of_nat m'))).
                -- rewrite Z.lor_spec, Z.shiftl_spec by lia.
                   replace (Z.of_nat m' - Z.of_nat m') with 0 by lia. simpl. rewrite orb_true_r. reflexivity.
                -- rewrite Z_lor_add_disjoint.
                   ++ rewrite Z.shiftl_mul_pow2 by lia. lia.
                   ++ lia.
                   ++ rewrite Z.shiftl_mul_pow2 by lia. lia.
                   ++ apply Z_land_shift_disjoint with (Z.of_nat m'); lia.
              * symmetry. apply testbit_nonneg_above with (Z.of_nat m'); lia.
            + rewrite Hjn0 by lia. f_equal. destruct bit; [| reflexivity].
              replace (n0 + 2 ^ Z.of_nat m') with (Z.lor n0 (Z.shiftl 1 (Z.of_nat m'))).
              * rewrite Z.lor_spec, Z.shiftl_spec_low by lia. rewrite orb_false_r. reflexivity.
              * rewrite Z_lor_add_disjoint;
                  [rewrite Z.shiftl_mul_pow2 by lia; lia | lia
                  | rewrite Z.shiftl_mul_pow2 by lia; lia
                  | apply Z_land_shift_disjoint with (Z.of_nat m'); lia]. }
        destruct (HmkZ (Z.to_nat w) (ltac:(rewrite Z2Nat.id by lia; lia))) as [n [Hn Hjn]].
        rewrite Z2Nat.id in Hn, Hjn by lia.
        exists n. split; [exact Hn | split; [exact I |]].
        intros k Hk. unfold cword_of_Z.
        specialize (Hjn (bit_pos le w k) (bit_pos_range le w k Hk)).
        rewrite bit_pos_involutive in Hjn. exact Hjn. }
    assert (Hbr1 : match vou_val e1 with VInt lo hi _ _ => exists a b, lo = Some a /\ hi = Some b /\ 0 <= a /\ b < 2 ^ w | _ => True end).
    { destruct (vou_val e1) eqn:Ee1; try exact I.
      replace w with (w - 1 - 0 + 1) by lia.
      eapply vou_extract_bits_bounds; [exact H1 | | | | exact Ee1]; lia. }
    assert (Hbr2 : match vou_val e2 with VInt lo hi _ _ => exists a b, lo = Some a /\ hi = Some b /\ 0 <= a /\ b < 2 ^ w | _ => True end).
    { destruct (vou_val e2) eqn:Ee2; try exact I.
      replace w with (w - 1 - 0 + 1) by lia.
      eapply vou_extract_bits_bounds; [exact H2 | | | | exact Ee2]; lia. }
    destruct (Hext_Z e1 Hwe1 Hbr1 He1) as (n1 & Hn1 & Hgv1' & Hcw1).
    destruct (Hext_Z e2 Hwe2 Hbr2 He2) as (n2 & Hn2 & Hgv2' & Hcw2).
    assert (Hn_eq : n1 = n2).
    { apply cword_of_Z_inj_mod with le w; try assumption.
      intros k Hk.
      pose proof (Hcw1 k Hk) as E1. pose proof (Hcw2 k Hk) as E2.
      unfold cword_of_Z in E1, E2. congruence. }
    subst n2.
    pose proof (vou_narrow_sound_val e1 e2 (CV_int n1) Hwe1 Hwe2 Hgv1' Hgv2') as Hnv.
    destruct (vou_narrow e1 e2) as [fn sn] eqn:En.
    destruct sn as [| | lo hi r m |]; simpl in *.
    + contradiction.
    + subst n1. intros k Hk. rewrite Hcw1 by exact Hk. unfold cword_of_Z. rewrite Z.bits_0. reflexivity.
    + exists n1. split; [exact Hnv |].
      intros k Hk. rewrite Hcw1 by exact Hk. reflexivity.
    + intros k Hk. rewrite Hcw1 by exact Hk. exact I.
  - (* Not clean (either v_init f = false or v_esc f = true) *)
    destruct v1 as [f1 s1]; destruct v2 as [f2 s2]; simpl in *.
    destruct s1; destruct s2; simpl in *;
      try (intros k Hk; specialize (Hflag_bits k Hk);
           pose proof (gamma_v_implies_bits le w (mk_vou f1 _) cw k Hgv1 Hk) as Hb1;
           pose proof (gamma_v_implies_bits le w (mk_vou f2 _) cw k Hgv2 Hk) as Hb2;
           destruct (cw k); simpl in *; auto || contradiction).
Qed.

(** Widening (FIXED: preserves v_init := v1.v_init && v2.v_init and v_esc := v1.v_esc || v2.v_esc
    so join v1 v2 <= widen v1 v2 ALWAYS holds, fixing Frama-C 34.0~beta cvalue.ml:714-715!). *)

Definition v_int_widen (lo1 hi1 : option Z) (r1 m1 : Z) (lo2 hi2 : option Z) (r2 m2 : Z) : v_scalar :=
  let g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2)) in
  let r := r1 mod g in
  let lo := match lo1, lo2 with
            | Some a1, Some a2 => if a2 <? a1 then None else Some a1
            | _, _ => None
            end in
  let hi := match hi1, hi2 with
            | Some b1, Some b2 => if b1 <? b2 then None else Some b1
            | _, _ => None
            end in
  mk_v_int lo hi r g.

Definition v_scalar_widen (s1 s2 : v_scalar) : v_scalar :=
  match s1, s2 with
  | VBot, s | s, VBot => s
  | VTop, _ | _, VTop => VTop
  | VZero, VZero => VZero
  | VZero, VInt lo hi r m => v_int_widen (Some 0) (Some 0) 0 1 lo hi r m
  | VInt lo hi r m, VZero => v_int_widen lo hi r m (Some 0) (Some 0) 0 1
  | VInt lo1 hi1 r1 m1, VInt lo2 hi2 r2 m2 => v_int_widen lo1 hi1 r1 m1 lo2 hi2 r2 m2
  end.

Definition vou_widen (v1 v2 : v_or_uninit) : v_or_uninit :=
  if vou_is_bottom v1 then v2
  else if vou_is_bottom v2 then v1
  else
    mk_vou
      (mk_v_flags (v_init (vou_flags v1) && v_init (vou_flags v2))
                  (v_esc (vou_flags v1) || v_esc (vou_flags v2)))
      (v_scalar_widen (vou_val v1) (vou_val v2)).

Lemma v_int_widen_wf : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  wf_v_scalar (v_int_widen lo1 hi1 r1 m1 lo2 hi2 r2 m2).
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 (Hm1 & Hr1 & Hlo1 & Hhi1 & Hlh1) (Hm2 & Hr2 & Hlo2 & Hhi2 & Hlh2).
  unfold v_int_widen.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  apply mk_v_int_wf. simpl.
  split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
  - destruct lo1 as [a1|], lo2 as [a2|]; try exact I.
    destruct (a2 <? a1); [exact I |].
    unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1. reflexivity.
  - destruct hi1 as [b1|], hi2 as [b2|]; try exact I.
    destruct (b1 <? b2); [exact I |].
    unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1. reflexivity.
  - destruct lo1 as [a1|], lo2 as [a2|], hi1 as [b1|], hi2 as [b2|]; simpl in *; try exact I;
      try destruct (a2 <? a1); try destruct (b1 <? b2); exact I || lia.
Qed.

Theorem vou_widen_wf : forall v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_widen v1 v2).
Proof.
  intros [f1 s1] [f2 s2] H1 H2. unfold vou_widen.
  destruct (vou_is_bottom (mk_vou f1 s1)); [exact H2 |].
  destruct (vou_is_bottom (mk_vou f2 s2)); [exact H1 |].
  destruct s1, s2; simpl in *; try exact I; try exact H1; try exact H2;
    apply v_int_widen_wf; try assumption;
    (simpl; repeat split; try lia; apply Z.mod_1_r).
Qed.

Lemma v_int_join_incl_widen : forall lo1 hi1 r1 m1 lo2 hi2 r2 m2,
  wf_ival_in (IRange lo1 hi1 r1 m1) ->
  wf_ival_in (IRange lo2 hi2 r2 m2) ->
  v_scalar_is_included (v_int_join lo1 hi1 r1 m1 lo2 hi2 r2 m2)
                       (v_int_widen lo1 hi1 r1 m1 lo2 hi2 r2 m2) = true.
Proof.
  intros lo1 hi1 r1 m1 lo2 hi2 r2 m2 H1 H2.
  destruct H1 as (Hm1 & Hr1 & Hlo1 & Hhi1 & Hlh1).
  destruct H2 as (Hm2 & Hr2 & Hlo2 & Hhi2 & Hlh2).
  unfold v_int_join, v_int_widen.
  set (g := Z.gcd (Z.gcd m1 m2) (Z.abs (r1 - r2))).
  assert (Hg : 0 < g) by (apply gcd3_pos; assumption).
  apply v_scalar_is_included_mk_v_int_both.
  - split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
    + destruct lo1 as [a1|], lo2 as [a2|]; simpl; try exact I.
      destruct (Z.min_dec a1 a2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r a2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo2; apply gcd3_rem_eq; assumption].
    + destruct hi1 as [b1|], hi2 as [b2|]; simpl; try exact I.
      destruct (Z.max_dec b1 b2) as [-> | ->];
        [unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1; reflexivity
        | unfold g; rewrite <- (gcd3_mod_r b2 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi2; apply gcd3_rem_eq; assumption].
    + destruct lo1, lo2, hi1, hi2; simpl in *; try exact I; lia.
  - split; [exact Hg | split; [apply Z.mod_pos_bound; exact Hg | repeat split]].
    + destruct lo1 as [a1|], lo2 as [a2|]; try exact I.
      destruct (a2 <? a1); [exact I |].
      unfold g; rewrite <- (gcd3_mod_l a1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hlo1. reflexivity.
    + destruct hi1 as [b1|], hi2 as [b2|]; try exact I.
      destruct (b1 <? b2); [exact I |].
      unfold g; rewrite <- (gcd3_mod_l b1 m1 m2 (Z.abs (r1 - r2)) Hm1 Hm2), Hhi1. reflexivity.
    + destruct lo1 as [a1|], lo2 as [a2|], hi1 as [b1|], hi2 as [b2|]; simpl in *; try exact I;
        try destruct (a2 <? a1); try destruct (b1 <? b2); exact I || lia.
  - simpl. rewrite !andb_true_iff, !Z.eqb_eq. repeat split.
    + destruct lo1 as [a1|], lo2 as [a2|]; simpl; try reflexivity.
      destruct (a2 <? a1) eqn:Hlt; [reflexivity | apply Z.ltb_ge in Hlt; apply Z.leb_le; lia].
    + destruct hi1 as [b1|], hi2 as [b2|]; simpl; try reflexivity.
      destruct (b1 <? b2) eqn:Hlt; [reflexivity | apply Z.ltb_ge in Hlt; apply Z.leb_le; lia].
    + apply Z.mod_same; lia.
    + apply Z.mod_mod; lia.
Qed.

Theorem vou_join_incl_widen : forall v1 v2,
  wf_vou v1 -> wf_vou v2 ->
  vou_is_included (vou_join v1 v2) (vou_widen v1 v2) = true.
Proof.
  intros v1 v2 H1 H2. unfold vou_join, vou_widen.
  destruct (vou_is_bottom v1) eqn:Hb1; [apply vou_is_included_refl; exact H2 |].
  destruct (vou_is_bottom v2) eqn:Hb2; [apply vou_is_included_refl; exact H1 |].
  destruct v1 as [f1 s1]; destruct v2 as [f2 s2].
  unfold vou_is_included; simpl.
  destruct (vou_is_bottom (mk_vou (mk_v_flags (v_init f1 && v_init f2) (v_esc f1 || v_esc f2))
                                  (v_scalar_join s1 s2))); [reflexivity |].
  simpl.
  assert (Hfl : implb (v_init f1 && v_init f2) (v_init f1 && v_init f2) &&
                implb (v_esc f1 || v_esc f2) (v_esc f1 || v_esc f2) = true)
    by (destruct (v_init f1), (v_init f2), (v_esc f1), (v_esc f2); reflexivity).
  rewrite Hfl; simpl.
  destruct s1 as [| | lo1 hi1 r1 m1 |]; destruct s2 as [| | lo2 hi2 r2 m2 |]; simpl in *;
    try reflexivity.
  - destruct H2 as (Hm2 & Hr2 & _).
    rewrite !andb_true_iff; repeat split;
      first [destruct lo2; simpl; [apply Z.leb_le; lia | reflexivity]
            | destruct hi2; simpl; [apply Z.leb_le; lia | reflexivity]
            | apply Z.eqb_eq; apply Z.mod_same; lia
            | apply Z.eqb_eq; apply Z.mod_small; lia].
  - apply v_int_join_incl_widen; [simpl; repeat split; try lia; apply Z.mod_1_r | exact H2].
  - destruct H1 as (Hm1 & Hr1 & _).
    rewrite !andb_true_iff; repeat split;
      first [destruct lo1; simpl; [apply Z.leb_le; lia | reflexivity]
            | destruct hi1; simpl; [apply Z.leb_le; lia | reflexivity]
            | apply Z.eqb_eq; apply Z.mod_same; lia
            | apply Z.eqb_eq; apply Z.mod_small; lia].
  - (* VInt, VZero: v_scalar_join uses (Some 0, Some 0, 0, 1) first, widen uses (lo1, hi1, r1, m1) first;
       both have g = 1, r = 0, so compare bounds directly! *)
    replace (v_int_join (Some 0) (Some 0) 0 1 lo1 hi1 r1 m1)
       with (v_int_join lo1 hi1 r1 m1 (Some 0) (Some 0) 0 1).
    + apply v_int_join_incl_widen; [exact H1 | simpl; repeat split; try lia; apply Z.mod_1_r].
    + unfold v_int_join.
      replace (Z.gcd (Z.gcd m1 1) (Z.abs (r1 - 0))) with 1 by (rewrite Z.gcd_1_r, Z.gcd_1_l; reflexivity).
      replace (Z.gcd (Z.gcd 1 m1) (Z.abs (0 - r1))) with 1 by (rewrite Z.gcd_1_l, Z.gcd_1_l; reflexivity).
      rewrite !Z.mod_1_r.
      f_equal; [destruct lo1; simpl; [f_equal; lia | reflexivity]
               | destruct hi1; simpl; [f_equal; lia | reflexivity]].
  - apply v_int_join_incl_widen; assumption.
Qed.

Theorem vou_widen_sound_l : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v le w v1 cw -> gamma_v le w (vou_widen v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hgv.
  apply vou_is_included_sound with (v1 := vou_join v1 v2);
    [apply vou_join_wf; assumption | apply vou_widen_wf; assumption | exact Hw
    | apply vou_join_incl_widen; assumption | apply vou_join_sound_l; assumption].
Qed.

Theorem vou_widen_sound_r : forall le w v1 v2 cw,
  wf_vou v1 -> wf_vou v2 -> 0 < w ->
  gamma_v le w v2 cw -> gamma_v le w (vou_widen v1 v2) cw.
Proof.
  intros le w v1 v2 cw H1 H2 Hw Hgv.
  apply vou_is_included_sound with (v1 := vou_join v1 v2);
    [apply vou_join_wf; assumption | apply vou_widen_wf; assumption | exact Hw
    | apply vou_join_incl_widen; assumption | apply vou_join_sound_r; assumption].
Qed.

(** Cardinality and indeterminateness reduction operations. *)

Definition vou_cardinal_zero_or_one (v : v_or_uninit) : bool :=
  match vou_val v with
  | VBot =>
      (* 0 if init=true & esc=false; 1 if init=false & esc=false or init=true & esc=true; 2 if init=false & esc=true *)
      v_init (vou_flags v) || negb (v_esc (vou_flags v))
  | VZero =>
      v_init (vou_flags v) && negb (v_esc (vou_flags v))
  | VInt (Some a) (Some b) _ _ =>
      v_init (vou_flags v) && negb (v_esc (vou_flags v)) && Z.eqb a b
  | _ => false
  end.

Theorem vou_cardinal_zero_or_one_spec : forall v le w cw1 cw2,
  wf_vou v ->
  0 < w ->
  vou_cardinal_zero_or_one v = true ->
  gamma_v le w v cw1 ->
  gamma_v le w v cw2 ->
  cword_eq_on w cw1 cw2.
Proof.
  intros [[init esc] [| | [a|] [b|] r m |]] le w cw1 cw2 Hwf Hw Hcard H1 H2 k Hk;
    simpl in *; try discriminate.
  - (* VBot *)
    specialize (H1 k Hk). specialize (H2 k Hk).
    destruct (cw1 k), (cw2 k); simpl in *; try contradiction; try reflexivity;
      subst; simpl in Hcard; discriminate.
  - (* VZero *)
    apply andb_true_iff in Hcard; destruct Hcard as [Hi He].
    apply negb_true_iff in He. subst.
    specialize (H1 k Hk). specialize (H2 k Hk).
    destruct (cw1 k), (cw2 k); simpl in *; try congruence.
  - (* VInt Some a Some b *)
    destruct init, esc; simpl in Hcard; try discriminate.
    apply Z.eqb_eq in Hcard; subst a.
    destruct H1 as [n1 [Hn1 Hb1]]. destruct H2 as [n2 [Hn2 Hb2]].
    assert (Hn1_eq : n1 = b) by (simpl in Hn1; lia).
    assert (Hn2_eq : n2 = b) by (simpl in Hn2; lia).
    subst. specialize (Hb1 k Hk). specialize (Hb2 k Hk).
    destruct (cw1 k), (cw2 k); simpl in *; try congruence.
Qed.

Definition vou_reduce_by_initializedness (init : bool) (v : v_or_uninit) : v_or_uninit :=
  if init then
    mk_vou (mk_v_flags true (v_esc (vou_flags v))) (vou_val v)
  else
    if v_init (vou_flags v) then vou_bottom
    else vou_uninitialized.

Definition vou_reduce_by_danglingness (esc : bool) (v : v_or_uninit) : v_or_uninit :=
  if esc then
    if v_esc (vou_flags v) then mk_vou (mk_v_flags true true) VBot
    else vou_bottom
  else
    mk_vou (mk_v_flags (v_init (vou_flags v)) false) (vou_val v).

Definition vou_remove_indeterminateness (v : v_or_uninit) : v_or_uninit :=
  mk_vou (mk_v_flags true false) (vou_val v).

Theorem vou_reduce_by_initializedness_wf : forall init v,
  wf_vou v -> wf_vou (vou_reduce_by_initializedness init v).
Proof.
  intros [] [f s] Hwf; simpl; [exact Hwf | destruct (v_init f); exact I].
Qed.

Theorem vou_reduce_by_initializedness_true_sound : forall le w v cw,
  gamma_v le w v cw -> ~ cword_has_uninit w cw ->
  gamma_v le w (vou_reduce_by_initializedness true v) cw.
Proof.
  intros le w [f [| | lo hi r m |]] cw Hgv Hnu; simpl in *.
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exfalso; apply Hnu; exists k; split; assumption | exact Hgv].
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exfalso; apply Hnu; exists k; split; assumption | exact Hgv].
  - destruct Hgv as [n [Hn Hbits]]. exists n; split; [exact Hn |].
    intros k Hk. specialize (Hbits k Hk).
    destruct (cw k) eqn:Hck; [exact Hbits | exfalso; apply Hnu; exists k; split; assumption | exact Hbits].
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exfalso; apply Hnu; exists k; split; assumption | exact Hgv].
Qed.

Theorem vou_reduce_by_initializedness_false_sound : forall le w v cw,
  0 < w ->
  gamma_v le w v cw -> (forall k, 0 <= k < w -> cw k = CB_uninit) ->
  gamma_v le w (vou_reduce_by_initializedness false v) cw.
Proof.
  intros le w [f s] cw Hw Hgv Hall.
  pose proof (gamma_v_implies_bits le w (mk_vou f s) cw 0 Hgv (ltac:(lia))) as H0.
  rewrite Hall in H0 by lia. simpl in H0.
  unfold vou_reduce_by_initializedness; simpl. rewrite H0.
  intros k Hk. rewrite Hall by exact Hk. reflexivity.
Qed.

Theorem vou_reduce_by_danglingness_wf : forall esc v,
  wf_vou v -> wf_vou (vou_reduce_by_danglingness esc v).
Proof.
  intros [] [f s] Hwf; simpl; [destruct (v_esc f); exact I | exact Hwf].
Qed.

Theorem vou_reduce_by_danglingness_false_sound : forall le w v cw,
  gamma_v le w v cw -> ~ cword_has_esc w cw ->
  gamma_v le w (vou_reduce_by_danglingness false v) cw.
Proof.
  intros le w [f [| | lo hi r m |]] cw Hgv Hne; simpl in *.
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exact Hgv | exfalso; apply Hne; exists k; split; assumption].
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exact Hgv | exfalso; apply Hne; exists k; split; assumption].
  - destruct Hgv as [n [Hn Hbits]]. exists n; split; [exact Hn |].
    intros k Hk. specialize (Hbits k Hk).
    destruct (cw k) eqn:Hck; [exact Hbits | exact Hbits | exfalso; apply Hne; exists k; split; assumption].
  - intros k Hk. specialize (Hgv k Hk).
    destruct (cw k) eqn:Hck; [exact Hgv | exact Hgv | exfalso; apply Hne; exists k; split; assumption].
Qed.

Theorem vou_reduce_by_danglingness_true_sound : forall le w v cw,
  0 < w ->
  gamma_v le w v cw -> (forall k, 0 <= k < w -> cw k = CB_esc) ->
  gamma_v le w (vou_reduce_by_danglingness true v) cw.
Proof.
  intros le w [f s] cw Hw Hgv Hall.
  pose proof (gamma_v_implies_bits le w (mk_vou f s) cw 0 Hgv (ltac:(lia))) as H0.
  rewrite Hall in H0 by lia. simpl in H0.
  unfold vou_reduce_by_danglingness; simpl. rewrite H0.
  intros k Hk. rewrite Hall by exact Hk. reflexivity.
Qed.

Theorem vou_remove_indeterminateness_wf : forall v,
  wf_vou v -> wf_vou (vou_remove_indeterminateness v).
Proof.
  intros [f s] Hwf. exact Hwf.
Qed.

Theorem vou_remove_indeterminateness_sound : forall le w v cw,
  gamma_v le w v cw -> cword_all_bits w cw ->
  gamma_v le w (vou_remove_indeterminateness v) cw.
Proof.
  intros le w [f [| | lo hi r m |]] cw Hgv Hall; simpl in *.
  - intros k Hk. destruct (Hall k Hk) as [b Hb].
    specialize (Hgv k Hk). rewrite Hb in *. exact Hgv.
  - intros k Hk. destruct (Hall k Hk) as [b Hb].
    specialize (Hgv k Hk). rewrite Hb in *. exact Hgv.
  - destruct Hgv as [n [Hn Hbits]]. exists n; split; [exact Hn |].
    intros k Hk. destruct (Hall k Hk) as [b Hb].
    specialize (Hbits k Hk). rewrite Hb in *. exact Hbits.
  - intros k Hk. destruct (Hall k Hk) as [b Hb].
    specialize (Hgv k Hk). rewrite Hb in *. exact Hgv.
Qed.
