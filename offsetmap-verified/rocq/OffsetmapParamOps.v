From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset IntIntervalsExt OffsetmapParam.
Import ListNotations.
Open Scope Z_scope.

(** Option B Parametric Merge/Join/Narrow/Widen, Weak Update (fixing Issue #7
    and boundary-straddling isotropic writes), and Dispatch Plans for
    [update_under], [copy_slice], and [paste_slice]. *)

(** ========================================================================= *)
(** 5. Parametric Merge/Join/Narrow/Widen Node Algebra ([f_aux_merge_*])      *)
(** ========================================================================= *)

Inductive merge_mode : Type :=
| MergeGeneric
| MergeJoin
| MergeNarrowReinterpret.

(** Mirrors [offsetmap.ml:1133-1201] [f_aux_merge_{generic,join,narrow}]. *)
Definition om_merge_node_generic {V : Type} (ops : v_ops V) (le : bool)
  (merge_v : Z -> V -> V -> V)
  (abs_min abs_max rem1 modu1 : Z) (v1 : V)
  (rem2 modu2 : Z) (v2 : V) : Z * Z * V :=
  if Z.eqb rem1 rem2 && Z.eqb modu1 modu2 then
    (rem1, modu1, vop_anisotropic_cast ops modu1 (merge_v modu1 v1 v2))
  else
    let size := abs_max - abs_min + 1 in
    let v1_fit := Z.eqb modu1 size && Z.eqb rem1 0 in
    let v2_fit := Z.eqb modu2 size && Z.eqb rem2 0 in
    let '(v1', v2') :=
      if (vop_is_isotropic ops v1 || v1_fit) && (vop_is_isotropic ops v2 || v2_fit) then
        (v1, v2)
      else
        (om_extract_and_stitch ops le false abs_min size abs_min rem1 modu1 v1
           (abs_max - abs_min) (vop_merge_neutral ops),
         om_extract_and_stitch ops le false abs_min size abs_min rem2 modu2 v2
           (abs_max - abs_min) (vop_merge_neutral ops)) in
    (0, size, merge_v size v1' v2').

Definition om_merge_node_decision {V : Type} (ops : v_ops V) (le : bool)
  (mode : merge_mode) (merge_v : Z -> V -> V -> V)
  (abs_min abs_max rem1 modu1 : Z) (v1 : V)
  (rem2 modu2 : Z) (v2 : V) : Z * Z * V :=
  match mode with
  | MergeGeneric =>
      om_merge_node_generic ops le merge_v abs_min abs_max rem1 modu1 v1 rem2 modu2 v2
  | MergeJoin =>
      if vop_is_isotropic ops v2 then
        (rem1, modu1, vop_anisotropic_cast ops modu1 (merge_v modu1 v1 v2))
      else if vop_is_isotropic ops v1 then
        (rem2, modu2, vop_anisotropic_cast ops modu2 (merge_v modu2 v1 v2))
      else
        om_merge_node_generic ops le merge_v abs_min abs_max rem1 modu1 v1 rem2 modu2 v2
  | MergeNarrowReinterpret =>
      let size := abs_max - abs_min + 1 in
      let v1' := om_extract_and_stitch ops le false abs_min size abs_min rem1 modu1 v1
                   (abs_max - abs_min) (vop_merge_neutral ops) in
      let v2' := om_extract_and_stitch ops le false abs_min size abs_min rem2 modu2 v2
                   (abs_max - abs_min) (vop_merge_neutral ops) in
      (0, size, merge_v size v1' v2')
  end.

(** Mirrors [offsetmap.ml:1259-1267] [widen]. *)
Definition om_widen_node_step {V : Type} (ops : v_ops V) (le : bool)
  (v_widen : Z -> V -> V -> V)
  (abs_min abs_max rem1 modu1 : Z) (v1 : V)
  (rem2 modu2 : Z) (v2 : V) : Z * Z * V :=
  let widen_v := fun sz a b =>
    let b' := if vop_is_included ops a b then b else vop_join ops a b in
    v_widen sz a b' in
  om_merge_node_decision ops le MergeJoin widen_v abs_min abs_max rem1 modu1 v1 rem2 modu2 v2.

(** Helper lemma: single-span reinterpretation via [om_extract_and_stitch] is sound. *)
Lemma om_reinterpret_single_span_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le abs_min abs_max rem modu v M,
    wf_param_span sem abs_min abs_max rem modu v ->
    gamma_param_span sem le abs_min abs_max rem modu v M ->
    let size := abs_max - abs_min + 1 in
    let v' := om_extract_and_stitch ops le false abs_min size abs_min rem modu v (abs_max - abs_min) (vop_merge_neutral ops) in
    vs_wf sem v' /\ vs_gamma sem le size v' (mem_read_slice M abs_min).
Proof.
  intros V ops sem Hlaws Hout le abs_min abs_max rem modu v M Hwf Hgs size v'.
  destruct Hwf as (Hlh & Hm & Hr & Hwv).
  assert (Hfold : om_find_slice_fold ops le false abs_min size [(abs_min, abs_max - abs_min, rem, modu, v)] = v').
  { reflexivity. }
  rewrite <- Hfold.
  destruct (om_find_slice_fold_sound V ops sem Hlaws false le abs_min size
              [(abs_min, abs_max - abs_min, rem, modu, v)] M (ltac:(unfold size; lia))) as [Hwf' Hout'].
  - simpl. replace (abs_min + (abs_max - abs_min)) with abs_max by lia.
    split; [exact (conj Hlh (conj Hm (conj Hr Hwv))) | split; [exact Hgs | exact I]].
  - simpl. repeat split; unfold size; lia.
  - split; [exact Hwf' | apply Hout; exact Hout'].
Qed.

Lemma gamma_param_span_single_word : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le abs_min abs_max v M,
    abs_min <= abs_max ->
    vs_gamma sem le (abs_max - abs_min + 1) v (mem_read_slice M abs_min) ->
    gamma_param_span sem le abs_min abs_max 0 (abs_max - abs_min + 1) v M.
Proof.
  intros V ops sem Hlaws le abs_min abs_max v M Hlh Hg w0 Hw0 Hge Hle.
  set (sz := abs_max - abs_min + 1) in *.
  assert (Hw0_eq : w0 = abs_min).
  { rewrite Z.add_0_r in Hw0.
    assert (Hdiff : (w0 - abs_min) mod sz = 0).
    { rewrite Zminus_mod, Hw0. replace (abs_min mod sz - abs_min mod sz) with 0 by lia. apply Z.mod_0_l; lia. }
    pose proof (Z.div_mod (w0 - abs_min) sz (ltac:(lia))) as Hdm.
    assert (Hq : (w0 - abs_min) / sz = 0) by nia.
    nia. }
  subst w0.
  exists (mem_read_slice M abs_min). split; [exact Hg |].
  intros p Hp. unfold mem_read_slice. f_equal; lia.
Qed.

Lemma gamma_param_span_full_fit_word : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le abs_min abs_max v M,
    abs_min <= abs_max ->
    gamma_param_span sem le abs_min abs_max 0 (abs_max - abs_min + 1) v M ->
    vs_gamma sem le (abs_max - abs_min + 1) v (mem_read_slice M abs_min).
Proof.
  intros V ops sem Hlaws le abs_min abs_max v M Hlh Hgs.
  set (sz := abs_max - abs_min + 1) in *.
  destruct (Hgs abs_min (ltac:(rewrite Z.add_0_r; reflexivity)) (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
  eapply (vsl_gamma_eq_on ops sem Hlaws); [| exact Hcw].
  intros k Hk. unfold mem_read_slice. symmetry.
  rewrite Heq by lia. f_equal; lia.
Qed.

Lemma gamma_param_span_iso_any_word : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le abs_min abs_max rem modu v M,
    wf_param_span sem abs_min abs_max rem modu v ->
    vop_is_isotropic ops v = true ->
    gamma_param_span sem le abs_min abs_max rem modu v M ->
    vs_gamma sem le (abs_max - abs_min + 1) v (mem_read_slice M abs_min).
Proof.
  intros V ops sem Hlaws le abs_min abs_max rem modu v M Hwf Hiso Hgs.
  apply (vsl_isotropic ops sem Hlaws v Hiso).
  intros k Hk. unfold mem_read_slice.
  eapply gamma_param_span_bit; [exact Hlaws | exact Hwf | exact Hgs | lia].
Qed.

(** Generic upper-bound soundness for join-like [merge_v] (covers BOTH [join] and [widen]!). *)

Theorem om_merge_node_upper_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le (merge_v : Z -> V -> V -> V),
    (forall sz a b, vs_wf sem a -> vs_wf sem b -> vs_wf sem (merge_v sz a b)) ->
    (forall sz a b cw, vs_wf sem a -> vs_wf sem b -> 0 < sz ->
       vs_gamma sem le sz a cw -> vs_gamma sem le sz (merge_v sz a b) cw) ->
    (forall sz a b cw, vs_wf sem a -> vs_wf sem b -> 0 < sz ->
       vs_gamma sem le sz b cw -> vs_gamma sem le sz (merge_v sz a b) cw) ->
    forall abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M,
      wf_param_span sem abs_min abs_max rem1 modu1 v1 ->
      wf_param_span sem abs_min abs_max rem2 modu2 v2 ->
      om_merge_node_decision ops le MergeJoin merge_v abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
      wf_param_span sem abs_min abs_max r_out m_out v_out /\
      ((gamma_param_span sem le abs_min abs_max rem1 modu1 v1 M \/
        gamma_param_span sem le abs_min abs_max rem2 modu2 v2 M) ->
       gamma_param_span sem le abs_min abs_max r_out m_out v_out M).
Proof.
  intros V ops sem Hlaws Hout le merge_v Hmwf Hml Hmr
    abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M Hw1 Hw2 Heq.
  destruct Hw1 as (Hlh & Hm1 & Hr1 & Hwv1).
  destruct Hw2 as (_ & Hm2 & Hr2 & Hwv2).
  unfold om_merge_node_decision in Heq.
  destruct (vop_is_isotropic ops v2) eqn:Hi2.
  - inversion Heq; subst; clear Heq.
    split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); apply Hmwf; assumption |].
    intros [Hg1 | Hg2] w0 Hw0 Hge Hle.
    + destruct (Hg1 w0 Hw0 Hge Hle) as [cw [Hcw Heq]].
      exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply Hml; assumption | exact Heq].
    + assert (Hbits2 : forall p, abs_min <= p <= abs_max -> vs_gamma_bit sem v2 (M p))
        by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le abs_min abs_max rem2 modu2 v2 M p (conj Hlh (conj Hm2 (conj Hr2 Hwv2))) Hg2 Hp)).
      set (p0 := Z.max abs_min w0).
      exists (fun k => if (abs_min <=? w0 + k) && (w0 + k <=? abs_max) then M (w0 + k) else M p0).
      split.
      * apply (vsl_aniso_sound ops sem Hlaws); apply Hmr; try assumption.
        apply (vsl_isotropic ops sem Hlaws v2 Hi2).
        intros k Hk. destruct ((abs_min <=? w0 + k) && (w0 + k <=? abs_max)) eqn:Hin.
        -- apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
           apply Hbits2; lia.
        -- apply Hbits2; unfold p0; lia.
      * intros p Hp. replace (w0 + (p - w0)) with p by lia.
        replace ((abs_min <=? p) && (p <=? abs_max)) with true
          by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
        reflexivity.
  - destruct (vop_is_isotropic ops v1) eqn:Hi1.
    + inversion Heq; subst; clear Heq.
      split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); apply Hmwf; assumption |].
      intros [Hg1 | Hg2] w0 Hw0 Hge Hle.
      * assert (Hbits1 : forall p, abs_min <= p <= abs_max -> vs_gamma_bit sem v1 (M p))
          by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le abs_min abs_max rem1 modu1 v1 M p (conj Hlh (conj Hm1 (conj Hr1 Hwv1))) Hg1 Hp)).
        set (p0 := Z.max abs_min w0).
        exists (fun k => if (abs_min <=? w0 + k) && (w0 + k <=? abs_max) then M (w0 + k) else M p0).
        split.
        -- apply (vsl_aniso_sound ops sem Hlaws); apply Hml; try assumption.
           apply (vsl_isotropic ops sem Hlaws v1 Hi1).
           intros k Hk. destruct ((abs_min <=? w0 + k) && (w0 + k <=? abs_max)) eqn:Hin.
           ++ apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
              apply Hbits1; lia.
           ++ apply Hbits1; unfold p0; lia.
        -- intros p Hp. replace (w0 + (p - w0)) with p by lia.
           replace ((abs_min <=? p) && (p <=? abs_max)) with true
             by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
           reflexivity.
      * destruct (Hg2 w0 Hw0 Hge Hle) as [cw [Hcw Heq]].
        exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply Hmr; assumption | exact Heq].
    + unfold om_merge_node_generic in Heq.
      destruct ((rem1 =? rem2) && (modu1 =? modu2)) eqn:Esame.
      * apply andb_true_iff in Esame; destruct Esame as [Er Em]; apply Z.eqb_eq in Er; apply Z.eqb_eq in Em; subst.
        inversion Heq; subst; clear Heq.
        split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); apply Hmwf; assumption |].
        intros [Hg1 | Hg2] w0 Hw0 Hge Hle.
        -- destruct (Hg1 w0 Hw0 Hge Hle) as [cw [Hcw Heq]].
           exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply Hml; assumption | exact Heq].
        -- destruct (Hg2 w0 Hw0 Hge Hle) as [cw [Hcw Heq]].
           exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply Hmr; assumption | exact Heq].
      * set (sz := abs_max - abs_min + 1) in *.
        rewrite Hi1, Hi2 in Heq; simpl in Heq.
        destruct ((modu1 =? sz) && (rem1 =? 0) && ((modu2 =? sz) && (rem2 =? 0))) eqn:Efit.
        -- apply andb_true_iff in Efit; destruct Efit as [Ef1 Ef2].
           apply andb_true_iff in Ef1; destruct Ef1 as [Em1 Er1]; apply Z.eqb_eq in Em1; apply Z.eqb_eq in Er1.
           apply andb_true_iff in Ef2; destruct Ef2 as [Em2 Er2]; apply Z.eqb_eq in Em2; apply Z.eqb_eq in Er2.
           subst. inversion Heq; subst; clear Heq.
           split; [repeat split; try lia; apply Hmwf; assumption |].
           intros [Hg1 | Hg2].
           ++ apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
              apply Hml; [exact Hwv1 | exact Hwv2 | lia |].
              apply (gamma_param_span_full_fit_word V ops sem Hlaws); [exact Hlh | exact Hg1].
           ++ apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
              apply Hmr; [exact Hwv1 | exact Hwv2 | lia |].
              apply (gamma_param_span_full_fit_word V ops sem Hlaws); [exact Hlh | exact Hg2].
        -- inversion Heq; subst; clear Heq.
           assert (Hwf_r1 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem1 modu1 v1 (abs_max - abs_min) (vop_merge_neutral ops)))
             by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv1 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
           assert (Hwf_r2 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem2 modu2 v2 (abs_max - abs_min) (vop_merge_neutral ops)))
             by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv2 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
           split; [repeat split; try (unfold sz; lia); apply Hmwf; assumption |].
           intros [Hg1 | Hg2].
           ++ destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem1 modu1 v1 M
                          (conj Hlh (conj Hm1 (conj Hr1 Hwv1))) Hg1) as [_ Hgr1].
              apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
              apply Hml; [exact Hwf_r1 | exact Hwf_r2 | unfold sz; lia | exact Hgr1].
           ++ destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem2 modu2 v2 M
                          (conj Hlh (conj Hm2 (conj Hr2 Hwv2))) Hg2) as [_ Hgr2].
              apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
              apply Hmr; [exact Hwf_r1 | exact Hwf_r2 | unfold sz; lia | exact Hgr2].
Qed.

Theorem om_merge_node_join_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M,
    wf_param_span sem abs_min abs_max rem1 modu1 v1 ->
    wf_param_span sem abs_min abs_max rem2 modu2 v2 ->
    om_merge_node_decision ops le MergeJoin (fun _ a b => vop_join ops a b)
      abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
    wf_param_span sem abs_min abs_max r_out m_out v_out /\
    ((gamma_param_span sem le abs_min abs_max rem1 modu1 v1 M \/
      gamma_param_span sem le abs_min abs_max rem2 modu2 v2 M) ->
     gamma_param_span sem le abs_min abs_max r_out m_out v_out M).
Proof.
  intros V ops sem Hlaws Hout le.
  apply (om_merge_node_upper_sound V ops sem Hlaws Hout le (fun _ a b => vop_join ops a b)).
  - intros _ a b Ha Hb. apply (vsl_join_wf ops sem Hlaws); assumption.
  - intros sz a b cw Ha Hb Hsz Hg. apply (vsl_join_sound_l ops sem Hlaws); assumption.
  - intros sz a b cw Ha Hb Hsz Hg. apply (vsl_join_sound_r ops sem Hlaws); assumption.
Qed.

Theorem om_widen_node_step_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le (v_widen : Z -> V -> V -> V),
    (forall sz a b, vs_wf sem a -> vs_wf sem b -> vs_wf sem (v_widen sz a b)) ->
    (forall sz a b cw, vs_wf sem a -> vs_wf sem b -> 0 < sz ->
       vop_is_included ops a b = true ->
       (vs_gamma sem le sz a cw \/ vs_gamma sem le sz b cw) ->
       vs_gamma sem le sz (v_widen sz a b) cw) ->
    (forall a b, vs_wf sem a -> vs_wf sem b -> vop_is_included ops a (vop_join ops a b) = true) ->
    forall abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M,
      wf_param_span sem abs_min abs_max rem1 modu1 v1 ->
      wf_param_span sem abs_min abs_max rem2 modu2 v2 ->
      om_widen_node_step ops le v_widen abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
      wf_param_span sem abs_min abs_max r_out m_out v_out /\
      ((gamma_param_span sem le abs_min abs_max rem1 modu1 v1 M \/
        gamma_param_span sem le abs_min abs_max rem2 modu2 v2 M) ->
       gamma_param_span sem le abs_min abs_max r_out m_out v_out M).
Proof.
  intros V ops sem Hlaws Hout le v_widen Hwwf Hwsound Hjincl.
  unfold om_widen_node_step.
  apply (om_merge_node_upper_sound V ops sem Hlaws Hout le).
  - intros sz a b Ha Hb. apply Hwwf; [exact Ha |].
    destruct (vop_is_included ops a b); [exact Hb | apply (vsl_join_wf ops sem Hlaws); assumption].
  - intros sz a b cw Ha Hb Hsz Hg.
    destruct (vop_is_included ops a b) eqn:Hinc.
    + apply Hwsound; [exact Ha | exact Hb | exact Hsz | exact Hinc | left; exact Hg].
    + apply Hwsound; [exact Ha | apply (vsl_join_wf ops sem Hlaws); assumption | exact Hsz
                     | apply Hjincl; assumption | left; exact Hg].
  - intros sz a b cw Ha Hb Hsz Hg.
    destruct (vop_is_included ops a b) eqn:Hinc.
    + apply Hwsound; [exact Ha | exact Hb | exact Hsz | exact Hinc | right; exact Hg].
    + apply Hwsound; [exact Ha | apply (vsl_join_wf ops sem Hlaws); assumption | exact Hsz
                     | apply Hjincl; assumption | right; apply (vsl_join_sound_r ops sem Hlaws); assumption].
Qed.

(** Lower-bound soundness for narrow-like [merge_v] on [MergeGeneric] and [MergeNarrowReinterpret]. *)

(** Note on [MergeGeneric] vs [MergeNarrowReinterpret]:
    When [rem1 = rem2 /\ modu1 = modu2] and a period is partially truncated outside
    [[abs_min .. abs_max]], [MergeGeneric] narrows the un-truncated values directly
    (matching Frama-C [narrow], which assumes full-word alignment or isotropic values),
    whereas [MergeNarrowReinterpret] ALWAYS reinterprets to the exact span
    [[abs_min .. abs_max]] first and is therefore unconditionally sound even on
    arbitrarily truncated spans! *)

Theorem om_merge_node_narrow_reinterpret_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le (v_narrow : Z -> V -> V -> V),
    (forall sz a b, vs_wf sem a -> vs_wf sem b -> vs_wf sem (v_narrow sz a b)) ->
    (forall sz a b cw, vs_wf sem a -> vs_wf sem b -> 0 < sz ->
       vs_gamma sem le sz a cw -> vs_gamma sem le sz b cw ->
       vs_gamma sem le sz (v_narrow sz a b) cw) ->
    forall abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M,
      wf_param_span sem abs_min abs_max rem1 modu1 v1 ->
      wf_param_span sem abs_min abs_max rem2 modu2 v2 ->
      om_merge_node_decision ops le MergeNarrowReinterpret v_narrow abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
      wf_param_span sem abs_min abs_max r_out m_out v_out /\
      (gamma_param_span sem le abs_min abs_max rem1 modu1 v1 M ->
       gamma_param_span sem le abs_min abs_max rem2 modu2 v2 M ->
       gamma_param_span sem le abs_min abs_max r_out m_out v_out M).
Proof.
  intros V ops sem Hlaws Hout le v_narrow Hnwf Hnsound
    abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M Hw1 Hw2 Heq.
  destruct Hw1 as (Hlh & Hm1 & Hr1 & Hwv1).
  destruct Hw2 as (_ & Hm2 & Hr2 & Hwv2).
  unfold om_merge_node_decision in Heq.
  set (sz := abs_max - abs_min + 1) in *.
  inversion Heq; subst; clear Heq.
  assert (Hwf_r1 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem1 modu1 v1 (abs_max - abs_min) (vop_merge_neutral ops)))
    by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv1 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
  assert (Hwf_r2 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem2 modu2 v2 (abs_max - abs_min) (vop_merge_neutral ops)))
    by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv2 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
  split; [repeat split; try (unfold sz; lia); apply Hnwf; assumption |].
  intros Hg1 Hg2.
  destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem1 modu1 v1 M
              (conj Hlh (conj Hm1 (conj Hr1 Hwv1))) Hg1) as [_ Hgr1].
  destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem2 modu2 v2 M
              (conj Hlh (conj Hm2 (conj Hr2 Hwv2))) Hg2) as [_ Hgr2].
  apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
  apply Hnsound; [exact Hwf_r1 | exact Hwf_r2 | unfold sz; lia | exact Hgr1 | exact Hgr2].
Qed.


Theorem om_merge_node_narrow_generic_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  (forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw) ->
  forall le (v_narrow : Z -> V -> V -> V),
    (forall sz a b, vs_wf sem a -> vs_wf sem b -> vs_wf sem (v_narrow sz a b)) ->
    (forall sz a b cw, vs_wf sem a -> vs_wf sem b -> 0 < sz ->
       vs_gamma sem le sz a cw -> vs_gamma sem le sz b cw ->
       vs_gamma sem le sz (v_narrow sz a b) cw) ->
    forall abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M,
      wf_param_span sem abs_min abs_max rem1 modu1 v1 ->
      wf_param_span sem abs_min abs_max rem2 modu2 v2 ->
      ((rem1 = rem2 /\ modu1 = modu2) ->
         (rem1 = 0 /\ (abs_max - abs_min + 1) mod modu1 = 0) \/
         (vop_is_isotropic ops v1 = true /\ vop_is_isotropic ops v2 = true)) ->
      om_merge_node_decision ops le MergeGeneric v_narrow abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
      wf_param_span sem abs_min abs_max r_out m_out v_out /\
      (gamma_param_span sem le abs_min abs_max rem1 modu1 v1 M ->
       gamma_param_span sem le abs_min abs_max rem2 modu2 v2 M ->
       gamma_param_span sem le abs_min abs_max r_out m_out v_out M).
Proof.
  intros V ops sem Hlaws Hout le v_narrow Hnwf Hnsound
    abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out M Hw1 Hw2 Haligned Heq.
  destruct Hw1 as (Hlh & Hm1 & Hr1 & Hwv1).
  destruct Hw2 as (_ & Hm2 & Hr2 & Hwv2).
  unfold om_merge_node_decision, om_merge_node_generic in Heq.
  destruct ((rem1 =? rem2) && (modu1 =? modu2)) eqn:Esame.
  - apply andb_true_iff in Esame; destruct Esame as [Er Em]; apply Z.eqb_eq in Er; apply Z.eqb_eq in Em; subst rem1 modu1.
    inversion Heq; subst r_out m_out v_out; clear Heq.
    split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); apply Hnwf; assumption |].
    intros Hg1 Hg2 w0 Hw0 Hge Hle.
    destruct (Haligned (conj eq_refl eq_refl)) as [[Hr0 Hfull] | [Hi1 Hi2]].
    + subst rem2. rewrite Z.add_0_r in Hw0.
      assert (Hwa : (w0 - abs_min) mod modu2 = 0).
      { rewrite Zminus_mod, Hw0. replace (abs_min mod modu2 - abs_min mod modu2) with 0 by lia. apply Z.mod_0_l; lia. }
      assert (Hlo_w0 : abs_min <= w0).
      { pose proof (Z.div_mod (w0 - abs_min) modu2 (ltac:(lia))).
        assert (0 <= (w0 - abs_min) / modu2) by nia. nia. }
      assert (Hhi_w0 : w0 + modu2 - 1 <= abs_max).
      { assert (Hdiv2 : (abs_max + 1 - w0) mod modu2 = 0).
        { replace (abs_max + 1 - w0) with ((abs_max - abs_min + 1) - (w0 - abs_min)) by lia.
          rewrite Zminus_mod, Hfull, Hwa. simpl. apply Z.mod_0_l; lia. }
        pose proof (Z.div_mod (abs_max + 1 - w0) modu2 (ltac:(lia))).
        assert (1 <= (abs_max + 1 - w0) / modu2) by nia. nia. }
      destruct (Hg1 w0 (ltac:(rewrite Z.add_0_r; exact Hw0)) Hge Hle) as [cw1 [Hcw1 Heq1]].
      destruct (Hg2 w0 (ltac:(rewrite Z.add_0_r; exact Hw0)) Hge Hle) as [cw2 [Hcw2 Heq2]].
      assert (Heqcw : cword_eq_on modu2 cw1 cw2).
      { intros k Hk.
        pose proof (Heq1 (w0 + k) (ltac:(lia))) as E1.
        pose proof (Heq2 (w0 + k) (ltac:(lia))) as E2.
        replace (w0 + k - w0) with k in E1, E2 by lia. congruence. }
      exists cw1. split; [| exact Heq1].
      apply (vsl_aniso_sound ops sem Hlaws).
      apply Hnsound; [exact Hwv1 | exact Hwv2 | exact Hm2 | exact Hcw1 |].
      eapply (vsl_gamma_eq_on ops sem Hlaws); [apply cword_eq_on_sym; exact Heqcw | exact Hcw2].
    + assert (Hbits1 : forall p, abs_min <= p <= abs_max -> vs_gamma_bit sem v1 (M p))
        by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le abs_min abs_max rem2 modu2 v1 M p (conj Hlh (conj Hm2 (conj Hr2 Hwv1))) Hg1 Hp)).
      assert (Hbits2 : forall p, abs_min <= p <= abs_max -> vs_gamma_bit sem v2 (M p))
        by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le abs_min abs_max rem2 modu2 v2 M p (conj Hlh (conj Hm2 (conj Hr2 Hwv2))) Hg2 Hp)).
      set (p0 := Z.max abs_min w0).
      set (cw := fun k => if (abs_min <=? w0 + k) && (w0 + k <=? abs_max) then M (w0 + k) else M p0).
      exists cw. split.
      * apply (vsl_aniso_sound ops sem Hlaws).
        apply Hnsound; [exact Hwv1 | exact Hwv2 | exact Hm2 | |].
        -- apply (vsl_isotropic ops sem Hlaws v1 Hi1).
           intros k Hk. unfold cw.
           destruct ((abs_min <=? w0 + k) && (w0 + k <=? abs_max)) eqn:Hin.
           ++ apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
              apply Hbits1; lia.
           ++ apply Hbits1; unfold p0; lia.
        -- apply (vsl_isotropic ops sem Hlaws v2 Hi2).
           intros k Hk. unfold cw.
           destruct ((abs_min <=? w0 + k) && (w0 + k <=? abs_max)) eqn:Hin.
           ++ apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
              apply Hbits2; lia.
           ++ apply Hbits2; unfold p0; lia.
      * intros p Hp. unfold cw. replace (w0 + (p - w0)) with p by lia.
        replace ((abs_min <=? p) && (p <=? abs_max)) with true
          by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
        reflexivity.
  - set (sz := abs_max - abs_min + 1) in *.
    destruct ((vop_is_isotropic ops v1 || (modu1 =? sz) && (rem1 =? 0)) &&
              (vop_is_isotropic ops v2 || (modu2 =? sz) && (rem2 =? 0))) eqn:Efit.
    + apply andb_true_iff in Efit; destruct Efit as [Ef1 Ef2].
      inversion Heq; subst; clear Heq.
      split; [repeat split; try (unfold sz; lia); apply Hnwf; assumption |].
      intros Hg1 Hg2.
      assert (Hmw1 : vs_gamma sem le sz v1 (mem_read_slice M abs_min)).
      { apply orb_true_iff in Ef1; destruct Ef1 as [Hi1 | Hfit1].
        - apply (gamma_param_span_iso_any_word V ops sem Hlaws le abs_min abs_max rem1 modu1 v1 M);
            [repeat split; try lia; assumption | exact Hi1 | exact Hg1].
        - apply andb_true_iff in Hfit1; destruct Hfit1 as [Em1 Er1]; apply Z.eqb_eq in Em1; apply Z.eqb_eq in Er1; subst.
          apply (gamma_param_span_full_fit_word V ops sem Hlaws); [exact Hlh | exact Hg1]. }
      assert (Hmw2 : vs_gamma sem le sz v2 (mem_read_slice M abs_min)).
      { apply orb_true_iff in Ef2; destruct Ef2 as [Hi2 | Hfit2].
        - apply (gamma_param_span_iso_any_word V ops sem Hlaws le abs_min abs_max rem2 modu2 v2 M);
            [repeat split; try lia; assumption | exact Hi2 | exact Hg2].
        - apply andb_true_iff in Hfit2; destruct Hfit2 as [Em2 Er2]; apply Z.eqb_eq in Em2; apply Z.eqb_eq in Er2; subst.
          apply (gamma_param_span_full_fit_word V ops sem Hlaws); [exact Hlh | exact Hg2]. }
      apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
      apply Hnsound; [exact Hwv1 | exact Hwv2 | unfold sz; lia | exact Hmw1 | exact Hmw2].
    + inversion Heq; subst; clear Heq.
      assert (Hwf_r1 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem1 modu1 v1 (abs_max - abs_min) (vop_merge_neutral ops)))
        by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv1 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
      assert (Hwf_r2 : vs_wf sem (om_extract_and_stitch ops le false abs_min sz abs_min rem2 modu2 v2 (abs_max - abs_min) (vop_merge_neutral ops)))
        by (apply (om_extract_and_stitch_wf V ops sem Hlaws); [exact Hwv2 | apply (vsl_neutral_wf ops sem Hlaws) | unfold sz; lia]).
      split; [repeat split; try (unfold sz; lia); apply Hnwf; assumption |].
      intros Hg1 Hg2.
      destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem1 modu1 v1 M
                  (conj Hlh (conj Hm1 (conj Hr1 Hwv1))) Hg1) as [_ Hgr1].
      destruct (om_reinterpret_single_span_sound V ops sem Hlaws Hout le abs_min abs_max rem2 modu2 v2 M
                  (conj Hlh (conj Hm2 (conj Hr2 Hwv2))) Hg2) as [_ Hgr2].
      apply (gamma_param_span_single_word V ops sem Hlaws); [exact Hlh |].
      apply Hnsound; [exact Hwf_r1 | exact Hwf_r2 | unfold sz; lia | exact Hgr1 | exact Hgr2].
Qed.

(** ========================================================================= *)
(** 6. Parametric Weak Update Node Step (Fixes Issue #7 & Boundary Straddle)  *)
(** ========================================================================= *)

(** Verified replacement for [offsetmap.ml:1657-1696] inside [update_itv_with_rem].
    Fixes BOTH:
    1. Issue #7 off-by-one: [new_node_size = write_max - new_offset + 1].
    2. Boundary-straddling isotropic write shortcut: instead of the unsound
       [v_is_isotropic && (once || size > new_node_size)], requires that
       either [once = true], or the write span fits in a single [size]-bit
       write ([abs_max - offset + 1 <= size]), or the subspan lies wholly
       within one [size]-aligned block ([(new_offset - offset) / size = (write_max - offset) / size]
       with [rem = 0]) so no write can partially overwrite the node. *)
Definition om_weak_update_node_step {V : Type} (ops : v_ops V)
  (once : bool) (offset abs_max rem size : Z) (v : V)
  (node_off node_max r_node m_node : Z) (v_node : V) : Z * Z * Z * Z * V :=
  let '(new_offset, write_max, _new_node_size) :=
    om_subspan_params offset abs_max node_off node_max in
  let rem' := om_realign offset new_offset rem size in
  let r_node' := om_realign node_off new_offset r_node m_node in
  let joined_value := vop_join ops v_node v in
  let same_block :=
    (0 <? size) &&
    ((abs_max - offset + 1 <=? size) ||
     (Z.eqb (rem mod size) 0 &&
      Z.eqb ((new_offset - offset) / size) ((write_max - offset) / size))) in
  let '(new_r, new_m, new_v) :=
    if (0 <? size) && Z.eqb rem' r_node' && Z.eqb m_node size then
      (rem', size, joined_value)
    else if (0 <? size) && vop_is_isotropic ops v_node then
      (rem', size, vop_anisotropic_cast ops size joined_value)
    else if vop_is_isotropic ops v && (once || same_block) then
      (r_node', m_node, vop_anisotropic_cast ops m_node joined_value)
    else
      (0, 1, vop_topify ops joined_value) in
  (new_offset, write_max, new_r, new_m, new_v).

Theorem om_weak_update_node_step_preserves_old : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le (once : bool) offset abs_max rem size v node_off node_max r_node m_node v_node
    no wm new_r new_m new_v M,
    0 < size -> offset <= abs_max ->
    offset <= node_off + node_max -> node_off <= abs_max ->
    wf_param_span sem node_off (node_off + node_max) r_node m_node v_node ->
    vs_wf sem v ->
    om_weak_update_node_step ops once offset abs_max rem size v node_off node_max r_node m_node v_node =
      (no, wm, new_r, new_m, new_v) ->
    wf_param_span sem no wm new_r new_m new_v /\
    (gamma_param_span sem le node_off (node_off + node_max) r_node m_node v_node M ->
     gamma_param_span sem le no wm new_r new_m new_v M).
Proof.
  intros V ops sem Hlaws le once offset abs_max rem size v node_off node_max r_node m_node v_node
    no wm new_r new_m new_v M Hsz Hoab Hov1 Hov2 Hwn Hwv Heq.
  destruct Hwn as (Hlh & Hm & Hr & Hwvn).
  unfold om_weak_update_node_step, om_subspan_params in Heq.
  set (no0 := Z.max offset node_off) in *.
  set (wm0 := Z.min abs_max (node_off + node_max)) in *.
  assert (Hnowm : no0 <= wm0) by (unfold no0, wm0; lia).
  replace (0 <? size) with true in Heq by (symmetry; apply Z.ltb_lt; exact Hsz).
  simpl in Heq.
  set (rem' := om_realign offset no0 rem size) in *.
  set (r_node' := om_realign node_off no0 r_node m_node) in *.
  assert (Hrem'_rng : 0 <= rem' < size) by (apply om_realign_bound; exact Hsz).
  assert (Hrnode'_rng : 0 <= r_node' < m_node) by (apply om_realign_bound; exact Hm).
  assert (Hwj : vs_wf sem (vop_join ops v_node v)) by (apply (vsl_join_wf ops sem Hlaws); assumption).
  destruct ((rem' =? r_node') && (m_node =? size)) eqn:E1.
  - apply andb_true_iff in E1; destruct E1 as [Er Em]; apply Z.eqb_eq in Er; apply Z.eqb_eq in Em; subst m_node.
    inversion Heq; subst no wm new_r new_m new_v; clear Heq.
    split; [repeat split; try lia; assumption |].
    intros Hgn w0 Hw0 Hge Hle.
    rewrite Er in Hw0. unfold r_node' in Hw0. rewrite om_realign_abs_invariant in Hw0 by exact Hm.
    destruct (Hgn w0 Hw0 (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
    exists cw. split; [apply (vsl_join_sound_l ops sem Hlaws); assumption |].
    intros p Hp. apply Heq; unfold no0, wm0 in *; lia.
  - destruct (vop_is_isotropic ops v_node) eqn:Eiso_n.
    + inversion Heq; subst no wm new_r new_m new_v; clear Heq.
      split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); exact Hwj |].
      intros Hgn w0 Hw0 Hge Hle.
      assert (Hbits : forall p, node_off <= p <= node_off + node_max -> vs_gamma_bit sem v_node (M p))
        by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le node_off (node_off + node_max) r_node m_node v_node M p (conj Hlh (conj Hm (conj Hr Hwvn))) Hgn Hp)).
      set (p0 := Z.max no0 w0).
      exists (fun k => if (no0 <=? w0 + k) && (w0 + k <=? wm0) then M (w0 + k) else M p0).
      split.
      * apply (vsl_aniso_sound ops sem Hlaws).
        apply (vsl_join_sound_l ops sem Hlaws); try assumption.
        apply (vsl_isotropic ops sem Hlaws v_node Eiso_n).
        intros k Hk. destruct ((no0 <=? w0 + k) && (w0 + k <=? wm0)) eqn:Hin.
        -- apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
           apply Hbits; unfold no0, wm0 in *; lia.
        -- apply Hbits; unfold p0, no0, wm0 in *; lia.
      * intros p Hp. replace (w0 + (p - w0)) with p by lia.
        replace ((no0 <=? p) && (p <=? wm0)) with true
          by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
        reflexivity.
    + destruct (vop_is_isotropic ops v &&
                (once || ((abs_max - offset + 1 <=? size) ||
                          ((rem mod size =? 0) && ((no0 - offset) / size =? (wm0 - offset) / size))))) eqn:Eiso_v.
      * inversion Heq; subst; clear Heq.
        split; [repeat split; try lia; try assumption; apply (vsl_aniso_wf ops sem Hlaws); exact Hwj |].
        intros Hgn w0 Hw0 Hge Hle.
        unfold r_node' in Hw0. rewrite om_realign_abs_invariant in Hw0 by exact Hm.
        destruct (Hgn w0 Hw0 (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
        exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply (vsl_join_sound_l ops sem Hlaws); assumption |].
        intros p Hp. apply Heq; unfold no0, wm0 in *; lia.
      * inversion Heq; subst; clear Heq.
        split; [repeat split; try lia; apply (vsl_topify_wf ops sem Hlaws); exact Hwj |].
        intros Hgn.
        apply (proj2 (gamma_param_span_iso_iff V ops sem Hlaws le no0 wm0 0 1 (vop_topify ops (vop_join ops v_node v)) M
                        (conj Hnowm (conj (ltac:(lia) : 0 < 1) (conj (ltac:(lia) : 0 <= 0 < 1) (vsl_topify_wf ops sem Hlaws _ Hwj))))
                        (vsl_topify_iso ops sem Hlaws _))).
        intros p Hp.
        set (ar := (node_off + r_node) mod m_node).
        assert (Har : 0 <= ar < m_node) by (apply Z.mod_pos_bound; exact Hm).
        set (w0 := round_down_mod p ar m_node).
        assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
        assert (Hw0_gt : p - m_node < w0) by (apply round_down_mod_gt; exact Hm).
        assert (Hw0_mod : w0 mod m_node = ar) by (apply round_down_mod_mod; assumption).
        destruct (Hgn w0 Hw0_mod (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
        rewrite Heq by (unfold no0, wm0 in *; lia).
        eapply (vsl_gamma_implies_bits ops sem Hlaws);
          [apply (vsl_topify_sound ops sem Hlaws); apply (vsl_join_sound_l ops sem Hlaws); eassumption | lia].
Qed.


(** Note: in [offsetmap.ml:1710], [update_itv = update_itv_with_rem ~rem:Rel.zero ~once:false],
    so every multi-offset write ([once = false]) has [w_off mod size = (offset + rem) mod size]
    whenever the write is non-topified (and when [Tr_offset.Overlap] topifies, [size = 1], so
    [w_off mod 1 = 0 = (offset + rem) mod 1] trivially holds!). *)

Theorem om_weak_update_node_step_covers_write : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le (once : bool) offset abs_max rem size v node_off node_max r_node m_node v_node
    no wm new_r new_m new_v M w_off cw_w,
    0 < size -> offset <= abs_max ->
    offset <= node_off + node_max -> node_off <= abs_max ->
    wf_param_span sem node_off (node_off + node_max) r_node m_node v_node ->
    vs_wf sem v ->
    gamma_param_span sem le node_off (node_off + node_max) r_node m_node v_node M ->
    vs_gamma sem le size v cw_w ->
    w_off mod size = (offset + rem) mod size ->
    (if once then w_off <= offset /\ abs_max <= w_off + size - 1
     else offset <= w_off /\ w_off + size - 1 <= abs_max) ->
    om_weak_update_node_step ops once offset abs_max rem size v node_off node_max r_node m_node v_node =
      (no, wm, new_r, new_m, new_v) ->
    gamma_param_span sem le no wm new_r new_m new_v (mem_write_slice M w_off size cw_w).
Proof.
  intros V ops sem Hlaws le once offset abs_max rem size v node_off node_max r_node m_node v_node
    no wm new_r new_m new_v M w_off cw_w Hsz Hoab Hov1 Hov2 Hwn Hwv Hgn Hcw_w Hwmod Hwrite Heq.
  destruct Hwn as (Hlh & Hm & Hr & Hwvn).
  unfold om_weak_update_node_step, om_subspan_params in Heq.
  set (no0 := Z.max offset node_off) in *.
  set (wm0 := Z.min abs_max (node_off + node_max)) in *.
  assert (Hnowm : no0 <= wm0) by (unfold no0, wm0; lia).
  replace (0 <? size) with true in Heq by (symmetry; apply Z.ltb_lt; exact Hsz).
  simpl in Heq.
  set (rem' := om_realign offset no0 rem size) in *.
  set (r_node' := om_realign node_off no0 r_node m_node) in *.
  assert (Hwj : vs_wf sem (vop_join ops v_node v)) by (apply (vsl_join_wf ops sem Hlaws); assumption).
  assert (Hperiod_or_disj : forall w0,
    w0 mod size = w_off mod size ->
    w0 = w_off \/ (w0 + size <= w_off \/ w_off + size <= w0)).
  { intros w0 Hmod.
    assert (Hdiff : (w0 - w_off) mod size = 0).
    { rewrite Zminus_mod, Hmod. replace (w_off mod size - w_off mod size) with 0 by lia. apply Z.mod_0_l; lia. }
    pose proof (Z.div_mod (w0 - w_off) size (ltac:(lia))) as Hdm.
    destruct (Z.eq_dec ((w0 - w_off) / size) 0) as [Hq0 | Hqnz]; [left; nia | right; nia]. }
  destruct ((rem' =? r_node') && (m_node =? size)) eqn:E1.
  - apply andb_true_iff in E1; destruct E1 as [Er Em]; apply Z.eqb_eq in Er; apply Z.eqb_eq in Em; subst m_node.
    inversion Heq; subst no wm new_r new_m new_v; clear Heq.
    intros w0 Hw0 Hge Hle.
    unfold rem' in Hw0. rewrite om_realign_abs_invariant in Hw0 by exact Hsz.
    destruct (Hperiod_or_disj w0 (ltac:(congruence))) as [-> | Hdisj].
    + exists cw_w. split; [apply (vsl_join_sound_r ops sem Hlaws); assumption |].
      intros p Hp. unfold mem_write_slice.
      replace ((w_off <=? p) && (p <? w_off + size)) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      reflexivity.
    + assert (Hw0_old : w0 mod size = (node_off + r_node) mod size).
      { rewrite <- (om_realign_abs_invariant node_off no0 r_node size Hsz).
        unfold rem', r_node' in Er. rewrite <- Er.
        rewrite om_realign_abs_invariant by exact Hsz. exact Hw0. }
      destruct (Hgn w0 Hw0_old (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
      exists cw. split; [apply (vsl_join_sound_l ops sem Hlaws); assumption |].
      intros p Hp. rewrite mem_write_outside by lia. apply Heq; unfold no0, wm0 in *; lia.
  - destruct (vop_is_isotropic ops v_node) eqn:Eiso_n.
    + inversion Heq; subst no wm new_r new_m new_v; clear Heq.
      assert (Hbits : forall p, node_off <= p <= node_off + node_max -> vs_gamma_bit sem v_node (M p))
        by (intros p Hp; exact (gamma_param_span_bit V ops sem Hlaws le node_off (node_off + node_max) r_node m_node v_node M p (conj Hlh (conj Hm (conj Hr Hwvn))) Hgn Hp)).
      intros w0 Hw0 Hge Hle.
      unfold rem' in Hw0. rewrite om_realign_abs_invariant in Hw0 by exact Hsz.
      destruct (Hperiod_or_disj w0 (ltac:(congruence))) as [-> | Hdisj].
      * exists cw_w. split; [apply (vsl_aniso_sound ops sem Hlaws); apply (vsl_join_sound_r ops sem Hlaws); assumption |].
        intros p Hp. unfold mem_write_slice.
        replace ((w_off <=? p) && (p <? w_off + size)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * set (p0 := Z.max no0 w0).
        exists (fun k => if (no0 <=? w0 + k) && (w0 + k <=? wm0) then M (w0 + k) else M p0).
        split.
        -- apply (vsl_aniso_sound ops sem Hlaws); apply (vsl_join_sound_l ops sem Hlaws); try assumption.
           apply (vsl_isotropic ops sem Hlaws v_node Eiso_n).
           intros k Hk. destruct ((no0 <=? w0 + k) && (w0 + k <=? wm0)) eqn:Hin.
           ++ apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
              apply Hbits; unfold no0, wm0 in *; lia.
           ++ apply Hbits; unfold p0, no0, wm0 in *; lia.
        -- intros p Hp. rewrite mem_write_outside by lia.
           replace (w0 + (p - w0)) with p by lia.
           replace ((no0 <=? p) && (p <=? wm0)) with true
             by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
           reflexivity.
    + destruct (vop_is_isotropic ops v &&
                (once || ((abs_max - offset + 1 <=? size) ||
                          ((rem mod size =? 0) && ((no0 - offset) / size =? (wm0 - offset) / size))))) eqn:Eiso_v.
      * apply andb_true_iff in Eiso_v; destruct Eiso_v as [Hisov Hcov_cond].
        inversion Heq; subst; clear Heq.
        (* Prove that either [w_off .. w_off + size - 1] completely covers [no0 .. wm0]
           OR is completely disjoint from [no0 .. wm0]! *)
        assert (Hall_or_none : (w_off <= no0 /\ wm0 <= w_off + size - 1) \/
                               (wm0 < w_off \/ w_off + size - 1 < no0)).
        { apply orb_true_iff in Hcov_cond. destruct Hcov_cond as [Honce | Hblk].
          - subst once. left. unfold no0, wm0; lia.
          - destruct once; [left; unfold no0, wm0; lia |].
            apply orb_true_iff in Hblk. destruct Hblk as [Hfit | Hsb].
            + apply Z.leb_le in Hfit. left. unfold no0, wm0; lia.
            + apply andb_true_iff in Hsb; destruct Hsb as [Hr0 Hqeq].
              apply Z.eqb_eq in Hr0; apply Z.eqb_eq in Hqeq.
              assert (Hwo_mod : (w_off - offset) mod size = 0).
              { rewrite Zminus_mod, Hwmod.
                rewrite Z.add_mod, Hr0, Z.add_0_r, Z.mod_mod by lia.
                replace (offset mod size - offset mod size) with 0 by lia.
                apply Z.mod_0_l; lia. }
              set (q := (no0 - offset) / size).
              set (kw := (w_off - offset) / size).
              assert (Hwo_eq : w_off = offset + kw * size)
                by (pose proof (Z.div_mod (w_off - offset) size (ltac:(lia))); unfold kw; lia).
              pose proof (Z.div_mod (no0 - offset) size (ltac:(lia))) as Hd1.
              pose proof (Z.mod_pos_bound (no0 - offset) size Hsz) as Hm1b.
              pose proof (Z.div_mod (wm0 - offset) size (ltac:(lia))) as Hd2.
              pose proof (Z.mod_pos_bound (wm0 - offset) size Hsz) as Hm2b.
              fold q in Hd1. rewrite <- Hqeq in Hd2. fold q in Hd2.
              destruct (Z.eq_dec kw q) as [Heqq | Hneqq]; [left; nia | right; nia]. }
        destruct Hall_or_none as [[Hc1 Hc2] | Hdisj].
        -- (* Write completely covers [no0 .. wm0] with isotropic v! *)
           intros w0 Hw0 Hge Hle.
           set (p0 := Z.max no0 w0).
           exists (fun k => if (no0 <=? w0 + k) && (w0 + k <=? wm0)
                            then cw_w (w0 + k - w_off) else cw_w (p0 - w_off)).
           split.
           ++ apply (vsl_aniso_sound ops sem Hlaws); apply (vsl_join_sound_r ops sem Hlaws); try assumption.
              apply (vsl_isotropic ops sem Hlaws v Hisov).
              intros k Hk.
              destruct ((no0 <=? w0 + k) && (w0 + k <=? wm0)) eqn:Hin.
              ** apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
                 eapply (vsl_gamma_implies_bits ops sem Hlaws); [exact Hcw_w | lia].
              ** eapply (vsl_gamma_implies_bits ops sem Hlaws); [exact Hcw_w | unfold p0; lia].
           ++ intros p Hp. unfold mem_write_slice.
              replace ((w_off <=? p) && (p <? w_off + size)) with true
                by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
              replace (w0 + (p - w0)) with p by lia.
              replace ((no0 <=? p) && (p <=? wm0)) with true
                by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
              reflexivity.
        -- (* Write is completely disjoint from [no0 .. wm0]: M unchanged on [no0 .. wm0]! *)
           apply gamma_param_span_ext with (M1 := M); [intros p Hp; symmetry; apply mem_write_outside; lia |].
           intros w0 Hw0 Hge Hle.
           unfold r_node' in Hw0. rewrite om_realign_abs_invariant in Hw0 by exact Hm.
           destruct (Hgn w0 Hw0 (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
           exists cw. split; [apply (vsl_aniso_sound ops sem Hlaws); apply (vsl_join_sound_l ops sem Hlaws); assumption |].
           intros p Hp. apply Heq; unfold no0, wm0 in *; lia.
      * (* Topified fallback: every bit in [no0 .. wm0] comes from either M (in v_node) or cw_w (in v)! *)
        inversion Heq; subst; clear Heq.
        apply (proj2 (gamma_param_span_iso_iff V ops sem Hlaws le no0 wm0 0 1 (vop_topify ops (vop_join ops v_node v))
                        (mem_write_slice M w_off size cw_w)
                        (conj Hnowm (conj (ltac:(lia) : 0 < 1) (conj (ltac:(lia) : 0 <= 0 < 1) (vsl_topify_wf ops sem Hlaws _ Hwj))))
                        (vsl_topify_iso ops sem Hlaws _))).
        intros p Hp.
        unfold mem_write_slice.
        destruct ((w_off <=? p) && (p <? w_off + size)) eqn:Hin.
        -- apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.ltb_lt in Hb.
           exact (vsl_gamma_implies_bits ops sem Hlaws le size _ cw_w (p - w_off)
                    (vsl_topify_sound ops sem Hlaws le size _ cw_w
                       (vsl_join_sound_r ops sem Hlaws le size v_node v cw_w Hwvn Hwv Hsz Hcw_w))
                    (ltac:(lia))).
        -- set (ar := (node_off + r_node) mod m_node).
           assert (Har : 0 <= ar < m_node) by (apply Z.mod_pos_bound; exact Hm).
           set (w0 := round_down_mod p ar m_node).
           assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
           assert (Hw0_gt : p - m_node < w0) by (apply round_down_mod_gt; exact Hm).
           assert (Hw0_mod : w0 mod m_node = ar) by (apply round_down_mod_mod; assumption).
           destruct (Hgn w0 Hw0_mod (ltac:(unfold no0, wm0 in *; lia)) (ltac:(unfold no0, wm0 in *; lia))) as [cw [Hcw Heq]].
           rewrite Heq by (unfold no0, wm0 in *; lia).
           exact (vsl_gamma_implies_bits ops sem Hlaws le m_node _ cw (p - w0)
                    (vsl_topify_sound ops sem Hlaws le m_node _ cw
                       (vsl_join_sound_l ops sem Hlaws le m_node v_node v cw Hwvn Hwv Hm Hcw))
                    (ltac:(lia))).
Qed.

(** ========================================================================= *)
(** 7. Verified Dispatch Plans: update_under, copy_slice, paste_slice         *)
(** ========================================================================= *)

(** Mirrors [offsetmap.ml:1796-1808] (with issue #5 [TrOverlap -> true] fix!). *)
Definition om_tr_offset_approximates (plevel : Z) (tr : tr_offset) (size : Z) : bool :=
  match tr with
  | TrOverlap _ _ => true
  | TrInterval mn mx period =>
      if period <=? 0 then true
      else
        let number := (mx - mn) / period + 1 in
        negb ((number <=? plevel) || Z.eqb period size)
  | TrSet _ | TrInvalid => false
  end.

Definition om_update_under_approx (val : base_validity) (plan : tr_offset_plan) : bool :=
  is_weak_validity val ||
  match plan with
  | TrPlanOverlap _ _ | TrPlanImpreciseInterval _ _ _ _ _ => true
  | TrPlanInvalid | TrPlanExactSet _ | TrPlanExactInterval _ _ _ => false
  end.

Theorem om_update_under_approx_overlap : forall val lo hi,
  om_update_under_approx val (TrPlanOverlap lo hi) = true.
Proof.
  intros val lo hi. unfold om_update_under_approx. rewrite orb_true_r. reflexivity.
Qed.


Theorem om_update_under_approx_exact_iff : forall plevel iv size val,
  wf_ival_in_ext iv ->
  om_update_under_approx val (om_trim_by_validity_ext plevel iv size val) =
  (is_weak_validity val || om_tr_offset_approximates plevel (trim_by_validity_ext iv size val) size).
Proof.
  intros plevel iv size val Hwf.
  pose proof (trim_by_validity_ext_wf iv size val Hwf) as Hwtr.
  unfold om_update_under_approx, om_tr_offset_approximates.
  destruct (is_weak_validity val) eqn:Hw; [reflexivity | simpl].
  destruct (Z.eqb size 0) eqn:Hz0.
  - apply Z.eqb_eq in Hz0; subst size.
    unfold om_trim_by_validity_ext, trim_by_validity_ext.
    destruct val; reflexivity.
  - destruct val as [| | lo_v hi_v | lo_v kh_v mh_v | w_v ma_v mxa_v] eqn:Eval.
    + unfold om_trim_by_validity_ext, trim_by_validity_ext.
      destruct (size <=? 0); reflexivity.
    + unfold om_trim_by_validity_ext, trim_by_validity_ext.
      destruct (size <=? 0); reflexivity.
    + rewrite om_trim_by_validity_ext_nonzero by (try discriminate; exact Hz0).
      destruct (trim_by_validity_ext iv size (VKnown lo_v hi_v)) as [| l | lo hi modu | lo hi]; try reflexivity.
      destruct Hwtr as (Hsz & Hsm & _).
      replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      cbv zeta.
      destruct (((hi - lo) / modu + 1 <=? plevel) || (modu =? size)); reflexivity.
    + rewrite om_trim_by_validity_ext_nonzero by (try discriminate; exact Hz0).
      destruct (trim_by_validity_ext iv size (VUnknown lo_v kh_v mh_v)) as [| l | lo hi modu | lo hi]; try reflexivity.
      destruct Hwtr as (Hsz & Hsm & _).
      replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      cbv zeta.
      destruct (((hi - lo) / modu + 1 <=? plevel) || (modu =? size)); reflexivity.
    + rewrite om_trim_by_validity_ext_nonzero by (try discriminate; exact Hz0).
      destruct (trim_by_validity_ext iv size (VVariable w_v ma_v mxa_v)) as [| l | lo hi modu | lo hi]; try reflexivity.
      destruct Hwtr as (Hsz & Hsm & _).
      replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      cbv zeta.
      destruct (((hi - lo) / modu + 1 <=? plevel) || (modu =? size)); reflexivity.
Qed.

Theorem om_update_under_approx_false_exact : forall plevel iv size val o,
  wf_ival_in_ext iv ->
  om_update_under_approx val (om_trim_by_validity_ext plevel iv size val) = false ->
  tr_plan_covers size (om_trim_by_validity_ext plevel iv size val) o ->
  is_weak_validity val = false /\
  gamma_ival_in_ext iv o /\ valid_access val o size.
Proof.
  intros plevel iv size val o Hwf Hna Hcov.
  unfold om_update_under_approx in Hna.
  apply orb_false_iff in Hna; destruct Hna as [Hnw Hplan_na].
  split; [exact Hnw |].
  assert (Hne : val <> VEmpty) by (intro E; subst; simpl in Hcov; contradiction).
  assert (Hni : val <> VInvalid) by (intro E; subst; simpl in Hcov; contradiction).
  assert (Hz0 : Z.eqb size 0 = false).
  { destruct (Z.eqb size 0) eqn:E; [| reflexivity].
    destruct val; try contradiction; unfold om_trim_by_validity_ext in Hcov; rewrite E in Hcov; simpl in Hcov; contradiction. }
  rewrite om_trim_by_validity_ext_nonzero in Hplan_na, Hcov by assumption.
  destruct (trim_by_validity_ext iv size val) as [| l | lo hi modu | lo hi] eqn:Etr;
    try discriminate; try contradiction.
  - apply (trim_by_validity_ext_non_overlap_complete iv size val o Hwf);
      rewrite Etr; [exact I | exact Hcov].
  - cbv zeta in Hplan_na, Hcov.
    destruct (((hi - lo) / modu + 1 <=? plevel) || (modu =? size)) eqn:Eex; [| discriminate].
    apply (trim_by_validity_ext_non_overlap_complete iv size val o Hwf);
      rewrite Etr; [exact I | exact Hcov].
Qed.

(** Copy-slice dispatch plan. *)
Inductive copy_slice_plan : Type :=
| CopyBottom
| CopyEmpty
| CopyOffsets (tr : tr_offset).

Definition om_copy_slice_plan (validity : base_validity) (offsets : ival_in_ext) (size : Z)
  : copy_slice_plan :=
  match validity with
  | VInvalid => CopyBottom
  | _ =>
      match offsets with
      | IExtBot | IExtSet [] => CopyBottom
      | _ =>
          if Z.eqb size 0 then CopyEmpty
          else
            match trim_by_validity_ext offsets size validity with
            | TrInvalid => CopyBottom
            | tr => CopyOffsets tr
            end
      end
  end.

Theorem om_copy_slice_plan_sound : forall validity offsets size o,
  wf_ival_in_ext offsets ->
  gamma_ival_in_ext offsets o ->
  valid_access validity o size ->
  exists tr,
    om_copy_slice_plan validity offsets size = CopyOffsets tr /\
    tr_offset_covers size tr o.
Proof.
  intros validity offsets size o Hwf Hgo Hva.
  pose proof (trim_by_validity_ext_sound offsets size validity o Hwf Hgo Hva) as Hcov.
  destruct Hva as [Hsz Hvb].
  unfold om_copy_slice_plan.
  destruct validity as [| | vlo vhi | vlo vkh vmh | vw vma vmxa]; try (simpl in Hvb; contradiction).
  all: destruct offsets as [| [| x xs] | lo_iv hi_iv rem modu]; try (simpl in Hgo; contradiction).
  all: replace (size =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  all: destruct (trim_by_validity_ext _ size _) as [| l | lo0 hi0 m0 | lo0 hi0] eqn:Etr;
         [simpl in Hcov; contradiction | eexists; split; [reflexivity | exact Hcov]
         | eexists; split; [reflexivity | exact Hcov] | eexists; split; [reflexivity | exact Hcov]].
Qed.

(** Paste-slice dispatch plan (fixing both bug 1a [IExtBot] and bug 1b [VInvalid, size=0]!). *)
Inductive paste_slice_plan : Type :=
| PasteBottom
| PasteNoop
| PasteFastSingleUpdate
| PasteExactOffsets (exact_eff : bool) (offs : list Z)
| PasteExactStride (exact_eff : bool) (lo hi modu : Z)
| PasteApproxFind (use_precise_find : bool).

Definition ival_ext_size_ok (offsets : ival_in_ext) (size : Z) : bool :=
  match offsets with
  | IExtBot => false
  | IExtSet [ _ ] => true
  | IExtSet _ => false
  | IExtItv (Some a) (Some b) _ modu => Z.eqb a b || Z.eqb size modu
  | IExtItv _ _ _ modu => Z.eqb size modu
  end.

Definition om_paste_slice_plan (plevel : Z) (validity : base_validity) (exact : bool)
  (src_single_aligned : bool) (size : Z) (offsets : ival_in_ext) : paste_slice_plan :=
  match validity with
  | VInvalid => PasteBottom
  | _ =>
      match offsets with
      | IExtBot | IExtSet [] => PasteBottom
      | _ =>
          if size <? 0 then PasteBottom
          else if Z.eqb size 0 then PasteNoop
          else
            let exact_eff := exact && negb (is_weak_validity validity) in
            match trim_by_validity_ext offsets size validity with
            | TrInvalid => PasteBottom
            | tr =>
                if src_single_aligned && ival_ext_size_ok offsets size then
                  PasteFastSingleUpdate
                else
                  match tr with
                  | TrInvalid => PasteBottom
                  | TrSet l => PasteExactOffsets exact_eff l
                  | TrInterval lo hi modu =>
                      let number := (hi - lo) / modu + 1 in
                      if number <=? plevel then PasteExactStride exact_eff lo hi modu
                      else PasteApproxFind (size <=? 128)
                  | TrOverlap _ _ =>
                      match offsets, validity_bounds validity with
                      | IExtItv lo_opt hi_opt rem modu, Some (vmin, vmax) =>
                          if modu <=? 0 then PasteBottom
                          else
                            let raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end in
                            let raw_hi := match hi_opt with Some b => Z.min b (vmax - size + 1) | None => vmax - size + 1 end in
                            let lo_o := round_up_mod raw_lo rem modu in
                            let hi_o := round_down_mod raw_hi rem modu in
                            if hi_o <? lo_o then PasteBottom
                            else if ((hi_o - lo_o) / modu + 1) <=? plevel then
                              PasteExactStride exact_eff lo_o hi_o modu
                            else
                              PasteApproxFind (size <=? 128)
                      | _, _ => PasteApproxFind (size <=? 128)
                      end
                  end
            end
      end
  end.

Theorem om_paste_slice_plan_bottom_safe : forall plevel validity exact ssa size,
  om_paste_slice_plan plevel validity exact ssa size IExtBot = PasteBottom.
Proof.
  intros plevel [] exact ssa size; reflexivity.
Qed.

Theorem om_paste_slice_plan_invalid_bottom : forall plevel exact ssa size offsets,
  om_paste_slice_plan plevel VInvalid exact ssa size offsets = PasteBottom.
Proof.
  intros plevel exact ssa size offsets; reflexivity.
Qed.

Definition paste_plan_covers (size : Z) (offsets : ival_in_ext) (val : base_validity)
  (plan : paste_slice_plan) (o : Z) : Prop :=
  match plan with
  | PasteBottom => False
  | PasteNoop => size = 0
  | PasteFastSingleUpdate => tr_offset_covers size (trim_by_validity_ext offsets size val) o
  | PasteExactOffsets _ l => In o l
  | PasteExactStride _ lo hi modu => lo <= o <= hi /\ (o - lo) mod modu = 0
  | PasteApproxFind _ => tr_offset_covers size (trim_by_validity_ext offsets size val) o
  end.

Theorem om_paste_slice_plan_sound : forall plevel validity exact ssa size offsets o,
  wf_ival_in_ext offsets ->
  gamma_ival_in_ext offsets o ->
  valid_access validity o size ->
  paste_plan_covers size offsets validity
    (om_paste_slice_plan plevel validity exact ssa size offsets) o.
Proof.
  intros plevel validity exact ssa size offsets o Hwf Hgo Hva.
  pose proof (trim_by_validity_ext_sound offsets size validity o Hwf Hgo Hva) as Hcov.
  destruct Hva as [Hsz Hvb].
  unfold om_paste_slice_plan.
  destruct validity as [| | vlo vhi | vlo vkh vmh | vw vma vmxa]; try (simpl in Hvb; contradiction).
  all: destruct offsets as [| [| x xs] | lo_opt hi_opt rem modu]; try (simpl in Hgo; contradiction).
  all: replace (size <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  all: replace (size =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  all: destruct (trim_by_validity_ext _ size _) as [| l | tr_lo tr_hi tr_m | tr_lo tr_hi] eqn:Etr;
         [simpl in Hcov; contradiction | | |].
  all: destruct (ssa && ival_ext_size_ok _ size);
         [simpl; rewrite Etr; exact Hcov |].
  all: try exact Hcov.
  all: try (destruct (((tr_hi - tr_lo) / tr_m + 1) <=? plevel); [exact Hcov | simpl; rewrite Etr; exact Hcov]).
  all: try (simpl; rewrite Etr; exact Hcov).
  all: destruct (validity_bounds _) as [[vmin vmax] |] eqn:Evb; [| simpl in Hvb; contradiction].
  all: destruct Hwf as (Hm & Hr & Hlo_m & Hhi_m & Hlh);
       destruct Hgo as (Hble & Hbge & Ho_mod);
       replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia);
       set (raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end);
       set (raw_hi := match hi_opt with Some b => Z.min b (vmax - size + 1) | None => vmax - size + 1 end);
       set (lo_o := round_up_mod raw_lo rem modu);
       set (hi_o := round_down_mod raw_hi rem modu);
       assert (Ho_rlo : raw_lo <= o) by (unfold raw_lo; destruct lo_opt; simpl in Hble; lia);
       assert (Ho_rhi : o <= raw_hi) by (unfold raw_hi; destruct hi_opt; simpl in Hbge; lia);
       assert (Hlo_o : lo_o <= o) by (apply round_up_mod_least; assumption);
       assert (Ho_hi : o <= hi_o) by (apply round_down_mod_greatest; assumption);
       assert (Hlo_mod : lo_o mod modu = rem) by (apply round_up_mod_mod; assumption);
       replace (hi_o <? lo_o) with false by (symmetry; apply Z.ltb_ge; lia);
       destruct (((hi_o - lo_o) / modu + 1) <=? plevel);
         [simpl; split; [lia | apply cong_diff_mod_zero with rem; assumption]
         | simpl; rewrite Etr; exact Hcov].
Qed.

Theorem om_copy_slice_plan_zero : forall validity offsets,
  validity <> VInvalid ->
  offsets <> IExtBot ->
  offsets <> IExtSet [] ->
  om_copy_slice_plan validity offsets 0 = CopyEmpty.
Proof.
  intros validity offsets Hv Hbot Hnil.
  unfold om_copy_slice_plan.
  destruct validity; try (exfalso; apply Hv; reflexivity);
  destruct offsets as [| [| x xs] | lo0 hi0 rem0 modu0];
    try (exfalso; apply Hbot; reflexivity);
    try (exfalso; apply Hnil; reflexivity);
    reflexivity.
Qed.

Theorem om_paste_slice_plan_exact_flag :
  forall plevel validity exact ssa size offsets e l lo hi modu,
  (om_paste_slice_plan plevel validity exact ssa size offsets = PasteExactOffsets e l \/
   om_paste_slice_plan plevel validity exact ssa size offsets = PasteExactStride e lo hi modu) ->
  e = exact && negb (is_weak_validity validity).
Proof.
  intros plevel validity exact ssa size offsets e l lo hi modu H.
  unfold om_paste_slice_plan in H.
  destruct validity as [| | vlo vhi | vlo vkh vmh | vw vma vmxa];
    [destruct H; discriminate | | | |].
  all: destruct offsets as [| [| x xs] | lo_opt hi_opt rem modu0];
    try (destruct H; discriminate).
  all: destruct (size <? 0); try (destruct H; discriminate).
  all: destruct (size =? 0); try (destruct H; discriminate).
  all: destruct (trim_by_validity_ext _ size _) as [| tl | tr_lo tr_hi tr_m | tr_lo tr_hi];
    try (destruct H; discriminate).
  all: destruct (ssa && ival_ext_size_ok _ size);
    try (destruct H; discriminate).
  all: try (destruct H as [Heq | Heq]; [inversion Heq; reflexivity | discriminate]).
  all: try (destruct (((tr_hi - tr_lo) / tr_m + 1) <=? plevel);
            destruct H as [Heq | Heq]; try discriminate; inversion Heq; reflexivity).
  all: try (destruct H; discriminate).
  all: destruct (validity_bounds _) as [[vmin vmax] |];
    try (destruct H; discriminate).
  all: destruct (modu0 <=? 0); try (destruct H; discriminate).
  all: destruct (round_down_mod _ rem modu0 <? round_up_mod _ rem modu0);
    try (destruct H; discriminate).
  all: destruct (((round_down_mod _ rem modu0 - round_up_mod _ rem modu0) / modu0 + 1) <=? plevel);
    destruct H as [Heq | Heq]; try discriminate; inversion Heq; reflexivity.
Qed.
