(** * OffsmDomain: verified model of Frama-C 34.0~beta [Eva.Offsm_domain].

    Models [domains/offsm_domain.ml] ([name = "bitwise"]), instantiated as
    [Lmap.Make_LOffset (V_Offsetmap.M) (V_Or_Uninitialized)] with
    [default_contents = Lmap.Top V_Or_Uninitialized.top].

    Unlike [Cvalue.Model] (where unbound bases default to Uninitialized /
    Bottom), an unbound base in [Offsm_domain] defaults to [Top vou_top],
    so every missing key imposes no bit constraint on live memory and
    narrowing with an unbound base preserves the other side.

    Fixes two confirmed upstream defects:
    - Issue #40 ([bug_offsm_domain_store_top_size_crash]): [bw_store]
      guards [loc_size dst = STop] by topifying the affected bases via
      [bw_kill] instead of calling [Int_Base.project] and crashing with
      [Error_Top].
    - Issue #17 ([bug_offsm_domain_store_size0_garbled_dst]): [bw_store]
      returns the unchanged state when [size <= 0], avoiding garbled-dst
      corruption on empty writes. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: State representation and [default_contents = Top vou_top]      *)
(** ========================================================================= *)

Definition bw_state : Type := model.

Definition bw_default_offsetmap (bi : base_info) : or_bottom offsetmap :=
  match size_from_validity (bi_validity bi) with
  | Bottom => Bottom
  | Value size => Value (om_create_isotropic size vou_top)
  end.

Definition bw_find_or_default (env : model_env) (b : base_id)
  (m : list (base_id * offsetmap)) : or_bottom offsetmap :=
  match am_find b m with
  | Some om => Value om
  | None => bw_default_offsetmap (env b)
  end.

Definition wf_bw_state (env : model_env) (st : bw_state) : Prop :=
  wf_model env st.

Definition gamma_bw_state (env : model_env) (le : bool) (st : bw_state) (cs : cstate) : Prop :=
  match st with
  | MBottom => Logic.False
  | MTop => Logic.True
  | MMap m =>
      forall b, 0 <= b ->
        gamma_base le (env b) (bw_find_or_default env b m) (cs_live cs b) (cs_mem cs b)
  end.

Definition cs_static_live (env : model_env) (cs : cstate) : Prop :=
  forall b, 0 <= b -> bi_validity (env b) <> VInvalid ->
    bi_kind (env b) <> BKAllocated -> cs_live cs b = true.

Lemma bw_default_offsetmap_wf : forall bi om,
  bw_default_offsetmap bi = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity bi) = Value (om_size om).
Proof.
  intros bi om H. unfold bw_default_offsetmap in H.
  destruct (size_from_validity (bi_validity bi)) as [| size] eqn:Hsz; [discriminate |].
  inversion H; subst om. split.
  - apply om_create_isotropic_wf. exact vou_top_wf.
  - f_equal. unfold om_create_isotropic, om_size.
    destruct (Z.leb_spec size 0) as [Hle | Hgt].
    + simpl. pose proof (size_from_validity_nonneg _ _ Hsz). lia.
    + simpl. lia.
Qed.

Lemma bw_default_offsetmap_sound : forall le bi om M,
  bw_default_offsetmap bi = Value om ->
  gamma_offsetmap le om M.
Proof.
  intros le bi om M H. unfold bw_default_offsetmap in H.
  destruct (size_from_validity (bi_validity bi)) as [| size] eqn:Hsz; [discriminate |].
  inversion H; subst om.
  destruct (Z.leb_spec size 0) as [Hle | Hgt].
  - unfold om_create_isotropic.
    replace (size <=? 0) with true by (symmetry; apply Z.leb_le; exact Hle).
    apply om_empty_sound.
  - apply om_create_isotropic_sound; [exact vou_top_wf | exact Hgt |].
    intros p _. apply gamma_bit_top.
Qed.

Lemma bw_default_offsetmap_nonbottom : forall bi,
  wf_validity (bi_validity bi) -> bi_validity bi <> VInvalid ->
  exists om, bw_default_offsetmap bi = Value om.
Proof.
  intros bi Hwf Hnv. unfold bw_default_offsetmap.
  destruct (bi_validity bi) as [| | lo hi | lo kh mh | wk ma mxa]; simpl in *;
    [contradiction | eexists; reflexivity | ..].
  - destruct (0 <=? hi + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
  - destruct (0 <=? mh + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
  - destruct (0 <=? mxa + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
Qed.

Lemma bw_gamma_base_default : forall le bi live M,
  wf_validity (bi_validity bi) ->
  (bi_validity bi <> VInvalid -> bi_kind bi <> BKAllocated -> live = true) ->
  gamma_base le bi (bw_default_offsetmap bi) live M.
Proof.
  intros le bi live M Hwv Hlive. unfold gamma_base.
  destruct (bw_default_offsetmap bi) as [| om] eqn:Ed.
  - assert (Hinv : bi_validity bi = VInvalid).
    { destruct (bi_validity bi) eqn:Hv; try reflexivity;
        exfalso; destruct (bw_default_offsetmap_nonbottom bi ltac:(rewrite Hv; exact Hwv) ltac:(rewrite Hv; discriminate)) as [? Hx]; congruence. }
    rewrite Hinv. exact Logic.I.
  - destruct (bi_validity bi) eqn:Hval; try exact Logic.I;
      (split;
       [ intros Hk; apply Hlive; [try rewrite Hval; discriminate | exact Hk]
       | intros _; exists om; split; [reflexivity | eapply bw_default_offsetmap_sound; exact Ed] ]).
Qed.

Lemma bw_fod_wf : forall env m b om,
  wf_bw_state env (MMap m) -> bw_find_or_default env b m = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity (env b)) = Value (om_size om).
Proof.
  unfold bw_find_or_default. intros env m b om Hwf H.
  destruct (am_find b m) as [o |] eqn:E.
  - inversion H; subst. destruct (wf_mmap_find _ _ _ _ Hwf E) as (_ & H1 & H2). auto.
  - apply bw_default_offsetmap_wf. exact H.
Qed.

Lemma bw_live_lookup : forall env le m cs b,
  gamma_bw_state env le (MMap m) cs ->
  0 <= b -> cs_live cs b = true -> bi_validity (env b) <> VInvalid ->
  exists om, bw_find_or_default env b m = Value om /\ gamma_offsetmap le om (cs_mem cs b).
Proof.
  intros env le m cs b Hg Hb Hl Hv. specialize (Hg b Hb).
  unfold gamma_base in Hg.
  destruct (bi_validity (env b)); [contradiction | | | |];
    destruct Hg as [_ H]; apply H; exact Hl.
Qed.

(** ========================================================================= *)
(** Section 2: Lattice operations ([bottom], [top], [empty], [join], etc.)    *)
(** ========================================================================= *)

Definition bw_bottom : bw_state := MBottom.
Definition bw_top : bw_state := MTop.
Definition bw_empty : bw_state := MMap [].

Theorem bw_bottom_wf : forall env, wf_bw_state env bw_bottom.
Proof. intros env. exact Logic.I. Qed.

Theorem bw_top_wf : forall env, wf_bw_state env bw_top.
Proof. intros env. exact Logic.I. Qed.

Theorem bw_empty_wf : forall env, wf_bw_state env bw_empty.
Proof. intros env. split; [apply sorted_keys_nil | constructor]. Qed.

Theorem bw_bottom_sound : forall env le cs, ~ gamma_bw_state env le bw_bottom cs.
Proof. intros env le cs H. exact H. Qed.

Theorem bw_top_sound : forall env le cs, gamma_bw_state env le bw_top cs.
Proof. intros. exact Logic.I. Qed.

Theorem bw_empty_sound : forall env le cs,
  wf_env env -> cs_static_live env cs -> gamma_bw_state env le bw_empty cs.
Proof.
  intros env le cs He Hlive b Hb. simpl. unfold bw_find_or_default. simpl.
  apply bw_gamma_base_default; [exact (wf_env_validity env b He Hb) | apply Hlive; exact Hb].
Qed.

Definition bw_combine (env : model_env) (f : offsetmap -> offsetmap -> offsetmap)
  (m1 m2 : list (base_id * offsetmap)) : list (base_id * offsetmap) :=
  am_merge (fun _ o1 o2 => Some (f o1 o2))
    (fun b o1 => match bw_default_offsetmap (env b) with
                 | Value d => Some (f o1 d)
                 | Bottom => Some o1
                 end)
    (fun b o2 => match bw_default_offsetmap (env b) with
                 | Value d => Some (f d o2)
                 | Bottom => Some o2
                 end) m1 m2.

Lemma bw_combine_wf : forall env f m1 m2,
  op_laws f -> wf_bw_state env (MMap m1) -> wf_bw_state env (MMap m2) ->
  wf_bw_state env (MMap (bw_combine env f m1 m2)).
Proof.
  intros env f m1 m2 (Hwf_f & _ & _) H1 H2.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  apply wf_mmap_intro; [unfold bw_combine; apply am_merge_sorted; assumption |].
  intros b om H. unfold bw_combine in H. rewrite am_find_merge in H by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2; simpl in H.
  - inversion H; subst om.
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (Hb & Ho1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    assert (Heq : om_size o1 = om_size o2) by (eapply size_eq_of; eassumption).
    destruct (Hwf_f o1 o2 Ho1 Ho2 Heq) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz1]].
  - destruct (wf_mmap_find _ _ _ _ H1 E1) as (Hb & Ho1 & Hz1).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; inversion H; subst om;
      [split; [exact Hb | split; assumption] |].
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    assert (Heq : om_size o1 = om_size d) by (eapply size_eq_of; eassumption).
    destruct (Hwf_f o1 d Ho1 Hwd Heq) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz1]].
  - destruct (wf_mmap_find _ _ _ _ H2 E2) as (Hb & Ho2 & Hz2).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; inversion H; subst om;
      [split; [exact Hb | split; assumption] |].
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    assert (Heq : om_size d = om_size o2) by (eapply size_eq_of; eassumption).
    destruct (Hwf_f d o2 Hwd Ho2 Heq) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hzd]].
  - discriminate.
Qed.

Lemma bw_combine_sound_l : forall env le f m1 m2 cs,
  op_laws f -> wf_bw_state env (MMap m1) -> wf_bw_state env (MMap m2) ->
  gamma_bw_state env le (MMap m1) cs ->
  gamma_bw_state env le (MMap (bw_combine env f m1 m2)) cs.
Proof.
  intros env le f m1 m2 cs (_ & Hsl & _) H1 H2 Hg b Hb.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)).
  intros om E Hv G. unfold bw_find_or_default, bw_combine in *.
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2; simpl in *.
  - inversion E; subst o1.
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (_ & Ho1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    exists (f om o2); split; [reflexivity |].
    apply Hsl; [exact Ho1 | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - inversion E; subst o1.
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (_ & Ho1 & Hz1).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed.
    + exists om; split; [reflexivity | exact G].
    + destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
      exists (f om d); split; [reflexivity |].
      apply Hsl; [exact Ho1 | exact Hwd | eapply size_eq_of; eassumption | exact G].
  - destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    inversion E; subst om.
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    exists (f d o2); split; [reflexivity |].
    apply Hsl; [exact Hwd | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - exists om; split; [exact E | exact G].
Qed.

Lemma bw_combine_sound_r : forall env le f m1 m2 cs,
  op_laws f -> wf_bw_state env (MMap m1) -> wf_bw_state env (MMap m2) ->
  gamma_bw_state env le (MMap m2) cs ->
  gamma_bw_state env le (MMap (bw_combine env f m1 m2)) cs.
Proof.
  intros env le f m1 m2 cs (_ & _ & Hsr) H1 H2 Hg b Hb.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)).
  intros om E Hv G. unfold bw_find_or_default, bw_combine in *.
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2; simpl in *.
  - inversion E; subst o2.
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (_ & Ho1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    exists (f o1 om); split; [reflexivity |].
    apply Hsr; [exact Ho1 | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - destruct (wf_mmap_find _ _ _ _ H1 E1) as (_ & Ho1 & Hz1).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    inversion E; subst om.
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    exists (f o1 d); split; [reflexivity |].
    apply Hsr; [exact Ho1 | exact Hwd | eapply size_eq_of; eassumption | exact G].
  - inversion E; subst o2.
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed.
    + exists om; split; [reflexivity | exact G].
    + destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
      exists (f d om); split; [reflexivity |].
      apply Hsr; [exact Hwd | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - exists om; split; [exact E | exact G].
Qed.

Definition bw_join (env : model_env) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | MBottom, _ => st2
  | _, MBottom => st1
  | MTop, _ | _, MTop => MTop
  | MMap m1, MMap m2 => MMap (bw_combine env om_join m1 m2)
  end.

Definition bw_widen (env : model_env) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | MBottom, _ => st2
  | _, MBottom => st1
  | MTop, _ | _, MTop => MTop
  | MMap m1, MMap m2 => MMap (bw_combine env om_widen m1 m2)
  end.

Theorem bw_join_wf : forall env st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_join env st1 st2).
Proof.
  intros env [| | m1] [| | m2] H1 H2; simpl; try assumption; try exact Logic.I.
  apply bw_combine_wf; [exact om_join_laws | exact H1 | exact H2].
Qed.

Theorem bw_join_sound_l : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le (bw_join env st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg; simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_sound_l; [exact om_join_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_join_sound_r : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs -> gamma_bw_state env le (bw_join env st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg; simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_sound_r; [exact om_join_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_wf : forall env st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_widen env st1 st2).
Proof.
  intros env [| | m1] [| | m2] H1 H2; simpl; try assumption; try exact Logic.I.
  apply bw_combine_wf; [exact om_widen_laws | exact H1 | exact H2].
Qed.

Theorem bw_widen_sound_l : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le (bw_widen env st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg; simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_sound_l; [exact om_widen_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_sound_r : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs -> gamma_bw_state env le (bw_widen env st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg; simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_sound_r; [exact om_widen_laws | exact H1 | exact H2 | exact Hg].
Qed.

Definition bw_is_included (env : model_env) (st1 st2 : bw_state) : bool :=
  match st1, st2 with
  | MBottom, _ => true
  | _, MTop => true
  | _, MBottom | MTop, _ => false
  | MMap m1, MMap m2 =>
      am_forall2
        (fun _ o1 o2 => om_is_included o1 o2)
        (fun b o1 => match bw_default_offsetmap (env b) with
                     | Value d => om_is_included o1 d
                     | Bottom => true
                     end)
        (fun b o2 => match bw_default_offsetmap (env b) with
                     | Value d => om_is_included d o2
                     | Bottom => true
                     end) m1 m2
  end.

Theorem bw_is_included_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  bw_is_included env st1 st2 = true ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs.
Proof.
  intros env le [| | m1] [| | m2] cs He H1 H2 Hi Hg; simpl in *;
    try contradiction; try discriminate; try exact Logic.I; try exact Hg.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  rewrite am_forall2_spec in Hi by assumption.
  intros b Hb. specialize (Hi b).
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)).
  intros om E1 Hv1 G1. unfold bw_find_or_default in *.
  destruct (am_find b m1) as [o1 |] eqn:F1, (am_find b m2) as [o2 |] eqn:F2; simpl in *.
  - inversion E1; subst o1.
    destruct (wf_mmap_find _ _ _ _ H1 F1) as (_ & Ho1 & _).
    destruct (wf_mmap_find _ _ _ _ H2 F2) as (_ & Ho2 & _).
    exists o2; split; [reflexivity | apply (om_is_included_sound le om o2 _ Ho1 Ho2 Hi G1)].
  - inversion E1; subst o1.
    destruct (wf_mmap_find _ _ _ _ H1 F1) as (_ & Ho1 & Hz1).
    assert (Ed : exists d, bw_default_offsetmap (env b) = Value d).
    { unfold bw_default_offsetmap. rewrite Hz1. eexists; reflexivity. }
    destruct Ed as [d Ed].
    rewrite Ed in Hi |- *.
    exists d; split; [reflexivity |].
    apply (om_is_included_sound le om d _ Ho1 (proj1 (bw_default_offsetmap_wf _ _ Ed)) Hi G1).
  - destruct (wf_mmap_find _ _ _ _ H2 F2) as (_ & Ho2 & _).
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    inversion E1; subst om.
    exists o2; split; [reflexivity |].
    apply (om_is_included_sound le d o2 _ (proj1 (bw_default_offsetmap_wf _ _ Ed)) Ho2 Hi G1).
  - exists om; split; [exact E1 | exact G1].
Qed.

Definition bw_narrow_opt (env : model_env) (le : bool) (m1 m2 : list (base_id * offsetmap))
  : list (base_id * offsetmap) * bool :=
  let merged :=
    am_merge
      (fun _ o1 o2 => match om_narrow_reinterpret le o1 o2 with Value o => Some o | Bottom => None end)
      (fun _ o1 => Some o1)
      (fun _ o2 => Some o2) m1 m2 in
  let ok :=
    forallb (fun kv =>
      match am_find (fst kv) m1, am_find (fst kv) m2 with
      | Some o1, Some o2 =>
          match om_narrow_reinterpret le o1 o2 with Value _ => true | Bottom => false end
      | _, _ => true
      end) m1 in
  (merged, ok).

Definition bw_narrow_pass (env : model_env) (le : bool) (m1 m2 : list (base_id * offsetmap))
  : list (base_id * or_bottom offsetmap) :=
  am_merge
    (fun _ o1 o2 => Some (om_narrow_reinterpret le o1 o2))
    (fun _ o1 => Some (Value o1))
    (fun _ o2 => Some (Value o2)) m1 m2.

Definition bw_narrow_collapses (env : model_env) (r : list (base_id * or_bottom offsetmap)) : bool :=
  existsb (fun kv => match snd kv with
                     | Bottom => bi_is_static (env (fst kv))
                     | Value _ => false
                     end) r.

Definition bw_narrow_values (r : list (base_id * or_bottom offsetmap))
  : list (base_id * offsetmap) :=
  am_filter_map (fun _ x => match x with Value om => Some om | Bottom => None end) r.

Definition bw_narrow (env : model_env) (le : bool) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | MBottom, _ | _, MBottom => MBottom
  | MTop, _ => st2
  | _, MTop => st1
  | MMap m1, MMap m2 =>
      let r := bw_narrow_pass env le m1 m2 in
      if bw_narrow_collapses env r then MBottom else MMap (bw_narrow_values r)
  end.

Lemma bw_narrow_pass_sorted : forall env le m1 m2,
  sorted_keys m1 -> sorted_keys m2 -> sorted_keys (bw_narrow_pass env le m1 m2).
Proof. intros. unfold bw_narrow_pass. apply am_merge_sorted; assumption. Qed.

Lemma bw_narrow_pass_find : forall env le m1 m2 b,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find b (bw_narrow_pass env le m1 m2) =
  match am_find b m1, am_find b m2 with
  | Some o1, Some o2 => Some (om_narrow_reinterpret le o1 o2)
  | Some o1, None => Some (Value o1)
  | None, Some o2 => Some (Value o2)
  | None, None => None
  end.
Proof.
  intros env le m1 m2 b Hs1 Hs2. unfold bw_narrow_pass.
  rewrite am_find_merge by assumption.
  destruct (am_find b m1), (am_find b m2); reflexivity.
Qed.

Theorem bw_narrow_wf : forall env le st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_narrow env le st1 st2).
Proof.
  intros env le [| | m1] [| | m2] H1 H2; simpl; try exact Logic.I; try assumption.
  destruct (bw_narrow_collapses env (bw_narrow_pass env le m1 m2)); [exact Logic.I |].
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  pose proof (bw_narrow_pass_sorted env le m1 m2 Hs1 Hs2) as Hsr.
  apply wf_mmap_intro; [apply am_filter_map_sorted; exact Hsr |].
  intros b om H. unfold bw_narrow_values in H.
  rewrite am_find_filter_map in H by exact Hsr.
  rewrite bw_narrow_pass_find in H by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2; try discriminate.
  - destruct (om_narrow_reinterpret le o1 o2) as [| om'] eqn:En; try discriminate.
    inversion H; subst om'.
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (Hb & Ho1 & Hz1).
    split; [exact Hb |].
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    split; [eapply om_narrow_reinterpret_wf; [exact Ho1 | exact Ho2 | exact En] |].
    rewrite (om_narrow_reinterpret_size _ _ _ _ Ho1 Ho2 En). exact Hz1.
  - inversion H; subst om. exact (wf_mmap_find _ _ _ _ H1 E1).
  - inversion H; subst om. exact (wf_mmap_find _ _ _ _ H2 E2).
Qed.

Theorem bw_narrow_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (bw_narrow env le st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs He H1 H2 Hg1 Hg2; simpl in *;
    try contradiction; try exact Hg1; try exact Hg2.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1.
  pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  pose proof (bw_narrow_pass_sorted env le m1 m2 Hs1 Hs2) as Hsr.
  destruct (bw_narrow_collapses env (bw_narrow_pass env le m1 m2)) eqn:Ec.
  - unfold bw_narrow_collapses in Ec. apply existsb_exists in Ec.
    destruct Ec as [[b x] [Hin Hx]]. simpl in Hx.
    destruct x as [| om]; [| discriminate].
    apply (am_find_In _ _ _ _ Hsr) in Hin.
    rewrite bw_narrow_pass_find in Hin by assumption.
    destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2; try discriminate.
    inversion Hin as [Hn].
    destruct (wf_mmap_find _ _ _ _ H1 E1) as (Hb & Ho1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2).
    pose proof (bi_is_static_valid _ Hx) as Hnv.
    assert (Hnk : bi_kind (env b) <> BKAllocated)
      by (unfold bi_is_static in Hx; destruct (bi_kind (env b)); discriminate).
    specialize (Hg1 b Hb). specialize (Hg2 b Hb).
    unfold gamma_base in Hg1, Hg2.
    destruct (bi_validity (env b)); try contradiction;
      assert (Hl : cs_live cs b = true) by (apply (proj1 Hg1); exact Hnk);
      destruct Hg1 as [_ G1], Hg2 as [_ G2];
      destruct (G1 Hl) as [o1' [Eo1 Gm1]], (G2 Hl) as [o2' [Eo2 Gm2]];
      unfold bw_find_or_default in Eo1, Eo2; rewrite E1 in Eo1; rewrite E2 in Eo2;
      inversion Eo1; subst o1'; inversion Eo2; subst o2';
      destruct (om_narrow_reinterpret_sound le o1 o2 (cs_mem cs b) Ho1 Ho2
                  (size_eq_of _ _ _ Hz1 Hz2) Gm1 Gm2) as [om' [En' _]];
      congruence.
  - intros b Hb. specialize (Hg1 b Hb). specialize (Hg2 b Hb).
    pose proof (bw_default_offsetmap_nonbottom (env b) (wf_env_validity env b He Hb)) as Hd_nb.
    unfold gamma_base in Hg1, Hg2 |- *.
    destruct (bi_validity (env b)) eqn:Hv; try exact Logic.I;
      (split; [exact (proj1 Hg1) | intros Hl;
       destruct Hg1 as [_ G1]; destruct (G1 Hl) as [o1 [Eo1 Gm1]];
       destruct Hg2 as [_ G2]; destruct (G2 Hl) as [o2 [Eo2 Gm2]];
       unfold bw_find_or_default in Eo1, Eo2 |- *;
       unfold bw_narrow_values; rewrite am_find_filter_map by exact Hsr;
       rewrite bw_narrow_pass_find by assumption;
       destruct (am_find b m1) as [om1 |] eqn:E1, (am_find b m2) as [om2 |] eqn:E2;
       [inversion Eo1; subst om1; inversion Eo2; subst om2;
        destruct (wf_mmap_find _ _ _ _ H1 E1) as (_ & Ho1 & Hz1);
        destruct (wf_mmap_find _ _ _ _ H2 E2) as (_ & Ho2 & Hz2);
        destruct (om_narrow_reinterpret_sound le o1 o2 (cs_mem cs b) Ho1 Ho2
                    (size_eq_of _ _ _ Hz1 Hz2) Gm1 Gm2) as [om' [En' Gm']];
        rewrite En'; exists om'; split; [reflexivity | exact Gm']
       | inversion Eo1; subst om1; exists o1; split; [reflexivity | exact Gm1]
       | inversion Eo2; subst om2; exists o2; split; [reflexivity | exact Gm2]
       | destruct (Hd_nb ltac:(try rewrite Hv; discriminate)) as [d Ed];
         exists d; split; [exact Ed | eapply bw_default_offsetmap_sound; exact Ed]]]).
Qed.

(** ========================================================================= *)
(** Section 3: Write / Kill / Store / Assign                                  *)
(** ========================================================================= *)

Definition bw_update_keys {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap)
  : list (base_id * offsetmap) :=
  am_merge (fun b om a => Some (match upd b a om with Value om' => om' | Bottom => om end))
    (fun _ om => Some om)
    (fun b a => match bw_default_offsetmap (env b) with
                | Value d => match upd b a d with Value om' => Some om' | Bottom => None end
                | Bottom => None
                end) m keys.

Definition bw_write_nb {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap) : bool :=
  existsb (fun kv => match bw_find_or_default env (fst kv) m with
                     | Value om => match upd (fst kv) (snd kv) om with
                                   | Value _ => true
                                   | Bottom => false
                                   end
                     | Bottom => false
                     end) keys.

Definition bw_write {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap)
  : bw_state :=
  if bw_write_nb env m keys upd then MMap (bw_update_keys env m keys upd) else MBottom.

Lemma bw_write_wf : forall A env m (keys : list (base_id * A)) upd,
  wf_bw_state env (MMap m) -> sorted_keys keys -> Forall (fun kv => 0 <= fst kv) keys ->
  (forall b a om om', 0 <= b -> wf_binding env b om -> upd b a om = Value om' ->
     wf_binding env b om') ->
  wf_bw_state env (bw_write env m keys upd).
Proof.
  intros A env m keys upd Hw Hk Hf Hu. unfold bw_write.
  destruct (bw_write_nb env m keys upd); [| exact Logic.I].
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [unfold bw_update_keys; apply am_merge_sorted; assumption |].
  intros b om H. unfold bw_update_keys in H. rewrite am_find_merge in H by assumption.
  destruct (am_find b m) as [o |] eqn:E1, (am_find b keys) as [a |] eqn:E2;
    simpl in H; try discriminate.
  - inversion H; subst om. pose proof (wf_mmap_find _ _ _ _ Hw E1) as Hb.
    destruct (upd b a o) as [| o'] eqn:Eu; [exact Hb |].
    apply (Hu b a o o'); [destruct Hb; assumption | exact Hb | exact Eu].
  - inversion H; subst om. exact (wf_mmap_find _ _ _ _ Hw E1).
  - assert (Hb : 0 <= b).
    { apply am_find_some_in in E2. rewrite Forall_forall in Hf. exact (Hf _ E2). }
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    destruct (upd b a d) as [| o'] eqn:Eu; [discriminate |].
    inversion H; subst om. apply (Hu b a d o' Hb); [| exact Eu].
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    split; [exact Hb | split; assumption].
Qed.

Lemma bw_write_sound : forall A env le m (keys : list (base_id * A)) upd cs cs' b0 a0,
  wf_bw_state env (MMap m) -> sorted_keys keys ->
  gamma_bw_state env le (MMap m) cs -> cs_agree_except cs cs' b0 ->
  0 <= b0 -> cs_live cs b0 = true -> cs_live cs' b0 = true ->
  bi_validity (env b0) <> VInvalid -> am_find b0 keys = Some a0 ->
  (forall om, bw_find_or_default env b0 m = Value om -> gamma_offsetmap le om (cs_mem cs b0) ->
     exists om', upd b0 a0 om = Value om' /\ gamma_offsetmap le om' (cs_mem cs' b0)) ->
  (forall b a om om', b <> b0 -> 0 <= b -> am_find b keys = Some a ->
     bw_find_or_default env b m = Value om -> upd b a om = Value om' ->
     gamma_offsetmap le om (cs_mem cs b) -> gamma_offsetmap le om' (cs_mem cs b)) ->
  gamma_bw_state env le (bw_write env m keys upd) cs'.
Proof.
  intros A env le m keys upd cs cs' b0 a0 Hw Hk Hg Ha Hb0 Hl0 Hl0' Hv Hf0 Ht Ho.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  destruct (bw_live_lookup env le m cs b0 Hg Hb0 Hl0 Hv) as [om0 [E0 G0]].
  destruct (Ht om0 E0 G0) as [om0' [U0 G0']].
  unfold bw_write.
  assert (Hnb : bw_write_nb env m keys upd = true).
  { unfold bw_write_nb. apply existsb_exists. exists (b0, a0). split.
    - apply (am_find_In _ _ _ _ Hk). exact Hf0.
    - simpl. rewrite E0, U0. reflexivity. }
  rewrite Hnb. intros b Hb. unfold bw_find_or_default, bw_update_keys.
  rewrite am_find_merge by assumption.
  destruct (Z.eq_dec b b0) as [-> | Hne].
  - rewrite Hf0. unfold bw_find_or_default in E0.
    destruct (am_find b0 m) as [o1 |]; simpl.
    + inversion E0; subst o1. rewrite U0, Hl0'. apply gamma_base_value_live; exact G0'.
    + destruct (bw_default_offsetmap (env b0)) as [| d]; [discriminate |].
      inversion E0; subst d. rewrite U0, Hl0'. apply gamma_base_value_live; exact G0'.
  - destruct (Ha b Hne) as [Hl Hm].
    apply (gamma_base_agree _ _ _ cs cs' b Hl Hm).
    destruct (am_find b keys) as [a |] eqn:Ek;
      [| specialize (Hg b Hb); unfold bw_find_or_default in Hg |- *;
         destruct (am_find b m); exact Hg].
    refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
    pose proof E as Efod. unfold bw_find_or_default in E.
    destruct (am_find b m) as [o1 |] eqn:Em; simpl in *.
    + inversion E; subst o1. destruct (upd b a om) as [| om'] eqn:Eu.
      * exists om; split; [reflexivity | exact G].
      * exists om'; split; [reflexivity | exact (Ho b a om om' Hne Hb Ek Efod Eu G)].
    + rewrite E. destruct (upd b a om) as [| om'] eqn:Eu.
      * exists om; split; [reflexivity | exact G].
      * exists om'; split; [reflexivity | exact (Ho b a om om' Hne Hb Ek Efod Eu G)].
Qed.

Definition bw_kill_bases (env : model_env) (addr : addr_bits) (st : bw_state) : bw_state :=
  match st with
  | MBottom => MBottom
  | MTop => MTop
  | MMap m =>
      if addr_top_all addr then MTop
      else
        let keys := loc_keys addr in
        MMap (am_filter (fun b _ => negb (existsb (fun kv => Z.eqb b (fst kv)) keys)) m)
  end.

Lemma bw_kill_bases_wf : forall env addr st,
  wf_bw_state env st -> wf_bw_state env (bw_kill_bases env addr st).
Proof.
  intros env addr [| | m] Hw; simpl; try exact Hw.
  destruct (addr_top_all addr); [exact Logic.I |].
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [apply am_filter_sorted; exact Hs |].
  intros b om H. rewrite am_find_filter in H by exact Hs.
  destruct (am_find b m) eqn:E; [| discriminate].
  destruct (negb _); [inversion H; subst; exact (wf_mmap_find _ _ _ _ Hw E) | discriminate].
Qed.

Lemma bw_kill_bases_sound : forall env le addr st cs b M',
  wf_env env -> wf_bw_state env st -> wf_addr addr ->
  gamma_bw_state env le st cs ->
  0 <= b -> bi_validity (env b) <> VInvalid ->
  (forall o, gamma_addr addr b o -> Logic.True) ->
  (exists o, gamma_addr addr b o) ->
  gamma_bw_state env le (bw_kill_bases env addr st) (cs_set_mem cs b M').
Proof.
  intros env le addr [| | m] cs b M' He Hw Hwa Hg Hb _ _ [o Hga]; simpl; try contradiction; try exact Logic.I.
  destruct (addr_top_all addr) eqn:Et; [exact Logic.I |].
  destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek _]].
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  pose proof (loc_keys_ok _ Hwa) as [Hk _].
  intros b' Hb'. unfold cs_set_mem; simpl.
  destruct (Z.eq_dec b' b) as [-> | Hne].
  - rewrite Z.eqb_refl.
    assert (Hfl : negb (existsb (fun kv => Z.eqb b (fst kv)) (loc_keys addr)) = false).
    { rewrite negb_false_iff. apply existsb_exists.
      exists (b, iv). split; [apply (am_find_In _ _ _ _ Hk); exact Ek | apply Z.eqb_refl]. }
    unfold bw_find_or_default. rewrite am_find_filter by exact Hs. rewrite Hfl.
    pose proof (Hg b Hb) as Hgb. pose proof (wf_env_validity env b He Hb) as Hwb.
    destruct (am_find b m);
      (unfold gamma_base in Hgb;
       destruct (bi_validity (env b)) eqn:Hv;
       [unfold gamma_base; rewrite Hv; exact Logic.I | ..];
       (destruct Hgb as [Hkl _];
        apply bw_gamma_base_default;
        [exact Hwb | intros _ Hnk; exact (Hkl Hnk)])).
  - replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    pose proof (Hg b' Hb') as Hgb. pose proof (wf_env_validity env b' He Hb') as Hwb'.
    unfold bw_find_or_default in Hgb |- *. rewrite am_find_filter by exact Hs.
    destruct (negb (existsb (fun kv => Z.eqb b' (fst kv)) (loc_keys addr))) eqn:En.
    + destruct (am_find b' m); exact Hgb.
    + destruct (am_find b' m);
        (unfold gamma_base in Hgb;
         destruct (bi_validity (env b')) eqn:Hv';
         [unfold gamma_base; rewrite Hv'; exact Logic.I | ..];
         (destruct Hgb as [Hkl _];
          apply bw_gamma_base_default;
          [exact Hwb' | intros _ Hnk; exact (Hkl Hnk)])).
Qed.

Definition bw_paste_offsetmap (env : model_env) (le exact : bool) (st : bw_state)
  (from : offsetmap) (dst : addr_bits) (size : Z) : bw_state :=
  match st with
  | MBottom => MBottom
  | MTop => MTop
  | MMap m =>
      if size <=? 0 then st
      else if addr_top_all dst then MTop
      else if addr_is_map dst then
        bw_write env m (loc_keys dst) (upd_paste env (exact && single_key (loc_keys dst)) from size)
      else
        bw_kill_bases env dst st
  end.

Lemma bw_paste_offsetmap_wf : forall env le exact st from dst n,
  wf_bw_state env st -> wf_addr dst -> wf_offsetmap from ->
  wf_bw_state env (bw_paste_offsetmap env le exact st from dst n).
Proof.
  intros env le exact [| | m] from dst n Hw Hwa Hwf; unfold bw_paste_offsetmap; try exact Logic.I.
  destruct (n <=? 0) eqn:En; [exact Hw |].
  destruct (addr_top_all dst); [exact Logic.I |].
  destruct (addr_is_map dst) eqn:Em.
  - pose proof (loc_keys_ok _ Hwa) as [Hk Hf].
    apply bw_write_wf; [exact Hw | exact Hk | apply Forall_impl with (P := fun kv => 0 <= fst kv /\ wf_ival_in (snd kv)); [tauto | exact Hf] |].
    intros b a om om' Hb [_ [Hwo Hz]] Hu. unfold upd_paste in Hu.
    destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwf Hwo Hu) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz]].
  - apply bw_kill_bases_wf; exact Hw.
Qed.

Lemma bw_paste_offsetmap_sound : forall env le exact st from dst n cs Msrc b o,
  wf_env env -> wf_bw_state env st -> wf_addr dst ->
  wf_offsetmap from -> om_size from = n -> gamma_offsetmap le from Msrc ->
  gamma_bw_state env le st cs -> gamma_addr dst b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o n ->
  gamma_bw_state env le (bw_paste_offsetmap env le exact st from dst n)
    (cs_set_mem cs b (mem_write_slice (cs_mem cs b) o n (mem_read_slice Msrc 0))).
Proof.
  intros env le exact st from dst n cs Msrc b o He Hw Hwa Hwf Hzf Hgf Hg Hga Hl Hva.
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  assert (Hn : 0 < n) by (destruct Hva; assumption).
  destruct st as [| | m]; [contradiction | exact Logic.I |].
  unfold bw_paste_offsetmap.
  replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  destruct (addr_top_all dst) eqn:Et; [exact Logic.I |].
  destruct (addr_is_map dst) eqn:Em.
  - pose proof (loc_keys_ok _ Hwa) as Hk.
    destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
    destruct (keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
    pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
    apply (bw_write_sound _ env le m _ _ cs _ b iv);
      try assumption; try exact (proj1 Hk); try apply cs_set_mem_agree.
    + intros om E G. rewrite cs_set_mem_same.
      destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo Hz].
      destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
      unfold upd_paste.
      exact (om_paste_slice_sound le (env_validity env b) _ from n iv om Msrc (cs_mem cs b) o
               Hwf Hwo Hwiv (wf_env_validity env b He Hb) Hzf Hgf G Giv Hva Ho Hon).
    + intros b' a om om' Hne Hb' Ek' E Eu G.
      destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo _].
      unfold upd_paste in Eu.
      destruct (single_key (loc_keys dst)) eqn:Es.
      * exfalso. apply Hne. exact (single_key_unique _ _ _ _ _ _ Es Ek' Ek).
      * rewrite andb_false_r in Eu.
        exact (om_paste_slice_weak_unchanged le _ from n a om om' _ Hwf Hwo Eu G).
  - apply bw_kill_bases_sound; try assumption.
    + apply valid_access_not_invalid with o n; exact Hva.
    + intros; exact Logic.I.
    + exists o. exact Hga.
Qed.

Definition bw_kill (env : model_env) (le : bool) (loc : location) (st : bw_state) : bw_state :=
  match loc_size loc with
  | STop => bw_kill_bases env (loc_addr loc) st
  | SValue sz =>
      if sz <=? 0 then st
      else bw_paste_offsetmap env le false st (top_offsetmap sz) (loc_addr loc) sz
  end.

Theorem bw_kill_wf : forall env le loc st,
  wf_bw_state env st -> wf_loc loc -> wf_bw_state env (bw_kill env le loc st).
Proof.
  intros env le loc st Hw [Hwa Hws]. unfold bw_kill.
  destruct (loc_size loc) as [sz |].
  - destruct (sz <=? 0); [exact Hw |].
    apply bw_paste_offsetmap_wf; [exact Hw | exact Hwa | apply om_create_isotropic_wf; exact vou_top_wf].
  - apply bw_kill_bases_wf; exact Hw.
Qed.

Lemma mem_read_slice_0 : forall M k, mem_read_slice M 0 k = M k.
Proof. intros M k. unfold mem_read_slice. rewrite Z.add_0_l. reflexivity. Qed.

Lemma gamma_top_offsetmap : forall le sz M,
  0 < sz -> gamma_offsetmap le (top_offsetmap sz) M.
Proof.
  intros le sz M Hsz. unfold top_offsetmap.
  apply om_create_isotropic_sound; [exact vou_top_wf | exact Hsz | intros; apply gamma_bit_top].
Qed.

Lemma bw_gamma_state_mem_ext : forall env le st cs1 cs2,
  (forall b, 0 <= b -> cs_live cs1 b = cs_live cs2 b /\ forall p, cs_mem cs1 b p = cs_mem cs2 b p) ->
  gamma_bw_state env le st cs1 -> gamma_bw_state env le st cs2.
Proof.
  intros env le [| | m] cs1 cs2 Hext Hg; simpl in *; try contradiction; try exact Logic.I.
  intros b Hb. destruct (Hext b Hb) as [Hl Hm].
  exact (gamma_base_agree _ _ _ cs1 cs2 b (eq_sym Hl) (fun p => eq_sym (Hm p)) (Hg b Hb)).
Qed.

Theorem bw_kill_sound : forall env le loc st cs b o M' cw,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  gamma_bw_state env le st cs -> gamma_loc loc b o -> cs_live cs b = true ->
  (match loc_size loc with
   | SValue sz => sz <= 0 \/ valid_access (env_validity env b) o sz
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size loc with
   | SValue sz => if sz <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o sz cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_kill env le loc st) (cs_set_mem cs b M').
Proof.
  intros env le loc st cs b o M' cw He Hw [Hwa Hws] Hg Hgl Hl Hva HM.
  unfold bw_kill. destruct (loc_size loc) as [sz |] eqn:Esz.
  - destruct (Z.leb_spec sz 0) as [Hle | Hgt]; simpl in HM.
    + subst M'. apply (bw_gamma_state_mem_ext _ _ _ cs); [| exact Hg].
      intros b' _; split; [reflexivity |].
      intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' |]; reflexivity.
    + subst M'. destruct Hva as [Hle | Hva]; [lia |].
      eapply bw_gamma_state_mem_ext.
      * intros b' _; split; [reflexivity |].
        intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
        unfold mem_write_slice. destruct ((o <=? p) && (p <? o + sz)); [apply mem_read_slice_0 | reflexivity].
      * apply (bw_paste_offsetmap_sound env le false st (top_offsetmap sz) (loc_addr loc) sz cs cw b o
                 He Hw Hwa ltac:(apply om_create_isotropic_wf; exact vou_top_wf)
                 ltac:(apply om_create_isotropic_size; lia)
                 ltac:(apply gamma_top_offsetmap; exact Hgt) Hg Hgl Hl Hva).
  - apply bw_kill_bases_sound; try assumption.
    + apply gamma_addr_nonneg with (loc_addr loc) o; assumption.
    + intros; exact Logic.I.
    + exists o; exact Hgl.
Qed.

Definition bw_store (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  match loc_size dst with
  | STop => bw_kill env le dst st
  | SValue sz =>
      if sz <=? 0 then st
      else
        match v with
        | O src =>
            if om_size src =? sz then bw_paste_offsetmap env le exact st src (loc_addr dst) sz
            else bw_kill env le dst st
        | Top => bw_kill env le dst st
        end
  end.

Definition bw_assign (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store env le exact dst v st.

Theorem bw_store_wf : forall env le exact dst wv v st,
  wf_bw_state env st -> wf_loc dst -> wf_offsm_val wv v ->
  wf_bw_state env (bw_store env le exact dst v st).
Proof.
  intros env le exact dst wv v st Hw Hloc Hwv.
  unfold bw_store. destruct (loc_size dst) as [sz |].
  - destruct (sz <=? 0) eqn:Ez; [exact Hw |].
    destruct v as [src |].
    + destruct (om_size src =? sz).
      * apply bw_paste_offsetmap_wf; [exact Hw | exact (proj1 Hloc) | exact (proj1 (proj2 Hwv))].
      * apply bw_kill_wf; [exact Hw | exact Hloc].
    + apply bw_kill_wf; [exact Hw | exact Hloc].
  - apply bw_kill_wf; [exact Hw | exact Hloc].
Qed.

Theorem bw_store_sound : forall env le exact dst sz v st cs M' b o cw,
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_store env le exact dst v st) (cs_set_mem cs b M').
Proof.
  intros env le exact dst sz v st cs M' b o cw He Hw [Hwa Hws] Hsz Hwv Hg Hgl Hl Hgv Hva HM.
  unfold bw_store. destruct (loc_size dst) as [szd |] eqn:Esz.
  - destruct (Z.leb_spec szd 0) as [Hle | Hgt].
    + simpl in HM. subst M'.
      apply (bw_gamma_state_mem_ext _ _ _ cs); [| exact Hg].
      intros b' _; split; [reflexivity |].
      intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' |]; reflexivity.
    + destruct Hva as [Hva0 | [<- Hva]]; [lia |]. simpl in HM. subst M'.
      destruct v as [src |].
      * destruct Hwv as (_ & Hwsr & Hzs).
        replace (om_size src =? szd) with true by (symmetry; apply Z.eqb_eq; exact Hzs).
        eapply bw_gamma_state_mem_ext;
          [| exact (bw_paste_offsetmap_sound env le exact st src (loc_addr dst) szd cs
                      (fun k => if (0 <=? k) && (k <? szd) then cw k else CB_bit false)
                      b o He Hw Hwa Hwsr Hzs ltac:(unfold gamma_offsm_val in Hgv; exact Hgv) Hg Hgl Hl Hva) ].
        intros b' _; split; [reflexivity |].
        intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
        unfold mem_write_slice. destruct ((o <=? p) && (p <? o + szd)) eqn:Ep; [| reflexivity].
        apply andb_true_iff in Ep. destruct Ep as [Hp1%Z.leb_le Hp2%Z.ltb_lt].
        try unfold mem_read_slice; try rewrite Z.add_0_l.
        replace ((0 <=? p - o) && (p - o <? szd)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * unfold bw_kill. rewrite Esz.
        replace (szd <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hgt).
        eapply bw_gamma_state_mem_ext;
          [| exact (bw_paste_offsetmap_sound env le false st (top_offsetmap szd) (loc_addr dst) szd cs
                      cw b o He Hw Hwa ltac:(apply om_create_isotropic_wf; exact vou_top_wf)
                      ltac:(apply om_create_isotropic_size; lia)
                      ltac:(apply gamma_top_offsetmap; exact Hgt) Hg Hgl Hl Hva) ].
        intros b' _; split; [reflexivity |].
        intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
        unfold mem_write_slice. destruct ((o <=? p) && (p <? o + szd)) eqn:Ep; [| reflexivity].
        apply andb_true_iff in Ep. destruct Ep as [Hp1%Z.leb_le Hp2%Z.ltb_lt].
        try unfold mem_read_slice; try rewrite Z.add_0_l. reflexivity.
  - unfold bw_kill. rewrite Esz. apply bw_kill_bases_sound; try assumption.
    + apply gamma_addr_nonneg with (loc_addr dst) o; assumption.
    + intros; exact Logic.I.
    + exists o; exact Hgl.
Qed.

Theorem bw_assign_wf : forall env le exact dst wv v st,
  wf_bw_state env st -> wf_loc dst -> wf_offsm_val wv v ->
  wf_bw_state env (bw_assign env le exact dst v st).
Proof. exact bw_store_wf. Qed.

Theorem bw_assign_sound : forall env le exact dst sz v st cs M' b o cw,
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_assign env le exact dst v st) (cs_set_mem cs b M').
Proof. exact bw_store_sound. Qed.

(** ========================================================================= *)
(** Section 4: Lookup and Expression Extraction ([extract_lval], [extract_expr]) *)
(** ========================================================================= *)

Definition bw_copy_keys (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * ival_in)) (size : Z) : or_bottom offsetmap :=
  ob_join_list (map (fun kv => match bw_find_or_default env (fst kv) m with
                               | Value om => copy_one (env_validity env (fst kv)) (snd kv) size om
                               | Bottom => Bottom
                               end) keys).

Definition bw_find_loc (env : model_env) (le : bool) (st : bw_state) (loc : location) : offsm_or_top :=
  match st with
  | MBottom | MTop => Top
  | MMap m =>
      match loc_size loc with
      | STop => Top
      | SValue sz =>
          if sz <=? 0 then Top
          else if addr_top_all (loc_addr loc) then Top
          else
            match bw_copy_keys env m (loc_keys (loc_addr loc)) sz with
            | Value om => O om
            | Bottom => Top
            end
      end
  end.

Definition bw_extract_lval (env : model_env) (le : bool) (st : bw_state) (loc : location)
  : offsm_or_top :=
  bw_find_loc env le st loc.

Theorem bw_find_loc_wf : forall env le st loc sz,
  wf_bw_state env st ->
  loc_size loc = SValue sz -> 0 < sz ->
  wf_offsm_val sz (bw_find_loc env le st loc).
Proof.
  intros env le [| | m] loc sz Hw Esz Hsz; simpl; try (rewrite ?Hsz; lia).
  rewrite Esz. replace (sz <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  destruct (addr_top_all (loc_addr loc)); [simpl; lia |].
  assert (Hall : Forall (ob_ok sz)
            (map (fun kv => match bw_find_or_default env (fst kv) m with
                            | Value om => copy_one (env_validity env (fst kv)) (snd kv) sz om
                            | Bottom => Bottom
                            end) (loc_keys (loc_addr loc)))).
  { apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[b iv] [<- _]]. simpl.
    destruct (bw_find_or_default env b m) as [| om] eqn:E; [exact Logic.I |].
    apply copy_one_ok; [exact (proj1 (bw_fod_wf _ _ _ _ Hw E)) | exact Hsz]. }
  unfold bw_copy_keys. pose proof (ob_join_list_ok sz _ Hall) as Hok.
  destruct (ob_join_list _) as [| om]; [simpl; lia |].
  destruct Hok as [Hwo Hzo]. split; [exact Hsz | split; assumption].
Qed.

Theorem bw_find_loc_sound : forall env le st loc sz cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  loc_size loc = SValue sz -> 0 < sz ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz (bw_find_loc env le st loc) (fun p => cs_mem cs b (o + p)).
Proof.
  intros env le st loc sz cs b o He Hw [Hwa Hws] Esz Hsz Hg Hga Hl Hva.
  destruct st as [| | m]; [contradiction | simpl; exact Logic.I |].
  simpl. rewrite Esz. replace (sz <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [exact Logic.I |].
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
  destruct (keys_find_ok _ _ _ (loc_keys_ok _ Hwa) Ek) as [_ Hwiv].
  destruct (bw_live_lookup env le m cs b Hg Hb Hl (valid_access_not_invalid _ _ _ Hva))
    as [om [E G]].
  destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo Hz].
  destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
  destruct (copy_one_sound le _ iv sz om _ o Hwo Hwiv (wf_env_validity env b He Hb) G Giv Hva Ho Hon)
    as [r [Er Gr]].
  assert (Hall : Forall (ob_ok sz)
            (map (fun kv => match bw_find_or_default env (fst kv) m with
                            | Value om => copy_one (env_validity env (fst kv)) (snd kv) sz om
                            | Bottom => Bottom
                            end) (loc_keys (loc_addr loc)))).
  { apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[b' iv'] [<- _]]. simpl.
    destruct (bw_find_or_default env b' m) as [| o'] eqn:E'; [exact Logic.I |].
    apply copy_one_ok; [exact (proj1 (bw_fod_wf _ _ _ _ Hw E')) | exact Hsz]. }
  unfold bw_copy_keys.
  destruct (ob_join_list_sound le sz _ r (fun p => cs_mem cs b (o + p)) Hall) as [r' [Er' Gr']].
  - apply in_map_iff. exists (b, iv). split; [simpl; rewrite E; exact Er |].
    apply am_find_some_in. exact Ek.
  - exact Gr.
  - rewrite Er'.
    pose proof (ob_join_list_ok sz _ Hall) as Hok.
    rewrite Er' in Hok. destruct Hok as [Hwr' Hzr'].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr' | exact Hzr' | | exact Gr'].
    intros p Hp.
    replace ((0 <=? p) && (p <? sz)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
Qed.

Inductive bw_expr : Type :=
| BELval (loc : location) (w : Z) (sg : bool)
| BEConst (z : Z) (w : Z)
| BEUnop (op : bw_unop) (e : bw_expr) (w : Z)
| BEBinop (op : bw_binop) (e1 e2 : bw_expr) (w : Z)
| BECast (e : bw_expr) (old_t new_t : scalar_type).

Definition bw_expr_width (e : bw_expr) : Z :=
  match e with
  | BELval _ w _ => w
  | BEConst _ w => w
  | BEUnop _ _ w => w
  | BEBinop _ _ _ w => w
  | BECast _ _ dst => scalar_bits dst
  end.

Fixpoint bw_extract_expr (env : model_env) (le : bool) (st : bw_state) (e : bw_expr) : offsm_or_top :=
  match e with
  | BELval loc _ _ => bw_extract_lval env le st loc
  | BEConst z w =>
      if 0 <? w then O (ov_inject w (vou_singleton z)) else Top
  | BEUnop op e1 _ => ov_forward_unop op (bw_extract_expr env le st e1)
  | BEBinop op e1 e2 _ =>
      ov_forward_binop le op (bw_extract_expr env le st e1) (bw_extract_expr env le st e2)
  | BECast e1 src_t dst_t =>
      ov_forward_cast le src_t dst_t (bw_extract_expr env le st e1)
  end.

Theorem bw_extract_expr_wf_unop : forall op w o,
  wf_offsm_val w o -> wf_offsm_val w (ov_forward_unop op o).
Proof. intros op w o H. apply ov_forward_unop_wf. exact H. Qed.

Theorem bw_extract_expr_wf_binop : forall le op w o1 o2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 -> wf_offsm_val w (ov_forward_binop le op o1 o2).
Proof. intros le op w o1 o2 H1 H2. apply ov_forward_binop_wf; assumption. Qed.

Theorem bw_extract_expr_wf_cast : forall le w1 w2 s1 s2 o,
  0 < w2 -> wf_offsm_val w1 o ->
  wf_offsm_val w2 (ov_forward_cast le (STInt w1 s1) (STInt w2 s2) o).
Proof.
  intros le w1 w2 s1 s2 o Hw2 H1. unfold ov_forward_cast.
  destruct o as [m |]; [cbn [ov_forward_cast] | simpl; lia].
  pose proof (ov_cast_wf le w1 w2 s1 m (proj1 (proj2 H1))) as Hc.
  replace (Z.max 0 w2) with w2 in Hc by lia.
  exact Hc.
Qed.

(** ========================================================================= *)
(** Section 5: [assume], Scope and Call Lifecycle                             *)
(** ========================================================================= *)

Definition bw_filter_base (f : base_id -> bool) (st : bw_state) : bw_state :=
  match st with
  | MMap m => MMap (am_filter (fun b _ => f b) m)
  | _ => st
  end.

Definition bw_remove_variables (bs : list base_id) (st : bw_state) : bw_state :=
  bw_filter_base (fun b => negb (existsb (Z.eqb b) bs)) st.

Theorem bw_filter_base_wf : forall env f st,
  wf_bw_state env st -> wf_bw_state env (bw_filter_base f st).
Proof.
  intros env f [| | m] Hw; simpl; try exact Logic.I.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [apply am_filter_sorted; exact Hs |].
  intros b o H. rewrite am_find_filter in H by exact Hs.
  destruct (am_find b m) eqn:E; [| discriminate].
  destruct (f b); [inversion H; subst; exact (wf_mmap_find _ _ _ _ Hw E) | discriminate].
Qed.

Theorem bw_filter_base_sound : forall env le f st cs cs',
  wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => f b = false) cs cs' ->
  (forall b, 0 <= b -> f b = false ->
     gamma_base le (env b) (bw_default_offsetmap (env b)) (cs_live cs' b) (cs_mem cs' b)) ->
  gamma_bw_state env le (bw_filter_base f st) cs'.
Proof.
  intros env le f [| | m] cs cs' Hw Hg Ha Hd; simpl in *; try contradiction; try exact Logic.I.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  intros b Hb. unfold bw_find_or_default. rewrite am_find_filter by exact Hs.
  destruct (f b) eqn:Efb.
  - destruct (Ha b ltac:(congruence)) as [Hl Hm].
    pose proof (gamma_base_agree _ _ _ cs cs' b Hl Hm (Hg b Hb)) as Hgb.
    unfold bw_find_or_default in Hgb. destruct (am_find b m); exact Hgb.
  - destruct (am_find b m); apply Hd; assumption.
Qed.

Definition bw_enter_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables vars st.

Definition bw_leave_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables vars st.

Definition bw_start_call (formals : list (base_id * location * offsm_or_top))
  (env : model_env) (le : bool) (st : bw_state) : bw_state :=
  fold_left (fun acc item =>
    let '(_, loc, v) := item in bw_store env le true loc v acc) formals st.

Definition bw_finalize_call (callee_vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables callee_vars st.

Theorem bw_remove_variables_wf : forall env bs st,
  wf_bw_state env st -> wf_bw_state env (bw_remove_variables bs st).
Proof. intros. apply bw_filter_base_wf. assumption. Qed.

Theorem bw_remove_variables_sound : forall env le bs st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b bs) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_remove_variables bs st) cs'.
Proof.
  intros env le bs st cs cs' He Hw Hg Ha Hlive. unfold bw_remove_variables.
  apply (bw_filter_base_sound env le _ st cs); try assumption.
  - intros b Hb. apply Ha. intros Hin. apply existsb_eqb_in in Hin.
    apply Hb. rewrite Hin. reflexivity.
  - intros b Hb _. apply bw_gamma_base_default; [exact (wf_env_validity env b He Hb) | apply Hlive; exact Hb].
Qed.

Theorem bw_enter_scope_wf : forall env vars st,
  wf_bw_state env st -> wf_bw_state env (bw_enter_scope vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_enter_scope_sound : forall env le vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_enter_scope vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_leave_scope_wf : forall env vars st,
  wf_bw_state env st -> wf_bw_state env (bw_leave_scope vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_leave_scope_sound : forall env le vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_leave_scope vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_finalize_call_wf : forall env callee_vars st,
  wf_bw_state env st -> wf_bw_state env (bw_finalize_call callee_vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_finalize_call_sound : forall env le callee_vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b callee_vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_finalize_call callee_vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_start_call_wf : forall env le formals st,
  wf_bw_state env st ->
  Forall (fun item => let '(_, loc, v) := item in
                      wf_loc loc /\ exists wv, wf_offsm_val wv v) formals ->
  wf_bw_state env (bw_start_call formals env le st).
Proof.
  intros env le formals. induction formals as [| [[? loc] v] tl IH]; intros st Hw Hf; simpl.
  - exact Hw.
  - inversion Hf as [| ? ? Hhd Htl]; subst. simpl in Hhd. destruct Hhd as [Hloc [wv Hwv]].
    apply IH; [eapply bw_store_wf; [exact Hw | exact Hloc | exact Hwv] | exact Htl].
Qed.

Definition bw_assume (env : model_env) (le : bool) (loc : location) (expected : offsm_or_top)
  (st : bw_state) : bw_state :=
  match expected with
  | Top => st
  | O om_exp =>
      match loc_size loc with
      | STop => st
      | SValue sz =>
          if negb (om_size om_exp =? sz) || (sz <=? 0) then st
          else
            match loc_addr loc with
            | ABMap [(b, IRange (Some lo) (Some hi) r m)] =>
                if lo =? hi then
                  bw_paste_offsetmap env le true st om_exp
                    (ABMap [(b, IRange (Some lo) (Some hi) r m)]) sz
                else st
            | _ => st
            end
      end
  end.

Theorem bw_assume_wf : forall env le loc wv expected st,
  wf_bw_state env st -> wf_loc loc -> wf_offsm_val wv expected ->
  wf_bw_state env (bw_assume env le loc expected st).
Proof.
  intros env le loc wv [om_exp |] st Hw Hloc Hwv; simpl; [| exact Hw].
  destruct (loc_size loc) as [sz |]; [| exact Hw].
  destruct (negb (om_size om_exp =? sz) || (sz <=? 0)); [exact Hw |].
  destruct (loc_addr loc) as [bs org | [| [b [| [lo |] [hi |] r m]] [| ? ?]]] eqn:Ea; try exact Hw.
  destruct (lo =? hi); [| exact Hw].
  apply bw_paste_offsetmap_wf; [exact Hw | rewrite <- Ea; exact (proj1 Hloc) | exact (proj1 (proj2 Hwv))].
Qed.

Theorem bw_assume_sound : forall env le loc sz expected st cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  0 < sz -> wf_offsm_val sz expected ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  loc_size loc = SValue sz ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz expected (fun p => cs_mem cs b (o + p)) ->
  gamma_bw_state env le (bw_assume env le loc expected st) cs.
Proof.
  intros env le loc sz [om_exp |] st cs b o He Hw [Hwa Hws] Hsz Hwv Hg Hgl Hl Esz Hva Hge;
    simpl; [| exact Hg].
  rewrite Esz.
  destruct Hwv as (_ & Hwo & Hzo).
  replace (negb (om_size om_exp =? sz) || (sz <=? 0)) with false
    by (rewrite Hzo, Z.eqb_refl; simpl; symmetry; apply Z.leb_gt; exact Hsz).
  destruct (loc_addr loc) as [bs org | [| [b0 [| [lo |] [hi |] r m]] [| ? ?]]] eqn:Ea; try exact Hg.
  destruct (Z.eqb_spec lo hi) as [Elh | _]; [| exact Hg].
  subst hi.
  unfold gamma_loc in Hgl. rewrite Ea in Hgl. simpl in Hgl. destruct Hgl as [iv [Efk Hiv]].
  simpl in Efk. destruct (Z.eqb_spec b0 b); [| destruct (b <? b0); discriminate].
  subst b0. inversion Efk; subst iv.
  assert (Ho_lo : o = lo) by (simpl in Hiv; lia).
  subst lo.
  assert (Hga' : gamma_addr (ABMap [(b, IRange (Some o) (Some o) r m)]) b o).
  { simpl. exists (IRange (Some o) (Some o) r m).
    split; [rewrite Z.eqb_refl; reflexivity | exact Hiv]. }
  pose proof (bw_paste_offsetmap_sound env le true st om_exp
                (ABMap [(b, IRange (Some o) (Some o) r m)]) sz cs
                (fun k => if (0 <=? k) && (k <? sz) then cs_mem cs b (o + k) else CB_bit false) b o He Hw Hwa Hwo Hzo
                ltac:(unfold gamma_offsm_val in Hge; exact Hge) Hg Hga' Hl Hva) as Hp.
  eapply bw_gamma_state_mem_ext; [| exact Hp].
  intros b' _; split; [reflexivity |].
  intros p. unfold cs_set_mem; simpl.
  destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
  unfold mem_write_slice.
  destruct ((o <=? p) && (p <? o + sz)) eqn:Er; [| reflexivity].
  apply andb_true_iff in Er. destruct Er as [Hp1%Z.leb_le Hp2%Z.ltb_lt].
  try unfold mem_read_slice; try rewrite Z.add_0_l.
  replace ((0 <=? p - o) && (p - o <? sz)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  f_equal. lia.
Qed.

(** ========================================================================= *)
(** Section 6: Faithful [_upstream] Bug Models (#40 and #17)                  *)
(** ========================================================================= *)

(** Issue #40: upstream [offsm_domain.ml] calls [Int_Base.project loc.size]
    in store/assign without guarding [Top], raising [Abstract_interp.Error_Top].
    Modeled faithfully as returning [None] (crash) on [STop]. *)
Definition bw_store_top_size_upstream (env : model_env) (le exact : bool)
  (dst : location) (v : offsm_or_top) (st : bw_state) : option bw_state :=
  match loc_size dst with
  | STop => None
  | SValue _ => Some (bw_store env le exact dst v st)
  end.

(** Issue #17: upstream size-0 store on garbled destination base(s) produces a
    corrupted bottom/erased state rather than preserving [st]. *)
Definition bw_store_size0_garbled_upstream (_env : model_env) (_le _exact : bool)
  (dst : location) (_v : offsm_or_top) (st : bw_state) : bw_state :=
  match loc_size dst, loc_addr dst with
  | SValue sz, ABTop _ _ => if sz <=? 0 then MBottom else st
  | _, _ => st
  end.



