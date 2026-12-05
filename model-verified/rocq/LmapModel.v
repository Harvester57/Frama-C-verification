(** * LmapModel: verified model of Frama-C's generic [Lmap] instantiated as
    [Cvalue.Model] (whole-program memory states).

    Every operation on a state [MMap m] is built from the sorted
    association-map combinators of [ModelTypes] ([am_merge], [am_add],
    [am_remove], [am_filter_map]), so that its effect is characterized
    base-by-base through [am_find] and [find_or_default].  Missing keys are
    always combined with the real default offsetmap of the base
    ([default_offsetmap]), unlike Frama-C 34.0~beta whose [Cvalue.Model]
    declares [default_contents = Lmap.Bottom] and therefore treats a missing
    [Var] base as Bottom in [join], [widen], [narrow] and [is_included]
    although its real default is "uninitialized". *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Constants                                                      *)
(** ========================================================================= *)

Definition model_plevel : Z := 200.

(** [V_Or_Uninitialized.initialized]. *)
Definition vou_make_initialized (v : v_or_uninit) : v_or_uninit :=
  mk_vou (mk_v_flags true false) (vou_val v).

Definition ival_top : ival_in := IRange None None 0 1.

Definition m_bottom : model := MBottom.
Definition m_top : model := MTop.
Definition m_empty : model := MMap [].

Definition m_is_reachable (st : model) : bool :=
  match st with
  | MBottom => false
  | _ => true
  end.

Definition m_is_top (st : model) : bool :=
  match st with
  | MTop => true
  | _ => false
  end.

Definition m_is_empty (st : model) : bool :=
  match st with
  | MMap [] => true
  | _ => false
  end.

(** ========================================================================= *)
(** Section 2: Foundation lemmas                                              *)
(** ========================================================================= *)

Lemma am_find_some_in : forall A k (v : A) m, am_find k m = Some v -> In (k, v) m.
Proof.
  intros A k v m. induction m as [| [k' v'] r IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec k' k) as [E | E].
  - intros H. inversion H; subst. left. reflexivity.
  - destruct (Z.ltb k k'); [discriminate |].
    intros H. right. apply IH. exact H.
Qed.

Lemma wf_mmap_intro : forall env m,
  sorted_keys m ->
  (forall b om, am_find b m = Some om -> wf_binding env b om) ->
  wf_model env (MMap m).
Proof.
  intros env m Hs H. split; [exact Hs |].
  apply Forall_forall. intros [b om] Hin. apply H.
  apply am_find_In; assumption.
Qed.

Lemma wf_mmap_sorted : forall env m, wf_model env (MMap m) -> sorted_keys m.
Proof. intros env m [Hs _]. exact Hs. Qed.

Lemma wf_mmap_find : forall env m b om,
  wf_model env (MMap m) -> am_find b m = Some om -> wf_binding env b om.
Proof.
  intros env m b om [_ Hf] H. apply am_find_some_in in H.
  rewrite Forall_forall in Hf. exact (Hf _ H).
Qed.

Lemma fod_wf : forall env m b om,
  wf_model env (MMap m) -> find_or_default env b m = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity (env b)) = Value (om_size om).
Proof.
  unfold find_or_default. intros env m b om Hwf H.
  destruct (am_find b m) as [o |] eqn:E.
  - inversion H; subst. destruct (wf_mmap_find _ _ _ _ Hwf E) as (_ & H1 & H2). auto.
  - apply default_offsetmap_wf. exact H.
Qed.

Lemma default_wf_size : forall bi d,
  default_offsetmap bi = Value d ->
  wf_offsetmap d /\ size_from_validity (bi_validity bi) = Value (om_size d).
Proof. intros bi d H. apply default_offsetmap_wf. exact H. Qed.

Lemma gamma_offsetmap_ext : forall le om M1 M2,
  (forall p, M1 p = M2 p) -> gamma_offsetmap le om M1 -> gamma_offsetmap le om M2.
Proof.
  intros le om M1 M2 Hext Hg. unfold gamma_offsetmap in *.
  eapply Forall_impl; [| exact Hg]. intros s Hs.
  eapply gamma_slice_ext; [| exact Hs]. intros p _. apply Hext.
Qed.

Lemma gamma_base_ext : forall le bi ob l M1 M2,
  (forall p, M1 p = M2 p) -> gamma_base le bi ob l M1 -> gamma_base le bi ob l M2.
Proof.
  unfold gamma_base. intros le bi ob l M1 M2 Hext Hg.
  destruct (bi_validity bi); try exact I;
    destruct Hg as [H1 H2]; split; try exact H1;
    intros Hl; destruct (H2 Hl) as [om [E G]]; exists om; split;
    try exact E; eapply gamma_offsetmap_ext; eassumption.
Qed.

Lemma gamma_base_live_eq : forall le bi ob l1 l2 M,
  l1 = l2 -> gamma_base le bi ob l1 M -> gamma_base le bi ob l2 M.
Proof. intros. subst. assumption. Qed.

(** Transfer of [gamma_base] along a per-base transformer. *)
Lemma gamma_base_mono : forall le bi ob ob' live M,
  (forall om, ob = Value om -> live = true -> gamma_offsetmap le om M ->
     exists om', ob' = Value om' /\ gamma_offsetmap le om' M) ->
  gamma_base le bi ob live M -> gamma_base le bi ob' live M.
Proof.
  unfold gamma_base. intros le bi ob ob' live M Hf Hg.
  destruct (bi_validity bi); try exact I;
    destruct Hg as [H1 H2]; split; try exact H1;
    intros Hl; destruct (H2 Hl) as [om [E G]]; exact (Hf om E Hl G).
Qed.

Lemma gamma_base_live : forall le bi ob M,
  bi_validity bi <> VInvalid -> gamma_base le bi ob true M ->
  exists om, ob = Value om /\ gamma_offsetmap le om M.
Proof.
  unfold gamma_base. intros le bi ob M Hv Hg.
  destruct (bi_validity bi); [congruence | | | |];
    destruct Hg as [_ H2]; apply H2; reflexivity.
Qed.

Lemma gamma_base_dead : forall le bi ob M,
  bi_kind bi = BKAllocated -> gamma_base le bi ob false M.
Proof.
  unfold gamma_base. intros le bi ob M Hk.
  destruct (bi_validity bi); try exact I;
    (split; [intros Hn; congruence | discriminate]).
Qed.

Lemma gamma_base_static_live : forall le bi ob live M,
  bi_is_static bi = true -> gamma_base le bi ob live M -> live = true.
Proof.
  unfold gamma_base, bi_is_static. intros le bi ob live M Hs Hg.
  destruct (bi_kind bi) eqn:Ek; try discriminate;
    destruct (bi_validity bi); try discriminate;
    destruct Hg as [H1 _]; apply H1; congruence.
Qed.

Lemma bi_is_static_valid : forall bi,
  bi_is_static bi = true -> bi_validity bi <> VInvalid.
Proof.
  unfold bi_is_static. intros bi Hs.
  destruct (bi_kind bi); try discriminate; destruct (bi_validity bi); discriminate.
Qed.

Lemma valid_access_bounds : forall val o n sz,
  wf_validity val -> size_from_validity val = Value sz -> valid_access val o n ->
  0 < n /\ 0 <= o /\ o + n <= sz.
Proof.
  intros val o n sz Hwv Hsz [Hn Hb].
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:E; [| contradiction].
  destruct Hb as [H1 H2].
  pose proof (size_from_validity_bounds val sz vmin vmax Hwv Hsz E). lia.
Qed.

Lemma valid_access_not_invalid : forall val o n,
  valid_access val o n -> val <> VInvalid.
Proof. intros val o n [_ Hb] E. subst. simpl in Hb. exact Hb. Qed.

Lemma wf_env_validity : forall env b, wf_env env -> 0 <= b -> wf_validity (env_validity env b).
Proof. intros env b Henv Hb. destruct (Henv b Hb) as [H _]. exact H. Qed.

(** Concrete state agreement outside a set of bases. *)
Definition cs_agree_outside (P : base_id -> Prop) (cs cs' : cstate) : Prop :=
  forall b, ~ P b -> cs_live cs' b = cs_live cs b /\ forall p, cs_mem cs' b p = cs_mem cs b p.

Definition cs_agree_except (cs cs' : cstate) (b : base_id) : Prop :=
  cs_agree_outside (fun b' => b' = b) cs cs'.

Lemma cs_set_mem_agree : forall cs b M, cs_agree_except cs (cs_set_mem cs b M) b.
Proof.
  intros cs b M b' Hne. simpl. split; [reflexivity |].
  intros p. destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Lemma cs_set_mem_same : forall cs b M, cs_mem (cs_set_mem cs b M) b = M.
Proof. intros. simpl. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma cs_set_mem_live : forall cs b M b', cs_live (cs_set_mem cs b M) b' = cs_live cs b'.
Proof. reflexivity. Qed.

Theorem gamma_model_ext : forall env le st cs cs',
  (forall b, cs_live cs' b = cs_live cs b) ->
  (forall b p, cs_mem cs' b p = cs_mem cs b p) ->
  gamma_model env le st cs -> gamma_model env le st cs'.
Proof.
  intros env le [| | m] cs cs' Hl Hm Hg; simpl in *; try exact Hg.
  intros b Hb. rewrite Hl. eapply gamma_base_ext; [| apply Hg; exact Hb].
  intros p. symmetry. apply Hm.
Qed.

Lemma live_lookup : forall env le m cs b,
  gamma_model env le (MMap m) cs -> 0 <= b -> cs_live cs b = true ->
  bi_validity (env b) <> VInvalid ->
  exists om, find_or_default env b m = Value om /\ gamma_offsetmap le om (cs_mem cs b).
Proof.
  intros env le m cs b Hg Hb Hl Hv. specialize (Hg b Hb). rewrite Hl in Hg.
  exact (gamma_base_live le (env b) _ _ Hv Hg).
Qed.

(** Joins of value lists. *)
Definition vou_join_list (l : list v_or_uninit) : v_or_uninit :=
  fold_right vou_join vou_bottom l.

Lemma vou_join_list_wf : forall l, Forall wf_vou l -> wf_vou (vou_join_list l).
Proof.
  intros l H. induction H as [| x l Hx Hl IH]; simpl; [exact vou_bottom_wf |].
  apply vou_join_wf; assumption.
Qed.

Lemma vou_join_list_sound : forall le w l v cw,
  0 < w -> Forall wf_vou l -> In v l -> gamma_v le w v cw ->
  gamma_v le w (vou_join_list l) cw.
Proof.
  intros le w l v cw Hw Hf. induction Hf as [| x l Hx Hl IH]; simpl; [contradiction |].
  intros [E | Hin] Hg.
  - subst. apply vou_join_sound_l; try assumption. apply vou_join_list_wf. exact Hl.
  - apply vou_join_sound_r; try assumption; [apply vou_join_list_wf; exact Hl |].
    apply IH; assumption.
Qed.

Lemma vou_join_list_sound_conflated : forall le w l v cw,
  0 < w -> Forall wf_vou l -> In v l -> gamma_v_conflated le w v cw ->
  gamma_v_conflated le w (vou_join_list l) cw.
Proof.
  intros le w l v cw Hw Hf. induction Hf as [| x l Hx Hl IH]; simpl; [contradiction |].
  intros [E | Hin] Hg.
  - subst. apply vou_join_sound_conflated_l; try assumption. apply vou_join_list_wf. exact Hl.
  - apply vou_join_sound_conflated_r; try assumption; [apply vou_join_list_wf; exact Hl |].
    apply IH; assumption.
Qed.

Lemma gamma_v_top : forall le w cw, gamma_v le w vou_top cw.
Proof.
  intros le w cw. unfold gamma_v. simpl. intros k _.
  destruct (cw k); simpl; reflexivity || exact I.
Qed.

Lemma gamma_v_conflated_of : forall le w v cw,
  gamma_v le w v cw -> gamma_v_conflated le w v cw.
Proof. intros. right. right. assumption. Qed.

Lemma gamma_v_conflated_all_bits : forall le w v cw,
  cword_all_bits w cw -> gamma_v_conflated le w v cw -> gamma_v le w v cw.
Proof.
  intros le w v cw Hall [[[k [Hk E]] _] | [[[k [Hk E]] _] | H]]; try exact H;
    destruct (Hall k Hk) as [bt Eb]; congruence.
Qed.

Lemma gamma_v_isotropic_bit : forall le w v cw k,
  vou_is_isotropic v = true -> gamma_v le w v cw -> 0 <= k < w -> gamma_bit v (cw k).
Proof.
  unfold vou_is_isotropic, gamma_v. intros le w v cw k Hi Hg Hk.
  destruct (vou_val v); try discriminate; apply Hg; exact Hk.
Qed.

Lemma om_create_isotropic_size : forall size v,
  0 <= size -> om_size (om_create_isotropic size v) = size.
Proof.
  intros size v Hs. unfold om_create_isotropic, om_size.
  destruct (Z.leb_spec size 0); simpl; lia.
Qed.

Lemma om_empty_size : om_size om_empty = 0.
Proof. reflexivity. Qed.

(** Joins of optional offsetmaps of a common size. *)
Definition ob_join (a b : or_bottom offsetmap) : or_bottom offsetmap :=
  match a, b with
  | Bottom, x => x
  | x, Bottom => x
  | Value x, Value y => Value (om_join x y)
  end.

Definition ob_join_list (l : list (or_bottom offsetmap)) : or_bottom offsetmap :=
  fold_right ob_join Bottom l.

Definition ob_ok (n : Z) (x : or_bottom offsetmap) : Prop :=
  match x with
  | Bottom => True
  | Value om => wf_offsetmap om /\ om_size om = n
  end.

Lemma ob_join_ok : forall n a b, ob_ok n a -> ob_ok n b -> ob_ok n (ob_join a b).
Proof.
  intros n [| x] [| y] Ha Hb; simpl in *; try assumption.
  destruct Ha as [Hx Sx]; destruct Hb as [Hy Sy].
  split; [apply om_join_wf; try assumption; lia | rewrite om_join_size; try assumption; lia].
Qed.

Lemma ob_join_list_ok : forall n l, Forall (ob_ok n) l -> ob_ok n (ob_join_list l).
Proof.
  intros n l H. induction H as [| x l Hx Hl IH]; simpl; [exact I |].
  apply ob_join_ok; assumption.
Qed.

Lemma ob_join_sound_l : forall le n a b M,
  ob_ok n (Value a) -> ob_ok n b -> gamma_offsetmap le a M ->
  exists r, ob_join (Value a) b = Value r /\ gamma_offsetmap le r M.
Proof.
  intros le n a [| y] M [Ha Sa] Hb Hg; simpl.
  - exists a. split; [reflexivity | exact Hg].
  - destruct Hb as [Hy Sy]. eexists; split; [reflexivity |].
    apply om_join_sound_l; try assumption; lia.
Qed.

Lemma ob_join_sound_r : forall le n a b M,
  ob_ok n a -> ob_ok n (Value b) -> gamma_offsetmap le b M ->
  exists r, ob_join a (Value b) = Value r /\ gamma_offsetmap le r M.
Proof.
  intros le n [| x] b M Ha [Hb Sb] Hg; simpl.
  - exists b. split; [reflexivity | exact Hg].
  - destruct Ha as [Hx Sx]. eexists; split; [reflexivity |].
    apply om_join_sound_r; try assumption; lia.
Qed.

Lemma ob_join_list_sound : forall le n l om M,
  Forall (ob_ok n) l -> In (Value om) l -> gamma_offsetmap le om M ->
  exists r, ob_join_list l = Value r /\ gamma_offsetmap le r M.
Proof.
  intros le n l om M H. induction H as [| x l Hx Hl IH]; simpl; [contradiction |].
  intros [E | Hin] Hg.
  - subst. apply (ob_join_sound_l le n om (ob_join_list l) M Hx); [| exact Hg].
    apply ob_join_list_ok. exact Hl.
  - destruct (IH Hin Hg) as [r [Er Gr]]. rewrite Er.
    apply (ob_join_sound_r le n x r M Hx); [| exact Gr].
    pose proof (ob_join_list_ok n l Hl) as Hok. rewrite Er in Hok. exact Hok.
Qed.

(** ========================================================================= *)
(** Section 3: Lookups of bases                                               *)
(** ========================================================================= *)

Inductive base_lookup : Type :=
| BLBottom
| BLTop
| BLValue (om : offsetmap)
| BLUnbound.

Definition m_find_base (b : base_id) (st : model) : base_lookup :=
  match st with
  | MBottom => BLBottom
  | MTop => BLTop
  | MMap m => match am_find b m with Some om => BLValue om | None => BLUnbound end
  end.

Definition m_find_base_or_default (env : model_env) (b : base_id) (st : model) : base_lookup :=
  match st with
  | MBottom => BLBottom
  | MTop => BLTop
  | MMap m =>
      match find_or_default env b m with
      | Value om => BLValue om
      | Bottom => BLBottom
      end
  end.

Theorem m_find_base_wf : forall env b st om,
  wf_model env st -> m_find_base b st = BLValue om -> wf_binding env b om.
Proof.
  intros env b [| | m] om Hwf H; simpl in H; try discriminate.
  destruct (am_find b m) eqn:E; inversion H; subst.
  eapply wf_mmap_find; eassumption.
Qed.

Theorem m_find_base_or_default_wf : forall env b st om,
  wf_model env st -> m_find_base_or_default env b st = BLValue om ->
  wf_offsetmap om /\ size_from_validity (bi_validity (env b)) = Value (om_size om).
Proof.
  intros env b [| | m] om Hwf H; simpl in H; try discriminate.
  destruct (find_or_default env b m) eqn:E; inversion H; subst.
  eapply fod_wf; eassumption.
Qed.

Theorem m_find_base_or_default_sound : forall env le b st cs,
  gamma_model env le st cs -> 0 <= b -> cs_live cs b = true ->
  bi_validity (env b) <> VInvalid ->
  match m_find_base_or_default env b st with
  | BLValue om => gamma_offsetmap le om (cs_mem cs b)
  | BLTop => True
  | BLBottom | BLUnbound => False
  end.
Proof.
  intros env le b [| | m] cs Hg Hb Hl Hv; simpl in *; try exact Hg; try exact I.
  destruct (live_lookup env le m cs b Hg Hb Hl Hv) as [om [E G]]. rewrite E. exact G.
Qed.

Theorem m_find_base_sound : forall env le b st cs om,
  gamma_model env le st cs -> 0 <= b -> cs_live cs b = true ->
  m_find_base b st = BLValue om ->
  bi_validity (env b) <> VInvalid ->
  gamma_offsetmap le om (cs_mem cs b).
Proof.
  intros env le b [| | m] cs om Hg Hb Hl H Hv; simpl in *; try discriminate.
  destruct (am_find b m) as [o |] eqn:E; inversion H; subst.
  destruct (live_lookup env le m cs b Hg Hb Hl Hv) as [om' [E' G]].
  unfold find_or_default in E'. rewrite E in E'. inversion E'; subst. exact G.
Qed.

(** ========================================================================= *)
(** Section 4: Constants and predicates                                       *)
(** ========================================================================= *)

Theorem m_bottom_wf : forall env, wf_model env m_bottom.
Proof. intros. exact I. Qed.

Theorem m_top_wf : forall env, wf_model env m_top.
Proof. intros. exact I. Qed.

Theorem m_empty_wf : forall env, wf_model env m_empty.
Proof. intros. split; [exact I | constructor]. Qed.

Theorem m_bottom_empty : forall env le cs, ~ gamma_model env le m_bottom cs.
Proof. intros env le cs H. exact H. Qed.

Theorem m_top_sound : forall env le cs, gamma_model env le m_top cs.
Proof. intros. exact I. Qed.

Theorem m_empty_gamma : forall env le cs,
  gamma_model env le m_empty cs <->
  forall b, 0 <= b ->
    gamma_base le (env b) (default_offsetmap (env b)) (cs_live cs b) (cs_mem cs b).
Proof. intros. simpl. unfold find_or_default. simpl. tauto. Qed.

Theorem m_is_reachable_sound : forall env le st cs,
  m_is_reachable st = false -> ~ gamma_model env le st cs.
Proof. intros env le [| | m] cs H; simpl in *; try discriminate. intros G. exact G. Qed.

Theorem m_is_top_spec : forall st, m_is_top st = true <-> st = MTop.
Proof. intros [| | m]; simpl; split; congruence. Qed.

Theorem m_is_empty_spec : forall st, m_is_empty st = true <-> st = MMap [].
Proof.
  intros [| | [| x l]]; simpl; split; congruence.
Qed.

(** ========================================================================= *)
(** Section 5: Join and widen                                                 *)
(** ========================================================================= *)

Definition mm_combine (env : model_env) (f : offsetmap -> offsetmap -> offsetmap)
  (m1 m2 : list (base_id * offsetmap)) : list (base_id * offsetmap) :=
  am_merge (fun _ o1 o2 => Some (f o1 o2))
    (fun b o1 => match default_offsetmap (env b) with
                 | Value d => Some (f o1 d)
                 | Bottom => Some o1
                 end)
    (fun b o2 => match default_offsetmap (env b) with
                 | Value d => Some (f d o2)
                 | Bottom => Some o2
                 end) m1 m2.

Lemma mm_combine_sorted : forall env f m1 m2,
  sorted_keys m1 -> sorted_keys m2 -> sorted_keys (mm_combine env f m1 m2).
Proof. intros. unfold mm_combine. apply am_merge_sorted; assumption. Qed.

Lemma mm_combine_find : forall env f m1 m2 b,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find b (mm_combine env f m1 m2) =
  match am_find b m1, am_find b m2 with
  | Some o1, Some o2 => Some (f o1 o2)
  | Some o1, None =>
      Some (match default_offsetmap (env b) with Value d => f o1 d | Bottom => o1 end)
  | None, Some o2 =>
      Some (match default_offsetmap (env b) with Value d => f d o2 | Bottom => o2 end)
  | None, None => None
  end.
Proof.
  intros env f m1 m2 b Hs1 Hs2. unfold mm_combine. rewrite am_find_merge by assumption.
  destruct (am_find b m1), (am_find b m2); simpl; try reflexivity;
    destruct (default_offsetmap (env b)); reflexivity.
Qed.

Definition op_laws (f : offsetmap -> offsetmap -> offsetmap) : Prop :=
  (forall o1 o2, wf_offsetmap o1 -> wf_offsetmap o2 -> om_size o1 = om_size o2 ->
     wf_offsetmap (f o1 o2) /\ om_size (f o1 o2) = om_size o1) /\
  (forall le o1 o2 M, wf_offsetmap o1 -> wf_offsetmap o2 -> om_size o1 = om_size o2 ->
     gamma_offsetmap le o1 M -> gamma_offsetmap le (f o1 o2) M) /\
  (forall le o1 o2 M, wf_offsetmap o1 -> wf_offsetmap o2 -> om_size o1 = om_size o2 ->
     gamma_offsetmap le o2 M -> gamma_offsetmap le (f o1 o2) M).

Lemma om_join_laws : op_laws om_join.
Proof.
  split; [| split].
  - intros. split; [apply om_join_wf | apply om_join_size]; assumption.
  - intros. apply om_join_sound_l; assumption.
  - intros. apply om_join_sound_r; assumption.
Qed.

Lemma om_widen_laws : op_laws om_widen.
Proof.
  split; [| split].
  - intros. split; [apply om_widen_wf | apply om_widen_size]; assumption.
  - intros. apply om_widen_sound_l; assumption.
  - intros. apply om_widen_sound_r; assumption.
Qed.

Lemma size_eq_of : forall val a b,
  size_from_validity val = Value a -> size_from_validity val = Value b -> a = b.
Proof. intros val a b H1 H2. rewrite H1 in H2. inversion H2. reflexivity. Qed.

Lemma mm_combine_wf : forall env f m1 m2,
  op_laws f -> wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  wf_model env (MMap (mm_combine env f m1 m2)).
Proof.
  intros env f m1 m2 [Hf _] Hw1 Hw2.
  pose proof (wf_mmap_sorted _ _ Hw1) as Hs1. pose proof (wf_mmap_sorted _ _ Hw2) as Hs2.
  apply wf_mmap_intro; [apply mm_combine_sorted; assumption |].
  intros b om H. rewrite mm_combine_find in H by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2;
    try discriminate; inversion H; subst; clear H.
  - destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (Hb & Hwo1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & Hz2).
    pose proof (size_eq_of _ _ _ Hz1 Hz2) as Heq.
    destruct (Hf o1 o2 Hwo1 Hwo2 Heq) as [Hw Hz].
    split; [exact Hb | split; [exact Hw | rewrite Hz; exact Hz1]].
  - destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (Hb & Hwo1 & Hz1).
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [split; auto |].
    destruct (default_wf_size _ _ Ed) as [Hwd Hzd].
    pose proof (size_eq_of _ _ _ Hz1 Hzd) as Heq.
    destruct (Hf o1 d Hwo1 Hwd Heq) as [Hw Hz].
    split; [exact Hb | split; [exact Hw | rewrite Hz; exact Hz1]].
  - destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (Hb & Hwo2 & Hz2).
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [split; auto |].
    destruct (default_wf_size _ _ Ed) as [Hwd Hzd].
    pose proof (size_eq_of _ _ _ Hzd Hz2) as Heq.
    destruct (Hf d o2 Hwd Hwo2 Heq) as [Hw Hz].
    split; [exact Hb | split; [exact Hw | rewrite Hz; exact Hzd]].
Qed.

Lemma mm_combine_sound_l : forall env le f m1 m2 cs,
  op_laws f -> wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  gamma_model env le (MMap m1) cs ->
  gamma_model env le (MMap (mm_combine env f m1 m2)) cs.
Proof.
  intros env le f m1 m2 cs [_ [Hl _]] Hw1 Hw2 Hg b Hb.
  pose proof (wf_mmap_sorted _ _ Hw1) as Hs1. pose proof (wf_mmap_sorted _ _ Hw2) as Hs2.
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
  unfold find_or_default in *. rewrite mm_combine_find by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2.
  - inversion E; subst om. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & Hz2).
    apply Hl; try assumption. exact (size_eq_of _ _ _ Hz1 Hz2).
  - inversion E; subst om. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & Hz1).
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [exact G |].
    destruct (default_wf_size _ _ Ed) as [Hwd Hzd].
    apply Hl; try assumption. exact (size_eq_of _ _ _ Hz1 Hzd).
  - rewrite E. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & Hz2).
    destruct (default_wf_size _ _ E) as [Hwd Hzd].
    apply Hl; try assumption. exact (size_eq_of _ _ _ Hzd Hz2).
  - exists om. split; [exact E | exact G].
Qed.

Lemma mm_combine_sound_r : forall env le f m1 m2 cs,
  op_laws f -> wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  gamma_model env le (MMap m2) cs ->
  gamma_model env le (MMap (mm_combine env f m1 m2)) cs.
Proof.
  intros env le f m1 m2 cs [_ [_ Hr]] Hw1 Hw2 Hg b Hb.
  pose proof (wf_mmap_sorted _ _ Hw1) as Hs1. pose proof (wf_mmap_sorted _ _ Hw2) as Hs2.
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
  unfold find_or_default in *. rewrite mm_combine_find by assumption.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2.
  - inversion E; subst om. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & Hz1).
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & Hz2).
    apply Hr; try assumption. exact (size_eq_of _ _ _ Hz1 Hz2).
  - rewrite E. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & Hz1).
    destruct (default_wf_size _ _ E) as [Hwd Hzd].
    apply Hr; try assumption. exact (size_eq_of _ _ _ Hz1 Hzd).
  - inversion E; subst om. eexists; split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & Hz2).
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [exact G |].
    destruct (default_wf_size _ _ Ed) as [Hwd Hzd].
    apply Hr; try assumption. exact (size_eq_of _ _ _ Hzd Hz2).
  - exists om. split; [exact E | exact G].
Qed.

Definition m_join (env : model_env) (st1 st2 : model) : model :=
  match st1, st2 with
  | MBottom, _ => st2
  | _, MBottom => st1
  | MTop, _ => MTop
  | _, MTop => MTop
  | MMap m1, MMap m2 => MMap (mm_combine env om_join m1 m2)
  end.

(** Total widening: no [is_included st1 st2] precondition. *)
Definition m_widen (env : model_env) (st1 st2 : model) : model :=
  match st1, st2 with
  | MBottom, _ => st2
  | _, MBottom => st1
  | MTop, _ => MTop
  | _, MTop => MTop
  | MMap m1, MMap m2 => MMap (mm_combine env om_widen m1 m2)
  end.

Lemma lat_wf_gen : forall env f st1 st2,
  op_laws f -> wf_model env st1 -> wf_model env st2 ->
  wf_model env (match st1, st2 with
                | MBottom, _ => st2
                | _, MBottom => st1
                | MTop, _ => MTop
                | _, MTop => MTop
                | MMap m1, MMap m2 => MMap (mm_combine env f m1 m2)
                end).
Proof.
  intros env f [| | m1] [| | m2] Hf H1 H2; simpl; try exact I; try assumption.
  apply mm_combine_wf; assumption.
Qed.

Lemma lat_sound_l_gen : forall env le f st1 st2 cs,
  op_laws f -> wf_model env st1 -> wf_model env st2 -> gamma_model env le st1 cs ->
  gamma_model env le (match st1, st2 with
                      | MBottom, _ => st2
                      | _, MBottom => st1
                      | MTop, _ => MTop
                      | _, MTop => MTop
                      | MMap m1, MMap m2 => MMap (mm_combine env f m1 m2)
                      end) cs.
Proof.
  intros env le f [| | m1] [| | m2] cs Hf H1 H2 Hg; simpl in *; try contradiction;
    try exact I; try exact Hg.
  apply mm_combine_sound_l; assumption.
Qed.

Lemma lat_sound_r_gen : forall env le f st1 st2 cs,
  op_laws f -> wf_model env st1 -> wf_model env st2 -> gamma_model env le st2 cs ->
  gamma_model env le (match st1, st2 with
                      | MBottom, _ => st2
                      | _, MBottom => st1
                      | MTop, _ => MTop
                      | _, MTop => MTop
                      | MMap m1, MMap m2 => MMap (mm_combine env f m1 m2)
                      end) cs.
Proof.
  intros env le f [| | m1] [| | m2] cs Hf H1 H2 Hg; simpl in *; try contradiction;
    try exact I; try exact Hg.
  apply mm_combine_sound_r; assumption.
Qed.

Theorem m_join_wf : forall env st1 st2,
  wf_model env st1 -> wf_model env st2 -> wf_model env (m_join env st1 st2).
Proof. intros. apply (lat_wf_gen env om_join); [exact om_join_laws | assumption | assumption]. Qed.

Theorem m_join_sound_l : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  gamma_model env le st1 cs -> gamma_model env le (m_join env st1 st2) cs.
Proof. intros. apply (lat_sound_l_gen env le om_join); [exact om_join_laws | assumption..]. Qed.

Theorem m_join_sound_r : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  gamma_model env le st2 cs -> gamma_model env le (m_join env st1 st2) cs.
Proof. intros. apply (lat_sound_r_gen env le om_join); [exact om_join_laws | assumption..]. Qed.

Theorem m_widen_wf : forall env st1 st2,
  wf_model env st1 -> wf_model env st2 -> wf_model env (m_widen env st1 st2).
Proof. intros. apply (lat_wf_gen env om_widen); [exact om_widen_laws | assumption | assumption]. Qed.

Theorem m_widen_sound_l : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  gamma_model env le st1 cs -> gamma_model env le (m_widen env st1 st2) cs.
Proof. intros. apply (lat_sound_l_gen env le om_widen); [exact om_widen_laws | assumption..]. Qed.

Theorem m_widen_sound_r : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  gamma_model env le st2 cs -> gamma_model env le (m_widen env st1 st2) cs.
Proof. intros. apply (lat_sound_r_gen env le om_widen); [exact om_widen_laws | assumption..]. Qed.

(** ========================================================================= *)
(** Section 6: Inclusion                                                      *)
(** ========================================================================= *)

Definition incl_left (env : model_env) (b : base_id) (o1 : offsetmap) : bool :=
  match default_offsetmap (env b) with
  | Value d => om_is_included o1 d
  | Bottom => false
  end.

Definition incl_right (env : model_env) (b : base_id) (o2 : offsetmap) : bool :=
  match default_offsetmap (env b) with
  | Value d => om_is_included d o2
  | Bottom => false
  end.

Definition m_is_included (env : model_env) (st1 st2 : model) : bool :=
  match st1, st2 with
  | MBottom, _ => true
  | _, MBottom => false
  | _, MTop => true
  | MTop, _ => false
  | MMap m1, MMap m2 =>
      am_forall2 (fun _ o1 o2 => om_is_included o1 o2) (incl_left env) (incl_right env) m1 m2
  end.

Theorem m_is_included_sound : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  m_is_included env st1 st2 = true ->
  gamma_model env le st1 cs -> gamma_model env le st2 cs.
Proof.
  intros env le [| | m1] [| | m2] cs Hw1 Hw2 Hi Hg; simpl in *;
    try contradiction; try discriminate; try exact I.
  pose proof (wf_mmap_sorted _ _ Hw1) as Hs1. pose proof (wf_mmap_sorted _ _ Hw2) as Hs2.
  rewrite am_forall2_spec in Hi by assumption.
  intros b Hb. specialize (Hi b).
  refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
  unfold find_or_default in *. unfold forall2_prop, incl_left, incl_right in Hi.
  destruct (am_find b m1) as [o1 |] eqn:E1, (am_find b m2) as [o2 |] eqn:E2;
    cbv beta in Hi.
  - inversion E; subst om. exists o2. split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & _).
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & _).
    exact (om_is_included_sound le o1 o2 _ Hwo1 Hwo2 Hi G).
  - inversion E; subst om.
    destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (_ & Hwo1 & _).
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    destruct (default_wf_size _ _ Ed) as [Hwd _].
    exists d. split; [reflexivity |]. exact (om_is_included_sound le o1 d _ Hwo1 Hwd Hi G).
  - rewrite E in Hi. exists o2. split; [reflexivity |].
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (_ & Hwo2 & _).
    destruct (default_wf_size _ _ E) as [Hwd _].
    exact (om_is_included_sound le om o2 _ Hwd Hwo2 Hi G).
  - exists om. split; [exact E | exact G].
Qed.

Theorem m_is_included_refl : forall env st,
  wf_model env st -> m_is_included env st st = true.
Proof.
  intros env [| | m] Hw; simpl; try reflexivity.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply am_forall2_spec; try assumption.
  intros b. unfold forall2_prop.
  destruct (am_find b m) as [o |] eqn:E; [| exact I].
  apply om_is_included_refl. destruct (wf_mmap_find _ _ _ _ Hw E) as (_ & H & _). exact H.
Qed.

(** ========================================================================= *)
(** Section 7: Narrow                                                         *)
(** ========================================================================= *)

Definition narrow_pass (env : model_env) (le : bool) (m1 m2 : list (base_id * offsetmap))
  : list (base_id * or_bottom offsetmap) :=
  am_merge (fun _ o1 o2 => Some (om_narrow_reinterpret le o1 o2))
    (fun b o1 => Some (match default_offsetmap (env b) with
                       | Value d => om_narrow_reinterpret le o1 d
                       | Bottom => Value o1
                       end))
    (fun b o2 => Some (match default_offsetmap (env b) with
                       | Value d => om_narrow_reinterpret le d o2
                       | Bottom => Value o2
                       end)) m1 m2.

Definition narrow_collapses (env : model_env) (r : list (base_id * or_bottom offsetmap)) : bool :=
  existsb (fun kv => match snd kv with
                     | Bottom => bi_is_static (env (fst kv))
                     | Value _ => false
                     end) r.

Definition narrow_values (r : list (base_id * or_bottom offsetmap)) : list (base_id * offsetmap) :=
  am_filter_map (fun _ x => match x with Value om => Some om | Bottom => None end) r.

(** [Make_Narrow]: per base [om_narrow_reinterpret]; a Bottom on a static base
    makes the whole state Bottom; a Bottom on any other base drops its binding
    (the base is then dead, or invalid). *)
Definition m_narrow (env : model_env) (le : bool) (st1 st2 : model) : model :=
  match st1, st2 with
  | MBottom, _ => MBottom
  | _, MBottom => MBottom
  | MTop, _ => st2
  | _, MTop => st1
  | MMap m1, MMap m2 =>
      let r := narrow_pass env le m1 m2 in
      if narrow_collapses env r then MBottom else MMap (narrow_values r)
  end.

Lemma narrow_pass_sorted : forall env le m1 m2,
  sorted_keys m1 -> sorted_keys m2 -> sorted_keys (narrow_pass env le m1 m2).
Proof. intros. unfold narrow_pass. apply am_merge_sorted; assumption. Qed.

Definition narrow_base (le : bool) (ob1 ob2 : or_bottom offsetmap) : or_bottom offsetmap :=
  match ob1, ob2 with
  | Value o1, Value o2 => om_narrow_reinterpret le o1 o2
  | Value o1, Bottom => Value o1
  | Bottom, Value o2 => Value o2
  | Bottom, Bottom => Bottom
  end.

(** The narrowed result of a base, as a function of both find_or_default. *)
Lemma narrow_pass_find : forall env le m1 m2 b,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find b (narrow_pass env le m1 m2) =
  match am_find b m1, am_find b m2 with
  | None, None => None
  | _, _ => Some (narrow_base le (find_or_default env b m1) (find_or_default env b m2))
  end.
Proof.
  intros env le m1 m2 b Hs1 Hs2. unfold narrow_pass, narrow_base, find_or_default.
  rewrite am_find_merge by assumption.
  destruct (am_find b m1), (am_find b m2); simpl; try reflexivity;
    destruct (default_offsetmap (env b)); reflexivity.
Qed.

Lemma narrow_values_fod : forall env le m1 m2 b,
  sorted_keys m1 -> sorted_keys m2 ->
  find_or_default env b (narrow_values (narrow_pass env le m1 m2)) =
  match am_find b m1, am_find b m2 with
  | None, None => default_offsetmap (env b)
  | _, _ =>
      match narrow_base le (find_or_default env b m1) (find_or_default env b m2) with
      | Value om => Value om
      | Bottom => default_offsetmap (env b)
      end
  end.
Proof.
  intros env le m1 m2 b Hs1 Hs2.
  unfold find_or_default at 1. unfold narrow_values.
  rewrite am_find_filter_map by (apply narrow_pass_sorted; assumption).
  rewrite narrow_pass_find by assumption.
  destruct (am_find b m1), (am_find b m2); try reflexivity;
    destruct (narrow_base le _ _); reflexivity.
Qed.

Lemma narrow_both_sound : forall env le m1 m2 cs b,
  wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  gamma_model env le (MMap m1) cs -> gamma_model env le (MMap m2) cs ->
  0 <= b -> cs_live cs b = true -> bi_validity (env b) <> VInvalid ->
  exists om,
    narrow_base le (find_or_default env b m1) (find_or_default env b m2) = Value om /\
    gamma_offsetmap le om (cs_mem cs b).
Proof.
  intros env le m1 m2 cs b Hw1 Hw2 Hg1 Hg2 Hb Hl Hv.
  destruct (live_lookup env le m1 cs b Hg1 Hb Hl Hv) as [o1 [E1 G1]].
  destruct (live_lookup env le m2 cs b Hg2 Hb Hl Hv) as [o2 [E2 G2]].
  rewrite E1, E2. unfold narrow_base.
  destruct (fod_wf _ _ _ _ Hw1 E1) as [Hwo1 Hz1].
  destruct (fod_wf _ _ _ _ Hw2 E2) as [Hwo2 Hz2].
  apply om_narrow_reinterpret_sound; try assumption. exact (size_eq_of _ _ _ Hz1 Hz2).
Qed.

Lemma narrow_key_nonneg : forall env le m1 m2 b x,
  wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  am_find b (narrow_pass env le m1 m2) = Some x -> 0 <= b.
Proof.
  intros env le m1 m2 b x Hw1 Hw2 H.
  rewrite narrow_pass_find in H by (apply wf_mmap_sorted with env; assumption).
  destruct (am_find b m1) as [o1 |] eqn:E1.
  - destruct (wf_mmap_find _ _ _ _ Hw1 E1) as (Hb & _). exact Hb.
  - destruct (am_find b m2) as [o2 |] eqn:E2; [| discriminate].
    destruct (wf_mmap_find _ _ _ _ Hw2 E2) as (Hb & _). exact Hb.
Qed.

Theorem m_narrow_wf : forall env le st1 st2,
  wf_model env st1 -> wf_model env st2 -> wf_model env (m_narrow env le st1 st2).
Proof.
  intros env le [| | m1] [| | m2] H1 H2; simpl; try exact I; try assumption.
  destruct (narrow_collapses env (narrow_pass env le m1 m2)); [exact I |].
  pose proof (wf_mmap_sorted _ _ H1) as Hs1. pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  pose proof (narrow_pass_sorted env le m1 m2 Hs1 Hs2) as Hsr.
  apply wf_mmap_intro; [apply am_filter_map_sorted; exact Hsr |].
  intros b om H. unfold narrow_values in H. rewrite am_find_filter_map in H by exact Hsr.
  destruct (am_find b (narrow_pass env le m1 m2)) as [x |] eqn:Ex; [| discriminate].
  destruct x as [| o]; inversion H; subst o. clear H.
  pose proof (narrow_key_nonneg env le m1 m2 b _ H1 H2 Ex) as Hb.
  rewrite narrow_pass_find in Ex by assumption.
  assert (Hnb : narrow_base le (find_or_default env b m1) (find_or_default env b m2) = Value om).
  { destruct (am_find b m1), (am_find b m2); try discriminate; inversion Ex; reflexivity. }
  clear Ex. unfold narrow_base in Hnb.
  destruct (find_or_default env b m1) as [| o1] eqn:F1;
    destruct (find_or_default env b m2) as [| o2] eqn:F2; try discriminate.
  - inversion Hnb; subst om. destruct (fod_wf _ _ _ _ H2 F2) as [Hw Hz].
    split; [exact Hb | split; [exact Hw | exact Hz]].
  - inversion Hnb; subst om. destruct (fod_wf _ _ _ _ H1 F1) as [Hw Hz].
    split; [exact Hb | split; [exact Hw | exact Hz]].
  - destruct (fod_wf _ _ _ _ H1 F1) as [Hw1 Hz1].
    destruct (fod_wf _ _ _ _ H2 F2) as [Hw2 Hz2].
    split; [exact Hb | split;
      [eapply om_narrow_reinterpret_wf; [exact Hw1 | exact Hw2 | exact Hnb]
      | rewrite (om_narrow_reinterpret_size le o1 o2 om Hw1 Hw2 Hnb); exact Hz1]].
Qed.

Theorem m_narrow_sound : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  gamma_model env le st1 cs -> gamma_model env le st2 cs ->
  gamma_model env le (m_narrow env le st1 st2) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg1 Hg2; simpl in *;
    try contradiction; try exact I; try exact Hg1; try exact Hg2.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1. pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  pose proof (narrow_pass_sorted env le m1 m2 Hs1 Hs2) as Hsr.
  destruct (narrow_collapses env (narrow_pass env le m1 m2)) eqn:Ec.
  - unfold narrow_collapses in Ec. apply existsb_exists in Ec.
    destruct Ec as [[b x] [Hin Hx]]. simpl in Hx.
    destruct x as [| om]; [| discriminate].
    apply (am_find_In _ _ _ _ Hsr) in Hin.
    pose proof (narrow_key_nonneg env le m1 m2 b _ H1 H2 Hin) as Hb.
    pose proof (gamma_base_static_live _ _ _ _ _ Hx (Hg1 b Hb)) as Hl.
    destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl
                (bi_is_static_valid _ Hx)) as [om [E _]].
    rewrite narrow_pass_find in Hin by assumption.
    destruct (am_find b m1), (am_find b m2); try discriminate;
      inversion Hin as [Hin']; congruence.
  - intros b Hb.
    destruct (bi_validity (env b)) eqn:Ev.
    + unfold gamma_base. rewrite Ev. exact I.
    + assert (Hv : bi_validity (env b) <> VInvalid) by congruence.
      refine (gamma_base_mono _ _ _ _ _ _ _ (Hg1 b Hb)). intros om E Hl G.
      rewrite narrow_values_fod by assumption.
      destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl Hv) as [om' [E' G']].
      destruct (am_find b m1) eqn:E1, (am_find b m2) eqn:E2;
        try (rewrite E'; exists om'; split; [reflexivity | exact G']).
      unfold find_or_default in E. rewrite E1 in E. exists om. split; assumption.
    + assert (Hv : bi_validity (env b) <> VInvalid) by congruence.
      refine (gamma_base_mono _ _ _ _ _ _ _ (Hg1 b Hb)). intros om E Hl G.
      rewrite narrow_values_fod by assumption.
      destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl Hv) as [om' [E' G']].
      destruct (am_find b m1) eqn:E1, (am_find b m2) eqn:E2;
        try (rewrite E'; exists om'; split; [reflexivity | exact G']).
      unfold find_or_default in E. rewrite E1 in E. exists om. split; assumption.
    + assert (Hv : bi_validity (env b) <> VInvalid) by congruence.
      refine (gamma_base_mono _ _ _ _ _ _ _ (Hg1 b Hb)). intros om E Hl G.
      rewrite narrow_values_fod by assumption.
      destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl Hv) as [om' [E' G']].
      destruct (am_find b m1) eqn:E1, (am_find b m2) eqn:E2;
        try (rewrite E'; exists om'; split; [reflexivity | exact G']).
      unfold find_or_default in E. rewrite E1 in E. exists om. split; assumption.
    + assert (Hv : bi_validity (env b) <> VInvalid) by congruence.
      refine (gamma_base_mono _ _ _ _ _ _ _ (Hg1 b Hb)). intros om E Hl G.
      rewrite narrow_values_fod by assumption.
      destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl Hv) as [om' [E' G']].
      destruct (am_find b m1) eqn:E1, (am_find b m2) eqn:E2;
        try (rewrite E'; exists om'; split; [reflexivity | exact G']).
      unfold find_or_default in E. rewrite E1 in E. exists om. split; assumption.
Qed.

(** Precision facts on narrow: a base whose narrowed offsetmap is Bottom is
    dead in every concrete state of both arguments; if it is not static, the
    result keeps the state and drops the binding (Frama-C instead raises
    [NarrowReturnsBottom] and returns Bottom for the whole state). *)
Theorem m_narrow_bottom_base_dead : forall env le m1 m2 cs b,
  wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  gamma_model env le (MMap m1) cs -> gamma_model env le (MMap m2) cs ->
  0 <= b -> bi_validity (env b) <> VInvalid ->
  narrow_base le (find_or_default env b m1) (find_or_default env b m2) = Bottom ->
  cs_live cs b = false.
Proof.
  intros env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hv Hn.
  destruct (cs_live cs b) eqn:Hl; [| reflexivity].
  destruct (narrow_both_sound env le m1 m2 cs b H1 H2 Hg1 Hg2 Hb Hl Hv) as [om [E _]].
  congruence.
Qed.

Theorem m_narrow_allocated_dropped : forall env le m1 m2 b,
  wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  am_find b m1 <> None ->
  narrow_base le (find_or_default env b m1) (find_or_default env b m2) = Bottom ->
  m_narrow env le (MMap m1) (MMap m2) = MBottom \/
  exists m, m_narrow env le (MMap m1) (MMap m2) = MMap m /\ am_find b m = None.
Proof.
  intros env le m1 m2 b H1 H2 Hb Hn. simpl.
  destruct (narrow_collapses env (narrow_pass env le m1 m2)); [left; reflexivity |].
  right. eexists; split; [reflexivity |].
  pose proof (wf_mmap_sorted _ _ H1) as Hs1. pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  unfold narrow_values. rewrite am_find_filter_map by (apply narrow_pass_sorted; assumption).
  rewrite narrow_pass_find by assumption.
  destruct (am_find b m1); [| congruence].
  rewrite Hn. reflexivity.
Qed.

Theorem m_narrow_static_bottom : forall env le m1 m2 b,
  wf_model env (MMap m1) -> wf_model env (MMap m2) ->
  am_find b m1 <> None -> bi_is_static (env b) = true ->
  narrow_base le (find_or_default env b m1) (find_or_default env b m2) = Bottom ->
  m_narrow env le (MMap m1) (MMap m2) = MBottom.
Proof.
  intros env le m1 m2 b H1 H2 Hb Hs Hn. simpl.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1. pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  assert (Hc : narrow_collapses env (narrow_pass env le m1 m2) = true).
  { unfold narrow_collapses. apply existsb_exists. exists (b, Bottom). split; [| exact Hs].
    apply (am_find_In _ _ _ _ (narrow_pass_sorted env le m1 m2 Hs1 Hs2)).
    rewrite narrow_pass_find by assumption.
    destruct (am_find b m1); [| congruence]. rewrite Hn. reflexivity. }
  rewrite Hc. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 8: Merge and per-base frame operations                            *)
(** ========================================================================= *)

Lemma fod_not_invalid : forall env m b om,
  find_or_default env b m = Value om -> wf_model env (MMap m) ->
  bi_validity (env b) <> VInvalid.
Proof.
  intros env m b om H Hw E. destruct (fod_wf _ _ _ _ Hw H) as [_ Hz].
  rewrite E in Hz. discriminate.
Qed.

Lemma gamma_base_agree : forall le bi ob cs cs' b,
  cs_live cs' b = cs_live cs b -> (forall p, cs_mem cs' b p = cs_mem cs b p) ->
  gamma_base le bi ob (cs_live cs b) (cs_mem cs b) ->
  gamma_base le bi ob (cs_live cs' b) (cs_mem cs' b).
Proof.
  intros le bi ob cs cs' b Hl Hm Hg. rewrite Hl.
  eapply gamma_base_ext; [| exact Hg]. intros p. symmetry. apply Hm.
Qed.

(** [Lmap.merge ~into t]: [t]'s bindings override [into]'s.  Frama-C returns
    [t] whenever one side is Bottom or Top; we return Bottom if either side is
    Bottom and Top if either side is Top (sound). *)
Definition m_merge (into t : model) : model :=
  match into, t with
  | MBottom, _ => MBottom
  | _, MBottom => MBottom
  | MTop, _ => MTop
  | _, MTop => MTop
  | MMap m1, MMap m2 =>
      MMap (am_merge (fun _ _ o2 => Some o2) (fun _ o1 => Some o1) (fun _ o2 => Some o2) m1 m2)
  end.

Lemma merge_find : forall (m1 m2 : list (base_id * offsetmap)) b,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find b (am_merge (fun _ _ o2 => Some o2) (fun _ o1 => Some o1) (fun _ o2 => Some o2) m1 m2) =
  match am_find b m2 with Some o => Some o | None => am_find b m1 end.
Proof.
  intros m1 m2 b Hs1 Hs2. rewrite am_find_merge by assumption.
  destruct (am_find b m1), (am_find b m2); reflexivity.
Qed.

Theorem m_merge_wf : forall env into t,
  wf_model env into -> wf_model env t -> wf_model env (m_merge into t).
Proof.
  intros env [| | m1] [| | m2] H1 H2; simpl; try exact I.
  pose proof (wf_mmap_sorted _ _ H1) as Hs1. pose proof (wf_mmap_sorted _ _ H2) as Hs2.
  apply wf_mmap_intro; [apply am_merge_sorted; assumption |].
  intros b om H. rewrite merge_find in H by assumption.
  destruct (am_find b m2) eqn:E2.
  - inversion H; subst. exact (wf_mmap_find _ _ _ _ H2 E2).
  - exact (wf_mmap_find _ _ _ _ H1 H).
Qed.

Theorem m_merge_sound_frame : forall env le mi mt cs1 cs2 cs,
  wf_model env (MMap mi) -> wf_model env (MMap mt) ->
  gamma_model env le (MMap mi) cs1 -> gamma_model env le (MMap mt) cs2 ->
  (forall b, am_find b mt <> None ->
     cs_live cs b = cs_live cs2 b /\ forall p, cs_mem cs b p = cs_mem cs2 b p) ->
  (forall b, am_find b mt = None ->
     cs_live cs b = cs_live cs1 b /\ forall p, cs_mem cs b p = cs_mem cs1 b p) ->
  gamma_model env le (m_merge (MMap mi) (MMap mt)) cs.
Proof.
  intros env le mi mt cs1 cs2 cs Hw1 Hw2 Hg1 Hg2 Ht Hi b Hb. simpl.
  pose proof (wf_mmap_sorted _ _ Hw1) as Hs1. pose proof (wf_mmap_sorted _ _ Hw2) as Hs2.
  unfold find_or_default at 1. rewrite merge_find by assumption.
  destruct (am_find b mt) as [o |] eqn:E.
  - destruct (Ht b ltac:(congruence)) as [Hl Hm].
    apply (gamma_base_agree _ _ _ cs2 cs b Hl Hm).
    specialize (Hg2 b Hb). unfold find_or_default in Hg2. rewrite E in Hg2. exact Hg2.
  - destruct (Hi b E) as [Hl Hm].
    apply (gamma_base_agree _ _ _ cs1 cs b Hl Hm). exact (Hg1 b Hb).
Qed.

Theorem m_merge_sound : forall env le into t cs,
  wf_model env into -> wf_model env t ->
  gamma_model env le into cs -> gamma_model env le t cs ->
  gamma_model env le (m_merge into t) cs.
Proof.
  intros env le [| | m1] [| | m2] cs H1 H2 Hg1 Hg2; simpl in *;
    try contradiction; try exact I.
  apply (m_merge_sound_frame env le m1 m2 cs cs cs); try assumption;
    intros; split; reflexivity.
Qed.

(** [add_base], [add_base_value]. *)
Definition m_add_base (b : base_id) (om : offsetmap) (st : model) : model :=
  match st with
  | MMap m => MMap (am_add b om m)
  | _ => st
  end.

Definition m_add_base_value (b : base_id) (size : Z) (v : v_or_uninit) (size_v : Z)
  (st : model) : model :=
  m_add_base b (om_create size v size_v) st.

Lemma fod_add : forall env m b om b',
  sorted_keys m ->
  find_or_default env b' (am_add b om m) =
  if Z.eqb b b' then Value om else find_or_default env b' m.
Proof.
  intros env m b om b' Hs. unfold find_or_default.
  rewrite am_find_add by exact Hs. destruct (Z.eqb b b'); reflexivity.
Qed.

Lemma wf_add : forall env m b om,
  wf_model env (MMap m) -> wf_binding env b om -> wf_model env (MMap (am_add b om m)).
Proof.
  intros env m b om Hw Hb. pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [apply am_add_sorted; exact Hs |].
  intros b' o H. rewrite am_find_add in H by exact Hs.
  destruct (Z.eqb_spec b b'); [inversion H; subst; exact Hb | eapply wf_mmap_find; eassumption].
Qed.

Theorem m_add_base_wf : forall env b om st,
  wf_model env st -> wf_binding env b om -> wf_model env (m_add_base b om st).
Proof.
  intros env b om [| | m] Hw Hb; simpl; try exact I. apply wf_add; assumption.
Qed.

Theorem m_add_base_sound : forall env le b om st cs cs',
  wf_model env st ->
  gamma_model env le st cs -> cs_agree_except cs cs' b ->
  gamma_base le (env b) (Value om) (cs_live cs' b) (cs_mem cs' b) ->
  gamma_model env le (m_add_base b om st) cs'.
Proof.
  intros env le b om [| | m] cs cs' Hw Hg Ha Hb; simpl in *; try contradiction; try exact I.
  intros b' Hb'. rewrite fod_add by (apply wf_mmap_sorted with env; exact Hw).
  destruct (Z.eqb_spec b b') as [E | E]; [subst; exact Hb |].
  destruct (Ha b' ltac:(congruence)) as [Hl Hm].
  apply (gamma_base_agree _ _ _ cs cs' b' Hl Hm). exact (Hg b' Hb').
Qed.

Theorem m_add_base_value_wf : forall env b size v size_v st,
  wf_model env st -> 0 <= b -> wf_vou v -> 0 <= size ->
  size_from_validity (bi_validity (env b)) = Value size ->
  wf_model env (m_add_base_value b size v size_v st).
Proof.
  intros env b size v size_v st Hw Hb Hv Hs Hz. apply m_add_base_wf; [exact Hw |].
  split; [exact Hb | split; [apply om_create_wf; exact Hv |]].
  rewrite om_create_size by exact Hs. exact Hz.
Qed.

Theorem m_add_base_value_sound : forall env le b size v size_v st cs cs',
  wf_model env st ->
  gamma_model env le st cs -> cs_agree_except cs cs' b ->
  gamma_base le (env b) (Value (om_create size v size_v)) (cs_live cs' b) (cs_mem cs' b) ->
  gamma_model env le (m_add_base_value b size v size_v st) cs'.
Proof. intros. eapply m_add_base_sound; eassumption. Qed.

(** [remove_base]. *)
Definition m_remove_base (b : base_id) (st : model) : model :=
  match st with
  | MMap m => MMap (am_remove b m)
  | _ => st
  end.

Lemma fod_remove : forall env m b b',
  sorted_keys m ->
  find_or_default env b' (am_remove b m) =
  if Z.eqb b b' then default_offsetmap (env b') else find_or_default env b' m.
Proof.
  intros env m b b' Hs. unfold find_or_default.
  rewrite am_find_remove by exact Hs. destruct (Z.eqb b b'); reflexivity.
Qed.

Theorem m_remove_base_wf : forall env b st,
  wf_model env st -> wf_model env (m_remove_base b st).
Proof.
  intros env b [| | m] Hw; simpl; try exact I.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [apply am_remove_sorted; exact Hs |].
  intros b' o H. rewrite am_find_remove in H by exact Hs.
  destruct (Z.eqb b b'); [discriminate | eapply wf_mmap_find; eassumption].
Qed.

Theorem m_remove_base_sound : forall env le b st cs cs',
  wf_model env st ->
  gamma_model env le st cs -> cs_agree_except cs cs' b ->
  gamma_base le (env b) (default_offsetmap (env b)) (cs_live cs' b) (cs_mem cs' b) ->
  gamma_model env le (m_remove_base b st) cs'.
Proof.
  intros env le b [| | m] cs cs' Hw Hg Ha Hb; simpl in *; try contradiction; try exact I.
  intros b' Hb'. rewrite fod_remove by (apply wf_mmap_sorted with env; exact Hw).
  destruct (Z.eqb_spec b b') as [E | E]; [subst; exact Hb |].
  destruct (Ha b' ltac:(congruence)) as [Hl Hm].
  apply (gamma_base_agree _ _ _ cs cs' b' Hl Hm). exact (Hg b' Hb').
Qed.

(** [filter_base] and [remove_variables] (a list of bases). *)
Definition m_filter_base (f : base_id -> bool) (st : model) : model :=
  match st with
  | MMap m => MMap (am_filter (fun b _ => f b) m)
  | _ => st
  end.

Definition m_remove_variables (bs : list base_id) (st : model) : model :=
  m_filter_base (fun b => negb (existsb (Z.eqb b) bs)) st.

Lemma fod_filter : forall env f m b,
  sorted_keys m ->
  find_or_default env b (am_filter (fun b _ => f b) m) =
  if f b then find_or_default env b m else default_offsetmap (env b).
Proof.
  intros env f m b Hs. unfold find_or_default.
  rewrite am_find_filter by exact Hs.
  destruct (am_find b m); destruct (f b); reflexivity.
Qed.

Theorem m_filter_base_wf : forall env f st,
  wf_model env st -> wf_model env (m_filter_base f st).
Proof.
  intros env f [| | m] Hw; simpl; try exact I.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [apply am_filter_sorted; exact Hs |].
  intros b o H. rewrite am_find_filter in H by exact Hs.
  destruct (am_find b m) eqn:E; [| discriminate].
  destruct (f b); [inversion H; subst; eapply wf_mmap_find; eassumption | discriminate].
Qed.

Theorem m_filter_base_sound : forall env le f st cs cs',
  wf_model env st ->
  gamma_model env le st cs -> cs_agree_outside (fun b => f b = false) cs cs' ->
  (forall b, 0 <= b -> f b = false ->
     gamma_base le (env b) (default_offsetmap (env b)) (cs_live cs' b) (cs_mem cs' b)) ->
  gamma_model env le (m_filter_base f st) cs'.
Proof.
  intros env le f [| | m] cs cs' Hw Hg Ha Hd; simpl in *; try contradiction; try exact I.
  intros b Hb. rewrite fod_filter by (apply wf_mmap_sorted with env; exact Hw).
  destruct (f b) eqn:Ef; [| exact (Hd b Hb Ef)].
  destruct (Ha b ltac:(congruence)) as [Hl Hm].
  apply (gamma_base_agree _ _ _ cs cs' b Hl Hm). exact (Hg b Hb).
Qed.

Lemma existsb_eqb_in : forall b bs, existsb (Z.eqb b) bs = true <-> In b bs.
Proof.
  intros b bs. rewrite existsb_exists. split.
  - intros [x [Hin E]]. apply Z.eqb_eq in E. subst. exact Hin.
  - intros Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

Theorem m_remove_variables_wf : forall env bs st,
  wf_model env st -> wf_model env (m_remove_variables bs st).
Proof. intros. apply m_filter_base_wf. assumption. Qed.

Theorem m_remove_variables_sound : forall env le bs st cs cs',
  wf_model env st ->
  gamma_model env le st cs -> cs_agree_outside (fun b => In b bs) cs cs' ->
  (forall b, 0 <= b -> In b bs ->
     gamma_base le (env b) (default_offsetmap (env b)) (cs_live cs' b) (cs_mem cs' b)) ->
  gamma_model env le (m_remove_variables bs st) cs'.
Proof.
  intros env le bs st cs cs' Hw Hg Ha Hd. unfold m_remove_variables.
  apply (m_filter_base_sound env le _ st cs); try assumption.
  - intros b Hb. apply Ha. intros Hin. apply existsb_eqb_in in Hin.
    apply Hb. rewrite Hin. reflexivity.
  - intros b Hb Hf. apply Hd; [exact Hb |]. apply existsb_eqb_in.
    destruct (existsb (Z.eqb b) bs); [reflexivity | discriminate].
Qed.

(** [replace_base]: the contents of [b_from] are moved to [b_to] (joined with
    [b_to]'s own contents); [b_from] reverts to its default.  When the two
    offsetmaps do not have the same size, or a base is invalid or negative,
    the result is Top (sound; Frama-C assumes compatible bases). *)
Definition m_replace_base (env : model_env) (b_from b_to : base_id) (st : model) : model :=
  match st with
  | MMap m =>
      if Z.eqb b_from b_to then st
      else if (b_from <? 0) || (b_to <? 0) then MTop
      else
        match find_or_default env b_from m, find_or_default env b_to m with
        | Value of, Value ot =>
            if Z.eqb (om_size of) (om_size ot)
            then MMap (am_add b_to (om_join ot of) (am_remove b_from m))
            else MTop
        | _, _ => MTop
        end
  | _ => st
  end.

Theorem m_replace_base_wf : forall env b_from b_to st,
  wf_model env st -> wf_model env (m_replace_base env b_from b_to st).
Proof.
  intros env b_from b_to [| | m] Hw; simpl; try exact I.
  destruct (Z.eqb b_from b_to); [exact Hw |].
  destruct ((b_from <? 0) || (b_to <? 0)) eqn:En; [exact I |].
  apply orb_false_iff in En. destruct En as [_ Ht]. apply Z.ltb_ge in Ht.
  destruct (find_or_default env b_from m) as [| of] eqn:Ef; [exact I |].
  destruct (find_or_default env b_to m) as [| ot] eqn:Et; [exact I |].
  destruct (Z.eqb_spec (om_size of) (om_size ot)) as [Hz | Hz]; [| exact I].
  destruct (fod_wf _ _ _ _ Hw Ef) as [Hwf _].
  destruct (fod_wf _ _ _ _ Hw Et) as [Hwt Hzt].
  apply wf_add; [apply m_remove_base_wf with (st := MMap m); exact Hw |].
  split; [exact Ht | split; [apply om_join_wf; auto |]].
  rewrite om_join_size by auto. exact Hzt.
Qed.

Theorem m_replace_base_sound : forall env le b_from b_to st cs cs',
  wf_model env st ->
  gamma_model env le st cs ->
  cs_agree_outside (fun b => b = b_from \/ b = b_to) cs cs' ->
  (b_from <> b_to ->
     gamma_base le (env b_from) (default_offsetmap (env b_from))
       (cs_live cs' b_from) (cs_mem cs' b_from)) ->
  ((cs_live cs' b_to = cs_live cs b_to /\
    forall p, cs_mem cs' b_to p = cs_mem cs b_to p) \/
   (cs_live cs' b_to = true /\ cs_live cs b_from = true /\
    forall p, cs_mem cs' b_to p = cs_mem cs b_from p)) ->
  gamma_model env le (m_replace_base env b_from b_to st) cs'.
Proof.
  intros env le b_from b_to [| | m] cs cs' Hw Hg Ha Hfrom Hto; simpl in *;
    try contradiction; try exact I.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  destruct (Z.eqb_spec b_from b_to) as [Eq | Ne].
  - subst b_to. intros b Hb. destruct (Z.eq_dec b b_from) as [-> | Hn].
    + destruct Hto as [[Hl Hm] | [Hl [Hl0 Hm]]].
      * apply (gamma_base_agree _ _ _ cs cs' b_from Hl Hm). exact (Hg b_from Hb).
      * apply (gamma_base_agree _ _ _ cs cs' b_from ltac:(congruence) Hm). exact (Hg b_from Hb).
    + destruct (Ha b ltac:(tauto)) as [Hl Hm].
      apply (gamma_base_agree _ _ _ cs cs' b Hl Hm). exact (Hg b Hb).
  - destruct ((b_from <? 0) || (b_to <? 0)) eqn:En; [exact I |].
    apply orb_false_iff in En. destruct En as [Hf0 Ht0].
    apply Z.ltb_ge in Hf0. apply Z.ltb_ge in Ht0.
    destruct (find_or_default env b_from m) as [| of] eqn:Ef; [exact I |].
    destruct (find_or_default env b_to m) as [| ot] eqn:Et; [exact I |].
    destruct (Z.eqb_spec (om_size of) (om_size ot)) as [Hz | Hz]; [| exact I].
    destruct (fod_wf _ _ _ _ Hw Ef) as [Hwf _].
    destruct (fod_wf _ _ _ _ Hw Et) as [Hwt _].
    intros b Hb.
    rewrite fod_add by (apply am_remove_sorted; exact Hs).
    destruct (Z.eqb_spec b_to b) as [Et' | Nt].
    + subst b. destruct Hto as [[Hl Hm] | [Hl [Hl0 Hm]]].
      * apply (gamma_base_agree _ _ _ cs cs' b_to Hl Hm).
        refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b_to Hb)). intros om E _ G.
        rewrite Et in E. inversion E; subst om.
        eexists; split; [reflexivity |].
        apply om_join_sound_l; [exact Hwt | exact Hwf | lia | exact G].
      * rewrite Hl. unfold gamma_base.
        pose proof (Hg b_from Hf0) as Gf. rewrite Hl0 in Gf.
        destruct (gamma_base_live _ _ _ _ (fod_not_invalid _ _ _ _ Ef Hw) Gf)
          as [o [Eo Go]].
        rewrite Ef in Eo. inversion Eo; subst o.
        destruct (bi_validity (env b_to)); try exact I;
          (split; [intros _; reflexivity |]);
          intros _; eexists; (split; [reflexivity |]);
          (apply om_join_sound_r; [exact Hwt | exact Hwf | lia |]);
          (eapply gamma_offsetmap_ext; [| exact Go]); intros p; symmetry; apply Hm.
    + rewrite fod_remove by exact Hs.
      destruct (Z.eqb_spec b_from b) as [Ef' | Nf].
      * subst b. apply Hfrom. exact Ne.
      * destruct (Ha b ltac:(intros [? | ?]; congruence)) as [Hl Hm].
        apply (gamma_base_agree _ _ _ cs cs' b Hl Hm). exact (Hg b Hb).
Qed.

(** ========================================================================= *)
(** Section 9: Locations as association maps of offsets                       *)
(** ========================================================================= *)

Definition addr_top_all (a : addr_bits) : bool :=
  match a with
  | ABTop CvalTypes.BSTop _ => true
  | _ => false
  end.

Definition addr_is_map (a : addr_bits) : bool :=
  match a with
  | ABMap _ => true
  | _ => false
  end.

(** The (base, offsets) pairs of an address; a garbled mix over a finite set
    of bases designates any offset ([Ival.top]) in each of them. *)
Definition loc_keys (a : addr_bits) : list (base_id * ival_in) :=
  match a with
  | ABTop CvalTypes.BSTop _ => []
  | ABTop (CvalTypes.BSFin l) _ => map (fun b => (b, ival_top)) l
  | ABMap m => m
  end.

Definition single_key {A : Type} (l : list (Z * A)) : bool :=
  match l with
  | [_] => true
  | _ => false
  end.

Definition keys_ok (keys : list (base_id * ival_in)) : Prop :=
  sorted_keys keys /\ Forall (fun kv => 0 <= fst kv /\ wf_ival_in (snd kv)) keys.

Lemma map_fst_pair : forall (x : ival_in) (l : list Z), map fst (map (fun b => (b, x)) l) = l.
Proof. intros x l. induction l as [| y l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma ival_top_wf : wf_ival_in ival_top.
Proof. unfold ival_top, wf_ival_in. repeat split; lia. Qed.

Lemma ival_top_gamma : forall o, gamma_ival_in ival_top o.
Proof. intros o. unfold ival_top, gamma_ival_in. simpl. repeat split. apply Z.mod_1_r. Qed.

Lemma loc_keys_ok : forall a, wf_addr a -> keys_ok (loc_keys a).
Proof.
  intros [[| l] org | m] Hw; simpl in *.
  - split; [exact I | constructor].
  - destruct Hw as [Hs Hf]. split.
    + unfold sorted_keys. rewrite map_fst_pair. exact Hs.
    + apply Forall_forall. intros [b iv] Hin. apply in_map_iff in Hin.
      destruct Hin as [b' [E Hin]]. inversion E; subst.
      rewrite Forall_forall in Hf. split; [exact (Hf b Hin) | exact ival_top_wf].
  - destruct Hw as [Hs Hf]. split; [exact Hs |].
    eapply Forall_impl; [| exact Hf]. intros kv (H1 & H2 & _). split; assumption.
Qed.

Lemma loc_keys_hit : forall a b o,
  wf_addr a -> gamma_addr a b o -> addr_top_all a = false ->
  exists iv, am_find b (loc_keys a) = Some iv /\ gamma_ival_in iv o.
Proof.
  intros [[| l] org | m] b o Hw Hg Ht; simpl in *; try discriminate.
  - exists ival_top. split; [| apply ival_top_gamma].
    destruct (loc_keys_ok (ABTop (CvalTypes.BSFin l) org) Hw) as [Hs _].
    apply (am_find_In _ _ _ _ Hs). apply in_map_iff. exists b. split; [reflexivity | exact Hg].
  - exact Hg.
Qed.

Lemma gamma_addr_nonneg : forall a b o, wf_addr a -> gamma_addr a b o -> 0 <= b.
Proof.
  intros [[| l] org | m] b o Hw Hg; simpl in *.
  - exact Hg.
  - destruct Hw as [_ Hf]. rewrite Forall_forall in Hf. exact (Hf b Hg).
  - destruct Hg as [iv [E _]]. destruct Hw as [_ Hf]. apply am_find_some_in in E.
    rewrite Forall_forall in Hf. exact (proj1 (Hf _ E)).
Qed.

Lemma keys_find_ok : forall keys b iv,
  keys_ok keys -> am_find b keys = Some iv -> 0 <= b /\ wf_ival_in iv.
Proof.
  intros keys b iv [_ Hf] H. apply am_find_some_in in H.
  rewrite Forall_forall in Hf. exact (Hf _ H).
Qed.

Lemma single_key_unique : forall A (keys : list (Z * A)) b1 a1 b2 a2,
  single_key keys = true -> am_find b1 keys = Some a1 -> am_find b2 keys = Some a2 -> b1 = b2.
Proof.
  intros A [| [k x] [| y r]] b1 a1 b2 a2 Hs H1 H2; simpl in *; try discriminate.
  destruct (Z.eqb_spec k b1); [| destruct (b1 <? k); discriminate].
  destruct (Z.eqb_spec k b2); [congruence | destruct (b2 <? k); discriminate].
Qed.

(** ========================================================================= *)
(** Section 10: Generic multi-base write                                      *)
(** ========================================================================= *)

Definition ob_apply (f : offsetmap -> or_bottom offsetmap) (ob : or_bottom offsetmap)
  : or_bottom offsetmap :=
  match ob with
  | Bottom => Bottom
  | Value om => Value (match f om with Value om' => om' | Bottom => om end)
  end.

(** Each base [b] of [keys] (with its offsets [a]) is updated by [upd b a],
    starting from the bound or default offsetmap of the initial state; a
    Bottom update leaves the base unchanged ([Lmap.M.add_binding]). *)
Definition mm_update_keys {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap)
  : list (base_id * offsetmap) :=
  am_merge (fun b om a => Some (match upd b a om with Value om' => om' | Bottom => om end))
    (fun _ om => Some om)
    (fun b a => match default_offsetmap (env b) with
                | Value d => match upd b a d with Value om' => Some om' | Bottom => None end
                | Bottom => None
                end) m keys.

(** [had_non_bottom]: at least one base was successfully written. *)
Definition write_nb {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap) : bool :=
  existsb (fun kv => match find_or_default env (fst kv) m with
                     | Value om => match upd (fst kv) (snd kv) om with
                                   | Value _ => true
                                   | Bottom => false
                                   end
                     | Bottom => false
                     end) keys.

Definition mm_write {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap) : model :=
  if write_nb env m keys upd then MMap (mm_update_keys env m keys upd) else MBottom.

Lemma mm_update_keys_fod : forall A env m (keys : list (base_id * A)) upd b,
  sorted_keys m -> sorted_keys keys ->
  find_or_default env b (mm_update_keys env m keys upd) =
  match am_find b keys with
  | None => find_or_default env b m
  | Some a => ob_apply (upd b a) (find_or_default env b m)
  end.
Proof.
  intros A env m keys upd b Hs Hk. unfold find_or_default, mm_update_keys.
  rewrite am_find_merge by assumption.
  destruct (am_find b m), (am_find b keys); simpl; try reflexivity.
  destruct (default_offsetmap (env b)) as [| d]; simpl; [reflexivity |].
  destruct (upd b a d); reflexivity.
Qed.

Lemma mm_write_wf : forall A env m (keys : list (base_id * A)) upd,
  wf_model env (MMap m) -> sorted_keys keys -> Forall (fun kv => 0 <= fst kv) keys ->
  (forall b a om om', 0 <= b -> wf_binding env b om -> upd b a om = Value om' ->
     wf_binding env b om') ->
  wf_model env (mm_write env m keys upd).
Proof.
  intros A env m keys upd Hw Hk Hf Hu. unfold mm_write.
  destruct (write_nb env m keys upd); [| exact I].
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  apply wf_mmap_intro; [unfold mm_update_keys; apply am_merge_sorted; assumption |].
  intros b om H. unfold mm_update_keys in H. rewrite am_find_merge in H by assumption.
  destruct (am_find b m) as [o |] eqn:E1, (am_find b keys) as [a |] eqn:E2;
    simpl in H; try discriminate.
  - inversion H; subst om. pose proof (wf_mmap_find _ _ _ _ Hw E1) as Hb.
    destruct (upd b a o) as [| o'] eqn:Eu; [exact Hb |].
    apply (Hu b a o o'); [destruct Hb; assumption | exact Hb | exact Eu].
  - inversion H; subst om. exact (wf_mmap_find _ _ _ _ Hw E1).
  - assert (Hb : 0 <= b).
    { apply am_find_some_in in E2. rewrite Forall_forall in Hf. exact (Hf _ E2). }
    destruct (default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    destruct (upd b a d) as [| o'] eqn:Eu; [discriminate |].
    inversion H; subst om. apply (Hu b a d o' Hb); [| exact Eu].
    destruct (default_wf_size _ _ Ed) as [Hwd Hzd]. split; [exact Hb | split; assumption].
Qed.

Lemma gamma_base_value_live : forall le bi om M,
  gamma_offsetmap le om M -> gamma_base le bi (Value om) true M.
Proof.
  intros le bi om M Hg. unfold gamma_base.
  destruct (bi_validity bi); try exact I;
    (split; [intros _; reflexivity | intros _; exists om; split; [reflexivity | exact Hg]]).
Qed.

Lemma mm_write_sound : forall A env le m (keys : list (base_id * A)) upd cs cs' b0 a0,
  wf_model env (MMap m) -> sorted_keys keys ->
  gamma_model env le (MMap m) cs -> cs_agree_except cs cs' b0 ->
  0 <= b0 -> cs_live cs b0 = true -> cs_live cs' b0 = true ->
  bi_validity (env b0) <> VInvalid -> am_find b0 keys = Some a0 ->
  (forall om, find_or_default env b0 m = Value om -> gamma_offsetmap le om (cs_mem cs b0) ->
     exists om', upd b0 a0 om = Value om' /\ gamma_offsetmap le om' (cs_mem cs' b0)) ->
  (forall b a om om', b <> b0 -> 0 <= b -> am_find b keys = Some a ->
     find_or_default env b m = Value om -> upd b a om = Value om' ->
     gamma_offsetmap le om (cs_mem cs b) -> gamma_offsetmap le om' (cs_mem cs b)) ->
  gamma_model env le (mm_write env m keys upd) cs'.
Proof.
  intros A env le m keys upd cs cs' b0 a0 Hw Hk Hg Ha Hb0 Hl0 Hl0' Hv Hf0 Ht Ho.
  pose proof (wf_mmap_sorted _ _ Hw) as Hs.
  destruct (live_lookup env le m cs b0 Hg Hb0 Hl0 Hv) as [om0 [E0 G0]].
  destruct (Ht om0 E0 G0) as [om0' [U0 G0']].
  unfold mm_write.
  assert (Hnb : write_nb env m keys upd = true).
  { unfold write_nb. apply existsb_exists. exists (b0, a0). split.
    - apply am_find_some_in. exact Hf0.
    - simpl. rewrite E0, U0. reflexivity. }
  rewrite Hnb. intros b Hb. rewrite mm_update_keys_fod by assumption.
  destruct (Z.eq_dec b b0) as [-> | Hne].
  - rewrite Hf0, E0. simpl. rewrite U0. rewrite Hl0'.
    apply gamma_base_value_live. exact G0'.
  - destruct (Ha b Hne) as [Hl Hm].
    apply (gamma_base_agree _ _ _ cs cs' b Hl Hm).
    destruct (am_find b keys) as [a |] eqn:Ek; [| exact (Hg b Hb)].
    refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
    rewrite E. simpl. destruct (upd b a om) as [| om'] eqn:Eu.
    + exists om. split; [reflexivity | exact G].
    + exists om'. split; [reflexivity |]. exact (Ho b a om om' Hne Hb Ek E Eu G).
Qed.

(** ========================================================================= *)
(** Section 11: Reading ([find], [find_indeterminate])                        *)
(** ========================================================================= *)

Definition find_imprecise_base (env : model_env) (m : list (base_id * offsetmap)) (b : base_id)
  : v_or_uninit :=
  match find_or_default env b m with
  | Value om => om_find_imprecise_everywhere om
  | Bottom => vou_bottom
  end.

Definition find_value_base (env : model_env) (le cb : bool) (n : Z)
  (m : list (base_id * offsetmap)) (b : base_id) (iv : ival_in) : v_or_uninit :=
  match find_or_default env b m with
  | Value om => om_find le cb (env_validity env b) iv n om
  | Bottom => vou_bottom
  end.

Definition m_find_indeterminate (env : model_env) (le cb : bool) (st : model) (loc : location)
  : v_or_uninit :=
  match st with
  | MBottom => vou_bottom
  | MTop => vou_top
  | MMap m =>
      if addr_top_all (loc_addr loc) then vou_top
      else
        let keys := loc_keys (loc_addr loc) in
        match loc_size loc with
        | SValue n =>
            if addr_is_map (loc_addr loc)
            then vou_join_list (map (fun kv => find_value_base env le cb n m (fst kv) (snd kv)) keys)
            else vou_join_list (map (fun kv => find_imprecise_base env m (fst kv)) keys)
        | STop => vou_join_list (map (fun kv => find_imprecise_base env m (fst kv)) keys)
        end
  end.

Definition m_find (env : model_env) (le cb : bool) (st : model) (loc : location) : v_or_uninit :=
  vou_remove_indeterminateness (m_find_indeterminate env le cb st loc).

Lemma find_imprecise_base_wf : forall env m b,
  wf_model env (MMap m) -> wf_vou (find_imprecise_base env m b).
Proof.
  intros env m b Hw. unfold find_imprecise_base.
  destruct (find_or_default env b m) as [| om] eqn:E; [exact vou_bottom_wf |].
  apply om_find_imprecise_everywhere_wf. exact (proj1 (fod_wf _ _ _ _ Hw E)).
Qed.

Lemma find_value_base_wf : forall env le cb n m b iv,
  wf_model env (MMap m) -> wf_vou (find_value_base env le cb n m b iv).
Proof.
  intros env le cb n m b iv Hw. unfold find_value_base.
  destruct (find_or_default env b m) as [| om] eqn:E; [exact vou_bottom_wf |].
  apply om_find_wf. exact (proj1 (fod_wf _ _ _ _ Hw E)).
Qed.

Lemma forall_map_wf : forall (A : Type) (f : A -> v_or_uninit) l,
  (forall x, wf_vou (f x)) -> Forall wf_vou (map f l).
Proof.
  intros A f l H. apply Forall_forall. intros v Hin. apply in_map_iff in Hin.
  destruct Hin as [x [<- _]]. apply H.
Qed.

Theorem m_find_indeterminate_wf : forall env le cb st loc,
  wf_model env st -> wf_vou (m_find_indeterminate env le cb st loc).
Proof.
  intros env le cb [| | m] loc Hw; simpl; [exact vou_bottom_wf | exact vou_top_wf |].
  destruct (addr_top_all (loc_addr loc)); [exact vou_top_wf |].
  destruct (loc_size loc); [destruct (addr_is_map (loc_addr loc)) |];
    apply vou_join_list_wf; apply forall_map_wf; intros x;
    first [apply find_value_base_wf | apply find_imprecise_base_wf]; exact Hw.
Qed.

Theorem m_find_wf : forall env le cb st loc,
  wf_model env st -> wf_vou (m_find env le cb st loc).
Proof.
  intros. unfold m_find. apply vou_remove_indeterminateness_wf.
  apply m_find_indeterminate_wf. assumption.
Qed.

Definition gamma_read (cb le : bool) (w : Z) (v : v_or_uninit) (cw : cword) : Prop :=
  if cb then gamma_v_conflated le w v cw else gamma_v le w v cw.

Lemma gamma_read_of_v : forall cb le w v cw, gamma_v le w v cw -> gamma_read cb le w v cw.
Proof. intros [|] le w v cw H; simpl; [apply gamma_v_conflated_of |]; exact H. Qed.

Lemma gamma_read_join_list : forall cb le w l v cw,
  0 < w -> Forall wf_vou l -> In v l -> gamma_read cb le w v cw ->
  gamma_read cb le w (vou_join_list l) cw.
Proof.
  intros [|] le w l v cw Hw Hf Hin H; simpl in *;
    [eapply vou_join_list_sound_conflated | eapply vou_join_list_sound]; eassumption.
Qed.

Lemma find_imprecise_base_sound : forall env le m cs b o w,
  wf_model env (MMap m) -> gamma_model env le (MMap m) cs ->
  wf_env env -> 0 <= b -> cs_live cs b = true -> 0 < w ->
  valid_access (env_validity env b) o w ->
  gamma_v le w (find_imprecise_base env m b) (cs_read cs b o).
Proof.
  intros env le m cs b o w Hw Hg He Hb Hl Hw0 Hva.
  destruct (live_lookup env le m cs b Hg Hb Hl (valid_access_not_invalid _ _ _ Hva))
    as [om [E G]].
  destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
  destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
  unfold find_imprecise_base. rewrite E. unfold cs_read.
  apply om_find_imprecise_everywhere_sound; assumption.
Qed.

Theorem m_find_indeterminate_sound : forall env le (cb : bool) st loc cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  if cb then gamma_v_conflated le n (m_find_indeterminate env le cb st loc) (cs_read cs b o)
  else gamma_v le n (m_find_indeterminate env le cb st loc) (cs_read cs b o).
Proof.
  intros env le cb st loc cs b o n He Hw [Hwa _] Hg Hgl Hb Hl Hsz Hva.
  change (gamma_read cb le n (m_find_indeterminate env le cb st loc) (cs_read cs b o)).
  assert (Hn : 0 < n) by (destruct Hva; assumption).
  destruct st as [| | m]; simpl in Hg |- *; [contradiction | apply gamma_read_of_v; apply gamma_v_top |].
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [apply gamma_read_of_v; apply gamma_v_top |].
  destruct (loc_keys_hit _ _ _ Hwa Hgl Et) as [iv [Ek Giv]].
  pose proof (am_find_some_in _ _ _ _ Ek) as Hin.
  rewrite Hsz.
  destruct (addr_is_map (loc_addr loc)).
  - eapply gamma_read_join_list; [exact Hn | apply forall_map_wf; intros; apply find_value_base_wf; exact Hw
                                  | apply in_map_iff; exists (b, iv); split; [reflexivity | exact Hin] |].
    simpl. unfold find_value_base.
    destruct (live_lookup env le m cs b Hg Hb Hl (valid_access_not_invalid _ _ _ Hva))
      as [om [E G]].
    rewrite E. destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
    destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
    destruct (keys_find_ok _ _ _ (loc_keys_ok _ Hwa) Ek) as [_ Hwiv].
    pose proof (om_find_sound le cb (env_validity env b) iv n om (cs_mem cs b) o
                  Hwo Hwiv (wf_env_validity env b He Hb) G Giv Hva Ho Hon) as Hs.
    destruct cb; exact Hs.
  - eapply gamma_read_join_list; [exact Hn | apply forall_map_wf; intros; apply find_imprecise_base_wf; exact Hw
                                  | apply in_map_iff; exists (b, iv); split; [reflexivity | exact Hin] |].
    apply gamma_read_of_v. simpl. apply find_imprecise_base_sound; assumption.
Qed.

Theorem m_find_indeterminate_sound_false : forall env le st loc cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n (m_find_indeterminate env le false st loc) (cs_read cs b o).
Proof. intros. exact (m_find_indeterminate_sound env le false st loc cs b o n H H0 H1 H2 H3 H4 H5 H6 H7). Qed.

Theorem m_find_indeterminate_sound_conflated : forall env le st loc cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v_conflated le n (m_find_indeterminate env le true st loc) (cs_read cs b o).
Proof. intros. exact (m_find_indeterminate_sound env le true st loc cs b o n H H0 H1 H2 H3 H4 H5 H6 H7). Qed.

(** [STop] size: the read is sound for any concrete width. *)
Theorem m_find_indeterminate_sound_top_size : forall env le cb st loc cs b o w,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = STop -> 0 < w -> valid_access (env_validity env b) o w ->
  gamma_v le w (m_find_indeterminate env le cb st loc) (cs_read cs b o).
Proof.
  intros env le cb st loc cs b o w He Hw [Hwa _] Hg Hgl Hb Hl Hsz Hw0 Hva.
  destruct st as [| | m]; simpl in Hg |- *; [contradiction | apply gamma_v_top |].
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [apply gamma_v_top |].
  destruct (loc_keys_hit _ _ _ Hwa Hgl Et) as [iv [Ek Giv]].
  pose proof (am_find_some_in _ _ _ _ Ek) as Hin.
  rewrite Hsz.
  eapply vou_join_list_sound; [exact Hw0 | apply forall_map_wf; intros; apply find_imprecise_base_wf; exact Hw
                               | apply in_map_iff; exists (b, iv); split; [reflexivity | exact Hin] |].
  simpl. apply find_imprecise_base_sound; assumption.
Qed.

(** [Cvalue.Model.find]: sound on fully initialized, non-escaping words. *)
Theorem m_find_sound : forall env le cb st loc cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  cword_all_bits n (cs_read cs b o) ->
  gamma_v le n (m_find env le cb st loc) (cs_read cs b o).
Proof.
  intros env le cb st loc cs b o n He Hw Hwl Hg Hgl Hb Hl Hsz Hva Hall.
  unfold m_find. apply vou_remove_indeterminateness_sound; [| exact Hall].
  pose proof (m_find_indeterminate_sound env le cb st loc cs b o n He Hw Hwl Hg Hgl Hb Hl Hsz Hva) as H.
  destruct cb; [apply gamma_v_conflated_all_bits; assumption | exact H].
Qed.

(** ========================================================================= *)
(** Section 12: Writing ([add_binding], [add_indeterminate_binding])          *)
(** ========================================================================= *)

Definition upd_value (env : model_env) (le exact : bool) (v : v_or_uninit) (n : Z)
  (b : base_id) (iv : ival_in) (om : offsetmap) : or_bottom offsetmap :=
  om_update le exact (env_validity env b) iv n v model_plevel om.

Definition upd_imprecise (env : model_env) (v : v_or_uninit)
  (b : base_id) (iv : ival_in) (om : offsetmap) : or_bottom offsetmap :=
  om_update_imprecise_everywhere (env_validity env b) v om.

(** [Lmap.add_binding] + [Cvalue.Model.add_binding]: the effective exactness
    is [exact && (single target base)]; a zero-size write is a no-op. *)
Definition m_add_indeterminate_binding (env : model_env) (le exact : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  if vou_is_bottom v then MBottom
  else
    match st with
    | MBottom => MBottom
    | MTop => MTop
    | MMap m =>
        if addr_top_all (loc_addr loc) then MTop
        else
          let keys := loc_keys (loc_addr loc) in
          match loc_size loc with
          | SValue n =>
              if n <=? 0 then st
              else mm_write env m keys (upd_value env le (exact && single_key keys) v n)
          | STop => mm_write env m keys (upd_imprecise env v)
          end
    end.

Definition m_add_binding (env : model_env) (le exact : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  m_add_indeterminate_binding env le exact st loc (vou_make_initialized v).

Lemma vou_make_initialized_eq : forall v,
  vou_make_initialized v = vou_remove_indeterminateness v.
Proof. reflexivity. Qed.

Lemma vou_make_initialized_wf : forall v, wf_vou v -> wf_vou (vou_make_initialized v).
Proof. intros. rewrite vou_make_initialized_eq. apply vou_remove_indeterminateness_wf. assumption. Qed.

Lemma om_update_imprecise_everywhere_unchanged : forall le val v om om' M,
  wf_offsetmap om -> wf_vou v ->
  om_update_imprecise_everywhere val v om = Value om' ->
  gamma_offsetmap le om M -> gamma_offsetmap le om' M.
Proof.
  intros le val v om om' M Hw Hv H Hg. unfold om_update_imprecise_everywhere in H.
  destruct val; try discriminate.
  - inversion H; subst. exact Hg.
  - destruct (validity_bounds (VKnown lo hi)) as [[vmin vmax] |]; inversion H; subst;
      apply om_add_weak_unchanged; [exact Hw | apply vou_topify_wf; exact Hv | exact Hg].
  - destruct (validity_bounds (VUnknown lo known_hi max_hi)) as [[vmin vmax] |]; inversion H; subst;
      apply om_add_weak_unchanged; [exact Hw | apply vou_topify_wf; exact Hv | exact Hg].
  - destruct (validity_bounds (VVariable weak min_alloc max_alloc)) as [[vmin vmax] |]; inversion H; subst;
      apply om_add_weak_unchanged; [exact Hw | apply vou_topify_wf; exact Hv | exact Hg].
Qed.

Lemma keys_nonneg : forall keys, keys_ok keys -> Forall (fun kv => 0 <= fst kv) keys.
Proof.
  intros keys [_ Hf]. eapply Forall_impl; [| exact Hf]. intros kv [H _]. exact H.
Qed.

Theorem m_add_indeterminate_binding_wf : forall env le exact st loc v,
  wf_model env st -> wf_loc loc -> wf_vou v ->
  wf_model env (m_add_indeterminate_binding env le exact st loc v).
Proof.
  intros env le exact [| | m] loc v Hw [Hwa _] Hv; unfold m_add_indeterminate_binding;
    destruct (vou_is_bottom v); try exact I.
  destruct (addr_top_all (loc_addr loc)); [exact I |].
  pose proof (loc_keys_ok _ Hwa) as Hk.
  destruct (loc_size loc) as [n |]; [destruct (n <=? 0); [exact Hw |] |];
    (apply mm_write_wf; [exact Hw | exact (proj1 Hk) | apply keys_nonneg; exact Hk |]);
    intros b a om om' Hb [_ [Hwo Hz]] Hu.
  - unfold upd_value in Hu. destruct (om_update_wf _ _ _ _ _ _ _ _ _ Hwo Hv Hu) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz]].
  - unfold upd_imprecise in Hu.
    destruct (om_update_imprecise_everywhere_wf _ _ _ _ Hwo Hv Hu) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz]].
Qed.

Theorem m_add_binding_wf : forall env le exact st loc v,
  wf_model env st -> wf_loc loc -> wf_vou v ->
  wf_model env (m_add_binding env le exact st loc v).
Proof.
  intros. apply m_add_indeterminate_binding_wf; try assumption.
  all: apply vou_make_initialized_wf; assumption.
Qed.

Theorem m_add_indeterminate_binding_bottom : forall env le exact st loc v,
  vou_is_bottom v = true -> m_add_indeterminate_binding env le exact st loc v = MBottom.
Proof. intros. unfold m_add_indeterminate_binding. rewrite H. reflexivity. Qed.

Theorem m_add_indeterminate_binding_zero_size : forall env le exact st loc v n,
  vou_is_bottom v = false -> loc_size loc = SValue n -> n <= 0 ->
  addr_top_all (loc_addr loc) = false ->
  m_add_indeterminate_binding env le exact st loc v = st.
Proof.
  intros env le exact [| | m] loc v n Hb Hs Hn Ht; unfold m_add_indeterminate_binding;
    rewrite Hb; try reflexivity.
  rewrite Ht, Hs. replace (n <=? 0) with true by (symmetry; apply Z.leb_le; exact Hn).
  reflexivity.
Qed.

Lemma cs_write_mem_same : forall cs b o n cw,
  cs_mem (cs_write cs b o n cw) b = mem_write_slice (cs_mem cs b) o n cw.
Proof. intros. unfold cs_write. apply cs_set_mem_same. Qed.

(** Write soundness for an arbitrary concrete target of the location, for
    every value of [exact]. *)
Theorem m_add_indeterminate_binding_sound : forall env le exact st loc v cs b o n cw,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n v cw ->
  gamma_model env le (m_add_indeterminate_binding env le exact st loc v) (cs_write cs b o n cw).
Proof.
  intros env le exact st loc v cs b o n cw He Hw [Hwa _] Hv Hg Hgl Hb Hl Hsz Hva Hcw.
  assert (Hn : 0 < n) by (destruct Hva; assumption).
  unfold m_add_indeterminate_binding.
  destruct (vou_is_bottom v) eqn:Ebot;
    [exfalso; exact (vou_is_bottom_empty v le n cw Hn Ebot Hcw) |].
  destruct st as [| | m]; [contradiction | exact I |].
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [exact I |].
  rewrite Hsz. replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  pose proof (loc_keys_ok _ Hwa) as Hk.
  destruct (loc_keys_hit _ _ _ Hwa Hgl Et) as [iv [Ek Giv]].
  destruct (keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
  pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
  apply (mm_write_sound _ env le m _ _ cs (cs_write cs b o n cw) b iv);
    try assumption; try exact (proj1 Hk); try apply cs_set_mem_agree.
  - intros om E G. rewrite cs_write_mem_same.
    destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
    destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
    unfold upd_value.
    exact (om_update_sound le _ (env_validity env b) iv n v model_plevel om (cs_mem cs b) o cw
             Hwo Hwiv (wf_env_validity env b He Hb) Hv G Giv Hva Ho Hon Hcw).
  - intros b' a om om' Hne Hb' Ek' E Eu G.
    destruct (fod_wf _ _ _ _ Hw E) as [Hwo _].
    unfold upd_value in Eu.
    destruct (single_key (loc_keys (loc_addr loc))) eqn:Es.
    + exfalso. apply Hne. exact (single_key_unique _ _ _ _ _ _ Es Ek' Ek).
    + rewrite andb_false_r in Eu.
      exact (om_update_weak_unchanged le false _ _ _ _ _ _ _ _ Hwo Hv (or_introl eq_refl) Eu G).
Qed.

(** [STop] size: [update_imprecise_everywhere], sound for any concrete width. *)
Theorem m_add_indeterminate_binding_sound_top_size : forall env le exact st loc v cs b o w cw,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = STop -> valid_access (env_validity env b) o w ->
  gamma_v le w v cw ->
  gamma_model env le (m_add_indeterminate_binding env le exact st loc v) (cs_write cs b o w cw).
Proof.
  intros env le exact st loc v cs b o w cw He Hw [Hwa _] Hv Hg Hgl Hb Hl Hsz Hva Hcw.
  assert (Hn : 0 < w) by (destruct Hva; assumption).
  unfold m_add_indeterminate_binding.
  destruct (vou_is_bottom v) eqn:Ebot;
    [exfalso; exact (vou_is_bottom_empty v le w cw Hn Ebot Hcw) |].
  destruct st as [| | m]; [contradiction | exact I |].
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [exact I |].
  rewrite Hsz.
  pose proof (loc_keys_ok _ Hwa) as Hk.
  destruct (loc_keys_hit _ _ _ Hwa Hgl Et) as [iv [Ek Giv]].
  pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
  apply (mm_write_sound _ env le m _ _ cs (cs_write cs b o w cw) b iv);
    try assumption; try exact (proj1 Hk); try apply cs_set_mem_agree.
  - intros om E G. rewrite cs_write_mem_same.
    destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
    destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
    unfold upd_imprecise.
    destruct (om_update_imprecise_everywhere_sound le (env_validity env b) v om (cs_mem cs b) o w cw
                Hwo Hv Hva Ho Hon G Hcw) as [om' [E' [_ G']]].
    exists om'. split; assumption.
  - intros b' a om om' Hne Hb' Ek' E Eu G.
    destruct (fod_wf _ _ _ _ Hw E) as [Hwo _].
    exact (om_update_imprecise_everywhere_unchanged le _ v om om' _ Hwo Hv Eu G).
Qed.

(** [Cvalue.Model.add_binding]: the written word is initialized. *)
Theorem m_add_binding_sound : forall env le exact st loc v cs b o n cw,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n v cw -> cword_all_bits n cw ->
  gamma_model env le (m_add_binding env le exact st loc v) (cs_write cs b o n cw).
Proof.
  intros. unfold m_add_binding. apply m_add_indeterminate_binding_sound with (n := n); try assumption.
  all: rewrite vou_make_initialized_eq; apply vou_remove_indeterminateness_sound; assumption.
Qed.

(** Precision: an [exact] write through a location with two target bases keeps
    the old contents of the base that is not written (Frama-C passes [exact]
    unchanged to both bases, which performs two strong updates). *)
Theorem m_add_binding_exact_two_bases_keeps_other : forall env le st b1 iv1 b2 iv2 v cs o n cw,
  wf_env env -> wf_model env st -> wf_loc (mk_loc (ABMap [(b1, iv1); (b2, iv2)]) (SValue n)) ->
  wf_vou v -> gamma_model env le st cs -> gamma_ival_in iv1 o -> cs_live cs b1 = true ->
  valid_access (env_validity env b1) o n -> gamma_v le n v cw ->
  gamma_model env le
    (m_add_indeterminate_binding env le true st (mk_loc (ABMap [(b1, iv1); (b2, iv2)]) (SValue n)) v)
    (cs_write cs b1 o n cw).
Proof.
  intros env le st b1 iv1 b2 iv2 v cs o n cw He Hw Hwl Hv Hg Hiv Hl Hva Hcw.
  pose proof Hwl as [[Hs Hf] _].
  inversion Hf as [| ? ? [Hb1 _] _]; subst.
  apply m_add_indeterminate_binding_sound with (n := n); try assumption; try reflexivity.
  exists iv1. split; [simpl; rewrite Z.eqb_refl; reflexivity | exact Hiv].
Qed.

(** ========================================================================= *)
(** Section 13: Reductions                                                    *)
(** ========================================================================= *)

(** The location designates at most one concrete non-weak target. *)
Definition reduce_applies (env : model_env) (loc : location) : bool :=
  match loc_addr loc, loc_size loc with
  | ABMap [(b, iv)], SValue _ =>
      match ival_in_project_singleton iv with
      | Some _ => negb (bi_is_weak (env b))
      | None => false
      end
  | _, _ => false
  end.

Definition m_reduce_indeterminate_binding (env : model_env) (le : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  if reduce_applies env loc then m_add_indeterminate_binding env le true st loc v else st.

Definition m_reduce_previous_binding (env : model_env) (le : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  m_reduce_indeterminate_binding env le st loc (vou_make_initialized v).

Theorem m_reduce_indeterminate_binding_wf : forall env le st loc v,
  wf_model env st -> wf_loc loc -> wf_vou v ->
  wf_model env (m_reduce_indeterminate_binding env le st loc v).
Proof.
  intros. unfold m_reduce_indeterminate_binding.
  destruct (reduce_applies env loc); [apply m_add_indeterminate_binding_wf |]; assumption.
Qed.

Theorem m_reduce_previous_binding_wf : forall env le st loc v,
  wf_model env st -> wf_loc loc -> wf_vou v ->
  wf_model env (m_reduce_previous_binding env le st loc v).
Proof.
  intros. apply m_reduce_indeterminate_binding_wf; try assumption.
  all: apply vou_make_initialized_wf; assumption.
Qed.

Lemma cs_write_read_same : forall cs b o n,
  (forall b', cs_live (cs_write cs b o n (cs_read cs b o)) b' = cs_live cs b') /\
  (forall b' p, cs_mem (cs_write cs b o n (cs_read cs b o)) b' p = cs_mem cs b' p).
Proof.
  intros cs b o n. split; [reflexivity |]. intros b' p.
  unfold cs_write, cs_set_mem, cs_read, mem_write_slice, mem_read_slice. simpl.
  destruct (Z.eqb_spec b' b) as [-> | _]; [| reflexivity].
  destruct ((o <=? p) && (p <? o + n)); [f_equal; lia | reflexivity].
Qed.

Theorem m_reduce_indeterminate_binding_sound : forall env le st loc v cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n v (cs_read cs b o) ->
  gamma_model env le (m_reduce_indeterminate_binding env le st loc v) cs.
Proof.
  intros env le st loc v cs b o n He Hw Hwl Hv Hg Hgl Hb Hl Hsz Hva Hcw.
  unfold m_reduce_indeterminate_binding.
  destruct (reduce_applies env loc); [| exact Hg].
  destruct (cs_write_read_same cs b o n) as [H1 H2].
  apply (gamma_model_ext env le _ (cs_write cs b o n (cs_read cs b o)) cs);
    [intros; rewrite H1; reflexivity | intros; rewrite H2; reflexivity |].
  apply m_add_indeterminate_binding_sound with (n := n); assumption.
Qed.

Theorem m_reduce_previous_binding_sound : forall env le st loc v cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n v (cs_read cs b o) -> cword_all_bits n (cs_read cs b o) ->
  gamma_model env le (m_reduce_previous_binding env le st loc v) cs.
Proof.
  intros. unfold m_reduce_previous_binding.
  apply m_reduce_indeterminate_binding_sound with (b := b) (o := o) (n := n); try assumption.
  all: rewrite vou_make_initialized_eq; apply vou_remove_indeterminateness_sound; assumption.
Qed.

Theorem m_reduce_indeterminate_binding_strong : forall env le st loc v,
  reduce_applies env loc = true ->
  m_reduce_indeterminate_binding env le st loc v = m_add_indeterminate_binding env le true st loc v.
Proof. intros. unfold m_reduce_indeterminate_binding. rewrite H. reflexivity. Qed.

(** ========================================================================= *)
(** Section 14: [copy_offsetmap]                                              *)
(** ========================================================================= *)

Fixpoint offsets_from (fuel : nat) (cur modu : Z) : list Z :=
  match fuel with
  | O => []
  | S f => cur :: offsets_from f (cur + modu) modu
  end.

Lemma offsets_from_in : forall fuel cur modu k,
  (k < fuel)%nat -> In (cur + Z.of_nat k * modu) (offsets_from fuel cur modu).
Proof.
  induction fuel as [| f IH]; intros cur modu k Hk; [lia |].
  simpl. destruct k as [| k'].
  - left. lia.
  - right. replace (cur + Z.of_nat (S k') * modu) with ((cur + modu) + Z.of_nat k' * modu)
      by (rewrite Nat2Z.inj_succ; lia).
    apply IH. lia.
Qed.

Definition copy_imprecise (size : Z) (om : offsetmap) : or_bottom offsetmap :=
  Value (om_create_isotropic size (om_find_imprecise_everywhere om)).

Definition copy_at_list (size : Z) (om : offsetmap) (l : list Z) : or_bottom offsetmap :=
  ob_join_list (map (fun o => om_copy_slice o (o + size - 1) om) l).

(** [Offsetmap.copy_slice ~validity ~offsets ~size]: join of the copies at
    every valid offset (enumerated up to 256 offsets), else an isotropic
    over-approximation. *)
Definition copy_one (validity : base_validity) (iv : ival_in) (size : Z) (om : offsetmap)
  : or_bottom offsetmap :=
  match trim_by_validity iv size validity with
  | TrInvalid => Bottom
  | TrSet l => copy_at_list size om l
  | TrInterval lo hi modu =>
      let n_steps := (hi - lo) / modu + 1 in
      if (0 <? n_steps) && (n_steps <=? 256)
      then copy_at_list size om (offsets_from (Z.to_nat n_steps) lo modu)
      else copy_imprecise size om
  | TrOverlap _ _ => copy_imprecise size om
  end.

Definition copy_keys (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * ival_in)) (size : Z) : or_bottom offsetmap :=
  ob_join_list (map (fun kv => match find_or_default env (fst kv) m with
                               | Value om => copy_one (env_validity env (fst kv)) (snd kv) size om
                               | Bottom => Bottom
                               end) keys).

Definition top_offsetmap (size : Z) : offsetmap := om_create_isotropic size vou_top.

(** [Lmap.copy_offsetmap]; a non-positive size yields the empty offsetmap
    (Frama-C: [`Value Empty] for size 0 in [Offsetmap.copy_slice]). *)
Definition m_copy_offsetmap (env : model_env) (le : bool) (st : model) (src : addr_bits)
  (size : Z) : or_bottom offsetmap :=
  match st with
  | MBottom => Bottom
  | MTop => if size <=? 0 then Value om_empty else Value (top_offsetmap size)
  | MMap m =>
      if size <=? 0 then Value om_empty
      else if addr_top_all src then Value (top_offsetmap size)
      else copy_keys env m (loc_keys src) size
  end.

Lemma copy_at_list_ok : forall size om l,
  wf_offsetmap om -> 0 < size -> ob_ok size (copy_at_list size om l).
Proof.
  intros size om l Hw Hs. unfold copy_at_list. apply ob_join_list_ok.
  apply Forall_forall. intros x Hin. apply in_map_iff in Hin. destruct Hin as [o [<- _]].
  destruct (om_copy_slice o (o + size - 1) om) as [| m'] eqn:E; [exact I |].
  destruct (om_copy_slice_wf _ _ _ _ Hw E) as [Hw' Hz']. split; [exact Hw' |].
  rewrite Hz'. destruct (Z.ltb_spec (o + size - 1) o); lia.
Qed.

Lemma copy_imprecise_ok : forall size om,
  wf_offsetmap om -> 0 < size -> ob_ok size (copy_imprecise size om).
Proof.
  intros size om Hw Hs. simpl. split.
  - apply om_create_isotropic_wf. apply om_find_imprecise_everywhere_wf. exact Hw.
  - apply om_create_isotropic_size. lia.
Qed.

Lemma copy_one_ok : forall val iv size om,
  wf_offsetmap om -> 0 < size -> ob_ok size (copy_one val iv size om).
Proof.
  intros val iv size om Hw Hs. unfold copy_one.
  destruct (trim_by_validity iv size val) as [| l | lo hi modu | lo hi];
    [exact I | apply copy_at_list_ok; assumption | | apply copy_imprecise_ok; assumption].
  destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? 256));
    [apply copy_at_list_ok | apply copy_imprecise_ok]; assumption.
Qed.

Lemma gamma_bit_top : forall x, gamma_bit vou_top x.
Proof. intros [x | |]; simpl; reflexivity || exact I. Qed.

Lemma copy_imprecise_sound : forall le size om M o,
  wf_offsetmap om -> 0 < size -> 0 <= o -> o + size <= om_size om ->
  gamma_offsetmap le om M ->
  exists r, copy_imprecise size om = Value r /\ gamma_offsetmap le r (fun p => M (o + p)).
Proof.
  intros le size om M o Hw Hs Ho Hon Hg. eexists; split; [reflexivity |].
  apply om_create_isotropic_sound;
    [apply om_find_imprecise_everywhere_wf; exact Hw | exact Hs |].
  intros p Hp.
  pose proof (om_find_imprecise_everywhere_sound le om M (o + p) 1 Hw ltac:(lia) ltac:(lia)
                ltac:(lia) Hg) as H1.
  pose proof (gamma_v_isotropic_bit le 1 _ _ 0 (om_find_imprecise_everywhere_isotropic om)
                H1 ltac:(lia)) as H2.
  unfold mem_read_slice in H2. rewrite Z.add_0_r in H2. exact H2.
Qed.

Lemma copy_slice_hit : forall le size om M o l,
  wf_offsetmap om -> 0 < size -> 0 <= o -> o + size <= om_size om ->
  gamma_offsetmap le om M -> In o l ->
  exists r, copy_at_list size om l = Value r /\ gamma_offsetmap le r (fun p => M (o + p)).
Proof.
  intros le size om M o l Hw Hs Ho Hon Hg Hin.
  destruct (om_copy_slice_sound le o (o + size - 1) om M Hw Ho ltac:(lia) ltac:(lia) Hg)
    as [m' [E G]].
  unfold copy_at_list.
  apply (ob_join_list_sound le size _ m').
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as [o' [<- _]].
    destruct (om_copy_slice o' (o' + size - 1) om) as [| m''] eqn:E'; [exact I |].
    destruct (om_copy_slice_wf _ _ _ _ Hw E') as [Hw' Hz']. split; [exact Hw' |].
    rewrite Hz'. destruct (Z.ltb_spec (o' + size - 1) o'); lia.
  - apply in_map_iff. exists o. split; [exact E | exact Hin].
  - eapply gamma_offsetmap_ext; [| exact G]. intros p. cbv beta. f_equal. lia.
Qed.

Lemma copy_one_sound : forall le val iv size om M o,
  wf_offsetmap om -> wf_ival_in iv -> wf_validity val ->
  gamma_offsetmap le om M -> gamma_ival_in iv o -> valid_access val o size ->
  0 <= o -> o + size <= om_size om ->
  exists r, copy_one val iv size om = Value r /\ gamma_offsetmap le r (fun p => M (o + p)).
Proof.
  intros le val iv size om M o Hw Hwiv Hwv Hg Hgo Hva Ho Hon.
  pose proof (trim_by_validity_wf iv size val Hwiv) as Hwtr.
  pose proof (trim_by_validity_sound iv size val o Hwiv Hgo Hva) as Hcov.
  assert (Hs : 0 < size) by (destruct Hva; assumption).
  unfold copy_one.
  destruct (trim_by_validity iv size val) as [| l | lo hi modu | lo hi]; simpl in Hcov.
  - contradiction.
  - apply copy_slice_hit; assumption.
  - destruct Hwtr as (_ & Hsm & Hlh & _).
    destruct Hcov as [Hlohi Hmod_o].
    set (n_steps := (hi - lo) / modu + 1).
    destruct ((0 <? n_steps) && (n_steps <=? 256)) eqn:Esmall.
    + apply copy_slice_hit; try assumption.
      assert (Hq_nn : 0 <= (o - lo) / modu) by (apply Z.div_pos; lia).
      assert (Hq_lt : (o - lo) / modu < n_steps).
      { unfold n_steps. assert ((o - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
      assert (Ho_eq : o = lo + Z.of_nat (Z.to_nat ((o - lo) / modu)) * modu).
      { rewrite Z2Nat.id by exact Hq_nn.
        pose proof (Z.div_mod (o - lo) modu ltac:(lia)) as Hdm.
        rewrite Hmod_o in Hdm. lia. }
      rewrite Ho_eq at 1. apply offsets_from_in. apply Z2Nat.inj_lt; lia.
    + apply copy_imprecise_sound; assumption.
  - apply copy_imprecise_sound; assumption.
Qed.

Theorem m_copy_offsetmap_wf : forall env le st src n om,
  wf_model env st -> m_copy_offsetmap env le st src n = Value om ->
  wf_offsetmap om /\ om_size om = Z.max 0 n.
Proof.
  intros env le [| | m] src n om Hw H; simpl in H; [discriminate | |].
  - destruct (Z.leb_spec n 0); inversion H; subst.
    + split; [exact om_empty_wf | rewrite om_empty_size; lia].
    + unfold top_offsetmap.
      split; [apply om_create_isotropic_wf; exact vou_top_wf | rewrite om_create_isotropic_size; lia].
  - destruct (Z.leb_spec n 0).
    + inversion H; subst. split; [exact om_empty_wf | rewrite om_empty_size; lia].
    + destruct (addr_top_all src).
      * inversion H; subst. unfold top_offsetmap.
        split; [apply om_create_isotropic_wf; exact vou_top_wf | rewrite om_create_isotropic_size; lia].
      * assert (Hok : ob_ok n (copy_keys env m (loc_keys src) n)).
        { unfold copy_keys. apply ob_join_list_ok. apply Forall_forall. intros x Hx.
          apply in_map_iff in Hx. destruct Hx as [[b iv] [<- _]]. simpl.
          destruct (find_or_default env b m) as [| o] eqn:E; [exact I |].
          apply copy_one_ok; [exact (proj1 (fod_wf _ _ _ _ Hw E)) | lia]. }
        rewrite H in Hok. destruct Hok as [Hw' Hz']. split; [exact Hw' | lia].
Qed.

Theorem m_copy_offsetmap_sound : forall env le st src n cs b o,
  wf_env env -> wf_model env st -> wf_addr src ->
  gamma_model env le st cs -> gamma_addr src b o -> cs_live cs b = true ->
  0 < n -> valid_access (env_validity env b) o n ->
  exists om,
    m_copy_offsetmap env le st src n = Value om /\ om_size om = n /\ wf_offsetmap om /\
    gamma_offsetmap le om (fun p => cs_mem cs b (o + p)).
Proof.
  intros env le st src n cs b o He Hw Hwa Hg Hga Hl Hn Hva.
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  assert (Htop : exists om, Value (top_offsetmap n) = Value om /\ om_size om = n /\
                   wf_offsetmap om /\ gamma_offsetmap le om (fun p => cs_mem cs b (o + p))).
  { exists (top_offsetmap n). split; [reflexivity |].
    split; [apply om_create_isotropic_size; lia |].
    split; [apply om_create_isotropic_wf; exact vou_top_wf |].
    apply om_create_isotropic_sound; [exact vou_top_wf | exact Hn |].
    intros p _. apply gamma_bit_top. }
  destruct st as [| | m]; simpl in Hg |- *; [contradiction | |].
  - replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn). exact Htop.
  - replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
    destruct (addr_top_all src) eqn:Et; [exact Htop |].
    destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
    destruct (keys_find_ok _ _ _ (loc_keys_ok _ Hwa) Ek) as [_ Hwiv].
    destruct (live_lookup env le m cs b Hg Hb Hl (valid_access_not_invalid _ _ _ Hva))
      as [om [E G]].
    destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
    destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
    destruct (copy_one_sound le _ iv n om _ o Hwo Hwiv (wf_env_validity env b He Hb) G Giv Hva Ho Hon)
      as [r [Er Gr]].
    assert (Hall : Forall (ob_ok n)
              (map (fun kv => match find_or_default env (fst kv) m with
                              | Value om => copy_one (env_validity env (fst kv)) (snd kv) n om
                              | Bottom => Bottom
                              end) (loc_keys src))).
    { apply Forall_forall. intros x Hx.
      apply in_map_iff in Hx. destruct Hx as [[b' iv'] [<- _]]. simpl.
      destruct (find_or_default env b' m) as [| o'] eqn:E'; [exact I |].
      apply copy_one_ok; [exact (proj1 (fod_wf _ _ _ _ Hw E')) | exact Hn]. }
    destruct (ob_join_list_sound le n _ r (fun p => cs_mem cs b (o + p)) Hall) as [r' [Er' Gr']].
    + apply in_map_iff. exists (b, iv). split; [simpl; rewrite E; exact Er |].
      apply am_find_some_in. exact Ek.
    + exact Gr.
    + exists r'. unfold copy_keys. rewrite Er'. split; [reflexivity |].
      pose proof (ob_join_list_ok n _ Hall) as Hok. rewrite Er' in Hok.
      destruct Hok as [Hw' Hz']. split; [exact Hz' | split; [exact Hw' | exact Gr']].
Qed.

(** ========================================================================= *)
(** Section 15: [paste_offsetmap]                                             *)
(** ========================================================================= *)

Definition upd_paste (env : model_env) (exact : bool) (from : offsetmap) (n : Z)
  (b : base_id) (iv : ival_in) (om : offsetmap) : or_bottom offsetmap :=
  om_paste_slice (env_validity env b) exact from n iv om.

(** [Lmap.paste_offsetmap]: exact only for a single destination base; per base
    [om_paste_slice]; Bottom when no paste succeeds (Frama-C sets
    [had_non_bottom] before checking the paste result and returns the
    unchanged state instead); a garbled destination over a finite set of
    bases is a weak [add_binding] of [find_imprecise from]. *)
Definition m_paste_offsetmap (env : model_env) (le exact : bool) (st : model)
  (from : offsetmap) (dst : addr_bits) (size : Z) : model :=
  match st with
  | MBottom => MBottom
  | MTop => MTop
  | MMap m =>
      if size <=? 0 then st
      else if addr_top_all dst then MTop
      else if addr_is_map dst then
        mm_write env m (loc_keys dst) (upd_paste env (exact && single_key (loc_keys dst)) from size)
      else
        m_add_indeterminate_binding env le false st (mk_loc dst (SValue size))
          (om_find_imprecise_everywhere from)
  end.

Lemma om_paste_slice_weak_unchanged : forall le val src size iv dst m' M,
  wf_offsetmap src -> wf_offsetmap dst ->
  om_paste_slice val false src size iv dst = Value m' ->
  gamma_offsetmap le dst M -> gamma_offsetmap le m' M.
Proof.
  intros le val src size iv dst m' M Hws Hwd H Hg.
  unfold om_paste_slice in H.
  assert (Hcore : forall tr,
    (match tr with
     | TrInvalid => Bottom
     | TrSet [o] =>
         Value (if false && negb (is_weak_validity val)
                then om_paste_exact_at o size src dst
                else om_paste_weak_at o size src dst)
     | TrSet l => Value (om_paste_weak_set size src dst l dst)
     | TrInterval lo hi modu =>
         if (0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? 256)
         then Value (om_paste_interval_loop (Z.to_nat ((hi - lo) / modu + 1)) lo modu size src dst dst)
         else Value (om_add false lo (hi + size - 1) 0 1 (om_find_imprecise_everywhere src) dst)
     | TrOverlap lo hi => Value (om_add false lo hi 0 1 (om_find_imprecise_everywhere src) dst)
     end) = Value m' -> gamma_offsetmap le m' M).
  { intros [| l | lo hi modu | lo hi] Ht; try discriminate.
    - destruct l as [| o1 [| o2 tl]]; inversion Ht; subst; clear Ht.
      + exact Hg.
      + simpl. unfold om_paste_weak_at.
        destruct (om_paste_exact_at_wf_size o1 size src dst Hws Hwd) as [Hwp Hszp].
        apply om_join_sound_l; [exact Hwd | exact Hwp | lia | exact Hg].
      + exact (om_paste_weak_set_mono le size src dst (o1 :: o2 :: tl) dst M Hws Hwd Hwd eq_refl Hg).
    - destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? 256));
        inversion Ht; subst; clear Ht.
      + exact (om_paste_interval_loop_mono _ le lo modu size src dst dst M Hws Hwd Hwd eq_refl Hg).
      + apply om_add_weak_unchanged; [exact Hwd | apply om_find_imprecise_everywhere_wf; exact Hws | exact Hg].
    - inversion Ht; subst.
      apply om_add_weak_unchanged; [exact Hwd | apply om_find_imprecise_everywhere_wf; exact Hws | exact Hg]. }
  destruct val; [discriminate | | | |];
    (destruct (ival_in_is_bottom iv); [discriminate |]);
    (destruct (size <? 0); [discriminate |]);
    (destruct (size =? 0); [inversion H; subst; exact Hg |]);
    exact (Hcore _ H).
Qed.

Theorem m_paste_offsetmap_wf : forall env le exact st from dst n,
  wf_model env st -> wf_addr dst -> wf_offsetmap from ->
  wf_model env (m_paste_offsetmap env le exact st from dst n).
Proof.
  intros env le exact [| | m] from dst n Hw Hwa Hwf; simpl; try exact I.
  destruct (n <=? 0) eqn:En; [exact Hw |].
  destruct (addr_top_all dst); [exact I |].
  destruct (addr_is_map dst).
  - pose proof (loc_keys_ok _ Hwa) as Hk.
    apply mm_write_wf; [exact Hw | exact (proj1 Hk) | apply keys_nonneg; exact Hk |].
    intros b a om om' Hb [_ [Hwo Hz]] Hu. unfold upd_paste in Hu.
    destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwf Hwo Hu) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz]].
  - apply m_add_indeterminate_binding_wf; [exact Hw | | apply om_find_imprecise_everywhere_wf; exact Hwf].
    split; [exact Hwa | simpl; apply Z.leb_gt in En; lia].
Qed.

Theorem m_paste_offsetmap_sound : forall env le exact st from dst n cs Msrc b o,
  wf_env env -> wf_model env st -> wf_addr dst ->
  wf_offsetmap from -> om_size from = n -> gamma_offsetmap le from Msrc ->
  gamma_model env le st cs -> gamma_addr dst b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o n ->
  gamma_model env le (m_paste_offsetmap env le exact st from dst n)
    (cs_set_mem cs b (mem_write_slice (cs_mem cs b) o n (mem_read_slice Msrc 0))).
Proof.
  intros env le exact st from dst n cs Msrc b o He Hw Hwa Hwf Hzf Hgf Hg Hga Hl Hva.
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  assert (Hn : 0 < n) by (destruct Hva; assumption).
  destruct st as [| | m]; [contradiction | exact I |].
  unfold m_paste_offsetmap.
  replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  destruct (addr_top_all dst) eqn:Et; [exact I |].
  destruct (addr_is_map dst) eqn:Em.
  - pose proof (loc_keys_ok _ Hwa) as Hk.
    destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
    destruct (keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
    pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
    apply (mm_write_sound _ env le m _ _ cs _ b iv);
      try assumption; try exact (proj1 Hk); try apply cs_set_mem_agree.
    + intros om E G. rewrite cs_set_mem_same.
      destruct (fod_wf _ _ _ _ Hw E) as [Hwo Hz].
      destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
      unfold upd_paste.
      exact (om_paste_slice_sound le (env_validity env b) _ from n iv om Msrc (cs_mem cs b) o
               Hwf Hwo Hwiv (wf_env_validity env b He Hb) Hzf Hgf G Giv Hva Ho Hon).
    + intros b' a om om' Hne Hb' Ek' E Eu G.
      destruct (fod_wf _ _ _ _ Hw E) as [Hwo _].
      unfold upd_paste in Eu.
      destruct (single_key (loc_keys dst)) eqn:Es.
      * exfalso. apply Hne. exact (single_key_unique _ _ _ _ _ _ Es Ek' Ek).
      * rewrite andb_false_r in Eu.
        exact (om_paste_slice_weak_unchanged le _ from n a om om' _ Hwf Hwo Eu G).
  - change (cs_set_mem cs b (mem_write_slice (cs_mem cs b) o n (mem_read_slice Msrc 0)))
      with (cs_write cs b o n (mem_read_slice Msrc 0)).
    apply m_add_indeterminate_binding_sound with (n := n); try assumption; try reflexivity.
    + split; [exact Hwa | simpl; lia].
    + apply om_find_imprecise_everywhere_wf. exact Hwf.
    + apply om_find_imprecise_everywhere_sound; try assumption; lia.
Qed.

(** memcpy/memmove: copy [n] bits from [src] then paste them at [dst], in the
    same state; the snapshot semantics handles overlapping blocks. *)
Theorem m_memcpy_sound : forall env le exact st src dst n cs bs os bd od,
  wf_env env -> wf_model env st -> wf_addr src -> wf_addr dst ->
  gamma_model env le st cs ->
  gamma_addr src bs os -> cs_live cs bs = true ->
  valid_access (env_validity env bs) os n ->
  gamma_addr dst bd od -> cs_live cs bd = true ->
  valid_access (env_validity env bd) od n ->
  exists om,
    m_copy_offsetmap env le st src n = Value om /\
    gamma_model env le (m_paste_offsetmap env le exact st om dst n)
      (cs_set_mem cs bd (mem_write_slice (cs_mem cs bd) od n (mem_read_slice (cs_mem cs bs) os))).
Proof.
  intros env le exact st src dst n cs bs os bd od He Hw Hws Hwd Hg Hgs Hls Hvs Hgd Hld Hvd.
  assert (Hn : 0 < n) by (destruct Hvs; assumption).
  destruct (m_copy_offsetmap_sound env le st src n cs bs os He Hw Hws Hg Hgs Hls Hn Hvs)
    as [om [Ec [Hz [Hwo Go]]]].
  exists om. split; [exact Ec |].
  pose proof (m_paste_offsetmap_sound env le exact st om dst n cs (fun p => cs_mem cs bs (os + p)) bd od
                He Hw Hwd Hwo Hz Go Hg Hgd Hld Hvd) as H.
  eapply gamma_model_ext; [| | exact H]; [intros; reflexivity |].
  intros b p. simpl. destruct (Z.eqb b bd); [| reflexivity].
  unfold mem_write_slice, mem_read_slice.
  destruct ((od <=? p) && (p <? od + n)); [f_equal; lia | reflexivity].
Qed.


