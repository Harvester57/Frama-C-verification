(** * LmapBitwiseExt: O(log N) per-base combinators for [Lmap_bitwise]
    (preserving Layer 6 [Hptmap_core_rocq] structural sharing and fixing the
    non-canonical default-binding issue when [not default_is_bottom] in
    [lmap_bitwise.ml:361-367]) plus the 4 missing [Offsetmap.Make_bitwise]
    operations ([bo_add_binding_ival], [bo_is_single_interval],
    [bo_single_interval_value], [bo_is_same_value]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset IntIntervalsExt.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapBitwise LmapParam.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Missing [Offsetmap.Make_bitwise] operations (4 operations)     *)
(** ========================================================================= *)

(** 1. [Offsetmap.Make_bitwise.is_single_interval] ([offsetmap.ml:1897-1900]). *)
Definition bo_is_single_interval {V : Type} (bo : bit_offsetmap V) : bool :=
  match bo with
  | [(_, _, _)] => true
  | _ => false
  end.

(** 2. [Offsetmap.Make_bitwise.single_interval_value] ([offsetmap.ml:1902-1905]). *)
Definition bo_single_interval_value {V : Type} (bo : bit_offsetmap V) : option V :=
  match bo with
  | [(_, _, v)] => Some v
  | _ => None
  end.

(** 3. [Offsetmap.Make_bitwise.is_same_value] ([offsetmap.ml:1907-1911],
       fragmentation-independent). *)
Definition bo_is_same_value {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) (v : V) : bool :=
  forallb (fun s => lo_eqb ops (snd s) v) bo.

Theorem bo_is_single_interval_iff : forall V (bo : bit_offsetmap V),
  bo_is_single_interval bo = true <-> exists v, bo_single_interval_value bo = Some v.
Proof.
  intros V [| [[a b] v] [| s r]]; simpl.
  - split; [discriminate | intros [v H]; discriminate].
  - split; [intros _; exists v; reflexivity | intros _; reflexivity].
  - split; [discriminate | intros [w H]; discriminate].
Qed.

Theorem bo_single_interval_value_sound : forall V size (bo : bit_offsetmap V) v,
  wf_bo size bo -> bo_single_interval_value bo = Some v ->
  0 < size /\ forall p, 0 <= p < size -> bo_get p bo = Some v.
Proof.
  intros V size [| [[a b] w] [| s r]] v [Hsz Hwf] H; simpl in *; try discriminate.
  inversion H; subst w. destruct Hwf as (-> & Hle & Hsz_eq).
  split; [lia |]. intros p Hp.
  destruct (Z.leb_spec 0 p), (Z.leb_spec p b); simpl; try reflexivity; lia.
Qed.

Theorem bo_is_same_value_sound : forall V (ops : lat_ops V) vle (bo : bit_offsetmap V) v p x,
  lat_laws ops vle -> bo_is_same_value ops bo v = true -> bo_get p bo = Some x ->
  x = v.
Proof.
  intros V ops vle bo v p x HL Hs Hg.
  destruct (bo_get_In _ _ _ _ Hg) as (a & b & Hin & _).
  unfold bo_is_same_value in Hs. rewrite forallb_forall in Hs.
  apply (ll_eqb_sound _ _ HL). exact (Hs _ Hin).
Qed.

Theorem bo_is_same_value_default_eq : forall V (ops : lat_ops V) (bo : bit_offsetmap V),
  bo_is_same_value ops bo (lo_default ops) = bo_is_default ops bo.
Proof. reflexivity. Qed.

Theorem bo_is_same_value_create : forall V (ops : lat_ops V) size v,
  lo_eqb ops v v = true ->
  bo_is_same_value ops (bo_create size v) v = true.
Proof.
  intros V ops size v Hrefl. unfold bo_create, bo_is_same_value.
  destruct (size <=? 0); simpl; [reflexivity | rewrite Hrefl; reflexivity].
Qed.

(** 4. [Offsetmap.Make_bitwise.add_binding_ival] ([offsetmap.ml:2836-2841]):
       dynamic-[plevel] update from [ival_in_ext] + [size_or_top], using
       [IntIntervalsExt.trim_by_validity_ext] and
       [IntIntervalsExt.itv_from_ival_size_ext].  Strong updates are permitted
       only when [exact = true] AND the trimmed offset is a singleton. *)
Definition tr_offset_is_single (tr : tr_offset) : bool :=
  match tr with
  | TrSet [_] => true
  | TrInterval lo hi _ => Z.eqb lo hi
  | _ => false
  end.

Definition bo_add_binding_ival {V : Type} (ops : lat_ops V) (plevel : Z) (exact : bool)
  (val : base_validity) (offsets : ival_in_ext) (size : size_or_top) (v : V)
  (bo : bit_offsetmap V) : or_bottom (bit_offsetmap V) :=
  match size with
  | STop =>
      match validity_bounds val with
      | None => match val with VInvalid => Bottom | _ => Value bo end
      | Some (vmin, vmax) => Value (bo_add ops false vmin vmax v bo)
      end
  | SValue n =>
      if n <? 0 then Bottom
      else if n =? 0 then
        match val with VInvalid => Bottom | _ => Value bo end
      else
        let tr := trim_by_validity_ext offsets n val in
        let ex := exact && tr_offset_is_single tr in
        match tr with
        | TrInvalid => Bottom
        | TrSet l =>
            let itvs := itv_from_ival_size_ext plevel (IExtSet l) n in
            Value (bo_add_iset ops ex itvs v bo)
        | TrInterval lo hi modu =>
            let itvs :=
              itv_from_ival_size_ext plevel (IExtItv (Some lo) (Some hi) (lo mod modu) modu) n in
            Value (bo_add_iset ops ex itvs v bo)
        | TrOverlap lo hi =>
            Value (bo_add ops false lo hi v bo)
        end
  end.

Theorem bo_add_binding_ival_wf : forall V (ops : lat_ops V) plevel exact val offsets sz v bsz
  (bo bo' : bit_offsetmap V),
  wf_bo bsz bo ->
  bo_add_binding_ival ops plevel exact val offsets sz v bo = Value bo' ->
  wf_bo bsz bo'.
Proof.
  intros V ops plevel exact val offsets [n |] v bsz bo bo' Hwf H;
    unfold bo_add_binding_ival in H.
  - destruct (n <? 0); [discriminate |].
    destruct (n =? 0).
    + destruct val; try discriminate; inversion H; subst; exact Hwf.
    + destruct (trim_by_validity_ext offsets n val) as [| l | lo hi modu | lo hi];
        try discriminate; inversion H; subst;
        try (apply bo_add_iset_wf; exact Hwf);
        apply bo_add_wf; exact Hwf.
  - destruct (validity_bounds val) as [[vmin vmax] |].
    + inversion H; subst. apply bo_add_wf; exact Hwf.
    + destruct val; try discriminate; inversion H; subst; exact Hwf.
Qed.

Lemma tr_interval_wf_ival_ext : forall n val lo hi modu,
  wf_tr_offset n val (TrInterval lo hi modu) ->
  wf_ival_in_ext (IExtItv (Some lo) (Some hi) (lo mod modu) modu).
Proof.
  intros n val lo hi modu (Hn & Hsm & Hle & Hdiv & _ & _).
  simpl. pose proof (Z.mod_pos_bound lo modu ltac:(lia)) as Hmb.
  repeat split; try lia.
  pose proof (Z.div_mod (hi - lo) modu ltac:(lia)) as Hd.
  rewrite Hdiv in Hd.
  replace hi with (lo + ((hi - lo) / modu) * modu) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma tr_interval_gamma_ival_ext : forall n val lo hi modu o,
  wf_tr_offset n val (TrInterval lo hi modu) ->
  tr_offset_covers n (TrInterval lo hi modu) o ->
  gamma_ival_in_ext (IExtItv (Some lo) (Some hi) (lo mod modu) modu) o.
Proof.
  intros n val lo hi modu o (Hn & Hsm & Hle & Hdiv & _ & _) [Hbounds Hmod].
  simpl. repeat split; try lia.
  pose proof (Z.div_mod (o - lo) modu ltac:(lia)) as Hd.
  rewrite Hmod in Hd.
  replace o with (lo + ((o - lo) / modu) * modu) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma tr_offset_is_single_uniq : forall n tr o1 o2,
  tr_offset_is_single tr = true ->
  tr_offset_covers n tr o1 ->
  tr_offset_covers n tr o2 ->
  o1 = o2.
Proof.
  intros n [| [| a [| b r]] | lo hi modu | lo hi] o1 o2 Hs H1 H2;
    simpl in *; try discriminate; try contradiction.
  - destruct H1 as [<- | []]; destruct H2 as [<- | []]; reflexivity.
  - apply Z.eqb_eq in Hs. lia.
Qed.

(** Soundness of [bo_add_binding_ival] for any concrete valid write at offset [o]
    of size [n > 0] (whether [exact] is [true] or [false]):
    - every written bit [p] in [[o .. o + n - 1]] is bounded above by the new value;
    - every bit [p] outside [[o .. o + n - 1]] keeps its previous value bound. *)
Theorem bo_add_binding_ival_sound : forall V (ops : lat_ops V) vle plevel exact val offsets n v
  (bo : bit_offsetmap V) o,
  lat_laws ops vle ->
  wf_ival_in_ext offsets ->
  gamma_ival_in_ext offsets o ->
  valid_access val o n ->
  exists bo',
    bo_add_binding_ival ops plevel exact val offsets (SValue n) v bo = Value bo' /\
    forall p w, bo_get p bo = Some w ->
      exists y, bo_get p bo' = Some y /\
        (o <= p < o + n -> vle v y) /\
        (~ (o <= p < o + n) -> vle w y).
Proof.
  intros V ops vle plevel exact val offsets n v bo o HL Hwf_off Hgo Hva.
  pose proof Hva as [Hn _].
  unfold bo_add_binding_ival.
  replace (n <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (trim_by_validity_ext_wf offsets n val Hwf_off) as Hwf_tr.
  pose proof (trim_by_validity_ext_sound offsets n val o Hwf_off Hgo Hva) as Hcov.
  destruct (trim_by_validity_ext offsets n val) as [| l | lo hi modu | lo hi] eqn:Etr;
    simpl in Hcov; [contradiction | | |].
  - (* TrSet l *)
    eexists. split; [reflexivity |].
    intros p w Hgw.
    set (itvs := itv_from_ival_size_ext plevel (IExtSet l) n).
    destruct (bo_get_add_iset V ops vle (exact && tr_offset_is_single (TrSet l)) itvs v bo p w HL Hgw)
      as (y & Hy & Hin & Hout & Hweak).
    exists y. split; [exact Hy |]. split.
    + intros Hp. apply Hin. apply itvs_memb_spec.
      eapply itv_from_ival_size_ext_sound; [exact I | exact Hcov | exact Hp].
    + intros Hnot.
      destruct (exact && tr_offset_is_single (TrSet l)) eqn:Eex.
      * apply andb_true_iff in Eex. destruct Eex as [_ Hs].
        destruct (itvs_memb itvs p) eqn:Em.
        -- apply itvs_memb_spec in Em.
           destruct (proj1 (proj1 (itv_from_ival_size_ext_set_exact plevel l n p Hn)) Em)
             as [o' [Ho' Hp']].
           pose proof (tr_offset_is_single_uniq n (TrSet l) o o' Hs Hcov Ho') as Eq.
           subst o'. contradiction.
        -- rewrite (Hout eq_refl). apply (ll_refl _ _ HL).
      * apply Hweak. reflexivity.
  - (* TrInterval lo hi modu *)
    eexists. split; [reflexivity |].
    intros p w Hgw.
    set (iv' := IExtItv (Some lo) (Some hi) (lo mod modu) modu).
    set (itvs := itv_from_ival_size_ext plevel iv' n).
    assert (Hwf' : wf_ival_in_ext iv') by (eapply tr_interval_wf_ival_ext; exact Hwf_tr).
    assert (Hgo' : gamma_ival_in_ext iv' o) by (eapply tr_interval_gamma_ival_ext; eassumption).
    destruct (bo_get_add_iset V ops vle (exact && tr_offset_is_single (TrInterval lo hi modu)) itvs v bo p w HL Hgw)
      as (y & Hy & Hin & Hout & Hweak).
    exists y. split; [exact Hy |]. split.
    + intros Hp. apply Hin. apply itvs_memb_spec.
      eapply itv_from_ival_size_ext_sound; [exact Hwf' | exact Hgo' | exact Hp].
    + intros Hnot.
      destruct (exact && tr_offset_is_single (TrInterval lo hi modu)) eqn:Eex.
      * apply andb_true_iff in Eex. destruct Eex as [_ Hs].
        simpl in Hs. apply Z.eqb_eq in Hs. subst hi.
        destruct (itvs_memb itvs p) eqn:Em.
        -- apply itvs_memb_spec in Em.
           assert (Eo : o = lo) by lia. subst o.
           unfold itvs, iv', itv_from_ival_size_ext in Em.
           destruct Hwf_tr as (_ & Hsm & _ & _ & _ & _).
           replace (n <=? 0) with false in Em by (symmetry; apply Z.leb_gt; lia).
           replace (modu <=? 0) with false in Em by (symmetry; apply Z.leb_gt; lia).
           replace (lo <? lo) with false in Em by (symmetry; apply Z.ltb_ge; lia).
           destruct (modu <=? n) eqn:Hmn.
           ++ simpl in Em. destruct Em as [Em | []]. exfalso. apply Hnot. lia.
           ++ destruct ((lo - lo) / modu + 1 <=? plevel).
              ** rewrite Z.sub_diag, Z.div_0_l in Em by lia. simpl in Em.
                 destruct Em as [Em | []]. exfalso. apply Hnot. lia.
              ** simpl in Em. destruct Em as [Em | []]. exfalso. apply Hnot. lia.
        -- rewrite (Hout eq_refl). apply (ll_refl _ _ HL).
      * apply Hweak. reflexivity.
  - (* TrOverlap lo hi *)
    eexists. split; [reflexivity |].
    intros p w Hgw. rewrite bo_get_add, Hgw.
    eexists. split; [reflexivity |].
    destruct ((lo <=? p) && (p <=? hi)) eqn:Eb; simpl.
    + split; [intros _; apply (ll_join_r _ _ HL) | intros _; apply (ll_join_l _ _ HL)].
    + split.
      * intros Hp. exfalso.
        apply andb_false_iff in Eb. destruct Eb as [Eb | Eb];
          [apply Z.leb_gt in Eb | apply Z.leb_gt in Eb]; lia.
      * intros _. apply (ll_refl _ _ HL).
Qed.

(** Soundness of [bo_add_binding_ival] for imprecise [STop] size: weakly joins
    every valid bit with [v] while preserving all other bits. *)
Theorem bo_add_binding_ival_top_size_sound : forall V (ops : lat_ops V) vle plevel exact val offsets v
  (bo : bit_offsetmap V) o n,
  lat_laws ops vle ->
  valid_access val o n ->
  exists bo',
    bo_add_binding_ival ops plevel exact val offsets STop v bo = Value bo' /\
    forall p w, bo_get p bo = Some w ->
      exists y, bo_get p bo' = Some y /\
        (o <= p < o + n -> vle v y) /\
        vle w y.
Proof.
  intros V ops vle plevel exact val offsets v bo o n HL [Hn Hva].
  unfold bo_add_binding_ival.
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| contradiction].
  eexists. split; [reflexivity |].
  intros p w Hgw. rewrite bo_get_add, Hgw. eexists. split; [reflexivity |].
  destruct ((vmin <=? p) && (p <=? vmax)) eqn:Eb; simpl.
  - split; [intros _; apply (ll_join_r _ _ HL) | apply (ll_join_l _ _ HL)].
  - split; [| apply (ll_refl _ _ HL)].
    intros Hp. exfalso.
    apply andb_false_iff in Eb. destruct Eb as [Eb | Eb];
      apply Z.leb_gt in Eb; lia.
Qed.

(** ========================================================================= *)
(** Section 2: Per-base O(log N) combinators for [Lmap_bitwise]               *)
(** ========================================================================= *)

(** Top-level [Bottom | Top | Map m] wrappers preserving Hptmap sharing. *)
Definition lmb_top_bot_is_bottom {M : Type} (st : lmap_state M) : bool :=
  lm_is_bottom st.

Definition lmb_top_bot_is_empty {M : Type} (m_is_empty : M -> bool) (st : lmap_state M) : bool :=
  lm_is_empty_map m_is_empty st.

Definition lmb_top_bot_join {M : Type} (m_join : M -> M -> M)
  (s1 s2 : lmap_state M) : lmap_state M :=
  match s1, s2 with
  | LMTop, _ | _, LMTop => LMTop
  | LMBottom, s | s, LMBottom => s
  | LMMap m1, LMMap m2 => LMMap (m_join m1 m2)
  end.

Definition lmb_top_bot_is_included {M : Type} (m_is_included : M -> M -> bool)
  (s1 s2 : lmap_state M) : bool :=
  match s1, s2 with
  | _, LMTop => true
  | LMTop, _ => false
  | LMBottom, _ => true
  | _, LMBottom => false
  | LMMap m1, LMMap m2 => m_is_included m1 m2
  end.

Definition lmb_top_bot_add_base {M : Type} (m_add_base : M -> M)
  (st : lmap_state M) : lmap_state M :=
  match st with
  | LMBottom => LMBottom
  | LMTop => LMTop
  | LMMap m => LMMap (m_add_base m)
  end.

Definition lmb_top_bot_remove_base {M : Type} (m_remove_base : M -> M)
  (st : lmap_state M) : lmap_state M :=
  lm_remove_base_step m_remove_base st.

Definition lmb_top_bot_filter_base {M : Type} (m_filter_base : M -> M)
  (st : lmap_state M) : lmap_state M :=
  lm_filter_base_step m_filter_base st.

Definition lmb_top_bot_map {M : Type} (m_map : M -> M)
  (st : lmap_state M) : lmap_state M :=
  match st with
  | LMBottom => LMBottom
  | LMTop => LMTop
  | LMMap m => LMMap (m_map m)
  end.

(** Per-base O(log N) join decision combinator for [Lmap_bitwise.join_on_map].
    Handles BOTH [lo_default_is_bottom ops = true] and [false] AND restores
    canonicality (Trap #15 in [lmap_bitwise.ml:361-367]): returning [None] via
    [bo_canon] whenever the joined offsetmap reverts to [lo_default ops] so
    [Hptmap.merge] drops default bindings instead of violating canonicality! *)
Definition lmb_join_base_step {V : Type} (ops : lat_ops V) (default_bo : bit_offsetmap V)
  (o1 o2 : option (bit_offsetmap V)) : option (bit_offsetmap V) :=
  if lo_default_is_bottom ops then
    match o1, o2 with
    | Some b1, Some b2 => bo_canon ops (bo_join ops b1 b2)
    | Some b1, None => bo_canon ops b1
    | None, Some b2 => bo_canon ops b2
    | None, None => None
    end
  else
    match o1, o2 with
    | Some b1, Some b2 => bo_canon ops (bo_join ops b1 b2)
    | Some b1, None => bo_canon ops (bo_join ops b1 default_bo)
    | None, Some b2 => bo_canon ops (bo_join ops default_bo b2)
    | None, None => None
    end.

(** Per-base O(log N) inclusion decision combinator for [Lmap_bitwise.is_included_map]. *)
Definition lmb_is_included_base_step {V : Type} (ops : lat_ops V) (default_bo : bit_offsetmap V)
  (o1 o2 : option (bit_offsetmap V)) : bool :=
  match o1, o2 with
  | None, None => true
  | Some b1, Some b2 => bo_is_included ops b1 b2
  | None, Some b2 =>
      if lo_default_is_bottom ops then true else bo_is_included ops default_bo b2
  | Some b1, None => bo_is_included ops b1 default_bo
  end.

(** Per-base O(log N) update combinator for [Lmap_bitwise.add_binding]. *)
Definition lmb_add_binding_base_step {V : Type} (ops : lat_ops V) (exact : bool)
  (s : int_intervals) (v : V) (base_bo : option (bit_offsetmap V))
  : option (bit_offsetmap V) :=
  match base_bo with
  | None => None
  | Some bo => bo_canon ops (bo_add_iset ops exact s v bo)
  end.

(** Per-base O(log N) accumulation combinator for [Lmap_bitwise.find]. *)
Definition lmb_find_base_step {V : Type} (ops : lat_ops V) (s : int_intervals)
  (base_bo : option (bit_offsetmap V)) (acc : option V) : option V :=
  match base_bo with
  | None => acc
  | Some bo => opt_join ops acc (bo_find_iset ops s bo)
  end.

(** ========================================================================= *)
(** Section 3: Soundness and canonicality proofs for [Lmap_bitwise] steps     *)
(** ========================================================================= *)

Definition opt_bo_get {V : Type} (ops : lat_ops V) (size : Z)
  (o : option (bit_offsetmap V)) (p : Z) : option V :=
  match o with
  | Some bo => bo_get p bo
  | None => if (0 <=? p) && (p <? size) then Some (lo_default ops) else None
  end.

Lemma opt_bo_get_canon : forall V (ops : lat_ops V) vle size (bo : bit_offsetmap V) p,
  lat_laws ops vle -> wf_bo size bo -> 0 <= p < size ->
  opt_bo_get ops size (bo_canon ops bo) p = bo_get p bo.
Proof.
  intros V ops vle size bo p HL Hwf Hp. unfold bo_canon.
  destruct (bo_is_default ops bo) eqn:Ed; simpl; [| reflexivity].
  replace ((0 <=? p) && (p <? size)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  destruct (bo_get_cover _ _ _ _ p (proj2 Hwf) Hp) as [x Hx].
  rewrite Hx. rewrite (bo_is_default_get _ _ _ _ _ _ HL Ed Hx). reflexivity.
Qed.

Theorem lmb_join_base_step_wf : forall V (ops : lat_ops V) size o1 o2 bo,
  0 <= size ->
  (match o1 with Some b1 => wf_bo size b1 | None => True end) ->
  (match o2 with Some b2 => wf_bo size b2 | None => True end) ->
  lmb_join_base_step ops (bo_create size (lo_default ops)) o1 o2 = Some bo ->
  wf_bo size bo /\ bo_is_default ops bo = false.
Proof.
  intros V ops size o1 o2 bo Hsz H1 H2 H. unfold lmb_join_base_step in H.
  assert (Hdef : wf_bo size (bo_create size (lo_default ops))) by (apply bo_create_wf; exact Hsz).
  assert (Hcanon : forall b, wf_bo size b -> bo_canon ops b = Some bo ->
                    wf_bo size bo /\ bo_is_default ops bo = false).
  { intros b Hb Hc. unfold bo_canon in Hc.
    destruct (bo_is_default ops b) eqn:Ed; [discriminate |].
    inversion Hc; subst bo. split; [exact Hb | exact Ed]. }
  destruct (lo_default_is_bottom ops).
  - destruct o1 as [b1 |], o2 as [b2 |]; try discriminate;
      (eapply Hcanon; [| exact H]); try apply bo_join_wf; assumption.
  - destruct o1 as [b1 |], o2 as [b2 |]; try discriminate;
      (eapply Hcanon; [| exact H]); try apply bo_join_wf; assumption.
Qed.

Theorem lmb_join_base_step_sound : forall V (ops : lat_ops V) vle size o1 o2 p x,
  lat_laws ops vle -> 0 <= size -> 0 <= p < size ->
  (match o1 with Some b1 => wf_bo size b1 | None => True end) ->
  (match o2 with Some b2 => wf_bo size b2 | None => True end) ->
  (opt_bo_get ops size o1 p = Some x \/ opt_bo_get ops size o2 p = Some x) ->
  exists y,
    opt_bo_get ops size (lmb_join_base_step ops (bo_create size (lo_default ops)) o1 o2) p = Some y /\
    vle x y.
Proof.
  intros V ops vle size o1 o2 p x HL Hsz Hp Hw1 Hw2 Hor.
  set (def := bo_create size (lo_default ops)).
  assert (Hdef_wf : wf_bo size def) by (apply bo_create_wf; exact Hsz).
  assert (Hdef_get : bo_get p def = Some (lo_default ops)).
  { unfold def. rewrite bo_get_create.
    replace ((0 <=? p) && (p <? size)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity. }
  assert (Hrange : (0 <=? p) && (p <? size) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold lmb_join_base_step.
  destruct (lo_default_is_bottom ops) eqn:Edib.
  - destruct o1 as [b1 |], o2 as [b2 |]; simpl in *.
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL (bo_join_wf _ _ _ _ _ Hw1) Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw1) Hp) as [x1 Hx1].
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw2) Hp) as [x2 Hx2].
      rewrite (bo_get_join _ _ _ _ _ _ _ _ Hw2 Hx1 Hx2).
      eexists; split; [reflexivity |].
      destruct Hor as [H | H]; [rewrite Hx1 in H; inversion H; subst; apply (ll_join_l _ _ HL)
                               | rewrite Hx2 in H; inversion H; subst; apply (ll_join_r _ _ HL)].
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL Hw1 Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw1) Hp) as [x1 Hx1].
      rewrite Hx1. eexists; split; [reflexivity |].
      destruct Hor as [H | H].
      * rewrite Hx1 in H. inversion H; subst. apply (ll_refl _ _ HL).
      * rewrite Hrange in H. inversion H; subst. apply (ll_default_bottom _ _ HL Edib).
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL Hw2 Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw2) Hp) as [x2 Hx2].
      rewrite Hx2. eexists; split; [reflexivity |].
      destruct Hor as [H | H].
      * rewrite Hrange in H. inversion H; subst. apply (ll_default_bottom _ _ HL Edib).
      * rewrite Hx2 in H. inversion H; subst. apply (ll_refl _ _ HL).
    + rewrite Hrange in *. eexists; split; [reflexivity |].
      destruct Hor as [H | H]; inversion H; subst; apply (ll_refl _ _ HL).
  - destruct o1 as [b1 |], o2 as [b2 |]; simpl in *.
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL (bo_join_wf _ _ _ _ _ Hw1) Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw1) Hp) as [x1 Hx1].
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw2) Hp) as [x2 Hx2].
      rewrite (bo_get_join _ _ _ _ _ _ _ _ Hw2 Hx1 Hx2).
      eexists; split; [reflexivity |].
      destruct Hor as [H | H]; [rewrite Hx1 in H; inversion H; subst; apply (ll_join_l _ _ HL)
                               | rewrite Hx2 in H; inversion H; subst; apply (ll_join_r _ _ HL)].
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL (bo_join_wf _ _ _ _ _ Hw1) Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw1) Hp) as [x1 Hx1].
      rewrite (bo_get_join _ _ _ _ _ _ _ _ Hdef_wf Hx1 Hdef_get).
      eexists; split; [reflexivity |].
      destruct Hor as [H | H].
      * rewrite Hx1 in H. inversion H; subst. apply (ll_join_l _ _ HL).
      * rewrite Hrange in H. inversion H; subst. apply (ll_join_r _ _ HL).
    + rewrite (opt_bo_get_canon _ _ vle _ _ _ HL (bo_join_wf _ _ _ _ _ Hdef_wf) Hp).
      destruct (bo_get_cover _ _ _ _ p (proj2 Hw2) Hp) as [x2 Hx2].
      rewrite (bo_get_join _ _ _ _ _ _ _ _ Hw2 Hdef_get Hx2).
      eexists; split; [reflexivity |].
      destruct Hor as [H | H].
      * rewrite Hrange in H. inversion H; subst. apply (ll_join_l _ _ HL).
      * rewrite Hx2 in H. inversion H; subst. apply (ll_join_r _ _ HL).
    + rewrite Hrange in *. eexists; split; [reflexivity |].
      destruct Hor as [H | H]; inversion H; subst; apply (ll_refl _ _ HL).
Qed.

(** Trap #15 canonicality witness: when [default_is_bottom = false] (e.g. bool
    lattice with [default = true]), joining [{b -> false}] with [empty] yields
    [None] (canonical empty map), whereas upstream [LBase.generic_join] in
    [lmap_bitwise.ml:367] leaves a non-canonical [{b -> true}] binding. *)
Theorem lmb_join_base_step_canonical_default_not_bottom :
  lmb_join_base_step (bool_lat_ops false) (bo_create 8 true)
    (Some (bo_create 8 false)) None = None.
Proof. vm_compute. reflexivity. Qed.

Theorem lmb_is_included_base_step_sound : forall V (ops : lat_ops V) vle size o1 o2 p x y,
  lat_laws ops vle -> 0 <= size -> 0 <= p < size ->
  lmb_is_included_base_step ops (bo_create size (lo_default ops)) o1 o2 = true ->
  opt_bo_get ops size o1 p = Some x ->
  opt_bo_get ops size o2 p = Some y ->
  vle x y.
Proof.
  intros V ops vle size o1 o2 p x y HL Hsz Hp Hi H1 H2.
  assert (Hrange : (0 <=? p) && (p <? size) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (Hdef_get : bo_get p (bo_create size (lo_default ops)) = Some (lo_default ops))
    by (rewrite bo_get_create, Hrange; reflexivity).
  unfold lmb_is_included_base_step in Hi.
  destruct o1 as [b1 |], o2 as [b2 |]; simpl in *.
  - eapply bo_is_included_sound; eassumption.
  - rewrite Hrange in H2. inversion H2; subst y.
    eapply bo_is_included_sound; [exact HL | exact Hi | exact H1 | exact Hdef_get].
  - rewrite Hrange in H1. inversion H1; subst x.
    destruct (lo_default_is_bottom ops) eqn:Edib.
    + apply (ll_default_bottom _ _ HL Edib).
    + eapply bo_is_included_sound; [exact HL | exact Hi | exact Hdef_get | exact H2].
  - rewrite Hrange in H1, H2. inversion H1; inversion H2; subst. apply (ll_refl _ _ HL).
Qed.

Theorem lmb_add_binding_base_step_sound : forall V (ops : lat_ops V) vle exact s v size bo p w,
  lat_laws ops vle -> wf_bo size bo -> 0 <= p < size -> bo_get p bo = Some w ->
  exists y,
    opt_bo_get ops size (lmb_add_binding_base_step ops exact s v (Some bo)) p = Some y /\
    (itvs_memb s p = true -> vle v y) /\
    (itvs_memb s p = false -> y = w) /\
    (exact = false -> vle w y).
Proof.
  intros V ops vle exact s v size bo p w HL Hwf Hp Hgw.
  unfold lmb_add_binding_base_step.
  rewrite (opt_bo_get_canon _ _ vle _ _ _ HL (bo_add_iset_wf _ _ _ _ _ _ _ Hwf) Hp).
  apply bo_get_add_iset; assumption.
Qed.

Theorem lmb_find_base_step_sound : forall V (ops : lat_ops V) vle s base_bo acc p x,
  lat_laws ops vle ->
  ((exists bo, base_bo = Some bo /\ gamma_itvs s p /\ bo_get p bo = Some x) \/
   acc = Some x) ->
  exists y, lmb_find_base_step ops s base_bo acc = Some y /\ vle x y.
Proof.
  intros V ops vle s base_bo acc p x HL H. unfold lmb_find_base_step.
  destruct H as [(bo & Ebo & Hs & Hg) | Eacc].
  - rewrite Ebo.
    destruct (bo_find_iset_sound _ _ _ _ _ _ _ HL Hs Hg) as (y & Hy & Hxy).
    destruct (opt_join_r _ _ _ acc _ _ HL Hy) as (z & Hz & Hyz).
    exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
  - rewrite Eacc. destruct base_bo as [bo |].
    + apply (opt_join_l _ _ _ (Some x) _ _ HL eq_refl).
    + exists x. split; [reflexivity | apply (ll_refl _ _ HL)].
Qed.

Theorem lmb_top_bot_join_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_join : M -> M -> M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_join m1 m2) x) ->
  (gamma_lmap_state gamma_m s1 s \/ gamma_lmap_state gamma_m s2 s) ->
  gamma_lmap_state gamma_m (lmb_top_bot_join m_join s1 s2) s.
Proof.
  intros M S gamma_m m_join [| | m1] [| | m2] s Hj H; simpl in *; try tauto.
  apply Hj. exact H.
Qed.

Theorem lmb_top_bot_is_included_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_is_included : M -> M -> bool) s1 s2 s,
  (forall m1 m2, m_is_included m1 m2 = true -> forall x, gamma_m m1 x -> gamma_m m2 x) ->
  lmb_top_bot_is_included m_is_included s1 s2 = true ->
  gamma_lmap_state gamma_m s1 s ->
  gamma_lmap_state gamma_m s2 s.
Proof.
  intros M S gamma_m m_is_included [| | m1] [| | m2] s Hi H G; simpl in *;
    try contradiction; try discriminate; try exact I.
  exact (Hi m1 m2 H s G).
Qed.

Theorem lmb_top_bot_is_bottom_spec : forall M (st : lmap_state M),
  lmb_top_bot_is_bottom st = true <-> st = LMBottom.
Proof. intros M st; exact (lm_is_bottom_spec M st). Qed.

Theorem lmb_top_bot_is_empty_spec : forall M (m_is_empty : M -> bool) (st : lmap_state M),
  lmb_top_bot_is_empty m_is_empty st = true <->
  exists m, st = LMMap m /\ m_is_empty m = true.
Proof. intros M m_is_empty st; exact (lm_is_empty_map_spec M m_is_empty st). Qed.

Theorem lmb_top_bot_add_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_add_base : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_add_base m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lmb_top_bot_add_base m_add_base st) (f_conc s).
Proof.
  intros M S gamma_m m_add_base f_conc [| | m] s Hadd Hs; simpl in *;
    try contradiction; try exact I.
  exact (Hadd m s Hs).
Qed.

Theorem lmb_top_bot_remove_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_remove_base : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_remove_base m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lmb_top_bot_remove_base m_remove_base st) (f_conc s).
Proof.
  intros M S gamma_m m_remove_base f_conc st s Hrem Hs.
  exact (lm_remove_base_step_sound M S gamma_m m_remove_base f_conc st s Hrem Hs).
Qed.

Theorem lmb_top_bot_filter_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_filter_base : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_filter_base m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lmb_top_bot_filter_base m_filter_base st) (f_conc s).
Proof.
  intros M S gamma_m m_filter_base f_conc st s Hflt Hs.
  exact (lm_filter_base_step_sound M S gamma_m m_filter_base f_conc st s Hflt Hs).
Qed.

Theorem lmb_top_bot_map_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_map : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_map m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lmb_top_bot_map m_map st) (f_conc s).
Proof.
  intros M S gamma_m m_map f_conc [| | m] s Hmap Hs; simpl in *;
    try contradiction; try exact I.
  exact (Hmap m s Hs).
Qed.
