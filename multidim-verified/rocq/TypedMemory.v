From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes Segmentation AbstractStructure.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** The typed memory tree: Frama-C 34.0~beta                                  *)
(** [src/plugins/eva/domains/multidim/typed_memory.ml].                       *)
(**                                                                           *)
(** The operations on arrays, structures and disjunctions are the generic     *)
(** ones of [Segmentation.v] and [AbstractStructure.v], instantiated on       *)
(** [mem].  Upstream ties the knot with recursive modules; here the           *)
(** functions that are not structural take a fuel and answer the raw bits     *)
(** when it runs out.                                                         *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Configuration and conversions                                          *)
(** ------------------------------------------------------------------------- *)

(** [cfg_disj] is [-eva-multidim-disjunctive-invariants], [cfg_limit] the
    segment limit, and [cfg_keys] the fields of a struct that may be keys of
    a disjunction. *)
Record cfg : Type := mk_cfg {
  cfg_disj : bool;
  cfg_limit : nat;
  cfg_keys : comp_id -> list field_id
}.

Definition of_strc (ci : comp_id) (s : strc mem) : mem := MStruct ci (st_pad s) (st_flds s).

Definition of_sgm (cell : mtyp) (s : sgm mem) : mem :=
  MArray cell (sg_start s) (sg_segs s) (sg_pad s).

Definition to_strc0 (m : mem) : strc mem :=
  match m with
  | MStruct _ pad flds => mk_strc pad flds
  | _ => st_of_raw (raw m)
  end.

Definition to_d (cases : list (valuation * mem)) : disj mem :=
  map (fun c => (fst c, to_strc0 (snd c))) cases.

Definition of_d (ci : comp_id) (d : disj mem) : list (valuation * mem) :=
  map (fun c => (fst c, of_strc ci (snd c))) d.

Lemma of_strc_sound : forall e ci (s : strc mem) t,
  strc_sat (gamma e) s (as_str t) -> gamma e (of_strc ci s) t.
Proof.
  intros e ci s t H. exact (proj1 (strc_sat_flds mem (gamma e) s (as_str t)) H).
Qed.

Lemma to_strc0_sound : forall e m t, gamma e m t -> strc_sat (gamma e) (to_strc0 m) (as_str t).
Proof.
  intros e m t Hg.
  destruct m as [b|v ty|ci pad flds|ci cases|fi pad m|cell st sg pd]; cbn [to_strc0];
    try (apply st_of_raw_sound; intros fj; apply leaves_as_str; eapply raw_sound; exact Hg).
  exact (proj2 (strc_sat_flds mem (gamma e) (mk_strc pad flds) (as_str t)) Hg).
Qed.

Lemma to_d_sound : forall e cases t,
  cases_sat (gamma e) cases t -> dj_sat (gamma e) (to_d cases) (as_str t).
Proof.
  intros e cases t H. apply cases_sat_ex in H. destruct H as [c [Hin Hc]].
  exists (fst c, to_strc0 (snd c)). split.
  - apply (in_map (fun c => (fst c, to_strc0 (snd c)))). exact Hin.
  - apply to_strc0_sound. exact Hc.
Qed.

Lemma of_d_sound : forall e ci (d : disj mem) t,
  dj_sat (gamma e) d (as_str t) -> gamma e (MDisj ci (of_d ci d)) t.
Proof.
  intros e ci d t [c [Hin Hc]]. cbn [gamma]. apply cases_sat_ex.
  exists (fst c, of_strc ci (snd c)). split.
  - apply (in_map (fun c => (fst c, of_strc ci (snd c)))). exact Hin.
  - apply of_strc_sound. exact Hc.
Qed.

Lemma of_sgm_sound : forall e cell (s : sgm mem) t,
  sgm_sat (gamma e) (eval_bound e) s (as_arr t) -> gamma e (of_sgm cell s) t.
Proof. intros e cell s t H. exact H. Qed.

(** The contents and the residue that member [fi] shows in a tree. *)
Definition uv (t : ctree) (fi : field_id) (tg rg : ctree) : Prop :=
  match t with
  | CUnion a t0 r => uview a fi t0 r tg rg
  | _ => tg = t /\ rg = t
  end.

Lemma gamma_union_iff : forall e fi pad v t,
  gamma e (MUnion fi pad v) t <->
  forall tg rg, uv t fi tg rg -> gamma e v tg /\ leaves_sat (gamma_bit pad) rg.
Proof.
  intros e fi pad v t. destruct t as [x|cells|f|a t0 r]; simpl.
  - split; [intros H tg rg [E1 E2]; subst; exact H | intros H; exact (H _ _ (conj eq_refl eq_refl))].
  - split; [intros H tg rg [E1 E2]; subst; exact H | intros H; exact (H _ _ (conj eq_refl eq_refl))].
  - split; [intros H tg rg [E1 E2]; subst; exact H | intros H; exact (H _ _ (conj eq_refl eq_refl))].
  - split; intros H; exact H.
Qed.

Lemma uv_leaves : forall b t fi tg rg,
  leaves_sat (gamma_bit b) t -> uv t fi tg rg ->
  leaves_sat (gamma_bit b) tg /\ leaves_sat (gamma_bit b) rg.
Proof.
  intros b t fi tg rg H Hu. destruct t as [x|cells|f|a t0 r]; simpl in Hu;
    try (destruct Hu as [E1 E2]; subst; split; exact H).
  simpl in H. destruct H as [H1 H2].
  destruct Hu as [[_ [E1 E2]] | [_ [P1 P2]]].
  - subst. split; assumption.
  - split; [apply P1 | apply P2]; assumption.
Qed.

Lemma uv_ex : forall t fi, exists tg rg, uv t fi tg rg.
Proof.
  intros t fi. destruct t as [x|cells|f|a t0 r]; simpl;
    try (eexists; eexists; split; reflexivity).
  exists t0, r. apply uview_self.
Qed.

Lemma raw_join_l : forall e b1 b2 t, leaves_sat (gamma_bit b1) t -> gamma e (MRaw (bit_join b1 b2)) t.
Proof. intros e b1 b2 t H. simpl. apply leaves_sat_join_l. exact H. Qed.

Lemma raw_join_r : forall e b1 b2 t, leaves_sat (gamma_bit b2) t -> gamma e (MRaw (bit_join b1 b2)) t.
Proof. intros e b1 b2 t H. simpl. apply leaves_sat_join_r. exact H. Qed.

(** The join of the bits of two memories. *)
Definition collapse (m1 m2 : mem) : mem := MRaw (bit_join (raw m1) (raw m2)).

Lemma collapse_l : forall e m1 m2 t, gamma e m1 t -> gamma e (collapse m1 m2) t.
Proof. intros e m1 m2 t H. apply raw_join_l. eapply raw_sound. exact H. Qed.

Lemma collapse_r : forall e m1 m2 t, gamma e m2 t -> gamma e (collapse m1 m2) t.
Proof. intros e m1 m2 t H. apply raw_join_r. eapply raw_sound. exact H. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Constructors, [to_value], [to_singleton_int]                           *)
(** ------------------------------------------------------------------------- *)

Definition tm_top : mem := MRaw bit_top.
Definition tm_zero : mem := MRaw bit_zero.

Definition tm_is_top (m : mem) : bool :=
  match m with
  | MRaw (BAny BasesTop MaybeUninit) => true
  | _ => false
  end.

Theorem tm_top_sound : forall e t, gamma e tm_top t.
Proof.
  intros e t. simpl. induction t as [v|cells IH|f IH|a t1 IH1 r IHr]; simpl; auto.
  apply gamma_bit_top.
Qed.

Theorem tm_zero_sound : forall e t, leaves_sat (gamma_bit bit_zero) t -> gamma e tm_zero t.
Proof. intros e t H. exact H. Qed.

Theorem tm_is_top_sound : forall e m t, tm_is_top m = true -> gamma e m t.
Proof.
  intros e m t H. destruct m as [b| | | | |]; try discriminate.
  destruct b as [|i|bs i]; try discriminate. destruct bs; try discriminate.
  destruct i; try discriminate. apply tm_top_sound.
Qed.

Definition of_value (ty : mtyp) (v : mval) : mem := MScalar v ty.

Definition to_value (ty : mtyp) (m : mem) : mval :=
  match m with
  | MScalar v t => if are_typ_compatible t ty then v else mv_of_bit (raw m)
  | _ => mv_of_bit (raw m)
  end.

Lemma to_value_sound : forall e ty m c,
  gamma e m c -> leaves_sat (gamma_mval (to_value ty m)) c.
Proof.
  intros e ty m c Hg.
  assert (Hraw : leaves_sat (gamma_mval (mv_of_bit (raw m))) c).
  { eapply leaves_sat_impl; [intros x; apply mv_of_bit_sound | eapply raw_sound; exact Hg]. }
  destruct m as [b|v t|ci pad flds|ci cases|fi pad m|cell st sg pd]; cbn [to_value];
    try exact Hraw.
  destruct (are_typ_compatible t ty); [exact Hg | exact Hraw].
Qed.

Fixpoint tm_toint (m : mem) : option Z :=
  match m with
  | MScalar v _ => mv_to_integer v
  | MRaw (BZero _) => Some 0
  | MUnion _ _ m' => tm_toint m'
  | _ => None
  end.

Fixpoint mem_size (m : mem) : nat :=
  match m with
  | MRaw _ => 1%nat
  | MScalar _ _ => 1%nat
  | MStruct _ _ flds => S (fold_right (fun kv acc => (mem_size (snd kv) + acc)%nat) 0%nat flds)
  | MDisj _ cases => S (fold_right (fun c acc => (mem_size (snd c) + acc)%nat) 0%nat cases)
  | MUnion _ _ v => S (mem_size v)
  | MArray _ _ segs _ => S (fold_right (fun s acc => (mem_size (fst s) + acc)%nat) 0%nat segs)
  end.

(** ------------------------------------------------------------------------- *)
(** 3. [weak_erase]                                                           *)
(** ------------------------------------------------------------------------- *)

(** The memory, or anything made of the bits [b].  Two deviations from
    upstream: an array becomes its raw bits (upstream keeps the bounds of the
    segmentation, which says that they are ordered in the erased state too),
    and the cases of a disjunction are erased one by one (upstream merges
    them in one structure first). *)
Fixpoint tm_weak_erase (b : bit) (m : mem) {struct m} : mem :=
  match m with
  | MRaw b' => MRaw (bit_join b' b)
  | MScalar v ty =>
    if bit_is_any b then MRaw (bit_join (mv_to_bit v) b)
    else MScalar (mv_join (mv_of_bit b) v) ty
  | MStruct ci pad flds =>
    MStruct ci (bit_join b pad) (map (fun kv => (fst kv, tm_weak_erase b (snd kv))) flds)
  | MDisj ci cases =>
    match cases with
    | [] => MRaw b
    | _ :: _ => MDisj ci (map (fun c => (fst c, tm_weak_erase b (snd c))) cases)
    end
  | MUnion fi pad v => MUnion fi (bit_join pad b) (tm_weak_erase b v)
  | MArray _ _ _ _ => MRaw (bit_join (raw m) b)
  end.

Lemma flds_sat_we : forall (G G' : mem -> ctree -> Prop) (Q padP padP' : ctree -> Prop)
    (h : mem -> mem) flds fi c,
  Forall (fun kv => forall c0, G (snd kv) c0 \/ Q c0 -> G' (h (snd kv)) c0) flds ->
  (padP c \/ Q c -> padP' c) ->
  flds_sat G padP flds fi c \/ Q c ->
  flds_sat G' padP' (map (fun kv => (fst kv, h (snd kv))) flds) fi c.
Proof.
  intros G G' Q padP padP' h flds fi c. induction flds as [|[k v] q IHq]; intros HF Hp H; simpl.
  - apply Hp. exact H.
  - inversion HF as [|x l Hx Hl]; subst. simpl in Hx, H.
    destruct (Z.eqb k fi); [apply Hx; exact H | apply IHq; assumption].
Qed.

Theorem tm_weak_erase_sound : forall e b m t,
  gamma e m t \/ leaves_sat (gamma_bit b) t -> gamma e (tm_weak_erase b m) t.
Proof.
  intros e b m. induction m as [b'|v ty|ci pad flds IH|ci cases IH|fi pad m IH|cell start segs pad IH]
    using mem_ind'; intros t H.
  - destruct H as [H|H]; [apply raw_join_l | apply raw_join_r]; exact H.
  - cbn [tm_weak_erase]. destruct (bit_is_any b).
    + destruct H as [H|H]; [apply raw_join_l | apply raw_join_r; exact H].
      eapply leaves_sat_impl; [| exact H]. intros c. apply mv_to_bit_sound.
    + simpl. destruct H as [H|H]; (eapply leaves_sat_impl; [| exact H]); intros c Hc.
      * apply mv_join_sound_r. exact Hc.
      * apply mv_join_sound_l. apply mv_of_bit_sound. exact Hc.
  - change (forall fi, flds_sat (gamma e) (leaves_sat (gamma_bit (bit_join b pad)))
                         (map (fun kv => (fst kv, tm_weak_erase b (snd kv))) flds) fi
                         (as_str t fi)).
    intros fi.
    apply (flds_sat_we (gamma e) (gamma e) (fun c => leaves_sat (gamma_bit b) c)
             (leaves_sat (gamma_bit pad)) (leaves_sat (gamma_bit (bit_join b pad)))
             (tm_weak_erase b)).
    + exact IH.
    + intros [Hp|Hq]; [apply leaves_sat_join_r | apply leaves_sat_join_l]; assumption.
    + destruct H as [H|H]; [left; apply H | right; apply leaves_as_str; exact H].
  - destruct cases as [|c0 q].
    + destruct H as [H|H]; [simpl in H; contradiction | exact H].
    + change (cases_sat (gamma e)
                (map (fun c => (fst c, tm_weak_erase b (snd c))) (c0 :: q)) t).
      apply cases_sat_ex. rewrite Forall_forall in IH. destruct H as [H|H].
      * apply cases_sat_ex in H. destruct H as [c [Hin Hc]].
        exists (fst c, tm_weak_erase b (snd c)). split.
        -- apply (in_map (fun c => (fst c, tm_weak_erase b (snd c)))). exact Hin.
        -- apply (IH c Hin). left. exact Hc.
      * exists (fst c0, tm_weak_erase b (snd c0)). split; [left; reflexivity |].
        apply (IH c0 (or_introl eq_refl)). right. exact H.
  - change (gamma e (MUnion fi (bit_join pad b) (tm_weak_erase b m)) t).
    apply gamma_union_iff. intros tg rg Hu. destruct H as [H|H].
    + destruct (proj1 (gamma_union_iff e fi pad m t) H tg rg Hu) as [A B].
      split; [apply IH; left; exact A | apply leaves_sat_join_l; exact B].
    + destruct (uv_leaves _ _ _ _ _ H Hu) as [A B].
      split; [apply IH; right; exact A | apply leaves_sat_join_r; exact B].
  - change (gamma e (MRaw (bit_join (raw (MArray cell start segs pad)) b)) t).
    destruct H as [H|H]; [apply raw_join_l; eapply raw_sound; exact H | apply raw_join_r; exact H].
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. [unify], [join], [widen], [smash]                                      *)
(** ------------------------------------------------------------------------- *)

(** [raw_to_array]: the bits [b] as an array over the constant hull of a
    segmentation.  The hull is checked to be ordered: it comes from the
    oracle of the other side. *)
Definition raw_to_array (o : oracle) (proto : sgm mem) (b : bit) : option (sgm mem) :=
  match seg_hull o proto with
  | Some lu =>
    if Z.leb (fst lu) (snd lu)
    then Some (seg_single b (BConst (fst lu)) (BConst (snd lu)) (MRaw b))
    else None
  | None => None
  end.

Lemma raw_to_array_sound : forall e o proto b a t,
  raw_to_array o proto b = Some a -> leaves_sat (gamma_bit b) t ->
  sgm_sat (gamma e) (eval_bound e) a (as_arr t).
Proof.
  intros e o proto b a t. unfold raw_to_array.
  destruct (seg_hull o proto) as [[l u]|]; [| discriminate]. simpl.
  destruct (Z.leb l u) eqn:E; [| discriminate]. intros [= <-] H.
  apply seg_single_sound; simpl.
  - apply Z.leb_le. exact E.
  - intros i _. apply leaves_as_arr. exact H.
  - intros i _. apply leaves_as_arr. exact H.
Qed.

Definition u_arr (bo : bioracle) (sm : side -> mem -> mem -> mem) (rc : mem -> mem -> mem)
    (cell : mtyp) (a1 a2 : sgm mem) (fbk : mem) : mem :=
  match seg_unify bo sm MRaw rc a1 a2 with
  | Some r => of_sgm cell r
  | None => fbk
  end.

Definition u_struct (rc : mem -> mem -> mem) (ci : comp_id) (s1 s2 : strc mem) : mem :=
  of_strc ci (st_unify MRaw rc s1 s2).

Definition u_disj (sm : side -> mem -> mem -> mem) (rc : mem -> mem -> mem) (ci : comp_id)
    (d1 d2 : disj mem) : mem :=
  MDisj ci (of_d ci (dj_unify tm_toint MRaw (st_unify MRaw (sm SLeft))
                       (st_unify MRaw (sm SRight)) rc d1 d2)).

Lemma u_arr_l : forall e bo sm rc cell a1 a2 fbk t,
  oracle_sound (bo SLeft) e ->
  (forall a b c, gamma e a c -> gamma e (rc a b) c) ->
  (forall a b c, gamma e a c -> gamma e (sm SLeft a b) c) ->
  (forall a b c, gamma e b c -> gamma e (sm SLeft a b) c) ->
  sgm_sat (gamma e) (eval_bound e) a1 (as_arr t) -> gamma e fbk t ->
  gamma e (u_arr bo sm rc cell a1 a2 fbk) t.
Proof.
  intros e bo sm rc cell a1 a2 fbk t Ho Hrc Hl Hr Ha Hf. unfold u_arr.
  destruct (seg_unify bo sm MRaw rc a1 a2) as [s|] eqn:E; [| exact Hf].
  apply of_sgm_sound.
  exact (seg_unify_sound_l mem (gamma e) e bo sm MRaw rc a1 a2 s (as_arr t) Ho Hrc Hl Hr
           (fun q c H => H) Ha E).
Qed.

Lemma u_arr_r : forall e bo sm rc cell a1 a2 fbk t,
  oracle_sound (bo SRight) e ->
  (forall a b c, gamma e b c -> gamma e (rc a b) c) ->
  (forall a b c, gamma e a c -> gamma e (sm SRight a b) c) ->
  (forall a b c, gamma e b c -> gamma e (sm SRight a b) c) ->
  sgm_sat (gamma e) (eval_bound e) a2 (as_arr t) -> gamma e fbk t ->
  gamma e (u_arr bo sm rc cell a1 a2 fbk) t.
Proof.
  intros e bo sm rc cell a1 a2 fbk t Ho Hrc Hl Hr Ha Hf. unfold u_arr.
  destruct (seg_unify bo sm MRaw rc a1 a2) as [s|] eqn:E; [| exact Hf].
  apply of_sgm_sound.
  exact (seg_unify_sound_r mem (gamma e) e bo sm MRaw rc a1 a2 s (as_arr t) Ho Hrc Hl Hr
           (fun q c H => H) Ha E).
Qed.

Lemma u_struct_l : forall e rc ci s1 s2 t,
  (forall a b c, gamma e a c -> gamma e (rc a b) c) ->
  strc_sat (gamma e) s1 (as_str t) -> gamma e (u_struct rc ci s1 s2) t.
Proof.
  intros e rc ci s1 s2 t Hrc H. apply of_strc_sound.
  exact (st_unify_sound_l mem (gamma e) MRaw rc s1 s2 (as_str t) Hrc (fun p c Hc => Hc) H).
Qed.

Lemma u_struct_r : forall e rc ci s1 s2 t,
  (forall a b c, gamma e b c -> gamma e (rc a b) c) ->
  strc_sat (gamma e) s2 (as_str t) -> gamma e (u_struct rc ci s1 s2) t.
Proof.
  intros e rc ci s1 s2 t Hrc H. apply of_strc_sound.
  exact (st_unify_sound_r mem (gamma e) MRaw rc s1 s2 (as_str t) Hrc (fun p c Hc => Hc) H).
Qed.

Lemma u_disj_l : forall e sm rc ci d1 d2 t,
  (forall a b c, gamma e a c -> gamma e (rc a b) c) ->
  (forall a b c, gamma e a c -> gamma e (sm SLeft a b) c) ->
  (forall a b c, gamma e b c -> gamma e (sm SLeft a b) c) ->
  dj_sat (gamma e) d1 (as_str t) -> gamma e (u_disj sm rc ci d1 d2) t.
Proof.
  intros e sm rc ci d1 d2 t Hrc Hl Hr Hd. apply of_d_sound.
  exact (dj_unify_sound_l mem (gamma e) tm_toint MRaw _ _ rc d1 d2 (as_str t)
           (fun a b H => st_unify_sound_l mem (gamma e) MRaw (sm SLeft) a b _ Hl
                           (fun p c Hc => Hc) H)
           (fun a b H => st_unify_sound_r mem (gamma e) MRaw (sm SLeft) a b _ Hr
                           (fun p c Hc => Hc) H)
           Hrc (fun p c Hc => Hc) Hd).
Qed.

Lemma u_disj_r : forall e sm rc ci d1 d2 t,
  (forall a b c, gamma e b c -> gamma e (rc a b) c) ->
  (forall a b c, gamma e a c -> gamma e (sm SRight a b) c) ->
  (forall a b c, gamma e b c -> gamma e (sm SRight a b) c) ->
  dj_sat (gamma e) d2 (as_str t) -> gamma e (u_disj sm rc ci d1 d2) t.
Proof.
  intros e sm rc ci d1 d2 t Hrc Hl Hr Hd. apply of_d_sound.
  exact (dj_unify_sound_r mem (gamma e) tm_toint MRaw _ _ rc d1 d2 (as_str t)
           (fun a b H => st_unify_sound_l mem (gamma e) MRaw (sm SRight) a b _ Hl
                           (fun p c Hc => Hc) H)
           (fun a b H => st_unify_sound_r mem (gamma e) MRaw (sm SRight) a b _ Hr
                           (fun p c Hc => Hc) H)
           Hrc (fun p c Hc => Hc) Hd).
Qed.

(** One level of [unify]: [rc] unifies the contents and [sm] smashes two
    contents of the same side.  Where upstream falls back on [weak_erase] of
    an array, the array is erased to its bits (see [tm_weak_erase]). *)
Definition unify_step (c : cfg) (bo : bioracle) (fv : mval -> mval -> mval)
    (rc : mem -> mem -> mem) (sm : side -> mem -> mem -> mem) (m1 m2 : mem) : mem :=
  match m1 with
  | MRaw b1 =>
    match m2 with
    | MRaw b2 => MRaw (bit_join b1 b2)
    | MStruct ci pad flds => u_struct rc ci (st_of_raw b1) (mk_strc pad flds)
    | MDisj ci cases =>
      u_disj sm rc ci (dj_of_raw tm_toint MRaw (cfg_keys c ci) b1) (to_d cases)
    | MArray cell st sg pd =>
      match raw_to_array (bo SRight) (mk_sgm st sg pd) b1 with
      | Some a1 => u_arr bo sm rc cell a1 (mk_sgm st sg pd) (tm_weak_erase b1 m2)
      | None => tm_weak_erase b1 m2
      end
    | _ => tm_weak_erase b1 m2
    end
  | MScalar v1 t1 =>
    match m2 with
    | MRaw b2 => tm_weak_erase b2 m1
    | MScalar v2 t2 =>
      if are_typ_compatible t1 t2 then MScalar (fv v1 v2) t1 else collapse m1 m2
    | _ => collapse m1 m2
    end
  | MStruct ci1 pad1 flds1 =>
    match m2 with
    | MRaw b2 => u_struct rc ci1 (mk_strc pad1 flds1) (st_of_raw b2)
    | MStruct ci2 pad2 flds2 =>
      if Z.eqb ci1 ci2 then u_struct rc ci1 (mk_strc pad1 flds1) (mk_strc pad2 flds2)
      else collapse m1 m2
    | _ => collapse m1 m2
    end
  | MDisj ci1 cases1 =>
    match m2 with
    | MRaw b2 =>
      u_disj sm rc ci1 (to_d cases1) (dj_of_raw tm_toint MRaw (cfg_keys c ci1) b2)
    | MDisj ci2 cases2 =>
      if Z.eqb ci1 ci2 then u_disj sm rc ci1 (to_d cases1) (to_d cases2) else collapse m1 m2
    | _ => collapse m1 m2
    end
  | MUnion f1 p1 v1 =>
    match m2 with
    | MRaw b2 => tm_weak_erase b2 m1
    | MUnion f2 p2 v2 =>
      if Z.eqb f1 f2 then MUnion f1 (bit_join p1 p2) (rc v1 v2) else collapse m1 m2
    | _ => collapse m1 m2
    end
  | MArray c1 st1 sg1 pd1 =>
    match m2 with
    | MRaw b2 =>
      match raw_to_array (bo SLeft) (mk_sgm st1 sg1 pd1) b2 with
      | Some a2 => u_arr bo sm rc c1 (mk_sgm st1 sg1 pd1) a2 (tm_weak_erase b2 m1)
      | None => tm_weak_erase b2 m1
      end
    | MArray c2 st2 sg2 pd2 =>
      if are_typ_compatible c1 c2
      then u_arr bo sm rc c1 (mk_sgm st1 sg1 pd1) (mk_sgm st2 sg2 pd2) (collapse m1 m2)
      else collapse m1 m2
    | _ => collapse m1 m2
    end
  end.

Lemma unify_step_l : forall e c bo fv rc sm m1 m2 t,
  oracle_sound (bo SLeft) e ->
  (forall a b x, gamma_mval a x -> gamma_mval (fv a b) x) ->
  (forall a b c0, gamma e a c0 -> gamma e (rc a b) c0) ->
  (forall a b c0, gamma e a c0 -> gamma e (sm SLeft a b) c0) ->
  (forall a b c0, gamma e b c0 -> gamma e (sm SLeft a b) c0) ->
  gamma e m1 t -> gamma e (unify_step c bo fv rc sm m1 m2) t.
Proof.
  intros e c bo fv rc sm m1 m2 t Ho Hfv Hrc Hl Hr Hg.
  destruct m1 as [b1|v1 t1|ci1 pad1 flds1|ci1 cases1|f1 p1 v1|c1 st1 sg1 pd1];
  destruct m2 as [b2|v2 t2|ci2 pad2 flds2|ci2 cases2|f2 p2 v2|c2 st2 sg2 pd2];
  cbn [unify_step];
  repeat match goal with
         | |- context [match raw_to_array ?o ?p ?b with _ => _ end] =>
           destruct (raw_to_array o p b) eqn:ER
         end;
  repeat match goal with
         | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); [subst |]
         end;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         end;
  first
    [ apply collapse_l; exact Hg
    | apply raw_join_l; exact Hg
    | apply tm_weak_erase_sound; left; exact Hg
    | apply tm_weak_erase_sound; right; exact Hg
    | apply u_struct_l; [exact Hrc | exact (to_strc0_sound e _ t Hg)]
    | apply u_struct_l;
      [exact Hrc | apply st_of_raw_sound; intros fj; apply leaves_as_str; exact Hg]
    | apply u_disj_l; [exact Hrc | exact Hl | exact Hr | apply to_d_sound; exact Hg]
    | apply u_disj_l;
      [exact Hrc | exact Hl | exact Hr
       | apply dj_of_raw_sound; intros fj; apply leaves_as_str; exact Hg]
    | apply u_arr_l;
      [exact Ho | exact Hrc | exact Hl | exact Hr | exact Hg | apply collapse_l; exact Hg]
    | apply u_arr_l;
      [exact Ho | exact Hrc | exact Hl | exact Hr | exact Hg
       | apply tm_weak_erase_sound; left; exact Hg]
    | apply u_arr_l;
      [exact Ho | exact Hrc | exact Hl | exact Hr
       | eapply raw_to_array_sound; [exact ER | exact Hg]
       | apply tm_weak_erase_sound; right; exact Hg]
    | simpl; eapply leaves_sat_impl; [| exact Hg]; intros x; apply Hfv
    | apply gamma_union_iff; intros tg rg Hu;
      destruct (proj1 (gamma_union_iff e _ _ _ t) Hg tg rg Hu) as [A B];
      split; [apply Hrc; exact A | apply leaves_sat_join_l; exact B] ].
Qed.

Lemma unify_step_r : forall e c bo fv rc sm m1 m2 t,
  oracle_sound (bo SRight) e ->
  (forall a b x, gamma_mval b x -> gamma_mval (fv a b) x) ->
  (forall a b c0, gamma e b c0 -> gamma e (rc a b) c0) ->
  (forall a b c0, gamma e a c0 -> gamma e (sm SRight a b) c0) ->
  (forall a b c0, gamma e b c0 -> gamma e (sm SRight a b) c0) ->
  gamma e m2 t -> gamma e (unify_step c bo fv rc sm m1 m2) t.
Proof.
  intros e c bo fv rc sm m1 m2 t Ho Hfv Hrc Hl Hr Hg.
  destruct m1 as [b1|v1 t1|ci1 pad1 flds1|ci1 cases1|f1 p1 v1|c1 st1 sg1 pd1];
  destruct m2 as [b2|v2 t2|ci2 pad2 flds2|ci2 cases2|f2 p2 v2|c2 st2 sg2 pd2];
  cbn [unify_step];
  repeat match goal with
         | |- context [match raw_to_array ?o ?p ?b with _ => _ end] =>
           destruct (raw_to_array o p b) eqn:ER
         end;
  repeat match goal with
         | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); [subst |]
         end;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         end;
  first
    [ apply collapse_r; exact Hg
    | apply raw_join_r; exact Hg
    | apply tm_weak_erase_sound; left; exact Hg
    | apply tm_weak_erase_sound; right; exact Hg
    | apply u_struct_r; [exact Hrc | exact (to_strc0_sound e _ t Hg)]
    | apply u_struct_r;
      [exact Hrc | apply st_of_raw_sound; intros fj; apply leaves_as_str; exact Hg]
    | apply u_disj_r; [exact Hrc | exact Hl | exact Hr | apply to_d_sound; exact Hg]
    | apply u_disj_r;
      [exact Hrc | exact Hl | exact Hr
       | apply dj_of_raw_sound; intros fj; apply leaves_as_str; exact Hg]
    | apply u_arr_r;
      [exact Ho | exact Hrc | exact Hl | exact Hr | exact Hg | apply collapse_r; exact Hg]
    | apply u_arr_r;
      [exact Ho | exact Hrc | exact Hl | exact Hr | exact Hg
       | apply tm_weak_erase_sound; left; exact Hg]
    | apply u_arr_r;
      [exact Ho | exact Hrc | exact Hl | exact Hr
       | eapply raw_to_array_sound; [exact ER | exact Hg]
       | apply tm_weak_erase_sound; right; exact Hg]
    | simpl; eapply leaves_sat_impl; [| exact Hg]; intros x; apply Hfv
    | apply gamma_union_iff; intros tg rg Hu;
      destruct (proj1 (gamma_union_iff e _ _ _ t) Hg tg rg Hu) as [A B];
      split; [apply Hrc; exact A | apply leaves_sat_join_r; exact B] ].
Qed.

Fixpoint tm_unify (fuel : nat) (c : cfg) (bo : bioracle) (fv : mval -> mval -> mval)
    (m1 m2 : mem) {struct fuel} : mem :=
  match fuel with
  | O => collapse m1 m2
  | S n =>
    unify_step c bo fv (tm_unify n c bo fv) (fun sd => tm_unify n c (fun _ => bo sd) mv_join)
      m1 m2
  end.

Lemma tm_unify_sound : forall e c n bo fv m1 m2 t,
  (forall a b x, gamma_mval a x -> gamma_mval (fv a b) x) ->
  (forall a b x, gamma_mval b x -> gamma_mval (fv a b) x) ->
  (oracle_sound (bo SLeft) e -> gamma e m1 t -> gamma e (tm_unify n c bo fv m1 m2) t) /\
  (oracle_sound (bo SRight) e -> gamma e m2 t -> gamma e (tm_unify n c bo fv m1 m2) t).
Proof.
  intros e c n. induction n as [|n IH]; intros bo fv m1 m2 t Hfl Hfr; cbn [tm_unify].
  - split; intros _ H; [apply collapse_l | apply collapse_r]; exact H.
  - split; intros Ho Hg.
    + apply unify_step_l; [exact Ho | exact Hfl | | | | exact Hg].
      * intros a b t0 H. exact (proj1 (IH bo fv a b t0 Hfl Hfr) Ho H).
      * intros a b t0 H.
        exact (proj1 (IH (fun _ => bo SLeft) mv_join a b t0 mv_join_sound_l mv_join_sound_r) Ho H).
      * intros a b t0 H.
        exact (proj2 (IH (fun _ => bo SLeft) mv_join a b t0 mv_join_sound_l mv_join_sound_r) Ho H).
    + apply unify_step_r; [exact Ho | exact Hfr | | | | exact Hg].
      * intros a b t0 H. exact (proj2 (IH bo fv a b t0 Hfl Hfr) Ho H).
      * intros a b t0 H.
        exact (proj1 (IH (fun _ => bo SRight) mv_join a b t0 mv_join_sound_l mv_join_sound_r) Ho H).
      * intros a b t0 H.
        exact (proj2 (IH (fun _ => bo SRight) mv_join a b t0 mv_join_sound_l mv_join_sound_r) Ho H).
Qed.

Definition tm_join (c : cfg) (bo : bioracle) (m1 m2 : mem) : mem :=
  tm_unify (S (mem_size m1 + mem_size m2)) c bo mv_join m1 m2.

Definition tm_widen (c : cfg) (bo : bioracle) (hints : list Z) (m1 m2 : mem) : mem :=
  tm_unify (S (mem_size m1 + mem_size m2)) c bo (mv_widen hints) m1 m2.

Definition tm_smash (c : cfg) (o : oracle) (m1 m2 : mem) : mem := tm_join c (fun _ => o) m1 m2.

Theorem tm_join_sound_l : forall e c bo m1 m2 t,
  oracle_sound (bo SLeft) e -> gamma e m1 t -> gamma e (tm_join c bo m1 m2) t.
Proof.
  intros e c bo m1 m2 t Ho H.
  exact (proj1 (tm_unify_sound e c _ bo mv_join m1 m2 t mv_join_sound_l mv_join_sound_r) Ho H).
Qed.

Theorem tm_join_sound_r : forall e c bo m1 m2 t,
  oracle_sound (bo SRight) e -> gamma e m2 t -> gamma e (tm_join c bo m1 m2) t.
Proof.
  intros e c bo m1 m2 t Ho H.
  exact (proj2 (tm_unify_sound e c _ bo mv_join m1 m2 t mv_join_sound_l mv_join_sound_r) Ho H).
Qed.

Theorem tm_widen_sound_l : forall e c bo hints m1 m2 t,
  oracle_sound (bo SLeft) e -> gamma e m1 t -> gamma e (tm_widen c bo hints m1 m2) t.
Proof.
  intros e c bo hints m1 m2 t Ho H.
  exact (proj1 (tm_unify_sound e c _ bo (mv_widen hints) m1 m2 t (mv_widen_sound_l hints)
                  (mv_widen_sound_r hints)) Ho H).
Qed.

Theorem tm_widen_sound_r : forall e c bo hints m1 m2 t,
  oracle_sound (bo SRight) e -> gamma e m2 t -> gamma e (tm_widen c bo hints m1 m2) t.
Proof.
  intros e c bo hints m1 m2 t Ho H.
  exact (proj2 (tm_unify_sound e c _ bo (mv_widen hints) m1 m2 t (mv_widen_sound_l hints)
                  (mv_widen_sound_r hints)) Ho H).
Qed.

Theorem tm_smash_sound_l : forall e c o m1 m2 t,
  oracle_sound o e -> gamma e m1 t -> gamma e (tm_smash c o m1 m2) t.
Proof. intros e c o m1 m2 t Ho H. apply tm_join_sound_l; assumption. Qed.

Theorem tm_smash_sound_r : forall e c o m1 m2 t,
  oracle_sound o e -> gamma e m2 t -> gamma e (tm_smash c o m1 m2) t.
Proof. intros e c o m1 m2 t Ho H. apply tm_join_sound_r; assumption. Qed.

(** ------------------------------------------------------------------------- *)
(** 5. [read], [get], [extract]                                               *)
(** ------------------------------------------------------------------------- *)

Fixpoint tm_read {A : Type} (o : oracle) (mp : mtyp -> mem -> A) (red : A -> A -> A)
    (off : aoffset) (m : mem) {struct off} : A :=
  match off with
  | ANoOffset ty => mp ty m
  | AField ci true fi sub =>
    match m with
    | MStruct cj pad flds =>
      if Z.eqb cj ci then tm_read o mp red sub (st_read MRaw (mk_strc pad flds) fi)
      else tm_read o mp red sub (MRaw (raw m))
    | MDisj cj cases =>
      match (if Z.eqb cj ci
             then dj_read MRaw (tm_read o mp red sub) red (to_d cases) fi
             else None) with
      | Some r => r
      | None => tm_read o mp red sub (MRaw (raw m))
      end
    | _ => tm_read o mp red sub (MRaw (raw m))
    end
  | AField ci false fi sub =>
    match m with
    | MUnion fj pad v =>
      if Z.eqb fj fi then tm_read o mp red sub v else tm_read o mp red sub (MRaw (raw m))
    | _ => tm_read o mp red sub (MRaw (raw m))
    end
  | AIndex lo hi elem sub =>
    match m with
    | MArray cell st sg pd =>
      if are_typ_compatible cell elem then
        match seg_read o MRaw (tm_read o mp red sub) red (mk_sgm st sg pd) lo hi with
        | Some r => r
        | None => seg_read_any MRaw (tm_read o mp red sub) red (mk_sgm st sg pd)
        end
      else tm_read o mp red sub (MRaw (raw m))
    | _ => tm_read o mp red sub (MRaw (raw m))
    end
  end.

Theorem tm_read_sound : forall (A : Type) (P : A -> ctree -> Prop) e o
    (mp : mtyp -> mem -> A) red,
  oracle_sound o e ->
  (forall ty m c, gamma e m c -> P (mp ty m) c) ->
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  forall off m t p r,
  gamma e m t -> gamma_off e off p -> cread p t r -> P (tm_read o mp red off m) r.
Proof.
  intros A P e o mp red Ho Hmp Hl Hr.
  induction off as [ty|lo hi elem sub IH|ci st fi sub IH]; intros m t p r Hg Hp Hc.
  - simpl in Hp. subst p. inversion Hc; subst. apply Hmp. exact Hg.
  - destruct p as [|[i|fj|fj] q]; simpl in Hp; try contradiction. destruct Hp as [Hi Hq].
    inversion Hc as [|i0 p0 cells r0 Hcr| | |]; subst.
    assert (Hraw : P (tm_read o mp red sub (MRaw (raw m))) r).
    { apply (IH (MRaw (raw m)) (cells i) q r); [| exact Hq | exact Hcr].
      exact (raw_sound e m _ Hg i). }
    pose proof (fun v c (Hv : gamma e v c) r0 (Hr0 : cread q c r0) => IH v c q r0 Hv Hq Hr0)
      as Hmp'.
    destruct m as [b|v ty|cj pad flds|cj cases|fj pad v|cell st sg pd]; cbn [tm_read];
      try exact Hraw.
    destruct (are_typ_compatible cell elem); [| exact Hraw].
    destruct (seg_read o MRaw (tm_read o mp red sub) red (mk_sgm st sg pd) lo hi) as [x|] eqn:E.
    + destruct (seg_read_sound mem A (gamma e) (fun a c => forall r0, cread q c r0 -> P a r0)
                  e o MRaw (tm_read o mp red sub) red (mk_sgm st sg pd) lo hi cells i Ho Hmp'
                  (fun a b c H r0 Hr0 => Hl a b r0 (H r0 Hr0))
                  (fun a b c H r0 Hr0 => Hr a b r0 (H r0 Hr0))
                  (fun p c H => H) Hg Hi) as [x' [E' Hx]].
      rewrite E in E'. injection E' as <-. apply Hx. exact Hcr.
    + apply (seg_read_any_sound mem A (gamma e) (fun a c => forall r0, cread q c r0 -> P a r0)
               (eval_bound e) MRaw (tm_read o mp red sub) red (mk_sgm st sg pd) cells i Hmp'
               (fun a b c H r0 Hr0 => Hl a b r0 (H r0 Hr0))
               (fun a b c H r0 Hr0 => Hr a b r0 (H r0 Hr0))
               (fun p c H => H) Hg). exact Hcr.
  - destruct p as [|[i|fj|fj] q]; simpl in Hp; try contradiction.
    + destruct Hp as [Hst [Hfj Hq]]. subst st fj.
      inversion Hc as [| |fi0 p0 flds r0 Hcr| |]; subst.
      assert (Hraw : P (tm_read o mp red sub (MRaw (raw m))) r).
      { apply (IH (MRaw (raw m)) (flds fi) q r); [| exact Hq | exact Hcr].
        exact (raw_sound e m _ Hg fi). }
      pose proof (fun v c (Hv : gamma e v c) r0 (Hr0 : cread q c r0) => IH v c q r0 Hv Hq Hr0)
        as Hmp'.
      destruct m as [b|v ty|cj pad fl|cj cases|fj pad v|cell st sg pd]; cbn [tm_read];
        try exact Hraw.
      * destruct (Z.eqb cj ci); [| exact Hraw].
        apply (IH _ (flds fi) q r); [| exact Hq | exact Hcr].
        apply (st_read_sound mem (gamma e) MRaw (mk_strc pad fl) flds fi (fun p c H => H)).
        exact (to_strc0_sound e _ _ Hg).
      * destruct (Z.eqb cj ci); [| exact Hraw].
        destruct (dj_read_sound mem A (gamma e) (fun a c => forall r0, cread q c r0 -> P a r0)
                    MRaw (tm_read o mp red sub) red (to_d cases) flds fi Hmp'
                    (fun a b c H r0 Hr0 => Hl a b r0 (H r0 Hr0))
                    (fun a b c H r0 Hr0 => Hr a b r0 (H r0 Hr0))
                    (fun p c H => H) (to_d_sound e cases _ Hg)) as [x [E Hx]].
        rewrite E. apply Hx. exact Hcr.
    + destruct Hp as [Hst [Hfj Hq]]. subst st fj.
      inversion Hc as [| | |fi0 p0 t0 rest r0 Hcr|fi0 a p0 t0 rest tg r0 Hne Hpun Hcr]; subst.
      * assert (Hraw : P (tm_read o mp red sub (MRaw (raw m))) r).
        { apply (IH (MRaw (raw m)) t0 q r); [| exact Hq | exact Hcr].
          exact (proj1 (raw_sound e m _ Hg)). }
        destruct m as [b|v ty|cj pad fl|cj cases|fj pad v|cell st sg pd]; cbn [tm_read];
          try exact Hraw.
        destruct (Z.eqb_spec fj fi) as [Ef|Ef]; [subst fj | exact Hraw].
        apply (IH v t0 q r); [| exact Hq | exact Hcr].
        exact (proj1 (Hg t0 rest (uview_self fi fi t0 rest))).
      * assert (Hraw : P (tm_read o mp red sub (MRaw (raw m))) r).
        { apply (IH (MRaw (raw m)) tg q r); [| exact Hq | exact Hcr].
          pose proof (raw_sound e m _ Hg) as [R1 R2]. exact (Hpun (raw m) R1 R2). }
        destruct m as [b|v ty|cj pad fl|cj cases|fj pad v|cell st sg pd]; cbn [tm_read];
          try exact Hraw.
        destruct (Z.eqb_spec fj fi) as [Ef|Ef]; [subst fj | exact Hraw].
        apply (IH v tg q r); [| exact Hq | exact Hcr].
        exact (proj1 (Hg tg rest (or_intror (conj Hne (conj Hpun (pun_self_r t0 rest)))))).
Qed.

(** [get]: the value at an offset. *)
Definition tm_get (o : oracle) (m : mem) (off : aoffset) : mval :=
  tm_read o to_value mv_join off m.

Theorem tm_get_sound : forall e o m off t p r,
  oracle_sound o e -> gamma e m t -> gamma_off e off p -> cread p t r ->
  leaves_sat (gamma_mval (tm_get o m off)) r.
Proof.
  intros e o m off t p r Ho Hg Hp Hc. unfold tm_get.
  apply (tm_read_sound mval (fun v c => leaves_sat (gamma_mval v) c) e o to_value mv_join Ho)
    with (t := t) (p := p); try assumption.
  - intros ty m0 c H. eapply to_value_sound. exact H.
  - intros a b c H. eapply leaves_sat_impl; [| exact H]. intros x. apply mv_join_sound_l.
  - intros a b c H. eapply leaves_sat_impl; [| exact H]. intros x. apply mv_join_sound_r.
Qed.

(** [extract]: the memory at an offset. *)
Definition tm_extract (c : cfg) (o : oracle) (m : mem) (off : aoffset) : mem :=
  tm_read o (fun _ x => x) (tm_smash c o) off m.

Theorem tm_extract_sound : forall e c o m off t p r,
  oracle_sound o e -> gamma e m t -> gamma_off e off p -> cread p t r ->
  gamma e (tm_extract c o m off) r.
Proof.
  intros e c o m off t p r Ho Hg Hp Hc. unfold tm_extract.
  apply (tm_read_sound mem (gamma e) e o (fun _ x => x) (tm_smash c o) Ho)
    with (t := t) (p := p); try assumption.
  - intros ty m0 c0 H. exact H.
  - intros a b c0 H. apply tm_smash_sound_l; assumption.
  - intros a b c0 H. apply tm_smash_sound_r; assumption.
Qed.
