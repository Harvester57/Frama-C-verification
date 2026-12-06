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

(** ------------------------------------------------------------------------- *)
(** 6. [update]                                                               *)
(** ------------------------------------------------------------------------- *)

(** [ecupd R p t t']: [t'] is [t] where the subtree at path [p] is replaced
    by a tree related to it by [R].  It is [cupd] stated pointwise, so that
    replacing a subtree by itself gives the same tree. *)
Inductive ecupd (R : ctree -> ctree -> Prop) : list pstep -> ctree -> ctree -> Prop :=
| ecupd_nil : forall t t', R t t' -> ecupd R [] t t'
| ecupd_idx : forall i p cells cells' c',
    ecupd R p (cells i) c' -> cells' i = c' -> (forall j, j <> i -> cells' j = cells j) ->
    ecupd R (PIdx i :: p) (CArr cells) (CArr cells')
| ecupd_fld : forall fi p flds flds' c',
    ecupd R p (flds fi) c' -> flds' fi = c' -> (forall fj, fj <> fi -> flds' fj = flds fj) ->
    ecupd R (PFld fi :: p) (CStruct flds) (CStruct flds')
| ecupd_ufld_same : forall fi p t rest t',
    ecupd R p t t' -> ecupd R (PUFld fi :: p) (CUnion fi t rest) (CUnion fi t' rest)
| ecupd_ufld_other : forall fi a p t rest tg rest' t',
    a <> fi -> pun t rest tg -> pun t rest rest' -> ecupd R p tg t' ->
    ecupd R (PUFld fi :: p) (CUnion a t rest) (CUnion fi t' rest').

Lemma cupd_ecupd : forall R p t t', cupd R p t t' -> ecupd R p t t'.
Proof.
  intros R p t t' H. induction H.
  - apply ecupd_nil. assumption.
  - eapply ecupd_idx; [eassumption | |].
    + unfold zupd. rewrite Z.eqb_refl. reflexivity.
    + intros j Hj. unfold zupd. destruct (Z.eqb_spec j i); [contradiction | reflexivity].
  - eapply ecupd_fld; [eassumption | |].
    + simpl. rewrite Z.eqb_refl. reflexivity.
    + intros fj Hj. simpl. destruct (Z.eqb_spec fj fi); [contradiction | reflexivity].
  - apply ecupd_ufld_same. assumption.
  - apply (ecupd_ufld_other R fi a p t rest tg rest' t'); assumption.
Qed.

Lemma ecupd_refl : forall (R : ctree -> ctree -> Prop) p t r,
  cread p t r -> R r r ->
  Forall (fun s => match s with PUFld _ => False | _ => True end) p ->
  ecupd R p t t.
Proof.
  intros R p t r H.
  induction H as [t|i p cells r Hc IH|fi p flds r Hc IH|fi p t rest r Hc IH
                  |fi a p t rest tg r Hne Hpun Hc IH]; intros Hr HF.
  - apply ecupd_nil. exact Hr.
  - inversion HF as [|x l Hx Hl]; subst.
    apply (ecupd_idx R i p cells cells (cells i)); [apply IH; assumption | reflexivity |].
    intros j _. reflexivity.
  - inversion HF as [|x l Hx Hl]; subst.
    apply (ecupd_fld R fi p flds flds (flds fi)); [apply IH; assumption | reflexivity |].
    intros j _. reflexivity.
  - inversion HF as [|x l Hx Hl]; subst. exact (False_ind _ Hx).
  - inversion HF as [|x l Hx Hl]; subst. exact (False_ind _ Hx).
Qed.

(** Every index range of the offset is one cell, or is not empty. *)
Fixpoint off_single (e : env) (off : aoffset) : Prop :=
  match off with
  | ANoOffset _ => True
  | AIndex lo hi _ sub => eval_bound e lo = eval_bound e hi /\ off_single e sub
  | AField _ _ _ sub => off_single e sub
  end.

Fixpoint off_inh (e : env) (off : aoffset) : Prop :=
  match off with
  | ANoOffset _ => True
  | AIndex lo hi _ sub => eval_bound e lo <= eval_bound e hi /\ off_inh e sub
  | AField _ _ _ sub => off_inh e sub
  end.

Lemma gamma_off_inh : forall e off p, gamma_off e off p -> off_inh e off.
Proof.
  intros e off. induction off as [ty|lo hi elem sub IH|ci st fi sub IH]; intros p H; simpl in *.
  - exact I.
  - destruct p as [|[i|fj|fj] q]; try contradiction. destruct H as [Hi Hq].
    split; [lia | eapply IH; exact Hq].
  - destruct p as [|[i|fj|fj] q]; try contradiction; destruct H as [_ [_ Hq]];
      eapply IH; exact Hq.
Qed.

Lemma ecupd_leaves : forall b (R : ctree -> ctree -> Prop),
  (forall a c, R a c -> leaves_sat (gamma_bit b) c) ->
  forall p t t', ecupd R p t t' ->
  leaves_sat (gamma_bit b) t -> leaves_sat (gamma_bit b) t'.
Proof.
  intros b R HR p t t' H.
  induction H as [t t' Hr|i p cells cells' c' Hu IH E1 E2|fi p flds flds' c' Hu IH E1 E2
                  |fi p t rest t' Hu IH|fi a p t rest tg rest' t' Hne P1 P2 Hu IH];
    simpl; intros Hl.
  - eapply HR. exact Hr.
  - intros j. destruct (Z.eq_dec j i) as [Hj|Hn].
    + subst j. rewrite E1. apply IH. apply Hl.
    + rewrite (E2 j Hn). apply Hl.
  - intros j. destruct (Z.eq_dec j fi) as [Hj|Hn].
    + subst j. rewrite E1. apply IH. apply Hl.
    + rewrite (E2 j Hn). apply Hl.
  - destruct Hl as [H1 H2]. split; [apply IH; exact H1 | exact H2].
  - destruct Hl as [H1 H2]. split; [apply IH; apply P1; assumption | apply P2; assumption].
Qed.

(** The fallback of an update: the bits of the memory and of the new
    contents.  Upstream calls the function on the whole memory with a void
    type and [weak] set. *)
Definition fb (nb : bit) (m : mem) : mem := MRaw (bit_join (raw m) nb).

Lemma fb_sound : forall e (R : ctree -> ctree -> Prop) nb m t t',
  gamma e m t -> (forall a c, R a c -> leaves_sat (gamma_bit nb) c) ->
  (exists p, ecupd R p t t') \/ t' = t -> gamma e (fb nb m) t'.
Proof.
  intros e R nb m t t' Hg HR [[p Hu]|Heq].
  - unfold fb. simpl. apply (ecupd_leaves (bit_join (raw m) nb) R) with (p := p) (t := t).
    + intros a c H. apply leaves_sat_join_r. eapply HR. exact H.
    + exact Hu.
    + apply leaves_sat_join_l. eapply raw_sound. exact Hg.
  - subst t'. apply raw_join_l. eapply raw_sound. exact Hg.
Qed.

Lemma strc_sat_ext : forall (M : Type) (G : M -> ctree -> Prop) (s : strc M) f g,
  (forall fj, f fj = g fj) -> strc_sat G s f -> strc_sat G s g.
Proof. intros M G s f g He H fj. rewrite <- He. apply H. Qed.

Lemma dj_sat_ext : forall (M : Type) (G : M -> ctree -> Prop) (d : disj M) f g,
  (forall fj, f fj = g fj) -> dj_sat G d f -> dj_sat G d g.
Proof.
  intros M G d f g He [c [Hin Hc]]. exists c. split; [exact Hin |].
  eapply strc_sat_ext; eassumption.
Qed.

Definition mg_strc (c : cfg) (o : oracle) : strc mem -> strc mem -> strc mem :=
  st_unify MRaw (tm_smash c o).

Lemma mg_strc_l : forall e c o a b f,
  oracle_sound o e -> strc_sat (gamma e) a f -> strc_sat (gamma e) (mg_strc c o a b) f.
Proof.
  intros e c o a b f Ho H. apply st_unify_sound_l; [| intros p c0 Hc; exact Hc | exact H].
  intros x y c0 Hx. apply tm_smash_sound_l; assumption.
Qed.

Lemma mg_strc_r : forall e c o a b f,
  oracle_sound o e -> strc_sat (gamma e) b f -> strc_sat (gamma e) (mg_strc c o a b) f.
Proof.
  intros e c o a b f Ho H. apply st_unify_sound_r; [| intros p c0 Hc; exact Hc | exact H].
  intros x y c0 Hx. apply tm_smash_sound_r; assumption.
Qed.

(** [to_struct] and [to_disj]. *)
Definition to_strc (c : cfg) (o : oracle) (ci : comp_id) (m : mem) : strc mem :=
  match m with
  | MStruct cj pad flds => if Z.eqb cj ci then mk_strc pad flds else st_of_raw (raw m)
  | MDisj cj cases =>
    if Z.eqb cj ci then dj_smash (mg_strc c o) (to_d cases) else st_of_raw (raw m)
  | _ => st_of_raw (raw m)
  end.

Lemma to_strc_sound : forall e c o ci m t,
  oracle_sound o e -> gamma e m t -> strc_sat (gamma e) (to_strc c o ci m) (as_str t).
Proof.
  intros e c o ci m t Ho Hg.
  assert (Hraw : strc_sat (gamma e) (st_of_raw (raw m)) (as_str t)).
  { apply st_of_raw_sound. intros fj. apply leaves_as_str. eapply raw_sound. exact Hg. }
  destruct m as [b|v ty|cj pad flds|cj cases|fj pad v|cell st sg pd]; cbn [to_strc];
    try exact Hraw.
  - destruct (Z.eqb cj ci); [exact (to_strc0_sound e _ t Hg) | exact Hraw].
  - destruct (Z.eqb cj ci); [| exact Hraw]. apply dj_smash_sound.
    + intros a b H. apply mg_strc_l; assumption.
    + intros a b H. apply mg_strc_r; assumption.
    + apply to_d_sound. exact Hg.
Qed.

Definition to_disj (c : cfg) (ci : comp_id) (m : mem) : disj mem :=
  match m with
  | MStruct cj pad flds =>
    if Z.eqb cj ci then dj_of_struct tm_toint MRaw (cfg_keys c ci) (mk_strc pad flds)
    else dj_of_raw tm_toint MRaw (cfg_keys c ci) (raw m)
  | MDisj cj cases =>
    if Z.eqb cj ci then to_d cases else dj_of_raw tm_toint MRaw (cfg_keys c ci) (raw m)
  | _ => dj_of_raw tm_toint MRaw (cfg_keys c ci) (raw m)
  end.

Lemma to_disj_sound : forall e c ci m t,
  gamma e m t -> dj_sat (gamma e) (to_disj c ci m) (as_str t).
Proof.
  intros e c ci m t Hg.
  assert (Hraw : dj_sat (gamma e) (dj_of_raw tm_toint MRaw (cfg_keys c ci) (raw m)) (as_str t)).
  { apply dj_of_raw_sound. intros fj. apply leaves_as_str. eapply raw_sound. exact Hg. }
  destruct m as [b|v ty|cj pad flds|cj cases|fj pad v|cell st sg pd]; cbn [to_disj];
    try exact Hraw.
  - destruct (Z.eqb cj ci); [| exact Hraw]. apply dj_of_struct_sound.
    exact (to_strc0_sound e _ t Hg).
  - destruct (Z.eqb cj ci); [| exact Hraw]. apply to_d_sound. exact Hg.
Qed.

(** The union under member [fi]: its padding and the contents of [fi]. *)
Definition un_old (fi : field_id) (m : mem) : bit * mem :=
  match m with
  | MUnion fj pad v => if Z.eqb fj fi then (pad, v) else (raw m, MRaw (raw m))
  | _ => (raw m, MRaw (raw m))
  end.

Lemma un_old_sound : forall e fi m t tg rg,
  gamma e m t -> uv t fi tg rg ->
  gamma e (snd (un_old fi m)) tg /\ leaves_sat (gamma_bit (fst (un_old fi m))) rg.
Proof.
  intros e fi m t tg rg Hg Hu.
  assert (Hraw : gamma e (MRaw (raw m)) tg /\ leaves_sat (gamma_bit (raw m)) rg).
  { exact (uv_leaves _ _ _ _ _ (raw_sound e m t Hg) Hu). }
  destruct m as [b|v ty|cj pad flds|cj cases|fj pad v|cell st sg pd]; unfold un_old;
    try exact Hraw.
  destruct (Z.eqb_spec fj fi) as [E|E]; [| exact Hraw]. subst fj.
  exact (proj1 (gamma_union_iff e fi pad v t) Hg tg rg Hu).
Qed.

Lemma union_intro : forall e fi pad v t0 r,
  gamma e v t0 -> leaves_sat (gamma_bit pad) r -> gamma e (MUnion fi pad v) (CUnion fi t0 r).
Proof.
  intros e fi pad v t0 r H1 H2. simpl. intros tg rg [[_ [E1 E2]]|[Hne _]].
  - subst. split; assumption.
  - contradiction (Hne eq_refl).
Qed.

Definition upd_fresh (fu : mem -> option mem) (lo hi : mbound) (elem : mtyp) (m : mem) :
    option mem :=
  match fu (MRaw (raw m)) with
  | Some nv => Some (of_sgm elem (seg_single (raw m) lo (mb_succ hi) nv))
  | None => None
  end.

Definition upd_arr (c : cfg) (o : oracle) (nb : bit) (fu : mem -> option mem)
    (lo hi : mbound) (cell : mtyp) (a : sgm mem) (m : mem) : option mem :=
  match seg_update o (tm_smash c o) MRaw (cfg_limit c) fu false a lo (mb_succ hi) with
  | TBVal r => Some (of_sgm cell r)
  | TBBot => None
  | TBTop => Some (fb nb m)
  end.

Lemma upd_fresh_sound : forall e fu lo hi elem m (cells cells' : Z -> ctree) t',
  (forall j, leaves_sat (gamma_bit (raw m)) (cells j)) ->
  eval_bound e lo <= eval_bound e hi ->
  (forall w j, eval_bound e lo <= j <= eval_bound e hi -> gamma e w (cells j) ->
     exists nv, fu w = Some nv /\ gamma e nv (cells' j)) ->
  (forall j, ~ (eval_bound e lo <= j <= eval_bound e hi) -> cells' j = cells j) ->
  as_arr t' = cells' ->
  exists m', upd_fresh fu lo hi elem m = Some m' /\ gamma e m' t'.
Proof.
  intros e fu lo hi elem m cells cells' t' Hl Hne Hcell Hout Has.
  assert (H0 : eval_bound e lo <= eval_bound e lo <= eval_bound e hi) by lia.
  destruct (Hcell (MRaw (raw m)) (eval_bound e lo) H0 (Hl _)) as [nv [E Hn]].
  unfold upd_fresh. rewrite E. eexists. split; [reflexivity |].
  apply of_sgm_sound. rewrite Has. apply seg_single_sound.
  - rewrite mb_succ_eval. lia.
  - intros j Hj. rewrite mb_succ_eval in Hj.
    assert (Hj' : eval_bound e lo <= j <= eval_bound e hi) by lia.
    destruct (Hcell (MRaw (raw m)) j Hj' (Hl j)) as [nv' [E' Hn']].
    rewrite E in E'. injection E' as <-. exact Hn'.
  - intros j Hj. rewrite mb_succ_eval in Hj. rewrite Hout by lia. apply Hl.
Qed.

Lemma upd_arr_sound : forall e c o nb fu lo hi cell a m (cells cells' : Z -> ctree) t',
  oracle_sound o e ->
  sgm_sat (gamma e) (eval_bound e) a cells ->
  eval_bound e lo <= eval_bound e hi ->
  (forall w j, eval_bound e lo <= j <= eval_bound e hi -> gamma e w (cells j) ->
     exists nv, fu w = Some nv /\ gamma e nv (cells' j)) ->
  (forall j, ~ (eval_bound e lo <= j <= eval_bound e hi) -> cells' j = cells j) ->
  as_arr t' = cells' ->
  gamma e (fb nb m) t' ->
  exists m', upd_arr c o nb fu lo hi cell a m = Some m' /\ gamma e m' t'.
Proof.
  intros e c o nb fu lo hi cell a m cells cells' t' Ho Ha Hne Hcell Hout Has Hfb.
  assert (HsL : forall x y c0, gamma e x c0 -> gamma e (tm_smash c o x y) c0).
  { intros x y c0 H. apply tm_smash_sound_l; assumption. }
  assert (HsR : forall x y c0, gamma e y c0 -> gamma e (tm_smash c o x y) c0).
  { intros x y c0 H. apply tm_smash_sound_r; assumption. }
  unfold upd_arr.
  destruct (seg_update o (tm_smash c o) MRaw (cfg_limit c) fu false a lo (mb_succ hi))
    as [| |r] eqn:EU.
  - eexists. split; [reflexivity | exact Hfb].
  - destruct (seg_update_not_bot mem (gamma e) e o (tm_smash c o) MRaw (cfg_limit c) fu false
                a lo (mb_succ hi) cells Ho HsL HsR (fun q c0 H => H) Ha EU) as [w [E Hw]].
    rewrite mb_succ_eval in Hw.
    assert (H0 : eval_bound e lo <= eval_bound e lo <= eval_bound e hi) by lia.
    assert (H1 : eval_bound e lo <= eval_bound e lo < eval_bound e hi + 1) by lia.
    destruct (Hcell w (eval_bound e lo) H0 (Hw _ H1)) as [nv [E' _]]. congruence.
  - eexists. split; [reflexivity |]. apply of_sgm_sound. rewrite Has.
    apply (seg_update_sound mem (gamma e) e o (tm_smash c o) MRaw (cfg_limit c) fu false a lo
             (mb_succ hi) r cells cells' Ho HsL HsR (fun q c0 H => H)).
    + rewrite mb_succ_eval. lia.
    + intros Hd. discriminate Hd.
    + intros w nv j Efu Hj Hw. rewrite mb_succ_eval in Hj.
      assert (Hj' : eval_bound e lo <= j <= eval_bound e hi) by lia.
      destruct (Hcell w j Hj' Hw) as [nv' [E' Hn']]. rewrite Efu in E'. injection E' as <-.
      exact Hn'.
    + intros j Hj. rewrite mb_succ_eval in Hj. apply Hout. lia.
    + exact Ha.
    + exact EU.
Qed.

(** [update].  [f] is applied at the end of the offset with the [weak] flag;
    [nb] is a bit that contains every new content, for the fallback. *)
Fixpoint tm_update (c : cfg) (o : oracle) (f : bool -> mtyp -> mem -> option mem) (nb : bit)
    (weak : bool) (off : aoffset) (m : mem) {struct off} : option mem :=
  match off with
  | ANoOffset ty => f weak ty m
  | AField ci true fi sub =>
    if cfg_disj c then
      match dj_update tm_toint MRaw (mg_strc c o) (tm_update c o f nb weak sub)
              (to_disj c ci m) fi with
      | Some d => Some (MDisj ci (of_d ci d))
      | None => None
      end
    else
      match st_update MRaw (tm_update c o f nb weak sub) (to_strc c o ci m) fi with
      | Some s => Some (of_strc ci s)
      | None => None
      end
  | AField ci false fi sub =>
    match tm_update c o f nb weak sub (snd (un_old fi m)) with
    | Some v => Some (MUnion fi (fst (un_old fi m)) v)
    | None => None
    end
  | AIndex lo hi elem sub =>
    match m with
    | MArray cell st sg pd =>
      if are_typ_compatible cell elem
      then upd_arr c o nb (tm_update c o f nb weak sub) lo hi cell (mk_sgm st sg pd) m
      else upd_fresh (tm_update c o f nb weak sub) lo hi elem m
    | _ => upd_fresh (tm_update c o f nb weak sub) lo hi elem m
    end
  end.

Theorem tm_update_sound : forall e c o (R : ctree -> ctree -> Prop) f nb,
  oracle_sound o e ->
  (forall w ty m t t', gamma e m t -> R t t' \/ (w = true /\ t' = t) ->
     exists m', f w ty m = Some m' /\ gamma e m' t') ->
  (forall a x, R a x -> leaves_sat (gamma_bit nb) x) ->
  forall off weak m t t',
  (weak = false -> off_single e off) -> off_inh e off ->
  gamma e m t ->
  (exists p, gamma_off e off p /\ ecupd R p t t') \/ (weak = true /\ t' = t) ->
  exists m', tm_update c o f nb weak off m = Some m' /\ gamma e m' t'.
Proof.
  intros e c o R f nb Ho HF HR.
  induction off as [ty|lo hi elem sub IH|ci st fi sub IH]; intros weak m t t' Hs Hi Hg Hu.
  - cbn [tm_update]. apply (HF weak ty m t t' Hg).
    destruct Hu as [[p [Hp Hu]]|Hu]; [left | right; exact Hu].
    simpl in Hp. subst p. inversion Hu; subst. assumption.
  - simpl in Hi. destruct Hi as [Hne Hi].
    assert (Hfb : gamma e (fb nb m) t').
    { apply (fb_sound e R nb m t t' Hg HR).
      destruct Hu as [[p [_ Hu]]|[_ Hu]]; [left; exists p; exact Hu | right; exact Hu]. }
    assert (Hcore : exists cells',
               as_arr t' = cells' /\
               (forall w j, eval_bound e lo <= j <= eval_bound e hi -> gamma e w (as_arr t j) ->
                  exists nv, tm_update c o f nb weak sub w = Some nv /\ gamma e nv (cells' j)) /\
               (forall j, ~ (eval_bound e lo <= j <= eval_bound e hi) ->
                  cells' j = as_arr t j)).
    { destruct Hu as [[p [Hp Hu]]|[Hw Heq]].
      - destruct p as [|[i|fj|fj] q]; simpl in Hp; try contradiction. destruct Hp as [Hir Hq].
        inversion Hu as [|i0 p0 cells cells' c' Hu' E1 E2| | |]; subst.
        exists cells'. split; [reflexivity |]. split.
        + intros w j Hj Hw. simpl in Hw. destruct (Z.eq_dec j i) as [Hji|Hn].
          * subst j. apply (IH weak w (cells i) (cells' i)).
            -- intros Hwk. exact (proj2 (Hs Hwk)).
            -- exact Hi.
            -- exact Hw.
            -- left. exists q. split; [exact Hq | exact Hu'].
          * rewrite (E2 j Hn). destruct weak.
            -- apply (IH true w (cells j) (cells j)).
               ++ intros Hd. discriminate Hd.
               ++ exact Hi.
               ++ exact Hw.
               ++ right. split; reflexivity.
            -- exfalso. destruct (Hs eq_refl) as [Heq _]. lia.
        + intros j Hj. simpl. apply E2. intros Hji. subst j. apply Hj. exact Hir.
      - subst t'. exists (as_arr t). split; [reflexivity |]. split; [| intros j _; reflexivity].
        intros w j Hj Hw0. subst weak. apply (IH true w (as_arr t j) (as_arr t j)).
        + intros Hd. discriminate Hd.
        + exact Hi.
        + exact Hw0.
        + right. split; reflexivity. }
    destruct Hcore as [cells' [Has [Hcell Hout]]].
    assert (Hfresh : exists m',
               upd_fresh (tm_update c o f nb weak sub) lo hi elem m = Some m' /\ gamma e m' t').
    { apply (upd_fresh_sound e _ lo hi elem m (as_arr t) cells' t'); try assumption.
      intros j. apply leaves_as_arr. eapply raw_sound. exact Hg. }
    cbn [tm_update].
    destruct m as [b|v ty|cj pad flds|cj cases|fj pad v|cell st0 sg pd]; try exact Hfresh.
    destruct (are_typ_compatible cell elem); [| exact Hfresh].
    apply (upd_arr_sound e c o nb _ lo hi cell (mk_sgm st0 sg pd) _ (as_arr t) cells' t' Ho);
      try assumption.
  - simpl in Hi. destruct st.
    + cbn [tm_update].
      assert (Hcore : exists c',
                 (forall w, gamma e w (as_str t fi) ->
                    exists v, tm_update c o f nb weak sub w = Some v /\ gamma e v c') /\
                 (forall fj, as_str t' fj = fupd (as_str t) fi c' fj)).
      { destruct Hu as [[p [Hp Hu]]|[Hw Heq]].
        - destruct p as [|[i|fj|fj] q]; simpl in Hp; try contradiction;
            destruct Hp as [Hst [Hfj Hq]]; try discriminate Hst. subst fj.
          inversion Hu as [| |fi0 p0 flds flds' c' Hu' E1 E2| |]; subst.
          exists (flds' fi). split.
          + intros w Hw. apply (IH weak w (flds fi) (flds' fi)).
            * exact Hs.
            * exact Hi.
            * exact Hw.
            * left. exists q. split; assumption.
          + intros fj. simpl. unfold fupd.
            destruct (Z.eqb_spec fj fi) as [Hj|Hn]; [subst fj; reflexivity | apply E2; exact Hn].
        - subst t'. exists (as_str t fi). split.
          + intros w Hw0. subst weak. apply (IH true w (as_str t fi) (as_str t fi)).
            * exact Hs.
            * exact Hi.
            * exact Hw0.
            * right. split; reflexivity.
          + intros fj. unfold fupd.
            destruct (Z.eqb_spec fj fi) as [Hj|Hn]; [subst fj; reflexivity | reflexivity]. }
      destruct Hcore as [c' [Hsub Hext]].
      destruct (cfg_disj c).
      * destruct (dj_update_sound mem (gamma e) tm_toint MRaw (mg_strc c o)
                    (tm_update c o f nb weak sub) (to_disj c ci m) (as_str t) fi c'
                    (fun a b H => mg_strc_l e c o a b _ Ho H)
                    (fun a b H => mg_strc_r e c o a b _ Ho H)
                    (fun p c0 H => H) Hsub (to_disj_sound e c ci m t Hg)) as [d' [E Hd]].
        rewrite E. eexists. split; [reflexivity |]. apply of_d_sound.
        eapply dj_sat_ext; [| exact Hd]. intros fj. symmetry. apply Hext.
      * pose proof (to_strc_sound e c o ci m t Ho Hg) as Hst.
        destruct (Hsub _ (st_read_sound mem (gamma e) MRaw (to_strc c o ci m) (as_str t) fi
                            (fun p c0 H => H) Hst)) as [v [Ev Hv]].
        destruct (st_update_sound mem (gamma e) MRaw (tm_update c o f nb weak sub)
                    (to_strc c o ci m) (as_str t) fi c' v Ev Hv Hst) as [s' [E Hs']].
        rewrite E. eexists. split; [reflexivity |]. apply of_strc_sound.
        eapply strc_sat_ext; [| exact Hs']. intros fj. symmetry. apply Hext.
    + cbn [tm_update].
      pose proof (fun tg rg => un_old_sound e fi m t tg rg Hg) as Hold.
      destruct (un_old fi m) as [pad v]. cbn [fst snd] in *.
      destruct Hu as [[p [Hp Hu]]|[Hw Heq]].
      * destruct p as [|[i|fj|fj] q]; simpl in Hp; try contradiction;
          destruct Hp as [Hst [Hfj Hq]]; try discriminate Hst. subst fj.
        inversion Hu as [| | |fi0 p0 t0 rest t0' Hu'
                         |fi0 a p0 t0 rest tg rest' t0' Hne P1 P2 Hu']; subst.
        -- destruct (Hold t0 rest (uview_self fi fi t0 rest)) as [A B].
           destruct (IH weak v t0 t0' Hs Hi A (or_introl (ex_intro _ q (conj Hq Hu'))))
             as [v' [E Hv']].
           rewrite E. eexists. split; [reflexivity |]. apply union_intro; assumption.
        -- destruct (Hold tg rest' (or_intror (conj Hne (conj P1 P2)))) as [A B].
           destruct (IH weak v tg t0' Hs Hi A (or_introl (ex_intro _ q (conj Hq Hu'))))
             as [v' [E Hv']].
           rewrite E. eexists. split; [reflexivity |]. apply union_intro; assumption.
      * subst t' weak. destruct (uv_ex t fi) as [tg0 [rg0 Hu0]].
        destruct (Hold tg0 rg0 Hu0) as [A0 _].
        destruct (IH true v tg0 tg0 Hs Hi A0 (or_intror (conj eq_refl eq_refl))) as [v' [E Hv']].
        rewrite E. eexists. split; [reflexivity |].
        apply gamma_union_iff. intros tg rg Hu1. destruct (Hold tg rg Hu1) as [A B].
        split; [| exact B].
        destruct (IH true v tg tg Hs Hi A (or_intror (conj eq_refl eq_refl))) as [v'' [E' Hv'']].
        rewrite E in E'. injection E' as <-. exact Hv''.
Qed.

(** [set]: write a scalar value. *)
Definition tm_set (c : cfg) (o : oracle) (weak : bool) (m : mem) (off : aoffset) (nv : mval) :
    option mem :=
  tm_update c o
    (fun w ty x => Some (of_value ty (if w then mv_join (to_value ty x) nv else nv)))
    (mv_to_bit nv) weak off m.

Theorem tm_set_sound : forall e c o weak m off nv t t' p,
  oracle_sound o e -> (weak = false -> off_single e off) ->
  gamma e m t -> gamma_off e off p ->
  ecupd (fun _ x => leaves_sat (gamma_mval nv) x) p t t' ->
  exists m', tm_set c o weak m off nv = Some m' /\ gamma e m' t'.
Proof.
  intros e c o weak m off nv t t' p Ho Hs Hg Hp Hu. unfold tm_set.
  refine (tm_update_sound e c o (fun _ x => leaves_sat (gamma_mval nv) x) _ (mv_to_bit nv) Ho
            _ _ off weak m t t' Hs (gamma_off_inh e off p Hp) Hg
            (or_introl (ex_intro _ p (conj Hp Hu)))).
  - intros w ty x a a' Hx [Hr|[Hw Heq]]; (eexists; split; [reflexivity |]); simpl.
    + destruct w; [| exact Hr]. eapply leaves_sat_impl; [| exact Hr].
      intros z. apply mv_join_sound_r.
    + subst w a'. eapply leaves_sat_impl; [| eapply to_value_sound; exact Hx].
      intros z. apply mv_join_sound_l.
  - intros a x H. eapply leaves_sat_impl; [| exact H]. intros z. apply mv_to_bit_sound.
Qed.

(** [erase]: write the bits [b]. *)
Definition tm_erase (c : cfg) (o : oracle) (weak : bool) (m : mem) (off : aoffset) (b : bit) :
    option mem :=
  tm_update c o (fun w _ x => Some (if w then tm_weak_erase b x else MRaw b)) b weak off m.

Theorem tm_erase_sound : forall e c o weak m off b t t' p,
  oracle_sound o e -> (weak = false -> off_single e off) ->
  gamma e m t -> gamma_off e off p ->
  ecupd (fun _ x => leaves_sat (gamma_bit b) x) p t t' ->
  exists m', tm_erase c o weak m off b = Some m' /\ gamma e m' t'.
Proof.
  intros e c o weak m off b t t' p Ho Hs Hg Hp Hu. unfold tm_erase.
  refine (tm_update_sound e c o (fun _ x => leaves_sat (gamma_bit b) x) _ b Ho
            _ _ off weak m t t' Hs (gamma_off_inh e off p Hp) Hg
            (or_introl (ex_intro _ p (conj Hp Hu)))).
  - intros w ty x a a' Hx [Hr|[Hw Heq]]; (eexists; split; [reflexivity |]).
    + destruct w; [apply tm_weak_erase_sound; right; exact Hr | exact Hr].
    + subst w a'. apply tm_weak_erase_sound. left. exact Hx.
  - intros a x H. exact H.
Qed.

(** [overwrite]: write a memory. *)
Definition tm_overwrite (c : cfg) (o : oracle) (weak : bool) (dst : mem) (off : aoffset)
    (src : mem) : option mem :=
  tm_update c o (fun w _ x => Some (if w then tm_smash c o x src else src)) (raw src) weak off
    dst.

Theorem tm_overwrite_sound : forall e c o weak dst off src t t' p,
  oracle_sound o e -> (weak = false -> off_single e off) ->
  gamma e dst t -> gamma_off e off p ->
  ecupd (fun _ x => gamma e src x) p t t' ->
  exists m', tm_overwrite c o weak dst off src = Some m' /\ gamma e m' t'.
Proof.
  intros e c o weak dst off src t t' p Ho Hs Hg Hp Hu. unfold tm_overwrite.
  refine (tm_update_sound e c o (fun _ x => gamma e src x) _ (raw src) Ho
            _ _ off weak dst t t' Hs (gamma_off_inh e off p Hp) Hg
            (or_introl (ex_intro _ p (conj Hp Hu)))).
  - intros w ty x a a' Hx [Hr|[Hw Heq]]; (eexists; split; [reflexivity |]).
    + destruct w; [apply tm_smash_sound_r; assumption | exact Hr].
    + subst w a'. apply tm_smash_sound_l; assumption.
  - intros a x H. eapply raw_sound. exact H.
Qed.

(** [reinforce]: reduce the value at a precise offset; [None] is bottom. *)
Definition tm_reinforce (c : cfg) (o : oracle) (red : mval -> option mval) (m : mem)
    (off : aoffset) : option mem :=
  tm_update c o
    (fun w ty x => if w then Some x else option_map (of_value ty) (red (to_value ty x)))
    bit_top false off m.

Theorem tm_reinforce_sound : forall e c o (Q : cval -> Prop) red m off t t' p,
  oracle_sound o e ->
  (forall v x, gamma_mval v x -> Q x -> exists v', red v = Some v' /\ gamma_mval v' x) ->
  off_single e off ->
  gamma e m t -> gamma_off e off p ->
  ecupd (fun a a' => a' = a /\ exists x, a = CLeaf x /\ Q x) p t t' ->
  exists m', tm_reinforce c o red m off = Some m' /\ gamma e m' t'.
Proof.
  intros e c o Q red m off t t' p Ho Hred Hs Hg Hp Hu. unfold tm_reinforce.
  refine (tm_update_sound e c o (fun a a' => a' = a /\ exists x, a = CLeaf x /\ Q x) _ bit_top
            Ho _ _ off false m t t' (fun _ => Hs) (gamma_off_inh e off p Hp) Hg
            (or_introl (ex_intro _ p (conj Hp Hu)))).
  - intros w ty x a a' Hx [[Heq [z [Ha Hq]]]|[Hw Heq]].
    + subst a' a. destruct w.
      * eexists. split; [reflexivity | exact Hx].
      * pose proof (to_value_sound e ty x _ Hx) as Hv. simpl in Hv.
        destruct (Hred _ _ Hv Hq) as [v' [E Hv']]. rewrite E. simpl.
        eexists. split; [reflexivity | exact Hv'].
    + subst w a'. eexists. split; [reflexivity | exact Hx].
  - intros a x _. exact (tm_top_sound e x).
Qed.

(** [segmentation_hint].  A fresh array is built only when the oracle orders
    its two bounds (upstream builds it in any case). *)
Definition add_bounds (c : cfg) (o : oracle) (ty : mtyp) (bounds : list mbound) (x : mem) : mem :=
  match x with
  | MRaw b =>
    match bounds with
    | l :: u :: rest =>
      if b_le o l u
      then of_sgm ty (seg_add_bounds o (tm_smash c o) MRaw (cfg_limit c) rest
                        (seg_single b l u x))
      else x
    | _ => x
    end
  | MArray cell st sg pd =>
    of_sgm cell (seg_add_bounds o (tm_smash c o) MRaw (cfg_limit c) bounds (mk_sgm st sg pd))
  | _ => x
  end.

Lemma add_bounds_sound : forall e c o ty bounds x t,
  oracle_sound o e -> gamma e x t -> gamma e (add_bounds c o ty bounds x) t.
Proof.
  intros e c o ty bounds x t Ho Hg.
  assert (HsL : forall a b c0, gamma e a c0 -> gamma e (tm_smash c o a b) c0).
  { intros a b c0 H. apply tm_smash_sound_l; assumption. }
  assert (HsR : forall a b c0, gamma e b c0 -> gamma e (tm_smash c o a b) c0).
  { intros a b c0 H. apply tm_smash_sound_r; assumption. }
  destruct x as [b|v ty0|cj pad flds|cj cases|fj pad v|cell st sg pd]; cbn [add_bounds];
    try exact Hg.
  - destruct bounds as [|l [|u rest]]; try exact Hg.
    destruct (b_le o l u) eqn:E; [| exact Hg].
    apply of_sgm_sound.
    apply (seg_add_bounds_sound mem (gamma e) e o (tm_smash c o) MRaw (cfg_limit c) rest
             (seg_single b l u (MRaw b)) (as_arr t) Ho HsL HsR (fun q c0 H => H)).
    apply seg_single_sound.
    + eapply b_le_sound; eassumption.
    + intros i _. apply leaves_as_arr. exact Hg.
    + intros i _. apply leaves_as_arr. exact Hg.
  - apply of_sgm_sound.
    exact (seg_add_bounds_sound mem (gamma e) e o (tm_smash c o) MRaw (cfg_limit c) bounds
             (mk_sgm st sg pd) (as_arr t) Ho HsL HsR (fun q c0 H => H) Hg).
Qed.

Definition tm_segmentation_hint (c : cfg) (o : oracle) (m : mem) (off : aoffset)
    (bounds : list mbound) : option mem :=
  tm_update c o (fun _ ty x => Some (add_bounds c o ty bounds x)) bit_top true off m.

Theorem tm_segmentation_hint_sound : forall e c o m off bounds t,
  oracle_sound o e -> off_inh e off -> gamma e m t ->
  exists m', tm_segmentation_hint c o m off bounds = Some m' /\ gamma e m' t.
Proof.
  intros e c o m off bounds t Ho Hi Hg. unfold tm_segmentation_hint.
  refine (tm_update_sound e c o (fun _ _ => False) _ bit_top Ho _ _ off true m t t _ Hi Hg
            (or_intror (conj eq_refl eq_refl))).
  - intros w ty x a a' Hx [[]|[_ Heq]]. subst a'.
    eexists. split; [reflexivity |]. apply add_bounds_sound; assumption.
  - intros a x [].
  - intros Hd. discriminate Hd.
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. [is_included]                                                          *)
(** ------------------------------------------------------------------------- *)

Definition is_mstruct (m : mem) : bool :=
  match m with
  | MStruct _ _ _ => true
  | _ => false
  end.

Lemma of_to_d_sound : forall e ci cases t,
  forallb (fun c => is_mstruct (snd c)) cases = true ->
  dj_sat (gamma e) (to_d cases) (as_str t) -> gamma e (MDisj ci cases) t.
Proof.
  intros e ci cases t Hall [c [Hin Hc]]. cbn [gamma]. apply cases_sat_ex.
  unfold to_d in Hin. apply in_map_iff in Hin. destruct Hin as [c0 [E Hin0]]. subst c.
  exists c0. split; [exact Hin0 |]. rewrite forallb_forall in Hall. specialize (Hall c0 Hin0).
  simpl in Hc. destruct (snd c0) as [b|v ty|cj pad flds|cj cs|fj pad v|cell st sg pd];
    try discriminate Hall.
  exact (of_strc_sound e cj (mk_strc pad flds) t Hc).
Qed.

Fixpoint tm_incl (fuel : nat) (m1 m2 : mem) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S n =>
    match m2 with
    | MRaw r => bit_is_included (raw m1) r
    | MScalar v2 t2 =>
      match m1 with
      | MScalar v1 t1 => are_typ_compatible t1 t2 && mv_is_included v1 v2
      | _ => false
      end
    | MStruct c2 p2 f2 =>
      match m1 with
      | MStruct c1 p1 f1 =>
        Z.eqb c1 c2 && st_is_included (tm_incl n) MRaw (mk_strc p1 f1) (mk_strc p2 f2)
      | _ => false
      end
    | MDisj c2 cs2 =>
      match m1 with
      | MDisj c1 cs1 =>
        Z.eqb c1 c2 && forallb (fun c => is_mstruct (snd c)) cs2 &&
        dj_is_included (tm_incl n) MRaw (to_d cs1) (to_d cs2)
      | _ => false
      end
    | MUnion f2 p2 v2 =>
      match m1 with
      | MUnion f1 p1 v1 => Z.eqb f1 f2 && bit_is_included p1 p2 && tm_incl n v1 v2
      | _ => false
      end
    | MArray c2 s2 g2 d2 =>
      match m1 with
      | MArray c1 s1 g1 d1 =>
        are_typ_compatible c1 c2 &&
        seg_is_included (tm_incl n) (mk_sgm s1 g1 d1) (mk_sgm s2 g2 d2)
      | _ => false
      end
    end
  end.

Lemma tm_incl_sound : forall e n m1 m2 t,
  tm_incl n m1 m2 = true -> gamma e m1 t -> gamma e m2 t.
Proof.
  intros e n. induction n as [|n IH]; intros m1 m2 t H Hg; [discriminate H |].
  cbn [tm_incl] in H.
  destruct m2 as [r|v2 t2|c2 p2 f2|c2 cs2|f2 p2 v2|c2 s2 g2 d2].
  - simpl. eapply leaves_sat_impl; [| eapply raw_sound; exact Hg].
    intros x. apply bit_is_included_sound. exact H.
  - destruct m1 as [b|v1 t1|c1 p1 f1|c1 cs1|f1 p1 v1|c1 s1 g1 d1]; try discriminate H.
    apply andb_true_iff in H. destruct H as [_ H]. simpl.
    eapply leaves_sat_impl; [| exact Hg]. intros x. apply mv_is_included_sound. exact H.
  - destruct m1 as [b|v1 t1|c1 p1 f1|c1 cs1|f1 p1 v1|c1 s1 g1 d1]; try discriminate H.
    apply andb_true_iff in H. destruct H as [_ H].
    apply (of_strc_sound e c2 (mk_strc p2 f2)).
    apply (st_is_included_sound mem (gamma e) (tm_incl n) MRaw (mk_strc p1 f1) (mk_strc p2 f2)
             (as_str t) IH (fun p c H0 => H0) (fun p c H0 => H0) H).
    exact (to_strc0_sound e _ t Hg).
  - destruct m1 as [b|v1 t1|c1 p1 f1|c1 cs1|f1 p1 v1|c1 s1 g1 d1]; try discriminate H.
    apply andb_true_iff in H. destruct H as [H H2].
    apply andb_true_iff in H. destruct H as [_ H1].
    apply of_to_d_sound; [exact H1 |].
    apply (dj_is_included_sound mem (gamma e) (tm_incl n) MRaw (to_d cs1) (to_d cs2)
             (as_str t) IH (fun p c H0 => H0) (fun p c H0 => H0) H2).
    apply to_d_sound. exact Hg.
  - destruct m1 as [b|v1 t1|c1 p1 f1|c1 cs1|f1 p1 v1|c1 s1 g1 d1]; try discriminate H.
    apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H1 H2].
    apply Z.eqb_eq in H1. subst f1.
    apply gamma_union_iff. intros tg rg Hu.
    destruct (proj1 (gamma_union_iff e f2 p1 v1 t) Hg tg rg Hu) as [A B]. split.
    + eapply IH; eassumption.
    + eapply leaves_sat_impl; [| exact B]. intros x. apply bit_is_included_sound. exact H2.
  - destruct m1 as [b|v1 t1|c1 p1 f1|c1 cs1|f1 p1 v1|c1 s1 g1 d1]; try discriminate H.
    apply andb_true_iff in H. destruct H as [_ H].
    apply (of_sgm_sound e c2 (mk_sgm s2 g2 d2)).
    apply (seg_is_included_sound mem (gamma e) e (tm_incl n) (mk_sgm s1 g1 d1)
             (mk_sgm s2 g2 d2) (as_arr t) IH H).
    exact Hg.
Qed.

Definition tm_is_included (m1 m2 : mem) : bool :=
  tm_incl (S (mem_size m1 + mem_size m2)) m1 m2.

Theorem tm_is_included_sound : forall e m1 m2 t,
  tm_is_included m1 m2 = true -> gamma e m1 t -> gamma e m2 t.
Proof. intros e m1 m2 t. apply tm_incl_sound. Qed.

(** ------------------------------------------------------------------------- *)
(** 8. [incr_bound]                                                           *)
(** ------------------------------------------------------------------------- *)

Fixpoint tm_incr (fuel : nat) (c : cfg) (o : oracle) (x : var_id) (i : option Z) (m : mem)
    {struct fuel} : mem :=
  match fuel with
  | O => MRaw (raw m)
  | S n =>
    match m with
    | MRaw _ => m
    | MScalar _ _ => m
    | MStruct ci pad flds =>
      MStruct ci pad (map (fun kv => (fst kv, tm_incr n c o x i (snd kv))) flds)
    | MDisj ci cases => MDisj ci (map (fun k => (fst k, tm_incr n c o x i (snd k))) cases)
    | MUnion fi pad v => MUnion fi pad (tm_incr n c o x i v)
    | MArray cell st sg pd =>
      match seg_incr_bound o (tm_smash c o) MRaw raw x i (mk_sgm st sg pd) with
      | Some r => of_sgm cell (seg_map (tm_incr n c o x i) r)
      | None => MRaw (raw m)
      end
    end
  end.

Lemma tm_incr_sound : forall e e' c o x i,
  oracle_sound o e -> env_incr e e' x i ->
  forall n m t, gamma e m t -> gamma e' (tm_incr n c o x i m) t.
Proof.
  intros e e' c o x i Ho He. induction n as [|n IH]; intros m t Hg; cbn [tm_incr].
  - exact (raw_sound e m t Hg).
  - destruct m as [b|v ty|ci pad flds|ci cases|fi pad v|cell st sg pd].
    + exact Hg.
    + exact Hg.
    + cbn [gamma]. intros fi.
      apply (flds_sat_we (gamma e) (gamma e') (fun _ => False) (leaves_sat (gamma_bit pad))
               (leaves_sat (gamma_bit pad)) (tm_incr n c o x i)).
      * apply Forall_forall. intros kv _ c0 [H|[]]. apply IH. exact H.
      * intros [H|[]]. exact H.
      * left. apply Hg.
    + cbn [gamma]. apply cases_sat_ex. simpl in Hg. apply cases_sat_ex in Hg.
      destruct Hg as [c0 [Hin Hc]]. exists (fst c0, tm_incr n c o x i (snd c0)). split.
      * apply (in_map (fun k => (fst k, tm_incr n c o x i (snd k)))). exact Hin.
      * apply IH. exact Hc.
    + apply gamma_union_iff. intros tg rg Hu.
      destruct (proj1 (gamma_union_iff e fi pad v t) Hg tg rg Hu) as [A B].
      split; [apply IH; exact A | exact B].
    + destruct (seg_incr_bound o (tm_smash c o) MRaw raw x i (mk_sgm st sg pd)) as [s|] eqn:E.
      * apply of_sgm_sound.
        apply (seg_map_sound mem mem (gamma e) (gamma e') (eval_bound e') (tm_incr n c o x i) s
                 (as_arr t)).
        -- intros v j H. apply IH. exact H.
        -- apply (seg_incr_bound_sound mem (gamma e) e e' o (tm_smash c o) MRaw raw x i
                    (mk_sgm st sg pd) s (as_arr t) Ho He
                    (fun a b c0 H => tm_smash_sound_l e c o a b c0 Ho H)
                    (fun a b c0 H => tm_smash_sound_r e c o a b c0 Ho H)
                    (fun q c0 H => H) (fun m0 c0 H => raw_sound e m0 c0 H) Hg E).
      * exact (raw_sound e _ t Hg).
Qed.

(** [incr_bound]: the memory after the assignment [x := x + i] ([None]: any
    assignment to [x]). *)
Definition tm_incr_bound (c : cfg) (o : oracle) (x : var_id) (i : option Z) (m : mem) : mem :=
  tm_incr (mem_size m) c o x i m.

Theorem tm_incr_bound_sound : forall e e' c o x i m t,
  oracle_sound o e -> env_incr e e' x i -> gamma e m t ->
  gamma e' (tm_incr_bound c o x i m) t.
Proof. intros e e' c o x i m t Ho He Hg. apply (tm_incr_sound e e' c o x i Ho He). exact Hg. Qed.
