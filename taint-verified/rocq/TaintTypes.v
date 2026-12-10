(** * TaintTypes: foundation of [Taint_core].

    Shared types, lattice operations, bit-granular taint maps over
    [ModelVerified.LmapBitwise], canonical [HptmapVerified] Patricia-tree
    memory zones ([TaintZone.tzone]), statement sets ([HptSet.pset]),
    multi-namespace maps ([HptTree.ptree single_taint_state]), parametric
    O(1) hash-consing hooks ([taint_hc_hooks]), and the relational
    two-execution non-interference concretization for Frama-C 34.0~beta Eva's
    [Taint_domain].

    All types are non-dependent so OCaml extraction produces zero
    [Obj.magic] and zero [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Export TaintZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Three-point taint lattice (Untainted < Indirect < Direct)      *)
(** ========================================================================= *)

Inductive taint_kind : Type :=
| Untainted
| Indirect
| Direct.

Definition taint_rank (t : taint_kind) : Z :=
  match t with
  | Untainted => 0
  | Indirect => 1
  | Direct => 2
  end.

Definition taint_le (t1 t2 : taint_kind) : Prop :=
  taint_rank t1 <= taint_rank t2.

Definition taint_leb (t1 t2 : taint_kind) : bool :=
  Z.leb (taint_rank t1) (taint_rank t2).

Definition taint_eqb (t1 t2 : taint_kind) : bool :=
  match t1, t2 with
  | Untainted, Untainted => true
  | Indirect, Indirect => true
  | Direct, Direct => true
  | _, _ => false
  end.

Definition taint_join (t1 t2 : taint_kind) : taint_kind :=
  match t1, t2 with
  | Direct, _ | _, Direct => Direct
  | Indirect, _ | _, Indirect => Indirect
  | Untainted, Untainted => Untainted
  end.

Definition taint_meet (t1 t2 : taint_kind) : taint_kind :=
  match t1, t2 with
  | Untainted, _ | _, Untainted => Untainted
  | Indirect, _ | _, Indirect => Indirect
  | Direct, Direct => Direct
  end.

Theorem taint_leb_spec : forall t1 t2, taint_leb t1 t2 = true <-> taint_le t1 t2.
Proof.
  intros [] []; unfold taint_leb, taint_le, taint_rank; simpl;
    split; intros H; try lia; try reflexivity; try discriminate.
Qed.

Theorem taint_leb_refl : forall t, taint_leb t t = true.
Proof. intros []; reflexivity. Qed.

Theorem taint_eqb_spec : forall t1 t2, taint_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros [] []; simpl; split; intros H; try reflexivity; try discriminate.
Qed.

Theorem taint_join_comm : forall t1 t2, taint_join t1 t2 = taint_join t2 t1.
Proof. intros [] []; reflexivity. Qed.

Theorem taint_join_assoc : forall t1 t2 t3,
  taint_join (taint_join t1 t2) t3 = taint_join t1 (taint_join t2 t3).
Proof. intros [] [] []; reflexivity. Qed.

Theorem taint_join_idem : forall t, taint_join t t = t.
Proof. intros []; reflexivity. Qed.

Theorem taint_meet_comm : forall t1 t2, taint_meet t1 t2 = taint_meet t2 t1.
Proof. intros [] []; reflexivity. Qed.

Theorem taint_meet_le_l : forall t1 t2, taint_le (taint_meet t1 t2) t1.
Proof. intros [] []; unfold taint_le, taint_rank; simpl; lia. Qed.

Theorem taint_meet_le_r : forall t1 t2, taint_le (taint_meet t1 t2) t2.
Proof. intros [] []; unfold taint_le, taint_rank; simpl; lia. Qed.

Theorem taint_meet_glb : forall t1 t2 t3,
  taint_le t3 t1 -> taint_le t3 t2 -> taint_le t3 (taint_meet t1 t2).
Proof. intros [] [] [] H1 H2; unfold taint_le, taint_rank in *; simpl in *; lia. Qed.

(** Join-semilattice operations for plugging [taint_kind] into
    [ModelVerified.LmapBitwise].  Default value is [Untainted] (bottom). *)
Definition taint_lat_ops : lat_ops taint_kind :=
  mk_lat_ops taint_join taint_leb taint_eqb Direct Untainted Untainted true.

Theorem taint_lat_laws : lat_laws taint_lat_ops taint_le.
Proof.
  constructor; unfold taint_le, taint_rank; simpl;
    intros; repeat match goal with t : taint_kind |- _ => destruct t end;
    simpl in *; try lia; try reflexivity; try discriminate.
Qed.

(** ========================================================================= *)
(** Section 2: Bit-granular taint maps over [ModelVerified.LmapBitwise]       *)
(** ========================================================================= *)

Definition taint_lmb : Type := lmap_bitwise taint_kind.

Definition wf_taint_lmb (env : model_env) (m : taint_lmb) : Prop :=
  wf_lmb taint_lat_ops env m.

Definition gamma_taint_lmb (env : model_env) (m : taint_lmb)
  (f : base_id -> Z -> taint_kind) : Prop :=
  gamma_lmb taint_lat_ops taint_le env m f.

Definition tlmb_empty : taint_lmb := lmb_empty.
Definition tlmb_top : taint_lmb := lmb_top.
Definition tlmb_bottom : taint_lmb := lmb_bottom.

Definition tlmb_find (env : model_env) (m : taint_lmb) (z : tzone) : taint_kind :=
  match lmb_find taint_lat_ops env m (tzone_to_zone z) with
  | Some t => t
  | None => Untainted
  end.

Definition tlmb_add_binding (env : model_env) (exact : bool)
  (m : taint_lmb) (z : tzone) (t : taint_kind) : taint_lmb :=
  lmb_add_binding taint_lat_ops env exact m (tzone_to_zone z) t.

Definition tlmb_add_binding_loc (env : model_env) (exact : bool)
  (m : taint_lmb) (loc : location) (t : taint_kind) : taint_lmb :=
  lmb_add_binding_loc taint_lat_ops env exact m loc t.

Definition tlmb_join (env : model_env) (m1 m2 : taint_lmb) : taint_lmb :=
  lmb_join taint_lat_ops env m1 m2.

Definition tlmb_is_included (env : model_env) (m1 m2 : taint_lmb) : bool :=
  lmb_is_included taint_lat_ops env m1 m2.

Definition tlmb_remove_base (b : base_id) (m : taint_lmb) : taint_lmb :=
  lmb_remove_base b m.

Definition tlmb_filter_base (fb : base_id -> bool) (m : taint_lmb) : taint_lmb :=
  lmb_filter_base fb m.

Theorem tlmb_empty_wf : forall env, wf_taint_lmb env tlmb_empty.
Proof. intros env. apply lmb_empty_wf. Qed.

Theorem tlmb_top_wf : forall env, wf_taint_lmb env tlmb_top.
Proof. intros env. apply lmb_top_wf. Qed.

Theorem tlmb_join_wf : forall env m1 m2,
  wf_taint_lmb env m1 -> wf_taint_lmb env m2 -> wf_taint_lmb env (tlmb_join env m1 m2).
Proof. intros env m1 m2 H1 H2. apply lmb_join_wf; assumption. Qed.

Theorem tlmb_join_sound_l : forall env m1 m2 f,
  wf_taint_lmb env m1 -> wf_taint_lmb env m2 ->
  gamma_taint_lmb env m1 f -> gamma_taint_lmb env (tlmb_join env m1 m2) f.
Proof. intros env m1 m2 f H1 H2 Hg. exact (lmb_join_sound_l _ _ _ _ _ _ _ taint_lat_laws H1 H2 Hg). Qed.

Theorem tlmb_join_sound_r : forall env m1 m2 f,
  wf_taint_lmb env m1 -> wf_taint_lmb env m2 ->
  gamma_taint_lmb env m2 f -> gamma_taint_lmb env (tlmb_join env m1 m2) f.
Proof. intros env m1 m2 f H1 H2 Hg. exact (lmb_join_sound_r _ _ _ _ _ _ _ taint_lat_laws H1 H2 Hg). Qed.

Theorem tlmb_is_included_sound : forall env m1 m2 f,
  wf_taint_lmb env m1 -> wf_taint_lmb env m2 ->
  tlmb_is_included env m1 m2 = true ->
  gamma_taint_lmb env m1 f -> gamma_taint_lmb env m2 f.
Proof.
  intros env m1 m2 f H1 H2 Hi Hg.
  exact (lmb_is_included_sound _ _ _ _ _ _ _ taint_lat_laws H1 H2 Hi Hg).
Qed.

Theorem tlmb_is_included_refl : forall env m,
  wf_taint_lmb env m -> tlmb_is_included env m m = true.
Proof.
  intros env m Hwf. apply lmb_is_included_refl; [exact taint_leb_refl | exact Hwf].
Qed.

Theorem tlmb_find_sound : forall env m z f b p,
  wf_tzone z ->
  gamma_taint_lmb env m f -> gamma_tzone z b p ->
  0 <= b -> in_range env b p ->
  taint_le (f b p) (tlmb_find env m z).
Proof.
  intros env m z f b p Hwz Hg Hz Hb Hr. unfold tlmb_find.
  apply (proj2 (tzone_to_zone_gamma z b p Hwz)) in Hz.
  destruct (lmb_find_sound _ _ _ _ _ _ _ _ _ taint_lat_laws Hg Hz Hb Hr) as (x & Hx & Hle).
  rewrite Hx. exact Hle.
Qed.

Theorem tlmb_add_binding_wf : forall env exact m z t,
  wf_taint_lmb env m -> wf_tzone z -> wf_taint_lmb env (tlmb_add_binding env exact m z t).
Proof.
  intros env exact m z t Hm Hz. unfold tlmb_add_binding.
  apply lmb_add_binding_wf; [exact Hm | apply tzone_to_zone_wf; exact Hz].
Qed.

Theorem tlmb_add_binding_weak_sound : forall env m z t f f',
  wf_taint_lmb env m -> wf_tzone z ->
  gamma_taint_lmb env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     taint_le (f' b p) (f b p) \/ (gamma_tzone z b p /\ taint_le (f' b p) t)) ->
  gamma_taint_lmb env (tlmb_add_binding env false m z t) f'.
Proof.
  intros env m z t f f' Hm Hz Hg Hf. unfold tlmb_add_binding.
  eapply lmb_add_binding_weak_sound;
    [exact taint_lat_laws | exact Hm | apply tzone_to_zone_wf; exact Hz | exact Hg |].
  intros b p Hb Hr. destruct (Hf b p Hb Hr) as [H | [Hgz Hle]]; [left; exact H |].
  right. split; [apply (proj2 (tzone_to_zone_gamma z b p Hz)); exact Hgz | exact Hle].
Qed.

Theorem tlmb_add_binding_exact_sound : forall env m z t f f',
  wf_taint_lmb env m -> wf_tzone z ->
  gamma_taint_lmb env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if tzone_memb z b p then taint_le (f' b p) t else taint_le (f' b p) (f b p)) ->
  gamma_taint_lmb env (tlmb_add_binding env true m z t) f'.
Proof.
  intros env m z t f f' Hm Hz Hg Hf. unfold tlmb_add_binding.
  eapply lmb_add_binding_exact_sound;
    [exact taint_lat_laws | exact Hm | apply tzone_to_zone_wf; exact Hz | exact Hg |].
  intros b p Hb Hr. specialize (Hf b p Hb Hr).
  destruct (zone_memb (tzone_to_zone z) b p) eqn:Ez, (tzone_memb z b p) eqn:Etz; try exact Hf.
  - apply zone_memb_spec in Ez. apply (proj1 (tzone_to_zone_gamma z b p Hz)) in Ez.
    apply tzone_memb_spec in Ez. congruence.
  - apply tzone_memb_spec in Etz. apply (proj2 (tzone_to_zone_gamma z b p Hz)) in Etz.
    apply zone_memb_spec in Etz. congruence.
Qed.

Theorem tlmb_add_binding_loc_wf : forall env exact m loc t,
  wf_taint_lmb env m -> wf_loc loc -> wf_taint_lmb env (tlmb_add_binding_loc env exact m loc t).
Proof. intros env exact m loc t Hm Hl. apply lmb_add_binding_loc_wf; assumption. Qed.

Theorem tlmb_add_binding_loc_weak_sound : forall env m loc t f f',
  wf_taint_lmb env m -> wf_loc loc ->
  gamma_taint_lmb env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     taint_le (f' b p) (f b p) \/ (loc_covers loc b p /\ taint_le (f' b p) t)) ->
  gamma_taint_lmb env (tlmb_add_binding_loc env false m loc t) f'.
Proof.
  intros env m loc t f f' Hm Hl Hg Hf.
  exact (lmb_add_binding_loc_weak_sound _ _ _ _ _ _ _ _ _ taint_lat_laws Hm Hl Hg Hf).
Qed.

Theorem tlmb_add_binding_loc_exact_sound : forall env m loc t f f',
  wf_taint_lmb env m -> wf_loc loc ->
  gamma_taint_lmb env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if loc_memb loc b p then taint_le (f' b p) t else taint_le (f' b p) (f b p)) ->
  gamma_taint_lmb env (tlmb_add_binding_loc env true m loc t) f'.
Proof.
  intros env m loc t f f' Hm Hl Hg Hf.
  exact (lmb_add_binding_loc_exact_sound _ _ _ _ _ _ _ _ _ taint_lat_laws Hm Hl Hg Hf).
Qed.

(** ========================================================================= *)
(** Section 3: Patricia statement sets, taint namespaces, and domain states   *)
(** ========================================================================= *)

(** Statement identifiers and taint namespace identifiers (non-negative Z).
    Namespace 0 = "default", 1 = "private", 2 = "public", >= 3 = custom. *)
Definition stmt_id : Type := Z.
Definition taint_ns : Type := Z.

Definition ns_default : taint_ns := 0.
Definition ns_private : taint_ns := 1.
Definition ns_public : taint_ns := 2.

(** Canonical Patricia set of active tainted assume statements. *)
Definition stmt_set : Type := pset.

Definition wf_stmt_set (s : stmt_set) : Prop := wf_pset s.

Definition ss_empty : stmt_set := ps_empty.
Definition ss_is_empty (s : stmt_set) : bool := ps_is_empty s.
Definition ss_mem (id : stmt_id) (s : stmt_set) : bool := ps_mem id s.
Definition ss_elements (s : stmt_set) : list stmt_id := ps_elements s.

Definition ss_add_hc (intern : stmt_set -> stmt_set) (id : stmt_id) (s : stmt_set) : stmt_set :=
  ps_add_hc intern id s.
Definition ss_add (id : stmt_id) (s : stmt_set) : stmt_set := ps_add id s.

Definition ss_remove_hc (intern : stmt_set -> stmt_set) (id : stmt_id) (s : stmt_set) : stmt_set :=
  ps_remove_hc intern id s.
Definition ss_remove (id : stmt_id) (s : stmt_set) : stmt_set := ps_remove id s.

Definition ss_union_hc (intern : stmt_set -> stmt_set) (feq : stmt_set -> stmt_set -> bool)
  (s1 s2 : stmt_set) : stmt_set :=
  ps_union_hc intern feq s1 s2.
Definition ss_union (s1 s2 : stmt_set) : stmt_set :=
  ps_union (fun _ _ => false) s1 s2.

Definition ss_inter_hc (intern : stmt_set -> stmt_set) (feq : stmt_set -> stmt_set -> bool)
  (s1 s2 : stmt_set) : stmt_set :=
  ps_inter_hc intern feq s1 s2.
Definition ss_inter (s1 s2 : stmt_set) : stmt_set :=
  ps_inter (fun _ _ => false) s1 s2.

Definition ss_filter_hc (intern : stmt_set -> stmt_set) (f : stmt_id -> bool) (s : stmt_set)
  : stmt_set :=
  ps_filter_hc intern f s.
Definition ss_filter (f : stmt_id -> bool) (s : stmt_set) : stmt_set :=
  ps_filter f s.

Definition ss_included_hc (feq : stmt_set -> stmt_set -> bool) (s1 s2 : stmt_set) : bool :=
  ps_subset feq s1 s2.
Definition ss_included (s1 s2 : stmt_set) : bool :=
  ps_subset (fun _ _ => false) s1 s2.

Lemma ss_empty_wf : wf_stmt_set ss_empty.
Proof. exact wf_ps_empty. Qed.

Lemma ss_mem_spec : forall id s,
  wf_stmt_set s -> (ss_mem id s = true <-> In id (ss_elements s)).
Proof.
  intros id s Hwf. unfold ss_mem, ss_elements, ps_elements.
  rewrite in_map_iff, ps_mem_find_iff. split.
  - intro Hf. exists (id, tt). split; [reflexivity | apply (pt_to_list_In_iff s Hwf); exact Hf].
  - intros [[k []] [Heq Hin]]. simpl in Heq. subst k.
    apply (pt_to_list_In_iff s Hwf). exact Hin.
Qed.

Lemma ss_add_hc_eq : forall intern id s,
  (forall x, intern x = x) -> wf_stmt_set s ->
  ss_add_hc intern id s = ss_add id s.
Proof.
  intros intern id s Hi Hwf. unfold ss_add_hc, ss_add, ps_add_hc, ps_add.
  apply wf_ptree_canonical;
    [apply wf_pt_add_hc; assumption | apply wf_pt_add; exact Hwf |].
  intro k. rewrite pt_find_add_hc, pt_find_add by assumption. reflexivity.
Qed.

Lemma ss_add_wf : forall id s, wf_stmt_set s -> wf_stmt_set (ss_add id s).
Proof. intros id s H. apply wf_ps_add. exact H. Qed.

Lemma ss_add_in : forall id s k,
  wf_stmt_set s -> (ss_mem k (ss_add id s) = true <-> k = id \/ ss_mem k s = true).
Proof.
  intros id s k H. unfold ss_mem, ss_add. rewrite ps_mem_add by exact H.
  rewrite orb_true_iff, Z.eqb_eq. tauto.
Qed.

Lemma ss_remove_hc_eq : forall intern id s,
  (forall x, intern x = x) -> wf_stmt_set s ->
  ss_remove_hc intern id s = ss_remove id s.
Proof.
  intros intern id s Hi Hwf. unfold ss_remove_hc, ss_remove, ps_remove_hc, ps_remove.
  apply wf_ptree_canonical;
    [apply wf_pt_remove_hc; assumption | apply wf_pt_remove; exact Hwf |].
  intro k. rewrite pt_find_remove_hc, pt_find_remove by assumption. reflexivity.
Qed.

Lemma ss_remove_wf : forall id s, wf_stmt_set s -> wf_stmt_set (ss_remove id s).
Proof. intros id s H. apply wf_ps_remove. exact H. Qed.

Lemma ss_remove_in : forall id s k,
  wf_stmt_set s -> (ss_mem k (ss_remove id s) = true <-> k <> id /\ ss_mem k s = true).
Proof.
  intros id s k H. unfold ss_mem, ss_remove. rewrite ps_mem_remove by exact H.
  rewrite andb_true_iff, negb_true_iff, Z.eqb_neq. tauto.
Qed.

Lemma ss_union_hc_eq : forall intern feq s1 s2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  ss_union_hc intern feq s1 s2 = ss_union s1 s2.
Proof.
  intros intern feq s1 s2 Hi Hfeq H1 H2. unfold ss_union_hc, ss_union, ps_union, ps_union_hc.
  destruct (pt_join_hc_spec intern feq (fun _ _ => true) (fun _ _ _ => tt)
              Hi Hfeq (fun u1 u2 _ => match u1, u2 with tt, tt => eq_refl end)
              (fun _ u => match u with tt => eq_refl end) s1 s2 H1 H2) as [Hwa Hfa].
  destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => true) (fun _ _ _ => tt)
              (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
              (fun u1 u2 _ => match u1, u2 with tt, tt => eq_refl end)
              (fun _ u => match u with tt => eq_refl end) s1 s2 H1 H2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Lemma ss_union_wf : forall s1 s2,
  wf_stmt_set s1 -> wf_stmt_set s2 -> wf_stmt_set (ss_union s1 s2).
Proof.
  intros s1 s2 H1 H2. apply wf_ps_union; [intros ? ? H; discriminate | exact H1 | exact H2].
Qed.

Lemma ss_union_in : forall s1 s2 k,
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  (ss_mem k (ss_union s1 s2) = true <-> ss_mem k s1 = true \/ ss_mem k s2 = true).
Proof.
  intros s1 s2 k H1 H2. unfold ss_mem, ss_union.
  rewrite ps_mem_union by (assumption || (intros ? ? H; discriminate)).
  apply orb_true_iff.
Qed.

Lemma ss_inter_hc_eq : forall intern feq s1 s2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  ss_inter_hc intern feq s1 s2 = ss_inter s1 s2.
Proof.
  intros intern feq s1 s2 Hi Hfeq H1 H2. unfold ss_inter_hc, ss_inter, ps_inter, ps_inter_hc.
  destruct (pt_inter_hc_spec intern feq (fun _ _ => true) (fun _ _ _ => Some tt)
              Hi Hfeq (fun u1 u2 _ => match u1, u2 with tt, tt => eq_refl end)
              (fun _ u => match u with tt => eq_refl end) s1 s2 H1 H2) as [Hwa Hfa].
  destruct (pt_inter_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => true) (fun _ _ _ => Some tt)
              (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
              (fun u1 u2 _ => match u1, u2 with tt, tt => eq_refl end)
              (fun _ u => match u with tt => eq_refl end) s1 s2 H1 H2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Lemma ss_inter_wf : forall s1 s2,
  wf_stmt_set s1 -> wf_stmt_set s2 -> wf_stmt_set (ss_inter s1 s2).
Proof.
  intros s1 s2 H1 H2. apply wf_ps_inter; [intros ? ? H; discriminate | exact H1 | exact H2].
Qed.

Lemma ss_inter_in : forall s1 s2 k,
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  (ss_mem k (ss_inter s1 s2) = true <-> ss_mem k s1 = true /\ ss_mem k s2 = true).
Proof.
  intros s1 s2 k H1 H2. unfold ss_mem, ss_inter.
  rewrite ps_mem_inter by (assumption || (intros ? ? H; discriminate)).
  apply andb_true_iff.
Qed.

Lemma ss_filter_hc_eq : forall intern f s,
  (forall x, intern x = x) -> wf_stmt_set s ->
  ss_filter_hc intern f s = ss_filter f s.
Proof.
  intros intern f s Hi Hwf. unfold ss_filter_hc, ss_filter, ps_filter, ps_filter_hc.
  apply wf_ptree_canonical;
    [apply wf_pt_filter_hc; assumption | apply wf_pt_filter_hc; [intro; reflexivity | exact Hwf] |].
  intro k. rewrite !pt_find_filter_hc by ((intro; reflexivity) || assumption). reflexivity.
Qed.

Lemma ss_filter_wf : forall f s, wf_stmt_set s -> wf_stmt_set (ss_filter f s).
Proof. intros f s H. apply wf_ps_filter. exact H. Qed.

Lemma ss_filter_in : forall f s k,
  wf_stmt_set s -> (ss_mem k (ss_filter f s) = true <-> f k = true /\ ss_mem k s = true).
Proof.
  intros f s k H. unfold ss_mem, ss_filter. rewrite ps_mem_filter by exact H.
  rewrite andb_true_iff. tauto.
Qed.

Lemma ss_included_hc_eq : forall feq s1 s2,
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  ss_included_hc feq s1 s2 = ss_included s1 s2.
Proof.
  intros feq s1 s2 Hfeq H1 H2. unfold ss_included_hc, ss_included.
  apply eq_true_iff_eq.
  rewrite ps_subset_iff by assumption.
  rewrite ps_subset_iff by (assumption || (intros ? ? H; discriminate)).
  reflexivity.
Qed.

Lemma ss_included_spec : forall s1 s2,
  wf_stmt_set s1 -> wf_stmt_set s2 ->
  (ss_included s1 s2 = true <-> (forall x, ss_mem x s1 = true -> ss_mem x s2 = true)).
Proof.
  intros s1 s2 H1 H2. unfold ss_included, ss_mem.
  apply ps_subset_iff; [intros ? ? H; discriminate | exact H1 | exact H2].
Qed.

Lemma ss_included_refl : forall s, wf_stmt_set s -> ss_included s s = true.
Proof. intros s H. apply ss_included_spec; [exact H | exact H | auto]. Qed.

Lemma ss_is_empty_spec : forall s, ss_is_empty s = true <-> s = ss_empty.
Proof.
  intros [| k v | p b l r]; simpl; split; intros H; try reflexivity; discriminate.
Qed.

Lemma ss_nonempty_inhabited : forall s,
  wf_stmt_set s -> (ss_is_empty s = false <-> exists x, ss_mem x s = true).
Proof.
  intros s Hwf. split.
  - intro Hne. destruct (pt_to_list s) as [| [k []] r] eqn:El.
    + exfalso. assert (Hemp : s = Empty).
      { apply wf_ptree_canonical; [exact Hwf | exact wf_pt_empty |].
        intro k0. destruct (pt_find k0 s) as [v0 |] eqn:Ek0; [| reflexivity].
        pose proof (proj2 (pt_to_list_In_iff s Hwf k0 v0) Ek0) as Hin.
        rewrite El in Hin. contradiction. }
      subst s. discriminate.
    + exists k. unfold ss_mem. rewrite ps_mem_find_iff.
      apply (pt_to_list_In_iff s Hwf). rewrite El. left. reflexivity.
  - intros [x Hx]. destruct s; [| reflexivity | reflexivity].
    unfold ss_mem, ps_mem, pt_mem in Hx; discriminate.
Qed.

(** Single-taint abstract state, mirroring Frama-C [Taint_domain.taint_state].
    - [ts_data]: Patricia-backed zone of bits tainted by direct data flow;
    - [ts_control]: Patricia-backed zone of bits tainted by indirect/control flow;
    - [ts_assumes]: Patricia set of active tainted assume statements in the
      current function;
    - [ts_tainted_call]: whether the current call executes under a tainted
      control condition from a caller (or top control scope). *)
Record single_taint_state : Type := mk_single_taint {
  ts_data : tzone;
  ts_control : tzone;
  ts_assumes : stmt_set;
  ts_tainted_call : bool
}.

Definition wf_single (st : single_taint_state) : Prop :=
  wf_tzone (ts_data st) /\
  wf_tzone (ts_control st) /\
  wf_stmt_set (ts_assumes st).

Definition ts_is_in_tainted_scope (st : single_taint_state) : bool :=
  ts_tainted_call st || negb (ss_is_empty (ts_assumes st)).

(** Bit-level taint classification of a single-taint state:
    [Direct] if in [ts_data], else [Indirect] if in [ts_control], else [Untainted]. *)
Definition ts_bit_taint (st : single_taint_state) (b : base_id) (p : Z) : taint_kind :=
  if tzone_memb (ts_data st) b p then Direct
  else if tzone_memb (ts_control st) b p then Indirect
  else Untainted.

(** Multi-taint abstract state, mirroring Frama-C [LatticeMultiTaint.t]:
    either [MTTop] or a canonical [HptmapVerified] Patricia map from
    non-negative namespace IDs to [single_taint_state]. Unbound namespaces
    default to the empty state. *)
Inductive multi_taint_state : Type :=
| MTTop
| MTMap (m : ptree single_taint_state).

Definition wf_multi (st : multi_taint_state) : Prop :=
  match st with
  | MTTop => True
  | MTMap m =>
      wf_ptree m /\
      forall ns ts, pt_find ns m = Some ts -> 0 <= ns /\ wf_single ts
  end.

Inductive or_top (A : Type) : Type :=
| OTTop
| OTValue (v : A).

Arguments OTTop {A}.
Arguments OTValue {A} _.

Record taint_names_by_kind : Type := mk_taint_names_by_kind {
  direct_taint_names : list taint_ns;
  indirect_taint_names : list taint_ns
}.

(** Parametric pure hash-consing and O(1) subtree-sharing hooks supplied by
    an OCaml adapter (with [taint_hc_default] as the pure identity default). *)
Record taint_hc_hooks : Type := mk_taint_hc_hooks {
  thc_intern_tz : ptree int_intervals -> ptree int_intervals;
  thc_fast_eq_tz : ptree int_intervals -> ptree int_intervals -> bool;
  thc_val_eq_itv : int_intervals -> int_intervals -> bool;
  thc_intern_ss : stmt_set -> stmt_set;
  thc_fast_eq_ss : stmt_set -> stmt_set -> bool;
  thc_intern_mt : ptree single_taint_state -> ptree single_taint_state;
  thc_fast_eq_mt : ptree single_taint_state -> ptree single_taint_state -> bool;
  thc_val_eq_ts : single_taint_state -> single_taint_state -> bool
}.

Definition wf_taint_hc_hooks (h : taint_hc_hooks) : Prop :=
  (forall t, thc_intern_tz h t = t) /\
  (forall a b, thc_fast_eq_tz h a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall v1 v2, thc_val_eq_itv h v1 v2 = true -> v1 = v2) /\
  (forall t, thc_intern_ss h t = t) /\
  (forall a b, thc_fast_eq_ss h a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall t, thc_intern_mt h t = t) /\
  (forall a b, thc_fast_eq_mt h a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall v1 v2, thc_val_eq_ts h v1 v2 = true -> v1 = v2).

Definition taint_hc_default : taint_hc_hooks :=
  mk_taint_hc_hooks
    (fun t => t) (fun _ _ => false) (fun _ _ => false)
    (fun t => t) (fun _ _ => false)
    (fun t => t) (fun _ _ => false) (fun _ _ => false).

Lemma taint_hc_default_wf : wf_taint_hc_hooks taint_hc_default.
Proof. repeat split; simpl; intros; try reflexivity; discriminate. Qed.

(** ========================================================================= *)
(** Section 4: Relational two-execution non-interference concretization       *)
(** ========================================================================= *)

Definition gamma_single_rel {Val : Type} (env : model_env)
  (st : single_taint_state) (m1 m2 : base_id -> Z -> Val) (ctrl_diff : bool) : Prop :=
  (forall b p, 0 <= b -> in_range env b p ->
     ~ gamma_tzone (ts_data st) b p ->
     ~ gamma_tzone (ts_control st) b p ->
     m1 b p = m2 b p) /\
  (ctrl_diff = true -> ts_is_in_tainted_scope st = true).

Definition prov_consistent {Val : Type} (env : model_env)
  (m1 m2 : base_id -> Z -> Val) (prov : base_id -> Z -> taint_kind) : Prop :=
  forall b p, 0 <= b -> in_range env b p ->
    prov b p = Untainted -> m1 b p = m2 b p.

Definition gamma_single_prov {Val : Type} (env : model_env)
  (st : single_taint_state) (m1 m2 : base_id -> Z -> Val)
  (prov : base_id -> Z -> taint_kind) (ctrl_diff : bool) : Prop :=
  prov_consistent env m1 m2 prov /\
  (forall b p, 0 <= b -> in_range env b p ->
     (prov b p = Direct -> gamma_tzone (ts_data st) b p) /\
     (prov b p = Indirect -> gamma_tzone (ts_data st) b p \/ gamma_tzone (ts_control st) b p)) /\
  (ctrl_diff = true -> ts_is_in_tainted_scope st = true).

Theorem gamma_single_prov_implies_rel : forall Val env st (m1 m2 : base_id -> Z -> Val) prov cd,
  gamma_single_prov env st m1 m2 prov cd ->
  gamma_single_rel env st m1 m2 cd.
Proof.
  intros Val env st m1 m2 prov cd (Hcons & Hprov & Hcd). split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (Hprov b p Hb Hr) as [Hd Hi].
  destruct (prov b p) eqn:Ep.
  - apply Hcons; assumption.
  - exfalso. destruct (Hi eq_refl); contradiction.
  - exfalso. apply Hnd. apply Hd. reflexivity.
Qed.

Theorem gamma_single_rel_untainted_agree : forall Val env st (m1 m2 : base_id -> Z -> Val) cd b p,
  gamma_single_rel env st m1 m2 cd ->
  0 <= b -> in_range env b p ->
  ts_bit_taint st b p = Untainted ->
  m1 b p = m2 b p.
Proof.
  intros Val env st m1 m2 cd b p [Hmem _] Hb Hr Hunt.
  unfold ts_bit_taint in Hunt.
  destruct (tzone_memb (ts_data st) b p) eqn:Ed; [discriminate |].
  destruct (tzone_memb (ts_control st) b p) eqn:Ec; [discriminate |].
  apply Hmem; try assumption; intros Hz;
    apply tzone_memb_spec in Hz; congruence.
Qed.

Theorem gamma_single_prov_taint_le : forall Val env st (m1 m2 : base_id -> Z -> Val) prov cd b p,
  gamma_single_prov env st m1 m2 prov cd ->
  0 <= b -> in_range env b p ->
  taint_le (prov b p) (ts_bit_taint st b p).
Proof.
  intros Val env st m1 m2 prov cd b p (_ & Hprov & _) Hb Hr.
  destruct (Hprov b p Hb Hr) as [Hd Hi].
  unfold ts_bit_taint, taint_le, taint_rank.
  destruct (prov b p) eqn:Ep.
  - destruct (tzone_memb (ts_data st) b p), (tzone_memb (ts_control st) b p); simpl; lia.
  - destruct (Hi eq_refl) as [Hz | Hz]; apply tzone_memb_spec in Hz; rewrite Hz.
    + simpl. lia.
    + destruct (tzone_memb (ts_data st) b p); simpl; lia.
  - pose proof (Hd eq_refl) as Hz. apply tzone_memb_spec in Hz. rewrite Hz. simpl. lia.
Qed.

(** Default empty single-taint state for unbound namespaces. *)
Definition ts_empty : single_taint_state :=
  mk_single_taint tz_bottom tz_bottom ss_empty false.

(** Lookup of a namespace in a multi-taint Patricia map (unbound -> [ts_empty]). *)
Definition mt_find_or_empty (ns : taint_ns) (m : ptree single_taint_state)
  : single_taint_state :=
  match pt_find ns m with
  | Some st => st
  | None => ts_empty
  end.

Definition gamma_multi_rel {Val : Type} (env : model_env) (ns : taint_ns)
  (st : multi_taint_state) (m1 m2 : base_id -> Z -> Val) (ctrl_diff : bool) : Prop :=
  match st with
  | MTTop => True
  | MTMap m => gamma_single_rel env (mt_find_or_empty ns m) m1 m2 ctrl_diff
  end.

Definition gamma_multi_prov {Val : Type} (env : model_env) (ns : taint_ns)
  (st : multi_taint_state) (m1 m2 : base_id -> Z -> Val)
  (prov : base_id -> Z -> taint_kind) (ctrl_diff : bool) : Prop :=
  match st with
  | MTTop => True
  | MTMap m => gamma_single_prov env (mt_find_or_empty ns m) m1 m2 prov ctrl_diff
  end.

Theorem gamma_multi_prov_implies_rel : forall Val env ns st (m1 m2 : base_id -> Z -> Val) prov cd,
  gamma_multi_prov env ns st m1 m2 prov cd ->
  gamma_multi_rel env ns st m1 m2 cd.
Proof.
  intros Val env ns [| m] m1 m2 prov cd H; [exact I |].
  eapply gamma_single_prov_implies_rel. exact H.
Qed.

(** Bridge between [single_taint_state] and bit-granular [taint_lmb]:
    starting from [tlmb_empty], mark [ts_control] with [Indirect] and then
    [ts_data] with [Direct] (weakly, so [Direct] dominates [Indirect]). *)
Definition ts_to_lmb (env : model_env) (st : single_taint_state) : taint_lmb :=
  tlmb_add_binding env false
    (tlmb_add_binding env false tlmb_empty (ts_control st) Indirect)
    (ts_data st) Direct.

Theorem ts_to_lmb_wf : forall env st,
  wf_single st -> wf_taint_lmb env (ts_to_lmb env st).
Proof.
  intros env st (Hd & Hc & _). unfold ts_to_lmb.
  apply tlmb_add_binding_wf; [| exact Hd].
  apply tlmb_add_binding_wf; [apply tlmb_empty_wf | exact Hc].
Qed.

Theorem ts_to_lmb_sound : forall Val env st (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single st ->
  gamma_single_prov env st m1 m2 prov cd ->
  gamma_taint_lmb env (ts_to_lmb env st) prov.
Proof.
  intros Val env st m1 m2 prov cd (Hd & Hc & _) (_ & Hprov & _).
  unfold ts_to_lmb.
  set (f_ctrl := fun b p => if tzone_memb (ts_control st) b p then Indirect else Untainted).
  assert (Hstep1 : gamma_taint_lmb env
                     (tlmb_add_binding env false tlmb_empty (ts_control st) Indirect) f_ctrl).
  { eapply tlmb_add_binding_weak_sound with (f := fun _ _ => Untainted).
    - apply tlmb_empty_wf.
    - exact Hc.
    - apply gamma_lmb_empty. intros b p Hb Hr. unfold taint_le, taint_rank; simpl; lia.
    - intros b p Hb Hr. unfold f_ctrl.
      destruct (tzone_memb (ts_control st) b p) eqn:Ec.
      + right. split; [apply tzone_memb_spec; exact Ec | unfold taint_le, taint_rank; simpl; lia].
      + left. unfold taint_le, taint_rank; simpl; lia. }
  eapply tlmb_add_binding_weak_sound with (f := f_ctrl).
  - apply tlmb_add_binding_wf; [apply tlmb_empty_wf | exact Hc].
  - exact Hd.
  - exact Hstep1.
  - intros b p Hb Hr. destruct (Hprov b p Hb Hr) as [Hdir Hind].
    destruct (prov b p) eqn:Ep.
    + left. unfold taint_le, taint_rank, f_ctrl.
      destruct (tzone_memb (ts_control st) b p); simpl; lia.
    + destruct (Hind eq_refl) as [Hzd | Hzc].
      * right. split; [exact Hzd | unfold taint_le, taint_rank; simpl; lia].
      * left. unfold f_ctrl. apply tzone_memb_spec in Hzc. rewrite Hzc.
        unfold taint_le, taint_rank; simpl; lia.
    + right. split; [apply Hdir; reflexivity | unfold taint_le, taint_rank; simpl; lia].
Qed.
