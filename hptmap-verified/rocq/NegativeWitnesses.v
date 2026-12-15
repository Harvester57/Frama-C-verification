From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice.
Import ListNotations.
Open Scope Z_scope.

(** * Negative Witnesses for Confirmed Live Upstream Frama-C 35.0~~dev Hptmap Defects

    All four defects below were reproduced live offline against Frama-C
    35.0~~dev (commit [438c6df4c2]) in [framac-dropin-src:local] and tracked
    as GitHub issues #416-#419 on [Harvester57/Frama-C-verification]:
    - HPT-01 (#416): [Hptmap.replace] breaks Patricia-tree canonicality by
      omitting [Empty]-child collapse when [f (Some v) = None].
    - HPT-02 (#417): [Hptmap.replace_key] hardcodes [~symmetric:true
      ~idempotent:true], silently skipping [decide] on equal values and
      flipping argument order for non-symmetric combiners.
    - HPT-03 (#418): [Hptmap.initial_values] crashes with [Assert_failure]
      on any binding list of length >= 2.
    - HPT-04 (#419): [Hptmap.pretty_prefix] passes leaf prefix mask [-1] into
      [match_prefix], computing [(id land 2) = p] and dropping valid leaves. *)

(** * HPT-01: [Hptmap.replace] Missing Empty-Child Collapse (#416) *)

Fixpoint pt_replace_buggy_aux {V : Type} (f : option V -> option V)
    (k u : Z) (t : ptree V) : ptree V :=
  match t with
  | Empty =>
      match f None with
      | None => Empty
      | Some v => Leaf k v
      end
  | Leaf k' v' =>
      if Z.eqb k k' then
        match f (Some v') with
        | None => Empty
        | Some v => Leaf k v
        end
      else
        match f None with
        | None => t
        | Some v => join_ne_hc (fun x => x) u (Leaf k v) (encode_key k') t
        end
  | Branch p b l r =>
      if match_prefix u p b then
        if Z.testbit u b
        then Branch p b l (pt_replace_buggy_aux f k u r)
        else Branch p b (pt_replace_buggy_aux f k u l) r
      else
        match f None with
        | None => t
        | Some v => join_ne_hc (fun x => x) u (Leaf k v) p t
        end
  end.

Definition pt_replace_buggy {V : Type} (f : option V -> option V)
    (k : Z) (t : ptree V) : ptree V :=
  pt_replace_buggy_aux f k (encode_key k) t.

(** Structural tree equality used to model upstream physical identity [==]
    on hash-consed trees in [decide_fast_intersection] and [equal]. *)
Fixpoint ptree_struct_eqb (t1 t2 : ptree Z) : bool :=
  match t1, t2 with
  | Empty, Empty => true
  | Leaf k1 v1, Leaf k2 v2 => Z.eqb k1 k2 && Z.eqb v1 v2
  | Branch p1 b1 l1 r1, Branch p2 b2 l2 r2 =>
      Z.eqb p1 p2 && Z.eqb b1 b2 && ptree_struct_eqb l1 l2 && ptree_struct_eqb r1 r2
  | _, _ => false
  end.

Definition hpt01_m0 : ptree Z := pt_add 0 10 (pt_singleton 1 20).
Definition hpt01_m1_buggy : ptree Z := pt_replace_buggy (fun _ => None) 0 hpt01_m0.
Definition hpt01_m2_buggy : ptree Z := pt_replace_buggy (fun _ => None) 1 hpt01_m1_buggy.
Definition hpt01_m1_fixed : ptree Z := pt_replace (fun _ => None) 0 hpt01_m0.
Definition hpt01_m2_fixed : ptree Z := pt_replace (fun _ => None) 1 hpt01_m1_fixed.

Theorem refute_buggy_hptmap_replace :
  ~ wf_ptree hpt01_m1_buggy /\
  ~ wf_ptree hpt01_m2_buggy /\
  pt_cardinal hpt01_m1_buggy = 1%nat /\
  pt_is_singleton hpt01_m1_buggy = None /\
  pt_min_binding hpt01_m1_buggy = None /\
  ptree_struct_eqb hpt01_m1_buggy (pt_singleton 1 20) = false /\
  pt_cardinal hpt01_m2_buggy = 0%nat /\
  pt_is_empty hpt01_m2_buggy = false /\
  ptree_struct_eqb hpt01_m2_buggy pt_empty = false /\
  pt_intersects ptree_struct_eqb hpt01_m2_buggy hpt01_m2_buggy = true.
Proof.
  repeat split; try reflexivity.
  - intro Hwf. inversion Hwf as [| ? Hne]; subst.
    inversion Hne as [| ? ? ? ? ? ? ? Hwfl ? ? ? ? ? ? ?]; subst.
    exact (wf_ne_not_empty Hwfl).
  - intro Hwf. inversion Hwf as [| ? Hne]; subst.
    inversion Hne as [| ? ? ? ? ? ? ? Hwfl ? ? ? ? ? ? ?]; subst.
    exact (wf_ne_not_empty Hwfl).
Qed.

Theorem fixed_hptmap_replace_satisfies_spec :
  wf_ptree hpt01_m1_fixed /\
  hpt01_m1_fixed = pt_singleton 1 20 /\
  pt_is_singleton hpt01_m1_fixed = Some (1, 20) /\
  pt_min_binding hpt01_m1_fixed = Some (1, 20) /\
  wf_ptree hpt01_m2_fixed /\
  hpt01_m2_fixed = pt_empty /\
  pt_is_empty hpt01_m2_fixed = true /\
  pt_intersects ptree_struct_eqb hpt01_m2_fixed hpt01_m2_fixed = false.
Proof.
  repeat split; try reflexivity.
  - apply wf_pt_replace, wf_pt_add, wf_pt_singleton.
  - apply wf_pt_replace, wf_pt_replace, wf_pt_add, wf_pt_singleton.
Qed.

Theorem companion_hptmap_replace_values :
  pt_find 0 hpt01_m1_fixed = None /\
  pt_find 1 hpt01_m1_fixed = Some 20 /\
  pt_find 0 hpt01_m2_fixed = None /\
  pt_find 1 hpt01_m2_fixed = None.
Proof.
  repeat split; reflexivity.
Qed.

(** * HPT-02: [Hptmap.replace_key] Hardcoded Symmetric/Idempotent Join (#417) *)

(** Upstream [replace_key] translates each binding to a singleton and joins
    accumulators with [~symmetric:true ~idempotent:true]:
    - [idempotent:true] short-circuits [s == t -> s], silently skipping
      [decide] when two colliding keys carry identical values.
    - [symmetric:true] normalizes argument order by tree comparison, flipping
      [(v1, v2)] for non-symmetric combiners such as subtraction. *)
Definition pt_join_buggy_sym_idem (decide : Z -> Z -> Z -> Z)
    (t1 t2 : ptree Z) : ptree Z :=
  let '(a, b) :=
    match pt_compare ptree_struct_eqb Z.compare t1 t2 with
    | Gt => (t2, t1)
    | _ => (t1, t2)
    end in
  pt_join ptree_struct_eqb Z.eqb decide a b.

Definition pt_replace_key_buggy (decide : Z -> Z -> Z -> Z)
    (shape : ptree Z) (t : ptree Z) : ptree Z :=
  pt_fold
    (fun k v acc =>
       let k' := match pt_find k shape with Some nk => nk | None => k end in
       pt_join_buggy_sym_idem decide acc (pt_singleton k' v))
    t Empty.

Definition hpt02_t_idem : ptree Z := pt_add 0 10 (pt_singleton 2 10).
Definition hpt02_shape : ptree Z := pt_singleton 0 2.
Definition hpt02_t_nonsym : ptree Z := pt_add 0 100 (pt_singleton 2 30).

Theorem refute_buggy_hptmap_replace_key :
  pt_find 2 (pt_replace_key_buggy (fun _ v1 v2 => v1 + v2) hpt02_shape hpt02_t_idem) = Some 10 /\
  pt_find 2 (pt_replace_key_buggy (fun _ v1 v2 => v1 - v2) hpt02_shape hpt02_t_nonsym) = Some (-70).
Proof.
  split; reflexivity.
Qed.

Theorem fixed_hptmap_replace_key_satisfies_spec :
  wf_ptree (pt_replace_key (fun _ v1 v2 => v1 + v2) hpt02_shape hpt02_t_idem) /\
  pt_find 2 (pt_replace_key (fun _ v1 v2 => v1 + v2) hpt02_shape hpt02_t_idem) = Some 20 /\
  wf_ptree (pt_replace_key (fun _ v1 v2 => v1 - v2) hpt02_shape hpt02_t_nonsym) /\
  pt_find 2 (pt_replace_key (fun _ v1 v2 => v1 - v2) hpt02_shape hpt02_t_nonsym) = Some 70.
Proof.
  repeat split; try reflexivity; apply wf_pt_replace_key.
Qed.

Theorem companion_hptmap_replace_key_values :
  pt_cardinal (pt_replace_key (fun _ v1 v2 => v1 + v2) hpt02_shape hpt02_t_idem) = 1%nat /\
  pt_cardinal (pt_replace_key (fun _ v1 v2 => v1 - v2) hpt02_shape hpt02_t_nonsym) = 1%nat.
Proof.
  split; reflexivity.
Qed.

(** * HPT-03: [Hptmap.initial_values] Crash on Lists of Length >= 2 (#418) *)

(** Upstream [src/lib/utils/hptmap.ml:648-666] rejects any binding list with
    at least 2 entries via [assert false] at line 665. We model the crash
    cleanly as [None : option (ptree V)]. *)
Definition pt_initial_values_buggy {V : Type} (l : list (Z * V)) : option (ptree V) :=
  match l with
  | [] => Some Empty
  | [(k, v)] => Some (Leaf k v)
  | _ :: _ :: _ => None
  end.

Definition hpt03_list : list (Z * Z) := [(0, 10); (1, 20)].

Theorem refute_buggy_hptmap_initial_values :
  pt_initial_values_buggy hpt03_list = None.
Proof.
  reflexivity.
Qed.

Theorem fixed_hptmap_of_list_satisfies_spec :
  wf_ptree (pt_of_list hpt03_list) /\
  pt_find 0 (pt_of_list hpt03_list) = Some 10 /\
  pt_find 1 (pt_of_list hpt03_list) = Some 20 /\
  pt_cardinal (pt_of_list hpt03_list) = 2%nat.
Proof.
  repeat split; try reflexivity.
  apply wf_pt_of_list.
Qed.

Theorem companion_hptmap_initial_values_values :
  pt_to_list (pt_of_list hpt03_list) = [(0, 10); (1, 20)].
Proof.
  reflexivity.
Qed.

(** * HPT-04: [Hptmap.pretty_prefix] Leaf-Prefix Mask [-1] Mismatch (#419) *)

(** Upstream [comp_prefixes] encodes a shared single-leaf prefix as [(id, -1)].
    [pretty_prefix] checks [match_prefix id p (-1)], where masking with
    [lnot (2 * (-1) - 1) = lnot (-3) = 2] evaluates [(id land 2) = p],
    which is false for [id = 1, p = 1] (since [1 land 2 = 0 <> 1]). *)
Definition pt_pretty_prefix_match_buggy (key_id pref_p pref_m : Z) : bool :=
  Z.eqb (Z.land key_id (Z.lnot (2 * pref_m - 1))) pref_p.

Inductive pt_prefix : Type :=
| Prefix_Empty : pt_prefix
| Prefix_Leaf : Z -> pt_prefix
| Prefix_Branch : Z -> Z -> pt_prefix.

Definition pt_comp_prefixes {V : Type} (t1 t2 : ptree V) : pt_prefix :=
  match t1, t2 with
  | Empty, _ | _, Empty => Prefix_Empty
  | Leaf k1 _, Leaf k2 _ =>
      if Z.eqb k1 k2 then Prefix_Leaf k1 else Prefix_Empty
  | Leaf k1 _, Branch p2 b2 _ _ =>
      if match_prefix (encode_key k1) p2 b2 then Prefix_Leaf k1 else Prefix_Empty
  | Branch p1 b1 _ _, Leaf k2 _ =>
      if match_prefix (encode_key k2) p1 b1 then Prefix_Leaf k2 else Prefix_Empty
  | Branch p1 b1 _ _, Branch p2 b2 _ _ =>
      if Z.eqb b1 b2 && Z.eqb p1 p2 then Prefix_Branch p1 b1
      else if (b2 <? b1) && match_prefix p2 p1 b1 then Prefix_Branch p2 b2
      else if (b1 <? b2) && match_prefix p1 p2 b2 then Prefix_Branch p1 b1
      else Prefix_Empty
  end.

Definition pt_prefix_match (k : Z) (pref : pt_prefix) : bool :=
  match pref with
  | Prefix_Empty => false
  | Prefix_Leaf k0 => Z.eqb k k0
  | Prefix_Branch p b => match_prefix (encode_key k) p b
  end.

Theorem refute_buggy_hptmap_pretty_prefix :
  pt_pretty_prefix_match_buggy 1 1 (-1) = false.
Proof.
  reflexivity.
Qed.

Theorem fixed_hptmap_prefix_match_satisfies_spec :
  pt_comp_prefixes (pt_singleton 1 10) (pt_singleton 1 20) = Prefix_Leaf 1 /\
  pt_prefix_match 1 (pt_comp_prefixes (pt_singleton 1 10) (pt_singleton 1 20)) = true /\
  pt_prefix_match 2 (pt_comp_prefixes (pt_singleton 1 10) (pt_singleton 1 20)) = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem companion_hptmap_pretty_prefix_values :
  forall {V : Type} (k : Z) (v1 v2 : V),
    pt_prefix_match k (pt_comp_prefixes (pt_singleton k v1) (pt_singleton k v2)) = true.
Proof.
  intros V k v1 v2. unfold pt_comp_prefixes, pt_singleton.
  rewrite Z.eqb_refl. simpl. apply Z.eqb_refl.
Qed.

Definition pt_root_prefix {V : Type} (t : ptree V) : pt_prefix :=
  match t with
  | Empty => Prefix_Empty
  | Leaf k _ => Prefix_Leaf k
  | Branch p b _ _ => Prefix_Branch p b
  end.

Theorem pt_comp_prefixes_match_iff : forall {V : Type} (t1 t2 : ptree V) k,
  wf_ptree t1 -> wf_ptree t2 ->
  pt_prefix_match k (pt_comp_prefixes t1 t2) =
  (pt_prefix_match k (pt_root_prefix t1) && pt_prefix_match k (pt_root_prefix t2)).
Proof.
  intros V t1 t2 k H1 H2.
  destruct H1 as [| t1 H1]; [reflexivity |].
  destruct H2 as [| t2 H2]; [destruct t1; simpl; try rewrite andb_false_r; reflexivity |].
  destruct H1 as [k1 v1 | p1 b1 l1 r1 Hb1 Hp1 Hmp1 _ _ _ _ _ _ _ _];
  destruct H2 as [k2 v2 | p2 b2 l2 r2 Hb2 Hp2 Hmp2 _ _ _ _ _ _ _ _]; simpl.
  - destruct (Z.eqb_spec k1 k2) as [-> | Hneq]; simpl.
    + rewrite andb_diag. reflexivity.
    + destruct (Z.eqb_spec k k1) as [-> | _]; [| reflexivity].
      destruct (Z.eqb_spec k1 k2); [contradiction | reflexivity].
  - destruct (match_prefix (encode_key k1) p2 b2) eqn:Hm1; simpl.
    + destruct (Z.eqb_spec k k1) as [-> | _]; [rewrite Hm1; reflexivity | reflexivity].
    + destruct (Z.eqb_spec k k1) as [-> | _]; [rewrite Hm1; reflexivity | reflexivity].
  - destruct (match_prefix (encode_key k2) p1 b1) eqn:Hm2; simpl.
    + destruct (Z.eqb_spec k k2) as [-> | _]; [rewrite Hm2; reflexivity | rewrite andb_false_r; reflexivity].
    + destruct (Z.eqb_spec k k2) as [-> | _]; [rewrite Hm2; reflexivity | rewrite andb_false_r; reflexivity].
  - destruct (Z.eqb_spec b1 b2) as [-> | Hbneq]; simpl.
    + destruct (Z.eqb_spec p1 p2) as [-> | Hpneq]; simpl.
      * rewrite andb_diag. reflexivity.
      * rewrite Z.ltb_irrefl; simpl.
        destruct (match_prefix (encode_key k) p1 b2) eqn:Hm1; [| reflexivity].
        destruct (match_prefix (encode_key k) p2 b2) eqn:Hm2; [| reflexivity].
        rewrite match_prefix_iff in Hm1, Hm2. congruence.
    + destruct (Z.ltb_spec b2 b1) as [Hlt21 | Hge12]; simpl.
      * destruct (match_prefix p2 p1 b1) eqn:Hp21; simpl.
        -- destruct (match_prefix (encode_key k) p2 b2) eqn:Hmk2.
           ++ rewrite (match_prefix_trans_higher (encode_key k) p2 p1 b2 b1 Hb2 Hlt21 Hmk2 Hp21).
              reflexivity.
           ++ rewrite andb_false_r. reflexivity.
        -- replace (b1 <? b2) with false by (symmetry; apply Z.ltb_ge; lia). simpl.
           destruct (match_prefix (encode_key k) p2 b2) eqn:Hmk2.
           ++ rewrite (match_prefix_not_both (encode_key k) p2 p1 b2 b1 Hb2 Hlt21 Hmk2 Hp21).
              reflexivity.
           ++ rewrite andb_false_r. reflexivity.
      * assert (Hlt12 : b1 < b2) by lia.
        replace (b1 <? b2) with true by (symmetry; apply Z.ltb_lt; exact Hlt12). simpl.
        destruct (match_prefix p1 p2 b2) eqn:Hp12; simpl.
        -- destruct (match_prefix (encode_key k) p1 b1) eqn:Hmk1.
           ++ rewrite (match_prefix_trans_higher (encode_key k) p1 p2 b1 b2 Hb1 Hlt12 Hmk1 Hp12).
              reflexivity.
           ++ reflexivity.
        -- destruct (match_prefix (encode_key k) p1 b1) eqn:Hmk1; [| reflexivity].
           rewrite (match_prefix_not_both (encode_key k) p1 p2 b1 b2 Hb1 Hlt12 Hmk1 Hp12).
           reflexivity.
Qed.

Theorem pt_comp_prefixes_self : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  pt_comp_prefixes t t = pt_root_prefix t.
Proof.
  intros V t Hwf.
  destruct Hwf as [| t Hwf]; [reflexivity |].
  destruct Hwf as [k v | p b l r Hb Hp Hmp _ _ _ _ _ _ _ _]; simpl.
  - rewrite Z.eqb_refl. reflexivity.
  - rewrite !Z.eqb_refl. reflexivity.
Qed.
