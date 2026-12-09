From Stdlib Require Import ZArith Lia Bool List.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From OctagonsVerified Require Import OctTypes OctDiamond OctLattice OctTransfer.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Formally verified C-expression rewriting, overflow/downcast/pointer       *)
(** scaling guards (#10), bit-level dependency/modified-zone tracking (#9),   *)
(** and recursive call copy-base reversion (#32) for [Octagons_core].         *)
(**                                                                           *)
(** Every theorem in this module is strictly axiom-free                       *)
(** ([Closed under the global context]).                                      *)
(** ========================================================================= *)

(** ========================================================================= *)
(** 1. Scalar integer scaling via [IvalArith.scale]                           *)
(** ========================================================================= *)

Definition ov_scale_int (k : Z) (v : oct_val) : oct_val :=
  match v with
  | OVInt t => OVInt (IvalArith.scale k t)
  | OVFloat _ => ov_top VKFloat
  end.

Theorem ov_scale_int_wf : forall k v,
  wf_oct_val v -> wf_oct_val (ov_scale_int k v).
Proof.
  intros k [t | f] Hwf.
  - apply IvalArith.scale_wf; exact Hwf.
  - change (wf_oct_val (ov_top VKFloat)). apply ov_top_wf.
Qed.

Theorem ov_scale_int_sound_int : forall k t x,
  IvalSpec.wf t ->
  IvalSpec.gamma t x ->
  exists t', ov_scale_int k (OVInt t) = OVInt t' /\ IvalSpec.gamma t' (k * x).
Proof.
  intros k t x Hwf Hx.
  exists (IvalArith.scale k t). split; [reflexivity |].
  apply IvalArith.scale_sound; assumption.
Qed.

(** ========================================================================= *)
(** 2. Bit-level memory zones ([oct_mzone]) and variable dependency maps      *)
(**    backed by [HptmapVerified] Patricia trees                              *)
(** ========================================================================= *)

Definition omz_bottom : oct_mzone := OMZMap pt_empty.
Definition omz_top : oct_mzone := OMZTop.

Definition bit_list_mem (bit : Z) (rs : list (Z * Z)) : Prop :=
  Exists (fun p => fst p <= bit <= snd p) rs.

Definition bit_ranges_mem (bit : Z) (br : bit_ranges) : Prop :=
  match br with
  | None => Logic.True
  | Some rs => bit_list_mem bit rs
  end.

Definition omz_mem (b : zone_id) (bit : Z) (z : oct_mzone) : Prop :=
  match z with
  | OMZTop => Logic.True
  | OMZMap m =>
    match pt_find b m with
    | None => Logic.False
    | Some br => bit_ranges_mem bit br
    end
  end.

Fixpoint bit_list_insert (lo hi : Z) (rs : list (Z * Z)) : list (Z * Z) :=
  if Z.ltb hi lo then rs
  else
    match rs with
    | [] => [(lo, hi)]
    | (a, b) :: tl =>
      if Z.ltb (hi + 1) a then (lo, hi) :: (a, b) :: tl
      else if Z.ltb (b + 1) lo then (a, b) :: bit_list_insert lo hi tl
      else bit_list_insert (Z.min lo a) (Z.max hi b) tl
    end.

Fixpoint bit_list_join (rs1 rs2 : list (Z * Z)) : list (Z * Z) :=
  match rs1 with
  | [] => rs2
  | (lo, hi) :: tl => bit_list_join tl (bit_list_insert lo hi rs2)
  end.

Definition bit_ranges_join (br1 br2 : bit_ranges) : bit_ranges :=
  match br1, br2 with
  | None, _ => None
  | _, None => None
  | Some rs1, Some rs2 => Some (bit_list_join rs1 rs2)
  end.

Fixpoint bit_list_intersects_one (lo hi : Z) (rs : list (Z * Z)) : bool :=
  match rs with
  | [] => false
  | (a, b) :: tl =>
    if andb (Z.leb lo b) (Z.leb a hi) then true
    else bit_list_intersects_one lo hi tl
  end.

Fixpoint bit_list_intersects (rs1 rs2 : list (Z * Z)) : bool :=
  match rs1 with
  | [] => false
  | (lo, hi) :: tl =>
    if bit_list_intersects_one lo hi rs2 then true
    else bit_list_intersects tl rs2
  end.

Definition bit_ranges_is_empty (br : bit_ranges) : bool :=
  match br with
  | None => false
  | Some [] => true
  | Some (_ :: _) => false
  end.

Definition bit_ranges_intersects (br1 br2 : bit_ranges) : bool :=
  if orb (bit_ranges_is_empty br1) (bit_ranges_is_empty br2) then false
  else
    match br1, br2 with
    | None, _ => true
    | _, None => true
    | Some rs1, Some rs2 => bit_list_intersects rs1 rs2
    end.

Fixpoint bit_list_inter_one (lo hi : Z) (rs : list (Z * Z)) : list (Z * Z) :=
  match rs with
  | [] => []
  | (a, b) :: tl =>
    let x := Z.max lo a in
    let y := Z.min hi b in
    if Z.leb x y then (x, y) :: bit_list_inter_one lo hi tl
    else bit_list_inter_one lo hi tl
  end.

Fixpoint bit_list_inter (rs1 rs2 : list (Z * Z)) : list (Z * Z) :=
  match rs1 with
  | [] => []
  | (lo, hi) :: tl =>
    bit_list_join (bit_list_inter_one lo hi rs2) (bit_list_inter tl rs2)
  end.

Definition bit_ranges_narrow (br1 br2 : bit_ranges) : bit_ranges :=
  match br1, br2 with
  | None, br => br
  | br, None => br
  | Some rs1, Some rs2 => Some (bit_list_inter rs1 rs2)
  end.

Fixpoint bit_range_covered (lo hi : Z) (rs : list (Z * Z)) : bool :=
  match rs with
  | [] => false
  | (a, b) :: tl =>
    if andb (Z.leb a lo) (Z.leb hi b) then true
    else if andb (Z.leb a lo) (Z.leb lo b) then bit_range_covered (b + 1) hi tl
    else bit_range_covered lo hi tl
  end.

Fixpoint bit_list_subset (rs1 rs2 : list (Z * Z)) : bool :=
  match rs1 with
  | [] => true
  | (lo, hi) :: tl =>
    if Z.ltb hi lo then bit_list_subset tl rs2
    else andb (bit_range_covered lo hi rs2) (bit_list_subset tl rs2)
  end.

Definition bit_ranges_subset (br1 br2 : bit_ranges) : bool :=
  match br1, br2 with
  | _, None => true
  | None, Some _ => false
  | Some rs1, Some rs2 => bit_list_subset rs1 rs2
  end.

Definition wf_bit_ranges (br : bit_ranges) : Prop :=
  match br with
  | None => Logic.True
  | Some rs => rs <> [] /\ Forall (fun p => fst p <= snd p) rs
  end.

Definition bit_ranges_normalize (br : bit_ranges) : option bit_ranges :=
  match br with
  | None => Some None
  | Some rs =>
      let rs' := bit_list_join rs [] in
      match rs' with
      | [] => None
      | _ :: _ => Some (Some rs')
      end
  end.

Fixpoint omz_map_of_list_hc (hc : oct_hc_hooks) (l : list (zone_id * bit_ranges)) : omz_map :=
  match l with
  | [] => pt_empty
  | (b, br) :: tl =>
      let acc := omz_map_of_list_hc hc tl in
      match bit_ranges_normalize br with
      | None => acc
      | Some br' =>
          match pt_find b acc with
          | None => pt_add_hc hc.(hc_intern_omz) b br' acc
          | Some br0 => pt_add_hc hc.(hc_intern_omz) b (bit_ranges_join br' br0) acc
          end
      end
  end.

Definition omz_of_list_hc (hc : oct_hc_hooks) (l : list (zone_id * bit_ranges)) : oct_mzone :=
  OMZMap (omz_map_of_list_hc hc l).

Definition omz_of_list (l : list (zone_id * bit_ranges)) : oct_mzone :=
  omz_of_list_hc oct_hc_default l.

Definition omz_map_join_hc (hc : oct_hc_hooks) (m1 m2 : omz_map) : omz_map :=
  pt_widen_hc hc.(hc_intern_omz) hc.(hc_fast_eq_omz) hc.(hc_val_eq_br)
    (fun _ br1 br2 => bit_ranges_join br1 br2) m1 m2.

Definition omz_join_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : oct_mzone :=
  match z1, z2 with
  | OMZTop, _ => OMZTop
  | _, OMZTop => OMZTop
  | OMZMap m1, OMZMap m2 => OMZMap (omz_map_join_hc hc m1 m2)
  end.

Definition omz_join (z1 z2 : oct_mzone) : oct_mzone :=
  omz_join_hc oct_hc_default z1 z2.

Definition omz_map_narrow_hc (hc : oct_hc_hooks) (m1 m2 : omz_map) : omz_map :=
  pt_inter_hc hc.(hc_intern_omz) hc.(hc_fast_eq_omz) hc.(hc_val_eq_br)
    (fun _ br1 br2 =>
       if bit_ranges_eqb br1 br2 then Some br1
       else
         let br := bit_ranges_narrow br1 br2 in
         if bit_ranges_is_empty br then None else Some br)
    m1 m2.

Definition omz_narrow_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : oct_mzone :=
  match z1, z2 with
  | OMZTop, z => z
  | z, OMZTop => z
  | OMZMap m1, OMZMap m2 => OMZMap (omz_map_narrow_hc hc m1 m2)
  end.

Definition omz_narrow (z1 z2 : oct_mzone) : oct_mzone :=
  omz_narrow_hc oct_hc_default z1 z2.

Definition omz_map_is_empty (m : omz_map) : bool :=
  pt_is_empty m.

Definition omz_map_intersects_fast (fast_eq : omz_map -> omz_map -> bool) (m1 m2 : omz_map) : bool :=
  pt_binary_predicate Pred_Existential
    (decide_fast_intersection fast_eq)
    (fun _ br1 br2 => bit_ranges_intersects br1 br2)
    (fun _ => false)
    (fun _ => false)
    m1 m2.

Definition omz_intersects_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : bool :=
  match z1, z2 with
  | OMZTop, OMZTop => true
  | OMZTop, OMZMap m => negb (omz_map_is_empty m)
  | OMZMap m, OMZTop => negb (omz_map_is_empty m)
  | OMZMap m1, OMZMap m2 => omz_map_intersects_fast hc.(hc_fast_eq_omz) m1 m2
  end.

Definition omz_intersects (z1 z2 : oct_mzone) : bool :=
  omz_intersects_hc oct_hc_default z1 z2.

Definition omz_is_included_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : bool :=
  match z1, z2 with
  | _, OMZTop => true
  | OMZTop, OMZMap _ => false
  | OMZMap m1, OMZMap m2 =>
      pt_is_included hc.(hc_fast_eq_omz) hc.(hc_val_eq_br) bit_ranges_subset m1 m2
  end.

Definition omz_is_included (z1 z2 : oct_mzone) : bool :=
  omz_is_included_hc oct_hc_default z1 z2.

Definition omz_bases (z : oct_mzone) : list zone_id :=
  match z with
  | OMZTop => []
  | OMZMap m => map fst (pt_to_list m)
  end.

Definition omz_wf (z : oct_mzone) : Prop :=
  match z with
  | OMZTop => Logic.True
  | OMZMap m => wf_ptree m /\ (forall b br, pt_find b m = Some br -> wf_bit_ranges br)
  end.

Lemma bit_list_insert_mem : forall lo hi rs bit,
  (lo <= bit <= hi \/ bit_list_mem bit rs) ->
  bit_list_mem bit (bit_list_insert lo hi rs).
Proof.
  intros lo hi rs. revert lo hi.
  induction rs as [| [a b] tl IH]; intros lo hi bit H.
  - simpl. destruct (Z.ltb_spec hi lo).
    + destruct H as [H | H]; [lia | exact H].
    + destruct H as [H | H].
      * constructor; simpl; exact H.
      * inversion H.
  - simpl. destruct (Z.ltb_spec hi lo).
    + destruct H as [H | H]; [lia | exact H].
    + destruct (Z.ltb_spec (hi + 1) a).
      * destruct H as [H | H]; [constructor; simpl; exact H | constructor 2; exact H].
      * destruct (Z.ltb_spec (b + 1) lo).
        -- destruct H as [H | H].
           ++ constructor 2. apply IH. left; exact H.
           ++ inversion H as [? ? Hhd | ? ? Htl]; subst;
              [constructor; exact Hhd | constructor 2; apply IH; right; exact Htl].
        -- apply IH. destruct H as [H | H].
           ++ left; lia.
           ++ inversion H as [? ? Hhd | ? ? Htl]; subst; simpl in *;
              [left; lia | right; exact Htl].
Qed.

Lemma bit_list_insert_wf : forall lo hi rs,
  Forall (fun p => fst p <= snd p) rs ->
  Forall (fun p => fst p <= snd p) (bit_list_insert lo hi rs) /\
  ((lo <= hi \/ rs <> []) -> bit_list_insert lo hi rs <> []).
Proof.
  intros lo hi rs. revert lo hi.
  induction rs as [| [a b] tl IH]; intros lo hi Hfa; simpl.
  - destruct (Z.ltb_spec hi lo).
    + split; [apply Forall_nil | intros [? | Hne]; [lia | contradiction]].
    + split; [apply Forall_cons; [simpl; lia | apply Forall_nil] | intros _; discriminate].
  - inversion Hfa as [| ? ? Hab Htl]; subst; simpl in Hab.
    destruct (Z.ltb_spec hi lo).
    + split; [exact Hfa | intros _; discriminate].
    + destruct (Z.ltb_spec (hi + 1) a).
      * split; [apply Forall_cons; [simpl; lia | exact Hfa] | intros _; discriminate].
      * destruct (Z.ltb_spec (b + 1) lo).
        -- destruct (IH lo hi Htl) as [Hfa' _].
           split; [apply Forall_cons; [simpl; exact Hab | exact Hfa'] | intros _; discriminate].
        -- destruct (IH (Z.min lo a) (Z.max hi b) Htl) as [Hfa' Hne'].
           split; [exact Hfa' | intros _; apply Hne'; left; lia].
Qed.

Lemma bit_list_join_mem : forall rs1 rs2 bit,
  (bit_list_mem bit rs1 \/ bit_list_mem bit rs2) ->
  bit_list_mem bit (bit_list_join rs1 rs2).
Proof.
  induction rs1 as [| [lo hi] tl IH]; intros rs2 bit H; simpl.
  - destruct H as [H | H]; [inversion H | exact H].
  - apply IH. destruct H as [H | H].
    + inversion H; subst; simpl in *.
      * right. apply bit_list_insert_mem. left; exact H1.
      * left; exact H1.
    + right. apply bit_list_insert_mem. right; exact H.
Qed.

Lemma bit_list_join_wf : forall rs1 rs2,
  Forall (fun p => fst p <= snd p) rs2 ->
  Forall (fun p => fst p <= snd p) (bit_list_join rs1 rs2) /\
  ((rs2 <> [] \/ (rs1 <> [] /\ Forall (fun p => fst p <= snd p) rs1)) -> bit_list_join rs1 rs2 <> []).
Proof.
  induction rs1 as [| [lo hi] tl IH]; intros rs2 Hfa2; simpl.
  - split; [exact Hfa2 | intros [Hne | [Hne _]]; [exact Hne | contradiction]].
  - destruct (bit_list_insert_wf lo hi rs2 Hfa2) as [Hins_fa Hins_ne].
    destruct (IH (bit_list_insert lo hi rs2) Hins_fa) as [Hrec_fa Hrec_ne].
    split; [exact Hrec_fa |].
    intros [Hne2 | [_ Hfa1]].
    + apply Hrec_ne. left. apply Hins_ne. right; exact Hne2.
    + inversion Hfa1 as [| ? ? Hlh _]; subst; simpl in Hlh.
      apply Hrec_ne. left. apply Hins_ne. left; exact Hlh.
Qed.

Lemma bit_ranges_join_wf : forall br1 br2,
  wf_bit_ranges br1 -> wf_bit_ranges br2 -> wf_bit_ranges (bit_ranges_join br1 br2).
Proof.
  intros [rs1|] [rs2|] H1 H2; simpl in *; try exact I.
  destruct H1 as [Hne1 Hfa1]. destruct H2 as [Hne2 Hfa2].
  destruct (bit_list_join_wf rs1 rs2 Hfa2) as [Hfa Hne].
  split; [apply Hne; left; exact Hne2 | exact Hfa].
Qed.

Lemma bit_ranges_join_mem : forall br1 br2 bit,
  (bit_ranges_mem bit br1 \/ bit_ranges_mem bit br2) ->
  bit_ranges_mem bit (bit_ranges_join br1 br2).
Proof.
  intros [rs1 |] [rs2 |] bit H; simpl in *; auto.
  apply bit_list_join_mem; exact H.
Qed.

Lemma bit_list_inter_one_wf : forall lo hi rs,
  Forall (fun p => fst p <= snd p) (bit_list_inter_one lo hi rs).
Proof.
  intros lo hi rs. induction rs as [| [a b] tl IH]; simpl; [apply Forall_nil |].
  destruct (Z.leb_spec (Z.max lo a) (Z.min hi b)); [apply Forall_cons; [simpl; exact H | exact IH] | exact IH].
Qed.

Lemma bit_list_inter_wf : forall rs1 rs2,
  Forall (fun p => fst p <= snd p) (bit_list_inter rs1 rs2).
Proof.
  induction rs1 as [| [lo hi] tl IH]; intros rs2; simpl; [apply Forall_nil |].
  exact (proj1 (bit_list_join_wf _ _ (IH rs2))).
Qed.

Lemma bit_ranges_narrow_wf : forall br1 br2,
  wf_bit_ranges br1 -> wf_bit_ranges br2 ->
  bit_ranges_is_empty (bit_ranges_narrow br1 br2) = false ->
  wf_bit_ranges (bit_ranges_narrow br1 br2).
Proof.
  intros [rs1|] [rs2|] H1 H2 Hne; simpl in *; try assumption; try exact I.
  split.
  - destruct (bit_list_inter rs1 rs2); [discriminate | discriminate].
  - apply bit_list_inter_wf.
Qed.

Lemma bit_ranges_normalize_wf : forall br br',
  bit_ranges_normalize br = Some br' -> wf_bit_ranges br'.
Proof.
  intros [rs|] br' Heq; simpl in Heq.
  - destruct (bit_list_join rs []) as [| p tl] eqn:Ej; [discriminate |].
    inversion Heq; subst br'. simpl. split; [discriminate |].
    pose proof (proj1 (bit_list_join_wf rs [] (Forall_nil _))) as Hfa.
    rewrite Ej in Hfa. exact Hfa.
  - inversion Heq; subst br'. exact I.
Qed.

Theorem omz_of_list_hc_wf : forall hc l,
  wf_oct_hc_hooks hc -> omz_wf (omz_of_list_hc hc l).
Proof.
  intros hc l Hhc.
  assert (Hio : forall m, hc_intern_omz hc m = m)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hio & _); exact Hio).
  unfold omz_of_list_hc, omz_wf.
  induction l as [| [b br] tl IH]; simpl.
  - split; [constructor | intros ? ? Hf; discriminate].
  - destruct IH as [Hwft Hfat].
    destruct (bit_ranges_normalize br) as [br'|] eqn:En; [| split; assumption].
    pose proof (bit_ranges_normalize_wf br br' En) as Hwbr'.
    destruct (pt_find b (omz_map_of_list_hc hc tl)) as [br0|] eqn:Ef.
    + pose proof (Hfat b br0 Ef) as Hwbr0.
      split; [apply wf_pt_add_hc; assumption |].
      intros k v Hf. unfold omz_map in *.
      rewrite pt_find_add_hc in Hf by (exact Hio || exact Hwft).
      destruct (Z.eqb k b); [inversion Hf; subst; apply bit_ranges_join_wf; assumption | exact (Hfat k v Hf)].
    + split; [apply wf_pt_add_hc; assumption |].
      intros k v Hf. unfold omz_map in *.
      rewrite pt_find_add_hc in Hf by (exact Hio || exact Hwft).
      destruct (Z.eqb k b); [inversion Hf; subst; exact Hwbr' | exact (Hfat k v Hf)].
Qed.

Theorem omz_join_hc_wf : forall hc z1 z2,
  wf_oct_hc_hooks hc ->
  omz_wf z1 -> omz_wf z2 -> omz_wf (omz_join_hc hc z1 z2).
Proof.
  intros hc [| m1] [| m2] Hhc H1 H2; simpl in *; try exact I.
  destruct H1 as [Hw1 Hfa1]. destruct H2 as [Hw2 Hfa2].
  assert (Hio : forall m, hc_intern_omz hc m = m)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hio & _); exact Hio).
  assert (Hfo : forall a b, hc_fast_eq_omz hc a b = true -> forall k, pt_find k a = pt_find k b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo & _); exact Hfo).
  assert (Hvb : forall a b, hc_val_eq_br hc a b = true -> a = b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hvb & _); exact Hvb).
  unfold omz_map_join_hc.
  destruct (pt_widen_hc_spec (hc_intern_omz hc) (hc_fast_eq_omz hc) (hc_val_eq_br hc)
              (fun _ br1 br2 => bit_ranges_join br1 br2) Hio Hfo Hvb m1 m2 Hw1 Hw2) as [Hwm Hfm].
  split; [exact Hwm |].
  intros b br Hf. specialize (Hfm b).
  destruct (pt_find b m1) as [br1|] eqn:E1; destruct (pt_find b m2) as [br2|] eqn:E2.
  - destruct Hfm as [Heq | [_ Heq]]; rewrite Heq in Hf; inversion Hf; subst.
    + apply bit_ranges_join_wf; [exact (Hfa1 b br1 E1) | exact (Hfa2 b br2 E2)].
    + exact (Hfa1 b br E1).
  - rewrite Hfm in Hf; inversion Hf; subst; exact (Hfa1 b br E1).
  - rewrite Hfm in Hf; inversion Hf; subst; exact (Hfa2 b br E2).
  - rewrite Hfm in Hf; discriminate.
Qed.

Theorem omz_join_wf : forall z1 z2,
  omz_wf z1 -> omz_wf z2 -> omz_wf (omz_join z1 z2).
Proof.
  intros z1 z2. apply omz_join_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem omz_join_hc_sound : forall hc z1 z2 b bit,
  wf_oct_hc_hooks hc ->
  omz_wf z1 -> omz_wf z2 ->
  (omz_mem b bit z1 \/ omz_mem b bit z2) ->
  omz_mem b bit (omz_join_hc hc z1 z2).
Proof.
  intros hc [| m1] [| m2] b bit Hhc H1 H2 Hmem; simpl in *; try exact I.
  destruct H1 as [Hw1 _]. destruct H2 as [Hw2 _].
  assert (Hio : forall m, hc_intern_omz hc m = m)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hio & _); exact Hio).
  assert (Hfo : forall a b, hc_fast_eq_omz hc a b = true -> forall k, pt_find k a = pt_find k b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo & _); exact Hfo).
  assert (Hvb : forall a b, hc_val_eq_br hc a b = true -> a = b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hvb & _); exact Hvb).
  unfold omz_map_join_hc.
  destruct (pt_widen_hc_spec (hc_intern_omz hc) (hc_fast_eq_omz hc) (hc_val_eq_br hc)
              (fun _ br1 br2 => bit_ranges_join br1 br2) Hio Hfo Hvb m1 m2 Hw1 Hw2) as [_ Hfm].
  specialize (Hfm b).
  destruct (pt_find b m1) as [br1|] eqn:E1; destruct (pt_find b m2) as [br2|] eqn:E2.
  - destruct Hfm as [Heq | [Heqb Heq]]; rewrite Heq.
    + apply bit_ranges_join_mem; exact Hmem.
    + subst br2. destruct Hmem as [H | H]; exact H.
  - rewrite Hfm. destruct Hmem as [H | []]; exact H.
  - rewrite Hfm. destruct Hmem as [[] | H]; exact H.
  - rewrite Hfm. destruct Hmem as [[] | []].
Qed.

Theorem omz_join_sound : forall z1 z2 b bit,
  omz_wf z1 -> omz_wf z2 ->
  (omz_mem b bit z1 \/ omz_mem b bit z2) ->
  omz_mem b bit (omz_join z1 z2).
Proof.
  intros z1 z2 b bit. apply omz_join_hc_sound. exact oct_hc_default_wf.
Qed.

Theorem omz_narrow_hc_wf : forall hc z1 z2,
  wf_oct_hc_hooks hc ->
  omz_wf z1 -> omz_wf z2 -> omz_wf (omz_narrow_hc hc z1 z2).
Proof.
  intros hc [| m1] [| m2] Hhc H1 H2; simpl in *; try assumption; try exact I.
  destruct H1 as [Hw1 Hfa1]. destruct H2 as [Hw2 Hfa2].
  assert (Hio : forall m, hc_intern_omz hc m = m)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hio & _); exact Hio).
  assert (Hfo : forall a b, hc_fast_eq_omz hc a b = true -> forall k, pt_find k a = pt_find k b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo & _); exact Hfo).
  assert (Hvb : forall a b, hc_val_eq_br hc a b = true -> a = b)
    by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hvb & _); exact Hvb).
  unfold omz_map_narrow_hc.
  set (dec := fun (_ : Z) (br1 br2 : bit_ranges) =>
                if bit_ranges_eqb br1 br2 then Some br1
                else let br := bit_ranges_narrow br1 br2 in
                     if bit_ranges_is_empty br then None else Some br).
  assert (Hidem : forall k v, dec k v v = Some v).
  { intros k v. unfold dec. rewrite bit_ranges_eqb_refl. reflexivity. }
  destruct (pt_inter_hc_spec (hc_intern_omz hc) (hc_fast_eq_omz hc) (hc_val_eq_br hc) dec
              Hio Hfo Hvb Hidem m1 m2 Hw1 Hw2) as [Hwm Hfm].
  split; [exact Hwm |].
  intros b br Hf. rewrite Hfm in Hf.
  destruct (pt_find b m1) as [br1|] eqn:E1; [| discriminate].
  destruct (pt_find b m2) as [br2|] eqn:E2; [| discriminate].
  unfold dec in Hf.
  destruct (bit_ranges_eqb br1 br2).
  - inversion Hf; subst. exact (Hfa1 b br E1).
  - destruct (bit_ranges_is_empty (bit_ranges_narrow br1 br2)) eqn:Eemp; [discriminate |].
    inversion Hf; subst.
    apply bit_ranges_narrow_wf; [exact (Hfa1 b br1 E1) | exact (Hfa2 b br2 E2) | exact Eemp].
Qed.

Lemma bit_list_intersects_one_sound : forall lo hi rs bit,
  lo <= bit <= hi ->
  bit_list_mem bit rs ->
  bit_list_intersects_one lo hi rs = true.
Proof.
  intros lo hi rs bit Hlh.
  induction rs as [| [a b] tl IH]; intro Hmem; simpl in *.
  - inversion Hmem.
  - inversion Hmem as [? ? Hhd | ? ? Htl]; subst; simpl in *.
    + destruct (Z.leb_spec lo b); destruct (Z.leb_spec a hi); try lia; reflexivity.
    + destruct (andb (Z.leb lo b) (Z.leb a hi)); [reflexivity | apply IH; exact Htl].
Qed.

Lemma bit_list_intersects_sound : forall rs1 rs2 bit,
  bit_list_mem bit rs1 ->
  bit_list_mem bit rs2 ->
  bit_list_intersects rs1 rs2 = true.
Proof.
  induction rs1 as [| [lo hi] tl IH]; intros rs2 bit H1 H2; simpl in *.
  - inversion H1.
  - inversion H1 as [? ? Hhd | ? ? Htl]; subst; simpl in *.
    + rewrite (bit_list_intersects_one_sound lo hi rs2 bit Hhd H2). reflexivity.
    + destruct (bit_list_intersects_one lo hi rs2); [reflexivity | eapply IH; eassumption].
Qed.

Lemma bit_ranges_is_empty_false : forall br bit,
  bit_ranges_mem bit br -> bit_ranges_is_empty br = false.
Proof.
  intros [rs |] bit H; [| reflexivity].
  destruct rs; [inversion H | reflexivity].
Qed.

Lemma bit_ranges_intersects_sound : forall br1 br2 bit,
  bit_ranges_mem bit br1 ->
  bit_ranges_mem bit br2 ->
  bit_ranges_intersects br1 br2 = true.
Proof.
  intros br1 br2 bit H1 H2. unfold bit_ranges_intersects.
  rewrite (bit_ranges_is_empty_false br1 bit H1).
  rewrite (bit_ranges_is_empty_false br2 bit H2). simpl.
  destruct br1 as [rs1 |], br2 as [rs2 |]; try reflexivity.
  eapply bit_list_intersects_sound; eassumption.
Qed.

Lemma wf_bit_ranges_nonempty_mem : forall br,
  wf_bit_ranges br -> exists bit, bit_ranges_mem bit br.
Proof.
  intros [rs|] Hwf; [| exists 0; exact I].
  destruct Hwf as [Hne Hfa].
  destruct rs as [| [lo hi] tl]; [contradiction |].
  inversion Hfa as [| ? ? Hlh _]; subst; simpl in Hlh.
  exists lo. constructor; simpl; lia.
Qed.

Lemma omz_map_intersects_fast_sound : forall fast_eq m1 m2 b bit,
  (forall a c, fast_eq a c = true -> forall k, pt_find k a = pt_find k c) ->
  wf_ptree m1 -> wf_ptree m2 ->
  (forall k br, pt_find k m1 = Some br -> wf_bit_ranges br) ->
  (forall k br, pt_find k m2 = Some br -> wf_bit_ranges br) ->
  match pt_find b m1 with None => Logic.False | Some br => bit_ranges_mem bit br end ->
  match pt_find b m2 with None => Logic.False | Some br => bit_ranges_mem bit br end ->
  omz_map_intersects_fast fast_eq m1 m2 = true.
Proof.
  intros fast_eq m1 m2 b bit Hfeq Hw1 Hw2 Hfa1 Hfa2 Hm1 Hm2.
  unfold omz_map_intersects_fast.
  destruct (pt_find b m1) as [br1|] eqn:E1; [| contradiction].
  destruct (pt_find b m2) as [br2|] eqn:E2; [| contradiction].
  pose proof (bit_ranges_intersects_sound br1 br2 bit Hm1 Hm2) as Hbi.
  (* Use existential binary predicate spec on augmented leaf predicate
     or direct structural induction on m1, m2. *)
  assert (Hgen : forall t1 t2,
    wf_ptree t1 -> wf_ptree t2 ->
    pt_find b t1 = Some br1 -> pt_find b t2 = Some br2 ->
    pt_binary_predicate Pred_Existential
      (decide_fast_intersection fast_eq)
      (fun _ x y => bit_ranges_intersects x y)
      (fun _ => false) (fun _ => false) t1 t2 = true).
  { induction t1 as [| k1 v1 | p1 m1' l1 IHl1 r1 IHr1]; intros t2 Hwt1 Hwt2 Hf1 Hf2.
    - discriminate.
    - induction t2 as [| k2 v2 | p2 m2' l2 IHl2 r2 IHr2]; [discriminate | |].
      + simpl.
        destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)); [reflexivity |].
        unfold pt_find in Hf1, Hf2; simpl in Hf1, Hf2.
        destruct (Z.eqb_spec b k1) as [-> | ?]; [| discriminate].
        destruct (Z.eqb_spec k1 k2) as [-> | ?]; [| discriminate].
        inversion Hf1; inversion Hf2; subst. exact Hbi.
      + inversion Hwt2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? ? ? ? Hwfl2 Hwfr2 ? ? ? ? ? ?]; subst.
        simpl.
        destruct (fast_eq (Leaf k1 v1) (Branch p2 m2' l2 r2)); [reflexivity |].
        unfold pt_find in Hf1; simpl in Hf1.
        destruct (Z.eqb_spec b k1) as [-> | ?]; [| discriminate].
        unfold pt_find in Hf2; simpl in Hf2.
        destruct (Z.testbit (encode_key k1) m2') eqn:Hbit.
        * destruct (wf_ne_find_r p2 m2' l2 r2 Hne2 k1 br2 Hf2) as [Hmp _].
          rewrite Hmp. rewrite ?orb_false_l, ?orb_false_r. apply IHr2; [apply wf_some; exact Hwfr2 | exact Hf2].
        * destruct (wf_ne_find_l p2 m2' l2 r2 Hne2 k1 br2 Hf2) as [Hmp _].
          rewrite Hmp. rewrite ?orb_false_l, ?orb_false_r. apply IHl2; [apply wf_some; exact Hwfl2 | exact Hf2].
    - inversion Hwt1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? Hb1 ? ? Hwfl1 Hwfr1 ? ? ? ? ? ?]; subst.
      induction t2 as [| k2 v2 | p2 m2' l2 IHl2 r2 IHr2]; [discriminate | |].
      + simpl.
        destruct (fast_eq (Branch p1 m1' l1 r1) (Leaf k2 v2)); [reflexivity |].
        unfold pt_find in Hf2; simpl in Hf2.
        destruct (Z.eqb_spec b k2) as [-> | ?]; [| discriminate].
        unfold pt_find in Hf1; simpl in Hf1.
        destruct (Z.testbit (encode_key k2) m1') eqn:Hbit.
        * destruct (wf_ne_find_r p1 m1' l1 r1 Hne1 k2 br1 Hf1) as [Hmp _].
          rewrite Hmp. rewrite ?orb_false_l, ?orb_false_r. apply IHr1; [apply wf_some; exact Hwfr1 | exact Hwt2 | exact Hf1 | unfold pt_find; simpl; rewrite Z.eqb_refl; exact Hf2].
        * destruct (wf_ne_find_l p1 m1' l1 r1 Hne1 k2 br1 Hf1) as [Hmp _].
          rewrite Hmp. rewrite ?orb_false_l, ?orb_false_r. apply IHl1; [apply wf_some; exact Hwfl1 | exact Hwt2 | exact Hf1 | unfold pt_find; simpl; rewrite Z.eqb_refl; exact Hf2].
      + inversion Hwt2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 ? ? Hwfl2 Hwfr2 ? ? ? ? ? ?]; subst.
        simpl.
        destruct (fast_eq (Branch p1 m1' l1 r1) (Branch p2 m2' l2 r2)); [reflexivity |].
        assert (Hkey1 : match_prefix (encode_key b) p1 m1' = true).
        { unfold pt_find in Hf1; simpl in Hf1.
          destruct (Z.testbit (encode_key b) m1').
          - exact (proj1 (wf_ne_find_r p1 m1' l1 r1 Hne1 b br1 Hf1)).
          - exact (proj1 (wf_ne_find_l p1 m1' l1 r1 Hne1 b br1 Hf1)). }
        assert (Hkey2 : match_prefix (encode_key b) p2 m2' = true).
        { unfold pt_find in Hf2; simpl in Hf2.
          destruct (Z.testbit (encode_key b) m2').
          - exact (proj1 (wf_ne_find_r p2 m2' l2 r2 Hne2 b br2 Hf2)).
          - exact (proj1 (wf_ne_find_l p2 m2' l2 r2 Hne2 b br2 Hf2)). }
        destruct (Z.eqb_spec m1' m2') as [-> | Hneq].
        * assert (Hp : p1 = p2).
          { unfold match_prefix in Hkey1, Hkey2. apply Z.eqb_eq in Hkey1, Hkey2. congruence. }
          subst p2. rewrite Z.eqb_refl. cbn [andb combine_mode]. cbv iota.
          unfold pt_find in Hf1, Hf2; simpl in Hf1, Hf2.
          destruct (Z.testbit (encode_key b) m2') eqn:Hbit.
          -- rewrite (IHr1 r2 (wf_some _ Hwfr1) (wf_some _ Hwfr2) Hf1 Hf2). rewrite orb_true_r; reflexivity.
          -- rewrite (IHl1 l2 (wf_some _ Hwfl1) (wf_some _ Hwfl2) Hf1 Hf2). reflexivity.
        * destruct (Z.ltb_spec m2' m1') as [Hlt | Hge].
          -- assert (Hmp12 : match_prefix p2 p1 m1' = true).
             { unfold match_prefix in *. apply Z.eqb_eq in Hkey1, Hkey2. apply Z.eqb_eq.
               rewrite <- Hkey2, <- Hkey1.
               apply mask_prefix_higher; lia. }
             rewrite Hmp12. cbn [andb combine_mode]. cbv iota.
             assert (Hbit1 : Z.testbit p2 m1' = Z.testbit (encode_key b) m1').
             { unfold match_prefix in Hkey2. apply Z.eqb_eq in Hkey2. rewrite <- Hkey2.
               rewrite mask_prefix_testbit by lia.
               destruct (Z.leb_spec m1' m2'); [lia | reflexivity]. }
             rewrite Hbit1. unfold pt_find in Hf1; simpl in Hf1.
             destruct (Z.testbit (encode_key b) m1').
             ++ rewrite ?orb_false_l, ?orb_false_r. apply IHr1; [apply wf_some; exact Hwfr1 | exact Hwt2 | exact Hf1 | exact Hf2].
             ++ rewrite ?orb_false_l, ?orb_false_r. apply IHl1; [apply wf_some; exact Hwfl1 | exact Hwt2 | exact Hf1 | exact Hf2].
          -- assert (Hlt2 : m1' < m2') by lia.
             rewrite (proj2 (Z.ltb_lt m1' m2') Hlt2).
             assert (Hmp21 : match_prefix p1 p2 m2' = true).
             { unfold match_prefix in *. apply Z.eqb_eq in Hkey1, Hkey2. apply Z.eqb_eq.
               rewrite <- Hkey1, <- Hkey2.
               apply mask_prefix_higher; lia. }
             rewrite Hmp21. cbn [andb combine_mode]. cbv iota.
             assert (Hbit2 : Z.testbit p1 m2' = Z.testbit (encode_key b) m2').
             { unfold match_prefix in Hkey1. apply Z.eqb_eq in Hkey1. rewrite <- Hkey1.
               rewrite mask_prefix_testbit by lia.
               destruct (Z.leb_spec m2' m1'); [lia | reflexivity]. }
             rewrite Hbit2. unfold pt_find in Hf2; simpl in Hf2.
             destruct (Z.testbit (encode_key b) m2').
             ++ rewrite ?orb_false_l, ?orb_false_r. apply IHr2; [apply wf_some; exact Hwfr2 | exact Hf2].
             ++ rewrite ?orb_false_l, ?orb_false_r. apply IHl2; [apply wf_some; exact Hwfl2 | exact Hf2]. }
  apply Hgen; assumption.
Qed.

Theorem omz_intersects_hc_sound : forall hc z1 z2 b bit,
  wf_oct_hc_hooks hc ->
  omz_wf z1 -> omz_wf z2 ->
  omz_mem b bit z1 ->
  omz_mem b bit z2 ->
  omz_intersects_hc hc z1 z2 = true.
Proof.
  intros hc [| m1] [| m2] b bit Hhc H1 H2 Hm1 Hm2; simpl in *.
  - reflexivity.
  - destruct H2 as [Hw2 _]. unfold omz_map_is_empty.
    destruct (pt_is_empty m2) eqn:Eemp; [| reflexivity].
    rewrite (pt_is_empty_iff m2 Hw2) in Eemp. rewrite Eemp in Hm2; contradiction.
  - destruct H1 as [Hw1 _]. unfold omz_map_is_empty.
    destruct (pt_is_empty m1) eqn:Eemp; [| reflexivity].
    rewrite (pt_is_empty_iff m1 Hw1) in Eemp. rewrite Eemp in Hm1; contradiction.
  - destruct H1 as [Hw1 Hfa1]. destruct H2 as [Hw2 Hfa2].
    assert (Hfo : forall a c, hc_fast_eq_omz hc a c = true -> forall k, pt_find k a = pt_find k c)
      by (destruct Hhc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo & _); exact Hfo).
    eapply omz_map_intersects_fast_sound; eassumption.
Qed.

Theorem omz_intersects_sound : forall z1 z2 b bit,
  omz_wf z1 -> omz_wf z2 ->
  omz_mem b bit z1 ->
  omz_mem b bit z2 ->
  omz_intersects z1 z2 = true.
Proof.
  intros z1 z2 b bit. apply omz_intersects_hc_sound. exact oct_hc_default_wf.
Qed.

(** ========================================================================= *)
(** 3. Variable dependency maps ([vdep_map]), incremental reverse index       *)
(**    ([oes_rev], [oes_top_deps]), and extended octagon state                *)
(** ========================================================================= *)

Definition vdep_all_zone_hc (hc : oct_hc_hooks) (d : oct_vdep) : oct_mzone :=
  omz_join_hc hc d.(vd_data) d.(vd_indirect).

Definition vdep_all_zone (d : oct_vdep) : oct_mzone :=
  vdep_all_zone_hc oct_hc_default d.

Definition vdep_intersects_mzone_hc (hc : oct_hc_hooks) (d : oct_vdep) (z : oct_mzone) : bool :=
  orb (omz_intersects_hc hc d.(vd_data) z) (omz_intersects_hc hc d.(vd_indirect) z).

Definition vdep_intersects_mzone (d : oct_vdep) (z : oct_mzone) : bool :=
  vdep_intersects_mzone_hc oct_hc_default d z.

Fixpoint vdeps_list_find (v : var_id) (ds : list oct_vdep) : option oct_vdep :=
  match ds with
  | [] => None
  | d :: tl =>
    if Z.eqb v d.(vd_var) then Some d else vdeps_list_find v tl
  end.

Definition vdeps_find (v : var_id) (ds : vdep_map) : option oct_vdep :=
  pt_find v ds.

Definition vdeps_add_hc (hc : oct_hc_hooks) (d : oct_vdep) (ds : vdep_map) : vdep_map :=
  match pt_find d.(vd_var) ds with
  | None => pt_add_hc hc.(hc_intern_vdep) d.(vd_var) d ds
  | Some cur =>
      if orb (hc.(hc_val_eq_vdep) cur d)
             (vdep_eqb_fast hc.(hc_fast_eq_omz) hc.(hc_val_eq_br) cur d) then ds
      else
        let d' := mk_oct_vdep d.(vd_var)
                    (omz_join_hc hc cur.(vd_data) d.(vd_data))
                    (omz_join_hc hc cur.(vd_indirect) d.(vd_indirect)) in
        pt_add_hc hc.(hc_intern_vdep) d.(vd_var) d' ds
  end.

Definition vdeps_add (d : oct_vdep) (ds : vdep_map) : vdep_map :=
  vdeps_add_hc oct_hc_default d ds.

Definition vdeps_remove_hc (hc : oct_hc_hooks) (v : var_id) (ds : vdep_map) : vdep_map :=
  pt_remove_hc hc.(hc_intern_vdep) v ds.

Definition vdeps_remove (v : var_id) (ds : vdep_map) : vdep_map :=
  vdeps_remove_hc oct_hc_default v ds.

Definition vdeps_union_hc (hc : oct_hc_hooks) (ds1 ds2 : vdep_map) : vdep_map :=
  pt_widen_hc hc.(hc_intern_vdep) hc.(hc_fast_eq_vdep) hc.(hc_val_eq_vdep)
    (fun _ d1 d2 =>
       mk_oct_vdep d1.(vd_var)
         (omz_join_hc hc d1.(vd_data) d2.(vd_data))
         (omz_join_hc hc d1.(vd_indirect) d2.(vd_indirect)))
    ds1 ds2.

Definition vdeps_union (ds1 ds2 : vdep_map) : vdep_map :=
  vdeps_union_hc oct_hc_default ds1 ds2.

Definition vdeps_inter_hc (hc : oct_hc_hooks) (ds1 ds2 : vdep_map) : vdep_map :=
  pt_inter_hc hc.(hc_intern_vdep) hc.(hc_fast_eq_vdep) hc.(hc_val_eq_vdep)
    (fun _ d1 d2 =>
       Some (mk_oct_vdep d1.(vd_var)
               (omz_join_hc hc d1.(vd_data) d2.(vd_data))
               (omz_join_hc hc d1.(vd_indirect) d2.(vd_indirect))))
    ds1 ds2.

Definition vdeps_restrict_core_hc (hc : oct_hc_hooks) (core : oct_state) (ds : vdep_map)
  : vdep_map :=
  let v1 := pt_inter_with_shape_hc hc.(hc_intern_vdep) core.(os_itvs) ds in
  let v2 := pt_inter_with_shape_hc hc.(hc_intern_vdep) core.(os_rels) ds in
  pt_widen_hc hc.(hc_intern_vdep) hc.(hc_fast_eq_vdep) hc.(hc_val_eq_vdep)
    (fun _ d1 _ => d1) v1 v2.

Definition vdeps_is_included_hc (hc : oct_hc_hooks) (ds1 ds2 : vdep_map) : bool :=
  pt_is_included hc.(hc_fast_eq_vdep) hc.(hc_val_eq_vdep)
    (fun d2 d1 =>
       andb (omz_is_included_hc hc d1.(vd_data) d2.(vd_data))
            (omz_is_included_hc hc d1.(vd_indirect) d2.(vd_indirect)))
    ds2 ds1.

Definition vdeps_is_included (ds1 ds2 : vdep_map) : bool :=
  vdeps_is_included_hc oct_hc_default ds1 ds2.

(** Reverse index helpers mapping base [zone_id -> pset of var_id]. *)
Definition rev_add_omz_hc (hc : oct_hc_hooks) (v : var_id) (z : oct_mzone)
  (rev : rev_map) (top_deps : pset) : rev_map * pset :=
  match z with
  | OMZTop => (rev, ps_add_hc hc.(hc_intern_pset) v top_deps)
  | OMZMap m =>
      let rev' :=
        pt_fold
          (fun b _ acc =>
             pt_replace_hc hc.(hc_intern_pmap)
               (fun opt =>
                  let s0 := match opt with None => ps_empty | Some s => s end in
                  Some (ps_add_hc hc.(hc_intern_pset) v s0))
               b acc)
          m rev in
      (rev', top_deps)
  end.

Definition rev_add_vdep_hc (hc : oct_hc_hooks) (d : oct_vdep)
  (rev : rev_map) (top_deps : pset) : rev_map * pset :=
  let '(rev1, top1) := rev_add_omz_hc hc d.(vd_var) d.(vd_data) rev top_deps in
  rev_add_omz_hc hc d.(vd_var) d.(vd_indirect) rev1 top1.

Definition rev_remove_omz_hc (hc : oct_hc_hooks) (v : var_id) (z : oct_mzone)
  (rev : rev_map) (top_deps : pset) : rev_map * pset :=
  match z with
  | OMZTop => (rev, ps_remove_hc hc.(hc_intern_pset) v top_deps)
  | OMZMap m =>
      let rev' :=
        pt_fold
          (fun b _ acc =>
             pt_replace_hc hc.(hc_intern_pmap)
               (fun opt =>
                  match opt with
                  | None => None
                  | Some s =>
                      let s' := ps_remove_hc hc.(hc_intern_pset) v s in
                      if ps_is_empty s' then None else Some s'
                  end)
               b acc)
          m rev in
      (rev', top_deps)
  end.

Definition rev_remove_vdep_hc (hc : oct_hc_hooks) (d : oct_vdep)
  (rev : rev_map) (top_deps : pset) : rev_map * pset :=
  let '(rev1, top1) := rev_remove_omz_hc hc d.(vd_var) d.(vd_data) rev top_deps in
  rev_remove_omz_hc hc d.(vd_var) d.(vd_indirect) rev1 top1.

Definition rev_merge_restrict_hc (hc : oct_hc_hooks)
  (vdeps1 vdeps2 vdeps' : vdep_map)
  (rev1 : rev_map) (top1 : pset)
  (rev2 : rev_map) (top2 : pset) : rev_map * pset :=
  if hc.(hc_fast_eq_vdep) vdeps' vdeps1 then (rev1, top1)
  else if hc.(hc_fast_eq_vdep) vdeps' vdeps2 then (rev2, top2)
  else if pt_is_empty vdeps' then (pt_empty, ps_empty)
  else
    let rev_u :=
      pt_widen_hc hc.(hc_intern_pmap) hc.(hc_fast_eq_pmap) hc.(hc_fast_eq_pset)
        (fun _ s1 s2 => ps_union_hc hc.(hc_intern_pset) hc.(hc_fast_eq_pset) s1 s2)
        rev1 rev2 in
    let top_u := ps_union_hc hc.(hc_intern_pset) hc.(hc_fast_eq_pset) top1 top2 in
    (rev_u, top_u).

Record oct_ext_state : Type := mk_oct_ext_state {
  oes_core : oct_state;
  oes_modified : oct_mzone;
  oes_vdeps : vdep_map;
  oes_rev : rev_map;
  oes_top_deps : pset;
}.

Definition oct_ext_top : oct_ext_state :=
  mk_oct_ext_state oct_top omz_top pt_empty pt_empty ps_empty.

Definition oct_ext_empty : oct_ext_state :=
  mk_oct_ext_state oct_top omz_bottom pt_empty pt_empty ps_empty.

Definition rev_candidates_for_shape (hc : oct_hc_hooks) {A : Type} (shape : ptree A)
  (s : oct_ext_state) : pset :=
  let hit := pt_inter_with_shape_hc hc.(hc_intern_pmap) shape s.(oes_rev) in
  pt_fold (fun _ vs acc => ps_union_hc hc.(hc_intern_pset) hc.(hc_fast_eq_pset) vs acc)
    hit s.(oes_top_deps).

Definition oct_ext_is_included_hc (hc : oct_hc_hooks) (s1 s2 : oct_ext_state) : bool :=
  andb (andb (oct_is_included_hc hc s1.(oes_core) s2.(oes_core))
             (omz_is_included_hc hc s1.(oes_modified) s2.(oes_modified)))
       (vdeps_is_included_hc hc s1.(oes_vdeps) s2.(oes_vdeps)).

Definition oct_ext_is_included (s1 s2 : oct_ext_state) : bool :=
  oct_ext_is_included_hc oct_hc_default s1 s2.

Definition oct_ext_join_hc (hc : oct_hc_hooks) (infer_itvs : bool)
  (s1 s2 : oct_ext_state) : oct_ext_state :=
  let core := oct_join_hc hc infer_itvs s1.(oes_core) s2.(oes_core) in
  let modified := omz_join_hc hc s1.(oes_modified) s2.(oes_modified) in
  let vdeps := vdeps_inter_hc hc s1.(oes_vdeps) s2.(oes_vdeps) in
  let '(rev, top_deps) :=
    rev_merge_restrict_hc hc s1.(oes_vdeps) s2.(oes_vdeps) vdeps
      s1.(oes_rev) s1.(oes_top_deps) s2.(oes_rev) s2.(oes_top_deps) in
  mk_oct_ext_state core modified vdeps rev top_deps.

Definition oct_ext_join (infer_itvs : bool) (s1 s2 : oct_ext_state) : oct_ext_state :=
  oct_ext_join_hc oct_hc_default infer_itvs s1 s2.

Definition oct_ext_widen_hc (hc : oct_hc_hooks) (infer_itvs : bool) (hints : list Z)
  (s1 s2 : oct_ext_state) : oct_ext_state :=
  let core := oct_widen_hc hc infer_itvs hints s1.(oes_core) s2.(oes_core) in
  let modified := omz_join_hc hc s1.(oes_modified) s2.(oes_modified) in
  let vdeps := vdeps_inter_hc hc s1.(oes_vdeps) s2.(oes_vdeps) in
  let '(rev, top_deps) :=
    rev_merge_restrict_hc hc s1.(oes_vdeps) s2.(oes_vdeps) vdeps
      s1.(oes_rev) s1.(oes_top_deps) s2.(oes_rev) s2.(oes_top_deps) in
  mk_oct_ext_state core modified vdeps rev top_deps.

Definition oct_ext_widen (infer_itvs : bool) (hints : list Z) (s1 s2 : oct_ext_state)
  : oct_ext_state :=
  oct_ext_widen_hc oct_hc_default infer_itvs hints s1 s2.

Definition oct_ext_narrow_hc (hc : oct_hc_hooks) (s1 s2 : oct_ext_state)
  : oct_result oct_ext_state :=
  match oct_narrow_hc hc s1.(oes_core) s2.(oes_core) with
  | OBot => OBot
  | OVal core =>
    let modified := omz_narrow_hc hc s1.(oes_modified) s2.(oes_modified) in
    let vdeps := vdeps_union_hc hc s1.(oes_vdeps) s2.(oes_vdeps) in
    let '(rev, top_deps) :=
      rev_merge_restrict_hc hc s1.(oes_vdeps) s2.(oes_vdeps) vdeps
        s1.(oes_rev) s1.(oes_top_deps) s2.(oes_rev) s2.(oes_top_deps) in
    OVal (mk_oct_ext_state core modified vdeps rev top_deps)
  end.

Definition oct_ext_narrow (s1 s2 : oct_ext_state) : oct_result oct_ext_state :=
  oct_ext_narrow_hc oct_hc_default s1 s2.

Definition oct_ext_remove_var_hc (hc : oct_hc_hooks) (v : var_id) (s : oct_ext_state)
  : oct_ext_state :=
  let core' := oct_forget_var_hc hc v s.(oes_core) in
  match pt_find v s.(oes_vdeps) with
  | None =>
      mk_oct_ext_state core' s.(oes_modified) s.(oes_vdeps) s.(oes_rev) s.(oes_top_deps)
  | Some d =>
      let vdeps' := pt_remove_hc hc.(hc_intern_vdep) v s.(oes_vdeps) in
      let '(rev', top') := rev_remove_vdep_hc hc d s.(oes_rev) s.(oes_top_deps) in
      mk_oct_ext_state core' s.(oes_modified) vdeps' rev' top'
  end.

Definition oct_ext_remove_var (v : var_id) (s : oct_ext_state) : oct_ext_state :=
  oct_ext_remove_var_hc oct_hc_default v s.

Definition oct_ext_register_var_hc (hc : oct_hc_hooks) (d : oct_vdep) (s : oct_ext_state)
  : oct_ext_state :=
  match pt_find d.(vd_var) s.(oes_vdeps) with
  | Some cur =>
      if orb (hc.(hc_val_eq_vdep) cur d)
             (vdep_eqb_fast hc.(hc_fast_eq_omz) hc.(hc_val_eq_br) cur d) then s
      else
        let d' := mk_oct_vdep d.(vd_var)
                    (omz_join_hc hc cur.(vd_data) d.(vd_data))
                    (omz_join_hc hc cur.(vd_indirect) d.(vd_indirect)) in
        let vdeps' := pt_add_hc hc.(hc_intern_vdep) d.(vd_var) d' s.(oes_vdeps) in
        let '(rev', top') := rev_add_vdep_hc hc d s.(oes_rev) s.(oes_top_deps) in
        mk_oct_ext_state s.(oes_core) s.(oes_modified) vdeps' rev' top'
  | None =>
      let vdeps' := pt_add_hc hc.(hc_intern_vdep) d.(vd_var) d s.(oes_vdeps) in
      let '(rev', top') := rev_add_vdep_hc hc d s.(oes_rev) s.(oes_top_deps) in
      mk_oct_ext_state s.(oes_core) s.(oes_modified) vdeps' rev' top'
  end.

Definition oct_ext_register_var (d : oct_vdep) (s : oct_ext_state) : oct_ext_state :=
  oct_ext_register_var_hc oct_hc_default d s.

Definition oct_ext_set_interval_hc (hc : oct_hc_hooks) (infer_itvs : bool)
  (d : oct_vdep) (ov : oct_val) (s : oct_ext_state) : oct_ext_state :=
  if orb (negb infer_itvs) (ov_is_top ov) then s
  else
    let s1 := oct_ext_register_var_hc hc d s in
    match pt_find d.(vd_var) s1.(oes_core).(os_itvs) with
    | Some cur =>
        if hc.(hc_val_eq_ov) cur ov then s1
        else
          mk_oct_ext_state
            (oct_set_interval_hc hc d.(vd_var) ov s1.(oes_core))
            s1.(oes_modified)
            s1.(oes_vdeps)
            s1.(oes_rev)
            s1.(oes_top_deps)
    | None =>
        mk_oct_ext_state
          (oct_set_interval_hc hc d.(vd_var) ov s1.(oes_core))
          s1.(oes_modified)
          s1.(oes_vdeps)
          s1.(oes_rev)
          s1.(oes_top_deps)
    end.

Definition oct_ext_set_interval (infer_itvs : bool) (d : oct_vdep) (ov : oct_val)
  (s : oct_ext_state) : oct_ext_state :=
  oct_ext_set_interval_hc oct_hc_default infer_itvs d ov s.

Definition oct_is_redundant (infer_itvs : bool) (st : oct_state)
  (x y : var_id) (op : operation) (v : oct_val) : bool :=
  if negb infer_itvs then false
  else
    match itv_find x st, itv_find y st with
    | Some ix, Some iy => ov_is_included (ov_apply op ix iy) v
    | _, _ => false
    end.

Definition oct_ext_add_rel_hc (hc : oct_hc_hooks) (saturate infer_itvs : bool)
  (dx dy : option oct_vdep) (x y : var_id) (op : operation) (v : oct_val)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  if orb (Z.eqb x y) (orb (ov_is_top v) (oct_is_redundant infer_itvs s.(oes_core) x y op v)) then
    OVal s
  else
    let s1 := match dx with None => s | Some d => oct_ext_register_var_hc hc d s end in
    let s2 := match dy with None => s1 | Some d => oct_ext_register_var_hc hc d s1 end in
    match oct_add_hc hc saturate x y op v s2.(oes_core) with
    | OBot => OBot
    | OVal core =>
        OVal (mk_oct_ext_state core s2.(oes_modified) s2.(oes_vdeps) s2.(oes_rev) s2.(oes_top_deps))
    end.

Definition oct_ext_add_rel (saturate infer_itvs : bool)
  (dx dy : option oct_vdep) (x y : var_id) (op : operation) (v : oct_val)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  oct_ext_add_rel_hc oct_hc_default saturate infer_itvs dx dy x y op v s.

Definition oct_ext_kill_mzone_hc (hc : oct_hc_hooks) (z : oct_mzone) (s : oct_ext_state)
  : oct_ext_state :=
  match z with
  | OMZTop => oct_ext_top
  | OMZMap zm =>
    let modified :=
      if omz_is_included_hc hc z s.(oes_modified) then s.(oes_modified)
      else omz_join_hc hc s.(oes_modified) z in
    if pt_is_empty zm then
      mk_oct_ext_state s.(oes_core) modified s.(oes_vdeps) s.(oes_rev) s.(oes_top_deps)
    else
      let cand := rev_candidates_for_shape hc zm s in
      let s1 :=
        ps_fold
          (fun v acc =>
             match pt_find v acc.(oes_vdeps) with
             | Some d =>
                 if vdep_intersects_mzone_hc hc d z then oct_ext_remove_var_hc hc v acc
                 else acc
             | None => acc
             end)
          cand s in
      mk_oct_ext_state s1.(oes_core) modified s1.(oes_vdeps) s1.(oes_rev) s1.(oes_top_deps)
  end.

Definition oct_ext_kill_mzone (z : oct_mzone) (s : oct_ext_state) : oct_ext_state :=
  oct_ext_kill_mzone_hc oct_hc_default z s.

Definition oct_ext_kill_varinfos_hc (hc : oct_hc_hooks) (base_ids : list zone_id)
  (z : oct_mzone) (s : oct_ext_state) : oct_ext_state :=
  match base_ids with
  | [] => s
  | _ :: _ =>
    let core := oct_kill_zones_hc hc base_ids s.(oes_core) in
    let s0 := mk_oct_ext_state core s.(oes_modified) s.(oes_vdeps) s.(oes_rev) s.(oes_top_deps) in
    match z with
    | OMZTop => oct_ext_top
    | OMZMap zm =>
      let cand := rev_candidates_for_shape hc zm s0 in
      ps_fold
        (fun v acc =>
           match pt_find v acc.(oes_vdeps) with
           | Some d =>
               if vdep_intersects_mzone_hc hc d z then oct_ext_remove_var_hc hc v acc
               else acc
           | None => acc
           end)
        cand s0
    end
  end.

Definition oct_ext_kill_varinfos (base_ids : list zone_id) (z : oct_mzone)
  (s : oct_ext_state) : oct_ext_state :=
  oct_ext_kill_varinfos_hc oct_hc_default base_ids z s.

(** Adapter helper: relate bases in [base_set] to all connected variable bases
    via [oes_rev] + [os_rels]. Returns [None] for Top, [Some s] for finite base set. *)
Definition oct_ext_relate_bases_hc (hc : oct_hc_hooks) (base_set : pset)
  (s : oct_ext_state) : option pset :=
  let cand := rev_candidates_for_shape hc base_set s in
  let add_omz_bases (z : oct_mzone) (acc : option pset) : option pset :=
    match acc with
    | None => None
    | Some ps =>
        match z with
        | OMZTop => None
        | OMZMap zm =>
            Some (pt_fold (fun b _ a => ps_add_hc hc.(hc_intern_pset) b a) zm ps)
        end
    end in
  ps_fold
    (fun v acc =>
       match acc with
       | None => None
       | Some _ =>
           ps_fold
             (fun rv a =>
                match a with
                | None => None
                | Some _ =>
                    match pt_find rv s.(oes_vdeps) with
                    | None => a
                    | Some rd => add_omz_bases rd.(vd_indirect) (add_omz_bases rd.(vd_data) a)
                    end
                end)
             (rel_find_set v s.(oes_core)) acc
       end)
    cand (Some ps_empty).

(** Adapter helper: keep only variables whose data+indirect bases are contained
    in [base_set]. *)
Definition omz_bases_subset (z : oct_mzone) (base_set : pset) : bool :=
  match z with
  | OMZTop => false
  | OMZMap zm => pt_fold (fun b _ (ok : bool) => if ok then ps_mem b base_set else false) zm true
  end.

Definition oct_ext_filter_bases_hc (hc : oct_hc_hooks) (base_set : pset)
  (s : oct_ext_state) : oct_ext_state :=
  pt_fold
    (fun v d acc =>
       if andb (omz_bases_subset d.(vd_data) base_set)
               (omz_bases_subset d.(vd_indirect) base_set)
       then acc
       else oct_ext_remove_var_hc hc v acc)
    s.(oes_vdeps) s.

(** Adapter helper: memexec reuse combining [current_input] (killed by
    [previous_output.oes_modified]) with [previous_output] intervals & diamonds.
    Returns [(result_state, had_bottom_conflict)]. *)
Definition oct_ext_reuse_hc (hc : oct_hc_hooks) (saturate : bool)
  (current_input previous_output : oct_ext_state) : oct_ext_state * bool :=
  let cur := oct_ext_kill_mzone_hc hc previous_output.(oes_modified) current_input in
  let core1 :=
    pt_fold (fun v ov c => oct_set_interval_hc hc v ov c)
      previous_output.(oes_core).(os_itvs) cur.(oes_core) in
  let '(core2, conflict) :=
    pt_fold
      (fun x row acc =>
         pt_fold
           (fun y d '(c, cf) =>
              match oct_add_diamond_hc hc saturate x y d c with
              | OVal c' => (c', cf)
              | OBot => (c, true)
              end)
           row acc)
      previous_output.(oes_core).(os_octs) (core1, false) in
  let vdeps := vdeps_union_hc hc previous_output.(oes_vdeps) cur.(oes_vdeps) in
  let '(rev, top_deps) :=
    rev_merge_restrict_hc hc previous_output.(oes_vdeps) cur.(oes_vdeps) vdeps
      previous_output.(oes_rev) previous_output.(oes_top_deps)
      cur.(oes_rev) cur.(oes_top_deps) in
  (mk_oct_ext_state core2 cur.(oes_modified) vdeps rev top_deps, conflict).

(** ========================================================================= *)
(** 4. Typed C-expression AST ([oct_cexp]) and overflow/pointer guards (#10)  *)
(** ========================================================================= *)

Inductive oct_ctyp : Type :=
| OTInt : Z -> Z -> bool -> bool -> oct_ctyp
| OTPtr : Z -> Z -> bool -> bool -> oct_ctyp
| OTFloat : oct_ctyp
| OTOther : oct_ctyp.

Definition oct_ctyp_is_int (t : oct_ctyp) : bool :=
  match t with OTInt _ _ _ _ => true | _ => false end.

Definition oct_ctyp_is_ptr (t : oct_ctyp) : bool :=
  match t with OTPtr _ _ _ _ => true | _ => false end.

Definition oct_ctyp_is_int_or_ptr (t : oct_ctyp) : bool :=
  orb (oct_ctyp_is_int t) (oct_ctyp_is_ptr t).

Definition oct_ctyp_kind (t : oct_ctyp) : var_kind :=
  match t with OTFloat => VKFloat | _ => VKInt end.

Definition oct_may_overflow (is_cast : bool) (ty : oct_ctyp) (ov : oct_val) : bool :=
  match ty with
  | OTOther => true
  | OTFloat => false
  | OTInt lo hi ovf dc | OTPtr lo hi ovf dc =>
    let alarm := if is_cast then dc else ovf in
    negb (orb alarm (ov_is_included ov (ov_range_int (Some lo) (Some hi))))
  end.

Inductive oct_unop : Type :=
| OUNeg : oct_unop.

Inductive oct_binop : Type :=
| OBPlusA : oct_binop
| OBMinusA : oct_binop
| OBPlusPI : option Z -> oct_binop
| OBMinusPI : option Z -> oct_binop
| OBMinusPP : option Z -> oct_binop
| OBCmp : oct_rel_op -> oct_binop.

Inductive oct_cexp : Type :=
| OConst : option oct_val -> oct_ctyp -> oct_cexp
| OLval : var_id -> oct_val -> option oct_val -> oct_ctyp -> oct_cexp
| OUnop : oct_unop -> oct_cexp -> option oct_val -> oct_ctyp -> oct_cexp
| OBinop : oct_binop -> oct_cexp -> oct_cexp -> option oct_val -> oct_ctyp -> oct_cexp
| OCast : oct_ctyp -> oct_cexp -> option oct_val -> oct_cexp.

Definition oct_cexp_val (ce : oct_cexp) : option oct_val :=
  match ce with
  | OConst v _ => v
  | OLval _ _ v _ => v
  | OUnop _ _ v _ => v
  | OBinop _ _ _ v _ => v
  | OCast _ _ v => v
  end.

Definition oct_cexp_typ (ce : oct_cexp) : oct_ctyp :=
  match ce with
  | OConst _ ty => ty
  | OLval _ _ _ ty => ty
  | OUnop _ _ _ ty => ty
  | OBinop _ _ _ _ ty => ty
  | OCast ty _ _ => ty
  end.

(** Linearized expression [sign * ol_var - ol_coeff]. *)
Record oct_lin : Type := mk_oct_lin {
  ol_var : var_id;
  ol_sign : bool;
  ol_coeff : oct_val;
}.

Definition neg_lin (l : oct_lin) : oct_lin :=
  mk_oct_lin l.(ol_var) (negb l.(ol_sign)) (ov_neg l.(ol_coeff)).

(** Canonical rewritten octagon constraint [+/- (ro_x (ro_op) ro_y - ro_val)]
    with [ro_x < ro_y]. *)
Record oct_rewritten : Type := mk_oct_rewritten {
  ro_sign : bool;
  ro_x : var_id;
  ro_y : var_id;
  ro_op : operation;
  ro_val : oct_val;
}.

Record oct_constraint : Type := mk_oct_constraint {
  oc_x : var_id;
  oc_y : var_id;
  oc_op : operation;
  oc_val : oct_val;
}.

Definition oct_binop_arith_op (b : oct_binop) : option (operation * option (option Z)) :=
  match b with
  | OBPlusA => Some (OpAdd, None)
  | OBMinusA => Some (OpSub, None)
  | OBPlusPI sz => Some (OpAdd, Some sz)
  | OBMinusPI sz => Some (OpSub, Some sz)
  | _ => None
  end.

Definition oct_binop_guard (ty : oct_ctyp) (op : operation) (e1 e2 : oct_cexp) : bool :=
  if oct_ctyp_is_ptr ty then true
  else
    match oct_cexp_val e1, oct_cexp_val e2 with
    | Some ov1, Some ov2 => negb (oct_may_overflow false ty (ov_apply op ov1 ov2))
    | _, _ => false
    end.

(** Rewrite a typed C expression into linear forms [sign * X - coeff]
    with formally verified overflow, downcast, and #10 pointer-scaling guards. *)
Fixpoint oct_rewrite_exp (ce : oct_cexp) : list oct_lin :=
  match ce with
  | OConst _ _ => []
  | OLval v off _ _ => [mk_oct_lin v true (ov_neg off)]
  | OUnop OUNeg e1 _ ty =>
    match oct_cexp_val e1 with
    | Some ov =>
      if oct_may_overflow false ty (ov_neg ov) then []
      else map neg_lin (oct_rewrite_exp e1)
    | None => []
    end
  | OBinop bop e1 e2 _ ty =>
    match oct_binop_arith_op bop with
    | None => []
    | Some (op, ptr_sz) =>
      if negb (oct_binop_guard ty op e1 e2) then []
      else
        let is_ptr := orb (oct_ctyp_is_ptr ty)
                          (match ptr_sz with Some _ => true | None => false end) in
        let left_lin :=
          match oct_cexp_val e2 with
          | None => []
          | Some ov2 =>
            let ov2_opt :=
              if is_ptr then
                match ptr_sz with
                | Some (Some sz) =>
                  if Z.ltb 0 sz then Some (ov_scale_int sz ov2) else None
                | _ => None
                end
              else Some ov2
            in
            match ov2_opt with
            | None => []
            | Some ov2' =>
              let inv := match op with OpAdd => ov_sub | OpSub => ov_add end in
              map (fun l => mk_oct_lin l.(ol_var) l.(ol_sign) (inv l.(ol_coeff) ov2'))
                  (oct_rewrite_exp e1)
            end
          end
        in
        let right_lin :=
          (* Issue #10 guard: never linearize e2 with unit coefficient for
             pointer arithmetic PlusPI/MinusPI. *)
          if is_ptr then []
          else
            match oct_cexp_val e1 with
            | None => []
            | Some ov1 =>
              map (fun l =>
                     let l' := match op with OpSub => neg_lin l | OpAdd => l end in
                     mk_oct_lin l'.(ol_var) l'.(ol_sign) (ov_sub l'.(ol_coeff) ov1))
                  (oct_rewrite_exp e2)
            end
        in
        left_lin ++ right_lin
    end
  | OCast dst_ty e1 _ =>
    let src_ty := oct_cexp_typ e1 in
    if andb (oct_ctyp_is_int dst_ty) (oct_ctyp_is_int src_ty) then
      match oct_cexp_val e1 with
      | Some ov => if oct_may_overflow true dst_ty ov then [] else oct_rewrite_exp e1
      | None => []
      end
    else if andb (oct_ctyp_is_ptr dst_ty) (oct_ctyp_is_ptr src_ty) then
      oct_rewrite_exp e1
    else []
  end.

Definition oct_rewrite_binop (op : operation) (e1 e2 : oct_cexp) : list oct_rewritten :=
  let vars1 := oct_rewrite_exp e1 in
  let vars2 := match op with OpSub => map neg_lin (oct_rewrite_exp e2)
                           | OpAdd => oct_rewrite_exp e2 end in
  fold_left
    (fun acc v1 =>
       fold_left
         (fun acc2 v2 =>
            match make_pair v1.(ol_var) v2.(ol_var) with
            | None => acc2
            | Some (p, sw) =>
              let ro_op := if Bool.eqb v1.(ol_sign) v2.(ol_sign) then OpAdd else OpSub in
              let ro_sign :=
                match ro_op with
                | OpAdd => v1.(ol_sign)
                | OpSub => if sw then v2.(ol_sign) else v1.(ol_sign)
                end in
              let sum := ov_add v1.(ol_coeff) v2.(ol_coeff) in
              let ro_val := if ro_sign then sum else ov_neg sum in
              mk_oct_rewritten ro_sign p.(vp_fst) p.(vp_snd) ro_op ro_val :: acc2
            end)
         vars2 acc)
    vars1 [].

Definition oct_comparison_range (op : oct_rel_op) : oct_val :=
  match op with
  | RLt => ov_range_int None (Some (-1))
  | RGt => ov_range_int (Some 1) None
  | RLe => ov_range_int None (Some 0)
  | RGe => ov_range_int (Some 0) None
  | REq => ov_singleton_int 0
  | RNe => ov_top VKInt
  end.

Definition oct_constraints_from_binop (e1 : oct_cexp) (op : operation) (e2 : oct_cexp)
  (ov : oct_val) : list oct_constraint :=
  map (fun r =>
         let ov' := if r.(ro_sign) then ov else ov_neg ov in
         mk_oct_constraint r.(ro_x) r.(ro_y) r.(ro_op) (ov_add ov' r.(ro_val)))
      (oct_rewrite_binop op e1 e2).

(** Extract octagon constraints from [ce in ov], including Issue #10 [MinusPP]
    element-size scaling and comparison relation inversion. *)
Definition ov_contains_zero_int (v : oct_val) : bool :=
  match v with
  | OVInt t =>
    let lo_ok := match t.(IvalSpec.min) with None => true | Some mn => Z.leb mn 0 end in
    let hi_ok := match t.(IvalSpec.max) with None => true | Some mx => Z.leb 0 mx end in
    andb (andb lo_ok hi_ok) (Z.eqb t.(IvalSpec.rem) 0)
  | OVFloat _ => true
  end.

Definition oct_make_octagons (ce : oct_cexp) (ov : oct_val) : list oct_constraint :=
  match ce with
  | OBinop bop e1 e2 _ ty =>
    match bop with
    | OBPlusA | OBMinusA =>
      match oct_binop_arith_op bop with
      | None => []
      | Some (op, _) =>
        if oct_binop_guard ty op e1 e2 then
          oct_constraints_from_binop e1 op e2 ov
        else []
      end
    | OBPlusPI sz_opt | OBMinusPI sz_opt =>
      (* Pointer-index addition/subtraction [p +/- i] computes [p +/- sz * i].
         Forming an unscaled octagon between [p] and [i] is only sound when
         [sz = 1] (byte-sized pointee). *)
      match sz_opt, oct_binop_arith_op bop with
      | Some sz, Some (op, _) =>
        if andb (Z.eqb sz 1) (oct_binop_guard ty op e1 e2) then
          oct_constraints_from_binop e1 op e2 ov
        else []
      | _, _ => []
      end
    | OBMinusPP sz_opt =>
      (* Issue #10: scale element difference by sizeof(pointed e1). *)
      match sz_opt with
      | Some sz =>
        if Z.ltb 0 sz then
          oct_constraints_from_binop e1 OpSub e2 (ov_scale_int sz ov)
        else []
      | None => []
      end
    | OBCmp rop =>
      if negb (oct_ctyp_is_int_or_ptr (oct_cexp_typ e1)) then []
      else
        let z0 := ov_singleton_int 0 in
        let is_z := ov_is_included ov z0 in
        let has_z := ov_contains_zero_int ov in
        if andb has_z (negb is_z) then []
        else
          let rop' := if is_z then invert_rel_op rop else rop in
          match rop' with
          | RNe => []
          | _ => oct_constraints_from_binop e1 OpSub e2 (oct_comparison_range rop')
          end
    end
  | _ => []
  end.

(** ========================================================================= *)
(** 5. Forward evaluation through octagons (including [RNe])                  *)
(** ========================================================================= *)

Definition oct_eval_rewritten (st : oct_state) (r : oct_rewritten) : option oct_val :=
  match make_pair r.(ro_x) r.(ro_y) with
  | None => None
  | Some (p, sw) =>
    match oct_find p st with
    | None => None
    | Some d =>
      let d' := diamond_swap sw d in
      let dv := match r.(ro_op) with OpAdd => d'.(d_add) | OpSub => d'.(d_sub) end in
      if ov_is_top dv then None
      else Some (ov_sub dv r.(ro_val))
    end
  end.

Definition oct_eval_rewritten_list (st : oct_state) (k : var_kind)
  (rs : list oct_rewritten) : oct_result oct_val :=
  fold_left
    (fun acc r =>
       match acc with
       | OBot => OBot
       | OVal cur =>
         match oct_eval_rewritten st r with
         | None => OVal cur
         | Some ov =>
           let ov' := if r.(ro_sign) then ov else ov_neg ov in
           ov_narrow cur ov'
         end
       end)
    rs (OVal (ov_top k)).

Definition ov_is_zero_int (v : oct_val) : bool :=
  let z0 := ov_singleton_int 0 in
  andb (ov_is_included v z0) (ov_is_included z0 v).

(** Returns [None] for [Top] (no improvement), [Some OBot] for bottom, or
    [Some (OVal ov)] for an improved interval/boolean result. *)
Definition oct_eval_cexp (st : oct_state) (ce : oct_cexp) : option (oct_result oct_val) :=
  match ce with
  | OBinop ((OBPlusA | OBMinusA) as bop) e1 e2 _ ty =>
    let op := match bop with OBPlusA => OpAdd | _ => OpSub end in
    let k := oct_ctyp_kind (oct_cexp_typ e1) in
    let rs := oct_rewrite_binop op e1 e2 in
    match oct_eval_rewritten_list st k rs with
    | OBot => Some OBot
    | OVal ov =>
      if ov_is_top ov then None
      else
        let ov2 :=
          match oct_cexp_val e1, oct_cexp_val e2 with
          | Some v1, Some v2 => ov_apply op v1 v2
          | _, _ => ov_top k
          end in
        match ov_narrow ov ov2 with
        | OBot => Some OBot
        | OVal narrowed =>
          if oct_may_overflow false ty narrowed then None
          else Some (OVal narrowed)
        end
    end
  | OBinop (OBCmp rop) e1 e2 _ _ =>
    if negb (oct_ctyp_is_int_or_ptr (oct_cexp_typ e1)) then None
    else
      let k := oct_ctyp_kind (oct_cexp_typ e1) in
      let direct :=
        match e1, e2 with
        | OLval v1 off1 _ _, OLval v2 off2 _ _ =>
          if andb (ov_is_zero_int off1) (ov_is_zero_int off2) then
            match oct_eval_cmp rop v1 v2 k st with
            | OTrue => Some (OVal (ov_singleton_int 1))
            | OFalse => Some (OVal (ov_singleton_int 0))
            | OUnknown => None
            end
          else None
        | _, _ => None
        end in
      match direct with
      | Some res => Some res
      | None =>
        let rs := oct_rewrite_binop OpSub e1 e2 in
        match oct_eval_rewritten_list st k rs with
        | OBot => Some OBot
        | OVal diff =>
          if ov_is_top diff then None
          else
            match rop with
            | RNe =>
              let z0 := ov_singleton_int 0 in
              if ov_is_included diff z0 then Some (OVal (ov_singleton_int 0))
              else
                match ov_narrow diff z0 with
                | OBot => Some (OVal (ov_singleton_int 1))
                | OVal _ => None
                end
            | _ =>
              let rng := oct_comparison_range rop in
              if ov_is_included diff rng then Some (OVal (ov_singleton_int 1))
              else
                match ov_narrow diff rng with
                | OBot => Some (OVal (ov_singleton_int 0))
                | OVal _ => None
                end
            end
        end
      end
  | _ => None
  end.

(** ========================================================================= *)
(** 6. Verified assignment (#9) & recursive call finalization (#32)           *)
(** ========================================================================= *)

Definition oct_assign_cexp_hc
  (hc : oct_hc_hooks)
  (saturate infer_itvs : bool)
  (lhs_var : var_id)
  (lhs_data lhs_indirect : oct_mzone)
  (lhs_val : option oct_val)
  (lhs_cexp rhs_cexp : oct_cexp)
  (rhs_var_deps : list oct_vdep)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  let modified :=
    if omz_is_included_hc hc lhs_data s.(oes_modified) then s.(oes_modified)
    else omz_join_hc hc s.(oes_modified) lhs_data in
  let s0 := mk_oct_ext_state s.(oes_core) modified s.(oes_vdeps) s.(oes_rev) s.(oes_top_deps) in
  let s1 :=
    match lhs_data with
    | OMZTop =>
        pt_fold
          (fun v d acc =>
             if andb (negb (Z.eqb v lhs_var)) (vdep_intersects_mzone_hc hc d lhs_data)
             then oct_ext_remove_var_hc hc v acc
             else acc)
          s0.(oes_vdeps) s0
    | OMZMap zm =>
        if pt_is_empty zm then s0
        else
          let cand := rev_candidates_for_shape hc zm s0 in
          ps_fold
            (fun v acc =>
               if Z.eqb v lhs_var then acc
               else
                 match pt_find v acc.(oes_vdeps) with
                 | Some d =>
                     if vdep_intersects_mzone_hc hc d lhs_data
                     then oct_ext_remove_var_hc hc v acc
                     else acc
                 | None => acc
                 end)
            cand s0
    end in
  (* Issue #9: if writing to lhs modifies its own indirect addressing,
     soundly forget lhs_var and return immediately. *)
  if omz_intersects_hc hc lhs_data lhs_indirect then
    OVal (oct_ext_remove_var_hc hc lhs_var s1)
  else
    let vars := oct_rewrite_exp rhs_cexp in
    let self_opt := find (fun l => Z.eqb l.(ol_var) lhs_var) vars in
    let lhs_dep := mk_oct_vdep lhs_var lhs_data lhs_indirect in
    let reset_lhs s_in :=
      match lhs_val with
      | Some ov =>
        if andb infer_itvs (negb (ov_is_top ov)) then
          let core0 :=
            if pt_is_empty (rel_find_set lhs_var s_in.(oes_core))
            then s_in.(oes_core)
            else oct_forget_var_hc hc lhs_var s_in.(oes_core) in
          let s_in' :=
            mk_oct_ext_state core0 s_in.(oes_modified) s_in.(oes_vdeps) s_in.(oes_rev) s_in.(oes_top_deps) in
          oct_ext_set_interval_hc hc infer_itvs lhs_dep ov s_in'
        else
          oct_ext_remove_var_hc hc lhs_var s_in
      | None => oct_ext_remove_var_hc hc lhs_var s_in
      end in
    let s3 :=
      match self_opt with
      | Some l =>
        if negb (ov_is_top l.(ol_coeff)) then
          let core := oct_assign_self_shift_hc hc lhs_var (negb l.(ol_sign)) l.(ol_coeff) s1.(oes_core) in
          let s2 := mk_oct_ext_state core s1.(oes_modified) s1.(oes_vdeps) s1.(oes_rev) s1.(oes_top_deps) in
          match lhs_val with
          | Some ov => oct_ext_set_interval_hc hc infer_itvs lhs_dep ov s2
          | None => s2
          end
        else
          reset_lhs s1
      | None => reset_lhs s1
      end in
    let octs := oct_rewrite_binop OpSub lhs_cexp rhs_cexp in
    let lookup_dep v :=
      if Z.eqb v lhs_var then Some lhs_dep else vdeps_list_find v rhs_var_deps in
    let is_other_safe v :=
      match lookup_dep v with
      | None => false
      | Some d => negb (vdep_intersects_mzone_hc hc d lhs_data)
      end in
    let is_safe r :=
      orb (andb (Z.eqb r.(ro_x) lhs_var) (is_other_safe r.(ro_y)))
          (andb (Z.eqb r.(ro_y) lhs_var) (is_other_safe r.(ro_x))) in
    fold_left
      (fun acc r =>
         match acc with
         | OBot => OBot
         | OVal st =>
           if is_safe r then
             oct_ext_add_rel_hc hc saturate infer_itvs
               (lookup_dep r.(ro_x)) (lookup_dep r.(ro_y))
               r.(ro_x) r.(ro_y) r.(ro_op) r.(ro_val) st
           else OVal st
         end)
      octs (OVal s3).

Definition oct_assign_cexp
  (saturate infer_itvs : bool)
  (lhs_var : var_id)
  (lhs_data lhs_indirect : oct_mzone)
  (lhs_val : option oct_val)
  (lhs_cexp rhs_cexp : oct_cexp)
  (rhs_var_deps : list oct_vdep)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  oct_assign_cexp_hc oct_hc_default saturate infer_itvs lhs_var
    lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_var_deps s.

(** Revert recursive-call copy bases [(copy_z, orig_z)] back to caller originals
    in [zone] (fixes Issue #32). *)
Definition oct_revert_recursion_mzone_hc (hc : oct_hc_hooks)
  (subst : list (oct_mzone * oct_mzone)) (z : oct_mzone) : oct_mzone :=
  match z with
  | OMZTop => OMZTop
  | OMZMap _ =>
    fold_left
      (fun acc p =>
         if omz_intersects_hc hc z (fst p) then omz_join_hc hc acc (snd p) else acc)
      subst z
  end.

Definition oct_revert_recursion_mzone (subst : list (oct_mzone * oct_mzone))
  (z : oct_mzone) : oct_mzone :=
  oct_revert_recursion_mzone_hc oct_hc_default subst z.

Definition oct_finalize_recursive_hc
  (hc : oct_hc_hooks)
  (intraprocedural : bool)
  (subst : list (oct_mzone * oct_mzone))
  (pre post : oct_ext_state) : oct_ext_state :=
  let post_mod := oct_revert_recursion_mzone_hc hc subst post.(oes_modified) in
  if intraprocedural then oct_ext_kill_mzone_hc hc post_mod pre
  else
    mk_oct_ext_state post.(oes_core) (omz_join_hc hc post_mod pre.(oes_modified))
      post.(oes_vdeps) post.(oes_rev) post.(oes_top_deps).

Definition oct_finalize_recursive
  (intraprocedural : bool)
  (subst : list (oct_mzone * oct_mzone))
  (pre post : oct_ext_state) : oct_ext_state :=
  oct_finalize_recursive_hc oct_hc_default intraprocedural subst pre post.

(** ========================================================================= *)
(** 7. Concrete semantics & formal soundness proofs (ZERO axioms)             *)
(** ========================================================================= *)

Definition ov_int_wf (v : oct_val) : Prop :=
  exists t, v = OVInt t /\ IvalSpec.wf t.

Definition ov_int_contains (v : oct_val) (z : Z) : Prop :=
  exists t, v = OVInt t /\ IvalSpec.wf t /\ IvalSpec.gamma t z.

Definition env_Z : Type := var_id -> Z.

Definition oct_lin_holds (e : env_Z) (res : Z) (l : oct_lin) : Prop :=
  exists c, ov_int_contains l.(ol_coeff) c /\
            res = (if l.(ol_sign) then e l.(ol_var) else - e l.(ol_var)) - c.

Definition oct_rewritten_holds (e : env_Z) (res : Z) (r : oct_rewritten) : Prop :=
  r.(ro_x) < r.(ro_y) /\
  exists c, ov_int_contains r.(ro_val) c /\
            let raw := match r.(ro_op) with
                       | OpAdd => e r.(ro_x) + e r.(ro_y)
                       | OpSub => e r.(ro_x) - e r.(ro_y)
                       end in
            res = if r.(ro_sign) then raw - c else - (raw - c).

Definition oct_ctyp_no_wrap (is_cast : bool) (ty : oct_ctyp) (math_v : Z) : Prop :=
  match ty with
  | OTInt lo hi ovf dc | OTPtr lo hi ovf dc =>
    (if is_cast then dc else ovf) = true -> lo <= math_v <= hi
  | OTFloat | OTOther => Logic.True
  end.

(** Concrete integer/pointer semantics of [oct_cexp] with explicit oracle
    soundness and C99 alarm-implied no-overflow assumptions. *)
Inductive oct_cexp_eval_int (e : env_Z) : oct_cexp -> Z -> Prop :=
| EConstInt : forall ov ty z,
    (match ov with Some v => ov_int_contains v z | None => Logic.True end) ->
    oct_cexp_eval_int e (OConst ov ty) z
| ELvalInt : forall v off ov ty off_z,
    ov_int_contains off off_z ->
    (match ov with Some val => ov_int_contains val (e v + off_z) | None => Logic.True end) ->
    oct_cexp_eval_int e (OLval v off ov ty) (e v + off_z)
| EUnopNegInt : forall e1 ov ty z1,
    oct_cexp_eval_int e e1 z1 ->
    oct_ctyp_no_wrap false ty (- z1) ->
    (match ov with Some val => ov_int_contains val (- z1) | None => Logic.True end) ->
    oct_cexp_eval_int e (OUnop OUNeg e1 ov ty) (- z1)
| EBinopArithInt : forall bop op e1 e2 ov ty z1 z2,
    (bop = OBPlusA /\ op = OpAdd \/ bop = OBMinusA /\ op = OpSub) ->
    oct_ctyp_is_ptr ty = false ->
    oct_ctyp_kind (oct_cexp_typ e1) = VKInt ->
    oct_cexp_eval_int e e1 z1 ->
    oct_cexp_eval_int e e2 z2 ->
    let res := match op with OpAdd => z1 + z2 | OpSub => z1 - z2 end in
    oct_ctyp_no_wrap false ty res ->
    (match ov with Some val => ov_int_contains val res | None => Logic.True end) ->
    oct_cexp_eval_int e (OBinop bop e1 e2 ov ty) res
| EBinopPtrIdx : forall bop op sz e1 e2 ov ty z1 z2,
    (bop = OBPlusPI (Some sz) /\ op = OpAdd \/ bop = OBMinusPI (Some sz) /\ op = OpSub) ->
    0 < sz ->
    oct_cexp_eval_int e e1 z1 ->
    oct_cexp_eval_int e e2 z2 ->
    let res := match op with OpAdd => z1 + sz * z2 | OpSub => z1 - sz * z2 end in
    (match ov with Some val => ov_int_contains val res | None => Logic.True end) ->
    oct_cexp_eval_int e (OBinop bop e1 e2 ov ty) res
| EBinopPtrDiff : forall sz e1 e2 ov ty z1 z2 q,
    0 < sz ->
    oct_cexp_eval_int e e1 z1 ->
    oct_cexp_eval_int e e2 z2 ->
    z1 - z2 = sz * q ->
    (match ov with Some val => ov_int_contains val q | None => Logic.True end) ->
    oct_cexp_eval_int e (OBinop (OBMinusPP (Some sz)) e1 e2 ov ty) q
| EBinopCmpInt : forall rop e1 e2 ov ty z1 z2 b,
    oct_cexp_eval_int e e1 z1 ->
    oct_cexp_eval_int e e2 z2 ->
    ((b = 1 /\ eval_rel_op_Z rop z1 z2) \/ (b = 0 /\ ~ eval_rel_op_Z rop z1 z2)) ->
    (match ov with Some val => ov_int_contains val b | None => Logic.True end) ->
    oct_cexp_eval_int e (OBinop (OBCmp rop) e1 e2 ov ty) b
| ECastInt : forall dst_ty e1 ov z1,
    oct_cexp_eval_int e e1 z1 ->
    oct_ctyp_no_wrap true dst_ty z1 ->
    (match ov with Some val => ov_int_contains val z1 | None => Logic.True end) ->
    oct_cexp_eval_int e (OCast dst_ty e1 ov) z1.

Lemma oct_cexp_eval_val : forall e ce z val,
  oct_cexp_eval_int e ce z ->
  oct_cexp_val ce = Some val ->
  ov_int_contains val z.
Proof.
  intros e ce z val Hev Hval.
  inversion Hev; subst; simpl in Hval; subst; assumption.
Qed.

Lemma ov_int_contains_neg : forall v z,
  ov_int_contains v z -> ov_int_contains (ov_neg v) (- z).
Proof.
  intros v z [t [-> [Hwf Hg]]].
  exists (IvalArith.neg t). split; [reflexivity | split].
  - apply IvalArith.neg_wf; exact Hwf.
  - apply IvalArith.neg_sound; assumption.
Qed.

Lemma ov_int_contains_add : forall v1 v2 z1 z2,
  ov_int_contains v1 z1 -> ov_int_contains v2 z2 ->
  ov_int_contains (ov_add v1 v2) (z1 + z2).
Proof.
  intros v1 v2 z1 z2 [t1 [-> [Hwf1 Hg1]]] [t2 [-> [Hwf2 Hg2]]].
  exists (IvalArith.add t1 t2). split; [reflexivity | split].
  - apply IvalArith.add_wf; assumption.
  - apply IvalArith.add_sound; assumption.
Qed.

Lemma ov_int_contains_sub : forall v1 v2 z1 z2,
  ov_int_contains v1 z1 -> ov_int_contains v2 z2 ->
  ov_int_contains (ov_sub v1 v2) (z1 - z2).
Proof.
  intros v1 v2 z1 z2 [t1 [-> [Hwf1 Hg1]]] [t2 [-> [Hwf2 Hg2]]].
  exists (IvalArith.sub t1 t2). split; [reflexivity | split].
  - apply IvalArith.sub_wf; assumption.
  - apply IvalArith.sub_sound; assumption.
Qed.

Lemma ov_int_contains_scale : forall k v z,
  ov_int_contains v z -> ov_int_contains (ov_scale_int k v) (k * z).
Proof.
  intros k v z [t [-> [Hwf Hg]]].
  exists (IvalArith.scale k t). split; [reflexivity | split].
  - apply IvalArith.scale_wf; exact Hwf.
  - apply IvalArith.scale_sound; assumption.
Qed.

Lemma neg_lin_holds : forall e z l,
  oct_lin_holds e z l -> oct_lin_holds e (- z) (neg_lin l).
Proof.
  intros e z [v sg c] [cv [Hcv Hz]]; unfold oct_lin_holds, neg_lin in *; simpl in *.
  exists (- cv). split.
  - apply ov_int_contains_neg; exact Hcv.
  - destruct sg; simpl; lia.
Qed.

Theorem oct_may_overflow_sound : forall is_cast lo hi ovf dc v z,
  lo <= hi ->
  oct_may_overflow is_cast (OTInt lo hi ovf dc) v = false ->
  ov_int_contains v z ->
  oct_ctyp_no_wrap is_cast (OTInt lo hi ovf dc) z ->
  lo <= z <= hi.
Proof.
  intros is_cast lo hi ovf dc v z Hle Hno [t [-> [Hwf Hg]]] Hnw.
  simpl in Hno, Hnw.
  rewrite negb_false_iff, orb_true_iff in Hno.
  destruct Hno as [Hal | Hinc].
  - apply Hnw; exact Hal.
  - pose proof (ov_range_int_wf (Some lo) (Some hi) Hle) as Hwf2.
    pose proof (ov_is_included_sound_int t (IvalSpec.inject_range (Some lo) (Some hi)) Hwf Hwf2 Hinc z Hg) as Hs.
    apply ov_range_int_sound in Hs. simpl in Hs. lia.
Qed.

Theorem oct_rewrite_exp_sound : forall e ce z,
  oct_cexp_eval_int e ce z ->
  forall l, In l (oct_rewrite_exp ce) -> oct_lin_holds e z l.
Proof.
  intros e ce z Hev.
  induction Hev; intros l Hin; simpl in Hin; try contradiction.
  - (* OLval *)
    destruct Hin as [<- | []].
    unfold oct_lin_holds; simpl.
    exists (- off_z). split; [apply ov_int_contains_neg; exact H | lia].
  - (* OUnop OUNeg *)
    destruct (oct_cexp_val e1) as [v1 |] eqn:Ev1; [| contradiction].
    destruct (oct_may_overflow false ty (ov_neg v1)); [contradiction |].
    apply in_map_iff in Hin. destruct Hin as [l0 [<- Hin0]].
    apply neg_lin_holds. apply IHHev; exact Hin0.
  - (* OBinop PlusA / MinusA *)
    destruct H as [[-> ->] | [-> ->]]; simpl in Hin;
    rewrite H0 in Hin; simpl in Hin;
    destruct (oct_binop_guard ty _ e1 e2) eqn:Eg; simpl in Hin; try contradiction;
    apply in_app_iff in Hin; destruct Hin as [Hleft | Hright].
    + (* PlusA left *)
      destruct (oct_cexp_val e2) as [v2 |] eqn:Ev2; [| contradiction].
      apply in_map_iff in Hleft. destruct Hleft as [l1 [<- Hin1]].
      specialize (IHHev1 l1 Hin1). destruct IHHev1 as [c1 [Hc1 Hz1]].
      pose proof (oct_cexp_eval_val _ _ _ _ Hev2 Ev2) as Hv2.
      unfold oct_lin_holds; simpl. exists (c1 - z2). split.
      * apply ov_int_contains_sub; assumption.
      * lia.
    + (* PlusA right *)
      destruct (oct_cexp_val e1) as [v1 |] eqn:Ev1; [| contradiction].
      apply in_map_iff in Hright. destruct Hright as [l2 [<- Hin2]].
      specialize (IHHev2 l2 Hin2). destruct IHHev2 as [c2 [Hc2 Hz2]].
      pose proof (oct_cexp_eval_val _ _ _ _ Hev1 Ev1) as Hv1.
      unfold oct_lin_holds, neg_lin in *; simpl in *. exists (c2 - z1). split.
      * apply ov_int_contains_sub; assumption.
      * destruct (ol_sign l2); simpl in *; lia.
    + (* MinusA left *)
      destruct (oct_cexp_val e2) as [v2 |] eqn:Ev2; [| contradiction].
      apply in_map_iff in Hleft. destruct Hleft as [l1 [<- Hin1]].
      specialize (IHHev1 l1 Hin1). destruct IHHev1 as [c1 [Hc1 Hz1]].
      pose proof (oct_cexp_eval_val _ _ _ _ Hev2 Ev2) as Hv2.
      unfold oct_lin_holds; simpl. exists (c1 + z2). split.
      * apply ov_int_contains_add; assumption.
      * lia.
    + (* MinusA right *)
      destruct (oct_cexp_val e1) as [v1 |] eqn:Ev1; [| contradiction].
      apply in_map_iff in Hright. destruct Hright as [l2 [<- Hin2]].
      specialize (IHHev2 l2 Hin2). apply neg_lin_holds in IHHev2.
      destruct IHHev2 as [c2 [Hc2 Hz2]].
      pose proof (oct_cexp_eval_val _ _ _ _ Hev1 Ev1) as Hv1.
      unfold oct_lin_holds, neg_lin in *; simpl in *. exists (c2 - z1). split.
      * apply ov_int_contains_sub; assumption.
      * destruct (ol_sign l2); simpl in *; lia.
  - (* OBinop PlusPI / MinusPI *)
    destruct H as [[-> ->] | [-> ->]]; simpl in Hin;
    destruct (oct_binop_guard ty _ e1 e2) eqn:Eg; simpl in Hin; try contradiction;
    rewrite orb_true_r in Hin; rewrite app_nil_r in Hin;
    destruct (oct_cexp_val e2) as [v2 |] eqn:Ev2; try contradiction;
    destruct (Z.ltb_spec 0 sz); try lia;
    apply in_map_iff in Hin; destruct Hin as [l1 [<- Hin1]];
    specialize (IHHev1 l1 Hin1); destruct IHHev1 as [c1 [Hc1 Hz1]];
    pose proof (oct_cexp_eval_val _ _ _ _ Hev2 Ev2) as Hv2;
    pose proof (ov_int_contains_scale sz v2 z2 Hv2) as Hsc;
    unfold oct_lin_holds; simpl.
    + exists (c1 - sz * z2). split; [apply ov_int_contains_sub; assumption | lia].
    + exists (c1 + sz * z2). split; [apply ov_int_contains_add; assumption | lia].
  - (* OCast *)
    destruct (andb (oct_ctyp_is_int dst_ty) (oct_ctyp_is_int (oct_cexp_typ e1))).
    + destruct (oct_cexp_val e1) as [v1 |] eqn:Ev1; [| contradiction].
      destruct (oct_may_overflow true dst_ty v1); [contradiction |].
      apply IHHev; exact Hin.
    + destruct (andb (oct_ctyp_is_ptr dst_ty) (oct_ctyp_is_ptr (oct_cexp_typ e1)));
      [apply IHHev; exact Hin | contradiction].
Qed.

Lemma oct_rewrite_binop_fold_sound : forall e z1 z2 vars1 vars2 acc,
  (forall l1, In l1 vars1 -> oct_lin_holds e z1 l1) ->
  (forall l2, In l2 vars2 -> oct_lin_holds e z2 l2) ->
  (forall r, In r acc -> oct_rewritten_holds e (z1 + z2) r) ->
  forall r,
    In r (fold_left
      (fun a v1 =>
         fold_left
           (fun a2 v2 =>
              match make_pair v1.(ol_var) v2.(ol_var) with
              | None => a2
              | Some (p, sw) =>
                let ro_op := if Bool.eqb v1.(ol_sign) v2.(ol_sign) then OpAdd else OpSub in
                let ro_sign :=
                  match ro_op with
                  | OpAdd => v1.(ol_sign)
                  | OpSub => if sw then v2.(ol_sign) else v1.(ol_sign)
                  end in
                let sum := ov_add v1.(ol_coeff) v2.(ol_coeff) in
                let ro_val := if ro_sign then sum else ov_neg sum in
                mk_oct_rewritten ro_sign p.(vp_fst) p.(vp_snd) ro_op ro_val :: a2
              end)
           vars2 a)
      vars1 acc) ->
    oct_rewritten_holds e (z1 + z2) r.
Proof.
  intros e z1 z2 vars1.
  induction vars1 as [| v1 t1 IH1]; intros vars2 acc H1 H2 Hacc r Hin; simpl in Hin.
  - apply Hacc; exact Hin.
  - eapply IH1; [exact (fun l H => H1 l (or_intror H)) | exact H2 | | exact Hin].
    assert (Hv1 : oct_lin_holds e z1 v1) by (apply H1; left; reflexivity).
    clear IH1 Hin r H1 t1. revert acc Hacc.
    induction vars2 as [| v2 t2 IH2]; intros acc Hacc r Hin; simpl in Hin.
    + apply Hacc; exact Hin.
    + eapply IH2; [exact (fun l H => H2 l (or_intror H)) | | exact Hin].
      intros r0 Hin0.
      destruct (make_pair (ol_var v1) (ol_var v2)) as [[p sw] |] eqn:Ep;
      [| apply Hacc; exact Hin0].
      destruct Hin0 as [<- | Hin0]; [| apply Hacc; exact Hin0].
      pose proof (make_pair_spec _ _ _ _ Ep) as Hps.
      assert (Hv2 : oct_lin_holds e z2 v2) by (apply H2; left; reflexivity).
      destruct Hv1 as [c1 [Hc1 Hz1]].
      destruct Hv2 as [c2 [Hc2 Hz2]].
      pose proof (ov_int_contains_add _ _ _ _ Hc1 Hc2) as Hsum.
      unfold oct_rewritten_holds; simpl.
      destruct Hps as [[-> [-> Hlt]] | [-> [-> Hlt]]]; simpl; split; try exact Hlt;
      destruct (ol_sign v1), (ol_sign v2); simpl in *;
      try (exists (c1 + c2); split; [exact Hsum | lia]);
      try (exists (- (c1 + c2)); split; [apply ov_int_contains_neg; exact Hsum | lia]).
Qed.

Theorem oct_rewrite_binop_sound : forall e op e1 e2 z1 z2,
  oct_cexp_eval_int e e1 z1 ->
  oct_cexp_eval_int e e2 z2 ->
  let res := match op with OpAdd => z1 + z2 | OpSub => z1 - z2 end in
  forall r, In r (oct_rewrite_binop op e1 e2) -> oct_rewritten_holds e res r.
Proof.
  intros e op e1 e2 z1 z2 He1 He2 res r Hin.
  unfold oct_rewrite_binop in Hin.
  destruct op.
  - eapply oct_rewrite_binop_fold_sound; [| | | exact Hin].
    + apply oct_rewrite_exp_sound; exact He1.
    + apply oct_rewrite_exp_sound; exact He2.
    + intros ? [].
  - replace (z1 - z2) with (z1 + (- z2)) by lia.
    eapply oct_rewrite_binop_fold_sound; [| | | exact Hin].
    + apply oct_rewrite_exp_sound; exact He1.
    + intros l Hinl. apply in_map_iff in Hinl. destruct Hinl as [l0 [<- Hin0]].
      apply neg_lin_holds. apply oct_rewrite_exp_sound with (ce := e2); assumption.
    + intros ? [].
Qed.

Lemma oct_constraints_from_binop_sound : forall e e1 op e2 z1 z2 ov,
  oct_cexp_eval_int e e1 z1 ->
  oct_cexp_eval_int e e2 z2 ->
  let res := match op with OpAdd => z1 + z2 | OpSub => z1 - z2 end in
  ov_int_contains ov res ->
  forall c, In c (oct_constraints_from_binop e1 op e2 ov) ->
    c.(oc_x) < c.(oc_y) /\
    ov_int_contains c.(oc_val)
      (match c.(oc_op) with
       | OpAdd => e c.(oc_x) + e c.(oc_y)
       | OpSub => e c.(oc_x) - e c.(oc_y)
       end).
Proof.
  intros e e1 op e2 z1 z2 ov He1 He2 res Hov c Hin.
  unfold oct_constraints_from_binop in Hin.
  apply in_map_iff in Hin. destruct Hin as [r [<- Hinr]].
  pose proof (oct_rewrite_binop_sound e op e1 e2 z1 z2 He1 He2 r Hinr) as [Hlt [cv [Hcv Hres]]].
  simpl; split; [exact Hlt |].
      destruct (ro_sign r); simpl in *.
  - replace (match ro_op r with OpAdd => e (ro_x r) + e (ro_y r) | OpSub => e (ro_x r) - e (ro_y r) end)
      with (res + cv) by lia.
    apply ov_int_contains_add; assumption.
  - replace (match ro_op r with OpAdd => e (ro_x r) + e (ro_y r) | OpSub => e (ro_x r) - e (ro_y r) end)
      with (- res + cv) by lia.
    apply ov_int_contains_add; [apply ov_int_contains_neg; exact Hov | exact Hcv].
Qed.

Lemma oct_comparison_range_sound : forall rop x y,
  eval_rel_op_Z rop x y ->
  ov_int_contains (oct_comparison_range rop) (x - y).
Proof.
  intros [] x y Hrel; simpl in *.
  - exists (IvalSpec.inject_range None (Some (-1))).
    split; [reflexivity | split; [apply IvalSpec.inject_range_wf; exact I |]].
    apply IvalSpec.inject_range_sound; simpl; split; [exact I | lia].
  - exists (IvalSpec.inject_range None (Some 0)).
    split; [reflexivity | split; [apply IvalSpec.inject_range_wf; exact I |]].
    apply IvalSpec.inject_range_sound; simpl; split; [exact I | lia].
  - exists (IvalSpec.inject_range (Some 1) None).
    split; [reflexivity | split; [apply IvalSpec.inject_range_wf; exact I |]].
    apply IvalSpec.inject_range_sound; simpl; split; [lia | exact I].
  - exists (IvalSpec.inject_range (Some 0) None).
    split; [reflexivity | split; [apply IvalSpec.inject_range_wf; exact I |]].
    apply IvalSpec.inject_range_sound; simpl; split; [lia | exact I].
  - exists (IvalSpec.inject_singleton 0).
    split; [reflexivity | split; [apply IvalSpec.inject_singleton_wf |]].
    apply IvalSpec.inject_singleton_sound; lia.
  - exists IvalSpec.top.
    split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]].
Qed.

Lemma invert_rel_op_not : forall rop x y,
  ~ eval_rel_op_Z rop x y -> eval_rel_op_Z (invert_rel_op rop) x y.
Proof.
  intros [] x y H; simpl in *; lia.
Qed.

Theorem oct_make_octagons_sound : forall e ce z ov,
  oct_cexp_eval_int e ce z ->
  ov_int_contains ov z ->
  forall c, In c (oct_make_octagons ce ov) ->
    c.(oc_x) < c.(oc_y) /\
    ov_int_contains c.(oc_val)
      (match c.(oc_op) with
       | OpAdd => e c.(oc_x) + e c.(oc_y)
       | OpSub => e c.(oc_x) - e c.(oc_y)
       end).
Proof.
  intros e ce z ov Hev Hov c Hin.
  inversion Hev; subst; unfold oct_make_octagons in Hin; try contradiction.
  - (* PlusA / MinusA *)
    destruct H as [[-> ->] | [-> ->]]; simpl in Hin;
    destruct (oct_binop_guard ty _ e1 e2); try contradiction.
    + eapply oct_constraints_from_binop_sound with (op := OpAdd); [exact H2 | exact H3 | exact Hov | exact Hin].
    + eapply oct_constraints_from_binop_sound with (op := OpSub); [exact H2 | exact H3 | exact Hov | exact Hin].
  - (* PlusPI / MinusPI: only sound for unscaled binop when sz = 1 *)
    destruct H as [[-> ->] | [-> ->]]; simpl in Hin;
    destruct (Z.eqb_spec sz 1) as [-> | Hne]; simpl in Hin; try contradiction;
    destruct (oct_binop_guard ty _ e1 e2); try contradiction.
    + subst res. replace (z1 + 1 * z2) with (z1 + z2) in Hov by lia.
      eapply oct_constraints_from_binop_sound with (op := OpAdd); [exact H1 | exact H2 | exact Hov | exact Hin].
    + subst res. replace (z1 - 1 * z2) with (z1 - z2) in Hov by lia.
      eapply oct_constraints_from_binop_sound with (op := OpSub); [exact H1 | exact H2 | exact Hov | exact Hin].
  - (* MinusPP (#10 scaled!) *)
    destruct (Z.ltb_spec 0 sz); [| contradiction].
    eapply oct_constraints_from_binop_sound with (e1 := e1) (op := OpSub) (e2 := e2);
      [exact H0 | exact H1 | | exact Hin].
    rewrite H2. apply ov_int_contains_scale; exact Hov.
  - (* OBCmp *)
    destruct (negb (oct_ctyp_is_int_or_ptr (oct_cexp_typ e1))); [contradiction |].
    destruct (andb (ov_contains_zero_int ov)
                   (negb (ov_is_included ov (ov_singleton_int 0)))) eqn:Eamb;
      [contradiction |].
    destruct (ov_is_included ov (ov_singleton_int 0)) eqn:Eisz.
    + assert (Hz0 : z = 0).
      { destruct Hov as [t [-> [Hwf Hg]]].
        pose proof (ov_is_included_sound_int t (IvalSpec.inject_singleton 0) Hwf (IvalSpec.inject_singleton_wf 0) Eisz z Hg) as Hs.
        apply ov_singleton_int_sound in Hs. exact Hs. }
      subst z.
      destruct H1 as [[Hcontra _] | [_ Hnrel]]; [lia |].
      pose proof (invert_rel_op_not rop z1 z2 Hnrel) as Hinv.
      destruct (invert_rel_op rop) eqn:Einv; try contradiction;
      (eapply oct_constraints_from_binop_sound with (e1 := e1) (op := OpSub) (e2 := e2);
        [exact H | exact H0 | apply oct_comparison_range_sound; exact Hinv | exact Hin]).
    + assert (Hzne : z <> 0).
      { intro Hz0; subst z.
        simpl in Eamb; rewrite andb_true_r in Eamb.
        destruct Hov as [t [-> [Hwf Hg]]].
        assert (Hhas0 : ov_contains_zero_int (OVInt t) = true).
        { unfold ov_contains_zero_int.
          destruct Hg as [Hmn [Hmx Hmod]].
          destruct Hwf as [_ [Hmpos Hrem]].
          repeat rewrite andb_true_iff. repeat split.
          - destruct (IvalSpec.min t) as [mn |]; [rewrite Z.leb_le; exact Hmn | reflexivity].
          - destruct (IvalSpec.max t) as [mx |]; [rewrite Z.leb_le; exact Hmx | reflexivity].
          - apply Z.eqb_eq. rewrite Z.mod_0_l in Hmod by lia. symmetry; exact Hmod. }
        rewrite Hhas0 in Eamb; discriminate. }
      destruct H1 as [[_ Hrel] | [Hcontra _]]; [| contradiction].
      destruct rop; try contradiction;
      (eapply oct_constraints_from_binop_sound with (e1 := e1) (op := OpSub) (e2 := e2);
        [exact H | exact H0 | apply oct_comparison_range_sound; exact Hrel | exact Hin]).
Qed.

(** ========================================================================= *)
(** 8. Forward evaluation, #9 assignment, and #32 recursive finalize proofs   *)
(** ========================================================================= *)

Lemma oct_eval_rewritten_sound : forall st e z r ov,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  oct_rewritten_holds e z r ->
  oct_eval_rewritten st r = Some ov ->
  ov_int_contains ov (if r.(ro_sign) then z else - z).
Proof.
  intros st e z r ov Hwf Hint Hgam [Hlt [cv [Hcv Hz]]] Hev.
  unfold oct_eval_rewritten in Hev.
  destruct (make_pair (ro_x r) (ro_y r)) as [[p sw] |] eqn:Ep; [| discriminate].
  destruct (oct_find p st) as [d |] eqn:Efind; [| discriminate].
  destruct (ov_is_top _) eqn:Etop; [discriminate |].
  inversion Hev; subst ov; clear Hev.
  pose proof (make_pair_spec _ _ _ _ Ep) as Hps.
  destruct Hps as [[-> [-> _]] | [-> [-> Hcontra]]]; [| lia].
  simpl in *.
  destruct Hgam as [Hocts _].
  pose proof (Hocts (mk_pair (ro_x r) (ro_y r)) d Efind) as Hgd.
  destruct (wf_oct_find_inv st (mk_pair (ro_x r) (ro_y r)) d Hwf Efind) as [_ [Hd_wf _]].
  pose proof (oct_find_int_only (mk_pair (ro_x r) (ro_y r)) d st Hint Efind) as Hd_int.
  unfold wf_diamond in Hd_wf; destruct Hd_wf as [Hwf_k [Hwf_add Hwf_sub]].
  unfold gamma_diamond_int in Hgd.
  destruct d as [[ta | fa] [ts | fs]]; simpl in *; try contradiction.
  destruct Hgd as [Hgd_add Hgd_sub].
  destruct (ro_op r).
  - assert (Hov_a : ov_int_contains (OVInt ta) (e (ro_x r) + e (ro_y r))).
    { exists ta; split; [reflexivity | split; assumption]. }
    simpl in Hz.
    replace (if ro_sign r then z else - z) with ((e (ro_x r) + e (ro_y r)) - cv)
      by (destruct (ro_sign r); lia).
    apply (ov_int_contains_sub (OVInt ta) (ro_val r) _ _ Hov_a Hcv).
  - assert (Hov_s : ov_int_contains (OVInt ts) (e (ro_x r) - e (ro_y r))).
    { exists ts; split; [reflexivity | split; assumption]. }
    simpl in Hz.
    replace (if ro_sign r then z else - z) with ((e (ro_x r) - e (ro_y r)) - cv)
      by (destruct (ro_sign r); lia).
    apply (ov_int_contains_sub (OVInt ts) (ro_val r) _ _ Hov_s Hcv).
Qed.

Lemma ov_narrow_int_contains : forall v1 v2 z,
  ov_int_contains v1 z -> ov_int_contains v2 z ->
  exists vn, ov_narrow v1 v2 = OVal vn /\ ov_int_contains vn z.
Proof.
  intros v1 v2 z [t1 [-> [Hwf1 Hg1]]] [t2 [-> [Hwf2 Hg2]]].
  pose proof (IvalLattice.narrow_sound t1 t2 Hwf1 Hwf2 z Hg1 Hg2) as [tn [Hnar Hgn]].
  unfold ov_narrow. rewrite Hnar.
  exists (OVInt tn). split; [reflexivity |].
  exists tn; split; [reflexivity | split; [| exact Hgn]].
  apply (ov_narrow_wf (OVInt t1) (OVInt t2) (OVInt tn) Hwf1 Hwf2).
  unfold ov_narrow; rewrite Hnar; reflexivity.
Qed.

Lemma ov_int_contains_top : forall z, ov_int_contains (ov_top VKInt) z.
Proof.
  intro z. exists IvalSpec.top.
  split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound]].
Qed.

Lemma ov_int_contains_singleton : forall z, ov_int_contains (ov_singleton_int z) z.
Proof.
  intro z. exists (IvalSpec.inject_singleton z).
  split; [reflexivity | split; [apply IvalSpec.inject_singleton_wf | apply IvalSpec.inject_singleton_sound; reflexivity]].
Qed.

Lemma oct_eval_rewritten_list_sound : forall st e z rs cur,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  (forall r, In r rs -> oct_rewritten_holds e z r) ->
  ov_int_contains cur z ->
  exists ov,
    fold_left
      (fun acc r =>
         match acc with
         | OBot => OBot
         | OVal c =>
           match oct_eval_rewritten st r with
           | None => OVal c
           | Some ov =>
             let ov' := if r.(ro_sign) then ov else ov_neg ov in
             ov_narrow c ov'
           end
         end)
      rs (OVal cur) = OVal ov /\
    ov_int_contains ov z.
Proof.
  intros st e z rs.
  induction rs as [| r tl IH]; intros cur Hwf Hint Hgam Hrs Hcur; simpl.
  - exists cur; split; [reflexivity | exact Hcur].
  - assert (Hr : oct_rewritten_holds e z r) by (apply Hrs; left; reflexivity).
    destruct (oct_eval_rewritten st r) as [ov |] eqn:Eev.
    + pose proof (oct_eval_rewritten_sound st e z r ov Hwf Hint Hgam Hr Eev) as Hov.
      assert (Hov' : ov_int_contains (if ro_sign r then ov else ov_neg ov) z).
      { destruct (ro_sign r); [exact Hov |].
        replace z with (- (- z)) by lia.
        apply ov_int_contains_neg; exact Hov. }
      pose proof (ov_narrow_int_contains cur _ z Hcur Hov') as [vn [Hnar Hgn]].
      rewrite Hnar.
      apply IH; try assumption.
      intros r0 Hin0; apply Hrs; right; exact Hin0.
    + apply IH; try assumption.
      intros r0 Hin0; apply Hrs; right; exact Hin0.
Qed.

Lemma oct_eval_rewritten_list_top_sound : forall st e z rs,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  (forall r, In r rs -> oct_rewritten_holds e z r) ->
  exists ov, oct_eval_rewritten_list st VKInt rs = OVal ov /\ ov_int_contains ov z.
Proof.
  intros st e z rs Hwf Hint Hgam Hrs.
  apply (oct_eval_rewritten_list_sound st e z rs (ov_top VKInt) Hwf Hint Hgam Hrs (ov_int_contains_top z)).
Qed.

Theorem oct_eval_cexp_sound : forall st e ce z res,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  oct_cexp_eval_int e ce z ->
  oct_eval_cexp st ce = Some res ->
  exists ov, res = OVal ov /\ ov_int_contains ov z.
Proof.
  intros st e ce z res Hwf Hint Hgam Hev Hres.
  inversion Hev; subst; unfold oct_eval_cexp in Hres; cbv beta iota in Hres; try discriminate.
  - (* PlusA / MinusA *)
    destruct H as [[-> ->] | [-> ->]]; cbv zeta in Hres; rewrite H1 in Hres.
    + (* PlusA VKInt *)
      pose proof (oct_eval_rewritten_list_top_sound st e (z1 + z2)
                    (oct_rewrite_binop OpAdd e1 e2) Hwf Hint Hgam
                    (oct_rewrite_binop_sound e OpAdd e1 e2 z1 z2 H2 H3)) as [ov1 [Heq_l Hov]].
      rewrite Heq_l in Hres.
      destruct (ov_is_top ov1); [discriminate |].
      assert (Hov2 : ov_int_contains
                       (match oct_cexp_val e1, oct_cexp_val e2 with
                        | Some v1, Some v2 => ov_apply OpAdd v1 v2
                        | _, _ => ov_top VKInt
                        end) (z1 + z2)).
      { destruct (oct_cexp_val e1) as [v1 |] eqn:E1;
        destruct (oct_cexp_val e2) as [v2 |] eqn:E2;
        try apply ov_int_contains_top.
        apply ov_int_contains_add; [eapply oct_cexp_eval_val; eassumption | eapply oct_cexp_eval_val; eassumption]. }
      pose proof (ov_narrow_int_contains ov1 _ (z1 + z2) Hov Hov2) as [vn [Hnar Hgn]].
      rewrite Hnar in Hres.
      destruct (oct_may_overflow false ty vn); [discriminate |].
      inversion Hres; subst.
      exists vn; split; [reflexivity | exact Hgn].
    + (* MinusA VKInt *)
      pose proof (oct_eval_rewritten_list_top_sound st e (z1 - z2)
                    (oct_rewrite_binop OpSub e1 e2) Hwf Hint Hgam
                    (oct_rewrite_binop_sound e OpSub e1 e2 z1 z2 H2 H3)) as [ov1 [Heq_l Hov]].
      rewrite Heq_l in Hres.
      destruct (ov_is_top ov1); [discriminate |].
      assert (Hov2 : ov_int_contains
                       (match oct_cexp_val e1, oct_cexp_val e2 with
                        | Some v1, Some v2 => ov_apply OpSub v1 v2
                        | _, _ => ov_top VKInt
                        end) (z1 - z2)).
      { destruct (oct_cexp_val e1) as [v1 |] eqn:E1;
        destruct (oct_cexp_val e2) as [v2 |] eqn:E2;
        try apply ov_int_contains_top.
        apply ov_int_contains_sub; [eapply oct_cexp_eval_val; eassumption | eapply oct_cexp_eval_val; eassumption]. }
      pose proof (ov_narrow_int_contains ov1 _ (z1 - z2) Hov Hov2) as [vn [Hnar Hgn]].
      rewrite Hnar in Hres.
      destruct (oct_may_overflow false ty vn); [discriminate |].
      inversion Hres; subst.
      exists vn; split; [reflexivity | exact Hgn].
  - (* PlusPI / MinusPI *)
    destruct H as [[-> _] | [-> _]]; discriminate.
  - (* OBCmp *)
    destruct (oct_ctyp_is_int_or_ptr (oct_cexp_typ e1)) eqn:Eip;
      [| simpl (negb false) in Hres; discriminate].
    assert (Hk : oct_ctyp_kind (oct_cexp_typ e1) = VKInt).
    { destruct (oct_cexp_typ e1); simpl in *; try reflexivity; discriminate. }
    rewrite Hk in Hres. simpl (negb true) in Hres.
    assert (Hfallback :
      forall r',
        match oct_eval_rewritten_list st VKInt (oct_rewrite_binop OpSub e1 e2) with
        | OBot => Some OBot
        | OVal diff =>
          if ov_is_top diff then None
          else
            match rop with
            | RNe =>
              let z0 := ov_singleton_int 0 in
              if ov_is_included diff z0 then Some (OVal (ov_singleton_int 0))
              else match ov_narrow diff z0 with OBot => Some (OVal (ov_singleton_int 1)) | OVal _ => None end
            | _ =>
              let rng := oct_comparison_range rop in
              if ov_is_included diff rng then Some (OVal (ov_singleton_int 1))
              else match ov_narrow diff rng with OBot => Some (OVal (ov_singleton_int 0)) | OVal _ => None end
            end
        end = Some r' ->
        exists ov, r' = OVal ov /\ ov_int_contains ov z).
    { intros r' Hfb.
      pose proof (oct_eval_rewritten_list_top_sound st e (z1 - z2)
                    (oct_rewrite_binop OpSub e1 e2) Hwf Hint Hgam
                    (oct_rewrite_binop_sound e OpSub e1 e2 z1 z2 H H0)) as [diff [Heq_l Hdiff]].
      rewrite Heq_l in Hfb.
      destruct (ov_is_top diff); [discriminate |].
      destruct Hdiff as [td [-> [Hwfd Hgd]]].
      assert (Hinc_rel : forall r0, r0 <> RNe ->
        ov_is_included (OVInt td) (oct_comparison_range r0) = true ->
        eval_rel_op_Z r0 z1 z2).
      { intros [] Hne Hinc; [| | | | | contradiction]; unfold oct_comparison_range in Hinc.
        - pose proof (ov_is_included_sound_int td _ Hwfd (ov_range_int_wf None (Some (-1)) I) Hinc (z1 - z2) Hgd) as Hs.
          apply ov_range_int_sound in Hs; simpl in *; lia.
        - pose proof (ov_is_included_sound_int td _ Hwfd (ov_range_int_wf None (Some 0) I) Hinc (z1 - z2) Hgd) as Hs.
          apply ov_range_int_sound in Hs; simpl in *; lia.
        - pose proof (ov_is_included_sound_int td _ Hwfd (ov_range_int_wf (Some 1) None I) Hinc (z1 - z2) Hgd) as Hs.
          apply ov_range_int_sound in Hs; simpl in *; lia.
        - pose proof (ov_is_included_sound_int td _ Hwfd (ov_range_int_wf (Some 0) None I) Hinc (z1 - z2) Hgd) as Hs.
          apply ov_range_int_sound in Hs; simpl in *; lia.
        - pose proof (ov_is_included_sound_int td _ Hwfd (ov_singleton_int_wf 0) Hinc (z1 - z2) Hgd) as Hs.
          apply ov_singleton_int_sound in Hs; simpl; lia. }
      assert (Hnon_ne : forall r0, r0 <> RNe ->
        (if ov_is_included (OVInt td) (oct_comparison_range r0)
         then Some (OVal (ov_singleton_int 1))
         else match ov_narrow (OVInt td) (oct_comparison_range r0) with
              | OBot => Some (OVal (ov_singleton_int 0))
              | OVal _ => None
              end) = Some r' ->
        ((z = 1 /\ eval_rel_op_Z r0 z1 z2) \/ (z = 0 /\ ~ eval_rel_op_Z r0 z1 z2)) ->
        exists ov, r' = OVal ov /\ ov_int_contains ov z).
      { intros r0 Hne Hc Hzr.
        destruct (ov_is_included (OVInt td) (oct_comparison_range r0)) eqn:Einc.
        - inversion Hc; subst.
          pose proof (Hinc_rel r0 Hne Einc) as Hrel.
          destruct Hzr as [[-> _] | [_ Hn]]; [| contradiction].
          exists (ov_singleton_int 1); split; [reflexivity | apply ov_int_contains_singleton].
        - destruct (ov_narrow (OVInt td) (oct_comparison_range r0)) eqn:Enar; [| discriminate].
          inversion Hc; subst.
          assert (Hnrel : ~ eval_rel_op_Z r0 z1 z2).
          { intro Hrel.
            pose proof (ov_narrow_int_contains (OVInt td) _ (z1 - z2)
              (ex_intro _ td (conj eq_refl (conj Hwfd Hgd)))
              (oct_comparison_range_sound r0 z1 z2 Hrel)) as [vn [Hvn _]].
            rewrite Hvn in Enar; discriminate. }
          destruct Hzr as [[_ Hr] | [-> _]]; [contradiction |].
          exists (ov_singleton_int 0); split; [reflexivity | apply ov_int_contains_singleton]. }
      destruct rop; cbv zeta in Hfb;
        [ exact (Hnon_ne RLt ltac:(discriminate) Hfb H1)
        | exact (Hnon_ne RLe ltac:(discriminate) Hfb H1)
        | exact (Hnon_ne RGt ltac:(discriminate) Hfb H1)
        | exact (Hnon_ne RGe ltac:(discriminate) Hfb H1)
        | exact (Hnon_ne REq ltac:(discriminate) Hfb H1)
        | ].
      (* RNe *)
      destruct (ov_is_included (OVInt td) (ov_singleton_int 0)) eqn:Einc.
      - inversion Hfb; subst.
        pose proof (ov_is_included_sound_int td (IvalSpec.inject_singleton 0) Hwfd (IvalSpec.inject_singleton_wf 0) Einc (z1 - z2) Hgd) as Hz0.
        apply ov_singleton_int_sound in Hz0.
        destruct H1 as [[_ Hne] | [-> _]]; [simpl in Hne; lia |].
        exists (ov_singleton_int 0); split; [reflexivity | apply ov_int_contains_singleton].
      - destruct (ov_narrow (OVInt td) (ov_singleton_int 0)) eqn:Enar; [| discriminate].
        inversion Hfb; subst.
        assert (Hne : z1 <> z2).
        { intro Heq.
          assert (Hg0 : ov_int_contains (ov_singleton_int 0) (z1 - z2))
            by (replace (z1 - z2) with 0 by lia; apply ov_int_contains_singleton).
          pose proof (ov_narrow_int_contains (OVInt td) _ (z1 - z2)
            (ex_intro _ td (conj eq_refl (conj Hwfd Hgd))) Hg0) as [vn [Hvn _]].
          rewrite Hvn in Enar; discriminate. }
        destruct H1 as [[-> _] | [_ Hn]]; [| simpl in Hn; contradiction].
        exists (ov_singleton_int 1); split; [reflexivity | apply ov_int_contains_singleton]. }
    destruct e1 as [| v1 off1 ov1 ty1 | | |]; try (apply Hfallback; exact Hres).
    destruct e2 as [| v2 off2 ov2 ty2 | | |]; try (apply Hfallback; exact Hres).
    cbv zeta in Hres.
    destruct (andb (ov_is_zero_int off1) (ov_is_zero_int off2)) eqn:Ezz; [| apply Hfallback; exact Hres].
    rewrite andb_true_iff in Ezz. destruct Ezz as [Ez1 Ez2].
    assert (Hoz : forall v z0, ov_is_zero_int v = true -> ov_int_contains v z0 -> z0 = 0).
    { intros v z0 Hiz [t [-> [Hwft Hgt]]].
      unfold ov_is_zero_int in Hiz. rewrite andb_true_iff in Hiz. destruct Hiz as [Hinc _].
      pose proof (ov_is_included_sound_int t (IvalSpec.inject_singleton 0) Hwft (IvalSpec.inject_singleton_wf 0) Hinc z0 Hgt) as Hz0.
      apply ov_singleton_int_sound in Hz0. exact Hz0. }
    inversion H as [| ? ? ? ? off_z1 Hoff1 _ | | | | | |]; subst.
    inversion H0 as [| ? ? ? ? off_z2 Hoff2 _ | | | | | |]; subst.
    pose proof (Hoz _ _ Ez1 Hoff1) as ->.
    pose proof (Hoz _ _ Ez2 Hoff2) as ->.
    replace (e v1 + 0) with (e v1) in H1 by lia.
    replace (e v2 + 0) with (e v2) in H1 by lia.
    pose proof (oct_eval_cmp_sound_discrete rop v1 v2 st e Hwf Hint Hgam) as [Htr Hfl].
    destruct (oct_eval_cmp rop v1 v2 VKInt st) eqn:Ecmp.
    + inversion Hres; subst.
      specialize (Htr eq_refl).
      destruct H1 as [[-> _] | [_ Hn]]; [| contradiction].
      exists (ov_singleton_int 1); split; [reflexivity | apply ov_int_contains_singleton].
    + inversion Hres; subst.
      specialize (Hfl eq_refl).
      destruct H1 as [[_ Hr] | [-> _]]; [contradiction |].
      exists (ov_singleton_int 0); split; [reflexivity | apply ov_int_contains_singleton].
    + apply Hfallback; exact Hres.
Qed.

(** Well-formedness and soundness of [#9] assignment and [#32] recursive finalization. *)

Lemma oct_ext_remove_var_hc_core_wf : forall hc v s,
  wf_oct_hc_hooks hc ->
  wf_oct s.(oes_core) -> wf_oct (oct_ext_remove_var_hc hc v s).(oes_core).
Proof.
  intros hc v s Hhc Hwf.
  unfold oct_ext_remove_var_hc.
  destruct (pt_find v (oes_vdeps s)) as [d|]; [destruct (rev_remove_vdep_hc hc d (oes_rev s) (oes_top_deps s)) |];
    cbn [oes_core]; apply oct_forget_var_hc_wf; assumption.
Qed.

Lemma oct_ext_remove_var_hc_core_sound : forall hc v s e,
  wf_oct_hc_hooks hc ->
  wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  gamma_oct_int (oct_ext_remove_var_hc hc v s).(oes_core) e.
Proof.
  intros hc v s e Hhc Hwf Hgam.
  assert (Hfg : gamma_oct_int (oct_forget_var_hc hc v s.(oes_core)) e).
  { pose proof (oct_forget_var_hc_sound_discrete hc v s.(oes_core) e (e v) Hhc Hwf Hgam) as Hf.
    destruct Hf as [Ho Hi]. split.
    - intros p dm Hfind. specialize (Ho p dm Hfind).
      destruct (Z.eqb_spec (vp_fst p) v) as [-> | _];
      destruct (Z.eqb_spec (vp_snd p) v) as [-> | _]; exact Ho.
    - intros w ov Hfind. specialize (Hi w ov Hfind).
      destruct (Z.eqb_spec w v) as [-> | _]; exact Hi. }
  unfold oct_ext_remove_var_hc.
  destruct (pt_find v (oes_vdeps s)) as [d|]; [destruct (rev_remove_vdep_hc hc d (oes_rev s) (oes_top_deps s)) |];
    cbn [oes_core]; exact Hfg.
Qed.

Lemma pt_fold_inv : forall {V A : Type} (P : A -> Prop) (f : Z -> V -> A -> A) (t : ptree V) (acc : A),
  (forall k v a, P a -> P (f k v a)) ->
  P acc ->
  P (pt_fold f t acc).
Proof.
  intros V A P f t. induction t as [| k v | p b l IHl r IHr]; intros acc Hstep Hacc; simpl.
  - exact Hacc.
  - apply Hstep; exact Hacc.
  - apply IHr; [exact Hstep | apply IHl; assumption].
Qed.

Lemma ps_fold_inv : forall {A : Type} (P : A -> Prop) (f : Z -> A -> A) (s : pset) (acc : A),
  (forall k a, P a -> P (f k a)) ->
  P acc ->
  P (ps_fold f s acc).
Proof.
  intros A P f s acc Hstep Hacc.
  unfold ps_fold. apply pt_fold_inv; [intros k _ a Ha; apply Hstep; exact Ha | exact Hacc].
Qed.

Theorem oct_assign_cexp_hc_self_indirect_guard_sound :
  forall hc saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v,
  wf_oct_hc_hooks hc ->
  wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  omz_intersects_hc hc lhs_data lhs_indirect = true ->
  exists s',
    oct_assign_cexp_hc hc saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s = OVal s' /\
    wf_oct s'.(oes_core) /\
    gamma_oct_int s'.(oes_core) (env_update_Z e lhs_var new_v) /\
    itv_find lhs_var s'.(oes_core) = None /\
    (forall p, (vp_fst p = lhs_var \/ vp_snd p = lhs_var) -> oct_find p s'.(oes_core) = None).
Proof.
  intros hc saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v Hhc Hwf Hgam Hinter.
  unfold oct_assign_cexp_hc. rewrite Hinter.
  set (s0 := mk_oct_ext_state (oes_core s)
               (if omz_is_included_hc hc lhs_data (oes_modified s) then oes_modified s else omz_join_hc hc (oes_modified s) lhs_data)
               (oes_vdeps s) (oes_rev s) (oes_top_deps s)).
  set (s1 := match lhs_data with
             | OMZTop =>
                 pt_fold
                   (fun v d acc =>
                      if negb (Z.eqb v lhs_var) && vdep_intersects_mzone_hc hc d lhs_data
                      then oct_ext_remove_var_hc hc v acc
                      else acc)
                   (oes_vdeps s0) s0
             | OMZMap zm =>
                 if pt_is_empty zm then s0
                 else
                   ps_fold
                     (fun v acc =>
                        if Z.eqb v lhs_var then acc
                        else match pt_find v (oes_vdeps acc) with
                             | Some d => if vdep_intersects_mzone_hc hc d lhs_data
                                         then oct_ext_remove_var_hc hc v acc else acc
                             | None => acc
                             end)
                     (rev_candidates_for_shape hc zm s0) s0
             end).
  assert (Hs1 : wf_oct s1.(oes_core) /\ gamma_oct_int s1.(oes_core) e).
  { subst s1.
    destruct lhs_data as [| zm].
    - apply (pt_fold_inv (fun a => wf_oct a.(oes_core) /\ gamma_oct_int a.(oes_core) e)).
      + intros v d acc [Hwfa Hga].
        destruct (negb (Z.eqb v lhs_var) && vdep_intersects_mzone_hc hc d OMZTop); [| split; assumption].
        split; [apply oct_ext_remove_var_hc_core_wf; assumption | apply oct_ext_remove_var_hc_core_sound; assumption].
      + split; assumption.
    - destruct (pt_is_empty zm); [split; assumption |].
      apply (ps_fold_inv (fun a => wf_oct a.(oes_core) /\ gamma_oct_int a.(oes_core) e)).
      + intros v acc [Hwfa Hga].
        destruct (Z.eqb v lhs_var); [split; assumption |].
        destruct (pt_find v (oes_vdeps acc)) as [d|]; [| split; assumption].
        destruct (vdep_intersects_mzone_hc hc d (OMZMap zm)); [| split; assumption].
        split; [apply oct_ext_remove_var_hc_core_wf; assumption | apply oct_ext_remove_var_hc_core_sound; assumption].
      + split; assumption. }
  destruct Hs1 as [Hwf1 Hgam1].
  destruct (oct_forget_var_hc_spec hc lhs_var s1.(oes_core) Hhc Hwf1) as [Hwf_f [Hfo [Hfi _]]].
  assert (Hcore_eq : (oct_ext_remove_var_hc hc lhs_var s1).(oes_core) = oct_forget_var_hc hc lhs_var s1.(oes_core)).
  { unfold oct_ext_remove_var_hc.
    destruct (pt_find lhs_var (oes_vdeps s1)) as [d|]; [destruct (rev_remove_vdep_hc hc d (oes_rev s1) (oes_top_deps s1)) |];
      reflexivity. }
  eexists; split; [reflexivity | split; [| split; [| split]]].
  - rewrite Hcore_eq. exact Hwf_f.
  - rewrite Hcore_eq. apply oct_forget_var_hc_sound_discrete; assumption.
  - rewrite Hcore_eq, Hfi, Z.eqb_refl. reflexivity.
  - intros p Hp. rewrite Hcore_eq, Hfo.
    destruct Hp as [Hp | Hp]; rewrite Hp, Z.eqb_refl; [reflexivity | rewrite orb_true_r; reflexivity].
Qed.

Theorem oct_assign_cexp_self_indirect_guard_sound :
  forall saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v,
  wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  omz_intersects lhs_data lhs_indirect = true ->
  exists s',
    oct_assign_cexp saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s = OVal s' /\
    wf_oct s'.(oes_core) /\
    gamma_oct_int s'.(oes_core) (env_update_Z e lhs_var new_v) /\
    itv_find lhs_var s'.(oes_core) = None /\
    (forall p, (vp_fst p = lhs_var \/ vp_snd p = lhs_var) -> oct_find p s'.(oes_core) = None).
Proof.
  intros saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v.
  apply oct_assign_cexp_hc_self_indirect_guard_sound. exact oct_hc_default_wf.
Qed.

Theorem oct_revert_recursion_mzone_hc_sound : forall hc subst z copy_z orig_z b bit,
  wf_oct_hc_hooks hc ->
  omz_wf z ->
  (forall p, In p subst -> omz_wf (fst p) /\ omz_wf (snd p)) ->
  In (copy_z, orig_z) subst ->
  omz_intersects_hc hc z copy_z = true ->
  omz_mem b bit orig_z ->
  omz_mem b bit (oct_revert_recursion_mzone_hc hc subst z).
Proof.
  intros hc subst z copy_z orig_z b bit Hhc Hwz Hws Hin Hinter Hmem.
  unfold oct_revert_recursion_mzone_hc.
  destruct z as [| m]; [exact I |].
  assert (Hgen : forall l acc,
    omz_wf acc ->
    (forall p, In p l -> omz_wf (fst p) /\ omz_wf (snd p)) ->
    (omz_mem b bit acc \/ In (copy_z, orig_z) l) ->
    omz_mem b bit (fold_left (fun a p => if omz_intersects_hc hc (OMZMap m) (fst p) then omz_join_hc hc a (snd p) else a) l acc)).
  { induction l as [| [cz oz] tl IH]; intros acc Hwa Hwl [Hacc | Hinl].
    - exact Hacc.
    - inversion Hinl.
    - change (omz_mem b bit
        (fold_left (fun a p => if omz_intersects_hc hc (OMZMap m) (fst p) then omz_join_hc hc a (snd p) else a)
           tl (if omz_intersects_hc hc (OMZMap m) cz then omz_join_hc hc acc oz else acc))).
      apply IH.
      + destruct (omz_intersects_hc hc (OMZMap m) cz); [apply omz_join_hc_wf; [exact Hhc | exact Hwa | apply (Hwl (cz, oz) (or_introl eq_refl))] | exact Hwa].
      + intros p Hp; apply Hwl; right; exact Hp.
      + left. destruct (omz_intersects_hc hc (OMZMap m) cz); [| exact Hacc].
        apply omz_join_hc_sound; [exact Hhc | exact Hwa | apply (Hwl (cz, oz) (or_introl eq_refl)) | left; exact Hacc].
    - change (omz_mem b bit
        (fold_left (fun a p => if omz_intersects_hc hc (OMZMap m) (fst p) then omz_join_hc hc a (snd p) else a)
           tl (if omz_intersects_hc hc (OMZMap m) cz then omz_join_hc hc acc oz else acc))).
      destruct Hinl as [Heq | Htl].
      + inversion Heq; subst cz oz. rewrite Hinter.
        apply IH.
        * apply omz_join_hc_wf; [exact Hhc | exact Hwa | apply (Hwl (copy_z, orig_z) (or_introl eq_refl))].
        * intros p Hp; apply Hwl; right; exact Hp.
        * left. apply omz_join_hc_sound; [exact Hhc | exact Hwa | apply (Hwl (copy_z, orig_z) (or_introl eq_refl)) | right; exact Hmem].
      + apply IH.
        * destruct (omz_intersects_hc hc (OMZMap m) cz); [apply omz_join_hc_wf; [exact Hhc | exact Hwa | apply (Hwl (cz, oz) (or_introl eq_refl))] | exact Hwa].
        * intros p Hp; apply Hwl; right; exact Hp.
        * right; exact Htl. }
  apply Hgen; [exact Hwz | exact Hws | right; exact Hin].
Qed.

Theorem oct_revert_recursion_mzone_sound : forall subst z copy_z orig_z b bit,
  omz_wf z ->
  (forall p, In p subst -> omz_wf (fst p) /\ omz_wf (snd p)) ->
  In (copy_z, orig_z) subst ->
  omz_intersects z copy_z = true ->
  omz_mem b bit orig_z ->
  omz_mem b bit (oct_revert_recursion_mzone subst z).
Proof.
  intros subst z copy_z orig_z b bit. apply oct_revert_recursion_mzone_hc_sound. exact oct_hc_default_wf.
Qed.

Lemma oct_ext_kill_mzone_hc_core_wf : forall hc z s,
  wf_oct_hc_hooks hc -> wf_oct s.(oes_core) -> wf_oct (oct_ext_kill_mzone_hc hc z s).(oes_core).
Proof.
  intros hc [| zm] s Hhc Hwf; unfold oct_ext_kill_mzone_hc; [apply oct_top_wf |].
  destruct (pt_is_empty zm); [exact Hwf |].
  cbn [oes_core].
  apply (ps_fold_inv (fun a => wf_oct a.(oes_core))); [| exact Hwf].
  intros v acc Hwfa.
  destruct (pt_find v (oes_vdeps acc)) as [d|]; [| exact Hwfa].
  destruct (vdep_intersects_mzone_hc hc d (OMZMap zm)); [apply oct_ext_remove_var_hc_core_wf; assumption | exact Hwfa].
Qed.

Lemma oct_ext_kill_mzone_hc_core_sound : forall hc z s e,
  wf_oct_hc_hooks hc -> wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  gamma_oct_int (oct_ext_kill_mzone_hc hc z s).(oes_core) e.
Proof.
  intros hc [| zm] s e Hhc Hwf Hgam; unfold oct_ext_kill_mzone_hc; [apply oct_top_sound_discrete |].
  destruct (pt_is_empty zm); [exact Hgam |].
  cbn [oes_core].
  refine (proj2 (ps_fold_inv (fun a => wf_oct a.(oes_core) /\ gamma_oct_int a.(oes_core) e)
                  _ _ s _ (conj Hwf Hgam))).
  intros v acc [Hwfa Hga].
  destruct (pt_find v (oes_vdeps acc)) as [d|]; [| split; assumption].
  destruct (vdep_intersects_mzone_hc hc d (OMZMap zm)); [| split; assumption].
  split; [apply oct_ext_remove_var_hc_core_wf; assumption | apply oct_ext_remove_var_hc_core_sound; assumption].
Qed.

Theorem oct_finalize_recursive_hc_wf : forall hc intra subst pre post,
  wf_oct_hc_hooks hc ->
  wf_oct pre.(oes_core) ->
  wf_oct post.(oes_core) ->
  wf_oct (oct_finalize_recursive_hc hc intra subst pre post).(oes_core).
Proof.
  intros hc intra subst pre post Hhc Hpre Hpost.
  unfold oct_finalize_recursive_hc.
  destruct intra; [apply oct_ext_kill_mzone_hc_core_wf; assumption | exact Hpost].
Qed.

Theorem oct_finalize_recursive_wf : forall intra subst pre post,
  wf_oct pre.(oes_core) ->
  wf_oct post.(oes_core) ->
  wf_oct (oct_finalize_recursive intra subst pre post).(oes_core).
Proof.
  intros intra subst pre post. apply oct_finalize_recursive_hc_wf. exact oct_hc_default_wf.
Qed.

Theorem oct_finalize_recursive_hc_intra_sound : forall hc subst pre post e,
  wf_oct_hc_hooks hc ->
  wf_oct pre.(oes_core) ->
  gamma_oct_int pre.(oes_core) e ->
  gamma_oct_int (oct_finalize_recursive_hc hc true subst pre post).(oes_core) e.
Proof.
  intros hc subst pre post e Hhc Hpre Hgam.
  unfold oct_finalize_recursive_hc.
  apply oct_ext_kill_mzone_hc_core_sound; assumption.
Qed.

Theorem oct_finalize_recursive_intra_sound : forall subst pre post e,
  wf_oct pre.(oes_core) ->
  gamma_oct_int pre.(oes_core) e ->
  gamma_oct_int (oct_finalize_recursive true subst pre post).(oes_core) e.
Proof.
  intros subst pre post e. apply oct_finalize_recursive_hc_intra_sound. exact oct_hc_default_wf.
Qed.

(** Extended state well-formedness & reverse-index covering invariant *)
Definition wf_oct_vdep (d : oct_vdep) : Prop :=
  omz_wf d.(vd_data) /\ omz_wf d.(vd_indirect).

Definition omz_covered_in_rev (v : var_id) (z : oct_mzone) (rev : rev_map) (top_deps : pset) : Prop :=
  match z with
  | OMZTop => ps_mem v top_deps = true
  | OMZMap m =>
      forall b br, pt_find b m = Some br ->
        match pt_find b rev with Some s => ps_mem v s = true | None => Logic.False end
  end.

Definition wf_oct_ext (s : oct_ext_state) : Prop :=
  wf_oct s.(oes_core) /\
  omz_wf s.(oes_modified) /\
  wf_ptree s.(oes_vdeps) /\
  wf_ptree s.(oes_rev) /\
  (forall b rs, pt_find b s.(oes_rev) = Some rs -> wf_pset rs) /\
  wf_pset s.(oes_top_deps) /\
  (forall v d, pt_find v s.(oes_vdeps) = Some d ->
     d.(vd_var) = v /\ wf_oct_vdep d /\
     omz_covered_in_rev v d.(vd_data) s.(oes_rev) s.(oes_top_deps) /\
     omz_covered_in_rev v d.(vd_indirect) s.(oes_rev) s.(oes_top_deps)).

Theorem oct_ext_top_wf : wf_oct_ext oct_ext_top.
Proof.
  unfold wf_oct_ext, oct_ext_top; cbn [oes_core oes_modified oes_vdeps oes_rev oes_top_deps].
  split; [apply oct_top_wf | split; [exact I | split; [constructor | split; [constructor | split; [intros ? ? Hf; discriminate | split; [constructor | intros ? ? Hf; discriminate]]]]]].
Qed.

Theorem oct_ext_empty_wf : wf_oct_ext oct_ext_empty.
Proof.
  unfold wf_oct_ext, oct_ext_empty, omz_bottom; cbn [oes_core oes_modified oes_vdeps oes_rev oes_top_deps].
  split; [apply oct_top_wf | split; [split; [constructor | intros ? ? Hf; discriminate] | split; [constructor | split; [constructor | split; [intros ? ? Hf; discriminate | split; [constructor | intros ? ? Hf; discriminate]]]]]].
Qed.

Theorem oct_ext_join_hc_core_wf : forall hc infer_itvs s1 s2,
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  wf_oct (oct_ext_join_hc hc infer_itvs s1 s2).(oes_core).
Proof.
  intros hc infer_itvs s1 s2 Hhc H1 H2.
  unfold oct_ext_join_hc.
  destruct (rev_merge_restrict_hc _ _ _ _ _ _ _ _).
  cbn [oes_core]. apply oct_join_hc_wf; assumption.
Qed.

Theorem oct_ext_widen_hc_core_wf : forall hc infer_itvs hints s1 s2,
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  wf_oct (oct_ext_widen_hc hc infer_itvs hints s1 s2).(oes_core).
Proof.
  intros hc infer_itvs hints s1 s2 Hhc H1 H2.
  unfold oct_ext_widen_hc.
  destruct (rev_merge_restrict_hc _ _ _ _ _ _ _ _).
  cbn [oes_core]. apply oct_widen_hc_wf; assumption.
Qed.

Theorem oct_ext_narrow_hc_core_wf : forall hc s1 s2 s',
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  oct_ext_narrow_hc hc s1 s2 = OVal s' ->
  wf_oct s'.(oes_core).
Proof.
  intros hc s1 s2 s' Hhc H1 H2 Heq.
  unfold oct_ext_narrow_hc in Heq.
  destruct (oct_narrow_hc hc (oes_core s1) (oes_core s2)) as [| core] eqn:Hn; [discriminate |].
  destruct (rev_merge_restrict_hc _ _ _ _ _ _ _ _).
  inversion Heq; subst. cbn [oes_core].
  exact (oct_narrow_hc_wf hc (oes_core s1) (oes_core s2) core Hhc H1 H2 Hn).
Qed.

Theorem oct_ext_filter_bases_hc_core_wf : forall hc bs s,
  wf_oct_hc_hooks hc -> wf_oct s.(oes_core) ->
  wf_oct (oct_ext_filter_bases_hc hc bs s).(oes_core).
Proof.
  intros hc bs s Hhc Hwf.
  unfold oct_ext_filter_bases_hc.
  apply (pt_fold_inv (fun a => wf_oct a.(oes_core))); [| exact Hwf].
  intros v d acc Hwfa.
  destruct (omz_bases_subset (vd_data d) bs && omz_bases_subset (vd_indirect d) bs);
    [exact Hwfa | apply oct_ext_remove_var_hc_core_wf; assumption].
Qed.

Lemma pt_fold_inv_wf : forall {V A : Type} (P : A -> Prop) (Q : Z -> V -> Prop)
    (f : Z -> V -> A -> A) (t : ptree V) (acc : A),
  wf_ptree t ->
  (forall k v, pt_find k t = Some v -> Q k v) ->
  (forall k v a, Q k v -> P a -> P (f k v a)) ->
  P acc ->
  P (pt_fold f t acc).
Proof.
  intros V A P Q f t acc Hwf. revert acc.
  destruct Hwf as [| t Hne]; [intros acc HQ Hstep Hacc; exact Hacc |].
  induction Hne as [k v | p b l r Hb Hp Hmp Hwfl IHl Hwfr IHr Hbl Hbr Hpl Hpr Htl Htr];
    intros acc HQ Hstep Hacc; simpl.
  - apply Hstep; [apply HQ; unfold pt_find; simpl; rewrite Z.eqb_refl; reflexivity | exact Hacc].
  - assert (Hbr' : wf_ne (Branch p b l r)) by (constructor; assumption).
    apply IHr.
    + intros k v Hfr. apply HQ.
      pose proof (proj2 (wf_ne_find_r p b l r Hbr' k v Hfr)) as Hbit.
      unfold pt_find; simpl. rewrite Hbit. exact Hfr.
    + exact Hstep.
    + apply IHl.
      * intros k v Hfl. apply HQ.
        pose proof (proj2 (wf_ne_find_l p b l r Hbr' k v Hfl)) as Hbit.
        unfold pt_find; simpl. rewrite Hbit. exact Hfl.
      * exact Hstep.
      * exact Hacc.
Qed.

Theorem oct_ext_reuse_hc_core_wf : forall hc saturate cur prev res cf,
  wf_oct_hc_hooks hc -> wf_oct cur.(oes_core) -> wf_oct prev.(oes_core) ->
  oct_ext_reuse_hc hc saturate cur prev = (res, cf) ->
  wf_oct res.(oes_core).
Proof.
  intros hc saturate cur prev res cf Hhc Hcur Hprev Heq.
  unfold oct_ext_reuse_hc in Heq.
  set (c0 := oct_ext_kill_mzone_hc hc (oes_modified prev) cur) in Heq.
  assert (Hwf0 : wf_oct c0.(oes_core)) by (apply oct_ext_kill_mzone_hc_core_wf; assumption).
  set (core1 := pt_fold (fun v ov c => oct_set_interval_hc hc v ov c) (os_itvs (oes_core prev)) (oes_core c0)) in Heq.
  destruct Hprev as [Hwo_p [Hrows_p [Hwi_p [Hif_p _]]]].
  assert (Hwf1 : wf_oct core1).
  { subst core1.
    apply (pt_fold_inv_wf wf_oct (fun _ ov => wf_oct_val ov) _ _ _ Hwi_p Hif_p).
    - intros v ov a Hov Hwfa. apply oct_set_interval_hc_wf; assumption.
    - exact Hwf0. }
  set (pair2 := pt_fold
                  (fun x row acc =>
                     pt_fold
                       (fun y d '(c, cf0) =>
                          match oct_add_diamond_hc hc saturate x y d c with
                          | OVal c' => (c', cf0)
                          | OBot => (c, true)
                          end)
                       row acc)
                  (os_octs (oes_core prev)) (core1, false)) in Heq.
  assert (Hwf2 : wf_oct (fst pair2)).
  { subst pair2.
    apply (pt_fold_inv_wf (fun p : oct_state * bool => wf_oct (fst p))
             (fun _ row => wf_ptree row /\ (forall y d, pt_find y row = Some d -> wf_diamond d))
             _ _ _ Hwo_p).
    - intros x row Hfx. destruct (Hrows_p x row Hfx) as [Hwfr [_ Hent]].
      split; [exact Hwfr | intros y d Hfy; exact (proj1 (proj2 (Hent y d Hfy)))].
    - intros x row acc [Hwfr Hwd] Hwfa.
      apply (pt_fold_inv_wf (fun p : oct_state * bool => wf_oct (fst p))
               (fun _ d => wf_diamond d) _ _ _ Hwfr Hwd); [| exact Hwfa].
      intros y d [c cf0] Hwfd Hwfc. simpl in Hwfc.
      destruct (oct_add_diamond_hc hc saturate x y d c) as [| c'] eqn:Hadd; [exact Hwfc |].
      eapply oct_add_diamond_hc_wf; eassumption.
    - exact Hwf1. }
  destruct pair2 as [core2 cf2]. simpl in Hwf2.
  destruct (rev_merge_restrict_hc _ _ _ _ _ _ _ _).
  inversion Heq; subst. exact Hwf2.
Qed.

