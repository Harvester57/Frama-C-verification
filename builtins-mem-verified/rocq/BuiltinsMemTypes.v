(** * BuiltinsMemTypes: frozen foundation of [BuiltinsMem_core].

    Shared types, total interval/address helpers, dynamic heap environment,
    well-formedness predicates and concrete semantics for Frama-C 34.0~beta
    Eva Cvalue memory, string, and dynamic-allocation builtins:
    - [builtins_memory.ml]: memcpy, memmove, memset, alignment/offset helpers;
    - [builtins_string.ml]: strlen, strnlen, memchr, rawmemchr, strchr,
      wcslen, wcschr, wmemchr;
    - [builtins_malloc.ml]: malloc, calloc, free, realloc, reallocarray,
      vla_alloc/vla_free, alloca/free_automatic_bases, check_leak.

    Composes read-only on top of [IvalVerified], [FvalVerified],
    [OffsetmapVerified], [CvalueVerified], and [ModelVerified].
    All types are strictly non-dependent so OCaml extraction produces zero
    [Obj.magic] and zero [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Constants and [ival_in] arithmetic / reduction helpers         *)
(** ========================================================================= *)

Definition bits_per_byte : Z := 8.

Definition ii_zero : ival_in := ival_in_singleton 0.
Definition ii_one : ival_in := ival_in_singleton 1.
Definition ii_zero_or_one : ival_in := IRange (Some 0) (Some 1) 0 1.
Definition ii_nonneg : ival_in := IRange (Some 0) None 0 1.

Lemma ii_zero_wf : wf_ival_in ii_zero.
Proof. apply wf_ival_in_singleton. Qed.

Lemma ii_one_wf : wf_ival_in ii_one.
Proof. apply wf_ival_in_singleton. Qed.

Lemma ii_zero_or_one_wf : wf_ival_in ii_zero_or_one.
Proof. simpl. repeat split; try lia; rewrite Z.mod_1_r; reflexivity. Qed.

Lemma ii_nonneg_wf : wf_ival_in ii_nonneg.
Proof. simpl. repeat split; try lia; rewrite Z.mod_1_r; reflexivity. Qed.

Lemma ii_zero_gamma : forall z, gamma_ival_in ii_zero z <-> z = 0.
Proof. intro z. apply gamma_ival_in_singleton. Qed.

Lemma ii_one_gamma : forall z, gamma_ival_in ii_one z <-> z = 1.
Proof. intro z. apply gamma_ival_in_singleton. Qed.

Lemma ii_zero_or_one_gamma : forall z, gamma_ival_in ii_zero_or_one z <-> (z = 0 \/ z = 1).
Proof. intro z. simpl. rewrite Z.mod_1_r. lia. Qed.

Lemma ii_nonneg_gamma : forall z, gamma_ival_in ii_nonneg z <-> 0 <= z.
Proof. intro z. simpl. rewrite Z.mod_1_r. lia. Qed.

Definition ii_min (iv : ival_in) : option Z :=
  match iv with
  | IBot => None
  | IRange lo _ _ _ => lo
  end.

Definition ii_max (iv : ival_in) : option Z :=
  match iv with
  | IBot => None
  | IRange _ hi _ _ => hi
  end.

Lemma ii_min_sound : forall iv a z,
  ii_min iv = Some a -> gamma_ival_in iv z -> a <= z.
Proof.
  intros [| lo hi r m] a z Hm Hg; simpl in *; [discriminate |].
  subst. destruct Hg as [Hlo _]. exact Hlo.
Qed.

Lemma ii_max_sound : forall iv b z,
  ii_max iv = Some b -> gamma_ival_in iv z -> z <= b.
Proof.
  intros [| lo hi r m] b z Hm Hg; simpl in *; [discriminate |].
  subst. destruct Hg as [_ [Hhi _]]. exact Hhi.
Qed.

(** Smart constructor normalizing bounds to [rem mod modu]. *)
Definition ii_mk_range (lo hi : option Z) (rem modu : Z) : ival_in :=
  if Z.leb modu 0 then IBot
  else
    let r := rem mod modu in
    let lo' := match lo with Some a => Some (round_up_mod a r modu) | None => None end in
    let hi' := match hi with Some b => Some (round_down_mod b r modu) | None => None end in
    match lo', hi' with
    | Some a, Some b => if Z.ltb b a then IBot else IRange lo' hi' r modu
    | _, _ => IRange lo' hi' r modu
    end.

Lemma ii_mk_range_wf : forall lo hi rem modu, wf_ival_in (ii_mk_range lo hi rem modu).
Proof.
  intros lo hi rem modu. unfold ii_mk_range.
  destruct (Z.leb_spec modu 0) as [Hm | Hm]; [exact I |].
  set (r := rem mod modu).
  assert (Hr : 0 <= r < modu) by (apply Z.mod_pos_bound; lia).
  destruct lo as [a |], hi as [b |]; simpl.
  - destruct (Z.ltb_spec (round_down_mod b r modu) (round_up_mod a r modu)) as [Hlt | Hge];
      [exact I |].
    repeat split; try lia;
      [apply round_up_mod_mod | apply round_down_mod_mod]; lia.
  - repeat split; try lia. apply round_up_mod_mod; lia.
  - repeat split; try lia. apply round_down_mod_mod; lia.
  - repeat split; lia.
Qed.

Lemma ii_mk_range_sound : forall lo hi rem modu z,
  0 < modu -> bound_le lo z -> bound_ge hi z -> z mod modu = rem mod modu ->
  gamma_ival_in (ii_mk_range lo hi rem modu) z.
Proof.
  intros lo hi rem modu z Hm Hlo Hhi Hzm. unfold ii_mk_range.
  destruct (Z.leb_spec modu 0); [lia |].
  set (r := rem mod modu).
  assert (Hr : 0 <= r < modu) by (apply Z.mod_pos_bound; lia).
  destruct lo as [a |], hi as [b |]; simpl in *.
  - assert (H1 : round_up_mod a r modu <= z) by (apply round_up_mod_least; lia).
    assert (H2 : z <= round_down_mod b r modu) by (apply round_down_mod_greatest; lia).
    destruct (Z.ltb_spec (round_down_mod b r modu) (round_up_mod a r modu)); [lia |].
    simpl. repeat split; assumption.
  - assert (H1 : round_up_mod a r modu <= z) by (apply round_up_mod_least; lia).
    simpl. repeat split; assumption.
  - assert (H2 : z <= round_down_mod b r modu) by (apply round_down_mod_greatest; lia).
    simpl. repeat split; assumption.
  - simpl. repeat split; assumption.
Qed.

Lemma ii_mk_range_iff : forall lo hi rem modu z,
  0 < modu ->
  (gamma_ival_in (ii_mk_range lo hi rem modu) z <->
   bound_le lo z /\ bound_ge hi z /\ z mod modu = rem mod modu).
Proof.
  intros lo hi rem modu z Hm. split.
  - unfold ii_mk_range. destruct (Z.leb_spec modu 0); [lia |].
    set (r := rem mod modu).
    assert (Hr : 0 <= r < modu) by (apply Z.mod_pos_bound; lia).
    destruct lo as [a |], hi as [b |]; simpl.
    + destruct (Z.ltb_spec (round_down_mod b r modu) (round_up_mod a r modu));
        [intros [] |].
      intros (H1 & H2 & H3). simpl in H1, H2.
      pose proof (round_up_mod_ge a r modu Hm).
      pose proof (round_down_mod_le b r modu Hm).
      repeat split; lia || exact H3.
    + intros (H1 & _ & H3). simpl in H1.
      pose proof (round_up_mod_ge a r modu Hm). repeat split; lia || exact H3.
    + intros (_ & H2 & H3). simpl in H2.
      pose proof (round_down_mod_le b r modu Hm). repeat split; lia || exact H3.
    + intros (_ & _ & H3). repeat split; exact H3.
  - intros (H1 & H2 & H3). apply ii_mk_range_sound; assumption.
Qed.

Definition ii_contains_zero (iv : ival_in) : bool :=
  match iv with
  | IBot => false
  | IRange lo hi rem _ =>
      (match lo with Some a => Z.leb a 0 | None => true end) &&
      (match hi with Some b => Z.leb 0 b | None => true end) &&
      Z.eqb rem 0
  end.

Lemma ii_contains_zero_spec : forall iv,
  wf_ival_in iv -> (ii_contains_zero iv = true <-> gamma_ival_in iv 0).
Proof.
  intros [| lo hi r m] Hwf; simpl; [split; [discriminate | intros []] |].
  destruct Hwf as (Hm & Hr & _).
  rewrite !andb_true_iff, Z.eqb_eq, Z.mod_0_l by lia.
  destruct lo as [a |], hi as [b |]; simpl;
    rewrite ?Z.leb_le; split; intros H; intuition lia.
Qed.

Definition ii_eqb (a b : ival_in) : bool :=
  match a, b with
  | IBot, IBot => true
  | IRange lo1 hi1 r1 m1, IRange lo2 hi2 r2 m2 =>
      opt_Z_eqb lo1 lo2 && opt_Z_eqb hi1 hi2 && Z.eqb r1 r2 && Z.eqb m1 m2
  | _, _ => false
  end.

Lemma ii_eqb_spec : forall a b, ii_eqb a b = true <-> a = b.
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2]; simpl;
    try (split; [discriminate | discriminate]);
    try (split; [reflexivity | reflexivity]).
  rewrite !andb_true_iff, !opt_Z_eqb_iff, !Z.eqb_eq.
  split; [intros (((-> & ->) & ->) & ->); reflexivity | intro H; inversion H; auto].
Qed.

Definition ii_add_singleton (k : Z) (iv : ival_in) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      ii_mk_range (option_map (Z.add k) lo) (option_map (Z.add k) hi) (r + k) m
  end.

Lemma ii_add_singleton_wf : forall k iv, wf_ival_in (ii_add_singleton k iv).
Proof. intros k [| lo hi r m]; simpl; [exact I | apply ii_mk_range_wf]. Qed.

Lemma ii_add_singleton_sound : forall k iv z,
  wf_ival_in iv -> gamma_ival_in iv z -> gamma_ival_in (ii_add_singleton k iv) (k + z).
Proof.
  intros k [| lo hi r m] z Hwf Hg; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _). destruct Hg as (Hlo & Hhi & Hzm).
  apply ii_mk_range_sound; [exact Hm | | |].
  - destruct lo as [a |]; simpl in *; lia || exact I.
  - destruct hi as [b |]; simpl in *; lia || exact I.
  - rewrite Z.add_mod by lia. rewrite (Z.add_mod r k m) by lia.
    rewrite Hzm, (Z.mod_small r m Hr), Z.add_comm. reflexivity.
Qed.

Definition opt_add (o1 o2 : option Z) : option Z :=
  match o1, o2 with Some a, Some b => Some (a + b) | _, _ => None end.

Definition opt_sub (o1 o2 : option Z) : option Z :=
  match o1, o2 with Some a, Some b => Some (a - b) | _, _ => None end.

Definition ii_add (a b : ival_in) : ival_in :=
  match a, b with
  | IBot, _ | _, IBot => IBot
  | IRange lo1 hi1 r1 m1, IRange lo2 hi2 r2 m2 =>
      let m := if Z.eqb m1 m2 then m1 else 1 in
      let r := if Z.eqb m1 m2 then (r1 + r2) mod m1 else 0 in
      ii_mk_range (opt_add lo1 lo2) (opt_add hi1 hi2) r m
  end.

Lemma ii_add_wf : forall a b, wf_ival_in (ii_add a b).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2]; simpl; try exact I.
  apply ii_mk_range_wf.
Qed.

Lemma ii_add_sound : forall a b x y,
  wf_ival_in a -> wf_ival_in b ->
  gamma_ival_in a x -> gamma_ival_in b y ->
  gamma_ival_in (ii_add a b) (x + y).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2] x y Hwa Hwb Hx Hy;
    simpl in *; try contradiction.
  destruct Hwa as (Hm1 & Hr1 & _). destruct Hwb as (Hm2 & Hr2 & _).
  destruct Hx as (Hx1 & Hx2 & Hxm). destruct Hy as (Hy1 & Hy2 & Hym).
  destruct (Z.eqb_spec m1 m2) as [Em | Em].
  - subst m2. apply ii_mk_range_sound; [exact Hm1 | | |].
    + destruct lo1, lo2; simpl in *; lia || exact I.
    + destruct hi1, hi2; simpl in *; lia || exact I.
    + rewrite Z.mod_mod by lia. rewrite Z.add_mod by lia.
      rewrite (Z.add_mod r1 r2 m1) by lia.
      rewrite Hxm, Hym, (Z.mod_small r1 m1 Hr1), (Z.mod_small r2 m1 Hr2). reflexivity.
  - apply ii_mk_range_sound; [lia | | |].
    + destruct lo1, lo2; simpl in *; lia || exact I.
    + destruct hi1, hi2; simpl in *; lia || exact I.
    + rewrite !Z.mod_1_r. reflexivity.
Qed.

Definition ii_sub (a b : ival_in) : ival_in :=
  match a, b with
  | IBot, _ | _, IBot => IBot
  | IRange lo1 hi1 r1 m1, IRange lo2 hi2 r2 m2 =>
      let m := if Z.eqb m1 m2 then m1 else 1 in
      let r := if Z.eqb m1 m2 then (r1 - r2) mod m1 else 0 in
      ii_mk_range (opt_sub lo1 hi2) (opt_sub hi1 lo2) r m
  end.

Lemma ii_sub_wf : forall a b, wf_ival_in (ii_sub a b).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2]; simpl; try exact I.
  apply ii_mk_range_wf.
Qed.

Lemma ii_sub_sound : forall a b x y,
  wf_ival_in a -> wf_ival_in b ->
  gamma_ival_in a x -> gamma_ival_in b y ->
  gamma_ival_in (ii_sub a b) (x - y).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2] x y Hwa Hwb Hx Hy;
    simpl in *; try contradiction.
  destruct Hwa as (Hm1 & Hr1 & _). destruct Hwb as (Hm2 & Hr2 & _).
  destruct Hx as (Hx1 & Hx2 & Hxm). destruct Hy as (Hy1 & Hy2 & Hym).
  destruct (Z.eqb_spec m1 m2) as [Em | Em].
  - subst m2. apply ii_mk_range_sound; [exact Hm1 | | |].
    + destruct lo1, hi2; simpl in *; lia || exact I.
    + destruct hi1, lo2; simpl in *; lia || exact I.
    + rewrite Z.mod_mod by lia. rewrite Zminus_mod.
      rewrite (Zminus_mod r1 r2 m1).
      rewrite Hxm, Hym, (Z.mod_small r1 m1 Hr1), (Z.mod_small r2 m1 Hr2). reflexivity.
  - apply ii_mk_range_sound; [lia | | |].
    + destruct lo1, hi2; simpl in *; lia || exact I.
    + destruct hi1, lo2; simpl in *; lia || exact I.
    + rewrite !Z.mod_1_r. reflexivity.
Qed.

Definition ii_scale (k : Z) (iv : ival_in) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      if Z.eqb k 0 then ii_zero
      else if Z.ltb 0 k then
        IRange (option_map (Z.mul k) lo) (option_map (Z.mul k) hi) (k * r) (k * m)
      else
        let k' := - k in
        ii_mk_range (option_map (Z.mul k) hi) (option_map (Z.mul k) lo) (k * r) (k' * m)
  end.

Lemma ii_scale_wf : forall k iv, wf_ival_in iv -> wf_ival_in (ii_scale k iv).
Proof.
  intros k [| lo hi r m] Hwf; simpl; [exact I |].
  destruct Hwf as (Hm & Hr & Hlo & Hhi & Hlh).
  destruct (Z.eqb_spec k 0) as [Ek | Ek]; [apply ii_zero_wf |].
  destruct (Z.ltb_spec 0 k) as [Hpos | Hneg]; [| apply ii_mk_range_wf].
  simpl. repeat split; try nia.
  - destruct lo as [a |]; [simpl | exact I].
    rewrite Z.mul_mod_distr_l by lia. rewrite Hlo. reflexivity.
  - destruct hi as [b |]; [simpl | exact I].
    rewrite Z.mul_mod_distr_l by lia. rewrite Hhi. reflexivity.
  - destruct lo as [a |], hi as [b |]; simpl; nia || exact I.
Qed.

Lemma ii_scale_sound : forall k iv z,
  wf_ival_in iv -> gamma_ival_in iv z -> gamma_ival_in (ii_scale k iv) (k * z).
Proof.
  intros k [| lo hi r m] z Hwf Hg; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _). destruct Hg as (Hlo & Hhi & Hzm).
  destruct (Z.eqb_spec k 0) as [Ek | Ek].
  - subst k. rewrite Z.mul_0_l. apply ii_zero_gamma. reflexivity.
  - destruct (Z.ltb_spec 0 k) as [Hpos | Hneg].
    + simpl. repeat split.
      * destruct lo as [a |]; simpl in *; nia || exact I.
      * destruct hi as [b |]; simpl in *; nia || exact I.
      * rewrite Z.mul_mod_distr_l by lia. rewrite Hzm. reflexivity.
    + apply ii_mk_range_sound; [nia | | |].
      * destruct hi as [b |]; simpl in *; nia || exact I.
      * destruct lo as [a |]; simpl in *; nia || exact I.
      * assert (Heq : k * z = - (- k * z)) by lia.
        assert (Heqr : k * r = - (- k * r)) by lia.
        assert (Hdiv : ((- k * m) | (k * z - k * r))).
        { exists (- ((z - r) / m)).
          pose proof (Z.div_mod z m ltac:(lia)) as Hdm.
          assert (Hzr : z - r = m * (z / m)) by lia.
          assert (Hdz : (z - r) / m = z / m).
          { rewrite Hzr, Z.mul_comm, Z.div_mul by lia. reflexivity. }
          rewrite Hdz. nia. }
        apply Z.mod_divide in Hdiv; [| nia].
        rewrite Zminus_mod in Hdiv.
        pose proof (Z.mod_pos_bound (k * z) (- k * m) ltac:(nia)).
        pose proof (Z.mod_pos_bound (k * r) (- k * m) ltac:(nia)).
        destruct (Z.eq_dec ((k * z) mod (- k * m)) ((k * r) mod (- k * m))) as [E | E]; [exact E |].
        exfalso.
        assert (Hnz : (k * z) mod (- k * m) - (k * r) mod (- k * m) <> 0) by lia.
        assert (Hbd : - (- k * m) < (k * z) mod (- k * m) - (k * r) mod (- k * m) < - k * m) by lia.
        destruct (Z.lt_ge_cases ((k * z) mod (- k * m) - (k * r) mod (- k * m)) 0).
        -- assert (Hadd : (((k * z) mod (- k * m) - (k * r) mod (- k * m)) + (- k * m)) mod (- k * m) = 0).
           { rewrite Z.add_mod by nia. rewrite Z_mod_same_full, Z.add_0_r, Z.mod_mod by nia. exact Hdiv. }
           rewrite Z.mod_small in Hadd by lia. lia.
        -- rewrite Z.mod_small in Hdiv by lia. lia.
Qed.

Definition ii_scale_div_pos (k : Z) (iv : ival_in) : ival_in :=
  if Z.leb k 0 then IBot
  else match iv with
  | IBot => IBot
  | IRange lo hi _ _ =>
      ii_mk_range (option_map (fun a => a / k) lo) (option_map (fun b => b / k) hi) 0 1
  end.

Lemma ii_scale_div_pos_wf : forall k iv, wf_ival_in (ii_scale_div_pos k iv).
Proof.
  intros k iv. unfold ii_scale_div_pos.
  destruct (Z.leb k 0); [exact I |].
  destruct iv; [exact I | apply ii_mk_range_wf].
Qed.

Lemma ii_scale_div_pos_sound : forall k iv z,
  0 < k -> gamma_ival_in iv z -> gamma_ival_in (ii_scale_div_pos k iv) (z / k).
Proof.
  intros k [| lo hi r m] z Hk Hg; unfold ii_scale_div_pos;
    destruct (Z.leb_spec k 0); try lia; [contradiction |].
  destruct Hg as (Hlo & Hhi & _).
  apply ii_mk_range_sound; [lia | | | rewrite !Z.mod_1_r; reflexivity].
  - destruct lo as [a |]; simpl in *; [apply Z.div_le_mono; lia | exact I].
  - destruct hi as [b |]; simpl in *; [apply Z.div_le_mono; lia | exact I].
Qed.

(** Multiplication of non-negative intervals (for [calloc] and [reallocarray]). *)
Definition ii_mul_nonneg (a b : ival_in) : ival_in :=
  match a, b with
  | IBot, _ | _, IBot => IBot
  | IRange lo1 hi1 _ _, IRange lo2 hi2 _ _ =>
      let lo := match lo1, lo2 with
                | Some x, Some y => Some (Z.max 0 x * Z.max 0 y)
                | _, _ => Some 0
                end in
      let hi := match hi1, hi2 with
                | Some x, Some y => Some (Z.max 0 x * Z.max 0 y)
                | Some x, None => if Z.eqb x 0 then Some 0 else None
                | None, Some y => if Z.eqb y 0 then Some 0 else None
                | None, None => None
                end in
      ii_mk_range lo hi 0 1
  end.

Lemma ii_mul_nonneg_wf : forall a b, wf_ival_in (ii_mul_nonneg a b).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2]; simpl; try exact I.
  apply ii_mk_range_wf.
Qed.

Lemma ii_mul_nonneg_sound : forall a b x y,
  0 <= x -> 0 <= y ->
  gamma_ival_in a x -> gamma_ival_in b y ->
  gamma_ival_in (ii_mul_nonneg a b) (x * y).
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2] x y Hx0 Hy0 Hx Hy;
    simpl in *; try contradiction.
  destruct Hx as (Hx1 & Hx2 & _). destruct Hy as (Hy1 & Hy2 & _).
  apply ii_mk_range_sound; [lia | | | rewrite !Z.mod_1_r; reflexivity].
  - destruct lo1 as [a1 |], lo2 as [a2 |]; simpl in *; nia.
  - destruct hi1 as [b1 |], hi2 as [b2 |]; simpl in *.
    + rewrite !Z.max_r by lia. nia.
    + destruct (Z.eqb_spec b1 0); simpl; [nia | exact I].
    + destruct (Z.eqb_spec b2 0); simpl; [nia | exact I].
    + exact I.
Qed.

Definition ii_backward_le (iv : ival_in) (bound : Z) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      let hi' := match hi with Some b => Some (Z.min b bound) | None => Some bound end in
      ii_mk_range lo hi' r m
  end.

Definition ii_backward_lt (iv : ival_in) (bound : Z) : ival_in :=
  ii_backward_le iv (bound - 1).

Definition ii_backward_ge (iv : ival_in) (bound : Z) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      let lo' := match lo with Some a => Some (Z.max a bound) | None => Some bound end in
      ii_mk_range lo' hi r m
  end.

Definition ii_backward_gt (iv : ival_in) (bound : Z) : ival_in :=
  ii_backward_ge iv (bound + 1).

Lemma ii_backward_le_wf : forall iv b, wf_ival_in (ii_backward_le iv b).
Proof. intros [| lo hi r m] b; simpl; [exact I | apply ii_mk_range_wf]. Qed.

Lemma ii_backward_le_sound : forall iv b z,
  wf_ival_in iv -> gamma_ival_in iv z -> z <= b ->
  gamma_ival_in (ii_backward_le iv b) z.
Proof.
  intros [| lo hi r m] b z Hwf Hg Hle; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _). destruct Hg as (Hlo & Hhi & Hzm).
  apply ii_mk_range_sound; [exact Hm | exact Hlo | |].
  - destruct hi as [h |]; simpl in *; lia.
  - rewrite (Z.mod_small r m Hr). exact Hzm.
Qed.

Lemma ii_backward_le_reduce : forall iv b z,
  wf_ival_in iv -> gamma_ival_in (ii_backward_le iv b) z ->
  gamma_ival_in iv z /\ z <= b.
Proof.
  intros [| lo hi r m] b z Hwf Hg; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _).
  apply ii_mk_range_iff in Hg; [| exact Hm].
  destruct Hg as (Hlo & Hhi & Hzm). rewrite (Z.mod_small r m Hr) in Hzm.
  destruct hi as [h |]; simpl in *; repeat split; lia || exact Hlo || exact Hzm.
Qed.

Lemma ii_backward_lt_wf : forall iv b, wf_ival_in (ii_backward_lt iv b).
Proof. intros. apply ii_backward_le_wf. Qed.

Lemma ii_backward_lt_sound : forall iv b z,
  wf_ival_in iv -> gamma_ival_in iv z -> z < b ->
  gamma_ival_in (ii_backward_lt iv b) z.
Proof. intros iv b z Hwf Hg Hlt. apply ii_backward_le_sound; lia || assumption. Qed.

Lemma ii_backward_ge_wf : forall iv b, wf_ival_in (ii_backward_ge iv b).
Proof. intros [| lo hi r m] b; simpl; [exact I | apply ii_mk_range_wf]. Qed.

Lemma ii_backward_ge_sound : forall iv b z,
  wf_ival_in iv -> gamma_ival_in iv z -> b <= z ->
  gamma_ival_in (ii_backward_ge iv b) z.
Proof.
  intros [| lo hi r m] b z Hwf Hg Hge; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _). destruct Hg as (Hlo & Hhi & Hzm).
  apply ii_mk_range_sound; [exact Hm | | exact Hhi |].
  - destruct lo as [a |]; simpl in *; lia.
  - rewrite (Z.mod_small r m Hr). exact Hzm.
Qed.

Lemma ii_backward_ge_reduce : forall iv b z,
  wf_ival_in iv -> gamma_ival_in (ii_backward_ge iv b) z ->
  gamma_ival_in iv z /\ b <= z.
Proof.
  intros [| lo hi r m] b z Hwf Hg; simpl in *; [contradiction |].
  destruct Hwf as (Hm & Hr & _).
  apply ii_mk_range_iff in Hg; [| exact Hm].
  destruct Hg as (Hlo & Hhi & Hzm). rewrite (Z.mod_small r m Hr) in Hzm.
  destruct lo as [a |]; simpl in *; repeat split; lia || exact Hhi || exact Hzm.
Qed.

Lemma ii_backward_gt_wf : forall iv b, wf_ival_in (ii_backward_gt iv b).
Proof. intros. apply ii_backward_ge_wf. Qed.

Lemma ii_backward_gt_sound : forall iv b z,
  wf_ival_in iv -> gamma_ival_in iv z -> b < z ->
  gamma_ival_in (ii_backward_gt iv b) z.
Proof. intros iv b z Hwf Hg Hgt. apply ii_backward_ge_sound; lia || assumption. Qed.

Definition ii_intersects (a b : ival_in) : bool :=
  negb (ival_in_is_bottom (LocationsSpec.ii_narrow a b)).

Lemma ii_intersects_sound : forall a b z,
  wf_ival_in a -> wf_ival_in b ->
  gamma_ival_in a z -> gamma_ival_in b z ->
  ii_intersects a b = true.
Proof.
  intros a b z Hwa Hwb Ha Hb. unfold ii_intersects.
  pose proof (LocationsSpec.ii_narrow_sound a b z Hwa Hwb Ha Hb) as Hn.
  destruct (LocationsSpec.ii_narrow a b); [contradiction | reflexivity].
Qed.

Definition opt_le_lo (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | _, None => true
  | Some a1, Some a2 => Z.leb a2 a1
  | None, Some _ => false
  end.

Definition opt_le_hi (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | _, None => true
  | Some b1, Some b2 => Z.leb b1 b2
  | None, Some _ => false
  end.

Definition ii_is_included (a b : ival_in) : bool :=
  match a, b with
  | IBot, _ => true
  | IRange _ _ _ _, IBot => false
  | IRange lo1 hi1 r1 m1, IRange lo2 hi2 r2 m2 =>
      opt_le_lo lo1 lo2 && opt_le_hi hi1 hi2 &&
      Z.eqb (m1 mod m2) 0 && Z.eqb (r1 mod m2) r2
  end.

Lemma ii_is_included_sound : forall a b z,
  wf_ival_in a -> wf_ival_in b ->
  ii_is_included a b = true -> gamma_ival_in a z -> gamma_ival_in b z.
Proof.
  intros [| lo1 hi1 r1 m1] [| lo2 hi2 r2 m2] z Hwa Hwb Hinc Hg;
    simpl in *; try contradiction; try discriminate.
  destruct Hwa as (Hm1 & Hr1 & _). destruct Hwb as (Hm2 & Hr2 & _).
  destruct Hg as (Hlo & Hhi & Hzm).
  rewrite !andb_true_iff, !Z.eqb_eq in Hinc.
  destruct Hinc as (((H1 & H2) & Hmd) & Hrm).
  repeat split.
  - destruct lo1, lo2; simpl in *; try discriminate; try exact I.
    apply Z.leb_le in H1. lia.
  - destruct hi1, hi2; simpl in *; try discriminate; try exact I.
    apply Z.leb_le in H2. lia.
  - assert (Hd : (m2 | m1)) by (apply Z.mod_divide; lia || exact Hmd).
    destruct Hd as [q Hq].
    pose proof (Z.div_mod z m1 ltac:(lia)) as Hdm.
    rewrite Hdm at 1. rewrite Hzm. rewrite Hq at 1.
    replace (q * m2 * (z / m1) + r1) with (r1 + (q * (z / m1)) * m2) by lia.
    rewrite Z.mod_add by lia. exact Hrm.
Qed.

(** Exact C integer wrap-around (unsigned or two's complement signed). *)
Definition c_wrap_int (size : Z) (signed : bool) (x : Z) : Z :=
  if Z.leb size 0 then 0
  else
    let m := Z.pow 2 size in
    if signed then
      let half := Z.pow 2 (size - 1) in
      ((x + half) mod m) - half
    else x mod m.

Lemma c_wrap_int_bounds : forall size (signed : bool) x,
  0 < size ->
  if signed then
    - Z.pow 2 (size - 1) <= c_wrap_int size true x < Z.pow 2 (size - 1)
  else
    0 <= c_wrap_int size false x < Z.pow 2 size.
Proof.
  intros size signed x Hs. unfold c_wrap_int.
  destruct (Z.leb_spec size 0); [lia |].
  assert (Hpow : 0 < 2 ^ size) by (apply Z.pow_pos_nonneg; lia).
  destruct signed.
  - assert (Hhalf : 2 ^ size = 2 * 2 ^ (size - 1)).
    { replace size with (Z.succ (size - 1)) at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    pose proof (Z.mod_pos_bound (x + 2 ^ (size - 1)) (2 ^ size) Hpow). lia.
  - apply Z.mod_pos_bound. exact Hpow.
Qed.

Lemma c_wrap_int_id : forall size (signed : bool) x,
  0 < size ->
  (if signed then - 2 ^ (size - 1) <= x < 2 ^ (size - 1) else 0 <= x < 2 ^ size) ->
  c_wrap_int size signed x = x.
Proof.
  intros size signed x Hs Hbd. unfold c_wrap_int.
  destruct (Z.leb_spec size 0); [lia |].
  destruct signed.
  - assert (Hhalf : 2 ^ size = 2 * 2 ^ (size - 1)).
    { replace size with (Z.succ (size - 1)) at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. exact Hbd.
Qed.

Lemma c_wrap_int_mod_equiv : forall size x y,
  0 < size ->
  (c_wrap_int size true x = c_wrap_int size true y <->
   c_wrap_int size false x = c_wrap_int size false y).
Proof.
  intros size x y Hs. unfold c_wrap_int.
  destruct (Z.leb_spec size 0); [lia |].
  assert (Hpow : 0 < 2 ^ size) by (apply Z.pow_pos_nonneg; lia).
  set (m := 2 ^ size). set (half := 2 ^ (size - 1)).
  split; intro Heq.
  - assert (H1 : (x + half) mod m = (y + half) mod m) by lia.
    assert (H2 : ((x + half) - half) mod m = ((y + half) - half) mod m).
    { rewrite Zminus_mod, H1, <- Zminus_mod. reflexivity. }
    replace (x + half - half) with x in H2 by lia.
    replace (y + half - half) with y in H2 by lia. exact H2.
  - assert (H1 : (x + half) mod m = (y + half) mod m).
    { rewrite Z.add_mod by lia. rewrite Heq, <- Z.add_mod by lia. reflexivity. }
    lia.
Qed.

Lemma c_wrap_int_8_testbit : forall le x k,
  0 <= k < 8 ->
  Z.testbit (c_wrap_int 8 false x) (bit_pos le 8 k) =
  Z.testbit (x mod 256) (bit_pos le 8 k).
Proof.
  intros le x k Hk. unfold c_wrap_int. simpl. reflexivity.
Qed.

Definition ii_cast_int (size : Z) (signed : bool) (iv : ival_in) : ival_in :=
  if Z.leb size 0 then IBot
  else match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      let mn := if signed then - Z.pow 2 (size - 1) else 0 in
      let mx := if signed then Z.pow 2 (size - 1) - 1 else Z.pow 2 size - 1 in
      match lo, hi with
      | Some a, Some b =>
          if Z.eqb a b then ival_in_singleton (c_wrap_int size signed a)
          else if Z.leb mn a && Z.leb b mx then iv
          else ii_mk_range (Some mn) (Some mx) 0 1
      | _, _ => ii_mk_range (Some mn) (Some mx) 0 1
      end
  end.

Lemma ii_cast_int_wf : forall size signed iv,
  wf_ival_in iv -> wf_ival_in (ii_cast_int size signed iv).
Proof.
  intros size signed iv Hwf. unfold ii_cast_int.
  destruct (Z.leb_spec size 0); [exact I |].
  destruct iv as [| lo hi r m]; [exact I |].
  destruct lo as [a |], hi as [b |]; try apply ii_mk_range_wf.
  destruct (Z.eqb a b); [apply wf_ival_in_singleton |].
  destruct (andb _ _); [exact Hwf | apply ii_mk_range_wf].
Qed.

Lemma ii_cast_int_sound : forall size signed iv z,
  0 < size -> wf_ival_in iv -> gamma_ival_in iv z ->
  gamma_ival_in (ii_cast_int size signed iv) (c_wrap_int size signed z).
Proof.
  intros size signed iv z Hs Hwf Hg. unfold ii_cast_int.
  destruct (Z.leb_spec size 0); [lia |].
  destruct iv as [| lo hi r m]; [contradiction |].
  pose proof (c_wrap_int_bounds size signed z Hs) as Hbd.
  assert (Hfull : gamma_ival_in
    (ii_mk_range (Some (if signed then - 2 ^ (size - 1) else 0))
                 (Some (if signed then 2 ^ (size - 1) - 1 else 2 ^ size - 1)) 0 1)
    (c_wrap_int size signed z)).
  { apply ii_mk_range_sound; [lia | | | rewrite !Z.mod_1_r; reflexivity];
      destruct signed; simpl; lia. }
  destruct lo as [a |], hi as [b |]; try exact Hfull.
  destruct Hg as (Ha & Hb & Hzm). simpl in Ha, Hb.
  destruct (Z.eqb_spec a b) as [Eab | Eab].
  - assert (z = a) by lia. subst z. apply gamma_ival_in_singleton. reflexivity.
  - destruct (Z.leb (if signed then - 2 ^ (size - 1) else 0) a &&
              Z.leb b (if signed then 2 ^ (size - 1) - 1 else 2 ^ size - 1)) eqn:Hfit;
      [| exact Hfull].
    rewrite andb_true_iff in Hfit. destruct Hfit as [Hfit1 Hfit2].
    rewrite c_wrap_int_id; [simpl; repeat split; assumption | exact Hs |].
    destruct signed; rewrite Z.leb_le in Hfit1, Hfit2; lia.
Qed.

(** ========================================================================= *)
(** Section 2: [addr_bits] / [addr_bytes] helpers                             *)
(** ========================================================================= *)

Definition ab_is_bottom (a : addr_bits) : bool :=
  match a with
  | ABMap [] => true
  | _ => false
  end.

Definition ab_is_imprecise (a : addr_bits) : bool :=
  match a with
  | ABTop _ _ => true
  | ABMap _ => false
  end.

Definition ab_inject_ival (iv : ival_in) : addr_bits :=
  LocationsSpec.ab_inject base_null iv.

Definition ab_project_ival (a : addr_bits) : option ival_in :=
  match a with
  | ABTop _ _ => None
  | ABMap [] => Some IBot
  | ABMap [(b, iv)] => if Z.eqb b base_null then Some iv else None
  | ABMap _ => None
  end.

Definition ab_singleton_zero : addr_bits := ab_inject_ival ii_zero.
Definition ab_singleton_one : addr_bits := ab_inject_ival ii_one.
Definition ab_zero_or_one : addr_bits := ab_inject_ival ii_zero_or_one.
Definition ab_top_int : addr_bits := ab_inject_ival LocationsSpec.ii_top.

Lemma ab_is_bottom_spec : forall a,
  ab_is_bottom a = true -> forall b o, ~ gamma_addr a b o.
Proof.
  intros [bs org | [| [b1 iv1] r]] H b o Hg; try discriminate.
  simpl in Hg. destruct Hg as [iv [Hfind _]]. discriminate.
Qed.

Lemma ab_inject_ival_wf : forall iv, wf_ival_in iv -> wf_addr (ab_inject_ival iv).
Proof.
  intros iv Hwf. apply LocationsSpec.ab_inject_wf; [unfold base_null, CvalTypes.base_null; lia | exact Hwf].
Qed.

Lemma ab_inject_ival_iff : forall iv b o,
  gamma_addr (ab_inject_ival iv) b o <-> b = base_null /\ gamma_ival_in iv o.
Proof. intros iv b o. apply LocationsSpec.ab_inject_iff. Qed.

Lemma ab_project_ival_wf : forall a iv,
  wf_addr a -> ab_project_ival a = Some iv -> wf_ival_in iv.
Proof.
  intros [bs org | [| [b1 iv1] [| p r]]] iv Hwf Hp; simpl in *; try discriminate.
  - inversion Hp; subst. exact I.
  - destruct (Z.eqb b1 base_null); [| discriminate].
    inversion Hp; subst. destruct Hwf as [_ Hf]. inversion Hf as [| ? ? H1 _].
    destruct H1 as [_ [H2 _]]. exact H2.
Qed.

Lemma ab_project_ival_sound : forall a iv o,
  ab_project_ival a = Some iv -> gamma_addr a base_null o -> gamma_ival_in iv o.
Proof.
  intros [bs org | [| [b1 iv1] [| p r]]] iv o Hp Hg; simpl in *; try discriminate.
  - destruct Hg as [? [Hfind _]]. discriminate.
  - destruct (Z.eqb_spec b1 base_null) as [Eb | Eb]; [| discriminate].
    inversion Hp; subst. destruct Hg as [iv' [Hfind Hgo]].
    simpl in Hfind. inversion Hfind; subst. exact Hgo.
Qed.

Lemma ab_project_ival_only_null : forall a iv b o,
  ab_project_ival a = Some iv -> gamma_addr a b o -> b = base_null /\ gamma_ival_in iv o.
Proof.
  intros [bs org | [| [b1 iv1] [| p r]]] iv b o Hp Hg; simpl in *; try discriminate.
  - destruct Hg as [? [Hfind _]]. discriminate.
  - destruct (Z.eqb_spec b1 base_null) as [Eb | Eb]; [| discriminate].
    inversion Hp; subst. destruct Hg as [iv' [Hfind Hgo]].
    destruct (Z.eqb_spec base_null b) as [E2 | E2].
    + subst. inversion Hfind; subst. auto.
    + destruct (Z.ltb b base_null); discriminate.
Qed.

Definition ab_join (a1 a2 : addr_bits) : addr_bits :=
  match a1, a2 with
  | ABTop bs1 org1, ABTop bs2 _ => ABTop (MemoryZone.bs_union bs1 bs2) org1
  | ABTop bs1 org1, ABMap m2 =>
      ABTop (MemoryZone.bs_union bs1 (CvalTypes.BSFin (map fst m2))) org1
  | ABMap m1, ABTop bs2 org2 =>
      ABTop (MemoryZone.bs_union (CvalTypes.BSFin (map fst m1)) bs2) org2
  | ABMap m1, ABMap m2 =>
      ABMap (am_merge
        (fun _ iv1 iv2 => Some (LocationsSpec.ii_hull iv1 iv2))
        (fun _ iv1 => Some iv1)
        (fun _ iv2 => Some iv2) m1 m2)
  end.

Lemma wf_bs_of_map_keys : forall m,
  wf_addr (ABMap m) -> wf_bs (CvalTypes.BSFin (map fst m)).
Proof.
  intros m [Hs Hf]. split; [exact Hs |].
  apply Forall_map. eapply Forall_impl; [| exact Hf].
  intros [b iv] (Hb & _). exact Hb.
Qed.

Lemma ab_join_wf : forall a1 a2, wf_addr a1 -> wf_addr a2 -> wf_addr (ab_join a1 a2).
Proof.
  intros [bs1 org1 | m1] [bs2 org2 | m2] H1 H2; cbn [ab_join wf_addr].
  - apply MemoryZone.bs_union_wf; assumption.
  - apply MemoryZone.bs_union_wf; [exact H1 | apply wf_bs_of_map_keys; exact H2].
  - apply MemoryZone.bs_union_wf; [apply wf_bs_of_map_keys; exact H1 | exact H2].
  - destruct H1 as [Hs1 Hf1]. destruct H2 as [Hs2 Hf2].
    split; [apply am_merge_sorted; assumption |].
    apply Forall_forall. intros [b iv] Hin.
    pose proof (am_merge_sorted _ _ _
      (fun _ iv1 iv2 => Some (LocationsSpec.ii_hull iv1 iv2))
      (fun _ iv1 => Some iv1) (fun _ iv2 => Some iv2) m1 m2 Hs1 Hs2) as Hsm.
    apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
    rewrite am_find_merge in Hin by assumption.
    destruct (am_find b m1) as [iv1 |] eqn:E1, (am_find b m2) as [iv2 |] eqn:E2;
      simpl in Hin; try discriminate; inversion Hin; subst.
    + apply (proj1 (am_find_In _ _ _ _ Hs1)) in E1.
      apply (proj1 (am_find_In _ _ _ _ Hs2)) in E2.
      rewrite Forall_forall in Hf1, Hf2.
      destruct (Hf1 _ E1) as (Hb1 & Hw1 & Hn1).
      destruct (Hf2 _ E2) as (_ & Hw2 & _).
      repeat split; [exact Hb1 | apply LocationsSpec.ii_hull_wf; assumption
                    | apply LocationsSpec.ii_hull_nonbot; exact Hn1].
    + apply (proj1 (am_find_In _ _ _ _ Hs1)) in E1.
      rewrite Forall_forall in Hf1. exact (Hf1 _ E1).
    + apply (proj1 (am_find_In _ _ _ _ Hs2)) in E2.
      rewrite Forall_forall in Hf2. exact (Hf2 _ E2).
Qed.

Lemma ab_join_sound_l : forall a1 a2 b o,
  wf_addr a1 -> wf_addr a2 -> gamma_addr a1 b o -> gamma_addr (ab_join a1 a2) b o.
Proof.
  intros [bs1 org1 | m1] [bs2 org2 | m2] b o H1 H2 Hg; cbn [ab_join gamma_addr] in *.
  - apply MemoryZone.bs_union_mem; [exact H1 | exact H2 | left; exact Hg].
  - apply MemoryZone.bs_union_mem; [exact H1 | apply wf_bs_of_map_keys; exact H2 | left; exact Hg].
  - destruct H1 as [Hs1 Hf1]. destruct Hg as [iv [E1 _]].
    apply MemoryZone.bs_union_mem; [apply wf_bs_of_map_keys; split; assumption | exact H2 |].
    left. simpl. eapply am_find_some_key; eassumption.
  - destruct H1 as [Hs1 Hf1]. destruct H2 as [Hs2 Hf2].
    destruct Hg as [iv1 [E1 Hg1]].
    rewrite am_find_merge by assumption. rewrite E1.
    destruct (am_find b m2) as [iv2 |] eqn:E2; simpl.
    + exists (LocationsSpec.ii_hull iv1 iv2). split; [reflexivity |].
      apply (proj1 (am_find_In _ _ _ _ Hs1)) in E1.
      apply (proj1 (am_find_In _ _ _ _ Hs2)) in E2.
      rewrite Forall_forall in Hf1, Hf2.
      destruct (Hf1 _ E1) as (_ & Hw1 & _). destruct (Hf2 _ E2) as (_ & Hw2 & _).
      apply LocationsSpec.ii_hull_sound. left. exact Hg1.
    + exists iv1. split; [reflexivity | exact Hg1].
Qed.

Lemma ab_join_sound_r : forall a1 a2 b o,
  wf_addr a1 -> wf_addr a2 -> gamma_addr a2 b o -> gamma_addr (ab_join a1 a2) b o.
Proof.
  intros [bs1 org1 | m1] [bs2 org2 | m2] b o H1 H2 Hg; cbn [ab_join gamma_addr] in *.
  - apply MemoryZone.bs_union_mem; [exact H1 | exact H2 | right; exact Hg].
  - destruct H2 as [Hs2 Hf2]. destruct Hg as [iv [E2 _]].
    apply MemoryZone.bs_union_mem; [exact H1 | apply wf_bs_of_map_keys; split; assumption |].
    right. simpl. eapply am_find_some_key; eassumption.
  - apply MemoryZone.bs_union_mem; [apply wf_bs_of_map_keys; exact H1 | exact H2 | right; exact Hg].
  - destruct H1 as [Hs1 Hf1]. destruct H2 as [Hs2 Hf2].
    destruct Hg as [iv2 [E2 Hg2]].
    rewrite am_find_merge by assumption. rewrite E2.
    destruct (am_find b m1) as [iv1 |] eqn:E1; simpl.
    + exists (LocationsSpec.ii_hull iv1 iv2). split; [reflexivity |].
      apply (proj1 (am_find_In _ _ _ _ Hs1)) in E1.
      apply (proj1 (am_find_In _ _ _ _ Hs2)) in E2.
      rewrite Forall_forall in Hf1, Hf2.
      destruct (Hf1 _ E1) as (_ & Hw1 & _). destruct (Hf2 _ E2) as (_ & Hw2 & _).
      apply LocationsSpec.ii_hull_sound. right. exact Hg2.
    + exists iv2. split; [reflexivity | exact Hg2].
Qed.

Definition ab_shift (delta : ival_in) (a : addr_bits) : addr_bits :=
  match delta with
  | IBot => LocationsSpec.ab_bottom
  | _ => LocationsSpec.ab_map_ival (fun iv => ii_add iv delta) a
  end.

Lemma ab_shift_wf : forall delta a,
  wf_ival_in delta -> wf_addr a -> wf_addr (ab_shift delta a).
Proof.
  intros [| lo hi r m] a Hwd Hwa; simpl; [apply LocationsSpec.ab_bottom_wf |].
  apply LocationsSpec.ab_map_ival_wf; [intros iv _; apply ii_add_wf | exact Hwa].
Qed.

Lemma ab_shift_sound : forall delta a b o d,
  wf_ival_in delta -> wf_addr a ->
  gamma_addr a b o -> gamma_ival_in delta d ->
  gamma_addr (ab_shift delta a) b (o + d).
Proof.
  intros [| lo hi r m] a b o d Hwd Hwa Ha Hd; [contradiction |].
  destruct a as [bs org | mm]; cbn [ab_shift LocationsSpec.ab_map_ival gamma_addr] in *;
    [exact Ha |].
  destruct Hwa as [Hs Hf]. destruct Ha as [iv [E Ho]].
  pose proof E as Ein.
  apply (proj1 (am_find_In _ _ _ _ Hs)) in Ein.
  rewrite Forall_forall in Hf. destruct (Hf _ Ein) as (_ & Hwiv & _).
  pose proof (ii_add_sound iv (IRange lo hi r m) o d Hwiv Hwd Ho Hd) as Hadd.
  destruct (ii_add iv (IRange lo hi r m)) eqn:Eadd; [contradiction |].
  exists (IRange lo0 hi0 rem modu). split; [| exact Hadd].
  unfold LocationsSpec.afm. rewrite am_find_filter_map by exact Hs.
  rewrite E, Eadd. reflexivity.
Qed.

Definition ab_add_null_zero (a : addr_bits) : addr_bits :=
  LocationsSpec.ab_add base_null ii_zero a.

Lemma ab_add_null_zero_wf : forall a, wf_addr a -> wf_addr (ab_add_null_zero a).
Proof.
  intros a Hwa. apply LocationsSpec.ab_add_wf;
    [unfold base_null, CvalTypes.base_null; lia | apply ii_zero_wf | exact Hwa].
Qed.

Lemma ab_add_null_zero_null : forall a, wf_addr a -> gamma_addr (ab_add_null_zero a) base_null 0.
Proof.
  intros a Hwa. apply LocationsSpec.ab_add_new;
    [unfold base_null, CvalTypes.base_null; lia | exact Hwa
     | apply ii_zero_gamma; reflexivity].
Qed.

Lemma ab_add_null_zero_keep : forall a b o,
  wf_addr a -> gamma_addr a b o -> gamma_addr (ab_add_null_zero a) b o.
Proof.
  intros a b o Hwa Hg. apply LocationsSpec.ab_add_keep; [exact Hwa | exact Hg].
Qed.

(** ========================================================================= *)
(** Section 3: Result records and dynamic heap environment                    *)
(** ========================================================================= *)

(** Return bundle for memory builtins ([memcpy], [memmove], [memset]). *)
Record mem_builtin_res : Type := mk_mem_res {
  mbr_ret : option addr_bytes;
  mbr_state : model;
  mbr_sure_zone : zone;
  mbr_over_zone : zone
}.

(** Search parameters matching [Builtins_string.kind]. *)
Record str_search_kind : Type := mk_str_kind {
  sk_search : ival_in;
  sk_stop_at_0 : bool;
  sk_char_bits : Z;
  sk_signed : bool;
  sk_limit : option ival_in
}.

(** Per-base search result matching [Builtins_string.t]. *)
Record str_search_res : Type := mk_str_res {
  sr_null : bool;
  sr_offset : ival_in;
  sr_length : ival_in;
  sr_alarm : bool
}.

(** Final string builtin return value and alarm flag. *)
Record str_builtin_res : Type := mk_str_builtin_res {
  sbr_val : addr_bytes;
  sbr_alarm : bool
}.

(** Dynamic allocation region matching [Base.deallocation]. *)
Inductive alloc_region : Type :=
| AR_Malloc
| AR_VLA
| AR_Alloca.

Definition alloc_region_eqb (r1 r2 : alloc_region) : bool :=
  match r1, r2 with
  | AR_Malloc, AR_Malloc
  | AR_VLA, AR_VLA
  | AR_Alloca, AR_Alloca => true
  | _, _ => false
  end.

Definition is_auto_region (r : alloc_region) : bool :=
  match r with
  | AR_VLA | AR_Alloca => true
  | AR_Malloc => false
  end.

(** Allocation strategy matching [-eva-alloc-builtin]. *)
Inductive alloc_mode : Type :=
| AM_Fresh
| AM_FreshWeak
| AM_ByStack
| AM_Imprecise.

(** Metadata of one dynamically allocated base. *)
Record alloc_meta : Type := mk_alloc_meta {
  am_region : alloc_region;
  am_weak : bool;
  am_min_alloc : Z;
  am_max_alloc : Z;
  am_stack_id : Z
}.

Definition wf_alloc_meta (m : alloc_meta) : Prop :=
  -1 <= am_min_alloc m /\ am_min_alloc m <= am_max_alloc m.

Definition alloc_meta_to_base_info (m : alloc_meta) : base_info :=
  mk_base_info BKAllocated
    (VVariable (am_weak m) (am_min_alloc m) (am_max_alloc m))
    false.

(** Dynamic heap environment extending a static [model_env]. *)
Record heap_env : Type := mk_heap_env {
  he_base : model_env;
  he_dyn : list (base_id * alloc_meta);
  he_next_base : base_id;
  he_weakest_malloc : option base_id;
  he_weakest_vla : option base_id;
  he_weakest_alloca : option base_id;
  he_max_byte_size : Z;
  he_mlevel : Z;
  he_alloc_returns_null : bool;
  he_alignof : base_id -> Z
}.

Definition heap_model_env (he : heap_env) : model_env :=
  fun b =>
    match am_find b (he_dyn he) with
    | Some m => alloc_meta_to_base_info m
    | None => he_base he b
    end.

Definition opt_weakest_wf (he : heap_env) (reg : alloc_region) (ob : option base_id) : Prop :=
  match ob with
  | None => True
  | Some b =>
      0 < b /\ b < he_next_base he /\
      exists m, am_find b (he_dyn he) = Some m /\
                am_region m = reg /\ am_weak m = true
  end.

Definition wf_heap_env (he : heap_env) : Prop :=
  wf_env (he_base he) /\
  sorted_keys (he_dyn he) /\
  0 < he_next_base he /\
  0 < he_max_byte_size he /\
  0 <= he_mlevel he /\
  Forall (fun kv => 0 < fst kv /\ fst kv < he_next_base he /\ wf_alloc_meta (snd kv)) (he_dyn he) /\
  (forall b, he_next_base he <= b -> bi_kind (he_base he b) = BKAllocated /\ bi_validity (he_base he b) = VInvalid) /\
  opt_weakest_wf he AR_Malloc (he_weakest_malloc he) /\
  opt_weakest_wf he AR_VLA (he_weakest_vla he) /\
  opt_weakest_wf he AR_Alloca (he_weakest_alloca he).

Lemma wf_heap_model_env : forall he, wf_heap_env he -> wf_env (heap_model_env he).
Proof.
  intros he (Henv & Hs & Hnb & _ & _ & Hf & _) b Hb.
  unfold heap_model_env.
  destruct (am_find b (he_dyn he)) as [m |] eqn:E.
  - apply (proj1 (am_find_In _ _ _ _ Hs)) in E.
    rewrite Forall_forall in Hf. destruct (Hf _ E) as (Hbpos & _ & Hmn & Hmx).
    simpl in Hbpos, Hmn, Hmx. unfold alloc_meta_to_base_info, wf_base_info. simpl.
    split; [split; assumption |].
    split; [split; [intro Heq; unfold base_null, CvalTypes.base_null in Heq; exfalso; lia | intro; discriminate]
           | intro; reflexivity].
  - apply Henv. exact Hb.
Qed.

Record alloc_state : Type := mk_alloc_state {
  as_heap : heap_env;
  as_model : model
}.

Definition wf_alloc_state (st : alloc_state) : Prop :=
  wf_heap_env (as_heap st) /\ wf_model (heap_model_env (as_heap st)) (as_model st).

Record alloc_outcome : Type := mk_alloc_outcome {
  ao_ret : option addr_bytes;
  ao_state : alloc_state
}.

Record alloc_builtin_res : Type := mk_alloc_res {
  abr_outcomes : list alloc_outcome;
  abr_alarm : bool
}.

Inductive freeable_truth : Type :=
| FT_True
| FT_False
| FT_Unknown.

(** ========================================================================= *)
(** Section 4: Concrete semantics of memory, string, and malloc builtins      *)
(** ========================================================================= *)

(** Concrete [memcpy]/[memmove] of [n_bits] bits from [(bs, os)] in pre-state
    [cs] to [(bd, od)]. Reading from pre-state [cs] directly gives simultaneous
    overlapping [memmove] semantics as well as non-overlapping [memcpy]. *)
Definition cs_memcpy_bits (cs : cstate) (bs os bd od n_bits : Z) : cstate :=
  if Z.leb n_bits 0 then cs
  else cs_write cs bd od n_bits (cs_read cs bs os).

(** Concrete [memset] of [n_bytes] bytes of [(byte_val mod 256)] starting at
    bit offset [od] in block [M], with endianness [le]. *)
Definition mem_memset_bytes (le : bool) (M : mem) (od byte_val n_bytes : Z) : mem :=
  fun p =>
    if (od <=? p) && (p <? od + 8 * n_bytes)
    then cword_of_Z le 8 (byte_val mod 256) ((p - od) mod 8)
    else M p.

Definition cs_memset_bytes (le : bool) (cs : cstate) (bd od byte_val n_bytes : Z) : cstate :=
  if Z.leb n_bytes 0 then cs
  else cs_set_mem cs bd (mem_memset_bytes le (cs_mem cs bd) od byte_val n_bytes).

Lemma cs_memset_bytes_byte : forall le cs bd od byte_val n_bytes k,
  0 <= k < n_bytes ->
  cword_eq_on 8
    (cs_read (cs_memset_bytes le cs bd od byte_val n_bytes) bd (od + 8 * k))
    (cword_of_Z le 8 (byte_val mod 256)).
Proof.
  intros le cs bd od byte_val n_bytes k Hk j Hj.
  unfold cs_memset_bytes. destruct (Z.leb_spec n_bytes 0); [lia |].
  unfold cs_read, cs_set_mem, mem_read_slice, mem_memset_bytes. cbn [cs_mem].
  rewrite Z.eqb_refl.
  replace (od <=? od + 8 * k + j) with true by (symmetry; apply Z.leb_le; lia).
  replace (od + 8 * k + j <? od + 8 * n_bytes) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [andb].
  replace (od + 8 * k + j - od) with (j + k * 8) by lia.
  rewrite Z_mod_plus_full, (Z.mod_small j 8) by lia. reflexivity.
Qed.

Lemma cs_memset_bytes_outside : forall le cs bd od byte_val n_bytes b p,
  (b <> bd \/ p < od \/ od + 8 * n_bytes <= p) ->
  cs_mem (cs_memset_bytes le cs bd od byte_val n_bytes) b p = cs_mem cs b p.
Proof.
  intros le cs bd od byte_val n_bytes b p Hout.
  unfold cs_memset_bytes. destruct (Z.leb_spec n_bytes 0); [reflexivity |].
  unfold cs_set_mem, mem_memset_bytes. cbn [cs_mem].
  destruct (Z.eqb_spec b bd) as [Eb | Eb]; [| reflexivity].
  subst b. destruct Hout as [Hne | [Hlo | Hhi]]; [contradiction | |].
  - replace (od <=? p) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - replace (p <? od + 8 * n_bytes) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. reflexivity.
Qed.

(** Concrete character value [v] stored at bit offset [o] of width [w] bits. *)
Definition mem_char_at (le : bool) (M : mem) (o w : Z) (signed : bool) (v : Z) : Prop :=
  0 < w /\
  c_wrap_int w signed v = v /\
  cword_eq_on w (mem_read_slice M o) (cword_of_Z le w v).

(** Concrete character scan result: either [Found] at index [k] characters
    (bit offset [o_start + k * w]), or [NotFound] after [k] characters
    (hitting NUL when [stop_at_0 = true], or hitting [limit_chars]). *)
Inductive concrete_scan_outcome : Type :=
| CSO_Found (k : Z)
| CSO_NotFound (k : Z).

Definition concrete_scan_spec (le : bool) (M : mem) (val : base_validity)
  (o_start w : Z) (signed stop_at_0 : bool) (target : Z) (limit_chars : option Z)
  (out : concrete_scan_outcome) : Prop :=
  0 < w /\
  match out with
  | CSO_Found k =>
      0 <= k /\
      (match limit_chars with Some lim => k < lim | None => True end) /\
      valid_access val (o_start + k * w) w /\
      mem_char_at le M (o_start + k * w) w signed (c_wrap_int w signed target) /\
      (forall j, 0 <= j < k ->
         valid_access val (o_start + j * w) w /\
         exists vj, mem_char_at le M (o_start + j * w) w signed vj /\
                    vj <> c_wrap_int w signed target /\
                    (stop_at_0 = true -> vj <> 0))
  | CSO_NotFound k =>
      0 <= k /\
      (forall j, 0 <= j < k ->
         valid_access val (o_start + j * w) w /\
         exists vj, mem_char_at le M (o_start + j * w) w signed vj /\
                    vj <> c_wrap_int w signed target /\
                    (stop_at_0 = true -> vj <> 0)) /\
      ((limit_chars = Some k) \/
       (stop_at_0 = true /\
        (match limit_chars with Some lim => k < lim | None => True end) /\
        valid_access val (o_start + k * w) w /\
        mem_char_at le M (o_start + k * w) w signed 0 /\
        c_wrap_int w signed target <> 0))
  end.

(** Concrete heap state pairing [cstate] with dynamic allocation metadata
    (region and exact byte size of each live dynamic block). *)
Record cheap_state : Type := mk_cheap_state {
  chs_cstate : cstate;
  chs_dyn : base_id -> option (alloc_region * Z)
}.

Definition gamma_alloc_state (le : bool) (st : alloc_state) (chs : cheap_state) : Prop :=
  gamma_model (heap_model_env (as_heap st)) le (as_model st) (chs_cstate chs) /\
  (forall b reg sz, chs_dyn chs b = Some (reg, sz) ->
     0 < b /\ 0 <= sz /\ cs_live (chs_cstate chs) b = true /\
     exists m, am_find b (he_dyn (as_heap st)) = Some m /\
               am_region m = reg /\
               am_min_alloc m <= 8 * sz - 1 /\
               8 * sz - 1 <= am_max_alloc m) /\
  (forall b, chs_dyn chs b = None ->
     am_find b (he_dyn (as_heap st)) <> None ->
     cs_live (chs_cstate chs) b = false).
