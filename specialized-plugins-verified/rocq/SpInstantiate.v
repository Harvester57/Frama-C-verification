From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpInstantiate: Verified stdlib specialization for Frama-C Instantiate.

    Covers Stage 46 defects SP-10..SP-14:
    - SP-10: memmove postcondition must reference pre-state (\old(src[j]))
             rather than post-state src[j] to stay sound under overlap.
    - SP-11: memset must always enforce len mod sizeof(T) = 0 (including
             char[N]) and must not emit out-of-range 0xFF values for _Bool
             or unsigned bitfields.
    - SP-12: memcmp biconditional (\result == 0 <==> s1[j] == s2[j]) is
             admissible only for types with unique byte representations
             (rejecting padding structs, IEEE-754 floats, unions, _Bool,
             and bitfields).
    - SP-13: calloc element count must be (num * size) / sizeof(T) with
             size > 0 and non-union type; never_allocable must use
             disjunction (i < 0 || max_sz < i) instead of conjunction.
    - SP-14: Specialization must reject user-defined functions with bodies,
             zero-sized types (empty structs), flexible array members,
             function types, unsized arrays, and Of_null key arguments. *)

(** ** Typed C representation model *)

Inductive sp_ctype : Type :=
  | CTChar
  | CTInt
  | CTBool
  | CTBitfield (w : Z)
  | CTFloat
  | CTStruct (sz : Z) (has_pad : bool) (has_fam : bool)
  | CTUnion (sz : Z)
  | CTArray (elem_sz : Z) (opt_len : option Z)
  | CTFun
  | CTVoid.

Definition ct_sizeof (t : sp_ctype) : Z :=
  match t with
  | CTChar => 1
  | CTInt => 4
  | CTBool => 1
  | CTBitfield _ => 4
  | CTFloat => 8
  | CTStruct sz _ _ => sz
  | CTUnion sz => sz
  | CTArray elem_sz opt_len =>
      match opt_len with
      | Some n => elem_sz * n
      | None => 0
      end
  | CTFun => 0
  | CTVoid => 0
  end.

Definition ct_has_unique_repr (t : sp_ctype) : bool :=
  match t with
  | CTChar => true
  | CTInt => true
  | CTBool => false
  | CTBitfield _ => false
  | CTFloat => false
  | CTStruct sz has_pad has_fam => (0 <? sz) && negb has_pad && negb has_fam
  | CTUnion _ => false
  | CTArray elem_sz opt_len =>
      match opt_len with
      | Some n => (0 <? elem_sz) && (0 <? n)
      | None => false
      end
  | CTFun => false
  | CTVoid => false
  end.

Definition ct_all_ones_valid (t : sp_ctype) : bool :=
  match t with
  | CTChar => true
  | CTInt => true
  | CTBool => false
  | CTBitfield _ => false
  | CTFloat => false
  | CTStruct sz has_pad has_fam => (0 <? sz) && negb has_pad && negb has_fam
  | CTUnion _ => false
  | CTArray elem_sz opt_len =>
      match opt_len with
      | Some n => (0 <? elem_sz) && (0 <? n)
      | None => false
      end
  | CTFun => false
  | CTVoid => false
  end.

Definition ct_has_fam (t : sp_ctype) : bool :=
  match t with
  | CTStruct _ _ has_fam => has_fam
  | _ => false
  end.

Definition ct_is_union (t : sp_ctype) : bool :=
  match t with
  | CTUnion _ => true
  | _ => false
  end.

Definition ct_is_char_composed (t : sp_ctype) : bool :=
  match t with
  | CTChar => true
  | CTArray elem_sz (Some n) => Z.eqb elem_sz 1 && (0 <? n)
  | _ => false
  end.

Definition ct_is_complete_non_void (t : sp_ctype) : bool :=
  match t with
  | CTVoid => false
  | CTArray _ None => false
  | _ => true
  end.

Definition ct_supported_inst (t : sp_ctype) : bool :=
  match t with
  | CTChar => true
  | CTInt => true
  | CTBool => true
  | CTBitfield w => (0 <? w) && (w <=? 32)
  | CTFloat => true
  | CTStruct sz _ has_fam => (0 <? sz) && negb has_fam
  | CTUnion sz => 0 <? sz
  | CTArray elem_sz opt_len =>
      match opt_len with
      | Some n => (0 <? elem_sz) && (0 <? n)
      | None => false
      end
  | CTFun => false
  | CTVoid => false
  end.

Lemma ct_supported_inst_sizeof_pos : forall t,
  ct_supported_inst t = true -> 0 < ct_sizeof t.
Proof.
  intros t H. destruct t; simpl in *; try lia; try discriminate.
  - destruct opt_len as [n |]; [| discriminate].
    apply andb_true_iff in H. destruct H as [He Hn].
    apply Z.ltb_lt in He. apply Z.ltb_lt in Hn. nia.
Qed.

Lemma ct_has_unique_repr_sizeof_pos : forall t,
  ct_has_unique_repr t = true -> 0 < ct_sizeof t.
Proof.
  intros t H. destruct t; simpl in *; try lia; try discriminate.
  - destruct opt_len as [n |]; [| discriminate].
    apply andb_true_iff in H. destruct H as [He Hn].
    apply Z.ltb_lt in He. apply Z.ltb_lt in Hn. nia.
Qed.

Lemma ct_all_ones_valid_sizeof_pos : forall t,
  ct_all_ones_valid t = true -> 0 < ct_sizeof t.
Proof.
  intros t H. destruct t; simpl in *; try lia; try discriminate.
  - destruct opt_len as [n |]; [| discriminate].
    apply andb_true_iff in H. destruct H as [He Hn].
    apply Z.ltb_lt in He. apply Z.ltb_lt in Hn. nia.
Qed.

(** ** Byte-slice equality and memmove / memcpy verification (SP-10) *)

Fixpoint bmem_slice_eqb (m1 m2 : bmem) (a1 a2 : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S k => Z.eqb (m1 a1) (m2 a2) && bmem_slice_eqb m1 m2 (a1 + 1) (a2 + 1) k
  end.

Lemma bmem_slice_eqb_iff : forall m1 m2 a1 a2 n,
  bmem_slice_eqb m1 m2 a1 a2 n = true <->
  (forall k, 0 <= k < Z.of_nat n -> m1 (a1 + k) = m2 (a2 + k)).
Proof.
  intros m1 m2 a1 a2 n. revert a1 a2.
  induction n as [| n IH]; intros a1 a2; simpl.
  - split; [intros _ k Hk; lia | intros _; reflexivity].
  - rewrite andb_true_iff, Z.eqb_eq, IH. split.
    + intros [H0 Htl] k Hk.
      destruct (Z.eq_dec k 0) as [Hz | Hnz].
      * subst. rewrite !Z.add_0_r. exact H0.
      * replace (a1 + k) with (a1 + 1 + (k - 1)) by lia.
        replace (a2 + k) with (a2 + 1 + (k - 1)) by lia.
        apply Htl. lia.
    + intro H. split.
      * specialize (H 0 ltac:(lia)). rewrite !Z.add_0_r in H. exact H.
      * intros k Hk.
        replace (a1 + 1 + k) with (a1 + (k + 1)) by lia.
        replace (a2 + 1 + k) with (a2 + (k + 1)) by lia.
        apply H. lia.
Qed.

Fixpoint bmem_elems_eqb
  (m_dst m_src : bmem) (dst src elem_sz : Z) (count : nat) : bool :=
  match count with
  | O => true
  | S k =>
      bmem_slice_eqb m_dst m_src dst src (Z.to_nat elem_sz) &&
      bmem_elems_eqb m_dst m_src (dst + elem_sz) (src + elem_sz) elem_sz k
  end.

Lemma bmem_elems_eqb_iff : forall m_dst m_src dst src elem_sz count,
  0 < elem_sz ->
  (bmem_elems_eqb m_dst m_src dst src elem_sz count = true <->
   forall j k,
     0 <= j < Z.of_nat count ->
     0 <= k < elem_sz ->
     m_dst (dst + j * elem_sz + k) = m_src (src + j * elem_sz + k)).
Proof.
  intros m_dst m_src dst src elem_sz count Hsz.
  revert dst src. induction count as [| n IH]; intros dst src; simpl.
  - split; [intros _ j k Hj _; lia | intros _; reflexivity].
  - rewrite andb_true_iff, bmem_slice_eqb_iff, IH, Z2Nat.id by lia.
    split.
    + intros [H0 Htl] j k Hj Hk.
      destruct (Z.eq_dec j 0) as [Hz | Hnz].
      * subst. rewrite !Z.mul_0_l, !Z.add_0_r. apply H0. exact Hk.
      * replace (dst + j * elem_sz + k)
          with (dst + elem_sz + (j - 1) * elem_sz + k) by lia.
        replace (src + j * elem_sz + k)
          with (src + elem_sz + (j - 1) * elem_sz + k) by lia.
        apply Htl; lia.
    + intro H. split.
      * intros k Hk. specialize (H 0 k ltac:(lia) Hk).
        rewrite !Z.mul_0_l, !Z.add_0_r in H. exact H.
      * intros j k Hj Hk.
        replace (dst + elem_sz + j * elem_sz + k)
          with (dst + (j + 1) * elem_sz + k) by lia.
        replace (src + elem_sz + j * elem_sz + k)
          with (src + (j + 1) * elem_sz + k) by lia.
        apply H; lia.
Qed.

(** Verified memmove postcondition references pre-state [m_pre] (\old(src[j])). *)
Definition inst_memmove_post
  (m_pre m_post : bmem) (dst src elem_sz count : Z) : bool :=
  if (0 <? elem_sz) && (0 <=? count)
  then bmem_elems_eqb m_post m_pre dst src elem_sz (Z.to_nat count)
  else false.

(** Upstream buggy memmove postcondition references post-state [m_post] for src. *)
Definition inst_memmove_post_upstream
  (m_post : bmem) (dst src elem_sz count : Z) : bool :=
  if (0 <? elem_sz) && (0 <=? count)
  then bmem_elems_eqb m_post m_post dst src elem_sz (Z.to_nat count)
  else false.

Theorem instantiate_memmove_sound :
  forall m_pre dst src elem_sz len,
    0 < elem_sz ->
    0 <= len ->
    len mod elem_sz = 0 ->
    let m_post := bmem_copy m_pre dst src len in
    let count := len / elem_sz in
    inst_memmove_post m_pre m_post dst src elem_sz count = true /\
    (forall j k,
       0 <= j < count ->
       0 <= k < elem_sz ->
       m_post (dst + j * elem_sz + k) = m_pre (src + j * elem_sz + k)) /\
    (forall a, (a < dst \/ dst + len <= a) -> m_post a = m_pre a).
Proof.
  intros m_pre dst src elem_sz len Hsz Hlen Hmod.
  cbv zeta.
  assert (Hcnt_nonneg : 0 <= len / elem_sz) by (apply Z.div_pos; lia).
  assert (Hmul : elem_sz * (len / elem_sz) = len).
  { pose proof (Z.div_mod len elem_sz ltac:(lia)) as Hdm. lia. }
  assert (Helem :
    forall j k,
      0 <= j < len / elem_sz ->
      0 <= k < elem_sz ->
      bmem_copy m_pre dst src len (dst + j * elem_sz + k) =
      m_pre (src + j * elem_sz + k)).
  { intros j k Hj Hk.
    replace (dst + j * elem_sz + k) with (dst + (j * elem_sz + k)) by lia.
    replace (src + j * elem_sz + k) with (src + (j * elem_sz + k)) by lia.
    apply bmem_copy_in_range. nia. }
  repeat split.
  - unfold inst_memmove_post.
    assert (H1 : (0 <? elem_sz) = true) by (apply Z.ltb_lt; lia).
    assert (H2 : (0 <=? len / elem_sz) = true) by (apply Z.leb_le; lia).
    rewrite H1, H2. simpl.
    apply bmem_elems_eqb_iff; [exact Hsz |].
    intros j k Hj Hk. rewrite Z2Nat.id in Hj by lia.
    apply Helem; assumption.
  - exact Helem.
  - intros a Hout. apply bmem_copy_outside. exact Hout.
Qed.

Theorem instantiate_memcpy_sound :
  forall m_pre dst src elem_sz len,
    0 < elem_sz ->
    0 <= len ->
    len mod elem_sz = 0 ->
    (dst + len <= src \/ src + len <= dst) ->
    let m_post := bmem_copy m_pre dst src len in
    let count := len / elem_sz in
    inst_memmove_post m_pre m_post dst src elem_sz count = true /\
    inst_memmove_post_upstream m_post dst src elem_sz count = true.
Proof.
  intros m_pre dst src elem_sz len Hsz Hlen Hmod Hsep.
  cbv zeta.
  pose proof (instantiate_memmove_sound m_pre dst src elem_sz len Hsz Hlen Hmod)
    as [Hpost [Helem Hframe]].
  split; [exact Hpost |].
  assert (Hcnt_nonneg : 0 <= len / elem_sz) by (apply Z.div_pos; lia).
  assert (Hmul : elem_sz * (len / elem_sz) = len).
  { pose proof (Z.div_mod len elem_sz ltac:(lia)) as Hdm. lia. }
  unfold inst_memmove_post_upstream.
  assert (H1 : (0 <? elem_sz) = true) by (apply Z.ltb_lt; lia).
  assert (H2 : (0 <=? len / elem_sz) = true) by (apply Z.leb_le; lia).
  rewrite H1, H2. simpl.
  apply bmem_elems_eqb_iff; [exact Hsz |].
  intros j k Hj Hk. rewrite Z2Nat.id in Hj by lia.
  rewrite Helem by assumption.
  symmetry. apply Hframe. nia.
Qed.

(** SP-10 negative witness: overlapping memmove(a + 1, a, 2) on [1; 2; 3]. *)
Definition sp10_mem_pre : bmem :=
  fun a =>
    if Z.eqb a 0 then 1
    else if Z.eqb a 1 then 2
    else if Z.eqb a 2 then 3
    else 0.

Theorem sp10_memmove_upstream_unsound_witness :
  let m_post := bmem_copy sp10_mem_pre 1 0 2 in
  m_post 2 = 2 /\
  inst_memmove_post sp10_mem_pre m_post 1 0 1 2 = true /\
  inst_memmove_post_upstream m_post 1 0 1 2 = false.
Proof.
  cbv zeta. repeat split; reflexivity.
Qed.

Theorem sp10_upstream_post_derives_false_elem :
  forall m_post,
    m_post 0 = 1 ->
    inst_memmove_post_upstream m_post 1 0 1 2 = true ->
    m_post 2 = 1.
Proof.
  intros m_post H0 Hup. unfold inst_memmove_post_upstream in Hup.
  simpl in Hup. rewrite !andb_true_iff, !Z.eqb_eq in Hup.
  destruct Hup as [[H10 _] [[H21 _] _]]. lia.
Qed.

(** ** memset alignment and 0xFF value-domain verification (SP-11) *)

(** Verified memset always enforces len mod sizeof(t) = 0, even for char[N]. *)
Definition inst_memset_aligned (t : sp_ctype) (len : Z) : bool :=
  let sz := ct_sizeof t in
  (0 <? sz) && (0 <=? len) && Z.eqb (len mod sz) 0.

(** Upstream memset omits aligned_end for char[N] (any_char_composed_type). *)
Definition inst_memset_aligned_upstream (t : sp_ctype) (len : Z) : bool :=
  if ct_is_char_composed t then (0 <=? len)
  else
    let sz := ct_sizeof t in
    (0 <? sz) && (0 <=? len) && Z.eqb (len mod sz) 0.

Definition inst_memset_assigns_bytes (t : sp_ctype) (len : Z) : Z :=
  let sz := ct_sizeof t in
  if 0 <? sz then (len / sz) * sz else 0.

Definition ct_val_in_domain (t : sp_ctype) (v : Z) : bool :=
  match t with
  | CTChar => (0 <=? v) && (v <=? 255)
  | CTInt => (0 <=? v) && (v <=? 4294967295)
  | CTBool => Z.eqb v 0 || Z.eqb v 1
  | CTBitfield w =>
      (0 <? w) && (w <=? 32) && (0 <=? v) && (v <=? Z.pow 2 w - 1)
  | CTFloat => Z.eqb v 0
  | CTStruct sz _ has_fam => (0 <? sz) && negb has_fam && (0 <=? v) && (v <=? 255)
  | CTUnion _ => false
  | CTArray elem_sz opt_len =>
      match opt_len with
      | Some n => (0 <? elem_sz) && (0 <? n) && (0 <=? v) && (v <=? 255)
      | None => false
      end
  | CTFun => false
  | CTVoid => false
  end.

(** Verified memset byte-value postcondition generator:
    - Rejects 0xFF on _Bool (and floats, unions, padding/FAM structs).
    - Masks 0xFF on unsigned bitfield of width w to 2^w - 1. *)
Definition inst_memset_byte_val (t : sp_ctype) (byte_val : Z) : option Z :=
  let b := byte_val mod 256 in
  if Z.eqb b 0 then
    if ct_supported_inst t && negb (ct_is_union t) then Some 0 else None
  else if Z.eqb b 255 then
    match t with
    | CTChar => Some 255
    | CTInt => Some 4294967295
    | CTBitfield w =>
        if (0 <? w) && (w <=? 32) then Some (Z.pow 2 w - 1) else None
    | CTBool => None
    | _ => if ct_all_ones_valid t then Some 255 else None
    end
  else
    if ct_is_char_composed t then Some b else None.

(** Upstream buggy memset byte-value generator:
    - Emits 255 for _Bool and 4294967295 (UINT_MAX) for any bitfield. *)
Definition inst_memset_byte_val_upstream (t : sp_ctype) (byte_val : Z) : option Z :=
  let b := byte_val mod 256 in
  if Z.eqb b 0 then
    if ct_is_complete_non_void t && negb (ct_is_union t) then Some 0 else None
  else if Z.eqb b 255 then
    match t with
    | CTChar => Some 255
    | CTInt => Some 4294967295
    | CTBool => Some 255
    | CTBitfield _ => Some 4294967295
    | CTStruct _ _ _ => Some 255
    | CTArray _ (Some _) => Some 255
    | _ => None
    end
  else
    if ct_is_char_composed t then Some b else None.

Lemma z_pow2_pos : forall w, 0 < w -> 1 <= Z.pow 2 w.
Proof.
  intros w Hw.
  assert (H : 2 ^ 0 <= 2 ^ w) by (apply Z.pow_le_mono_r; lia).
  simpl in H. lia.
Qed.

Theorem instantiate_memset_sound :
  (forall m dst val t len,
     inst_memset_aligned t len = true ->
     let m_post := bmem_set m dst val len in
     let covered := inst_memset_assigns_bytes t len in
     covered = len /\
     (forall i, 0 <= i < covered -> m_post (dst + i) = val mod 256) /\
     (forall a, (a < dst \/ dst + covered <= a) -> m_post a = m a)) /\
  (forall t byte_val v,
     inst_memset_byte_val t byte_val = Some v ->
     ct_val_in_domain t v = true).
Proof.
  split.
  - intros m dst val t len Hal. cbv zeta.
    unfold inst_memset_aligned in Hal.
    rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le, Z.eqb_eq in Hal.
    destruct Hal as [[Hsz Hlen] Hmod].
    assert (Hcov : inst_memset_assigns_bytes t len = len).
    { unfold inst_memset_assigns_bytes.
      assert (Hlt : (0 <? ct_sizeof t) = true) by (apply Z.ltb_lt; exact Hsz).
      rewrite Hlt.
      pose proof (Z.div_mod len (ct_sizeof t) ltac:(lia)) as Hdm. lia. }
    rewrite Hcov. repeat split.
    + intros i Hi. apply bmem_set_in_range. exact Hi.
    + intros a Hout. apply bmem_set_outside. exact Hout.
  - intros t byte_val v Hval.
    unfold inst_memset_byte_val in Hval.
    set (b := byte_val mod 256) in *.
    assert (Hb_rng : 0 <= b < 256) by (apply Z.mod_pos_bound; lia).
    destruct (Z.eqb b 0) eqn:Hb0.
    + destruct (ct_supported_inst t && negb (ct_is_union t)) eqn:Hsup;
        [| discriminate].
      inversion Hval; subst.
      apply andb_true_iff in Hsup. destruct Hsup as [Hsup Hnu].
      destruct t; simpl in *; try reflexivity; try discriminate.
      * rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le in Hsup.
        destruct Hsup as [Hw1 Hw2].
        pose proof (z_pow2_pos w Hw1) as Hp.
        rewrite !andb_true_iff, Z.ltb_lt, !Z.leb_le. lia.
      * apply andb_true_iff in Hsup. destruct Hsup as [Hsz Hnf].
        rewrite Hsz, Hnf. reflexivity.
      * destruct opt_len as [n |]; [| discriminate].
        apply andb_true_iff in Hsup. destruct Hsup as [He Hn].
        rewrite He, Hn. reflexivity.
    + destruct (Z.eqb b 255) eqn:Hb255.
      * destruct t; simpl in *; try discriminate.
        -- inversion Hval; subst. reflexivity.
        -- inversion Hval; subst. reflexivity.
        -- destruct ((0 <? w) && (w <=? 32)) eqn:Hw; [| discriminate].
           inversion Hval; subst.
           rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le in Hw.
           destruct Hw as [Hw1 Hw2].
           pose proof (z_pow2_pos w Hw1) as Hp.
           simpl. rewrite !andb_true_iff, !Z.leb_le. lia.
        -- destruct ((0 <? sz) && negb has_pad && negb has_fam) eqn:Hs;
             [| discriminate].
           inversion Hval; subst.
           rewrite !andb_true_iff in Hs.
           destruct Hs as [[Hsz _] Hnf].
           rewrite Hsz, Hnf. reflexivity.
        -- destruct opt_len as [n |]; [| discriminate].
           destruct ((0 <? elem_sz) && (0 <? n)) eqn:Ha; [| discriminate].
           inversion Hval; subst. reflexivity.
      * destruct (ct_is_char_composed t) eqn:Hcc; [| discriminate].
        inversion Hval; subst.
        destruct t; simpl in *; try discriminate.
        -- rewrite andb_true_iff, !Z.leb_le. lia.
        -- destruct opt_len as [n |]; [| discriminate].
           rewrite andb_true_iff, Z.eqb_eq, Z.ltb_lt in Hcc.
           destruct Hcc as [He Hn]. subst.
           rewrite !andb_true_iff, !Z.ltb_lt, !Z.leb_le. lia.
Qed.

(** SP-11 negative witnesses:
    (a) char[4] with len = 6 bypasses upstream alignment and writes outside assigns;
    (b) _Bool with 0xFF yields 255 outside {0, 1};
    (c) 3-bit unsigned bitfield with 0xFF yields 4294967295 outside [0..7]. *)
Theorem sp11_memset_upstream_unsound_witnesses :
  let t_arr := CTArray 1 (Some 4) in
  inst_memset_aligned t_arr 6 = false /\
  inst_memset_aligned_upstream t_arr 6 = true /\
  inst_memset_assigns_bytes t_arr 6 = 4 /\
  bmem_set (fun _ => 0) 0 1 6 4 = 1 /\
  inst_memset_byte_val CTBool 255 = None /\
  inst_memset_byte_val_upstream CTBool 255 = Some 255 /\
  ct_val_in_domain CTBool 255 = false /\
  inst_memset_byte_val (CTBitfield 3) 255 = Some 7 /\
  inst_memset_byte_val_upstream (CTBitfield 3) 255 = Some 4294967295 /\
  ct_val_in_domain (CTBitfield 3) 4294967295 = false.
Proof.
  cbv zeta. repeat split; reflexivity.
Qed.

(** ** memcmp byte comparison and unique representation guard (SP-12) *)

Fixpoint bmem_cmp (m1 m2 : bmem) (a1 a2 : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k =>
      let b1 := m1 a1 mod 256 in
      let b2 := m2 a2 mod 256 in
      if Z.eqb b1 b2 then bmem_cmp m1 m2 (a1 + 1) (a2 + 1) k
      else b1 - b2
  end.

Lemma bmem_cmp_zero_iff : forall m1 m2 a1 a2 n,
  bmem_cmp m1 m2 a1 a2 n = 0 <->
  (forall k, 0 <= k < Z.of_nat n -> m1 (a1 + k) mod 256 = m2 (a2 + k) mod 256).
Proof.
  intros m1 m2 a1 a2 n. revert a1 a2.
  induction n as [| n IH]; intros a1 a2; simpl.
  - split; [intros _ k Hk; lia | intros _; reflexivity].
  - destruct (Z.eqb (m1 a1 mod 256) (m2 a2 mod 256)) eqn:Heq.
    + apply Z.eqb_eq in Heq. rewrite IH. split.
      * intros Htl k Hk.
        destruct (Z.eq_dec k 0) as [Hz | Hnz].
        -- subst. rewrite !Z.add_0_r. exact Heq.
        -- replace (a1 + k) with (a1 + 1 + (k - 1)) by lia.
           replace (a2 + k) with (a2 + 1 + (k - 1)) by lia.
           apply Htl. lia.
      * intros H k Hk.
        replace (a1 + 1 + k) with (a1 + (k + 1)) by lia.
        replace (a2 + 1 + k) with (a2 + (k + 1)) by lia.
        apply H. lia.
    + apply Z.eqb_neq in Heq. split.
      * intro Hdiff. exfalso. apply Heq. lia.
      * intro H. exfalso. apply Heq.
        specialize (H 0 ltac:(lia)). rewrite !Z.add_0_r in H. exact H.
Qed.

(** Semantic value equality at address for each C type:
    - Unique-representation types: exact byte equality over [0, sizeof t).
    - Padding struct (e.g. struct S { char c; int x; }): ignores padding
      bytes at offsets 1..3.
    - IEEE-754 double (CTFloat): equates +0.0 (all zero bytes) and -0.0
      (sign byte 7 = 128, bytes 0..6 = 0).
    - Union: compares only active member (byte 0).
    - _Bool: compares zero vs non-zero.
    - Bitfield(w): compares low w bits. *)
Definition is_pos_zero_f64 (m : bmem) (a : Z) : Prop :=
  forall k, 0 <= k < 8 -> m (a + k) mod 256 = 0.

Definition is_neg_zero_f64 (m : bmem) (a : Z) : Prop :=
  (forall k, 0 <= k < 7 -> m (a + k) mod 256 = 0) /\
  m (a + 7) mod 256 = 128.

Definition bmem_bytes_eq (m1 m2 : bmem) (a1 a2 len : Z) : Prop :=
  forall k, 0 <= k < len -> m1 (a1 + k) mod 256 = m2 (a2 + k) mod 256.

Definition ct_val_eq (t : sp_ctype) (m1 m2 : bmem) (a1 a2 : Z) : Prop :=
  match t with
  | CTChar => bmem_bytes_eq m1 m2 a1 a2 1
  | CTInt => bmem_bytes_eq m1 m2 a1 a2 4
  | CTBool =>
      Z.eqb (m1 a1 mod 256) 0 = Z.eqb (m2 a2 mod 256) 0
  | CTBitfield w =>
      (m1 a1 mod 256) mod (Z.pow 2 w) = (m2 a2 mod 256) mod (Z.pow 2 w)
  | CTFloat =>
      bmem_bytes_eq m1 m2 a1 a2 8 \/
      (is_pos_zero_f64 m1 a1 /\ is_neg_zero_f64 m2 a2) \/
      (is_neg_zero_f64 m1 a1 /\ is_pos_zero_f64 m2 a2)
  | CTStruct sz has_pad has_fam =>
      if has_fam then False
      else if has_pad then
        forall k, 0 <= k < sz -> (k = 0 \/ 4 <= k) ->
          m1 (a1 + k) mod 256 = m2 (a2 + k) mod 256
      else bmem_bytes_eq m1 m2 a1 a2 sz
  | CTUnion _ => m1 a1 mod 256 = m2 a2 mod 256
  | CTArray elem_sz (Some n) => bmem_bytes_eq m1 m2 a1 a2 (elem_sz * n)
  | CTArray _ None | CTFun | CTVoid => False
  end.

Definition inst_memcmp_iff_admissible (t : sp_ctype) : bool :=
  ct_has_unique_repr t.

Definition inst_memcmp_iff_upstream (t : sp_ctype) : bool :=
  ct_is_complete_non_void t.

Lemma unique_repr_val_eq_iff_bytes : forall t m1 m2 a1 a2,
  ct_has_unique_repr t = true ->
  (ct_val_eq t m1 m2 a1 a2 <-> bmem_bytes_eq m1 m2 a1 a2 (ct_sizeof t)).
Proof.
  intros t m1 m2 a1 a2 Hu.
  destruct t; simpl in *; try discriminate; try tauto.
  - rewrite !andb_true_iff in Hu. destruct Hu as [[Hsz Hnp] Hnf].
    destruct has_pad; [discriminate |].
    destruct has_fam; [discriminate |].
    tauto.
  - destruct opt_len as [n |]; [| discriminate]. tauto.
Qed.

Theorem instantiate_memcmp_sound :
  forall t m1 m2 a1 a2 count,
    inst_memcmp_iff_admissible t = true ->
    0 <= count ->
    (bmem_cmp m1 m2 a1 a2 (Z.to_nat (count * ct_sizeof t)) = 0 <->
     forall j, 0 <= j < count ->
       ct_val_eq t m1 m2 (a1 + j * ct_sizeof t) (a2 + j * ct_sizeof t)).
Proof.
  intros t m1 m2 a1 a2 count Hadm Hcnt.
  unfold inst_memcmp_iff_admissible in Hadm.
  pose proof (ct_has_unique_repr_sizeof_pos t Hadm) as Hsz.
  rewrite bmem_cmp_zero_iff, Z2Nat.id by nia.
  split.
  - intros Hbytes j Hj.
    apply unique_repr_val_eq_iff_bytes; [exact Hadm |].
    intros k Hk.
    replace (a1 + j * ct_sizeof t + k) with (a1 + (j * ct_sizeof t + k)) by lia.
    replace (a2 + j * ct_sizeof t + k) with (a2 + (j * ct_sizeof t + k)) by lia.
    apply Hbytes. nia.
  - intros Hvals i Hi.
    set (sz := ct_sizeof t) in *.
    set (j := i / sz).
    set (k := i mod sz).
    assert (Hdm : i = sz * j + k) by (apply Z.div_mod; lia).
    assert (Hk : 0 <= k < sz) by (apply Z.mod_pos_bound; lia).
    assert (Hj : 0 <= j < count).
    { split; [apply Z.div_pos; lia |].
      destruct (Z_lt_ge_dec j count); [exact l | nia]. }
    specialize (Hvals j Hj).
    apply unique_repr_val_eq_iff_bytes in Hvals; [| exact Hadm].
    specialize (Hvals k Hk).
    replace (a1 + i) with (a1 + j * sz + k) by lia.
    replace (a2 + i) with (a2 + j * sz + k) by lia.
    exact Hvals.
Qed.

(** SP-12 negative witnesses:
    (a) struct S { char c; int x; } with different padding bytes 0x00 vs 0xFF;
    (b) IEEE-754 +0.0 vs -0.0. *)
Definition sp12_pad_m1 : bmem :=
  fun a => if Z.eqb a 0 then 1 else if Z.eqb a 4 then 2 else 0.

Definition sp12_pad_m2 : bmem :=
  fun a =>
    if Z.eqb a 0 then 1
    else if Z.eqb a 4 then 2
    else if (1 <=? a) && (a <=? 3) then 255
    else 0.

Definition sp12_pos_zero : bmem := fun _ => 0.
Definition sp12_neg_zero : bmem := fun a => if Z.eqb a 7 then 128 else 0.

Theorem sp12_memcmp_upstream_unsound_witnesses :
  let t_pad := CTStruct 8 true false in
  inst_memcmp_iff_admissible t_pad = false /\
  inst_memcmp_iff_upstream t_pad = true /\
  ct_val_eq t_pad sp12_pad_m1 sp12_pad_m2 0 0 /\
  bmem_cmp sp12_pad_m1 sp12_pad_m2 0 0 8 = -255 /\
  inst_memcmp_iff_admissible CTFloat = false /\
  inst_memcmp_iff_upstream CTFloat = true /\
  ct_val_eq CTFloat sp12_pos_zero sp12_neg_zero 0 0 /\
  bmem_cmp sp12_pos_zero sp12_neg_zero 0 0 8 = -128.
Proof.
  cbv zeta. repeat split.
  - intros k Hk Hnp. unfold sp12_pad_m1, sp12_pad_m2.
    destruct Hnp as [Hk0 | Hk4].
    + subst. reflexivity.
    + assert (H1 : (1 <=? 0 + k) && (0 + k <=? 3) = false).
      { destruct (1 <=? 0 + k) eqn:Ha; [| reflexivity].
        apply Z.ltb_ge in Ha || idtac.
        assert (Hb : (0 + k <=? 3) = false) by (apply Z.leb_gt; lia).
        rewrite Hb. reflexivity. }
      rewrite H1. reflexivity.
  - right. left. split.
    + intros k _. reflexivity.
    + split; [intros k Hk; unfold sp12_neg_zero;
              assert (Hne : (0 + k =? 7) = false) by (apply Z.eqb_neq; lia);
              rewrite Hne; reflexivity | reflexivity].
Qed.

(** ** calloc element-count and basic_alloc never_allocable (SP-13) *)

Definition inst_calloc_count (t : sp_ctype) (num size : Z) : option Z :=
  let sz := ct_sizeof t in
  if ct_supported_inst t && negb (ct_is_union t) &&
     (0 <=? num) && (0 <? size) && Z.eqb (size mod sz) 0
  then Some ((num * size) / sz)
  else None.

(** Upstream calloc admits size = 0 and unions, and quantifies over [num]
    instead of [(num * size) / sizeof(t)]. *)
Definition inst_calloc_count_upstream (t : sp_ctype) (num size : Z) : option Z :=
  let sz := ct_sizeof t in
  if ct_is_complete_non_void t && (0 <? sz) &&
     (0 <=? num) && (0 <=? size) && Z.eqb (size mod sz) 0
  then Some num
  else None.

Theorem instantiate_calloc_sound :
  forall t num size cnt m base,
    inst_calloc_count t num size = Some cnt ->
    let sz := ct_sizeof t in
    let alloc_bytes := num * size in
    0 < sz /\
    ct_is_union t = false /\
    0 <= cnt /\
    cnt * sz = alloc_bytes /\
    (forall j k,
       0 <= j < cnt ->
       0 <= k < sz ->
       0 <= j * sz + k < alloc_bytes /\
       bmem_set m base 0 alloc_bytes (base + j * sz + k) = 0).
Proof.
  intros t num size cnt m base Hc.
  unfold inst_calloc_count in Hc.
  destruct (ct_supported_inst t && negb (ct_is_union t) &&
            (0 <=? num) && (0 <? size) && Z.eqb (size mod ct_sizeof t) 0)
    eqn:Hcond; [| discriminate].
  inversion Hc; subst. cbv zeta.
  rewrite !andb_true_iff in Hcond.
  destruct Hcond as [[[[Hsup Hnu] Hnum] Hsize] Hmod].
  apply Z.leb_le in Hnum.
  apply Z.ltb_lt in Hsize.
  apply Z.eqb_eq in Hmod.
  pose proof (ct_supported_inst_sizeof_pos t Hsup) as Hsz.
  assert (Hunion : ct_is_union t = false)
    by (destruct (ct_is_union t); [discriminate | reflexivity]).
  assert (Hprod_mod : (num * size) mod ct_sizeof t = 0).
  { rewrite <- Z.mul_mod_idemp_r by lia. rewrite Hmod, Z.mul_0_r.
    apply Z.mod_0_l. lia. }
  assert (Hexact : (num * size) / ct_sizeof t * ct_sizeof t = num * size).
  { pose proof (Z.div_mod (num * size) (ct_sizeof t) ltac:(lia)) as Hdm. lia. }
  assert (Hcnt0 : 0 <= (num * size) / ct_sizeof t) by (apply Z.div_pos; nia).
  split; [exact Hsz |].
  split; [exact Hunion |].
  split; [exact Hcnt0 |].
  split; [exact Hexact |].
  intros j k Hj Hk. split; [nia |].
  replace (base + j * ct_sizeof t + k) with (base + (j * ct_sizeof t + k)) by lia.
  rewrite bmem_set_in_range by nia. reflexivity.
Qed.

Definition inst_never_allocable (max_sz i : Z) : bool :=
  (i <? 0) || (max_sz <? i).

(** Upstream basic_alloc.ml:64 uses && (pand) instead of || (por). *)
Definition inst_never_allocable_upstream (max_sz i : Z) : bool :=
  (i <? 0) && (max_sz <? i).

Theorem instantiate_alloc_never_allocable_sound :
  forall max_sz (is_allocable : Z -> Prop),
    0 <= max_sz ->
    (forall i, inst_never_allocable max_sz i = true -> ~ is_allocable i) ->
    forall i, is_allocable i -> 0 <= i <= max_sz.
Proof.
  intros max_sz is_allocable Hmax Hax i Halloc.
  destruct (Z_lt_ge_dec i 0) as [Hlt | Hge0].
  - exfalso. apply (Hax i); [| exact Halloc].
    unfold inst_never_allocable.
    assert (H1 : (i <? 0) = true) by (apply Z.ltb_lt; lia).
    rewrite H1. reflexivity.
  - destruct (Z_lt_ge_dec max_sz i) as [Hgt | Hle].
    + exfalso. apply (Hax i); [| exact Halloc].
      unfold inst_never_allocable.
      assert (H2 : (max_sz <? i) = true) by (apply Z.ltb_lt; lia).
      rewrite H2, orb_true_r. reflexivity.
    + lia.
Qed.

Theorem sp13_calloc_and_allocable_upstream_unsound_witnesses :
  inst_calloc_count CTInt 4 0 = None /\
  inst_calloc_count_upstream CTInt 4 0 = Some 4 /\
  inst_calloc_count (CTUnion 4) 1 4 = None /\
  inst_calloc_count_upstream (CTUnion 4) 1 4 = Some 1 /\
  (forall max_sz i, 0 <= max_sz -> inst_never_allocable_upstream max_sz i = false) /\
  inst_never_allocable 18446744073709551615 (-1) = true /\
  inst_never_allocable 18446744073709551615 18446744073709551616 = true.
Proof.
  repeat split; try reflexivity.
  intros max_sz i Hmax. unfold inst_never_allocable_upstream.
  destruct (i <? 0) eqn:H1; [| reflexivity].
  apply Z.ltb_lt in H1. apply Z.ltb_ge. lia.
Qed.

(** ** Target & type safety guards (SP-14) *)

Inductive sp_arg_kind : Type :=
  | ArgValueOf (t : sp_ctype)
  | ArgOfNull (t : sp_ctype).

Inductive sp_stdlib_op : Type :=
  | OpMemcpy
  | OpMemmove
  | OpMemset
  | OpMemcmp
  | OpMalloc
  | OpCalloc
  | OpFree.

Record sp_callee : Type := mkSpCallee {
  sc_op : sp_stdlib_op;
  sc_has_body : bool;
  sc_key_arg : sp_arg_kind;
}.

Definition inst_can_specialize (c : sp_callee) : bool :=
  if sc_has_body c then false
  else
    match sc_key_arg c with
    | ArgOfNull _ => false
    | ArgValueOf t => ct_supported_inst t
    end.

(** Upstream accepts user-defined bodies, Of_null in well_typed_call,
    empty structs, FAMs, CTFun, and (for free) incomplete arrays. *)
Definition inst_can_specialize_upstream (c : sp_callee) : bool :=
  let t := match sc_key_arg c with
           | ArgValueOf ty | ArgOfNull ty => ty
           end in
  match sc_op c with
  | OpFree => true
  | _ => ct_is_complete_non_void t
  end.

Definition inst_key_from_call (c : sp_callee) : option sp_ctype :=
  match sc_key_arg c with
  | ArgValueOf t => if ct_supported_inst t then Some t else None
  | ArgOfNull _ => None
  end.

Theorem instantiate_no_user_hijack_sound :
  forall c,
    inst_can_specialize c = true ->
    sc_has_body c = false.
Proof.
  intros c H. unfold inst_can_specialize in H.
  destruct (sc_has_body c); [discriminate | reflexivity].
Qed.

Theorem instantiate_type_guard_total :
  forall c,
    inst_can_specialize c = true ->
    exists t,
      sc_key_arg c = ArgValueOf t /\
      inst_key_from_call c = Some t /\
      0 < ct_sizeof t /\
      ct_has_fam t = false /\
      t <> CTFun /\
      t <> CTVoid /\
      (forall e, t <> CTArray e None).
Proof.
  intros c H. unfold inst_can_specialize in H.
  destruct (sc_has_body c); [discriminate |].
  destruct (sc_key_arg c) as [t | t] eqn:Harg; [| discriminate].
  exists t.
  assert (Hkey : inst_key_from_call c = Some t).
  { unfold inst_key_from_call. rewrite Harg, H. reflexivity. }
  assert (Hsz : 0 < ct_sizeof t) by (apply ct_supported_inst_sizeof_pos; exact H).
  assert (Hfam : ct_has_fam t = false).
  { destruct t; simpl in *; try reflexivity.
    apply andb_true_iff in H. destruct H as [_ Hnf].
    destruct has_fam; [discriminate | reflexivity]. }
  repeat split; try assumption; try reflexivity.
  - intro Heq. subst. simpl in H. discriminate.
  - intro Heq. subst. simpl in H. discriminate.
  - intros e Heq. subst. simpl in H. discriminate.
Qed.

Theorem sp14_upstream_hijack_and_crash_witnesses :
  let c_user := mkSpCallee OpMemcpy true (ArgValueOf CTInt) in
  let c_empty := mkSpCallee OpMemcpy false (ArgValueOf (CTStruct 0 false false)) in
  let c_fam := mkSpCallee OpMemset false (ArgValueOf (CTStruct 4 false true)) in
  let c_fun := mkSpCallee OpMalloc false (ArgValueOf CTFun) in
  let c_unsized := mkSpCallee OpFree false (ArgValueOf (CTArray 4 None)) in
  let c_null := mkSpCallee OpMemcpy false (ArgOfNull CTInt) in
  inst_can_specialize c_user = false /\ inst_can_specialize_upstream c_user = true /\
  inst_can_specialize c_empty = false /\ inst_can_specialize_upstream c_empty = true /\
  inst_can_specialize c_fam = false /\ inst_can_specialize_upstream c_fam = true /\
  inst_can_specialize c_fun = false /\ inst_can_specialize_upstream c_fun = true /\
  inst_can_specialize c_unsized = false /\ inst_can_specialize_upstream c_unsized = true /\
  inst_can_specialize c_null = false /\ inst_can_specialize_upstream c_null = true.
Proof.
  cbv zeta. repeat split; reflexivity.
Qed.
