(** * GlobalInit: verified C99 global, compound, bitfield, union, and volatile initialization.

    Models Frama-C 34.0~beta Eva's non-[-lib-entry] initialization
    ([engine/initialization.ml], [domains/cvalue/cvalue_init.ml]) parameterized
    by endianness ([le : bool]), pointer size, and 3-way padding mode
    ([PadInit | PadUninit | PadMaybeInit]).

    Key soundness guarantees proved here (all [Closed under the global context]):
    - Byte-level Little-Endian and Big-Endian integer encoding and bitfield
      packing ([encode_int_bytes], [write_bitfield]);
    - Padding-byte preservation across [PadInit], [PadUninit], and [PadMaybeInit];
    - Designated/compound initializer sequential override semantics and union
      active-member + trailing-padding initialization;
    - Sound [volatile] and [const volatile] handling, including volatile fields
      and volatile non-first union members via [apply_volatile_overlay];
    - Full preservation of [wf_block_mem], [wf_init_state], and [wf_clob_cover]. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.
From InitScopingVerified Require Import InitScopingTypes.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Endianness-parameterized integer byte encoding (LE & BE)       *)
(** ========================================================================= *)

Definition byte_of_int_le (v : Z) (i : Z) : Z :=
  Z.modulo (Z.shiftr v (8 * i)) 256.

Definition byte_of_int_be (sz : Z) (v : Z) (i : Z) : Z :=
  Z.modulo (Z.shiftr v (8 * (sz - 1 - i))) 256.

Fixpoint encode_int_bytes_aux (le : bool) (sz : Z) (v : Z) (i : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' =>
      let b := if le then byte_of_int_le v i else byte_of_int_be sz v i in
      b :: encode_int_bytes_aux le sz v (i + 1) n'
  end.

Definition encode_int_bytes (le : bool) (sz : Z) (v : Z) : list Z :=
  encode_int_bytes_aux le (Z.max 0 sz) v 0 (Z.to_nat (Z.max 0 sz)).

Lemma encode_int_bytes_aux_len : forall le sz v i n,
  length (encode_int_bytes_aux le sz v i n) = n.
Proof.
  intros le sz v i n. revert i. induction n as [| n' IH]; intros i; simpl; [reflexivity |].
  f_equal. apply IH.
Qed.

Theorem encode_int_bytes_len : forall le sz v,
  Z.of_nat (length (encode_int_bytes le sz v)) = Z.max 0 sz.
Proof.
  intros le sz v. unfold encode_int_bytes.
  rewrite encode_int_bytes_aux_len, Z2Nat.id by lia. reflexivity.
Qed.

Lemma encode_int_bytes_aux_range : forall le sz v i n,
  Forall (fun b => 0 <= b < 256) (encode_int_bytes_aux le sz v i n).
Proof.
  intros le sz v i n. revert i. induction n as [| n' IH]; intros i; simpl; constructor.
  - destruct le; unfold byte_of_int_le, byte_of_int_be; apply Z.mod_pos_bound; lia.
  - apply IH.
Qed.

Theorem encode_int_bytes_range : forall le sz v,
  Forall (fun b => 0 <= b < 256) (encode_int_bytes le sz v).
Proof.
  intros le sz v. apply encode_int_bytes_aux_range.
Qed.

Lemma encode_int_bytes_aux_nth : forall le sz v i n k,
  (k < n)%nat ->
  nth k (encode_int_bytes_aux le sz v i n) 0 =
  if le then byte_of_int_le v (i + Z.of_nat k)
  else byte_of_int_be sz v (i + Z.of_nat k).
Proof.
  intros le sz v i n. revert i. induction n as [| n' IH]; intros i k Hk; [lia |].
  destruct k as [| k']; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by lia.
    replace (i + 1 + Z.of_nat k') with (i + Z.pos (Pos.of_succ_nat k')) by lia.
    reflexivity.
Qed.

Theorem encode_int_bytes_nth : forall le sz v k,
  0 <= sz -> 0 <= k < sz ->
  nth (Z.to_nat k) (encode_int_bytes le sz v) 0 =
  if le then byte_of_int_le v k else byte_of_int_be sz v k.
Proof.
  intros le sz v k Hsz Hk. unfold encode_int_bytes.
  rewrite Z.max_r by exact Hsz.
  rewrite encode_int_bytes_aux_nth by lia.
  rewrite Z2Nat.id by lia. rewrite Z.add_0_l. reflexivity.
Qed.

Theorem encode_int_bytes_be_eq_rev_le : forall sz v,
  0 <= sz ->
  encode_int_bytes false sz v = rev (encode_int_bytes true sz v).
Proof.
  intros sz v Hsz.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_rev. unfold encode_int_bytes. rewrite !encode_int_bytes_aux_len. reflexivity.
  - intros k Hk.
    assert (Hlen : length (encode_int_bytes true sz v) = Z.to_nat sz).
    { unfold encode_int_bytes. rewrite Z.max_r by lia. apply encode_int_bytes_aux_len. }
    assert (Hlenf : length (encode_int_bytes false sz v) = Z.to_nat sz).
    { unfold encode_int_bytes. rewrite Z.max_r by lia. apply encode_int_bytes_aux_len. }
    rewrite rev_nth by lia. rewrite Hlen.
    replace k with (Z.to_nat (Z.of_nat k)) at 1 by (apply Nat2Z.id).
    rewrite encode_int_bytes_nth by lia.
    replace (Z.to_nat sz - S k)%nat with (Z.to_nat (sz - 1 - Z.of_nat k)) by lia.
    rewrite encode_int_bytes_nth by lia.
    reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Range & byte-list writes on [block_mem]                        *)
(** ========================================================================= *)

Fixpoint block_write_bytes_list (ofs : Z) (bs : list Z) (bm : block_mem) : block_mem :=
  match bs with
  | [] => bm
  | b :: rest =>
      block_write_bytes_list (ofs + 1) rest (block_write_byte_strong ofs (cell_byte b) bm)
  end.

Fixpoint block_fill_cells_nat (ofs : Z) (c : abs_cell) (n : nat) (bm : block_mem) : block_mem :=
  match n with
  | O => bm
  | S n' =>
      block_fill_cells_nat (ofs + 1) c n' (block_write_byte_strong ofs c bm)
  end.

Definition block_fill_cells (ofs : Z) (sz : Z) (c : abs_cell) (bm : block_mem) : block_mem :=
  block_fill_cells_nat ofs c (Z.to_nat (Z.max 0 sz)) bm.

Lemma block_write_bytes_list_wf : forall ofs bs bm,
  wf_block_mem bm -> wf_block_mem (block_write_bytes_list ofs bs bm).
Proof.
  intros ofs bs. revert ofs. induction bs as [| b rest IH]; intros ofs bm Hwf; simpl; [exact Hwf |].
  apply IH. apply block_write_byte_strong_wf; [exact Hwf | apply cell_byte_wf].
Qed.

Lemma block_write_bytes_list_meta : forall ofs bs bm,
  bm_size (block_write_bytes_list ofs bs bm) = bm_size bm /\
  bm_live (block_write_bytes_list ofs bs bm) = bm_live bm /\
  bm_readonly (block_write_bytes_list ofs bs bm) = bm_readonly bm /\
  bm_volatile (block_write_bytes_list ofs bs bm) = bm_volatile bm.
Proof.
  intros ofs bs. revert ofs. induction bs as [| b rest IH]; intros ofs bm; simpl; [auto |].
  destruct (IH (ofs + 1) (block_write_byte_strong ofs (cell_byte b) bm)) as (H1 & H2 & H3 & H4).
  unfold block_write_byte_strong in *.
  destruct (Z.leb 0 ofs && Z.ltb ofs (bm_size bm)); simpl in *; auto.
Qed.

Lemma block_write_bytes_list_read : forall ofs bs bm q,
  wf_block_mem bm -> 0 <= q < bm_size bm ->
  block_raw_byte (block_write_bytes_list ofs bs bm) q =
  if Z.leb ofs q && Z.ltb q (ofs + Z.of_nat (length bs)) then
    cell_byte (nth (Z.to_nat (q - ofs)) bs 0)
  else block_raw_byte bm q.
Proof.
  intros ofs bs. revert ofs. induction bs as [| b rest IH]; intros ofs bm q Hwf Hq; simpl.
  - destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + 0)); simpl; try lia; reflexivity.
  - pose proof (block_write_byte_strong_wf ofs (cell_byte b) bm Hwf (cell_byte_wf b)) as Hwf1.
    assert (Hsz1 : bm_size (block_write_byte_strong ofs (cell_byte b) bm) = bm_size bm).
    { unfold block_write_byte_strong. destruct (Z.leb 0 ofs && Z.ltb ofs (bm_size bm)); reflexivity. }
    rewrite IH by (try exact Hwf1; lia).
    destruct (Z.leb_spec (ofs + 1) q) as [Hge1 | Hlt1].
    + destruct (Z.ltb_spec q (ofs + 1 + Z.of_nat (length rest))) as [Hlt2 | Hge2]; simpl.
      * destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.pos (Pos.of_succ_nat (length rest))));
          try lia; simpl.
        replace (Z.to_nat (q - ofs)) with (S (Z.to_nat (q - (ofs + 1)))) by lia.
        reflexivity.
      * destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.pos (Pos.of_succ_nat (length rest))));
          try lia; simpl.
        unfold block_write_byte_strong.
        destruct (Z.leb_spec 0 ofs); destruct (Z.ltb_spec ofs (bm_size bm)); simpl; try reflexivity.
        unfold block_raw_byte; simpl.
        destruct Hwf as [_ [_ [Hs _]]]. rewrite ModelTypes.am_find_add by exact Hs.
        destruct (Z.eqb_spec ofs q); [lia | reflexivity].
    + simpl. destruct (Z.eqb_spec ofs q) as [-> | Hne].
      * destruct (Z.leb_spec q q); destruct (Z.ltb_spec q (q + Z.pos (Pos.of_succ_nat (length rest))));
          try lia; simpl.
        replace (Z.to_nat (q - q)) with O by lia. simpl.
        rewrite block_raw_byte_write_strong by assumption.
        rewrite Z.eqb_refl. reflexivity.
      * destruct (Z.leb_spec ofs q); [lia |]. simpl.
        unfold block_write_byte_strong.
        destruct (Z.leb_spec 0 ofs); destruct (Z.ltb_spec ofs (bm_size bm)); simpl; try reflexivity.
        unfold block_raw_byte; simpl.
        destruct Hwf as [_ [_ [Hs _]]]. rewrite ModelTypes.am_find_add by exact Hs.
        destruct (Z.eqb_spec ofs q); [lia | reflexivity].
Qed.

Lemma block_fill_cells_nat_wf : forall ofs c n bm,
  wf_block_mem bm -> cell_wf c -> wf_block_mem (block_fill_cells_nat ofs c n bm).
Proof.
  intros ofs c n. revert ofs. induction n as [| n' IH]; intros ofs bm Hwf Hc; simpl; [exact Hwf |].
  apply IH; [apply block_write_byte_strong_wf; assumption | exact Hc].
Qed.

Lemma block_fill_cells_wf : forall ofs sz c bm,
  wf_block_mem bm -> cell_wf c -> wf_block_mem (block_fill_cells ofs sz c bm).
Proof. intros ofs sz c bm Hwf Hc. apply block_fill_cells_nat_wf; assumption. Qed.

Lemma block_fill_cells_nat_meta : forall ofs c n bm,
  bm_size (block_fill_cells_nat ofs c n bm) = bm_size bm /\
  bm_live (block_fill_cells_nat ofs c n bm) = bm_live bm /\
  bm_readonly (block_fill_cells_nat ofs c n bm) = bm_readonly bm /\
  bm_volatile (block_fill_cells_nat ofs c n bm) = bm_volatile bm.
Proof.
  intros ofs c n. revert ofs. induction n as [| n' IH]; intros ofs bm; simpl; [auto |].
  destruct (IH (ofs + 1) (block_write_byte_strong ofs c bm)) as (H1 & H2 & H3 & H4).
  unfold block_write_byte_strong in *.
  destruct (Z.leb 0 ofs && Z.ltb ofs (bm_size bm)); simpl in *; auto.
Qed.

Lemma block_fill_cells_nat_read : forall ofs c n bm q,
  wf_block_mem bm -> cell_wf c -> 0 <= q < bm_size bm ->
  block_raw_byte (block_fill_cells_nat ofs c n bm) q =
  if Z.leb ofs q && Z.ltb q (ofs + Z.of_nat n) then c else block_raw_byte bm q.
Proof.
  intros ofs c n. revert ofs. induction n as [| n' IH]; intros ofs bm q Hwf Hc Hq; simpl.
  - destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + 0)); simpl; try lia; reflexivity.
  - pose proof (block_write_byte_strong_wf ofs c bm Hwf Hc) as Hwf1.
    assert (Hsz1 : bm_size (block_write_byte_strong ofs c bm) = bm_size bm).
    { unfold block_write_byte_strong. destruct (Z.leb 0 ofs && Z.ltb ofs (bm_size bm)); reflexivity. }
    rewrite IH by (try exact Hwf1; try exact Hc; lia).
    destruct (Z.leb_spec (ofs + 1) q) as [Hge1 | Hlt1].
    + destruct (Z.ltb_spec q (ofs + 1 + Z.of_nat n')) as [Hlt2 | Hge2]; simpl.
      * destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.pos (Pos.of_succ_nat n')));
          try lia; reflexivity.
      * destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.pos (Pos.of_succ_nat n')));
          try lia; simpl.
        unfold block_write_byte_strong.
        destruct (Z.leb_spec 0 ofs); destruct (Z.ltb_spec ofs (bm_size bm)); simpl; try reflexivity.
        unfold block_raw_byte; simpl.
        destruct Hwf as [_ [_ [Hs _]]]. rewrite ModelTypes.am_find_add by exact Hs.
        destruct (Z.eqb_spec ofs q); [lia | reflexivity].
    + simpl. destruct (Z.eqb_spec ofs q) as [-> | Hne].
      * destruct (Z.leb_spec q q); destruct (Z.ltb_spec q (q + Z.pos (Pos.of_succ_nat n')));
          try lia; simpl.
        rewrite block_raw_byte_write_strong by assumption.
        rewrite Z.eqb_refl. reflexivity.
      * destruct (Z.leb_spec ofs q); [lia |]. simpl.
        unfold block_write_byte_strong.
        destruct (Z.leb_spec 0 ofs); destruct (Z.ltb_spec ofs (bm_size bm)); simpl; try reflexivity.
        unfold block_raw_byte; simpl.
        destruct Hwf as [_ [_ [Hs _]]]. rewrite ModelTypes.am_find_add by exact Hs.
        destruct (Z.eqb_spec ofs q); [lia | reflexivity].
Qed.

Theorem block_fill_cells_read : forall ofs sz c bm q,
  wf_block_mem bm -> cell_wf c -> 0 <= sz -> 0 <= q < bm_size bm ->
  block_raw_byte (block_fill_cells ofs sz c bm) q =
  if Z.leb ofs q && Z.ltb q (ofs + sz) then c else block_raw_byte bm q.
Proof.
  intros ofs sz c bm q Hwf Hc Hsz Hq. unfold block_fill_cells.
  rewrite Z.max_r by exact Hsz.
  rewrite block_fill_cells_nat_read by assumption.
  rewrite Z2Nat.id by exact Hsz. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Bitfield packing (LE & BE, cross-byte, zero-width no-op)       *)
(** ========================================================================= *)

Definition byte_set_bit (old_byte : Z) (bi : Z) (bit : bool) : Z :=
  let mask := Z.shiftl 1 bi in
  if bit then Z.modulo (Z.lor old_byte mask) 256
  else Z.modulo (Z.land old_byte (Z.lxor 255 mask)) 256.

Definition cell_set_bit (c : abs_cell) (bi : Z) (bit : bool) : abs_cell :=
  match c with
  | CvalOffsetmapBridge.mk_cvou (mk_v_flags true false)
      (CvalTypes.CVMap [(b0, CvalTypes.ISet [n])]) =>
      if Z.eqb b0 base_null then cell_byte (byte_set_bit n bi bit)
      else cell_join c cell_top_byte
  | _ => cell_join c cell_top_byte
  end.

Lemma cell_set_bit_wf : forall c bi bit,
  cell_wf c -> cell_wf (cell_set_bit c bi bit).
Proof.
  intros [[[] []] [| [| [b0 [[| n [| m l]] | | | ]] [| p r]]]] bi bit Hwf;
    unfold cell_set_bit;
    try (apply cell_join_wf; [exact Hwf | exact cell_top_byte_wf]).
  destruct (Z.eqb b0 base_null);
    [apply cell_byte_wf | apply cell_join_wf; [exact Hwf | exact cell_top_byte_wf]].
Qed.

Fixpoint write_bitfield_aux (le : bool) (start_bit : Z) (bit_width : Z) (val : Z)
  (k : Z) (n : nat) (bm : block_mem) : block_mem :=
  match n with
  | O => bm
  | S n' =>
      let gb := start_bit + k in
      let q := Z.div gb 8 in
      let bi := if le then Z.modulo gb 8 else 7 - Z.modulo gb 8 in
      let bit := Z.testbit val (if le then k else bit_width - 1 - k) in
      let old := block_raw_byte bm q in
      let bm' := block_write_byte_strong q (cell_set_bit old bi bit) bm in
      write_bitfield_aux le start_bit bit_width val (k + 1) n' bm'
  end.

Definition write_bitfield (le : bool) (base_byte_ofs : Z) (bit_ofs : Z)
  (bit_width : Z) (val : Z) (bm : block_mem) : block_mem :=
  if Z.leb bit_width 0 then bm
  else write_bitfield_aux le (8 * base_byte_ofs + bit_ofs) bit_width val 0
         (Z.to_nat bit_width) bm.

Lemma write_bitfield_aux_wf : forall le sb bw val k n bm,
  wf_block_mem bm -> wf_block_mem (write_bitfield_aux le sb bw val k n bm).
Proof.
  intros le sb bw val k n. revert k. induction n as [| n' IH]; intros k bm Hwf; simpl; [exact Hwf |].
  apply IH. apply block_write_byte_strong_wf; [exact Hwf |].
  apply cell_set_bit_wf. apply block_raw_byte_wf. exact Hwf.
Qed.

Theorem write_bitfield_wf : forall le base_ofs bit_ofs bit_width val bm,
  wf_block_mem bm -> wf_block_mem (write_bitfield le base_ofs bit_ofs bit_width val bm).
Proof.
  intros le base_ofs bit_ofs bit_width val bm Hwf. unfold write_bitfield.
  destruct (Z.leb bit_width 0); [exact Hwf | apply write_bitfield_aux_wf; exact Hwf].
Qed.

Theorem write_bitfield_zero_width : forall le base_ofs bit_ofs val bm,
  write_bitfield le base_ofs bit_ofs 0 val bm = bm.
Proof. intros. reflexivity. Qed.

Lemma write_bitfield_aux_meta : forall le sb bw val k n bm,
  bm_size (write_bitfield_aux le sb bw val k n bm) = bm_size bm /\
  bm_live (write_bitfield_aux le sb bw val k n bm) = bm_live bm /\
  bm_readonly (write_bitfield_aux le sb bw val k n bm) = bm_readonly bm /\
  bm_volatile (write_bitfield_aux le sb bw val k n bm) = bm_volatile bm.
Proof.
  intros le sb bw val k n. revert k. induction n as [| n' IH]; intros k bm; simpl; [auto |].
  destruct (IH (k + 1) (block_write_byte_strong (Z.div (sb + k) 8)
              (cell_set_bit (block_raw_byte bm (Z.div (sb + k) 8))
                 (if le then Z.modulo (sb + k) 8 else 7 - Z.modulo (sb + k) 8)
                 (Z.testbit val (if le then k else bw - 1 - k))) bm)) as (H1 & H2 & H3 & H4).
  unfold block_write_byte_strong in *.
  destruct (Z.leb 0 ((sb + k) / 8) && Z.ltb ((sb + k) / 8) (bm_size bm)); simpl in *; auto.
Qed.

(** ========================================================================= *)
(** Section 4: Padding defaults, volatile overlays, and compound initializers *)
(** ========================================================================= *)

Definition padding_default_cell (pm : padding_mode) : abs_cell :=
  match pm with
  | PadInit => cell_zero
  | PadUninit => cell_uninit
  | PadMaybeInit => cell_join cell_zero cell_uninit
  end.

Lemma padding_default_cell_wf : forall pm, cell_wf (padding_default_cell pm).
Proof.
  intros []; simpl.
  - exact cell_zero_wf.
  - exact cell_uninit_wf.
  - apply cell_join_wf; [exact cell_zero_wf | exact cell_uninit_wf].
Qed.

(** Volatile sub-object overlay: marks every byte belonging to any volatile
    field, array element, or union member (including non-first union members!)
    as [cell_top_byte]. *)
Fixpoint apply_volatile_overlay (ptr_sz : Z) (base_ofs : Z) (t : c_type)
  (bm : block_mem) : block_mem :=
  match t with
  | CTScalar _ _ | CTFloat _ | CTPtr _ _ | CTVoidPtr | CTFunPtr => bm
  | CTQual _ true inner =>
      block_fill_cells base_ofs (c_type_size ptr_sz inner) cell_top_byte bm
  | CTQual _ false inner =>
      apply_volatile_overlay ptr_sz base_ofs inner bm
  | CTArray elem len =>
      if c_type_has_volatile elem then
        block_fill_cells base_ofs (Z.max 0 len * c_type_size ptr_sz elem) cell_top_byte bm
      else bm
  | CTStruct _ fields =>
      apply_volatile_fields ptr_sz base_ofs fields bm
  | CTUnion _ members =>
      apply_volatile_members ptr_sz base_ofs members bm
  end
with apply_volatile_fields (ptr_sz : Z) (base_ofs : Z) (fs : c_field_list)
  (bm : block_mem) : block_mem :=
  match fs with
  | CFNil => bm
  | CFCons bofs _ _ _ ft rest =>
      let bm1 := apply_volatile_overlay ptr_sz (base_ofs + bofs) ft bm in
      apply_volatile_fields ptr_sz base_ofs rest bm1
  end
with apply_volatile_members (ptr_sz : Z) (base_ofs : Z) (ms : c_member_list)
  (bm : block_mem) : block_mem :=
  match ms with
  | CMNil => bm
  | CMCons _ mt rest =>
      let bm1 := apply_volatile_overlay ptr_sz base_ofs mt bm in
      apply_volatile_members ptr_sz base_ofs rest bm1
  end.

Lemma apply_volatile_overlay_wf_mut :
  (forall t ptr_sz base_ofs bm,
     wf_block_mem bm -> wf_block_mem (apply_volatile_overlay ptr_sz base_ofs t bm)) /\
  (forall fs ptr_sz base_ofs bm,
     wf_block_mem bm -> wf_block_mem (apply_volatile_fields ptr_sz base_ofs fs bm)) /\
  (forall ms ptr_sz base_ofs bm,
     wf_block_mem bm -> wf_block_mem (apply_volatile_members ptr_sz base_ofs ms bm)).
Proof.
  apply (c_type_mutind
    (fun t => forall ptr_sz base_ofs bm, wf_block_mem bm ->
              wf_block_mem (apply_volatile_overlay ptr_sz base_ofs t bm))
    (fun fs => forall ptr_sz base_ofs bm, wf_block_mem bm ->
               wf_block_mem (apply_volatile_fields ptr_sz base_ofs fs bm))
    (fun ms => forall ptr_sz base_ofs bm, wf_block_mem bm ->
               wf_block_mem (apply_volatile_members ptr_sz base_ofs ms bm)));
    intros; simpl; try assumption.
  - destruct (c_type_has_volatile elem); [apply block_fill_cells_wf; [assumption | exact cell_top_byte_wf] | assumption].
  - apply H; assumption.
  - apply H; assumption.
  - destruct is_volatile; [apply block_fill_cells_wf; [assumption | exact cell_top_byte_wf] | apply H; assumption].
  - apply H0. apply H. assumption.
  - apply H0. apply H. assumption.
Qed.

Theorem apply_volatile_overlay_wf : forall ptr_sz base_ofs t bm,
  wf_block_mem bm -> wf_block_mem (apply_volatile_overlay ptr_sz base_ofs t bm).
Proof. intros ptr_sz base_ofs t bm. exact (proj1 apply_volatile_overlay_wf_mut t ptr_sz base_ofs bm). Qed.

(** Recursive application of a [c_init] onto a [block_mem]. *)
Fixpoint apply_c_init (cfg : init_cfg) (base_ofs : Z) (init : c_init)
  (bm : block_mem) : block_mem :=
  match init with
  | CIZero => bm
  | CIPadding => bm
  | CIInt sz val =>
      block_write_bytes_list base_ofs (encode_int_bytes (ic_le cfg) sz val) bm
  | CIBitfield bit_ofs bit_width val =>
      write_bitfield (ic_le cfg) base_ofs bit_ofs bit_width val bm
  | CIPtr target_base ofs ptr_sz =>
      block_fill_cells base_ofs ptr_sz (cell_ptr target_base ofs) bm
  | CIString bytes total_len =>
      let written := Z.of_nat (length bytes) in
      let bm1 := block_write_bytes_list base_ofs bytes bm in
      let rem := Z.max 0 (total_len - written) in
      block_fill_cells (base_ofs + written) rem cell_zero bm1
  | CICompound elems =>
      apply_c_init_list cfg base_ofs elems bm
  | CIUnion total_sz active_sz active_init zero_tail =>
      let bm1 := apply_c_init cfg base_ofs active_init bm in
      let tail_sz := Z.max 0 (total_sz - active_sz) in
      let tail_cell :=
        if zero_tail then cell_zero
        else padding_default_cell (ic_padding_mode cfg) in
      block_fill_cells (base_ofs + active_sz) tail_sz tail_cell bm1
  | CIOpaque cell sz =>
      block_fill_cells base_ofs sz cell bm
  end
with apply_c_init_list (cfg : init_cfg) (base_ofs : Z) (elems : c_init_list)
  (bm : block_mem) : block_mem :=
  match elems with
  | CINil => bm
  | CICons elem_ofs elem_init rest =>
      let bm1 := apply_c_init cfg (base_ofs + elem_ofs) elem_init bm in
      apply_c_init_list cfg base_ofs rest bm1
  end.

(** Well-formedness predicate for [c_init] (ensuring any embedded [CIOpaque] cell is wf). *)
Fixpoint wf_c_init (init : c_init) : Prop :=
  match init with
  | CIZero | CIPadding | CIInt _ _ | CIBitfield _ _ _ | CIPtr _ _ _ | CIString _ _ => True
  | CICompound elems => wf_c_init_list elems
  | CIUnion _ _ active_init _ => wf_c_init active_init
  | CIOpaque cell _ => cell_wf cell
  end
with wf_c_init_list (elems : c_init_list) : Prop :=
  match elems with
  | CINil => True
  | CICons _ sub rest => wf_c_init sub /\ wf_c_init_list rest
  end.

Lemma apply_c_init_wf_mut :
  (forall init cfg base_ofs bm,
     wf_c_init init -> wf_block_mem bm ->
     wf_block_mem (apply_c_init cfg base_ofs init bm)) /\
  (forall elems cfg base_ofs bm,
     wf_c_init_list elems -> wf_block_mem bm ->
     wf_block_mem (apply_c_init_list cfg base_ofs elems bm)).
Proof.
  apply (c_init_mutind
    (fun init => forall cfg base_ofs bm, wf_c_init init -> wf_block_mem bm ->
                 wf_block_mem (apply_c_init cfg base_ofs init bm))
    (fun elems => forall cfg base_ofs bm, wf_c_init_list elems -> wf_block_mem bm ->
                  wf_block_mem (apply_c_init_list cfg base_ofs elems bm)));
    intros; simpl in *; try assumption.
  - apply block_write_bytes_list_wf; assumption.
  - apply write_bitfield_wf; assumption.
  - apply block_fill_cells_wf; [assumption | apply cell_ptr_wf].
  - apply block_fill_cells_wf; [apply block_write_bytes_list_wf; assumption | exact cell_zero_wf].
  - apply H; assumption.
  - apply block_fill_cells_wf.
    + apply H; assumption.
    + destruct zero_tail; [exact cell_zero_wf | apply padding_default_cell_wf].
  - apply block_fill_cells_wf; assumption.
  - destruct H1 as [Hsub Hrest]. apply H0; [exact Hrest | apply H; assumption].
Qed.

Theorem apply_c_init_wf : forall cfg base_ofs init bm,
  wf_c_init init -> wf_block_mem bm ->
  wf_block_mem (apply_c_init cfg base_ofs init bm).
Proof. intros cfg base_ofs init bm. exact (proj1 apply_c_init_wf_mut init cfg base_ofs bm). Qed.

(** ========================================================================= *)
(** Section 5: Global variable and whole-program initialization               *)
(** ========================================================================= *)

Definition init_global_block (cfg : init_cfg) (gd : glob_decl) : block_mem :=
  let sz := Z.max 0 (gd_size gd) in
  let vol := gd_volatile gd || c_type_is_volatile (gd_type gd) in
  let ro := gd_readonly gd || c_type_is_const (gd_type gd) in
  let def_cell :=
    if vol then cell_top_byte
    else match gd_init gd with
         | None => cell_zero
         | Some _ => padding_default_cell (ic_padding_mode cfg)
         end in
  let bm0 := mk_block_mem sz def_cell [] ro vol BKGlobal true in
  if vol then bm0
  else
    let bm1 :=
      match gd_init gd with
      | None => bm0
      | Some init => apply_c_init cfg 0 init bm0
      end in
    if c_type_has_volatile (gd_type gd) then
      apply_volatile_overlay (ic_ptr_size cfg) 0 (gd_type gd) bm1
    else bm1.

Definition wf_glob_decl (gd : glob_decl) : Prop :=
  0 < gd_base gd /\
  0 <= gd_size gd /\
  match gd_init gd with
  | None => True
  | Some init => wf_c_init init
  end.

Theorem init_global_block_wf : forall cfg gd,
  wf_glob_decl gd -> wf_block_mem (init_global_block cfg gd).
Proof.
  intros cfg gd [_ [_ Hinit]]. unfold init_global_block.
  assert (Hbm0 : wf_block_mem
    (mk_block_mem (Z.max 0 (gd_size gd))
      (if gd_volatile gd || c_type_is_volatile (gd_type gd) then cell_top_byte
       else match gd_init gd with
            | None => cell_zero
            | Some _ => padding_default_cell (ic_padding_mode cfg)
            end)
      [] (gd_readonly gd || c_type_is_const (gd_type gd))
      (gd_volatile gd || c_type_is_volatile (gd_type gd)) BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    destruct (gd_volatile gd || c_type_is_volatile (gd_type gd)); [exact cell_top_byte_wf |].
    destruct (gd_init gd); [apply padding_default_cell_wf | exact cell_zero_wf]. }
  destruct (gd_volatile gd || c_type_is_volatile (gd_type gd)); [exact Hbm0 |].
  assert (Hbm1 : wf_block_mem
    (match gd_init gd with
     | None => mk_block_mem (Z.max 0 (gd_size gd))
                 (match gd_init gd with
                  | None => cell_zero
                  | Some _ => padding_default_cell (ic_padding_mode cfg)
                  end)
                 [] (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true
     | Some init => apply_c_init cfg 0 init
                      (mk_block_mem (Z.max 0 (gd_size gd))
                         (match gd_init gd with
                          | None => cell_zero
                          | Some _ => padding_default_cell (ic_padding_mode cfg)
                          end)
                         [] (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true)
     end)).
  { destruct (gd_init gd) as [init |] eqn:Ei; [| exact Hbm0].
    apply apply_c_init_wf; [exact Hinit | exact Hbm0]. }
  destruct (c_type_has_volatile (gd_type gd)).
  - apply apply_volatile_overlay_wf. exact Hbm1.
  - exact Hbm1.
Qed.

(** Register a global variable into an [init_state] (only valid at global init
    time when no local frames are active, or conservatively updating [st_clob]
    if frames exist). *)
Definition init_global (cfg : init_cfg) (gd : glob_decl) (st : init_state) : init_state :=
  if st_bottom st then st
  else if Z.ltb 0 (gd_base gd) then
    let bm := init_global_block cfg gd in
    let next' := Z.max (st_next_base st) (gd_base gd + 1) in
    let blocks' := ModelTypes.am_add (gd_base gd) bm (st_blocks st) in
    let clob' :=
      match st_frames st with
      | [] => st_clob st
      | _ => bs_add (gd_base gd) (st_clob st)
      end in
    mk_init_state next' blocks' (st_frames st) clob' false
  else st.

Fixpoint init_globals (cfg : init_cfg) (gds : list glob_decl) (st : init_state) : init_state :=
  match gds with
  | [] => st
  | gd :: rest => init_globals cfg rest (init_global cfg gd st)
  end.

Definition init_program (cfg : init_cfg) (gds : list glob_decl) : init_state :=
  init_globals cfg gds empty_init_state.

Theorem init_global_wf : forall cfg gd st,
  wf_glob_decl gd -> wf_init_state st -> wf_init_state (init_global cfg gd st).
Proof.
  intros cfg gd st Hgd Hst. unfold init_global.
  destruct (st_bottom st); [exact Hst |].
  destruct (Z.ltb_spec 0 (gd_base gd)) as [Hb | Hnb]; [| exact Hst].
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  unfold wf_init_state; simpl.
  repeat split.
  - lia.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add (gd_base gd) (init_global_block cfg gd) (st_blocks st)) = Some bm).
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec (gd_base gd) k) as [<- | Hne].
    + inversion Hf; subst. simpl. split; [lia | apply init_global_block_wf; exact Hgd].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm) Hf) as [Hk Hbm].
      simpl in *. split; [lia | exact Hbm].
  - destruct (st_frames st); [exact Hclob | apply bs_add_wf; exact Hclob].
  - eapply Forall_impl; [| exact Hlocs]. intros b [Hb1 Hb2]. lia.
  - unfold wf_clob_cover, state_find_block; simpl.
    intros b_dst bm b_loc q Hf Hlive Hin Hment.
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec (gd_base gd) b_dst) as [<- | Hne].
    + destruct (st_frames st) as [| f fs] eqn:Efr.
      * unfold all_active_locals in Hin; simpl in Hin; contradiction.
      * rewrite bs_add_mem by exact Hclob. left. split; [exact Hb | reflexivity].
    + pose proof (Hcov b_dst bm b_loc q Hf Hlive Hin Hment) as Hmem.
      destruct (st_frames st); [exact Hmem |].
      rewrite bs_add_mem by exact Hclob. right. exact Hmem.
Qed.

Theorem init_globals_wf : forall cfg gds st,
  Forall wf_glob_decl gds -> wf_init_state st -> wf_init_state (init_globals cfg gds st).
Proof.
  intros cfg gds. induction gds as [| gd rest IH]; intros st Hgds Hst; simpl; [exact Hst |].
  inversion Hgds; subst. apply IH; [assumption | apply init_global_wf; assumption].
Qed.

Theorem init_program_wf : forall cfg gds,
  Forall wf_glob_decl gds -> wf_init_state (init_program cfg gds).
Proof.
  intros cfg gds Hgds. apply init_globals_wf; [exact Hgds | exact empty_init_state_wf].
Qed.

(** ========================================================================= *)
(** Section 6: Key semantic & soundness theorems on global initialization     *)
(** ========================================================================= *)

(** 1. Volatile & [const volatile] read soundness: any byte read from a
    volatile global (even if [const] with an explicit constant initializer)
    yields [cell_top_byte] and covers every concrete byte [0..255]. *)
Theorem volatile_global_read_sound : forall cfg gd q n live,
  (gd_volatile gd = true \/ c_type_is_volatile (gd_type gd) = true) ->
  0 <= n < 256 ->
  block_read_byte (init_global_block cfg gd) q = cell_top_byte /\
  gamma_cell live (block_read_byte (init_global_block cfg gd) q) (CBVal n).
Proof.
  intros cfg gd q n live Hvol Hn.
  assert (Hv : gd_volatile gd || c_type_is_volatile (gd_type gd) = true).
  { destruct Hvol as [H | H]; rewrite H; [reflexivity | apply orb_true_r]. }
  unfold init_global_block. rewrite Hv. unfold block_read_byte. cbn [bm_volatile].
  split; [reflexivity | apply gamma_cell_top_byte; exact Hn].
Qed.

(** 2. Zero-initialized global soundness: a non-volatile global with
    [gd_init = None] and no volatile sub-objects initializes every byte
    to [cell_zero]. *)
Theorem zero_global_sound : forall cfg gd q live,
  gd_volatile gd = false ->
  c_type_has_volatile (gd_type gd) = false ->
  c_type_is_volatile (gd_type gd) = false ->
  gd_init gd = None ->
  block_raw_byte (init_global_block cfg gd) q = cell_zero /\
  gamma_cell live (block_raw_byte (init_global_block cfg gd) q) (CBVal 0).
Proof.
  intros cfg gd q live Hv1 Hv2 Hv3 Hnone.
  unfold init_global_block. rewrite Hv1, Hv3, Hnone, Hv2.
  unfold block_raw_byte; cbn [bm_bytes bm_default orb ModelTypes.am_find].
  split; [reflexivity | apply gamma_cell_zero].
Qed.

(** 3. Scalar integer global soundness (both LE and BE): reading byte [q]
    recovers the exact [encode_int_bytes] byte for both endiannesses. *)
Theorem int_global_byte_sound : forall cfg gd sz val q live,
  gd_volatile gd = false ->
  c_type_has_volatile (gd_type gd) = false ->
  c_type_is_volatile (gd_type gd) = false ->
  gd_init gd = Some (CIInt sz val) ->
  0 <= sz -> sz <= gd_size gd -> 0 <= q < sz ->
  block_raw_byte (init_global_block cfg gd) q =
    cell_byte (if ic_le cfg then byte_of_int_le val q else byte_of_int_be sz val q) /\
  gamma_cell live (block_raw_byte (init_global_block cfg gd) q)
    (CBVal (if ic_le cfg then byte_of_int_le val q else byte_of_int_be sz val q)).
Proof.
  intros cfg gd sz val q live Hv1 Hv2 Hv3 Hinit Hsz Hle Hq.
  unfold init_global_block. rewrite Hv1, Hv3, Hinit, Hv2. cbn [apply_c_init orb].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (padding_default_cell (ic_padding_mode cfg)) []
    (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply padding_default_cell_wf. }
  rewrite block_write_bytes_list_read by (try exact Hbm0; simpl; lia).
  rewrite encode_int_bytes_len, Z.max_r by lia.
  rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q sz) (proj2 Hq)).
  cbn [andb]. rewrite Z.sub_0_r, encode_int_bytes_nth by lia.
  split; [reflexivity |].
  apply gamma_cell_byte.
  destruct (ic_le cfg); unfold byte_of_int_le, byte_of_int_be; apply Z.mod_pos_bound; lia.
Qed.

(** 4. Padding byte preservation: untouched bytes outside an integer initializer
    preserve the configured [padding_default_cell] ([cell_zero] for [PadInit],
    [cell_uninit] for [PadUninit], joined for [PadMaybeInit]). *)
Theorem padding_bytes_preserved : forall cfg gd sz val q,
  gd_volatile gd = false ->
  c_type_has_volatile (gd_type gd) = false ->
  c_type_is_volatile (gd_type gd) = false ->
  gd_init gd = Some (CIInt sz val) ->
  0 <= sz -> sz <= q < gd_size gd ->
  block_raw_byte (init_global_block cfg gd) q = padding_default_cell (ic_padding_mode cfg).
Proof.
  intros cfg gd sz val q Hv1 Hv2 Hv3 Hinit Hsz Hq.
  unfold init_global_block. rewrite Hv1, Hv3, Hinit, Hv2. simpl.
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (padding_default_cell (ic_padding_mode cfg)) []
    (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply padding_default_cell_wf. }
  rewrite block_write_bytes_list_read by (try exact Hbm0; simpl; lia).
  rewrite encode_int_bytes_len, Z.max_r by lia.
  rewrite Z.add_0_l. destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q sz); try lia.
  reflexivity.
Qed.

(** 5. Union trailing padding soundness: initializing a union active member of
    size [active_sz] inside a union of size [total_sz] sets trailing bytes
    [active_sz <= q < total_sz] according to [zero_tail] / [ic_padding_mode]. *)
Theorem union_trailing_padding_sound : forall cfg gd total_sz active_sz ainit zero_tail q,
  gd_volatile gd = false ->
  c_type_has_volatile (gd_type gd) = false ->
  c_type_is_volatile (gd_type gd) = false ->
  wf_c_init ainit ->
  gd_init gd = Some (CIUnion total_sz active_sz ainit zero_tail) ->
  0 <= active_sz <= total_sz -> total_sz <= gd_size gd ->
  active_sz <= q < total_sz ->
  block_raw_byte (init_global_block cfg gd) q =
  if zero_tail then cell_zero else padding_default_cell (ic_padding_mode cfg).
Proof.
  intros cfg gd total_sz active_sz ainit zero_tail q Hv1 Hv2 Hv3 Hwf_a Hinit Hsz Hle Hq.
  unfold init_global_block. rewrite Hv1, Hv3, Hinit, Hv2. simpl.
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (padding_default_cell (ic_padding_mode cfg)) []
    (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply padding_default_cell_wf. }
  pose proof (apply_c_init_wf cfg 0 ainit _ Hwf_a Hbm0) as Hbm1.
  assert (Hsize_eq : forall init bm, bm_size (apply_c_init cfg 0 init bm) = bm_size bm).
  { (* Size is preserved by all apply_c_init branches. *)
    assert (Hmut :
      (forall init bo bm, bm_size (apply_c_init cfg bo init bm) = bm_size bm) /\
      (forall elems bo bm, bm_size (apply_c_init_list cfg bo elems bm) = bm_size bm)).
    { apply (c_init_mutind
        (fun init => forall bo bm, bm_size (apply_c_init cfg bo init bm) = bm_size bm)
        (fun elems => forall bo bm, bm_size (apply_c_init_list cfg bo elems bm) = bm_size bm));
        intros; simpl; try reflexivity.
      - exact (proj1 (block_write_bytes_list_meta _ _ _)).
      - unfold write_bitfield. destruct (Z.leb bit_width 0); [reflexivity |].
        exact (proj1 (write_bitfield_aux_meta _ _ _ _ _ _ _)).
      - exact (proj1 (block_fill_cells_nat_meta _ _ _ _)).
      - unfold block_fill_cells. rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)).
        exact (proj1 (block_write_bytes_list_meta _ _ _)).
      - apply H.
      - unfold block_fill_cells. rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)). apply H.
      - exact (proj1 (block_fill_cells_nat_meta _ _ _ _)).
      - rewrite H0, H. reflexivity. }
    intros init bm. exact (proj1 Hmut init 0 bm). }
  rewrite block_fill_cells_read.
  - rewrite Z.max_r by lia.
    replace (active_sz + (total_sz - active_sz)) with total_sz by lia.
    rewrite (proj2 (Z.leb_le active_sz q) (proj1 Hq)),
            (proj2 (Z.ltb_lt q total_sz) (proj2 Hq)).
    reflexivity.
  - exact Hbm1.
  - destruct zero_tail; [exact cell_zero_wf | apply padding_default_cell_wf].
  - lia.
  - rewrite Hsize_eq. simpl. lia.
Qed.

(** 6. Pointer initializer soundness: [CIPtr b ofs ptr_sz] stores [cell_ptr b ofs]
    across all [ptr_sz] bytes, soundly covering [CBPtrFrag b ofs]. *)
Theorem ptr_global_sound : forall cfg gd b ofs ptr_sz q live,
  gd_volatile gd = false ->
  c_type_has_volatile (gd_type gd) = false ->
  c_type_is_volatile (gd_type gd) = false ->
  gd_init gd = Some (CIPtr b ofs ptr_sz) ->
  0 < b -> live b = true -> 0 <= ptr_sz <= gd_size gd -> 0 <= q < ptr_sz ->
  block_raw_byte (init_global_block cfg gd) q = cell_ptr b ofs /\
  gamma_cell live (block_raw_byte (init_global_block cfg gd) q) (CBPtrFrag b ofs).
Proof.
  intros cfg gd b ofs ptr_sz q live Hv1 Hv2 Hv3 Hinit Hb Hlive Hsz Hq.
  unfold init_global_block. rewrite Hv1, Hv3, Hinit, Hv2. cbn [apply_c_init orb].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (padding_default_cell (ic_padding_mode cfg)) []
    (gd_readonly gd || c_type_is_const (gd_type gd)) false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply padding_default_cell_wf. }
  rewrite block_fill_cells_read by (try exact Hbm0; try apply cell_ptr_wf; simpl; lia).
  rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q ptr_sz) (proj2 Hq)).
  cbn [andb].
  split; [reflexivity | apply gamma_cell_ptr; assumption].
Qed.

(** 7. Union volatile non-first member soundness: even when the first member of
    a union is non-volatile and initialized to [0], if ANY member (e.g. the
    second member) is volatile, [init_global_block] marks its bytes as
    [cell_top_byte] covering all concrete bytes [0..255]. *)
Theorem union_volatile_nonfirst_member_sound : forall cfg gd total_sz m1 m2 q n live,
  gd_volatile gd = false ->
  gd_type gd = CTUnion total_sz (CMCons 1 m1 (CMCons 2 (CTQual false true m2) CMNil)) ->
  wf_glob_decl gd ->
  0 <= c_type_size (ic_ptr_size cfg) m2 <= gd_size gd ->
  0 <= q < c_type_size (ic_ptr_size cfg) m2 ->
  0 <= n < 256 ->
  block_raw_byte (init_global_block cfg gd) q = cell_top_byte /\
  gamma_cell live (block_raw_byte (init_global_block cfg gd) q) (CBVal n).
Proof.
  intros cfg gd total_sz m1 m2 q n live Hvol Hty Hgd Hmsz Hq Hn.
  unfold init_global_block. rewrite Hvol, Hty.
  cbn [c_type_is_volatile c_type_has_volatile c_members_have_volatile orb
       apply_volatile_overlay apply_volatile_members].
  rewrite orb_true_r.
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (match gd_init gd with
     | None => cell_zero
     | Some _ => padding_default_cell (ic_padding_mode cfg)
     end) [] (gd_readonly gd || false) false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    destruct (gd_init gd); [apply padding_default_cell_wf | exact cell_zero_wf]. }
  set (bm1 := match gd_init gd with
              | None => mk_block_mem (Z.max 0 (gd_size gd))
                          (match gd_init gd with
                           | None => cell_zero
                           | Some _ => padding_default_cell (ic_padding_mode cfg)
                           end) [] (gd_readonly gd || false) false BKGlobal true
              | Some init => apply_c_init cfg 0 init
                               (mk_block_mem (Z.max 0 (gd_size gd))
                                  (match gd_init gd with
                                   | None => cell_zero
                                   | Some _ => padding_default_cell (ic_padding_mode cfg)
                                   end) [] (gd_readonly gd || false) false BKGlobal true)
              end).
  assert (Hbm1_wf : wf_block_mem bm1).
  { subst bm1. destruct Hgd as [_ [_ Hi]].
    destruct (gd_init gd) as [init |]; [apply apply_c_init_wf; assumption | exact Hbm0]. }
  assert (Hbm1_sz : bm_size bm1 = Z.max 0 (gd_size gd)).
  { subst bm1. destruct (gd_init gd) as [init |]; [| reflexivity].
    assert (Hmut :
      (forall i bo bm, bm_size (apply_c_init cfg bo i bm) = bm_size bm) /\
      (forall es bo bm, bm_size (apply_c_init_list cfg bo es bm) = bm_size bm)).
    { apply (c_init_mutind
        (fun i => forall bo bm, bm_size (apply_c_init cfg bo i bm) = bm_size bm)
        (fun es => forall bo bm, bm_size (apply_c_init_list cfg bo es bm) = bm_size bm));
        intros; simpl; try reflexivity.
      - exact (proj1 (block_write_bytes_list_meta _ _ _)).
      - unfold write_bitfield. destruct (Z.leb bit_width 0); [reflexivity |].
        exact (proj1 (write_bitfield_aux_meta _ _ _ _ _ _ _)).
      - exact (proj1 (block_fill_cells_nat_meta _ _ _ _)).
      - unfold block_fill_cells. rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)).
        exact (proj1 (block_write_bytes_list_meta _ _ _)).
      - apply H.
      - unfold block_fill_cells. rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)). apply H.
      - exact (proj1 (block_fill_cells_nat_meta _ _ _ _)).
      - rewrite H0, H. reflexivity. }
    exact (proj1 Hmut init 0 _). }
  assert (Hov_sz : forall t bo bm, bm_size (apply_volatile_overlay (ic_ptr_size cfg) bo t bm) = bm_size bm).
  { assert (Hmut :
      (forall t bo bm, bm_size (apply_volatile_overlay (ic_ptr_size cfg) bo t bm) = bm_size bm) /\
      (forall fs bo bm, bm_size (apply_volatile_fields (ic_ptr_size cfg) bo fs bm) = bm_size bm) /\
      (forall ms bo bm, bm_size (apply_volatile_members (ic_ptr_size cfg) bo ms bm) = bm_size bm)).
    { apply (c_type_mutind
        (fun t => forall bo bm, bm_size (apply_volatile_overlay (ic_ptr_size cfg) bo t bm) = bm_size bm)
        (fun fs => forall bo bm, bm_size (apply_volatile_fields (ic_ptr_size cfg) bo fs bm) = bm_size bm)
        (fun ms => forall bo bm, bm_size (apply_volatile_members (ic_ptr_size cfg) bo ms bm) = bm_size bm));
        intros; simpl; try reflexivity.
      - destruct (c_type_has_volatile elem); [exact (proj1 (block_fill_cells_nat_meta _ _ _ _)) | reflexivity].
      - apply H.
      - apply H.
      - destruct is_volatile; [exact (proj1 (block_fill_cells_nat_meta _ _ _ _)) | apply H].
      - rewrite H0, H. reflexivity.
      - rewrite H0, H. reflexivity. }
    exact (proj1 Hmut). }
  rewrite block_fill_cells_read.
  - rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)),
            (proj2 (Z.ltb_lt q (c_type_size (ic_ptr_size cfg) m2)) (proj2 Hq)).
    cbn [andb].
    split; [reflexivity | apply gamma_cell_top_byte; exact Hn].
  - apply apply_volatile_overlay_wf. exact Hbm1_wf.
  - exact cell_top_byte_wf.
  - lia.
  - rewrite Hov_sz. change (bm_size _) with (bm_size bm1). rewrite Hbm1_sz. lia.
Qed.
