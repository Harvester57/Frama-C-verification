(** * EacslExtBittree: Patricia Trie, Bittree Observation Model, and Libc Runtimes

    Models and verifies:
    - [share/e-acsl/observation_model/internals/e_acsl_patricia_trie.c]:
      Patricia-trie exact lookup ([pt_lookup], #274) and interval containment
      lookup ([pt_find]).
    - [share/e-acsl/observation_model/bittree_model/e_acsl_bittree*.c]:
      block representation, bit-level initialization with bounds checking
      (#275), safe-location registration (#276), [\valid], [\valid_read],
      [\freeable], [\separated], [\block_length], [\base_addr], [\offset].
    - [share/e-acsl/observation_model/segment_model/e_acsl_segment_observation_model.c]:
      [\freeable] on safe locations (#273).
    - [share/e-acsl/observation_model/e_acsl_observation_model.c]:
      [\object_pointer] for [\null] and read-only blocks (#277).
    - [code_generator/libc.ml] and [share/e-acsl/libc_replacements/e_acsl_{string,stdio}.c]:
      per-byte [memcpy] initialization propagation (#278), bounded [strncat]
      scanning (#279), [%0] format-string arg-index assignment (#280), and
      overlapping [memcmp] allowance (#281).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Patricia trie exact and interval lookup (#274)                 *)
(* ========================================================================= *)

Record bt_block := mk_bt_block {
  bt_ptr : Z;
  bt_size : Z;
  bt_readonly : bool;
  bt_freeable : bool;
  bt_init_bits : list bool
}.

(** Block containment predicate [bt_contains_ptr] ([e_acsl_bittree.c:25-30]). *)
Definition bt_contains_ptr (b : bt_block) (addr : Z) : bool :=
  (bt_ptr b <=? addr) &&
  ((addr <? bt_ptr b + bt_size b) || ((bt_size b =? 0) && (addr =? bt_ptr b))).

(** Patricia trie over non-negative [uintptr_t] keys, parameterized by an
    internal split threshold [pivot] maintaining the strict ordering invariant
    (all leaves in [left] have [bt_ptr < pivot], all leaves in [right] have
    [pivot <= bt_ptr]). *)
Inductive pt_tree : Type :=
  | PTEmpty
  | PTLeaf (blk : bt_block)
  | PTNode (pivot : Z) (left right : pt_tree).

Fixpoint pt_wf (lo hi : Z) (t : pt_tree) : Prop :=
  match t with
  | PTEmpty => True
  | PTLeaf b => lo <= bt_ptr b < hi /\ 0 <= bt_size b
  | PTNode pv l r => lo <= pv <= hi /\ pt_wf lo pv l /\ pt_wf pv hi r
  end.

Fixpoint pt_insert (t : pt_tree) (b : bt_block) : pt_tree :=
  match t with
  | PTEmpty => PTLeaf b
  | PTLeaf b0 =>
    if Z.eqb (bt_ptr b) (bt_ptr b0) then PTLeaf b
    else if bt_ptr b <? bt_ptr b0 then PTNode (bt_ptr b0) (PTLeaf b) (PTLeaf b0)
    else PTNode (bt_ptr b) (PTLeaf b0) (PTLeaf b)
  | PTNode pv l r =>
    if bt_ptr b <? pv then PTNode pv (pt_insert l b) r
    else PTNode pv l (pt_insert r b)
  end.

(** Verified [pt_lookup]: returns [Some b] when the reached leaf has
    [bt_ptr b = addr], and [None] otherwise. *)
Fixpoint pt_lookup (t : pt_tree) (addr : Z) : option bt_block :=
  match t with
  | PTEmpty => None
  | PTLeaf b => if Z.eqb (bt_ptr b) addr then Some b else None
  | PTNode pv l r =>
    if addr <? pv then pt_lookup l addr else pt_lookup r addr
  end.

(** Upstream [e_acsl_patricia_trie.c:423-464]: omits [else { res = tmp->leaf; }]
    so [res] is uninitialized on hit (optimized by GCC [-O2] to always [NULL]). *)
Definition pt_lookup_upstream (_t : pt_tree) (_addr : Z) : option bt_block :=
  None.

(** Verified [pt_find]: interval containment lookup descending right when
    [pv <= addr] with a single backtrack to [left] (matching the upstream
    [other_choice] algorithm). *)
Fixpoint pt_find (t : pt_tree) (addr : Z) : option bt_block :=
  match t with
  | PTEmpty => None
  | PTLeaf b => if bt_contains_ptr b addr then Some b else None
  | PTNode pv l r =>
    if pv <=? addr then
      match pt_find r addr with
      | Some b => Some b
      | None => pt_find l addr
      end
    else pt_find l addr
  end.

Lemma pt_insert_wf : forall t b lo hi,
  pt_wf lo hi t ->
  lo <= bt_ptr b < hi ->
  0 <= bt_size b ->
  pt_wf lo hi (pt_insert t b).
Proof.
  induction t as [|b0 | pv l IHl r IHr]; intros b lo hi Hwf Hrng Hsz; simpl in *.
  - auto.
  - destruct Hwf as [Hr0 Hs0].
    destruct (Z.eqb_spec (bt_ptr b) (bt_ptr b0)); [simpl; auto |].
    destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b0)); simpl; repeat split; lia.
  - destruct Hwf as [Hpv [Hl Hr]].
    destruct (Z.ltb_spec (bt_ptr b) pv); simpl; repeat split; try lia.
    + apply IHl; [exact Hl | lia | exact Hsz].
    + exact Hr.
    + exact Hl.
    + apply IHr; [exact Hr | lia | exact Hsz].
Qed.

Theorem pt_lookup_insert_hit : forall t b,
  pt_lookup (pt_insert t b) (bt_ptr b) = Some b.
Proof.
  induction t as [|b0 | pv l IHl r IHr]; intros b; simpl.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec (bt_ptr b) (bt_ptr b0)) as [Heq | Hne].
    + simpl. rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b0)) as [Hlt | Hge]; simpl.
      * destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b0)); [rewrite Z.eqb_refl; reflexivity | lia].
      * destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b)); [lia | rewrite Z.eqb_refl; reflexivity].
  - destruct (Z.ltb_spec (bt_ptr b) pv) as [Hlt | Hge]; simpl.
    + destruct (Z.ltb_spec (bt_ptr b) pv); [apply IHl | lia].
    + destruct (Z.ltb_spec (bt_ptr b) pv); [lia | apply IHr].
Qed.

Theorem pt_lookup_insert_other : forall t b addr,
  addr <> bt_ptr b ->
  pt_lookup (pt_insert t b) addr = pt_lookup t addr.
Proof.
  induction t as [|b0 | pv l IHl r IHr]; intros b addr Hne; simpl.
  - destruct (Z.eqb_spec (bt_ptr b) addr); [lia | reflexivity].
  - destruct (Z.eqb_spec (bt_ptr b) (bt_ptr b0)) as [Heq | Hne0].
    + simpl. rewrite <- Heq.
      destruct (Z.eqb_spec (bt_ptr b) addr); [lia | reflexivity].
    + destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b0)) as [Hlt | Hge]; simpl.
      * destruct (Z.ltb_spec addr (bt_ptr b0)).
        -- destruct (Z.eqb_spec (bt_ptr b) addr); [lia |].
           destruct (Z.eqb_spec (bt_ptr b0) addr); [lia | reflexivity].
        -- reflexivity.
      * destruct (Z.ltb_spec addr (bt_ptr b)).
        -- reflexivity.
        -- destruct (Z.eqb_spec (bt_ptr b) addr); [lia |].
           destruct (Z.eqb_spec (bt_ptr b0) addr); [lia | reflexivity].
  - destruct (Z.ltb_spec (bt_ptr b) pv); simpl;
      destruct (Z.ltb_spec addr pv); try reflexivity.
    + apply IHl; exact Hne.
    + apply IHr; exact Hne.
Qed.

Theorem pt_find_insert_hit : forall t b addr,
  bt_contains_ptr b addr = true ->
  (forall b', pt_find t addr = Some b' -> bt_contains_ptr b' addr = true) ->
  exists b_out, pt_find (pt_insert t b) addr = Some b_out /\
                bt_contains_ptr b_out addr = true.
Proof.
  induction t as [|b0 | pv l IHl r IHr]; intros b addr Hcont Hprev; simpl.
  - exists b. rewrite Hcont. split; reflexivity.
  - destruct (Z.eqb_spec (bt_ptr b) (bt_ptr b0)).
    + simpl. exists b. rewrite Hcont. split; reflexivity.
    + destruct (Z.ltb_spec (bt_ptr b) (bt_ptr b0)); simpl.
      * destruct (Z.leb_spec (bt_ptr b0) addr).
        -- destruct (bt_contains_ptr b0 addr) eqn:Hb0.
           ++ exists b0; split; [reflexivity | exact Hb0].
           ++ exists b; rewrite Hcont; split; reflexivity.
        -- exists b; rewrite Hcont; split; reflexivity.
      * destruct (Z.leb_spec (bt_ptr b) addr).
        -- exists b; rewrite Hcont; split; reflexivity.
        -- unfold bt_contains_ptr in Hcont. apply andb_prop in Hcont as [Hle _].
           apply Z.leb_le in Hle. lia.
  - destruct (Z.ltb_spec (bt_ptr b) pv); simpl.
    + destruct (Z.leb_spec pv addr).
      * destruct (pt_find r addr) as [br|] eqn:Hr.
        -- exists br. split; [reflexivity |].
           apply Hprev. simpl. destruct (Z.leb_spec pv addr); [rewrite Hr; reflexivity | lia].
        -- apply IHl; [exact Hcont |].
           intros b' Hb'. apply Hprev. simpl.
           destruct (Z.leb_spec pv addr); [rewrite Hr; exact Hb' | lia].
      * apply IHl; [exact Hcont |].
        intros b' Hb'. apply Hprev. simpl.
        destruct (Z.leb_spec pv addr); [lia | exact Hb'].
    + destruct (Z.leb_spec pv addr).
      * destruct (IHr b addr Hcont) as [br [Hfr Hcr]].
        -- intros b' Hb'. apply Hprev. simpl.
           destruct (Z.leb_spec pv addr); [rewrite Hb'; reflexivity | lia].
        -- rewrite Hfr. exists br. split; [reflexivity | exact Hcr].
      * unfold bt_contains_ptr in Hcont. apply andb_prop in Hcont as [Hle _].
        apply Z.leb_le in Hle. lia.
Qed.

(* ========================================================================= *)
(* Section 2: Bittree observation model, bounds & safe locations (#273-#277) *)
(* ========================================================================= *)

Record safe_loc := mk_safe_loc {
  sl_addr : Z;
  sl_size : Z;
  sl_writeable : bool;
  sl_freeable : bool;
  sl_initialized : bool
}.

Record bt_state := mk_bt_state {
  bs_trie : pt_tree;
  bs_safelocs : list safe_loc
}.

Fixpoint find_safeloc (sls : list safe_loc) (addr sz : Z) : option safe_loc :=
  match sls with
  | [] => None
  | sl :: tl =>
    if (sl_addr sl <=? addr) && (addr + sz <=? sl_addr sl + sl_size sl)
    then Some sl
    else find_safeloc tl addr sz
  end.

Definition bt_valid (st : bt_state) (addr sz : Z) : bool :=
  if sz <=? 0 then true
  else match find_safeloc (bs_safelocs st) addr sz with
       | Some sl => sl_writeable sl
       | None =>
         match pt_find (bs_trie st) addr with
         | Some b =>
           negb (bt_readonly b) && (sz <=? bt_size b - (addr - bt_ptr b))
         | None => false
         end
       end.

Definition bt_valid_read (st : bt_state) (addr sz : Z) : bool :=
  if sz <=? 0 then true
  else match find_safeloc (bs_safelocs st) addr sz with
       | Some _ => true
       | None =>
         match pt_find (bs_trie st) addr with
         | Some b => sz <=? bt_size b - (addr - bt_ptr b)
         | None => false
         end
       end.

Theorem bt_valid_implies_valid_read : forall st addr sz,
  bt_valid st addr sz = true -> bt_valid_read st addr sz = true.
Proof.
  intros st addr sz Hv. unfold bt_valid, bt_valid_read in *.
  destruct (sz <=? 0); [reflexivity |].
  destruct (find_safeloc (bs_safelocs st) addr sz); [reflexivity |].
  destruct (pt_find (bs_trie st) addr) as [b|]; [| discriminate].
  apply andb_prop in Hv as [_ Hsz]. exact Hsz.
Qed.

(** Bit-level initialization range check inside a block. *)
Fixpoint range_all_init (bits : list bool) (off len : nat) : bool :=
  match len with
  | O => true
  | S len' => nth off bits false && range_all_init bits (S off) len'
  end.

Definition block_all_init (b : bt_block) : bool :=
  range_all_init (bt_init_bits b) 0 (Z.to_nat (bt_size b)).

(** Verified [bt_initialized]: handles [sz <= 0] (vacuously true) AND checks
    [sz <= bt_size b - (addr - bt_ptr b)] before consulting [init_bits]. *)
Definition bt_initialized (st : bt_state) (addr sz : Z) : bool :=
  if sz <=? 0 then true
  else match find_safeloc (bs_safelocs st) addr sz with
       | Some sl => sl_initialized sl
       | None =>
         match pt_find (bs_trie st) addr with
         | Some b =>
           let off := addr - bt_ptr b in
           if sz <=? bt_size b - off then
             range_all_init (bt_init_bits b) (Z.to_nat off) (Z.to_nat sz)
           else false
         | None => false
         end
       end.

(** Upstream [e_acsl_bittree_observation_model.c:176-202] (#275):
    omits bounds check [sz <= bt_size b - off]; when [init_bytes == size]
    ([block_all_init b = true]), returns [true] for ANY [sz]! *)
Definition bt_initialized_upstream (st : bt_state) (addr sz : Z) : bool :=
  match find_safeloc (bs_safelocs st) addr sz with
  | Some sl => sl_initialized sl
  | None =>
    match pt_find (bs_trie st) addr with
    | Some b =>
      if block_all_init b then true
      else range_all_init (bt_init_bits b) (Z.to_nat (addr - bt_ptr b)) (Z.to_nat sz)
    | None => false
    end
  end.

Theorem bt_initialized_oob_false : forall b addr sz,
  0 < sz ->
  bt_contains_ptr b addr = true ->
  bt_size b - (addr - bt_ptr b) < sz ->
  bt_initialized (mk_bt_state (PTLeaf b) []) addr sz = false.
Proof.
  intros b addr sz Hsz Hcont Hoob.
  unfold bt_initialized. simpl.
  assert (H1 : (sz <=? 0) = false) by (apply Z.leb_gt; lia).
  rewrite H1, Hcont.
  assert (H2 : (sz <=? bt_size b - (addr - bt_ptr b)) = false) by (apply Z.leb_gt; lia).
  rewrite H2. reflexivity.
Qed.

Theorem bt_initialized_empty_true : forall st addr sz,
  sz <= 0 -> bt_initialized st addr sz = true.
Proof.
  intros st addr sz Hsz. unfold bt_initialized.
  assert (H1 : (sz <=? 0) = true) by (apply Z.leb_le; lia).
  rewrite H1. reflexivity.
Qed.

(** Safe location initialization under [-m bittree] (#276):
    - Verified: [bt_memory_init_verified] registers [std_safelocs] (e.g. [stdout]).
    - Upstream ([e_acsl_bittree_observation_model.c:581-593]): omits
      [collect_safe_locations()], leaving [bs_safelocs = []]. *)
Definition stdout_safeloc (addr : Z) : safe_loc :=
  mk_safe_loc addr 216 true false true.

Definition bt_memory_init_verified (stdout_addr : Z) : bt_state :=
  mk_bt_state PTEmpty [stdout_safeloc stdout_addr].

Definition bt_memory_init_upstream (_stdout_addr : Z) : bt_state :=
  mk_bt_state PTEmpty [].

Theorem bt_memory_init_verified_stdout_valid : forall a,
  bt_valid (bt_memory_init_verified a) a 216 = true.
Proof.
  intros a. unfold bt_valid, bt_memory_init_verified, stdout_safeloc. simpl.
  rewrite Z.leb_refl, Z.leb_refl. reflexivity.
Qed.

(** [\freeable] query (#273, #274):
    - Verified: safe location returns [sl_freeable sl] ([false] for [stdout]);
      trie lookup uses verified [pt_lookup].
    - Upstream segment (#273, [e_acsl_segment_observation_model.c:129-130]):
      returns [true] unconditionally whenever [find_safeloc] hits!
    - Upstream bittree (#274, [e_acsl_patricia_trie.c:457]): uses broken
      [pt_lookup_upstream]. *)
Definition bt_freeable_with
    (lookup : pt_tree -> Z -> option bt_block)
    (safeloc_bug : bool)
    (st : bt_state) (addr : Z) : bool :=
  if Z.eqb addr 0 then false
  else match find_safeloc (bs_safelocs st) addr 1 with
       | Some sl => if safeloc_bug then true else sl_freeable sl
       | None =>
         match lookup (bs_trie st) addr with
         | Some b => bt_freeable b
         | None => false
         end
       end.

Definition bt_freeable_verified := bt_freeable_with pt_lookup false.
Definition seg_freeable_upstream := bt_freeable_with pt_lookup true.
Definition bt_freeable_upstream := bt_freeable_with pt_lookup_upstream false.

Theorem bt_freeable_verified_stdout_false : forall a,
  a <> 0 ->
  bt_freeable_verified (bt_memory_init_verified a) a = false.
Proof.
  intros a Hnz. unfold bt_freeable_verified, bt_freeable_with, bt_memory_init_verified, stdout_safeloc.
  simpl. destruct (Z.eqb_spec a 0); [contradiction |].
  assert (H1 : (a <=? a) = true) by (apply Z.leb_le; lia).
  assert (H2 : (a + 1 <=? a + 216) = true) by (apply Z.leb_le; lia).
  rewrite H1, H2. reflexivity.
Qed.

Theorem bt_freeable_verified_heap_base : forall t sls a sz bits,
  a <> 0 ->
  find_safeloc sls a 1 = None ->
  bt_freeable_verified (mk_bt_state (pt_insert t (mk_bt_block a sz false true bits)) sls) a = true.
Proof.
  intros t sls a sz bits Hnz Hnsl.
  unfold bt_freeable_verified, bt_freeable_with. simpl.
  destruct (Z.eqb_spec a 0); [contradiction |].
  rewrite Hnsl.
  change a with (bt_ptr (mk_bt_block a sz false true bits)) at 2.
  rewrite pt_lookup_insert_hit. reflexivity.
Qed.

(** Shared [\separated], [\block_length], [\base_addr], [\offset]. *)
Definition bt_separated (a1 sz1 a2 sz2 : Z) : bool :=
  (sz1 <=? 0) || (sz2 <=? 0) || (a1 + sz1 <=? a2) || (a2 + sz2 <=? a1).

Theorem bt_separated_sym : forall a1 sz1 a2 sz2,
  bt_separated a1 sz1 a2 sz2 = bt_separated a2 sz2 a1 sz1.
Proof.
  intros a1 sz1 a2 sz2. unfold bt_separated.
  destruct (sz1 <=? 0), (sz2 <=? 0), (a1 + sz1 <=? a2), (a2 + sz2 <=? a1); reflexivity.
Qed.

Theorem bt_separated_empty : forall a1 sz1 a2 sz2,
  (sz1 <= 0 \/ sz2 <= 0) -> bt_separated a1 sz1 a2 sz2 = true.
Proof.
  intros a1 sz1 a2 sz2 [H1 | H2]; unfold bt_separated.
  - apply Z.leb_le in H1. rewrite H1. reflexivity.
  - apply Z.leb_le in H2. rewrite H2, orb_true_r. reflexivity.
Qed.

Definition bt_block_length (st : bt_state) (addr : Z) : option Z :=
  match find_safeloc (bs_safelocs st) addr 1 with
  | Some sl => Some (sl_size sl)
  | None => option_map bt_size (pt_find (bs_trie st) addr)
  end.

Definition bt_base_addr (st : bt_state) (addr : Z) : option Z :=
  match find_safeloc (bs_safelocs st) addr 1 with
  | Some sl => Some (sl_addr sl)
  | None => option_map bt_ptr (pt_find (bs_trie st) addr)
  end.

Definition bt_offset (st : bt_state) (addr : Z) : option Z :=
  option_map (fun base => addr - base) (bt_base_addr st addr).

Theorem bt_base_offset_consistent : forall st addr base,
  bt_base_addr st addr = Some base ->
  bt_offset st addr = Some (addr - base).
Proof.
  intros st addr base H. unfold bt_offset. rewrite H. reflexivity.
Qed.

(** Shared [\object_pointer(ptr)] (#277, [e_acsl_observation_model.c:103-107]):
    - Verified (ACSL 2.7.1): true iff [ptr = 0] OR [bt_valid_read(ptr, sz)]
      OR [bt_valid_read(ptr - sz, sz)] (one-past-the-end of a readable block).
    - Upstream: omits [ptr = 0] and calls [bt_valid] (rejecting [\null] and
      read-only blocks such as string literals). *)
Definition object_pointer_verified (st : bt_state) (addr sz : Z) : bool :=
  Z.eqb addr 0 || bt_valid_read st addr sz || bt_valid_read st (addr - sz) sz.

Definition object_pointer_upstream (st : bt_state) (addr sz : Z) : bool :=
  bt_valid st addr sz || bt_valid st (addr - sz) sz.

Theorem object_pointer_verified_null : forall st sz,
  object_pointer_verified st 0 sz = true.
Proof. intros st sz. reflexivity. Qed.

Theorem object_pointer_verified_readonly : forall b sz,
  0 < sz ->
  sz <= bt_size b ->
  object_pointer_verified (mk_bt_state (PTLeaf b) []) (bt_ptr b) sz = true.
Proof.
  intros b sz Hpos Hle. unfold object_pointer_verified, bt_valid_read. simpl.
  destruct (Z.eqb (bt_ptr b) 0); [reflexivity | simpl].
  assert (H1 : (sz <=? 0) = false) by (apply Z.leb_gt; lia).
  assert (H2 : bt_contains_ptr b (bt_ptr b) = true).
  { unfold bt_contains_ptr.
    rewrite Z.leb_refl.
    assert (Hlt : (bt_ptr b <? bt_ptr b + bt_size b) = true) by (apply Z.ltb_lt; lia).
    rewrite Hlt. reflexivity. }
  assert (H3 : (sz <=? bt_size b - (bt_ptr b - bt_ptr b)) = true) by (apply Z.leb_le; lia).
  rewrite H1, H2, H3. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: Libc, e_acsl_string, and e_acsl_stdio runtimes (#278-#281)     *)
(* ========================================================================= *)

(** [memcpy] initialization propagation (#278, [libc.ml:343-347]):
    - Verified: copies first [n] byte-initialization booleans from [src_init].
    - Upstream: unconditionally marks all [n] destination bytes [true]. *)
Definition libc_memcpy_init_verified (src_init : list bool) (n : nat) : list bool :=
  firstn n src_init.

Definition libc_memcpy_init_upstream (_src_init : list bool) (n : nat) : list bool :=
  repeat true n.

Theorem libc_memcpy_init_verified_exact : forall src n i,
  (i < n)%nat ->
  nth i (libc_memcpy_init_verified src n) false = nth i src false.
Proof.
  intros src n i Hi. unfold libc_memcpy_init_verified.
  revert src i Hi. induction n as [|n IH]; intros src i Hi; [lia |].
  destruct src as [|h t]; simpl.
  - destruct i; reflexivity.
  - destruct i; [reflexivity | apply IH; lia].
Qed.

(** [strncat(dest, src, n)] source validity check (#279, [libc.ml:283-301]):
    C99 7.21.3.2 reads at most [n] bytes from [src] and does not require a NUL
    terminator inside [src] when [src] has at least [n] allocated bytes.
    - Verified: succeeds if [src] contains NUL within [n] bytes OR [length src >= n].
    - Upstream: runs unbounded [strlen(src)], failing if [src] has no NUL byte. *)
Fixpoint has_nul_within (bytes : list Z) (n : nat) : bool :=
  match n, bytes with
  | O, _ => false
  | _, [] => false
  | S n', b :: tl => Z.eqb b 0 || has_nul_within tl n'
  end.

Definition has_nul_any (bytes : list Z) : bool :=
  existsb (fun b => Z.eqb b 0) bytes.

Definition libc_strncat_src_ok_verified (src : list Z) (n : nat) : bool :=
  has_nul_within src n || Nat.leb n (length src).

Definition libc_strncat_src_ok_upstream (src : list Z) (_n : nat) : bool :=
  has_nul_any src.

Theorem libc_strncat_verified_non_nul_exact_len : forall src,
  libc_strncat_src_ok_verified src (length src) = true.
Proof.
  intros src. unfold libc_strncat_src_ok_verified.
  rewrite Nat.leb_refl, orb_true_r. reflexivity.
Qed.

(** [e_acsl_stdio.c:288-291] [fetch_format_argno] (#280):
    For positional directive [ind] (1-based) with leading flag character
    [starts_with_zero]:
    - Verified: always assigns [arg_index := ind].
    - Upstream: returns early on ['0'] flag, leaving zero-initialized
      [arg_index := 0]. *)
Definition stdio_argno_verified (ind : Z) (_starts_with_zero : bool) : Z := ind.

Definition stdio_argno_upstream (ind : Z) (starts_with_zero : bool) : Z :=
  if starts_with_zero then 0 else ind.

Theorem stdio_argno_verified_exact : forall ind zflag,
  stdio_argno_verified ind zflag = ind.
Proof. reflexivity. Qed.

(** [e_acsl_string.c:237-242] [eacsl_builtin_memcmp] (#281):
    C99 7.21.4.1 permits overlapping or identical buffers in [memcmp].
    - Verified: requires both spans readable ([valid1 && valid2]), regardless of overlap.
    - Upstream: calls [validate_overlapping_spaces(..., "memcpy")], rejecting overlap. *)
Definition string_memcmp_ok_verified
    (valid1 valid2 : bool) (_a1 _a2 _n : Z) : bool :=
  valid1 && valid2.

Definition string_memcmp_ok_upstream
    (valid1 valid2 : bool) (a1 a2 n : Z) : bool :=
  valid1 && valid2 && bt_separated a1 n a2 n.

Theorem string_memcmp_verified_allows_identical : forall a n,
  string_memcmp_ok_verified true true a a n = true.
Proof. reflexivity. Qed.
