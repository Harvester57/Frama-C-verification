(** * InitScopingCompCertBridge: [InitScoping_core] against upstream CompCert 3.18.

    Anchors the program-initialization, [-lib-entry], and escaping-local
    scoping abstractions of [InitScoping_core] directly to the memory model
    of upstream [coq-compcert.3.18]: [Memdata.memval], [Memdata.encode_val],
    [Memory.Mem.{alloc,store,storebytes,loadbytes,free,free_list}],
    [Globalenvs.Genv.{init_mem,store_init_data_list,bytes_of_init_data_list}],
    [Clight.alloc_variables], [Clight.blocks_of_env], and
    [ClightBigstep.eval_funcall].  Zero mirrors: every memory value, byte
    encoding, and memory operation is the upstream one.

    Concrete correspondence:
    - abstract base [b > 0] is CompCert block [Z.to_pos b];
    - a CompCert [memval] is read as a [conc_byte]: [Undef] is [CBUndef],
      [Byte x] is [CBVal (Byte.unsigned x)], a pointer fragment
      [Fragment (Vptr blk ofs) _ _] is [CBPtrFrag (Z.pos blk) (Ptrofs.unsigned ofs)],
      and any other fragment is indeterminate ([CBUndef]);
    - [gamma_mem live st M]: every [live] base is a valid CompCert block of
      [M], and the abstract state [st] covers the contents of [M]
      ([InitScopingTypes.gamma_state]).

    Little-Endian and Big-Endian byte layouts are both covered through
    [OffsetmapCompCertBridge.encode_int_le]; [Genv.init_mem] itself is the
    x86_64 (Little-Endian, 64-bit pointers) instance of upstream CompCert. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs.
From compcert.cfrontend Require Ctypes Clight ClightBigstep.
From OffsetmapVerified Require Import VOrUninit.
From OffsetmapVerified Require OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes CvalOffsetmapBridge.
From ModelVerified Require ModelTypes.
From InitScopingVerified Require Import InitScopingTypes GlobalInit LibEntryInit LocalsScoping.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Mem.alloc Mem.loadbytes.

(** Section 1: Concrete correspondence *)

Definition conc_of_memval (mv : memval) : conc_byte :=
  match mv with
  | Undef => CBUndef
  | Byte x => CBVal (Byte.unsigned x)
  | Fragment (Vptr blk ofs) _ _ => CBPtrFrag (Z.pos blk) (Ptrofs.unsigned ofs)
  | Fragment _ _ _ => CBUndef
  end.

Definition cm_of_contents (c : PMap.t (ZMap.t memval)) : conc_mem :=
  fun b q => conc_of_memval (ZMap.get q (PMap.get (Z.to_pos b) c)).

Definition cm_of_mem (M : Mem.mem) : conc_mem := cm_of_contents (Mem.mem_contents M).

Definition match_live (live : base_id -> bool) (M : Mem.mem) : Prop :=
  forall b, live b = true -> 0 < b /\ Mem.valid_block M (Z.to_pos b).

Definition gamma_mem (live : base_id -> bool) (st : init_state) (M : Mem.mem) : Prop :=
  match_live live M /\ gamma_state live st (cm_of_mem M).

(** The canonical liveness of a memory: every allocated block. *)
Definition live_of_mem (M : Mem.mem) (b : base_id) : bool :=
  Z.ltb 0 b && Pos.ltb (Z.to_pos b) (Mem.nextblock M).

(** Pointers stored in live blocks target valid blocks. *)
Definition ptrs_valid (live : base_id -> bool) (M : Mem.mem) : Prop :=
  forall b q blk o qt n, live b = true ->
    ZMap.get q (PMap.get (Z.to_pos b) (Mem.mem_contents M)) = Fragment (Vptr blk o) qt n ->
    Mem.valid_block M blk.

Definition live_add (locs : list (base_id * Z)) (live : base_id -> bool) (b : base_id) : bool :=
  in_list_b b (map fst locs) || live b.

Definition free_list_of (locs : list (base_id * Z)) : list (block * Z * Z) :=
  map (fun bs => (Z.to_pos (fst bs), 0, snd bs)) locs.

Lemma match_live_of_mem : forall M, match_live (live_of_mem M) M.
Proof.
  intros M b H. unfold live_of_mem in H. apply andb_prop in H as [H1 H2].
  split; [apply Z.ltb_lt | apply Pos.ltb_lt]; assumption.
Qed.

Lemma match_live_ext : forall l1 l2 M, (forall b, l1 b = l2 b) -> match_live l1 M -> match_live l2 M.
Proof. intros l1 l2 M E H b Hb. apply H. rewrite E. exact Hb. Qed.

Lemma ptrs_valid_ext : forall l1 l2 M, (forall b, l1 b = l2 b) -> ptrs_valid l1 M -> ptrs_valid l2 M.
Proof. intros l1 l2 M E H b q blk o qt n Hb Hc. apply (H b q blk o qt n); [rewrite E |]; assumption. Qed.

Lemma gamma_cell_live_agree : forall l1 l2 c cb,
  (forall blk ofs, cb = CBPtrFrag blk ofs -> l2 blk = l1 blk) -> gamma_cell l1 c cb -> gamma_cell l2 c cb.
Proof. intros l1 l2 c [| n | blk ofs |] E H; simpl in *; [.. | rewrite (E blk ofs eq_refl) |]; exact H. Qed.

Lemma gamma_state_live_ext : forall l1 l2 st cm,
  (forall b, l1 b = l2 b) -> gamma_state l1 st cm -> gamma_state l2 st cm.
Proof.
  intros l1 l2 st cm E [Hb H]. split; [exact Hb |].
  intros b bm Hf Hl. destruct (H b bm Hf Hl) as [Hlb Hg].
  split; [rewrite <- E; exact Hlb |].
  intros q Hq. apply (gamma_cell_live_agree l1 l2); [intros blk ofs _; symmetry; apply E | apply Hg; exact Hq].
Qed.

Lemma gamma_mem_live_ext : forall l1 l2 st M,
  (forall b, l1 b = l2 b) -> gamma_mem l1 st M -> gamma_mem l2 st M.
Proof. intros l1 l2 st M E [Hm Hg]. split; [eapply match_live_ext | eapply gamma_state_live_ext]; eassumption. Qed.

Lemma gamma_state_repack : forall live st cm n fr cl,
  gamma_state live st cm -> gamma_state live (mk_init_state n (st_blocks st) fr cl (st_bottom st)) cm.
Proof. intros live st cm n fr cl [Hb H]. split; [exact Hb | exact H]. Qed.

Lemma gamma_state_repack_false : forall live st cm n fr cl,
  gamma_state live st cm -> gamma_state live (mk_init_state n (st_blocks st) fr cl false) cm.
Proof. intros live st cm n fr cl [_ H]. split; [reflexivity | exact H]. Qed.

Lemma state_find_block_pos : forall st b bm,
  wf_init_state st -> state_find_block b st = Some bm -> 0 < b /\ wf_block_mem bm.
Proof.
  intros st b bm (_ & Hs & Hall & _) Hf.
  apply ModelTypes.am_find_In in Hf; [| exact Hs].
  rewrite Forall_forall in Hall. destruct (Hall (b, bm) Hf) as [[Hb _] Hw].
  split; assumption.
Qed.

(** Section 2: Upstream memory contents lemmas *)

Lemma setN_nth : forall vl p c q,
  p <= q < p + Z.of_nat (length vl) ->
  ZMap.get q (Mem.setN vl p c) = nth (Z.to_nat (q - p)) vl Undef.
Proof.
  induction vl as [| v vl IH]; intros p c q Hq; cbn [length] in Hq; [lia |].
  cbn [Mem.setN].
  destruct (Z.eq_dec q p) as [-> | Hne].
  - rewrite Mem.setN_outside by lia. rewrite ZMap.gss.
    replace (p - p) with 0 by lia. reflexivity.
  - rewrite IH by lia.
    replace (Z.to_nat (q - p)) with (S (Z.to_nat (q - (p + 1)))) by lia. reflexivity.
Qed.

Lemma getN_nth : forall n p c k,
  (k < n)%nat -> nth k (Mem.getN n p c) Undef = ZMap.get (p + Z.of_nat k) c.
Proof.
  induction n as [| n IH]; intros p c k Hk; [lia |].
  cbn [Mem.getN]. destruct k as [| k].
  - cbn [nth]. rewrite Z.add_0_r. reflexivity.
  - cbn [nth]. rewrite IH by lia. f_equal. lia.
Qed.

Lemma storebytes_cm : forall M blk ofs bytes M' b q,
  Mem.storebytes M blk ofs bytes = Some M' ->
  cm_of_mem M' b q =
    if Pos.eqb (Z.to_pos b) blk && Z.leb ofs q && Z.ltb q (ofs + Z.of_nat (length bytes))
    then conc_of_memval (nth (Z.to_nat (q - ofs)) bytes Undef)
    else cm_of_mem M b q.
Proof.
  intros M blk ofs bytes M' b q H. unfold cm_of_mem, cm_of_contents.
  rewrite (Mem.storebytes_mem_contents _ _ _ _ _ H).
  destruct (Pos.eqb_spec (Z.to_pos b) blk) as [E | E].
  - rewrite E, PMap.gss. cbn [andb].
    destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.of_nat (length bytes))); cbn [andb];
      [rewrite setN_nth by lia | rewrite Mem.setN_outside by lia |
       rewrite Mem.setN_outside by lia | rewrite Mem.setN_outside by lia]; reflexivity.
  - cbn [andb]. rewrite PMap.gso by exact E. reflexivity.
Qed.

Lemma store_cm : forall chunk M blk ofs v M' b q,
  Mem.store chunk M blk ofs v = Some M' ->
  cm_of_mem M' b q =
    if Pos.eqb (Z.to_pos b) blk && Z.leb ofs q && Z.ltb q (ofs + Z.of_nat (length (encode_val chunk v)))
    then conc_of_memval (nth (Z.to_nat (q - ofs)) (encode_val chunk v) Undef)
    else cm_of_mem M b q.
Proof.
  intros chunk M blk ofs v M' b q H. unfold cm_of_mem, cm_of_contents.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ H).
  destruct (Pos.eqb_spec (Z.to_pos b) blk) as [E | E].
  - rewrite E, PMap.gss. cbn [andb].
    destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.of_nat (length (encode_val chunk v))));
      cbn [andb]; [rewrite setN_nth by lia | rewrite Mem.setN_outside by lia |
       rewrite Mem.setN_outside by lia | rewrite Mem.setN_outside by lia]; reflexivity.
  - cbn [andb]. rewrite PMap.gso by exact E. reflexivity.
Qed.

Lemma alloc_contents : forall M lo hi M' blk,
  Mem.alloc M lo hi = (M', blk) -> Mem.mem_contents M' = PMap.set blk (ZMap.init Undef) (Mem.mem_contents M).
Proof. intros M lo hi M' blk H. unfold Mem.alloc in H. injection H as <- <-. reflexivity. Qed.

Lemma alloc_cm : forall M lo hi M' blk b q,
  Mem.alloc M lo hi = (M', blk) -> cm_of_mem M' b q = if Pos.eqb (Z.to_pos b) blk then CBUndef else cm_of_mem M b q.
Proof.
  intros M lo hi M' blk b q H. unfold cm_of_mem, cm_of_contents. rewrite (alloc_contents _ _ _ _ _ H).
  destruct (Pos.eqb_spec (Z.to_pos b) blk) as [-> | E]; [rewrite PMap.gss, ZMap.gi | rewrite PMap.gso by exact E]; reflexivity.
Qed.

Lemma free_contents : forall M blk lo hi M', Mem.free M blk lo hi = Some M' -> Mem.mem_contents M' = Mem.mem_contents M.
Proof. intros M blk lo hi M' H. rewrite (Mem.free_result _ _ _ _ _ H). reflexivity. Qed.

Lemma free_list_contents : forall l M M', Mem.free_list M l = Some M' -> Mem.mem_contents M' = Mem.mem_contents M.
Proof.
  induction l as [| [[b lo] hi] l IH]; intros M M' H; cbn [Mem.free_list] in H; [inversion H; reflexivity |].
  destruct (Mem.free M b lo hi) as [M1 |] eqn:Hf; [rewrite (IH _ _ H); exact (free_contents _ _ _ _ _ Hf) | discriminate].
Qed.

Lemma free_list_valid : forall l M M' b, Mem.free_list M l = Some M' -> Mem.valid_block M b -> Mem.valid_block M' b.
Proof.
  induction l as [| [[b' lo] hi] l IH]; intros M M' b H Hv; cbn [Mem.free_list] in H; [inversion H; subst; exact Hv |].
  destruct (Mem.free M b' lo hi) as [M1 |] eqn:Hf; [exact (IH M1 M' b H (Mem.valid_block_free_1 _ _ _ _ _ Hf _ Hv)) | discriminate].
Qed.

Lemma free_list_perm_back : forall l M M' b ofs k p, Mem.free_list M l = Some M' -> Mem.perm M' b ofs k p -> Mem.perm M b ofs k p.
Proof.
  induction l as [| [[b' lo] hi] l IH]; intros M M' b ofs k p H Hp; cbn [Mem.free_list] in H; [inversion H; subst; exact Hp |].
  destruct (Mem.free M b' lo hi) as [M1 |] eqn:Hf; [exact (Mem.perm_free_3 _ _ _ _ _ Hf _ _ _ _ (IH _ _ _ _ _ _ H Hp)) | discriminate].
Qed.

Lemma free_list_freed : forall l M M' blk lo hi ofs,
  Mem.free_list M l = Some M' -> In (blk, lo, hi) l -> lo <= ofs < hi -> ~ Mem.perm M' blk ofs Cur Nonempty.
Proof.
  induction l as [| [[b lo'] hi'] l IH]; intros M M' blk lo hi ofs H Hin Hofs; [destruct Hin |].
  cbn [Mem.free_list] in H. destruct (Mem.free M b lo' hi') as [M1 |] eqn:Hf; [| discriminate].
  destruct Hin as [E | Hin]; [| exact (IH _ _ _ _ _ _ H Hin Hofs)].
  inversion E; subst. intros Hp. exact (Mem.perm_free_2 _ _ _ _ _ Hf ofs Cur Nonempty Hofs (free_list_perm_back _ _ _ _ _ _ _ H Hp)).
Qed.

Lemma loadbytes_contents : forall M blk ofs len vl,
  Mem.loadbytes M blk ofs len = Some vl ->
  Mem.range_perm M blk ofs (ofs + len) Cur Readable /\ vl = Mem.getN (Z.to_nat len) ofs (PMap.get blk (Mem.mem_contents M)).
Proof.
  intros M blk ofs len vl H. unfold Mem.loadbytes in H.
  destruct (Mem.range_perm_dec M blk ofs (ofs + len) Cur Readable) as [Hp |]; [inversion H; subst; auto | discriminate].
Qed.

Lemma loadbytes_nth : forall M blk n bytes q,
  Mem.loadbytes M blk 0 n = Some bytes -> 0 <= q < n -> ZMap.get q (PMap.get blk (Mem.mem_contents M)) = nth (Z.to_nat q) bytes Undef.
Proof. intros M blk n bytes q H Hq. destruct (loadbytes_contents _ _ _ _ _ H) as [_ ->]. rewrite getN_nth by lia. f_equal. lia. Qed.

Lemma repeat_nth_lt : forall (A : Type) (a d : A) m k, (k < m)%nat -> nth k (repeat a m) d = a.
Proof. intros A a d m. induction m as [| m IH]; intros k Hk; [lia | destruct k; [reflexivity | apply IH; lia]]. Qed.

Lemma inj_value_Q64_nth : forall v k, (k < 8)%nat -> exists m, nth k (inj_value Q64 v) Undef = Fragment v Q64 m.
Proof. intros v k Hk. do 8 (destruct k as [| k]; [eexists; reflexivity |]). lia. Qed.

Lemma encode_int_eq_le : forall n x,
  encode_int n x = OffsetmapCompCertBridge.encode_int_le true n x.
Proof. intros n x. rewrite <- OffsetmapCompCertBridge.encode_int_le_cc. reflexivity. Qed.

(** Section 3: Byte encodings (Little-Endian and Big-Endian) *)

Lemma encode_int_bytes_nth_nat : forall le n x j,
  (j < n)%nat ->
  nth j (encode_int_bytes le (Z.of_nat n) x) 0 =
  if le then byte_of_int_le x (Z.of_nat j) else byte_of_int_be (Z.of_nat n) x (Z.of_nat j).
Proof.
  intros le n x j Hj.
  pose proof (encode_int_bytes_nth le (Z.of_nat n) x (Z.of_nat j) ltac:(lia) ltac:(lia)) as H.
  rewrite Nat2Z.id in H. exact H.
Qed.

(** Every byte of upstream [encode_int_le] (both byte orders) is the
    corresponding byte of [GlobalInit.encode_int_bytes]. *)
Theorem compcert_encode_int_bytes_agree : forall le n x j,
  (j < n)%nat ->
  Byte.unsigned (nth j (OffsetmapCompCertBridge.encode_int_le le n x) Byte.zero) =
  nth j (encode_int_bytes le (Z.of_nat n) x) 0.
Proof.
  intros le n x j Hj.
  rewrite OffsetmapCompCertBridge.nth_encode_int_le by exact Hj.
  rewrite encode_int_bytes_nth_nat by exact Hj.
  rewrite Byte.unsigned_repr_eq. change Byte.modulus with 256.
  destruct le; cbv beta iota; unfold byte_of_int_le, byte_of_int_be;
    rewrite Z.shiftr_div_pow2 by lia; reflexivity.
Qed.

Lemma block_write_int_cm_sound : forall le live bm cm cm' ofs n x,
  wf_block_mem bm -> gamma_block live bm cm ->
  (forall q, cm' q =
    if Z.leb ofs q && Z.ltb q (ofs + Z.of_nat n)
    then conc_of_memval (nth (Z.to_nat (q - ofs))
           (inj_bytes (OffsetmapCompCertBridge.encode_int_le le n x)) Undef)
    else cm q) ->
  wf_block_mem (block_write_bytes_list ofs (encode_int_bytes le (Z.of_nat n) x) bm) /\
  gamma_block live (block_write_bytes_list ofs (encode_int_bytes le (Z.of_nat n) x) bm) cm'.
Proof.
  intros le live bm cm cm' ofs n x Hwf Hg Hcm.
  split; [apply block_write_bytes_list_wf; exact Hwf |].
  intros q Hq. rewrite (proj1 (block_write_bytes_list_meta _ _ _)) in Hq.
  rewrite block_write_bytes_list_read by assumption.
  rewrite Hcm, encode_int_bytes_len, Z.max_r by lia.
  destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + Z.of_nat n)); cbn [andb];
    try (apply Hg; exact Hq).
  rewrite OffsetmapCompCertBridge.nth_inj_bytes
    by (rewrite OffsetmapCompCertBridge.encode_int_le_length; lia).
  cbn [conc_of_memval].
  rewrite <- (compcert_encode_int_bytes_agree le n x (Z.to_nat (q - ofs))) by lia.
  apply gamma_cell_byte.
  pose proof (Byte.unsigned_range (nth (Z.to_nat (q - ofs))
                (OffsetmapCompCertBridge.encode_int_le le n x) Byte.zero)) as R.
  change Byte.modulus with 256 in R. lia.
Qed.

(** [Mem.storebytes] of an encoded integer (LE or BE) is soundly abstracted
    by [block_write_bytes_list] of [encode_int_bytes]. *)
Theorem compcert_storebytes_int_endian_sound : forall le live bm M M' b ofs n x,
  wf_block_mem bm ->
  gamma_block live bm (cm_of_mem M b) ->
  Mem.storebytes M (Z.to_pos b) ofs (inj_bytes (OffsetmapCompCertBridge.encode_int_le le n x)) = Some M' ->
  wf_block_mem (block_write_bytes_list ofs (encode_int_bytes le (Z.of_nat n) x) bm) /\
  gamma_block live (block_write_bytes_list ofs (encode_int_bytes le (Z.of_nat n) x) bm)
    (cm_of_mem M' b).
Proof.
  intros le live bm M M' b ofs n x Hwf Hg Hst.
  apply (block_write_int_cm_sound le live bm (cm_of_mem M b) (cm_of_mem M' b) ofs n x Hwf Hg).
  intro q. rewrite (storebytes_cm _ _ _ _ _ _ _ Hst), Pos.eqb_refl. cbn [andb].
  unfold inj_bytes. rewrite length_map, OffsetmapCompCertBridge.encode_int_le_length. reflexivity.
Qed.

(** Upstream [Mem.store] of an integer chunk (x86_64 Little-Endian). *)
Theorem compcert_store_int_le_sound : forall live bm M M' b ofs chunk i,
  (chunk = Mint8signed \/ chunk = Mint8unsigned \/ chunk = Mint16signed \/
   chunk = Mint16unsigned \/ chunk = Mint32) ->
  wf_block_mem bm ->
  gamma_block live bm (cm_of_mem M b) ->
  Mem.store chunk M (Z.to_pos b) ofs (Vint i) = Some M' ->
  wf_block_mem (block_write_bytes_list ofs (encode_int_bytes true (size_chunk chunk) (Int.unsigned i)) bm) /\
  gamma_block live (block_write_bytes_list ofs (encode_int_bytes true (size_chunk chunk) (Int.unsigned i)) bm)
    (cm_of_mem M' b).
Proof.
  intros live bm M M' b ofs chunk i Hc Hwf Hg Hst.
  assert (Henc : encode_val chunk (Vint i) =
    inj_bytes (OffsetmapCompCertBridge.encode_int_le true (size_chunk_nat chunk) (Int.unsigned i))).
  { destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [encode_val size_chunk_nat];
      rewrite encode_int_eq_le; reflexivity. }
  rewrite size_chunk_conv.
  apply (block_write_int_cm_sound true live bm (cm_of_mem M b) (cm_of_mem M' b) ofs
           (size_chunk_nat chunk) (Int.unsigned i) Hwf Hg).
  intro q. rewrite (store_cm _ _ _ _ _ _ _ _ Hst), Pos.eqb_refl, Henc. cbn [andb].
  unfold inj_bytes. rewrite length_map, OffsetmapCompCertBridge.encode_int_le_length. reflexivity.
Qed.

(** Upstream [Mem.store Mint64] of a pointer (8 pointer fragments). *)
Theorem compcert_store_ptr_sound : forall live bm M M' b ofs bp o,
  wf_block_mem bm -> live (Z.pos bp) = true ->
  gamma_block live bm (cm_of_mem M b) ->
  Mem.store Mint64 M (Z.to_pos b) ofs (Vptr bp o) = Some M' ->
  wf_block_mem (block_fill_cells ofs 8 (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) bm) /\
  gamma_block live (block_fill_cells ofs 8 (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) bm)
    (cm_of_mem M' b).
Proof.
  intros live bm M M' b ofs bp o Hwf Hlive Hg Hst.
  split; [apply block_fill_cells_wf; [exact Hwf | apply cell_ptr_wf] |].
  intros q Hq. unfold block_fill_cells in Hq.
  rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)) in Hq.
  rewrite block_fill_cells_read by (try exact Hwf; try apply cell_ptr_wf; lia).
  rewrite (store_cm _ _ _ _ _ _ _ _ Hst), Pos.eqb_refl. cbn [andb].
  change (encode_val Mint64 (Vptr bp o)) with (inj_value Q64 (Vptr bp o)).
  change (Z.of_nat (length (inj_value Q64 (Vptr bp o)))) with 8.
  destruct (Z.leb_spec ofs q); destruct (Z.ltb_spec q (ofs + 8)); cbn [andb];
    try (apply Hg; exact Hq).
  destruct (inj_value_Q64_nth (Vptr bp o) (Z.to_nat (q - ofs)) ltac:(lia)) as [m Hm].
  rewrite Hm. cbn [conc_of_memval]. apply gamma_cell_ptr; [lia | exact Hlive].
Qed.

(** Section 4: Global initialization ([Genv.init_mem]) *)

(** Translation of an upstream [AST.init_data] into a [c_init] element. *)
Definition cinit_of_init_data {F V : Type} (ge : Genv.t F V) (i : init_data) : c_init :=
  match i with
  | Init_int8 n => CIInt 1 (Int.unsigned n)
  | Init_int16 n => CIInt 2 (Int.unsigned n)
  | Init_int32 n => CIInt 4 (Int.unsigned n)
  | Init_int64 n => CIInt 8 (Int64.unsigned n)
  | Init_float32 f => CIInt 4 (Int.unsigned (Floats.Float32.to_bits f))
  | Init_float64 f => CIInt 8 (Int64.unsigned (Floats.Float.to_bits f))
  | Init_space n => CIOpaque cell_zero (Z.max n 0)
  | Init_addrof id ofs =>
      match Genv.find_symbol ge id with
      | Some b => CIPtr (Z.pos b) (Ptrofs.unsigned ofs) 8
      | None => CIOpaque cell_uninit 8
      end
  end.

Fixpoint cinit_list_of_idl {F V : Type} (ge : Genv.t F V) (p : Z) (il : list init_data) : c_init_list :=
  match il with
  | [] => CINil
  | i :: il' => CICons p (cinit_of_init_data ge i) (cinit_list_of_idl ge (p + init_data_size i) il')
  end.

(** The [glob_decl] of an upstream global variable: a byte array of
    [init_data_list_size] bytes initialized by the translated [gvar_init]. *)
Definition glob_decl_of_globvar {F V : Type} (ge : Genv.t F V) (b : block) (gv : globvar V) : glob_decl :=
  mk_glob_decl (Z.pos b) (init_data_list_size (gvar_init gv))
    (CTArray (CTScalar 1 false) (init_data_list_size (gvar_init gv)))
    (gvar_readonly gv) (gvar_volatile gv) false false
    (Some (CICompound (cinit_list_of_idl ge 0 (gvar_init gv)))) true.

Definition symbols_live {F V : Type} (ge : Genv.t F V) (live : base_id -> bool) : Prop :=
  forall id b, Genv.find_symbol ge id = Some b -> live (Z.pos b) = true.

Lemma bytes_of_init_data_length : forall {F V : Type} (ge : Genv.t F V) i,
  length (Genv.bytes_of_init_data ge i) = Z.to_nat (init_data_size i).
Proof.
  intros F V ge [n | n | n | n | f | f | n | id ofs];
    cbn [Genv.bytes_of_init_data init_data_size]; try reflexivity.
  - rewrite repeat_length. lia.
  - destruct (Genv.find_symbol ge id); reflexivity.
Qed.

Lemma fill_elem_spec : forall c sz p bm,
  wf_block_mem bm -> cell_wf c -> 0 <= sz ->
  wf_block_mem (block_fill_cells p sz c bm) /\
  bm_size (block_fill_cells p sz c bm) = bm_size bm /\
  (forall q, 0 <= q < bm_size bm ->
     block_raw_byte (block_fill_cells p sz c bm) q =
     if Z.leb p q && Z.ltb q (p + sz) then c else block_raw_byte bm q).
Proof.
  intros c sz p bm Hwf Hc Hsz. split; [apply block_fill_cells_wf; assumption |].
  split; [unfold block_fill_cells; exact (proj1 (block_fill_cells_nat_meta _ _ _ _)) |].
  intros q Hq. apply block_fill_cells_read; assumption.
Qed.

Lemma int_elem_spec : forall cfg live k x p bm,
  ic_le cfg = true -> wf_block_mem bm -> 0 <= p -> p + Z.of_nat k <= bm_size bm ->
  wf_block_mem (apply_c_init cfg p (CIInt (Z.of_nat k) x) bm) /\
  bm_size (apply_c_init cfg p (CIInt (Z.of_nat k) x) bm) = bm_size bm /\
  (forall q, p <= q < p + Z.of_nat k ->
     gamma_cell live (block_raw_byte (apply_c_init cfg p (CIInt (Z.of_nat k) x) bm) q)
       (conc_of_memval (nth (Z.to_nat (q - p)) (inj_bytes (encode_int k x)) Undef))) /\
  (forall q, 0 <= q < bm_size bm -> ~ (p <= q < p + Z.of_nat k) ->
     block_raw_byte (apply_c_init cfg p (CIInt (Z.of_nat k) x) bm) q = block_raw_byte bm q).
Proof.
  intros cfg live k x p bm Hle Hwf Hp Hfit. cbn [apply_c_init]. rewrite Hle.
  assert (Hlen : Z.of_nat (length (encode_int_bytes true (Z.of_nat k) x)) = Z.of_nat k)
    by (rewrite encode_int_bytes_len; lia).
  split; [apply block_write_bytes_list_wf; exact Hwf |].
  split; [exact (proj1 (block_write_bytes_list_meta _ _ _)) |].
  split.
  - intros q Hq. rewrite block_write_bytes_list_read by (try exact Hwf; lia).
    rewrite Hlen.
    destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + Z.of_nat k)); try lia. cbn [andb].
    rewrite encode_int_eq_le.
    rewrite OffsetmapCompCertBridge.nth_inj_bytes
      by (rewrite OffsetmapCompCertBridge.encode_int_le_length; lia).
    cbn [conc_of_memval].
    rewrite <- (compcert_encode_int_bytes_agree true k x (Z.to_nat (q - p))) by lia.
    apply gamma_cell_byte.
    pose proof (Byte.unsigned_range (nth (Z.to_nat (q - p))
                  (OffsetmapCompCertBridge.encode_int_le true k x) Byte.zero)) as R.
    change Byte.modulus with 256 in R. lia.
  - intros q Hq Hout. rewrite block_write_bytes_list_read by assumption.
    rewrite Hlen.
    destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + Z.of_nat k)); cbn [andb];
      try reflexivity.
    exfalso. apply Hout. lia.
Qed.

Lemma init_elem_spec : forall {F V : Type} (ge : Genv.t F V) cfg live i p bm,
  ic_le cfg = true -> symbols_live ge live ->
  wf_block_mem bm -> 0 <= p -> p + init_data_size i <= bm_size bm ->
  wf_block_mem (apply_c_init cfg p (cinit_of_init_data ge i) bm) /\
  bm_size (apply_c_init cfg p (cinit_of_init_data ge i) bm) = bm_size bm /\
  (forall q, p <= q < p + init_data_size i ->
     gamma_cell live (block_raw_byte (apply_c_init cfg p (cinit_of_init_data ge i) bm) q)
       (conc_of_memval (nth (Z.to_nat (q - p)) (Genv.bytes_of_init_data ge i) Undef))) /\
  (forall q, 0 <= q < bm_size bm -> ~ (p <= q < p + init_data_size i) ->
     block_raw_byte (apply_c_init cfg p (cinit_of_init_data ge i) bm) q = block_raw_byte bm q).
Proof.
  intros F V ge cfg live i p bm Hle Hsym Hwf Hp Hfit.
  destruct i as [n | n | n | n | f | f | n | id ofs].
  - exact (int_elem_spec cfg live 1 (Int.unsigned n) p bm Hle Hwf Hp Hfit).
  - exact (int_elem_spec cfg live 2 (Int.unsigned n) p bm Hle Hwf Hp Hfit).
  - exact (int_elem_spec cfg live 4 (Int.unsigned n) p bm Hle Hwf Hp Hfit).
  - exact (int_elem_spec cfg live 8 (Int64.unsigned n) p bm Hle Hwf Hp Hfit).
  - exact (int_elem_spec cfg live 4 (Int.unsigned (Floats.Float32.to_bits f)) p bm Hle Hwf Hp Hfit).
  - exact (int_elem_spec cfg live 8 (Int64.unsigned (Floats.Float.to_bits f)) p bm Hle Hwf Hp Hfit).
  - cbn [cinit_of_init_data apply_c_init init_data_size Genv.bytes_of_init_data] in *.
    destruct (fill_elem_spec cell_zero (Z.max n 0) p bm Hwf cell_zero_wf ltac:(lia)) as (W & S & R).
    split; [exact W |]. split; [exact S |]. split.
    + intros q Hq. rewrite R by lia.
      destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + Z.max n 0)); try lia. cbn [andb].
      rewrite repeat_nth_lt by lia. cbn [conc_of_memval]. rewrite Byte.unsigned_zero.
      apply gamma_cell_zero.
    + intros q Hq Hout. rewrite R by exact Hq.
      destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + Z.max n 0)); cbn [andb];
        try reflexivity.
      exfalso. apply Hout. lia.
  - cbn [cinit_of_init_data init_data_size Genv.bytes_of_init_data] in *.
    change (if Archi.ptr64 then 8 else 4) with 8 in *.
    destruct (Genv.find_symbol ge id) as [b |] eqn:Hs.
    + cbn [apply_c_init].
      destruct (fill_elem_spec (cell_ptr (Z.pos b) (Ptrofs.unsigned ofs)) 8 p bm Hwf
                  (cell_ptr_wf _ _) ltac:(lia)) as (W & S & R).
      split; [exact W |]. split; [exact S |]. split.
      * intros q Hq. rewrite R by lia.
        destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + 8)); try lia. cbn [andb].
        change (if Archi.ptr64 then Q64 else Q32) with Q64.
        destruct (inj_value_Q64_nth (Vptr b ofs) (Z.to_nat (q - p)) ltac:(lia)) as [m Hm].
        rewrite Hm. cbn [conc_of_memval]. apply gamma_cell_ptr; [lia | exact (Hsym id b Hs)].
      * intros q Hq Hout. rewrite R by exact Hq.
        destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + 8)); cbn [andb]; try reflexivity.
        exfalso. apply Hout. lia.
    + cbn [apply_c_init].
      destruct (fill_elem_spec cell_uninit 8 p bm Hwf cell_uninit_wf ltac:(lia)) as (W & S & R).
      split; [exact W |]. split; [exact S |]. split.
      * intros q Hq. rewrite R by lia.
        destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + 8)); try lia. cbn [andb].
        change (if Archi.ptr64 then 8%nat else 4%nat) with 8%nat.
        rewrite repeat_nth_lt by lia. cbn [conc_of_memval]. apply gamma_cell_uninit.
      * intros q Hq Hout. rewrite R by exact Hq.
        destruct (Z.leb_spec p q); destruct (Z.ltb_spec q (p + 8)); cbn [andb]; try reflexivity.
        exfalso. apply Hout. lia.
Qed.

(** Every byte written by upstream [Genv.store_init_data_list] (whose bytes
    are [Genv.bytes_of_init_data_list]) is covered by the abstract compound
    initializer [cinit_list_of_idl]: integers, floats, zero spaces, and
    symbol addresses (pointer fragments). *)
Theorem compcert_store_init_data_list_sound : forall {F V : Type} (ge : Genv.t F V) cfg live il p bm,
  ic_le cfg = true -> symbols_live ge live ->
  wf_block_mem bm -> 0 <= p -> p + init_data_list_size il <= bm_size bm ->
  wf_block_mem (apply_c_init_list cfg 0 (cinit_list_of_idl ge p il) bm) /\
  bm_size (apply_c_init_list cfg 0 (cinit_list_of_idl ge p il) bm) = bm_size bm /\
  (forall q, p <= q < p + init_data_list_size il ->
     gamma_cell live (block_raw_byte (apply_c_init_list cfg 0 (cinit_list_of_idl ge p il) bm) q)
       (conc_of_memval (nth (Z.to_nat (q - p)) (Genv.bytes_of_init_data_list ge il) Undef))) /\
  (forall q, 0 <= q < bm_size bm -> ~ (p <= q < p + init_data_list_size il) ->
     block_raw_byte (apply_c_init_list cfg 0 (cinit_list_of_idl ge p il) bm) q = block_raw_byte bm q).
Proof.
  intros F V ge cfg live il. induction il as [| i il IH]; intros p bm Hle Hsym Hwf Hp Hfit.
  - cbn [cinit_list_of_idl apply_c_init_list init_data_list_size].
    split; [exact Hwf |]. split; [reflexivity |].
    split; [intros q Hq; lia | intros; reflexivity].
  - change (apply_c_init_list cfg 0 (cinit_list_of_idl ge p (i :: il)) bm) with
      (apply_c_init_list cfg 0 (cinit_list_of_idl ge (p + init_data_size i) il)
         (apply_c_init cfg p (cinit_of_init_data ge i) bm)).
    cbn [init_data_list_size Genv.bytes_of_init_data_list] in *.
    pose proof (init_data_size_pos i) as Hi. pose proof (init_data_list_size_pos il) as Hil.
    destruct (init_elem_spec ge cfg live i p bm Hle Hsym Hwf Hp ltac:(lia)) as (W1 & S1 & In1 & Out1).
    destruct (IH (p + init_data_size i) (apply_c_init cfg p (cinit_of_init_data ge i) bm)
                Hle Hsym W1 ltac:(lia) ltac:(lia)) as (W2 & S2 & In2 & Out2).
    pose proof (bytes_of_init_data_length ge i) as Hlen.
    split; [exact W2 |]. split; [rewrite S2; exact S1 |]. split.
    + intros q Hq. destruct (Z.ltb_spec q (p + init_data_size i)) as [Hlt | Hge].
      * rewrite Out2; [| lia | intro Hc; lia].
        rewrite app_nth1 by lia. apply In1. lia.
      * rewrite app_nth2 by lia.
        replace (Z.to_nat (q - p) - length (Genv.bytes_of_init_data ge i))%nat
          with (Z.to_nat (q - (p + init_data_size i))) by lia.
        apply In2. lia.
    + intros q Hq Hout. rewrite Out2; [| lia | intro Hc; apply Hout; lia].
      apply Out1; [exact Hq | intro Hc; apply Hout; lia].
Qed.

Lemma symbols_live_of_init_mem : forall {F V : Type} (p : AST.program F V) m,
  Genv.init_mem p = Some m -> symbols_live (Genv.globalenv p) (live_of_mem m).
Proof.
  intros F V p m H id b Hs.
  assert (R : Plt b (Genv.genv_next (Genv.globalenv p))) by (eapply Genv.genv_symb_range; exact Hs).
  rewrite (Genv.init_mem_genv_next p H) in R.
  unfold live_of_mem. cbn [Z.to_pos].
  apply andb_true_intro. split; [reflexivity | apply Pos.ltb_lt; exact R].
Qed.

Lemma var_live_of_init_mem : forall {F V : Type} (p : AST.program F V) m b gv,
  Genv.init_mem p = Some m -> Genv.find_var_info (Genv.globalenv p) b = Some gv ->
  live_of_mem m (Z.pos b) = true.
Proof.
  intros F V p m b gv H Hv. apply Genv.find_var_info_iff in Hv.
  assert (R : Plt b (Genv.genv_next (Genv.globalenv p))) by (eapply Genv.genv_defs_range; exact Hv).
  rewrite (Genv.init_mem_genv_next p H) in R.
  unfold live_of_mem. cbn [Z.to_pos].
  apply andb_true_intro. split; [reflexivity | apply Pos.ltb_lt; exact R].
Qed.

(** HEADLINE (global initialization): for every non-volatile global variable
    of a program, the concrete contents produced by upstream [Genv.init_mem]
    (zero-fill, scalar, float, and pointer initializers, padding as
    [Init_space]) are covered byte-for-byte by [init_global_block]. *)
Theorem compcert_init_mem_global_sound : forall {F V : Type} (p : AST.program F V) cfg live m b gv,
  Genv.init_mem p = Some m ->
  Genv.find_var_info (Genv.globalenv p) b = Some gv ->
  gvar_volatile gv = false -> ic_le cfg = true ->
  symbols_live (Genv.globalenv p) live ->
  gamma_block live (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv))
    (cm_of_mem m (Z.pos b)).
Proof.
  intros F V p cfg live m b gv Hinit Hfv Hvol Hle Hsym.
  destruct (Genv.init_mem_characterization p b Hfv Hinit) as (_ & _ & _ & Hlb).
  specialize (Hlb Hvol).
  pose proof (init_data_list_size_pos (gvar_init gv)) as Hpos.
  unfold init_global_block, glob_decl_of_globvar.
  cbn [gd_size gd_type gd_volatile gd_readonly gd_init]. rewrite Hvol.
  cbn [orb c_type_is_volatile c_type_has_volatile c_type_is_const apply_c_init].
  match goal with
  | |- gamma_block _ (apply_c_init_list _ _ _ ?B) _ =>
      assert (Hbm0 : wf_block_mem B)
        by (unfold wf_block_mem; simpl; repeat split; try lia; try exact I; try constructor;
            apply padding_default_cell_wf);
      assert (Hsz0 : bm_size B = init_data_list_size (gvar_init gv)) by (simpl; lia);
      destruct (compcert_store_init_data_list_sound (Genv.globalenv p) cfg live (gvar_init gv) 0 B
                  Hle Hsym Hbm0 (Z.le_refl 0) ltac:(lia)) as (_ & Hs & Hin & _)
  end.
  intros q Hq. rewrite Hs, Hsz0 in Hq.
  specialize (Hin q ltac:(lia)). rewrite Z.sub_0_r in Hin.
  unfold cm_of_mem, cm_of_contents. cbn [Z.to_pos].
  rewrite (loadbytes_nth _ _ _ _ _ Hlb) by lia. exact Hin.
Qed.

(** The same headline, with the canonical liveness of the initial memory
    (every symbol of the program is a valid block): no hypothesis left. *)
Theorem compcert_init_mem_global_live_sound : forall {F V : Type} (p : AST.program F V) cfg m b gv,
  Genv.init_mem p = Some m ->
  Genv.find_var_info (Genv.globalenv p) b = Some gv ->
  gvar_volatile gv = false -> ic_le cfg = true ->
  live_of_mem m (Z.pos b) = true /\
  gamma_block (live_of_mem m) (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv))
    (cm_of_mem m (Z.pos b)).
Proof.
  intros F V p cfg m b gv Hinit Hfv Hvol Hle. split.
  - exact (var_live_of_init_mem p m b gv Hinit Hfv).
  - apply compcert_init_mem_global_sound; try assumption.
    apply symbols_live_of_init_mem. exact Hinit.
Qed.

(** Volatile globals: upstream [Genv.init_mem] grants no [Readable]
    permission (only [Nonempty]), so every read is a volatile event of
    arbitrary value, and the abstract read covers every byte value. *)
Theorem compcert_init_mem_volatile_global_sound :
  forall {F V : Type} (p : AST.program F V) cfg live m b gv q n,
  Genv.init_mem p = Some m ->
  Genv.find_var_info (Genv.globalenv p) b = Some gv ->
  gvar_volatile gv = true -> 0 <= n < 256 ->
  (forall ofs, ~ Mem.perm m b ofs Cur Readable) /\
  block_read_byte (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv)) q = cell_top_byte /\
  gamma_cell live (block_read_byte (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv)) q)
    (CBVal n).
Proof.
  intros F V p cfg live m b gv q n Hinit Hfv Hvol Hn.
  destruct (Genv.init_mem_characterization p b Hfv Hinit) as (_ & Hperm & _).
  split.
  - intros ofs Hp. destruct (Hperm ofs Cur Readable Hp) as [_ Ho].
    unfold Genv.perm_globvar in Ho. rewrite Hvol in Ho. inversion Ho.
  - apply volatile_global_read_sound; [left; exact Hvol | exact Hn].
Qed.

Lemma gamma_state_add : forall live st cm b bm n fr cl,
  ModelTypes.sorted_keys (st_blocks st) ->
  gamma_state live st cm ->
  (bm_live bm = true -> live b = true /\ gamma_block live bm (cm b)) ->
  gamma_state live (mk_init_state n (ModelTypes.am_add b bm (st_blocks st)) fr cl false) cm.
Proof.
  intros live st cm b bm n fr cl Hs [_ H] Hnew. split; [reflexivity |].
  intros k bm' Hf Hl. unfold state_find_block in Hf; cbn [st_blocks] in Hf.
  rewrite ModelTypes.am_find_add in Hf by exact Hs.
  destruct (Z.eqb_spec b k) as [<- | Hne].
  - inversion Hf; subst bm'. exact (Hnew Hl).
  - exact (H k bm' Hf Hl).
Qed.

(** One [init_global] step preserves the abstract concretization. *)
Theorem compcert_init_global_step_sound : forall cfg gd st live cm,
  ModelTypes.sorted_keys (st_blocks st) -> gamma_state live st cm ->
  live (gd_base gd) = true -> gamma_block live (init_global_block cfg gd) (cm (gd_base gd)) ->
  gamma_state live (init_global cfg gd st) cm /\
  ModelTypes.sorted_keys (st_blocks (init_global cfg gd st)).
Proof.
  intros cfg gd st live cm Hs Hg Hl Hb.
  assert (Hbot : st_bottom st = false) by exact (proj1 Hg).
  unfold init_global. rewrite Hbot.
  destruct (Z.ltb 0 (gd_base gd)); [| split; assumption].
  split.
  - apply gamma_state_add; [exact Hs | exact Hg | intros _; split; assumption].
  - cbn [st_blocks]. apply ModelTypes.am_add_sorted. exact Hs.
Qed.

(** HEADLINE (whole program): the abstract initial state of every list of
    non-volatile global variables covers the upstream initial memory. *)
Theorem compcert_init_mem_program_sound : forall {F V : Type} (p : AST.program F V) cfg m bgvs,
  Genv.init_mem p = Some m -> ic_le cfg = true ->
  Forall (fun bg => Genv.find_var_info (Genv.globalenv p) (fst bg) = Some (snd bg) /\
                    gvar_volatile (snd bg) = false) bgvs ->
  gamma_mem (live_of_mem m)
    (init_program cfg (map (fun bg => glob_decl_of_globvar (Genv.globalenv p) (fst bg) (snd bg)) bgvs)) m.
Proof.
  intros F V p cfg m bgvs Hinit Hle Hall. split; [apply match_live_of_mem |].
  unfold init_program.
  assert (Gen : forall l st,
    Forall (fun bg => Genv.find_var_info (Genv.globalenv p) (fst bg) = Some (snd bg) /\
                      gvar_volatile (snd bg) = false) l ->
    ModelTypes.sorted_keys (st_blocks st) ->
    gamma_state (live_of_mem m) st (cm_of_mem m) ->
    gamma_state (live_of_mem m)
      (init_globals cfg (map (fun bg => glob_decl_of_globvar (Genv.globalenv p) (fst bg) (snd bg)) l) st)
      (cm_of_mem m)).
  { induction l as [| [b gv] l IH]; intros st Hl Hs Hg; cbn [map init_globals]; [exact Hg |].
    apply Forall_cons_iff in Hl. destruct Hl as [[Hfv Hvol] Hl]. cbn [fst snd] in Hfv, Hvol.
    destruct (compcert_init_global_step_sound cfg (glob_decl_of_globvar (Genv.globalenv p) b gv)
                st (live_of_mem m) (cm_of_mem m) Hs Hg
                (var_live_of_init_mem p m b gv Hinit Hfv)
                (compcert_init_mem_global_sound p cfg (live_of_mem m) m b gv Hinit Hfv Hvol Hle
                   (symbols_live_of_init_mem p m Hinit))) as [Hg' Hs'].
    apply IH; assumption. }
  apply Gen; [exact Hall | exact (proj1 (proj2 empty_init_state_wf)) |].
  split; [reflexivity |]. intros b bm Hf. discriminate Hf.
Qed.

(** Section 5: [-lib-entry] entry state *)

Lemma lib_entry_scalar_eq : forall fuel cfg sz sg bo bm st,
  lib_entry_init_type fuel cfg (CTScalar sz sg) bo bm st = (block_fill_cells bo sz cell_top_byte bm, st).
Proof. intros [| fuel] cfg sz sg bo bm st; reflexivity. Qed.

Lemma lib_entry_ptr_O_eq : forall cfg t tc bo bm st,
  lib_entry_init_type O cfg (CTPtr t tc) bo bm st =
  (block_fill_cells bo (Z.max 0 (ic_ptr_size cfg))
     (if ic_valid_pointers cfg then cell_zero else cell_garbled CvalTypes.BSTop) bm, st).
Proof. intros; reflexivity. Qed.

Lemma gamma_cell_garbled_top_byte : forall live n,
  0 <= n < 256 -> gamma_cell live (cell_garbled CvalTypes.BSTop) (CBVal n).
Proof. intros live n Hn. split; [exact Hn | exact I]. Qed.

Lemma gamma_cell_garbled_top_ptr : forall live b ofs,
  0 < b -> live b = true -> gamma_cell live (cell_garbled CvalTypes.BSTop) (CBPtrFrag b ofs).
Proof. intros live b ofs Hb Hl. unfold gamma_cell. rewrite Hl. split; exact Hb. Qed.

Lemma encode_val_int_inj_bytes : forall chunk i,
  (chunk = Mint8signed \/ chunk = Mint8unsigned \/ chunk = Mint16signed \/
   chunk = Mint16unsigned \/ chunk = Mint32) ->
  exists bl, encode_val chunk (Vint i) = inj_bytes bl.
Proof. intros chunk i H. destruct H as [-> | [-> | [-> | [-> | ->]]]]; eexists; reflexivity. Qed.

Lemma encode_val_long_inj_bytes : forall i, exists bl, encode_val Mint64 (Vlong i) = inj_bytes bl.
Proof. intros i. eexists. reflexivity. Qed.

(** A [-lib-entry] scalar object (global or formal): any concrete block
    whose scalar bytes are initialized ([Byte]) is covered. *)
Theorem compcert_lib_entry_scalar_bytes_sound : forall fuel cfg sz sg bm st live c,
  wf_block_mem bm -> 0 <= sz <= bm_size bm ->
  (forall q, 0 <= q < sz -> exists x, ZMap.get q c = Byte x) ->
  (forall q, sz <= q < bm_size bm ->
     gamma_cell live (block_raw_byte bm q) (conc_of_memval (ZMap.get q c))) ->
  gamma_block live (fst (lib_entry_init_type fuel cfg (CTScalar sz sg) 0 bm st))
    (fun q => conc_of_memval (ZMap.get q c)).
Proof.
  intros fuel cfg sz sg bm st live c Hwf Hsz Hbytes Hrest.
  rewrite lib_entry_scalar_eq. cbn [fst].
  destruct (fill_elem_spec cell_top_byte sz 0 bm Hwf cell_top_byte_wf ltac:(lia)) as (_ & S & R).
  intros q Hq. cbv beta. rewrite S in Hq. rewrite R by exact Hq.
  destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (0 + sz)); cbn [andb].
  - destruct (Hbytes q ltac:(lia)) as [x Hx]. rewrite Hx. cbn [conc_of_memval].
    apply gamma_cell_top_byte.
    pose proof (Byte.unsigned_range x) as Rx. change Byte.modulus with 256 in Rx. lia.
  - apply Hrest. lia.
  - lia.
  - lia.
Qed.

(** A [-lib-entry] scalar formal parameter, concretely allocated and bound
    by upstream [Mem.alloc] + [Mem.store] (as in [Clight.bind_parameters]),
    is covered by the abstract formal block of [lib_entry_init_formal]. *)
Theorem compcert_lib_entry_formal_store_sound : forall cfg fd st live M M1 M2 blk chunk v sg,
  wf_init_state st -> st_bottom st = false ->
  fd_base fd = Z.pos blk -> fd_type fd = CTScalar (size_chunk chunk) sg ->
  fd_size fd = size_chunk chunk ->
  (exists bl, encode_val chunk v = inj_bytes bl) ->
  Mem.alloc M 0 (size_chunk chunk) = (M1, blk) ->
  Mem.store chunk M1 blk 0 v = Some M2 ->
  exists bm, state_find_block (fd_base fd) (lib_entry_init_formal cfg fd st) = Some bm /\
    bm_live bm = true /\ gamma_block live bm (cm_of_mem M2 (fd_base fd)).
Proof.
  intros cfg fd st live M M1 M2 blk chunk v sg Hwf Hbot Hbase Hty Hsize [bl Hbl] Hal Hst.
  destruct Hwf as (_ & Hs & _).
  pose proof (size_chunk_pos chunk) as Hcp.
  unfold lib_entry_init_formal. rewrite Hbot, Hbase. cbv zeta.
  replace (0 <? Z.pos blk) with true by reflexivity.
  rewrite Hty, lib_entry_scalar_eq, Hsize. cbv beta iota.
  eexists. split.
  { unfold state_find_block. cbn [st_blocks]. rewrite ModelTypes.am_find_add by exact Hs.
    rewrite Z.eqb_refl. reflexivity. }
  split; [unfold block_fill_cells; rewrite (proj1 (proj2 (block_fill_cells_nat_meta _ _ _ _))); reflexivity |].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (size_chunk chunk))
                   (lib_entry_padding_cell (ic_padding_mode cfg)) []
                   false (c_type_is_volatile (CTScalar (size_chunk chunk) sg)) BKFormal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply lib_entry_padding_cell_wf. }
  destruct (fill_elem_spec cell_top_byte (size_chunk chunk) 0 _ Hbm0 cell_top_byte_wf ltac:(lia))
    as (_ & S & R).
  assert (Hlen : length (inj_bytes bl) = size_chunk_nat chunk)
    by (rewrite <- Hbl; apply encode_val_length).
  intros q Hq. rewrite S in Hq. cbn [bm_size] in Hq. rewrite Z.max_r in Hq by lia.
  rewrite R by (cbn [bm_size]; lia).
  destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (0 + size_chunk chunk)); try lia. cbn [andb].
  rewrite (store_cm _ _ _ _ _ _ _ _ Hst), Hbl. cbn [Z.to_pos]. rewrite Pos.eqb_refl, Hlen.
  rewrite <- size_chunk_conv.
  destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (0 + size_chunk chunk)); try lia. cbn [andb].
  rewrite OffsetmapCompCertBridge.nth_inj_bytes
    by (unfold inj_bytes in Hlen; rewrite length_map in Hlen; rewrite Hlen, size_chunk_conv in *; lia).
  cbn [conc_of_memval]. apply gamma_cell_top_byte.
  pose proof (Byte.unsigned_range (nth (Z.to_nat (q - 0)) bl Byte.zero)) as Rx.
  change Byte.modulus with 256 in Rx. lia.
Qed.

(** [-lib-entry] pointers at the depth limit ([-eva-context-depth] reached,
    [-eva-context-valid-pointers] off): every initialized byte and every
    fragment of a pointer to a live block is covered by the garbled mix. *)
Theorem compcert_lib_entry_ptr_depth_limit_sound : forall cfg t tc bm st live c,
  ic_valid_pointers cfg = false -> wf_block_mem bm -> 0 <= ic_ptr_size cfg <= bm_size bm ->
  (forall q, 0 <= q < ic_ptr_size cfg ->
     (exists x, ZMap.get q c = Byte x) \/
     (exists blk o qt k, ZMap.get q c = Fragment (Vptr blk o) qt k /\ live (Z.pos blk) = true)) ->
  (forall q, ic_ptr_size cfg <= q < bm_size bm ->
     gamma_cell live (block_raw_byte bm q) (conc_of_memval (ZMap.get q c))) ->
  gamma_block live (fst (lib_entry_init_type O cfg (CTPtr t tc) 0 bm st))
    (fun q => conc_of_memval (ZMap.get q c)).
Proof.
  intros cfg t tc bm st live c Hvp Hwf Hsz Hcell Hrest.
  rewrite lib_entry_ptr_O_eq, Hvp. cbn [fst]. rewrite Z.max_r by lia.
  destruct (fill_elem_spec (cell_garbled CvalTypes.BSTop) (ic_ptr_size cfg) 0 bm Hwf
              (cell_garbled_wf CvalTypes.BSTop I) ltac:(lia)) as (_ & S & R).
  intros q Hq. cbv beta. rewrite S in Hq. rewrite R by exact Hq.
  destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (0 + ic_ptr_size cfg)); cbn [andb].
  - destruct (Hcell q ltac:(lia)) as [[x Hx] | (blk & o & qt & k & Hx & Hl)]; rewrite Hx;
      cbn [conc_of_memval].
    + apply gamma_cell_garbled_top_byte.
      pose proof (Byte.unsigned_range x) as Rx. change Byte.modulus with 256 in Rx. lia.
    + apply gamma_cell_garbled_top_ptr; [lia | exact Hl].
  - apply Hrest. lia.
  - lia.
  - lia.
Qed.

(** [-lib-entry] fully [const] globals keep their initializer: the abstract
    block registered by [lib_entry_init_global] is [init_global_block], which
    covers the upstream [Genv.init_mem] contents. *)
Theorem compcert_lib_entry_const_global_sound : forall {F V : Type} (p : AST.program F V) cfg m b gv st,
  Genv.init_mem p = Some m ->
  Genv.find_var_info (Genv.globalenv p) b = Some gv ->
  gvar_volatile gv = false -> gvar_readonly gv = true -> ic_le cfg = true ->
  st_bottom st = false -> ModelTypes.sorted_keys (st_blocks st) ->
  state_find_block (Z.pos b) (lib_entry_init_global cfg (glob_decl_of_globvar (Genv.globalenv p) b gv) st)
    = Some (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv)) /\
  gamma_block (live_of_mem m) (init_global_block cfg (glob_decl_of_globvar (Genv.globalenv p) b gv))
    (cm_of_mem m (Z.pos b)).
Proof.
  intros F V p cfg m b gv st Hinit Hfv Hvol Hro Hle Hbot Hs. split.
  - assert (Hfc : is_fully_const (glob_decl_of_globvar (Genv.globalenv p) b gv) = true).
    { unfold is_fully_const, glob_decl_of_globvar.
      cbn [gd_readonly gd_fc_mutable gd_extern gd_volatile gd_type]. rewrite Hro, Hvol. reflexivity. }
    unfold lib_entry_init_global. rewrite Hbot, Hfc.
    change (gd_base (glob_decl_of_globvar (Genv.globalenv p) b gv)) with (Z.pos b).
    replace (0 <? Z.pos b) with true by reflexivity.
    unfold init_global. rewrite Hbot.
    change (gd_base (glob_decl_of_globvar (Genv.globalenv p) b gv)) with (Z.pos b).
    replace (0 <? Z.pos b) with true by reflexivity.
    unfold state_find_block. cbn [st_blocks]. rewrite ModelTypes.am_find_add by exact Hs.
    rewrite Z.eqb_refl. reflexivity.
  - apply compcert_init_mem_global_sound; try assumption.
    apply symbols_live_of_init_mem. exact Hinit.
Qed.

(** Section 6: Local scopes: [Mem.alloc] on [enter_scope] *)

Inductive alloc_seq : Mem.mem -> list Z -> Mem.mem -> list block -> Prop :=
| alloc_seq_nil : forall M, alloc_seq M [] M []
| alloc_seq_cons : forall M sz szs M1 blk M2 blks,
    Mem.alloc M 0 sz = (M1, blk) -> alloc_seq M1 szs M2 blks ->
    alloc_seq M (sz :: szs) M2 (blk :: blks).

(** Upstream [Clight.alloc_variables] is a sequence of [Mem.alloc]. *)
Theorem clight_alloc_variables_alloc_seq : forall ge e M vars e' M',
  Clight.alloc_variables ge e M vars e' M' ->
  exists blks, alloc_seq M (map (fun v => Ctypes.sizeof (Clight.genv_cenv ge) (snd v)) vars) M' blks.
Proof.
  intros ge e M vars e' M' H.
  induction H as [e M | e M id ty vars M1 b1 M2 e2 Ha Hv IH].
  - exists []. constructor.
  - destruct IH as [blks Hb]. exists (b1 :: blks). cbn [map snd]. econstructor; eassumption.
Qed.

Lemma alloc_one_sound : forall cfg fid sz szs M M1 blk st live,
  ic_initialized_locals cfg = false ->
  Mem.alloc M 0 sz = (M1, blk) ->
  st_bottom st = false -> ModelTypes.sorted_keys (st_blocks st) ->
  st_next_base st = Z.pos (Mem.nextblock M) ->
  match_live live M -> ptrs_valid live M -> gamma_state live st (cm_of_mem M) ->
  exists st1,
    alloc_locals_list cfg fid (sz :: szs) st =
      ((Z.pos blk, Z.max 0 sz) :: fst (alloc_locals_list cfg fid szs st1),
       snd (alloc_locals_list cfg fid szs st1)) /\
    st_bottom st1 = false /\ ModelTypes.sorted_keys (st_blocks st1) /\
    st_next_base st1 = Z.pos (Mem.nextblock M1) /\
    match_live (fun x => (x =? Z.pos blk) || live x) M1 /\
    ptrs_valid (fun x => (x =? Z.pos blk) || live x) M1 /\
    gamma_state (fun x => (x =? Z.pos blk) || live x) st1 (cm_of_mem M1).
Proof.
  intros cfg fid sz szs M M1 blk st live Hinit Hal Hbot Hs Hnext Hml Hpv Hg.
  assert (Hblk : blk = Mem.nextblock M) by exact (Mem.alloc_result _ _ _ _ _ Hal).
  assert (Hb : st_next_base st = Z.pos blk) by (rewrite Hnext, Hblk; reflexivity).
  assert (Hfresh : ~ Mem.valid_block M blk) by exact (Mem.fresh_block_alloc _ _ _ _ _ Hal).
  assert (Hne_live : forall x, live x = true -> Z.to_pos x <> blk).
  { intros x Hx E. destruct (Hml x Hx) as [_ Hv]. rewrite E in Hv. exact (Hfresh Hv). }
  exists (mk_init_state (Z.pos blk + 1)
            (ModelTypes.am_add (Z.pos blk)
               (mk_block_mem (Z.max 0 sz) (if ic_initialized_locals cfg then cell_top_byte else cell_uninit)
                  [] false false (BKLocal fid) true) (st_blocks st))
            (st_frames st) (st_clob st) (st_bottom st)).
  split.
  { cbn [alloc_locals_list]. rewrite Hb.
    match goal with
    | |- context [alloc_locals_list cfg fid szs ?S] => destruct (alloc_locals_list cfg fid szs S)
    end.
    reflexivity. }
  split; [exact Hbot |].
  split; [cbn [st_blocks]; apply ModelTypes.am_add_sorted; exact Hs |].
  split.
  { cbn [st_next_base]. rewrite (Mem.nextblock_alloc _ _ _ _ _ Hal), <- Hblk.
    rewrite Pos2Z.inj_succ. lia. }
  split; [| split].
  - intros x Hx. apply orb_prop in Hx. destruct Hx as [Hx | Hx].
    + apply Z.eqb_eq in Hx. subst x. split; [lia | exact (Mem.valid_new_block _ _ _ _ _ Hal)].
    + destruct (Hml x Hx) as [Hpos Hv].
      split; [exact Hpos | exact (Mem.valid_block_alloc _ _ _ _ _ Hal _ Hv)].
  - intros x q blk' o qt n Hx Hfr.
    rewrite (alloc_contents _ _ _ _ _ Hal) in Hfr.
    destruct (Pos.eq_dec (Z.to_pos x) blk) as [E | E].
    + rewrite E, PMap.gss, ZMap.gi in Hfr. discriminate.
    + rewrite PMap.gso in Hfr by exact E.
      apply orb_prop in Hx. destruct Hx as [Hx | Hx].
      * apply Z.eqb_eq in Hx. subst x. exfalso. apply E. reflexivity.
      * exact (Mem.valid_block_alloc _ _ _ _ _ Hal _ (Hpv x q blk' o qt n Hx Hfr)).
  - destruct Hg as [_ Hg]. split; [exact Hbot |].
    intros k bm Hf Hl. unfold state_find_block in Hf. cbn [st_blocks] in Hf.
    rewrite ModelTypes.am_find_add in Hf by exact Hs.
    destruct (Z.eqb_spec (Z.pos blk) k) as [<- | Hk].
    + inversion Hf; subst bm. split; [cbv beta; rewrite Z.eqb_refl; reflexivity |].
      intros q Hq. rewrite Hinit. unfold block_raw_byte. cbn [bm_bytes bm_default ModelTypes.am_find].
      rewrite (alloc_cm _ _ _ _ _ _ _ Hal). cbn [Z.to_pos]. rewrite Pos.eqb_refl.
      exact (gamma_cell_uninit _).
    + destruct (Hg k bm Hf Hl) as [Hlk Hgk].
      split; [cbv beta; rewrite Hlk, orb_true_r; reflexivity |].
      intros q Hq. rewrite (alloc_cm _ _ _ _ _ _ _ Hal).
      assert (E : Pos.eqb (Z.to_pos k) blk = false)
        by (apply Pos.eqb_neq; apply Hne_live; exact Hlk).
      rewrite E. change (if false then CBUndef else cm_of_mem M k q) with (cm_of_mem M k q).
      apply (gamma_cell_live_agree live); [| exact (Hgk q Hq)].
      intros b' o' Hcb. unfold cm_of_mem, cm_of_contents in Hcb.
      destruct (ZMap.get q (PMap.get (Z.to_pos k) (Mem.mem_contents M))) as [| x' | v qt n] eqn:Ec;
        cbn [conc_of_memval] in Hcb; try discriminate.
      destruct v as [| | | | | vb vo]; try discriminate.
      injection Hcb as <- _.
      pose proof (Hpv k q vb vo qt n Hlk Ec) as Hv.
      assert (Hne : vb <> blk) by (intro Heq; subst vb; exact (Hfresh Hv)).
      cbv beta. destruct (Z.eqb_spec (Z.pos vb) (Z.pos blk)) as [E' | _]; [| reflexivity].
      injection E' as E'. contradiction.
Qed.

Lemma live_add_cons : forall b s bs live x,
  live_add ((b, s) :: bs) live x = live_add bs (fun y => (y =? b) || live y) x.
Proof.
  intros b s bs live x. unfold live_add, in_list_b. cbn [map fst existsb].
  destruct (x =? b), (existsb (Z.eqb x) (map fst bs)), (live x); reflexivity.
Qed.

(** Allocation of a list of locals ([Mem.alloc] sequence) is soundly
    abstracted by [alloc_locals_list]: fresh bases are the fresh CompCert
    blocks, fresh bytes are uninitialized, and the concretization of every
    previously live block is preserved. *)
Theorem compcert_alloc_locals_sound : forall cfg fid szs M M' blks,
  ic_initialized_locals cfg = false -> alloc_seq M szs M' blks ->
  forall st live,
  st_bottom st = false -> ModelTypes.sorted_keys (st_blocks st) ->
  st_next_base st = Z.pos (Mem.nextblock M) ->
  match_live live M -> ptrs_valid live M -> gamma_state live st (cm_of_mem M) ->
  map fst (fst (alloc_locals_list cfg fid szs st)) = map Z.pos blks /\
  st_bottom (snd (alloc_locals_list cfg fid szs st)) = false /\
  ModelTypes.sorted_keys (st_blocks (snd (alloc_locals_list cfg fid szs st))) /\
  st_next_base (snd (alloc_locals_list cfg fid szs st)) = Z.pos (Mem.nextblock M') /\
  match_live (live_add (fst (alloc_locals_list cfg fid szs st)) live) M' /\
  ptrs_valid (live_add (fst (alloc_locals_list cfg fid szs st)) live) M' /\
  gamma_state (live_add (fst (alloc_locals_list cfg fid szs st)) live)
    (snd (alloc_locals_list cfg fid szs st)) (cm_of_mem M').
Proof.
  intros cfg fid szs M M' blks Hinit Hseq.
  induction Hseq as [M | M sz szs M1 blk M2 blks Hal Hseq IH];
    intros st live Hbot Hs Hnext Hml Hpv Hg.
  - cbn [alloc_locals_list fst snd map].
    split; [reflexivity |]. split; [exact Hbot |]. split; [exact Hs |]. split; [exact Hnext |].
    split; [| split];
      [eapply match_live_ext | eapply ptrs_valid_ext | eapply gamma_state_live_ext];
      try eassumption; intros x; reflexivity.
  - destruct (alloc_one_sound cfg fid sz szs M M1 blk st live Hinit Hal Hbot Hs Hnext Hml Hpv Hg)
      as (st1 & Heq & Hbot1 & Hs1 & Hn1 & Hml1 & Hpv1 & Hg1).
    rewrite Heq. cbn [fst snd map].
    destruct (IH st1 _ Hbot1 Hs1 Hn1 Hml1 Hpv1 Hg1) as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
    split; [rewrite H1; reflexivity |]. split; [exact H2 |]. split; [exact H3 |].
    split; [exact H4 |].
    split; [| split];
      [eapply match_live_ext | eapply ptrs_valid_ext | eapply gamma_state_live_ext];
      try eassumption; intros x; symmetry; apply live_add_cons.
Qed.

(** [enter_scope] of a lexical block: [Mem.alloc] of every local. *)
Theorem compcert_enter_block_scope_sound : forall cfg sizes st M M' blks live,
  ic_initialized_locals cfg = false -> wf_init_state st -> st_bottom st = false ->
  st_next_base st = Z.pos (Mem.nextblock M) ->
  gamma_mem live st M -> ptrs_valid live M -> alloc_seq M sizes M' blks ->
  map fst (fst (enter_block_scope cfg sizes st)) = map Z.pos blks /\
  st_next_base (snd (enter_block_scope cfg sizes st)) = Z.pos (Mem.nextblock M') /\
  gamma_mem (live_add (fst (enter_block_scope cfg sizes st)) live) (snd (enter_block_scope cfg sizes st)) M' /\
  ptrs_valid (live_add (fst (enter_block_scope cfg sizes st)) live) M'.
Proof.
  intros cfg sizes st M M' blks live Hinit Hwf Hbot Hnext [Hml Hg] Hpv Hseq.
  pose proof (compcert_alloc_locals_sound cfg (current_frame_id st) sizes M M' blks Hinit Hseq
                st live Hbot (proj1 (proj2 Hwf)) Hnext Hml Hpv Hg) as Hres.
  unfold enter_block_scope. rewrite Hbot. cbv zeta.
  destruct (alloc_locals_list cfg (current_frame_id st) sizes st) as [locs st1] eqn:Ea.
  cbn [fst snd] in Hres |- *.
  destruct Hres as (H1 & H2 & _ & H4 & H5 & H6 & H7).
  split; [exact H1 |]. split; [exact H4 |]. split; [split; [exact H5 |] | exact H6].
  apply gamma_state_repack_false. exact H7.
Qed.

(** [enter_scope] of a call frame (formals of a possibly recursive call):
    every frame receives fresh bases, distinct from the live outer frames. *)
Theorem compcert_enter_call_frame_sound : forall cfg fid sizes st M M' blks live,
  ic_initialized_locals cfg = false -> wf_init_state st -> st_bottom st = false ->
  st_next_base st = Z.pos (Mem.nextblock M) ->
  gamma_mem live st M -> ptrs_valid live M -> alloc_seq M sizes M' blks ->
  map fst (fst (enter_call_frame cfg fid sizes st)) = map Z.pos blks /\
  st_next_base (snd (enter_call_frame cfg fid sizes st)) = Z.pos (Mem.nextblock M') /\
  gamma_mem (live_add (fst (enter_call_frame cfg fid sizes st)) live) (snd (enter_call_frame cfg fid sizes st)) M' /\
  ptrs_valid (live_add (fst (enter_call_frame cfg fid sizes st)) live) M'.
Proof.
  intros cfg fid sizes st M M' blks live Hinit Hwf Hbot Hnext [Hml Hg] Hpv Hseq.
  pose proof (compcert_alloc_locals_sound cfg fid sizes M M' blks Hinit Hseq
                st live Hbot (proj1 (proj2 Hwf)) Hnext Hml Hpv Hg) as Hres.
  unfold enter_call_frame. rewrite Hbot. cbv zeta.
  destruct (alloc_locals_list cfg fid sizes st) as [locs st1] eqn:Ea.
  cbn [fst snd] in Hres |- *.
  destruct Hres as (H1 & H2 & _ & H4 & H5 & H6 & H7).
  split; [exact H1 |]. split; [exact H4 |]. split; [split; [exact H5 |] | exact H6].
  apply gamma_state_repack_false. exact H7.
Qed.

(** Section 7: [Mem.free] / [Mem.free_list] on scope exit and return *)

(** CORE DEALLOCATION THEOREM: upstream [Mem.free_list] of the local blocks
    [rm] (scope exit, function return, recursive call return) is soundly
    over-approximated by [top_addresses_of_locals rm]: the freed bases become
    dead, every byte of [M'] stays covered (dangling pointers are flagged
    escaping through the [clobbered_set] sound cover), and the freed blocks
    have lost every permission. *)
Theorem compcert_free_list_top_addresses_sound : forall rm st live M l M',
  wf_init_state st ->
  (forall b, In b rm -> In b (all_active_locals st)) ->
  map (fun e => Z.pos (fst (fst e))) l = rm ->
  gamma_mem live st M -> Mem.free_list M l = Some M' ->
  gamma_mem (live_after_free rm live) (top_addresses_of_locals rm st) M' /\
  (forall b, In b rm -> live_after_free rm live b = false /\
     exists lo hi, In (Z.to_pos b, lo, hi) l /\
       forall ofs, lo <= ofs < hi -> ~ Mem.perm M' (Z.to_pos b) ofs Cur Nonempty).
Proof.
  intros rm st live M l M' Hwf Hsub Hrm [Hml Hg] Hfl.
  assert (Hc : Mem.mem_contents M' = Mem.mem_contents M) by exact (free_list_contents _ _ _ Hfl).
  split; [split |].
  - intros b Hb. unfold live_after_free in Hb. destruct (in_list_b b rm); [discriminate |].
    destruct (Hml b Hb) as [Hp Hv]. split; [exact Hp | exact (free_list_valid _ _ _ _ Hfl Hv)].
  - unfold cm_of_mem. rewrite Hc.
    exact (top_addresses_of_locals_sound rm st live (cm_of_mem M) Hwf Hsub Hg).
  - intros b Hb. split.
    + unfold live_after_free. apply in_list_b_iff in Hb. rewrite Hb. reflexivity.
    + rewrite <- Hrm in Hb. apply in_map_iff in Hb.
      destruct Hb as [[[blk lo] hi] [Eb Hin]]. cbn [fst] in Eb. subst b.
      exists lo, hi. cbn [Z.to_pos]. split; [exact Hin |].
      intros ofs Hofs. exact (free_list_freed _ _ _ _ _ _ _ Hfl Hin Hofs).
Qed.

Lemma map_free_list_of : forall locs,
  (forall b, In b (map fst locs) -> 0 < b) ->
  map (fun e => Z.pos (fst (fst e))) (free_list_of locs) = map fst locs.
Proof.
  induction locs as [| [b sz] locs IH]; intros H; cbn [free_list_of map fst snd]; [reflexivity |].
  rewrite Z2Pos.id by (apply H; left; reflexivity). f_equal.
  apply IH. intros b' Hb'. apply H. right. exact Hb'.
Qed.

Lemma active_pos : forall st b,
  wf_init_state st -> In b (all_active_locals st) -> 0 < b.
Proof.
  intros st b (_ & _ & _ & _ & Hlocs & _) Hin.
  rewrite Forall_forall in Hlocs. specialize (Hlocs b Hin). lia.
Qed.

(** Scope exit of the innermost lexical block. *)
Theorem compcert_leave_block_scope_sound : forall st cf rest blk blks live M M',
  wf_init_state st -> st_frames st = cf :: rest -> cf_blocks cf = blk :: blks ->
  gamma_mem live st M -> Mem.free_list M (free_list_of blk) = Some M' ->
  gamma_mem (live_after_free (map fst blk) live) (leave_block_scope st) M'.
Proof.
  intros st cf rest blk blks live M M' Hwf Hfr Hbl Hgm Hfl.
  assert (Hsub : forall b, In b (map fst blk) -> In b (all_active_locals st)).
  { intros b Hb. unfold all_active_locals. rewrite Hfr. cbn [map concat]. apply in_or_app. left.
    unfold frame_local_ids. rewrite Hbl. cbn [map concat]. apply in_or_app. right.
    apply in_or_app. left. exact Hb. }
  assert (Hpos : forall b, In b (map fst blk) -> 0 < b)
    by (intros b Hb; exact (active_pos st b Hwf (Hsub b Hb))).
  destruct (compcert_free_list_top_addresses_sound (map fst blk) st live M (free_list_of blk) M'
              Hwf Hsub (map_free_list_of blk Hpos) Hgm Hfl) as [[Hml Hg] _].
  assert (Hbot : st_bottom st = false) by exact (proj1 (proj2 Hgm)).
  unfold leave_block_scope. rewrite Hbot, Hfr. cbv beta iota. rewrite Hbl. cbv beta iota zeta.
  split; [exact Hml |]. apply gamma_state_repack. exact Hg.
Qed.

(** Function return (including the return of a recursive call): freeing
    every formal and local of the callee frame. *)
Theorem compcert_leave_call_frame_sound : forall st cf rest live M M',
  wf_init_state st -> st_frames st = cf :: rest ->
  gamma_mem live st M ->
  Mem.free_list M (free_list_of (cf_formals cf ++ concat (cf_blocks cf))) = Some M' ->
  gamma_mem (live_after_free (frame_local_ids cf) live) (leave_call_frame st) M'.
Proof.
  intros st cf rest live M M' Hwf Hfr Hgm Hfl.
  assert (Hids : map fst (cf_formals cf ++ concat (cf_blocks cf)) = frame_local_ids cf).
  { unfold frame_local_ids. rewrite map_app, concat_map. reflexivity. }
  assert (Hsub : forall b, In b (frame_local_ids cf) -> In b (all_active_locals st)).
  { intros b Hb. unfold all_active_locals. rewrite Hfr. cbn [map concat].
    apply in_or_app. left. exact Hb. }
  assert (Hpos : forall b, In b (map fst (cf_formals cf ++ concat (cf_blocks cf))) -> 0 < b).
  { intros b Hb. rewrite Hids in Hb. exact (active_pos st b Hwf (Hsub b Hb)). }
  assert (Hrm : map (fun e => Z.pos (fst (fst e))) (free_list_of (cf_formals cf ++ concat (cf_blocks cf)))
                = frame_local_ids cf) by (rewrite map_free_list_of by exact Hpos; exact Hids).
  destruct (compcert_free_list_top_addresses_sound (frame_local_ids cf) st live M _ M'
              Hwf Hsub Hrm Hgm Hfl) as [[Hml Hg] _].
  assert (Hbot : st_bottom st = false) by exact (proj1 (proj2 Hgm)).
  unfold leave_call_frame. rewrite Hbot, Hfr. cbv beta iota zeta.
  split; [exact Hml |]. apply gamma_state_repack. exact Hg.
Qed.

(** Upstream big-step function calls: an internal call of
    [ClightBigstep.eval_funcall] allocates its locals with
    [Clight.alloc_variables] (a [Mem.alloc] sequence, see
    [compcert_enter_call_frame_sound]) and frees them with
    [Mem.free_list (Clight.blocks_of_env ge e)] on return (see
    [compcert_free_list_top_addresses_sound]). *)
Theorem compcert_eval_funcall_internal_alloc_free : forall ge m f vargs t m3 vres,
  ClightBigstep.eval_funcall Clight.function_entry2 ge m (Ctypes.Internal f) vargs t m3 vres ->
  exists e m1 m2 blks,
    Clight.alloc_variables ge Clight.empty_env m (Clight.fn_vars f) e m1 /\
    alloc_seq m (map (fun v => Ctypes.sizeof (Clight.genv_cenv ge) (snd v)) (Clight.fn_vars f)) m1 blks /\
    Mem.free_list m2 (Clight.blocks_of_env ge e) = Some m3.
Proof.
  intros ge m f vargs t m3 vres H.
  inversion H; subst.
  match goal with
  | Hent : Clight.function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hent; subst
  end.
  match goal with
  | Ha : Clight.alloc_variables _ _ _ _ ?e ?m1, Hf : Mem.free_list ?m2 _ = Some _ |- _ =>
      destruct (clight_alloc_variables_alloc_seq _ _ _ _ _ _ Ha) as [blks Hseq];
      exists e, m1, m2, blks; split; [exact Ha | split; [exact Hseq | exact Hf]]
  end.
Qed.

(** Multi-block [goto] exit: unwinding [n] nested lexical blocks. *)
Definition top_block_locs (st : init_state) : list (base_id * Z) :=
  match st_frames st with
  | cf :: _ => match cf_blocks cf with blk :: _ => blk | [] => [] end
  | [] => []
  end.

Fixpoint unwind_live (n : nat) (st : init_state) (live : base_id -> bool) : base_id -> bool :=
  match n with
  | O => live
  | S n' => unwind_live n' (leave_block_scope st) (live_after_free (map fst (top_block_locs st)) live)
  end.

Fixpoint unwind_wf (n : nat) (st : init_state) : Prop :=
  match n with
  | O => True
  | S n' => wf_init_state st /\ unwind_wf n' (leave_block_scope st)
  end.

Inductive unwind_frees : nat -> init_state -> Mem.mem -> Mem.mem -> Prop :=
| unwind_frees_O : forall st M, unwind_frees O st M M
| unwind_frees_S : forall n st M M1 M2,
    Mem.free_list M (free_list_of (top_block_locs st)) = Some M1 ->
    unwind_frees n (leave_block_scope st) M1 M2 ->
    unwind_frees (S n) st M M2.

Lemma leave_block_scope_step : forall st live M M',
  wf_init_state st -> gamma_mem live st M ->
  Mem.free_list M (free_list_of (top_block_locs st)) = Some M' ->
  gamma_mem (live_after_free (map fst (top_block_locs st)) live) (leave_block_scope st) M'.
Proof.
  intros st live M M' Hwf Hgm Hfl.
  destruct (st_frames st) as [| cf rest] eqn:Hfr.
  - assert (E : top_block_locs st = []) by (unfold top_block_locs; rewrite Hfr; reflexivity).
    rewrite E in Hfl |- *. cbn in Hfl. inversion Hfl; subst M'.
    assert (L : leave_block_scope st = st)
      by (unfold leave_block_scope; rewrite Hfr; destruct (st_bottom st); reflexivity).
    rewrite L. eapply gamma_mem_live_ext; [| exact Hgm]. intros b. reflexivity.
  - destruct (cf_blocks cf) as [| blk blks] eqn:Hbl.
    + assert (E : top_block_locs st = []) by (unfold top_block_locs; rewrite Hfr; simpl; rewrite Hbl; reflexivity).
      rewrite E in Hfl |- *. cbn in Hfl. inversion Hfl; subst M'.
      assert (L : leave_block_scope st = st).
      { unfold leave_block_scope. rewrite Hfr. destruct (st_bottom st); [reflexivity |].
        simpl. rewrite Hbl. reflexivity. }
      rewrite L. eapply gamma_mem_live_ext; [| exact Hgm]. intros b. reflexivity.
    + assert (E : top_block_locs st = blk) by (unfold top_block_locs; rewrite Hfr; simpl; rewrite Hbl; reflexivity).
      rewrite E in Hfl |- *.
      exact (compcert_leave_block_scope_sound st cf rest blk blks live M M' Hwf Hfr Hbl Hgm Hfl).
Qed.

Theorem compcert_goto_unwind_sound : forall n st live M M',
  unwind_wf n st -> gamma_mem live st M -> unwind_frees n st M M' ->
  gamma_mem (unwind_live n st live) (unwind_blocks n st) M'.
Proof.
  induction n as [| n IH]; intros st live M M' Hwf Hg Hfr; inversion Hfr; subst.
  - exact Hg.
  - destruct Hwf as [Hw Hwf']. cbn [unwind_live unwind_blocks].
    eapply IH; [exact Hwf' | | eassumption].
    eapply leave_block_scope_step; eassumption.
Qed.

(** Section 8: [clobbered_set] sound cover against CompCert stores *)

(** SOUND COVER: whenever a surviving live block [b_dst] of [M] stores a
    fragment of a pointer to an active (live) local [blk_loc], [b_dst] is
    covered by [st_clob]. *)
Theorem compcert_clob_sound_cover : forall st live M b_dst bm q blk_loc o qt n,
  wf_init_state st -> gamma_mem live st M ->
  state_find_block b_dst st = Some bm -> bm_live bm = true -> 0 <= q < bm_size bm ->
  In (Z.pos blk_loc) (all_active_locals st) -> live (Z.pos blk_loc) = true ->
  ZMap.get q (PMap.get (Z.to_pos b_dst) (Mem.mem_contents M)) = Fragment (Vptr blk_loc o) qt n ->
  CvalTypes.base_set_mem b_dst (st_clob st).
Proof.
  intros st live M b_dst bm q blk_loc o qt n Hwf [_ [_ Hg]] Hf Hl Hq Hin Hlive Hc.
  destruct (Hg b_dst bm Hf Hl) as [_ Hgb]. specialize (Hgb q Hq).
  unfold cm_of_mem, cm_of_contents in Hgb. rewrite Hc in Hgb. cbn [conc_of_memval] in Hgb.
  assert (Hgc : CvalTypes.gamma_cval (CvalOffsetmapBridge.cvou_val (block_raw_byte bm q))
                  (CvalTypes.CCPtr (Z.pos blk_loc) (Ptrofs.unsigned o))).
  { unfold gamma_cell in Hgb. rewrite Hlive in Hgb. exact Hgb. }
  destruct (state_find_block_pos st b_dst bm Hwf Hf) as [_ Hw].
  assert (Hm : cell_mentions_base (Z.pos blk_loc) (block_raw_byte bm q) = true).
  { unfold cell_mentions_base. apply (cval_mentions_base_gamma_ptr _ _ (Ptrofs.unsigned o));
      [exact (block_raw_byte_wf bm q Hw) | exact Hgc]. }
  destruct Hwf as (_ & _ & _ & _ & _ & Hcov).
  exact (Hcov b_dst bm (Z.pos blk_loc) q Hf Hl Hin Hm).
Qed.

(** Direct store of a pointer ([Mem.store Mint64 (Vptr ...)]): the strong
    abstract write preserves [wf_init_state] and [gamma_mem], and records
    the destination in [st_clob] whenever the pointer targets a local. *)
Theorem compcert_store_local_ptr_sound : forall st live M M' b_dst bm ofs bp o,
  wf_init_state st -> gamma_mem live st M ->
  state_find_block b_dst st = Some bm -> bm_live bm = true ->
  live (Z.pos bp) = true ->
  Mem.store Mint64 M (Z.to_pos b_dst) ofs (Vptr bp o) = Some M' ->
  wf_init_state (memset_bytes (CvalTypes.BSFin [b_dst]) ofs 8
                   (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) true st) /\
  gamma_mem live (memset_bytes (CvalTypes.BSFin [b_dst]) ofs 8
                    (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) true st) M' /\
  (In (Z.pos bp) (all_active_locals st) ->
   CvalTypes.base_set_mem b_dst
     (st_clob (memset_bytes (CvalTypes.BSFin [b_dst]) ofs 8
                 (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) true st))).
Proof.
  intros st live M M' b_dst bm ofs bp o Hwf [Hml Hg] Hf Hl Hlive Hst.
  destruct (state_find_block_pos st b_dst bm Hwf Hf) as [Hbpos Hbw].
  assert (Hsing : bs_singleton b_dst = CvalTypes.BSFin [b_dst])
    by (unfold bs_singleton; rewrite (proj2 (Z.ltb_lt 0 b_dst) Hbpos); reflexivity).
  assert (Hdst : CvalTypes.wf_base_set (CvalTypes.BSFin [b_dst]))
    by (rewrite <- Hsing; apply bs_singleton_wf).
  assert (Hbot : st_bottom st = false) by exact (proj1 Hg).
  split; [apply memset_bytes_wf; [exact Hdst | apply cell_ptr_wf | exact Hwf] |].
  unfold memset_bytes. rewrite Hbot. cbv beta iota zeta. rewrite Hf, Hl. cbv beta iota zeta.
  split; [split |].
  - intros b Hb. destruct (Hml b Hb) as [Hp Hv].
    split; [exact Hp | exact (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ Hv)].
  - split; [reflexivity |].
    intros k bmk Hfk Hlk. unfold state_find_block in Hfk; cbn [st_blocks] in Hfk.
    rewrite ModelTypes.am_find_add in Hfk by exact (proj1 (proj2 Hwf)).
    destruct (Z.eqb_spec b_dst k) as [<- | Hne].
    + inversion Hfk; subst bmk. destruct (proj2 Hg b_dst bm Hf Hl) as [Hlb Hgb].
      split; [exact Hlb |].
      exact (proj2 (compcert_store_ptr_sound live bm M M' b_dst ofs bp o Hbw Hlive Hgb Hst)).
    + destruct (proj2 Hg k bmk Hfk Hlk) as [Hlk' Hgk]. split; [exact Hlk' |].
      intros q Hq. rewrite (store_cm _ _ _ _ _ _ _ _ Hst).
      assert (E : Pos.eqb (Z.to_pos k) (Z.to_pos b_dst) = false).
      { apply Pos.eqb_neq. intro E. apply Hne.
        apply Z2Pos.inj; [exact Hbpos | exact (proj1 (Hml k Hlk')) | symmetry; exact E]. }
      rewrite E. cbn [andb]. exact (Hgk q Hq).
  - intros Hin. cbn [st_clob].
    destruct Hwf as (_ & _ & _ & Hclob & _ & _).
    assert (Hm : cell_mentions_base (Z.pos bp) (cell_ptr (Z.pos bp) (Ptrofs.unsigned o)) = true).
    { unfold cell_mentions_base.
      apply (cval_mentions_base_gamma_ptr _ _ (Ptrofs.unsigned o)); [exact (cell_ptr_wf (Z.pos bp) (Ptrofs.unsigned o)) |].
      pose proof (gamma_cell_ptr live (Z.pos bp) (Ptrofs.unsigned o) ltac:(lia) Hlive) as Gp.
      unfold gamma_cell in Gp. rewrite Hlive in Gp. exact Gp. }
    apply (remember_bases_covers_written _ _ _ b_dst (Z.pos bp) Hdst Hclob);
      [left; reflexivity | exact Hin | exact Hm].
Qed.

Lemma block_raw_byte_weak_any : forall q c bm q',
  wf_block_mem bm ->
  block_raw_byte (block_write_byte_weak q c bm) q' =
  if (Z.leb 0 q && Z.ltb q (bm_size bm)) && Z.eqb q q' then cell_join (block_raw_byte bm q) c
  else block_raw_byte bm q'.
Proof.
  intros q c bm q' Hw.
  destruct (Z.leb_spec 0 q) as [H0 | H0]; destruct (Z.ltb_spec q (bm_size bm)) as [H1 | H1];
    cbn [andb].
  - rewrite block_raw_byte_write_weak by (try exact Hw; lia). reflexivity.
  - unfold block_write_byte_weak.
    rewrite (proj2 (Z.leb_le 0 q) H0), (proj2 (Z.ltb_ge q (bm_size bm)) H1). reflexivity.
  - unfold block_write_byte_weak. rewrite (proj2 (Z.leb_gt 0 q) H0). reflexivity.
  - unfold block_write_byte_weak. rewrite (proj2 (Z.leb_gt 0 q) H0). reflexivity.
Qed.

Lemma block_write_byte_weak_meta : forall q c bm,
  bm_size (block_write_byte_weak q c bm) = bm_size bm /\
  bm_live (block_write_byte_weak q c bm) = bm_live bm.
Proof.
  intros q c bm. unfold block_write_byte_weak.
  destruct (Z.leb 0 q && Z.ltb q (bm_size bm)); split; reflexivity.
Qed.

(** Weak store (struct copies, garbled mixes, multi-target writes): a
    concrete byte store into one of the possible destinations [dst_bs] is
    covered by the weak abstract write, which records every destination in
    [st_clob] whenever the written value may mention an active local. *)
Theorem compcert_storebyte_weak_sound : forall st live M M' dst_bs b_dst bm q mv c,
  wf_init_state st -> gamma_mem live st M -> CvalTypes.wf_base_set dst_bs -> cell_wf c ->
  state_find_block b_dst st = Some bm -> bm_live bm = true ->
  CvalTypes.base_set_mem b_dst dst_bs -> 0 <= q < bm_size bm ->
  gamma_cell live c (conc_of_memval mv) ->
  Mem.storebytes M (Z.to_pos b_dst) q [mv] = Some M' ->
  wf_init_state (write_byte_weak dst_bs q c st) /\
  gamma_mem live (write_byte_weak dst_bs q c st) M' /\
  (forall b_loc, In b_loc (all_active_locals st) -> cell_mentions_base b_loc c = true ->
     CvalTypes.base_set_mem b_dst (st_clob (write_byte_weak dst_bs q c st))).
Proof.
  intros st live M M' dst_bs b_dst bm q mv c Hwf [Hml Hg] Hdst Hc Hf Hl Hmem Hq Hmv Hsb.
  destruct (state_find_block_pos st b_dst bm Hwf Hf) as [Hbpos Hbw].
  assert (Hbot : st_bottom st = false) by exact (proj1 Hg).
  assert (Hs : ModelTypes.sorted_keys (st_blocks st)) by exact (proj1 (proj2 Hwf)).
  assert (Hclob : CvalTypes.wf_base_set (st_clob st)) by (destruct Hwf as (_ & _ & _ & H & _); exact H).
  split; [apply write_byte_weak_wf; assumption |].
  unfold write_byte_weak. rewrite Hbot. cbv beta iota zeta.
  split; [split |].
  - intros b Hb. destruct (Hml b Hb) as [Hp Hv].
    split; [exact Hp | exact (Mem.storebytes_valid_block_1 _ _ _ _ _ Hsb _ Hv)].
  - split; [reflexivity |].
    intros k bmk' Hfk Hlk'. unfold state_find_block in Hfk; cbn [st_blocks] in Hfk.
    rewrite ModelTypes.am_find_map in Hfk by exact Hs.
    destruct (ModelTypes.am_find k (st_blocks st)) as [bmk |] eqn:Ek; [| discriminate].
    inversion Hfk; subst bmk'. clear Hfk.
    assert (Hfk : state_find_block k st = Some bmk) by exact Ek.
    destruct (state_find_block_pos st k bmk Hwf Hfk) as [Hkpos Hkw].
    assert (Hlk : bm_live bmk = true).
    { destruct (bm_live bmk && bs_mem_b k dst_bs) eqn:Eg.
      - apply andb_prop in Eg. exact (proj1 Eg).
      - exact Hlk'. }
    destruct (proj2 Hg k bmk Hfk Hlk) as [Hlkk Hgk]. split; [exact Hlkk |].
    change (Z.of_nat (length [mv])) with 1 in *.
    destruct (Z.eqb_spec k b_dst) as [-> | Hne].
    + assert (Ebm : bmk = bm) by congruence. subst bmk.
      assert (Eg : bm_live bm && bs_mem_b b_dst dst_bs = true).
      { rewrite Hl. cbn [andb]. apply bs_mem_b_spec; assumption. }
      rewrite Eg. intros q' Hq'. rewrite (proj1 (block_write_byte_weak_meta _ _ _)) in Hq'.
      rewrite block_raw_byte_weak_any by exact Hbw.
      rewrite (storebytes_cm _ _ _ _ _ b_dst q' Hsb). rewrite Pos.eqb_refl. cbn [andb].
      change (Z.of_nat (length [mv])) with 1.
      assert (G1 : Z.leb 0 q = true) by (apply Z.leb_le; lia).
      assert (G2 : Z.ltb q (bm_size bm) = true) by (apply Z.ltb_lt; lia).
      rewrite G1, G2. cbn [andb].
      destruct (Z.eqb_spec q q') as [<- | Hqq].
      * assert (G3 : Z.leb q q = true) by (apply Z.leb_le; lia).
        assert (G4 : Z.ltb q (q + 1) = true) by (apply Z.ltb_lt; lia).
        rewrite G3, G4. cbn [andb]. replace (Z.to_nat (q - q)) with 0%nat by lia. cbn [nth].
        apply gamma_cell_join_r; [apply block_raw_byte_wf; exact Hbw | exact Hc | exact Hmv].
      * destruct (Z.leb_spec q q'); destruct (Z.ltb_spec q' (q + 1)); cbn [andb]; try lia;
          exact (Hgk q' Hq').
    + intros q' Hq'.
      assert (E : Pos.eqb (Z.to_pos k) (Z.to_pos b_dst) = false).
      { apply Pos.eqb_neq. intro E. apply Hne.
        apply Z2Pos.inj; [exact Hkpos | exact Hbpos | exact E]. }
      destruct (bm_live bmk && bs_mem_b k dst_bs).
      * rewrite (proj1 (block_write_byte_weak_meta _ _ _)) in Hq'.
        rewrite block_raw_byte_weak_any by exact Hkw.
        rewrite (storebytes_cm _ _ _ _ _ k q' Hsb), E. cbn [andb].
        destruct ((Z.leb 0 q && Z.ltb q (bm_size bmk)) && Z.eqb q q') eqn:Eq.
        -- apply andb_prop in Eq. destruct Eq as [_ Eq]. apply Z.eqb_eq in Eq. subst q'.
           apply gamma_cell_join_l; [apply block_raw_byte_wf; exact Hkw | exact Hc | exact (Hgk q Hq')].
        -- exact (Hgk q' Hq').
      * rewrite (storebytes_cm _ _ _ _ _ k q' Hsb), E. cbn [andb]. exact (Hgk q' Hq').
  - intros b_loc Hin Hment. cbn [st_clob].
    exact (remember_bases_covers_written dst_bs c st b_dst b_loc Hdst Hclob Hmem Hin Hment).
Qed.

Lemma top_addresses_find : forall rm st b bm,
  ModelTypes.sorted_keys (st_blocks st) -> st_bottom st = false ->
  state_find_block b st = Some bm -> ~ In b rm ->
  exists bm', state_find_block b (top_addresses_of_locals rm st) = Some bm' /\
    bm_live bm' = bm_live bm /\ bm_size bm' = bm_size bm.
Proof.
  intros rm st b bm Hs Hbot Hf Hnin.
  unfold top_addresses_of_locals. rewrite Hbot. cbv beta iota zeta.
  unfold state_find_block in *. cbn [st_blocks].
  rewrite ModelTypes.am_find_map by exact Hs. rewrite Hf.
  assert (Ein : in_list_b b rm = false).
  { destruct (in_list_b b rm) eqn:E; [| reflexivity].
    apply in_list_b_iff in E. contradiction. }
  rewrite Ein.
  destruct (bm_live bm && bs_mem_b b (st_clob st));
    eexists; (split; [reflexivity | split; reflexivity]).
Qed.

(** DANGLING POINTERS: after upstream [Mem.free_list] of the locals [rm],
    every byte of a surviving live block holding a fragment of a pointer to
    a freed local is flagged escaping ([ESCAPINGADDR]) by
    [top_addresses_of_locals]. *)
Theorem compcert_free_dangling_ptr_escaping : forall rm st live M l M' b_dst bm q blk_loc o qt n,
  wf_init_state st -> (forall b, In b rm -> In b (all_active_locals st)) ->
  map (fun e => Z.pos (fst (fst e))) l = rm ->
  gamma_mem live st M -> Mem.free_list M l = Some M' ->
  state_find_block b_dst st = Some bm -> bm_live bm = true -> ~ In b_dst rm ->
  0 <= q < bm_size bm -> In (Z.pos blk_loc) rm ->
  ZMap.get q (PMap.get (Z.to_pos b_dst) (Mem.mem_contents M')) = Fragment (Vptr blk_loc o) qt n ->
  v_esc (CvalOffsetmapBridge.cvou_flags (state_read_raw (top_addresses_of_locals rm st) b_dst q)) = true.
Proof.
  intros rm st live M l M' b_dst bm q blk_loc o qt n Hwf Hsub Hrm Hgm Hfl Hf Hl Hnin Hq Hin Hc.
  destruct (compcert_free_list_top_addresses_sound rm st live M l M' Hwf Hsub Hrm Hgm Hfl)
    as [[_ Hg'] _].
  destruct (top_addresses_find rm st b_dst bm (proj1 (proj2 Hwf)) (proj1 (proj2 Hgm)) Hf Hnin)
    as (bm' & Hf' & Hl' & Hs').
  destruct Hg' as [_ Hg'].
  destruct (Hg' b_dst bm' Hf' ltac:(rewrite Hl'; exact Hl)) as [_ Hgb].
  specialize (Hgb q ltac:(rewrite Hs'; exact Hq)).
  unfold cm_of_mem, cm_of_contents in Hgb. rewrite Hc in Hgb. cbn [conc_of_memval] in Hgb.
  assert (Hd : live_after_free rm live (Z.pos blk_loc) = false).
  { unfold live_after_free. apply in_list_b_iff in Hin. rewrite Hin. reflexivity. }
  unfold state_read_raw. rewrite Hf'.
  unfold gamma_cell in Hgb. rewrite Hd in Hgb. exact Hgb.
Qed.

(** LIVE POINTERS ARE PRESERVED: pointers to blocks that are not freed (for
    instance locals of live outer frames of a recursive call, or globals)
    keep their exact abstract target after [top_addresses_of_locals]. *)
Theorem compcert_free_live_ptr_preserved : forall rm st live M l M' b_dst bm q blk o qt n,
  wf_init_state st -> (forall b, In b rm -> In b (all_active_locals st)) ->
  map (fun e => Z.pos (fst (fst e))) l = rm ->
  gamma_mem live st M -> Mem.free_list M l = Some M' ->
  state_find_block b_dst st = Some bm -> bm_live bm = true -> ~ In b_dst rm ->
  0 <= q < bm_size bm -> ~ In (Z.pos blk) rm -> live (Z.pos blk) = true ->
  ZMap.get q (PMap.get (Z.to_pos b_dst) (Mem.mem_contents M')) = Fragment (Vptr blk o) qt n ->
  CvalTypes.gamma_cval (CvalOffsetmapBridge.cvou_val (state_read_raw (top_addresses_of_locals rm st) b_dst q))
    (CvalTypes.CCPtr (Z.pos blk) (Ptrofs.unsigned o)).
Proof.
  intros rm st live M l M' b_dst bm q blk o qt n Hwf Hsub Hrm Hgm Hfl Hf Hl Hnin Hq Hnin' Hlive Hc.
  destruct (compcert_free_list_top_addresses_sound rm st live M l M' Hwf Hsub Hrm Hgm Hfl)
    as [[_ Hg'] _].
  destruct (top_addresses_find rm st b_dst bm (proj1 (proj2 Hwf)) (proj1 (proj2 Hgm)) Hf Hnin)
    as (bm' & Hf' & Hl' & Hs').
  destruct Hg' as [_ Hg'].
  destruct (Hg' b_dst bm' Hf' ltac:(rewrite Hl'; exact Hl)) as [_ Hgb].
  specialize (Hgb q ltac:(rewrite Hs'; exact Hq)).
  unfold cm_of_mem, cm_of_contents in Hgb. rewrite Hc in Hgb. cbn [conc_of_memval] in Hgb.
  assert (Hd : live_after_free rm live (Z.pos blk) = true).
  { unfold live_after_free.
    destruct (in_list_b (Z.pos blk) rm) eqn:E; [apply in_list_b_iff in E; contradiction |].
    exact Hlive. }
  unfold state_read_raw. rewrite Hf'.
  unfold gamma_cell in Hgb. rewrite Hd in Hgb. exact Hgb.
Qed.
