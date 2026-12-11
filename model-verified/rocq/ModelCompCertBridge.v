(** * ModelCompCertBridge: [Model_core] against upstream CompCert 3.18 [Mem.mem].

    Anchors the whole-program abstract memory layer ([LmapModel] over the
    frozen [ModelTypes.gamma_model]) and the validity/overlap queries of
    [LocationsSpec] / [MemoryZone] directly to the multi-block memory model
    of upstream [coq-compcert.3.18] ([compcert.common.Memory]).  Zero
    mirrors: every memory value, encoding and memory operation is the
    upstream one, and the bit/byte abstraction of one block is the one of
    [OffsetmapVerified.OffsetmapCompCertBridge] ([mem_of_contents],
    [cbit_of_memval], [cc_le]), reused, never copied.

    Concrete correspondence:
    - base [b > 0] is CompCert block [Z.to_pos b]; base [0] ([NULL]) has
      no block (every statement guards block uses with [0 < b], since
      [Z.to_pos 0 = 1] would collide with base [1]);
    - [match_cstate_le le M cs]: every live base [b > 0] is a valid block of
      [M], and the bits of [cs_mem cs b] are, pointwise, the bits of the
      CompCert contents of block [Z.to_pos b] read with endianness [le]
      ([match_cstate] is the [cc_le] instance);
    - [match_env env M cs]: for every live base [b > 0] and byte offset [q],
      a CompCert [Readable] permission at [q] implies that the bit range
      [8 * q .. 8 * q + 7] is in the validity of [b], a [Writable] one
      implies that [b] is not read-only, and a surely valid (in the sense
      of [LocationsSpec.surely_valid]) read / write of that byte implies
      the [Readable] / [Writable] CompCert permission.

    Every memory-operation theorem is a simulation step: it builds the
    concrete [cstate] after the operation explicitly and re-establishes
    [match_cstate_le], [match_env] and [gamma_model].  Liveness of the
    accessed bases is an explicit hypothesis ([match_cstate_le] only gives
    "live implies valid block", and [Mem.free] keeps the block valid).

    Only the [Mem.load] corollaries (whose statements go through
    [Memdata.decode_val] and its float branches) may depend on the 4
    standard [Stdlib.Reals] axioms; every other theorem is closed. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers Zbits.
From compcert.common Require Import AST Values Memdata Memory.
From compcert.x86_64 Require Archi.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset IntIntervalsExt VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice
  OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LocationsExt LmapBitwise LmapBitwiseExt LmapModel LmapParam.

Import ListNotations.
Open Scope Z_scope.
Local Transparent Mem.alloc Mem.loadbytes.

(** ========================================================================= *)
(** Section 1: Concrete correspondence                                        *)
(** ========================================================================= *)

Definition match_cstate_le (le : bool) (M : Mem.mem) (cs : cstate) : Prop :=
  (forall b, 0 < b -> cs_live cs b = true -> Mem.valid_block M (Z.to_pos b)) /\
  (forall b, 0 < b -> forall p,
     cs_mem cs b p = mem_of_contents le (PMap.get (Z.to_pos b) (Mem.mem_contents M)) p).

Definition match_cstate (M : Mem.mem) (cs : cstate) : Prop := match_cstate_le cc_le M cs.

Definition match_env (env : model_env) (M : Mem.mem) (cs : cstate) : Prop :=
  forall b, 0 < b -> cs_live cs b = true -> forall q,
    (Mem.perm M (Z.to_pos b) q Cur Readable -> valid_access (env_validity env b) (8 * q) 8) /\
    (Mem.perm M (Z.to_pos b) q Cur Writable -> bi_read_only (env b) = false) /\
    (LocationsSpec.surely_valid env AKRead 8 b (8 * q) -> Mem.perm M (Z.to_pos b) q Cur Readable) /\
    (LocationsSpec.surely_valid env AKWrite 8 b (8 * q) -> Mem.perm M (Z.to_pos b) q Cur Writable).

(** ========================================================================= *)
(** Section 2: Helper lemmas                                                  *)
(** ========================================================================= *)

Lemma to_pos_inj : forall b b', 0 < b -> 0 < b' -> Z.to_pos b' = Z.to_pos b -> b' = b.
Proof. intros b b' Hb Hb' E. apply Z2Pos.inj; assumption. Qed.

Lemma to_pos_neq : forall b b', 0 < b -> 0 < b' -> b' <> b -> Z.to_pos b' <> Z.to_pos b.
Proof. intros b b' Hb Hb' Hne E. apply Hne. apply to_pos_inj; assumption. Qed.

Lemma cs_agree_set_live : forall cs b l, LmapModel.cs_agree_except cs (cs_set_live cs b l) b.
Proof.
  intros cs b l b' Hne. simpl. split; [| intros; reflexivity].
  destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Lemma cs_agree_set_live_mem : forall cs b l M,
  LmapModel.cs_agree_except cs (cs_set_live (cs_set_mem cs b M) b l) b.
Proof.
  intros cs b l M b' Hne. simpl. destruct (Z.eqb_spec b' b); [contradiction |].
  split; [reflexivity | intros; reflexivity].
Qed.

(** Permissions to environment validity. *)
Lemma range_perm_valid_access : forall env M cs b ofs n,
  match_env env M cs -> 0 < b -> cs_live cs b = true -> 0 < n ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur Readable ->
  valid_access (env_validity env b) (8 * ofs) (8 * n).
Proof.
  intros env M cs b ofs n He Hb Hl Hn Hp.
  destruct (He b Hb Hl ofs) as [H1 _]. specialize (H1 (Hp ofs ltac:(lia))).
  destruct (He b Hb Hl (ofs + n - 1)) as [H2 _]. specialize (H2 (Hp (ofs + n - 1) ltac:(lia))).
  unfold valid_access in *.
  destruct (validity_bounds (env_validity env b)) as [[vmin vmax] |]; [| tauto].
  split; [lia |]. lia.
Qed.

Lemma range_perm_w_r : forall M blk lo hi,
  Mem.range_perm M blk lo hi Cur Writable -> Mem.range_perm M blk lo hi Cur Readable.
Proof. intros. eapply Mem.range_perm_implies; [eassumption | constructor]. Qed.

(** Splitting a surely valid access of [n] bytes into byte accesses. *)
Lemma surely_valid_bytes : forall env ak b ofs n q,
  (ak = AKRead \/ ak = AKWrite) -> 0 < n ->
  LocationsSpec.surely_valid env ak (8 * n) b (8 * ofs) -> ofs <= q < ofs + n ->
  LocationsSpec.surely_valid env ak 8 b (8 * q).
Proof.
  intros env ak b ofs n q Hak Hn [Hro Hin] Hq. split; [exact Hro |]. left.
  destruct Hin as [Hin | (Hap & _ & _)];
    [| destruct Hak as [E | E]; rewrite E in Hap; discriminate].
  unfold LocationsSpec.in_validity_surely in *.
  assert (E8 : (8 * n =? 0) = false) by (apply Z.eqb_neq; lia).
  destruct (bi_validity (env b)) as [| | lo hi | lo kh mh | w mn mx];
    destruct Hak as [E | E]; subst ak;
    cbn [LocationsSpec.last_valid_offset_under LocationsSpec.is_empty_access] in *;
    rewrite ?E8 in Hin; cbn [Z.eqb] in *; try lia;
    try (destruct Hin as [Hin _]; discriminate);
    try (destruct Hin; discriminate).
Qed.

(** A surely valid byte lies in the validity bounds. *)
Lemma surely_in_bounds : forall ak val o,
  (ak = AKRead \/ ak = AKWrite) -> wf_validity val ->
  LocationsSpec.in_validity_surely ak 8 val o ->
  exists lo hi, validity_bounds val = Some (lo, hi) /\ lo <= o /\ o + 7 <= hi.
Proof.
  intros ak val o Hak Hw Hin.
  destruct val as [| | lo hi | lo kh mh | w mn mx];
    destruct Hak as [E | E]; subst ak;
    cbn [LocationsSpec.in_validity_surely LocationsSpec.last_valid_offset_under
         LocationsSpec.is_empty_access wf_validity validity_bounds] in *;
    cbn [Z.eqb] in *;
    try (destruct Hin as [Hin _]; discriminate);
    try discriminate.
  - destruct (Z.leb_spec lo hi); [| lia]. exists lo, hi. split; [reflexivity | lia].
  - destruct (Z.leb_spec lo hi); [| lia]. exists lo, hi. split; [reflexivity | lia].
  - destruct (Z.leb_spec lo mh); [| lia]. exists lo, mh. split; [reflexivity | lia].
  - destruct (Z.leb_spec lo mh); [| lia]. exists lo, mh. split; [reflexivity | lia].
  - destruct (Z.leb_spec 0 mx); [| lia]. exists 0, mx. split; [reflexivity | lia].
  - destruct (Z.leb_spec 0 mx); [| lia]. exists 0, mx. split; [reflexivity | lia].
Qed.

Lemma surely_valid_rw_in : forall env ak b o,
  (ak = AKRead \/ ak = AKWrite) ->
  LocationsSpec.surely_valid env ak 8 b o ->
  LocationsSpec.in_validity_surely ak 8 (bi_validity (env b)) o.
Proof.
  intros env ak b o Hak [_ [Hin | (Hap & _ & _)]]; [exact Hin |].
  destruct Hak as [E | E]; rewrite E in Hap; discriminate.
Qed.

(** Contents after a byte-sequence write ([Mem.setN]) into one block, stated
    over the write's effect only (so that both [Mem.storebytes] and
    [Mem.store] instantiate it with closed upstream lemmas). *)
Lemma match_setN : forall le M M' cs b ofs bytes (Mnew : BitVal.mem),
  match_cstate_le le M cs -> 0 < b ->
  (forall blk, Mem.valid_block M blk -> Mem.valid_block M' blk) ->
  Mem.mem_contents M' =
    PMap.set (Z.to_pos b) (Mem.setN bytes ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M)))
      (Mem.mem_contents M) ->
  (forall p, Mnew p =
     mem_of_contents le (Mem.setN bytes ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M))) p) ->
  match_cstate_le le M' (cs_set_mem cs b Mnew).
Proof.
  intros le M M' cs b ofs bytes Mnew [Hv Hc] Hb Hval Hcont Hnew. split.
  - intros b' Hb' Hl. simpl in Hl. apply Hval. apply Hv; assumption.
  - intros b' Hb' p. rewrite Hcont. simpl.
    destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. rewrite PMap.gss. apply Hnew.
    + rewrite PMap.gso by (apply to_pos_neq; assumption). apply Hc. exact Hb'.
Qed.

Lemma match_storebytes : forall le M M' cs b ofs bytes (Mnew : BitVal.mem),
  match_cstate_le le M cs -> 0 < b ->
  Mem.storebytes M (Z.to_pos b) ofs bytes = Some M' ->
  (forall p, Mnew p =
     mem_of_contents le (Mem.setN bytes ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M))) p) ->
  match_cstate_le le M' (cs_set_mem cs b Mnew).
Proof.
  intros le M M' cs b ofs bytes Mnew Hm Hb Hst Hnew.
  apply (match_setN le M M' cs b ofs bytes Mnew Hm Hb); [| | exact Hnew].
  - intros blk. eapply Mem.storebytes_valid_block_1. exact Hst.
  - exact (Mem.storebytes_mem_contents _ _ _ _ _ Hst).
Qed.

(** [match_env] only depends on permissions and liveness. *)
Lemma match_env_same_perm : forall env M M' cs cs',
  match_env env M cs ->
  (forall blk q k p, Mem.perm M' blk q k p <-> Mem.perm M blk q k p) ->
  (forall b, cs_live cs' b = cs_live cs b) ->
  match_env env M' cs'.
Proof.
  intros env M M' cs cs' He Hp Hlv b Hb Hl q.
  rewrite Hlv in Hl. destruct (He b Hb Hl q) as (A & B & C & D).
  split; [| split; [| split]].
  - intros H. apply A. apply Hp. exact H.
  - intros H. apply B. apply Hp. exact H.
  - intros H. apply Hp. apply C. exact H.
  - intros H. apply Hp. apply D. exact H.
Qed.

Lemma match_env_storebytes : forall env M M' cs cs' blk ofs bytes,
  match_env env M cs -> Mem.storebytes M blk ofs bytes = Some M' ->
  (forall b, cs_live cs' b = cs_live cs b) ->
  match_env env M' cs'.
Proof.
  intros env M M' cs cs' blk ofs bytes He Hst Hlv.
  apply (match_env_same_perm env M M' cs cs' He); [| exact Hlv].
  intros blk' q k p. split.
  - intros H. eapply Mem.perm_storebytes_2; eassumption.
  - intros H. eapply Mem.perm_storebytes_1; eassumption.
Qed.

Lemma cword_of_Z_all_bits : forall le w x, cword_all_bits w (cword_of_Z le w x).
Proof. intros le w x k _. unfold cword_of_Z. eexists. reflexivity. Qed.

(** Reading a live base through the correspondence. *)
Lemma cs_read_contents : forall le M cs b o,
  match_cstate_le le M cs -> 0 < b ->
  forall k, cs_read cs b o k =
    mem_read_slice (mem_of_contents le (PMap.get (Z.to_pos b) (Mem.mem_contents M))) o k.
Proof.
  intros le M cs b o [_ Hc] Hb k. unfold cs_read, mem_read_slice. apply Hc. exact Hb.
Qed.

(** Core load lemma: an all-[Byte] range read through any location that
    contains the accessed bits. *)
Lemma find_core : forall le (cb : bool) env st loc cs M b ofs n bl,
  (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> match_cstate_le le M cs -> 0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
  valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n) ->
  proj_bytes (Mem.getN n ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M))) = Some bl ->
  gamma_v le (8 * Z.of_nat n) (LmapModel.m_find_indeterminate env le cb st loc)
    (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)) /\
  gamma_v le (8 * Z.of_nat n) (LmapModel.m_find env le cb st loc)
    (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)).
Proof.
  intros le cb env st loc cs M b ofs n bl Hn He Hw Hwl Hg Hm Hb Hl Hgl Hsz Hva Hproj.
  pose proof (mem_of_contents_getN_decode_int le n ofs _ bl Hproj) as Hslice.
  assert (Heq : cword_eq_on (8 * Z.of_nat n) (cs_read cs b (8 * ofs))
                  (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl))).
  { intros k Hk. rewrite (cs_read_contents le M cs b (8 * ofs) Hm Hb k). apply Hslice. exact Hk. }
  assert (Hall : cword_all_bits (8 * Z.of_nat n) (cs_read cs b (8 * ofs))).
  { intros k Hk. rewrite (Heq k Hk). unfold cword_of_Z. eexists. reflexivity. }
  split.
  - pose proof (LmapModel.m_find_indeterminate_sound env le cb st loc cs b (8 * ofs)
                  (8 * Z.of_nat n) He Hw Hwl Hg Hgl ltac:(lia) Hl Hsz Hva) as H.
    destruct cb.
    + apply (gamma_v_conflated_all_bits le _ _ _ Hall) in H.
      eapply gamma_v_eq_on; [exact Heq | exact H].
    + eapply gamma_v_eq_on; [exact Heq | exact H].
  - pose proof (LmapModel.m_find_sound env le cb st loc cs b (8 * ofs) (8 * Z.of_nat n)
                  He Hw Hwl Hg Hgl ltac:(lia) Hl Hsz Hva Hall) as H.
    eapply gamma_v_eq_on; [exact Heq | exact H].
Qed.

Lemma loadbytes_contents : forall M blk ofs len vl,
  Mem.loadbytes M blk ofs len = Some vl ->
  Mem.range_perm M blk ofs (ofs + len) Cur Readable /\
  vl = Mem.getN (Z.to_nat len) ofs (PMap.get blk (Mem.mem_contents M)).
Proof.
  intros M blk ofs len vl H. unfold Mem.loadbytes in H.
  destruct (Mem.range_perm_dec M blk ofs (ofs + len) Cur Readable) as [Hp |]; [| discriminate].
  inversion H; subst vl. split; [exact Hp | reflexivity].
Qed.

Lemma has_uninit_transport : forall w cw1 cw2,
  (forall k, cw1 k = cw2 k) -> cword_has_uninit w cw2 -> cword_has_uninit w cw1.
Proof. intros w cw1 cw2 E [k [Hk Hu]]. exists k. split; [exact Hk |]. rewrite E. exact Hu. Qed.

Lemma has_esc_transport : forall w cw1 cw2,
  (forall k, cw1 k = cw2 k) -> cword_has_esc w cw2 -> cword_has_esc w cw1.
Proof. intros w cw1 cw2 E [k [Hk Hu]]. exists k. split; [exact Hk |]. rewrite E. exact Hu. Qed.

Lemma alloc_contents : forall M lo hi M' blk,
  Mem.alloc M lo hi = (M', blk) ->
  Mem.mem_contents M' = PMap.set blk (ZMap.init Undef) (Mem.mem_contents M).
Proof.
  intros M lo hi M' blk H. unfold Mem.alloc in H. injection H as HM Hb.
  subst M' blk. reflexivity.
Qed.

Lemma free_contents : forall M blk lo hi M',
  Mem.free M blk lo hi = Some M' -> Mem.mem_contents M' = Mem.mem_contents M.
Proof.
  intros M blk lo hi M' H. rewrite (Mem.free_result _ _ _ _ _ H). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: [Mem.alloc] -> [m_add_base] (fresh, uninitialized block)       *)
(** ========================================================================= *)

Definition cs_alloc (le : bool) (cs : cstate) (b : base_id) : cstate :=
  cs_set_live (cs_set_mem cs b (mem_of_contents le (ZMap.init Undef))) b true.

Lemma gamma_base_fresh : forall le bi n,
  0 <= n ->
  gamma_base le bi (Value (om_create_isotropic (8 * n) vou_uninitialized)) true
    (mem_of_contents le (ZMap.init Undef)).
Proof.
  intros le bi n Hn. unfold gamma_base.
  destruct (bi_validity bi); try exact I;
    (split; [intros _; reflexivity |
             intros _; eexists; split; [reflexivity | apply compcert_empty_contents_sound; exact Hn]]).
Qed.

Theorem compcert_alloc_m_add_base_sound : forall le env st cs M M' blk b n,
  b = Z.pos blk -> 0 <= n -> wf_model env st ->
  gamma_model env le st cs -> match_cstate_le le M cs ->
  Mem.alloc M 0 n = (M', blk) ->
  let cs' := cs_alloc le cs b in
  cs_live cs b = false /\
  cs_live cs' b = true /\
  LmapModel.cs_agree_except cs cs' b /\
  match_cstate_le le M' cs' /\
  gamma_model env le
    (LmapModel.m_add_base b (om_create_isotropic (8 * n) vou_uninitialized) st) cs'.
Proof.
  intros le env st cs M M' blk b n Hbe Hn Hw Hg [Hv Hc] Hal cs'.
  assert (Hb : 0 < b) by (rewrite Hbe; lia).
  assert (Hblk : Z.to_pos b = blk) by (rewrite Hbe; reflexivity).
  assert (Hdead : cs_live cs b = false).
  { destruct (cs_live cs b) eqn:E; [| reflexivity]. exfalso.
    apply (Mem.fresh_block_alloc _ _ _ _ _ Hal). rewrite <- Hblk. apply Hv; assumption. }
  assert (Hagree : LmapModel.cs_agree_except cs cs' b) by apply cs_agree_set_live_mem.
  assert (Hlive : cs_live cs' b = true)
    by (unfold cs', cs_alloc, cs_set_live; cbn [cs_live]; rewrite Z.eqb_refl; reflexivity).
  assert (Hmem : cs_mem cs' b = mem_of_contents le (ZMap.init Undef))
    by (unfold cs', cs_alloc, cs_set_live, cs_set_mem; cbn [cs_mem]; rewrite Z.eqb_refl;
        reflexivity).
  split; [exact Hdead |]. split; [exact Hlive |].
  split; [exact Hagree |]. split.
  - split.
    + intros b' Hb' Hl. destruct (Z.eqb_spec b' b) as [E | E].
      * subst b'. rewrite Hblk. eapply Mem.valid_new_block. exact Hal.
      * destruct (Hagree b' E) as [El _]. rewrite El in Hl.
        eapply Mem.valid_block_alloc; [exact Hal |]. apply Hv; assumption.
    + intros b' Hb' p. rewrite (alloc_contents _ _ _ _ _ Hal).
      destruct (Z.eqb_spec b' b) as [E | E].
      * subst b'. rewrite Hmem, Hblk, PMap.gss. reflexivity.
      * destruct (Hagree b' E) as [_ Em]. rewrite Em.
        rewrite PMap.gso by (rewrite <- Hblk; apply to_pos_neq; assumption).
        apply Hc. exact Hb'.
  - eapply LmapModel.m_add_base_sound; [exact Hw | exact Hg | exact Hagree |].
    rewrite Hlive, Hmem. apply gamma_base_fresh. exact Hn.
Qed.

Theorem compcert_alloc_m_add_base_wf : forall env st blk n,
  0 <= n -> wf_model env st ->
  size_from_validity (bi_validity (env (Z.pos blk))) = Value (8 * n) ->
  wf_model env (LmapModel.m_add_base (Z.pos blk) (om_create_isotropic (8 * n) vou_uninitialized) st).
Proof.
  intros env st blk n Hn Hw Hsz. apply LmapModel.m_add_base_wf; [exact Hw |].
  split; [lia |]. split; [apply om_create_isotropic_wf; apply vou_uninitialized_wf |].
  rewrite Hsz. f_equal. unfold om_create_isotropic, om_size.
  destruct (Z.leb_spec (8 * n) 0); cbn [om_last_hi sl_hi]; lia.
Qed.

Theorem compcert_alloc_match_env : forall le env cs M M' blk n,
  0 < n -> wf_env env -> match_env env M cs ->
  validity_bounds (bi_validity (env (Z.pos blk))) = Some (0, 8 * n - 1) ->
  bi_read_only (env (Z.pos blk)) = false ->
  Mem.alloc M 0 n = (M', blk) ->
  match_env env M' (cs_alloc le cs (Z.pos blk)).
Proof.
  intros le env cs M M' blk n Hn Henv He Hbd Hro Hal b' Hb' Hl q.
  unfold cs_alloc in Hl. simpl in Hl.
  destruct (Z.eqb_spec b' (Z.pos blk)) as [E | E].
  - subst b'. change (Z.to_pos (Z.pos blk)) with blk.
    assert (Hin : forall p, Mem.perm M' blk q Cur p -> 0 <= q < n).
    { intros p Hp. apply Mem.perm_alloc_inv with (1 := Hal) in Hp.
      destruct (eq_block blk blk) as [_ | Hne]; [exact Hp | contradiction]. }
    assert (Hperm : forall ak p, (ak = AKRead \/ ak = AKWrite) ->
              LocationsSpec.surely_valid env ak 8 (Z.pos blk) (8 * q) -> Mem.perm M' blk q Cur p).
    { intros ak p Hak Hs. apply surely_valid_rw_in in Hs; [| exact Hak].
      destruct (Henv (Z.pos blk) ltac:(lia)) as [Hwv _].
      destruct (surely_in_bounds ak _ _ Hak Hwv Hs) as (lo & hi & Eb & H1 & H2).
      assert (Elo : lo = 0) by congruence. assert (Ehi : hi = 8 * n - 1) by congruence.
      subst lo hi.
      eapply Mem.perm_implies; [apply (Mem.perm_alloc_2 _ _ _ _ _ Hal); lia | constructor]. }
    split; [| split; [| split]].
    + intros Hp. apply Hin in Hp. unfold valid_access, env_validity. rewrite Hbd. lia.
    + intros _. exact Hro.
    + apply Hperm. left. reflexivity.
    + apply Hperm. right. reflexivity.
  - assert (Hne : Z.to_pos b' <> blk)
      by (change blk with (Z.to_pos (Z.pos blk)); apply to_pos_neq; [lia | exact Hb' | exact E]).
    destruct (He b' Hb' Hl q) as (A & B & C & D).
    assert (Hback : forall p, Mem.perm M' (Z.to_pos b') q Cur p -> Mem.perm M (Z.to_pos b') q Cur p).
    { intros p Hp. apply Mem.perm_alloc_inv with (1 := Hal) in Hp.
      destruct (eq_block (Z.to_pos b') blk) as [Eq | _]; [contradiction | exact Hp]. }
    split; [| split; [| split]].
    + intros Hp. apply A. apply Hback. exact Hp.
    + intros Hp. apply B. apply Hback. exact Hp.
    + intros Hs. eapply Mem.perm_alloc_1; [exact Hal | apply C; exact Hs].
    + intros Hs. eapply Mem.perm_alloc_1; [exact Hal | apply D; exact Hs].
Qed.

(** ========================================================================= *)
(** Section 4: [Mem.free] -> [m_remove_base] (the freed base becomes dead)    *)
(** ========================================================================= *)

Theorem compcert_free_m_remove_base_sound : forall le env st cs M M' b lo hi,
  0 < b -> bi_kind (env b) = BKAllocated -> wf_model env st ->
  gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
  Mem.free M (Z.to_pos b) lo hi = Some M' ->
  let cs' := cs_set_live cs b false in
  cs_live cs' b = false /\
  LmapModel.cs_agree_except cs cs' b /\
  match_cstate_le le M' cs' /\ match_env env M' cs' /\
  gamma_model env le (LmapModel.m_remove_base b st) cs'.
Proof.
  intros le env st cs M M' b lo hi Hb Hk Hw Hg [Hv Hc] He Hfr cs'.
  assert (Hagree : LmapModel.cs_agree_except cs cs' b) by apply cs_agree_set_live.
  split; [unfold cs'; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [exact Hagree |]. split; [| split].
  - split.
    + intros b' Hb' Hl. unfold cs' in Hl. simpl in Hl.
      destruct (Z.eqb_spec b' b); [discriminate |].
      eapply Mem.valid_block_free_1; [exact Hfr |]. apply Hv; assumption.
    + intros b' Hb' p. unfold cs'. simpl. rewrite (free_contents _ _ _ _ _ Hfr).
      apply Hc. exact Hb'.
  - intros b' Hb' Hl q. unfold cs' in Hl. simpl in Hl.
    destruct (Z.eqb_spec b' b) as [E | E]; [discriminate |].
    assert (Hne : Z.to_pos b' <> Z.to_pos b) by (apply to_pos_neq; assumption).
    destruct (He b' Hb' Hl q) as (A & B & C & D).
    split; [| split; [| split]].
    + intros Hp. apply A. eapply Mem.perm_free_3; eassumption.
    + intros Hp. apply B. eapply Mem.perm_free_3; eassumption.
    + intros Hs. eapply Mem.perm_free_1; [exact Hfr | left; exact Hne | apply C; exact Hs].
    + intros Hs. eapply Mem.perm_free_1; [exact Hfr | left; exact Hne | apply D; exact Hs].
  - eapply LmapModel.m_remove_base_sound; [exact Hw | exact Hg | exact Hagree |].
    unfold cs'. simpl. rewrite Z.eqb_refl. unfold gamma_base.
    destruct (bi_validity (env b)); try exact I;
      (split; [intros H; contradiction | intros H; discriminate]).
Qed.

(** ========================================================================= *)
(** Section 5: [Mem.storebytes] / [Mem.store] -> [m_add_binding]              *)
(** ========================================================================= *)

(** Core of every integer write: the effect of the write on [M] is given
    through its observable consequences only. *)
Lemma write_core :
  forall le env exact st loc v cs M M' b ofs n x,
    (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
    gamma_vou_val v (CV_int x) ->
    Mem.range_perm M (Z.to_pos b) ofs (ofs + Z.of_nat n) Cur Writable ->
    (forall blk, Mem.valid_block M blk -> Mem.valid_block M' blk) ->
    (forall blk q k p, Mem.perm M' blk q k p <-> Mem.perm M blk q k p) ->
    Mem.mem_contents M' =
      PMap.set (Z.to_pos b)
        (Mem.setN (inj_bytes (encode_int_le le n x)) ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M)))
        (Mem.mem_contents M) ->
    let cs' := cs_write cs b (8 * ofs) (8 * Z.of_nat n) (cword_of_Z le (8 * Z.of_nat n) x) in
    LmapModel.cs_agree_except cs cs' b /\
    match_cstate_le le M' cs' /\ match_env env M' cs' /\
    gamma_model env le (LmapModel.m_add_binding env le exact st loc v) cs'.
Proof.
  intros le env exact st loc v cs M M' b ofs n x
    Hn He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hperm Hval Hpm Hcont cs'.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n)).
  { apply (range_perm_valid_access env M cs b ofs (Z.of_nat n) Hme Hb Hl ltac:(lia)).
    apply range_perm_w_r. exact Hperm. }
  split; [apply LmapModel.cs_set_mem_agree |]. split; [| split].
  - apply (match_setN le M M' cs b ofs _ _ Hm Hb Hval Hcont).
    intros p. rewrite mem_of_contents_setN_encode_int. unfold mem_write_slice.
    destruct ((8 * ofs <=? p) && (p <? 8 * ofs + 8 * Z.of_nat n)); [reflexivity |].
    apply (proj2 Hm). exact Hb.
  - apply (match_env_same_perm env M M' cs cs' Hme Hpm). intros; reflexivity.
  - apply LmapModel.m_add_binding_sound; try assumption; [lia | |].
    + apply gamma_vou_val_to_gamma_v; [lia | exact Hvx].
    + apply cword_of_Z_all_bits.
Qed.

Theorem compcert_storebytes_m_add_binding_endian_sound :
  forall le env exact st loc v cs M M' b ofs n x,
    (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
    gamma_vou_val v (CV_int x) ->
    Mem.storebytes M (Z.to_pos b) ofs (inj_bytes (encode_int_le le n x)) = Some M' ->
    let cs' := cs_write cs b (8 * ofs) (8 * Z.of_nat n) (cword_of_Z le (8 * Z.of_nat n) x) in
    LmapModel.cs_agree_except cs cs' b /\
    match_cstate_le le M' cs' /\ match_env env M' cs' /\
    gamma_model env le (LmapModel.m_add_binding env le exact st loc v) cs'.
Proof.
  intros le env exact st loc v cs M M' b ofs n x
    Hn He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hst.
  assert (Hlen : length (inj_bytes (encode_int_le le n x)) = n)
    by (rewrite length_inj_bytes; apply encode_int_le_length).
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Hst) as Hperm. rewrite Hlen in Hperm.
  apply (write_core le env exact st loc v cs M M' b ofs n x
           Hn He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hperm).
  - intros blk. eapply Mem.storebytes_valid_block_1. exact Hst.
  - intros blk q k p. split.
    + intros H. eapply Mem.perm_storebytes_2; eassumption.
    + intros H. eapply Mem.perm_storebytes_1; eassumption.
  - exact (Mem.storebytes_mem_contents _ _ _ _ _ Hst).
Qed.

Lemma store_write_facts : forall chunk M M' blk ofs v,
  Mem.store chunk M blk ofs v = Some M' ->
  Mem.range_perm M blk ofs (ofs + size_chunk chunk) Cur Writable /\
  (forall blk', Mem.valid_block M blk' -> Mem.valid_block M' blk') /\
  (forall blk' q k p, Mem.perm M' blk' q k p <-> Mem.perm M blk' q k p) /\
  Mem.mem_contents M' =
    PMap.set blk (Mem.setN (encode_val chunk v) ofs (PMap.get blk (Mem.mem_contents M)))
      (Mem.mem_contents M).
Proof.
  intros chunk M M' blk ofs v Hst.
  split; [exact (proj1 (Mem.store_valid_access_3 _ _ _ _ _ _ Hst)) |].
  split; [intros blk'; eapply Mem.store_valid_block_1; exact Hst |].
  split; [| exact (Mem.store_mem_contents _ _ _ _ _ _ Hst)].
  intros blk' q k p. split.
  - intros H. eapply Mem.perm_store_2; eassumption.
  - intros H. eapply Mem.perm_store_1; eassumption.
Qed.

Lemma encode_val_int_chunk : forall chunk i,
  (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
   chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
  encode_val chunk (Vint i) =
  inj_bytes (encode_int_le cc_le (size_chunk_nat chunk) (Int.unsigned i)).
Proof.
  intros chunk i Hchunk.
  destruct Hchunk as [-> | [-> | [-> | [-> | [-> | ->]]]]]; rewrite encode_int_le_cc; reflexivity.
Qed.

Theorem compcert_store_m_add_binding_sound :
  forall env exact st loc v cs M M' b ofs chunk i,
    (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
     chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
    wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (size_chunk_bits chunk) ->
    gamma_vou_val v (CV_int (Int.unsigned i)) ->
    Mem.store chunk M (Z.to_pos b) ofs (Vint i) = Some M' ->
    let cs' := cs_write cs b (8 * ofs) (size_chunk_bits chunk)
                 (cword_of_Z cc_le (size_chunk_bits chunk) (Int.unsigned i)) in
    LmapModel.cs_agree_except cs cs' b /\
    match_cstate M' cs' /\ match_env env M' cs' /\
    gamma_model env cc_le (LmapModel.m_add_binding env cc_le exact st loc v) cs'.
Proof.
  intros env exact st loc v cs M M' b ofs chunk i Hchunk
    He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hst cs'.
  destruct (store_write_facts _ _ _ _ _ _ Hst) as (Hperm & Hval & Hpm & Hcont).
  rewrite (encode_val_int_chunk chunk i Hchunk) in Hcont.
  rewrite size_chunk_conv in Hperm.
  assert (Hpos : (0 < size_chunk_nat chunk)%nat)
    by (destruct (size_chunk_nat_pos chunk) as [k Hk]; lia).
  unfold cs'. rewrite size_chunk_bits_nat in Hsz |- *.
  exact (write_core cc_le env exact st loc v cs M M' b ofs (size_chunk_nat chunk) (Int.unsigned i)
           Hpos He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hperm Hval Hpm Hcont).
Qed.

Theorem compcert_store_int64_m_add_binding_sound :
  forall env exact st loc v cs M M' b ofs i,
    wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 64 ->
    gamma_vou_val v (CV_int (Int64.unsigned i)) ->
    Mem.store Mint64 M (Z.to_pos b) ofs (Vlong i) = Some M' ->
    let cs' := cs_write cs b (8 * ofs) 64 (cword_of_Z cc_le 64 (Int64.unsigned i)) in
    LmapModel.cs_agree_except cs cs' b /\
    match_cstate M' cs' /\ match_env env M' cs' /\
    gamma_model env cc_le (LmapModel.m_add_binding env cc_le exact st loc v) cs'.
Proof.
  intros env exact st loc v cs M M' b ofs i
    He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hst cs'.
  destruct (store_write_facts _ _ _ _ _ _ Hst) as (Hperm & Hval & Hpm & Hcont).
  assert (Henc : encode_val Mint64 (Vlong i) =
                 inj_bytes (encode_int_le cc_le 8%nat (Int64.unsigned i)))
    by (rewrite encode_int_le_cc; reflexivity).
  rewrite Henc in Hcont.
  exact (write_core cc_le env exact st loc v cs M M' b ofs 8%nat (Int64.unsigned i)
           ltac:(lia) He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl Hsz Hvx Hperm Hval Hpm Hcont).
Qed.

(** Single-base address [ABMap [(b, offsets)]] with [8 * ofs] in [offsets],
    strong ([exact = true]) and weak ([exact = false]) updates alike. *)
Theorem compcert_store_single_base_sound :
  forall env exact st offsets v cs M M' b ofs chunk i,
    (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
     chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
    wf_env env -> wf_model env st -> wf_ival_in offsets -> offsets <> IBot -> wf_vou v ->
    gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_ival_in offsets (8 * ofs) ->
    gamma_vou_val v (CV_int (Int.unsigned i)) ->
    Mem.store chunk M (Z.to_pos b) ofs (Vint i) = Some M' ->
    let loc := mk_loc (ABMap [(b, offsets)]) (SValue (size_chunk_bits chunk)) in
    let cs' := cs_write cs b (8 * ofs) (size_chunk_bits chunk)
                 (cword_of_Z cc_le (size_chunk_bits chunk) (Int.unsigned i)) in
    match_cstate M' cs' /\ match_env env M' cs' /\
    gamma_model env cc_le (LmapModel.m_add_binding env cc_le exact st loc v) cs'.
Proof.
  intros env exact st offsets v cs M M' b ofs chunk i Hchunk
    He Hw Hwo Hnb Hwv Hg Hm Hme Hb Hl Hgo Hvx Hst loc cs'.
  assert (Hwl : wf_loc loc).
  { split; [| simpl; pose proof (size_chunk_bits_pos chunk); lia].
    split; [exact I |]. constructor; [| constructor]. simpl. split; [lia | split; assumption]. }
  assert (Hgl : gamma_loc loc b (8 * ofs)).
  { unfold gamma_loc, loc. simpl. exists offsets. rewrite Z.eqb_refl. split; [reflexivity | exact Hgo]. }
  destruct (compcert_store_m_add_binding_sound env exact st loc v cs M M' b ofs chunk i Hchunk
              He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl eq_refl Hvx Hst) as (_ & H1 & H2 & H3).
  split; [exact H1 | split; [exact H2 | exact H3]].
Qed.

(** Multi-base address: a write through [ABMap [(b1, iv1); (b2, iv2)]] that
    concretely hits [b1] leaves every bit of [b2] unchanged, and the
    abstract result (strong or weak) still describes the new state. *)
Theorem compcert_store_two_bases_other_unchanged :
  forall env exact st b1 iv1 b2 iv2 v cs M M' ofs chunk i,
    (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
     chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
    wf_env env -> wf_model env st -> wf_vou v ->
    wf_loc (mk_loc (ABMap [(b1, iv1); (b2, iv2)]) (SValue (size_chunk_bits chunk))) ->
    gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
    0 < b1 -> cs_live cs b1 = true ->
    gamma_ival_in iv1 (8 * ofs) ->
    gamma_vou_val v (CV_int (Int.unsigned i)) ->
    Mem.store chunk M (Z.to_pos b1) ofs (Vint i) = Some M' ->
    let loc := mk_loc (ABMap [(b1, iv1); (b2, iv2)]) (SValue (size_chunk_bits chunk)) in
    let cs' := cs_write cs b1 (8 * ofs) (size_chunk_bits chunk)
                 (cword_of_Z cc_le (size_chunk_bits chunk) (Int.unsigned i)) in
    (forall p, cs_mem cs' b2 p = cs_mem cs b2 p) /\
    match_cstate M' cs' /\ match_env env M' cs' /\
    gamma_model env cc_le (LmapModel.m_add_binding env cc_le exact st loc v) cs'.
Proof.
  intros env exact st b1 iv1 b2 iv2 v cs M M' ofs chunk i Hchunk
    He Hw Hwv Hwl Hg Hm Hme Hb Hl Hgo Hvx Hst loc cs'.
  assert (Hlt : b1 < b2).
  { destruct Hwl as [[Hs _] _]. unfold sorted_keys in Hs.
    cbn [map fst CvalTypes.sorted_strict] in Hs. exact (proj1 Hs). }
  assert (Hgl : gamma_loc loc b1 (8 * ofs)).
  { unfold gamma_loc, loc. simpl. exists iv1. rewrite Z.eqb_refl. split; [reflexivity | exact Hgo]. }
  destruct (compcert_store_m_add_binding_sound env exact st loc v cs M M' b1 ofs chunk i Hchunk
              He Hw Hwl Hwv Hg Hm Hme Hb Hl Hgl eq_refl Hvx Hst) as (Ha & H1 & H2 & H3).
  split; [| split; [exact H1 | split; [exact H2 | exact H3]]].
  intros p. assert (Hne : b2 <> b1) by lia.
  destruct (Ha b2 Hne) as [_ Hmem]. apply Hmem.
Qed.

(** ========================================================================= *)
(** Section 6: [Mem.loadbytes] -> [m_find_indeterminate] / [m_find]          *)
(** ========================================================================= *)

Theorem compcert_loadbytes_m_find_endian_sound :
  forall le (cb : bool) env st loc cs M b ofs n vl bl,
    (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
    Mem.loadbytes M (Z.to_pos b) ofs (Z.of_nat n) = Some vl ->
    proj_bytes vl = Some bl ->
    gamma_v le (8 * Z.of_nat n) (LmapModel.m_find_indeterminate env le cb st loc)
      (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)) /\
    gamma_v le (8 * Z.of_nat n) (LmapModel.m_find env le cb st loc)
      (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)) /\
    (exists x, gamma_vou_val (LmapModel.m_find_indeterminate env le cb st loc) (CV_int x) /\
       forall k, 0 <= k < 8 * Z.of_nat n -> Z.testbit x k = Z.testbit (decode_int_le le bl) k) /\
    (exists x, gamma_vou_val (LmapModel.m_find env le cb st loc) (CV_int x) /\
       forall k, 0 <= k < 8 * Z.of_nat n -> Z.testbit x k = Z.testbit (decode_int_le le bl) k).
Proof.
  intros le cb env st loc cs M b ofs n vl bl Hn He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hlb Hproj.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hperm Hvl].
  rewrite Nat2Z.id in Hvl. subst vl.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n))
    by (apply (range_perm_valid_access env M cs b ofs (Z.of_nat n)); try assumption; lia).
  destruct (find_core le cb env st loc cs M b ofs n bl Hn He Hw Hwl Hg Hm Hb Hl Hgl Hsz Hva Hproj)
    as [H1 H2].
  split; [exact H1 |]. split; [exact H2 |]. split.
  - apply (gamma_v_cword_of_Z_exists_same_bits le); [lia | exact H1].
  - apply (gamma_v_cword_of_Z_exists_same_bits le); [lia | exact H2].
Qed.

(** An [Undef] byte in the accessed range sets the uninitialized flag. *)
Theorem compcert_loadbytes_undef_flag_sound :
  forall le (cb : bool) env st loc cs M b ofs n vl j,
    (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
    Mem.loadbytes M (Z.to_pos b) ofs (Z.of_nat n) = Some vl ->
    0 <= j < Z.of_nat n ->
    ZMap.get (ofs + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M)) = Undef ->
    proj_bytes vl = None /\
    v_init (vou_flags (LmapModel.m_find_indeterminate env le cb st loc)) = false.
Proof.
  intros le cb env st loc cs M b ofs n vl j Hn He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hlb Hj Hu.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hperm Hvl].
  rewrite Nat2Z.id in Hvl. subst vl.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n))
    by (apply (range_perm_valid_access env M cs b ofs (Z.of_nat n)); try assumption; lia).
  split.
  - apply proj_bytes_None_of_in_undef. rewrite <- Hu. apply getN_in_at. exact Hj.
  - assert (Hhas : cword_has_uninit (8 * Z.of_nat n) (cs_read cs b (8 * ofs))).
    { eapply has_uninit_transport; [exact (cs_read_contents le M cs b (8 * ofs) Hm Hb) |].
      eapply mem_of_contents_undef_cword; [exact Hj | exact Hu]. }
    pose proof (LmapModel.m_find_indeterminate_sound env le cb st loc cs b (8 * ofs)
                  (8 * Z.of_nat n) He Hw Hwl Hg Hgl ltac:(lia) Hl Hsz Hva) as H.
    destruct cb.
    + eapply gamma_v_conflated_has_uninit_flag; [exact H | exact Hhas].
    + eapply gamma_v_has_uninit_flag; [exact H | exact Hhas].
Qed.

(** A [Fragment] byte (pointer fragment) in the accessed range sets the
    escaping flag. *)
Theorem compcert_loadbytes_fragment_flag_sound :
  forall le (cb : bool) env st loc cs M b ofs n vl j fv q idx,
    (0 < n)%nat -> wf_env env -> wf_model env st -> wf_loc loc ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (8 * Z.of_nat n) ->
    Mem.loadbytes M (Z.to_pos b) ofs (Z.of_nat n) = Some vl ->
    0 <= j < Z.of_nat n ->
    ZMap.get (ofs + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M)) = Fragment fv q idx ->
    proj_bytes vl = None /\
    v_esc (vou_flags (LmapModel.m_find_indeterminate env le cb st loc)) = true.
Proof.
  intros le cb env st loc cs M b ofs n vl j fv q idx
    Hn He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hlb Hj Hf.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hperm Hvl].
  rewrite Nat2Z.id in Hvl. subst vl.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n))
    by (apply (range_perm_valid_access env M cs b ofs (Z.of_nat n)); try assumption; lia).
  split.
  - eapply proj_bytes_None_of_in_fragment. rewrite <- Hf. apply getN_in_at. exact Hj.
  - assert (Hhas : cword_has_esc (8 * Z.of_nat n) (cs_read cs b (8 * ofs))).
    { eapply has_esc_transport; [exact (cs_read_contents le M cs b (8 * ofs) Hm Hb) |].
      eapply mem_of_contents_fragment_cword; [exact Hj | exact Hf]. }
    pose proof (LmapModel.m_find_indeterminate_sound env le cb st loc cs b (8 * ofs)
                  (8 * Z.of_nat n) He Hw Hwl Hg Hgl ltac:(lia) Hl Hsz Hva) as H.
    destruct cb.
    + eapply gamma_v_conflated_has_esc_flag; [exact H | exact Hhas].
    + eapply gamma_v_has_esc_flag; [exact H | exact Hhas].
Qed.

(** ========================================================================= *)
(** Section 7: [Mem.load] per-chunk corollaries (may use the 4 Reals axioms) *)
(** ========================================================================= *)

Lemma load_core : forall (cb : bool) env st loc cs M b ofs chunk bl,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue (size_chunk_bits chunk) ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + size_chunk chunk) Cur Readable ->
  proj_bytes (Mem.getN (size_chunk_nat chunk) ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M)))
    = Some bl ->
  (exists x, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int x) /\
     forall k, 0 <= k < size_chunk_bits chunk -> Z.testbit x k = Z.testbit (decode_int bl) k) /\
  (exists x, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int x) /\
     forall k, 0 <= k < size_chunk_bits chunk -> Z.testbit x k = Z.testbit (decode_int bl) k).
Proof.
  intros cb env st loc cs M b ofs chunk bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hperm Hproj.
  assert (Hpos : (0 < size_chunk_nat chunk)%nat)
    by (destruct (size_chunk_nat_pos chunk) as [k Hk]; lia).
  rewrite size_chunk_bits_nat in Hsz |- *.
  rewrite size_chunk_conv in Hperm.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat (size_chunk_nat chunk)))
    by (apply (range_perm_valid_access env M cs b ofs); try assumption; lia).
  destruct (find_core cc_le cb env st loc cs M b ofs (size_chunk_nat chunk) bl Hpos
              He Hw Hwl Hg Hm Hb Hl Hgl Hsz Hva Hproj) as [H1 H2].
  split.
  - destruct (gamma_v_cword_of_Z_exists_same_bits cc_le (8 * Z.of_nat (size_chunk_nat chunk)) _ _ ltac:(lia) H1) as [x [Hx Hbits]].
    exists x. split; [exact Hx |]. intros k Hk. rewrite Hbits by exact Hk.
    rewrite decode_int_le_cc. reflexivity.
  - destruct (gamma_v_cword_of_Z_exists_same_bits cc_le (8 * Z.of_nat (size_chunk_nat chunk)) _ _ ltac:(lia) H2) as [x [Hx Hbits]].
    exists x. split; [exact Hx |]. intros k Hk. rewrite Hbits by exact Hk.
    rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem compcert_load_int32_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 32 ->
  Mem.load Mint32 M (Z.to_pos b) ofs = Some (Vint i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.repr n = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\ Int.repr n = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mint32 M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (load_core cb env st loc cs M b ofs Mint32 bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int_repr_eq_of_bits. intros k Hk. apply B1.
    unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_repr_eq_of_bits. intros k Hk. apply B2.
    unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_int64_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 64 ->
  no_fragments (Mem.getN 8%nat ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M))) ->
  Mem.load Mint64 M (Z.to_pos b) ofs = Some (Vlong i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int64.repr n = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\ Int64.repr n = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hnf Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int64_proj_bytes M (Z.to_pos b) ofs i Hnf Hld) as [bl [Hproj Hdec]].
  subst i.
  destruct (load_core cb env st loc cs M b ofs Mint64 bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int64_repr_eq_of_bits. intros k Hk. apply B1.
    unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int64_repr_eq_of_bits. intros k Hk. apply B2.
    unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_int8unsigned_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 8 ->
  Mem.load Mint8unsigned M (Z.to_pos b) ofs = Some (Vint i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 8 (Int.repr n) = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 8 (Int.repr n) = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mint8unsigned M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (load_core cb env st loc cs M b ofs Mint8unsigned bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B1. unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B2. unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_int8signed_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 8 ->
  Mem.load Mint8signed M (Z.to_pos b) ofs = Some (Vint i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.sign_ext 8 (Int.repr n) = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\
     Int.sign_ext 8 (Int.repr n) = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mint8signed M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (load_core cb env st loc cs M b ofs Mint8signed bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int_sign_ext_eq_of_bits; [lia |].
    intros k Hk. apply B1. unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_sign_ext_eq_of_bits; [lia |].
    intros k Hk. apply B2. unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_int16unsigned_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 16 ->
  Mem.load Mint16unsigned M (Z.to_pos b) ofs = Some (Vint i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 16 (Int.repr n) = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 16 (Int.repr n) = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mint16unsigned M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (load_core cb env st loc cs M b ofs Mint16unsigned bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B1. unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B2. unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_int16signed_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 16 ->
  Mem.load Mint16signed M (Z.to_pos b) ofs = Some (Vint i) ->
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.sign_ext 16 (Int.repr n) = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\
     Int.sign_ext 16 (Int.repr n) = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mint16signed M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (load_core cb env st loc cs M b ofs Mint16signed bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  split.
  - exists x1. split; [exact H1 |]. apply int_sign_ext_eq_of_bits; [lia |].
    intros k Hk. apply B1. unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_sign_ext_eq_of_bits; [lia |].
    intros k Hk. apply B2. unfold size_chunk_bits; simpl; lia.
Qed.

Theorem compcert_load_bool_m_find_sound : forall (cb : bool) env st loc cs M b ofs i,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) -> loc_size loc = SValue 8 ->
  Mem.load Mbool M (Z.to_pos b) ofs = Some (Vint i) ->
  (i = Int.zero \/ i = Int.one) /\
  (exists n, gamma_vou_val (LmapModel.m_find_indeterminate env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 8 (Int.repr n) = i) /\
  (exists n, gamma_vou_val (LmapModel.m_find env cc_le cb st loc) (CV_int n) /\
     Int.zero_ext 8 (Int.repr n) = i).
Proof.
  intros cb env st loc cs M b ofs i He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  destruct (mem_load_int_proj_bytes Mbool M (Z.to_pos b) ofs i ltac:(auto 10) Hld)
    as [bl [Hproj Hdec]].
  destruct (load_core cb env st loc cs M b ofs Mbool bl He Hw Hwl Hg Hm Hme Hb Hl Hgl Hsz
              Hperm Hproj) as [[x1 [H1 B1]] [x2 [H2 B2]]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec.
  unfold Val.norm_bool, Val.is_bool in Hdec.
  set (z8 := Int.zero_ext 8 (Int.repr (decode_int bl))) in *.
  assert (Hz : z8 = i /\ (i = Int.zero \/ i = Int.one)).
  { destruct (Val.eq (Vint z8) Vtrue) as [Hz1 | Hn1].
    - simpl in Hdec. injection Hdec as Hi. subst i.
      unfold Vtrue in Hz1. split; [reflexivity | right; congruence].
    - destruct (Val.eq (Vint z8) Vfalse) as [Hz0 | Hn0]; [| simpl in Hdec; discriminate].
      simpl in Hdec. injection Hdec as Hi. subst i.
      unfold Vfalse in Hz0. split; [reflexivity | left; congruence]. }
  destruct Hz as [Hz Hi]. split; [exact Hi |]. rewrite <- Hz. unfold z8.
  split.
  - exists x1. split; [exact H1 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B1. unfold size_chunk_bits; simpl; lia.
  - exists x2. split; [exact H2 |]. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. apply B2. unfold size_chunk_bits; simpl; lia.
Qed.

(** ========================================================================= *)
(** Section 8: [Mem.loadbytes] + [Mem.storebytes] (memcpy) ->                 *)
(**            [m_copy_offsetmap] + [m_paste_offsetmap]                       *)
(** ========================================================================= *)

Theorem compcert_memcpy_m_copy_paste_endian_sound :
  forall le env exact st src dst cs M M' bs bd os od n bytes,
    0 < n -> wf_env env -> wf_model env st -> wf_addr src -> wf_addr dst ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < bs -> 0 < bd -> cs_live cs bs = true -> cs_live cs bd = true ->
    gamma_addr src bs (8 * os) -> gamma_addr dst bd (8 * od) ->
    Mem.loadbytes M (Z.to_pos bs) os n = Some bytes ->
    Mem.storebytes M (Z.to_pos bd) od bytes = Some M' ->
    let cs' := cs_set_mem cs bd
                 (mem_write_slice (cs_mem cs bd) (8 * od) (8 * n)
                    (mem_read_slice (cs_mem cs bs) (8 * os))) in
    exists om,
      LmapModel.m_copy_offsetmap env le st src (8 * n) = Value om /\
      LmapModel.cs_agree_except cs cs' bd /\
      match_cstate_le le M' cs' /\ match_env env M' cs' /\
      gamma_model env le (LmapModel.m_paste_offsetmap env le exact st om dst (8 * n)) cs'.
Proof.
  intros le env exact st src dst cs M M' bs bd os od n bytes
    Hn He Hw Hws Hwd Hg Hm Hme Hbs Hbd Hls Hld Hgs Hgd Hlb Hsb cs'.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hps Hvl].
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Hsb) as Hpd.
  rewrite Hlen, Z2Nat.id in Hpd by lia.
  assert (Hvs : valid_access (env_validity env bs) (8 * os) (8 * n))
    by (apply (range_perm_valid_access env M cs bs os n); assumption).
  assert (Hvd : valid_access (env_validity env bd) (8 * od) (8 * n))
    by (apply (range_perm_valid_access env M cs bd od n); try assumption;
        apply range_perm_w_r; exact Hpd).
  destruct (LmapModel.m_memcpy_sound env le exact st src dst (8 * n) cs bs (8 * os) bd (8 * od)
              He Hw Hws Hwd Hg Hgs Hls Hvs Hgd Hld Hvd) as [om [Hc Hgp]].
  exists om. split; [exact Hc |]. split; [apply LmapModel.cs_set_mem_agree |].
  split; [| split; [| exact Hgp]].
  - apply (match_storebytes le M M' cs bd od bytes _ Hm Hbd Hsb).
    intros p. subst bytes. rewrite mem_of_contents_memcpy by lia.
    unfold mem_write_slice, mem_read_slice.
    destruct ((8 * od <=? p) && (p <? 8 * od + 8 * n)).
    + apply (proj2 Hm). exact Hbs.
    + apply (proj2 Hm). exact Hbd.
  - eapply match_env_storebytes; [exact Hme | exact Hsb | intros; reflexivity].
Qed.

(** Intra-block copy ([memmove]-like, same block for source and destination):
    the copied bits are read from the state before the write. *)
Theorem compcert_memcpy_intra_block_sound :
  forall le env exact st src dst cs M M' b os od n bytes,
    0 < n -> wf_env env -> wf_model env st -> wf_addr src -> wf_addr dst ->
    gamma_model env le st cs -> match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_addr src b (8 * os) -> gamma_addr dst b (8 * od) ->
    Mem.loadbytes M (Z.to_pos b) os n = Some bytes ->
    Mem.storebytes M (Z.to_pos b) od bytes = Some M' ->
    let cs' := cs_set_mem cs b
                 (mem_write_slice (cs_mem cs b) (8 * od) (8 * n)
                    (mem_read_slice (cs_mem cs b) (8 * os))) in
    exists om,
      LmapModel.m_copy_offsetmap env le st src (8 * n) = Value om /\
      match_cstate_le le M' cs' /\ match_env env M' cs' /\
      gamma_model env le (LmapModel.m_paste_offsetmap env le exact st om dst (8 * n)) cs'.
Proof.
  intros le env exact st src dst cs M M' b os od n bytes
    Hn He Hw Hws Hwd Hg Hm Hme Hb Hl Hgs Hgd Hlb Hsb cs'.
  destruct (compcert_memcpy_m_copy_paste_endian_sound le env exact st src dst cs M M' b b os od n
              bytes Hn He Hw Hws Hwd Hg Hm Hme Hb Hb Hl Hl Hgs Hgd Hlb Hsb)
    as (om & H1 & _ & H2 & H3 & H4).
  exists om. split; [exact H1 | split; [exact H2 | split; [exact H3 | exact H4]]].
Qed.

(** ========================================================================= *)
(** Section 9: [Mem.valid_access] / permissions -> location queries          *)
(** ========================================================================= *)

(** A CompCert-permitted range is possibly valid in the abstract sense. *)
Theorem compcert_range_perm_possibly_valid : forall env M cs b ofs n,
  match_env env M cs -> 0 < b -> cs_live cs b = true -> 0 < n ->
  (Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur Readable ->
   LocationsSpec.possibly_valid env AKRead (8 * n) b (8 * ofs)) /\
  (Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur Writable ->
   LocationsSpec.possibly_valid env AKWrite (8 * n) b (8 * ofs)).
Proof.
  intros env M cs b ofs n He Hb Hl Hn. split.
  - intros Hp. apply LocationsSpec.valid_access_possibly_valid; [| left; reflexivity].
    exact (range_perm_valid_access env M cs b ofs n He Hb Hl Hn Hp).
  - intros Hp. apply LocationsSpec.valid_access_possibly_valid.
    + exact (range_perm_valid_access env M cs b ofs n He Hb Hl Hn (range_perm_w_r _ _ _ _ Hp)).
    + right. split; [reflexivity |].
      destruct (He b Hb Hl ofs) as (_ & B & _ & _). apply B. apply Hp. lia.
Qed.

Theorem compcert_valid_access_possibly_valid : forall env M cs b ofs chunk,
  match_env env M cs -> 0 < b -> cs_live cs b = true ->
  (Mem.valid_access M chunk (Z.to_pos b) ofs Readable ->
   LocationsSpec.possibly_valid env AKRead (size_chunk_bits chunk) b (8 * ofs)) /\
  (Mem.valid_access M chunk (Z.to_pos b) ofs Writable ->
   LocationsSpec.possibly_valid env AKWrite (size_chunk_bits chunk) b (8 * ofs)).
Proof.
  intros env M cs b ofs chunk He Hb Hl. unfold size_chunk_bits.
  destruct (compcert_range_perm_possibly_valid env M cs b ofs (size_chunk chunk) He Hb Hl
              ltac:(pose proof (size_chunk_pos chunk); lia)) as [HR HW].
  split; intros [Hp _]; [apply HR | apply HW]; exact Hp.
Qed.

(** [loc_valid_part] keeps every CompCert-permitted access. *)
Theorem compcert_range_perm_loc_valid_part : forall env M cs ak bf l b ofs n,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> 0 < b -> cs_live cs b = true -> 0 < n ->
  wf_loc l -> gamma_loc l b (8 * ofs) -> loc_size l = SValue (8 * n) ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur
    (if LocationsSpec.is_write ak then Writable else Readable) ->
  gamma_loc (LocationsSpec.loc_valid_part env ak bf l) b (8 * ofs).
Proof.
  intros env M cs ak bf l b ofs n Hak He Hb Hl Hn Hwl Hgl Hsz Hp.
  apply LocationsSpec.loc_valid_part_sound; [exact Hwl | exact Hgl | |].
  - rewrite Hsz. cbn [LocationsSpec.proj_size].
    destruct (compcert_range_perm_possibly_valid env M cs b ofs n He Hb Hl Hn) as [HR HW].
    destruct Hak as [E | E]; subst ak; [apply HR | apply HW]; exact Hp.
  - intros _. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

(** A [loc_is_valid] location is CompCert-permitted on every base it
    designates. *)
Theorem compcert_loc_is_valid_range_perm : forall env M cs ak l b ofs n,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> wf_loc l -> LocationsSpec.loc_is_valid env ak l = true ->
  loc_size l = SValue (8 * n) -> 0 < n ->
  gamma_loc l b (8 * ofs) -> 0 < b -> cs_live cs b = true ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur
    (if LocationsSpec.is_write ak then Writable else Readable).
Proof.
  intros env M cs ak l b ofs n Hak He Hwl Hv Hsz Hn Hgl Hb Hl q Hq.
  pose proof (LocationsSpec.loc_is_valid_sound env ak l (8 * n) b (8 * ofs) Hwl Hv Hsz Hgl) as Hs.
  pose proof (surely_valid_bytes env ak b ofs n q Hak Hn Hs Hq) as Hs8.
  destruct (He b Hb Hl q) as (_ & _ & C & D).
  destruct Hak as [E | E]; subst ak; [apply C | apply D]; exact Hs8.
Qed.

Theorem compcert_loc_is_valid_valid_access : forall env M cs ak l b ofs chunk,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> wf_loc l -> LocationsSpec.loc_is_valid env ak l = true ->
  loc_size l = SValue (size_chunk_bits chunk) ->
  gamma_loc l b (8 * ofs) -> 0 < b -> cs_live cs b = true ->
  (align_chunk chunk | ofs) ->
  Mem.valid_access M chunk (Z.to_pos b) ofs
    (if LocationsSpec.is_write ak then Writable else Readable) /\
  (exists vl, Mem.loadbytes M (Z.to_pos b) ofs (size_chunk chunk) = Some vl) /\
  (ak = AKWrite -> forall v, exists M', Mem.store chunk M (Z.to_pos b) ofs v = Some M').
Proof.
  intros env M cs ak l b ofs chunk Hak He Hwl Hv Hsz Hgl Hb Hl Hal.
  assert (Hp : Mem.range_perm M (Z.to_pos b) ofs (ofs + size_chunk chunk) Cur
                 (if LocationsSpec.is_write ak then Writable else Readable))
    by exact (compcert_loc_is_valid_range_perm env M cs ak l b ofs (size_chunk chunk)
                Hak He Hwl Hv Hsz ltac:(pose proof (size_chunk_pos chunk); lia) Hgl Hb Hl).
  assert (HpR : Mem.range_perm M (Z.to_pos b) ofs (ofs + size_chunk chunk) Cur Readable)
    by (destruct Hak as [E | E]; subst ak; [exact Hp | apply range_perm_w_r; exact Hp]).
  split; [split; assumption |]. split.
  - apply Mem.range_perm_loadbytes. exact HpR.
  - intros E v. subst ak.
    destruct (Mem.valid_access_store M chunk (Z.to_pos b) ofs v (conj Hp Hal)) as [M' HM'].
    exists M'. exact HM'.
Qed.

(** Overlapping CompCert byte ranges make [loc_overlaps] true. *)
Theorem compcert_byte_overlap_loc_overlaps : forall partial l1 l2 b o1 o2 n1 n2,
  wf_loc l1 -> wf_loc l2 ->
  gamma_loc l1 b (8 * o1) -> gamma_loc l2 b (8 * o2) ->
  loc_size l1 = SValue (8 * n1) -> loc_size l2 = SValue (8 * n2) ->
  0 < n1 -> 0 < n2 -> o1 < o2 + n2 -> o2 < o1 + n1 ->
  (partial = true -> o1 <> o2 \/ n1 <> n2) ->
  LocationsSpec.loc_overlaps partial l1 l2 = true.
Proof.
  intros partial l1 l2 b o1 o2 n1 n2 Hw1 Hw2 G1 G2 S1 S2 Hn1 Hn2 H12 H21 Hp.
  apply (LocationsSpec.loc_overlaps_sound partial l1 l2 b (8 * o1) (8 * o2) Hw1 Hw2 G1 G2).
  intros m1 m2 E1 E2.
  assert (Em1 : m1 = 8 * n1) by congruence. assert (Em2 : m2 = 8 * n2) by congruence.
  subst m1 m2. split.
  - exists (8 * Z.max o1 o2). lia.
  - intros Hpt. destruct (Hp Hpt) as [H | H]; [left | right]; lia.
Qed.

(** Two zones that share a bit of a byte CompCert can read are reported as
    intersecting on valid bits. *)
Theorem compcert_shared_byte_z_valid_intersects : forall env M cs z1 z2 b q p,
  match_env env M cs -> 0 < b -> cs_live cs b = true ->
  wf_zone z1 -> wf_zone z2 ->
  Mem.perm M (Z.to_pos b) q Cur Readable ->
  8 * q <= p < 8 * q + 8 ->
  gamma_zone z1 b p -> gamma_zone z2 b p ->
  MemoryZone.z_valid_intersects env z1 z2 = true.
Proof.
  intros env M cs z1 z2 b q p He Hb Hl Hw1 Hw2 Hp Hpq G1 G2.
  apply MemoryZone.z_valid_intersects_sound; [exact Hw1 | exact Hw2 |].
  exists b, p. split; [| split; assumption].
  destruct (He b Hb Hl q) as (A & _ & _ & _). specialize (A Hp).
  unfold valid_access, env_validity in A. unfold MemoryZone.valid_bit.
  destruct (validity_bounds (bi_validity (env b))) as [[lo hi] |]; [| tauto].
  exists lo, hi. split; [reflexivity | lia].
Qed.

(** ========================================================================= *)
(** Section 7: Wave 2 CompCert 3.18 bridges (LocationsExt, LmapParam,         *)
(**            LmapBitwiseExt)                                                *)
(** ========================================================================= *)

(** [loc_valid_part_ext] keeps every CompCert-permitted byte range, including
    when offsets are represented as exact [IExtSet] small sets. *)
Theorem compcert_range_perm_loc_valid_part_ext : forall env M cs ak bf l b ofs n,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> 0 < b -> cs_live cs b = true -> 0 < n ->
  LocationsExt.wf_loc_ext l -> LocationsExt.gamma_loc_ext l b (8 * ofs) ->
  LocationsExt.loc_ext_size l = SValue (8 * n) ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur
    (if LocationsSpec.is_write ak then Writable else Readable) ->
  LocationsExt.gamma_loc_ext (LocationsExt.loc_valid_part_ext env ak bf l) b (8 * ofs).
Proof.
  intros env M cs ak bf l b ofs n Hak He Hb Hl Hn Hwl Hgl Hsz Hp.
  apply LocationsExt.loc_valid_part_ext_sound; [exact Hwl | exact Hgl | |].
  - rewrite Hsz. cbn [LocationsSpec.proj_size].
    destruct (compcert_range_perm_possibly_valid env M cs b ofs n He Hb Hl Hn) as [HR HW].
    destruct Hak as [E | E]; subst ak; [apply HR | apply HW]; exact Hp.
  - intros _. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

(** A [loc_is_valid_ext] location (including [IExtSet] offsets) implies
    CompCert [Mem.range_perm] on every designated byte range. *)
Theorem compcert_loc_is_valid_ext_range_perm : forall env M cs ak l b ofs n,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> LocationsExt.wf_loc_ext l ->
  LocationsExt.loc_is_valid_ext env ak l = true ->
  LocationsExt.loc_ext_size l = SValue (8 * n) -> 0 < n ->
  LocationsExt.gamma_loc_ext l b (8 * ofs) -> 0 < b -> cs_live cs b = true ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur
    (if LocationsSpec.is_write ak then Writable else Readable).
Proof.
  intros env M cs ak l b ofs n Hak He Hwl Hv Hsz Hn Hgl Hb Hl q Hq.
  pose proof (LocationsExt.loc_is_valid_ext_sound env ak l (8 * n) b (8 * ofs) Hwl Hv Hsz Hgl) as Hs.
  pose proof (surely_valid_bytes env ak b ofs n q Hak Hn Hs Hq) as Hs8.
  destruct (He b Hb Hl q) as (_ & _ & C & D).
  destruct Hak as [E | E]; subst ak; [apply C | apply D]; exact Hs8.
Qed.

(** A [loc_is_valid_ext] location implies CompCert [Mem.valid_access],
    guaranteed [Mem.loadbytes], and (for writes) guaranteed [Mem.store]. *)
Theorem compcert_loc_is_valid_ext_valid_access : forall env M cs ak l b ofs chunk,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> LocationsExt.wf_loc_ext l ->
  LocationsExt.loc_is_valid_ext env ak l = true ->
  LocationsExt.loc_ext_size l = SValue (size_chunk_bits chunk) ->
  LocationsExt.gamma_loc_ext l b (8 * ofs) -> 0 < b -> cs_live cs b = true ->
  (align_chunk chunk | ofs) ->
  Mem.valid_access M chunk (Z.to_pos b) ofs
    (if LocationsSpec.is_write ak then Writable else Readable) /\
  (exists vl, Mem.loadbytes M (Z.to_pos b) ofs (size_chunk chunk) = Some vl) /\
  (ak = AKWrite -> forall v, exists M', Mem.store chunk M (Z.to_pos b) ofs v = Some M').
Proof.
  intros env M cs ak l b ofs chunk Hak He Hwl Hv Hsz Hgl Hb Hl Hal.
  assert (Hp : Mem.range_perm M (Z.to_pos b) ofs (ofs + size_chunk chunk) Cur
                 (if LocationsSpec.is_write ak then Writable else Readable))
    by exact (compcert_loc_is_valid_ext_range_perm env M cs ak l b ofs (size_chunk chunk)
                Hak He Hwl Hv Hsz ltac:(pose proof (size_chunk_pos chunk); lia) Hgl Hb Hl).
  assert (HpR : Mem.range_perm M (Z.to_pos b) ofs (ofs + size_chunk chunk) Cur Readable)
    by (destruct Hak as [E | E]; subst ak; [exact Hp | apply range_perm_w_r; exact Hp]).
  split; [split; assumption |]. split.
  - apply Mem.range_perm_loadbytes. exact HpR.
  - intros E v. subst ak.
    destruct (Mem.valid_access_store M chunk (Z.to_pos b) ofs v (conj Hp Hal)) as [M' HM'].
    exists M'. exact HM'.
Qed.

(** Overlapping CompCert byte ranges make [loc_overlaps_ext] return [true]. *)
Theorem compcert_byte_overlap_loc_overlaps_ext : forall partial l1 l2 b o1 o2 n1 n2,
  LocationsExt.wf_loc_ext l1 -> LocationsExt.wf_loc_ext l2 ->
  LocationsExt.gamma_loc_ext l1 b (8 * o1) -> LocationsExt.gamma_loc_ext l2 b (8 * o2) ->
  LocationsExt.loc_ext_size l1 = SValue (8 * n1) -> LocationsExt.loc_ext_size l2 = SValue (8 * n2) ->
  0 < n1 -> 0 < n2 -> o1 < o2 + n2 -> o2 < o1 + n1 ->
  (partial = true -> o1 <> o2 \/ n1 <> n2) ->
  LocationsExt.loc_overlaps_ext partial l1 l2 = true.
Proof.
  intros partial l1 l2 b o1 o2 n1 n2 Hw1 Hw2 G1 G2 S1 S2 Hn1 Hn2 H12 H21 Hp.
  apply (LocationsExt.loc_overlaps_ext_sound partial l1 l2 b (8 * o1) (8 * o2) Hw1 Hw2 G1 G2).
  intros m1 m2 E1 E2.
  assert (Em1 : m1 = 8 * n1) by congruence. assert (Em2 : m2 = 8 * n2) by congruence.
  subst m1 m2. split.
  - exists (8 * Z.max o1 o2). lia.
  - intros Hpt. destruct (Hp Hpt) as [H | H]; [left | right]; lia.
Qed.

(** Every bit inside a CompCert-permitted access is enumerated by
    [loc_enumerate_valid_bits_ext] for any dynamic [plevel]. *)
Theorem compcert_range_perm_loc_enumerate_valid_bits_ext : forall plevel env M cs ak l b ofs n k,
  (ak = AKRead \/ ak = AKWrite) ->
  match_env env M cs -> 0 < b -> cs_live cs b = true -> 0 < n ->
  LocationsExt.wf_loc_ext l -> LocationsExt.gamma_loc_ext l b (8 * ofs) ->
  LocationsExt.loc_ext_size l = SValue (8 * n) ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + n) Cur
    (if LocationsSpec.is_write ak then Writable else Readable) ->
  0 <= k < 8 * n ->
  gamma_zone (LocationsExt.loc_enumerate_valid_bits_ext plevel env ak l) b (8 * ofs + k).
Proof.
  intros plevel env M cs ak l b ofs n k Hak He Hb Hl Hn Hwl Hgl Hsz Hp Hk.
  apply LocationsExt.loc_enumerate_valid_bits_ext_sound; [exact Hwl | exact Hgl | |].
  - rewrite Hsz. cbn [LocationsSpec.proj_size].
    destruct (compcert_range_perm_possibly_valid env M cs b ofs n He Hb Hl Hn) as [HR HW].
    destruct Hak as [E | E]; subst ak; [apply HR | apply HW]; exact Hp.
  - rewrite Hsz. exact Hk.
Qed.

(** CompCert [Mem.storebytes] bridge for [LmapBitwiseExt.bo_add_binding_ival]:
    a CompCert-permitted byte write at [ofs] of length [n] bytes is soundly
    approximated by [bo_add_binding_ival] on any [ival_in_ext] containing [8 * ofs]. *)
Theorem compcert_storebytes_bo_add_binding_ival_sound :
  forall V (ops : lat_ops V) vle plevel exact env M cs b ofs (bytes : list memval) v
    (bo : bit_offsetmap V) iv,
  lat_laws ops vle ->
  match_env env M cs -> 0 < b -> cs_live cs b = true ->
  (0 < length bytes)%nat ->
  Mem.range_perm M (Z.to_pos b) ofs (ofs + Z.of_nat (length bytes)) Cur Writable ->
  wf_ival_in_ext iv -> gamma_ival_in_ext iv (8 * ofs) ->
  exists bo',
    LmapBitwiseExt.bo_add_binding_ival ops plevel exact (env_validity env b)
      iv (SValue (8 * Z.of_nat (length bytes))) v bo = Value bo' /\
    forall p w, LmapBitwise.bo_get p bo = Some w ->
      exists y, LmapBitwise.bo_get p bo' = Some y /\
        (8 * ofs <= p < 8 * ofs + 8 * Z.of_nat (length bytes) -> vle v y) /\
        (~ (8 * ofs <= p < 8 * ofs + 8 * Z.of_nat (length bytes)) -> vle w y).
Proof.
  intros V ops vle plevel exact env M cs b ofs bytes v bo iv HL He Hb Hl Hlen Hp Hwiv Gv.
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat (length bytes))).
  { eapply range_perm_valid_access; [exact He | exact Hb | exact Hl | lia |].
    apply range_perm_w_r. exact Hp. }
  eapply LmapBitwiseExt.bo_add_binding_ival_sound; eassumption.
Qed.

(** CompCert [Mem.storebytes] bridge for [LmapParam.lm_join_top_bot]:
    joining two CompCert-matched [Cvalue.Model] states through the parametric
    [LmapParam] top/bottom wrapper preserves [gamma_model]. *)
Theorem compcert_lmap_param_join_sound : forall env le M cs st1 st2,
  wf_model env st1 -> wf_model env st2 ->
  match_cstate_le le M cs ->
  (gamma_model env le st1 cs \/ gamma_model env le st2 cs) ->
  gamma_model env le
    (LmapParam.lmap_state_to_model
       (LmapParam.lm_join_top_bot (fun _ _ => false) (LmapModel.mm_combine env om_join)
          (LmapParam.model_to_lmap_state st1) (LmapParam.model_to_lmap_state st2))) cs.
Proof.
  intros env le M cs st1 st2 Hw1 Hw2 _ H.
  exact (LmapParam.model_lmap_state_join_compat env le st1 st2 cs Hw1 Hw2 H).
Qed.
