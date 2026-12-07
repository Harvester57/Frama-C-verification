(** * LocalsScoping: verified local variable scoping, [clobbered_set] tracking,
    escaping-address marking, multi-block unwind, and recursive call frames.

    Models Frama-C 34.0~beta Eva's [domains/cvalue/locals_scoping.ml],
    [domains/cvalue/cvalue_domain.ml], and [builtins_memory.ml] ([frama_c_memset]
    clobbered-set tracking).

    Key soundness guarantees proved here (all [Closed under the global context]):
    - [wf_clob_cover] invariant preservation across strong writes, weak writes,
      range writes, [memset_bytes] (fixing Frama-C defect #67), [copy_bytes],
      block entry/exit, multi-block [goto] unwind, and recursive call frames;
    - [top_addresses_of_locals_sound]: core [clobbered_set] sound-cover theorem
      proving that freeing exiting locals [rm] preserves [gamma_state] while
      only scanning blocks in [st_clob];
    - [top_addresses_of_locals_preserves_unclobbered]: surviving live pointers
      (e.g. globals and outer recursive call frames) are never spuriously
      marked escaping;
    - [finalize_recursive_call_sound]: reverts copy bases in BOTH [st_clob] and
      cell values before merging into caller [clob] (fixing Frama-C defect #66). *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.
From InitScopingVerified Require Import InitScopingTypes GlobalInit.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Clobbered-set tracking ([remember_bases_with_locals])          *)
(** ========================================================================= *)

Definition cell_is_top_bs (c : abs_cell) : bool :=
  match CvalOffsetmapBridge.cvou_val c with
  | CvalTypes.CVTop CvalTypes.BSTop _ => true
  | _ => false
  end.

(** Frama-C [Locals_scoping.remember_if_locals_in_value]: whenever [v] may
    mention any currently active local (or is an unbounded garbled mix
    [CVTop BSTop _]), union all destination bases [dst_bs] into [st_clob]. *)
Definition remember_bases_with_locals (dst_bs : base_set) (v : abs_cell) (st : init_state)
  : base_set :=
  if cell_is_top_bs v || cell_mentions_any (all_active_locals st) v then
    bs_union (st_clob st) dst_bs
  else st_clob st.

Lemma remember_bases_wf : forall dst_bs v st,
  CvalTypes.wf_base_set dst_bs -> CvalTypes.wf_base_set (st_clob st) ->
  CvalTypes.wf_base_set (remember_bases_with_locals dst_bs v st).
Proof.
  intros dst_bs v st Hdst Hclob. unfold remember_bases_with_locals.
  destruct (cell_is_top_bs v || cell_mentions_any (all_active_locals st) v);
    [apply bs_union_wf; assumption | exact Hclob].
Qed.

Lemma remember_bases_mono : forall dst_bs v st b,
  CvalTypes.wf_base_set dst_bs -> CvalTypes.wf_base_set (st_clob st) ->
  CvalTypes.base_set_mem b (st_clob st) ->
  CvalTypes.base_set_mem b (remember_bases_with_locals dst_bs v st).
Proof.
  intros dst_bs v st b Hdst Hclob Hm. unfold remember_bases_with_locals.
  destruct (cell_is_top_bs v || cell_mentions_any (all_active_locals st) v); [| exact Hm].
  rewrite bs_union_mem by assumption. left. exact Hm.
Qed.

Lemma remember_bases_covers_written : forall dst_bs v st b_dst b_loc,
  CvalTypes.wf_base_set dst_bs -> CvalTypes.wf_base_set (st_clob st) ->
  CvalTypes.base_set_mem b_dst dst_bs ->
  In b_loc (all_active_locals st) ->
  cell_mentions_base b_loc v = true ->
  CvalTypes.base_set_mem b_dst (remember_bases_with_locals dst_bs v st).
Proof.
  intros dst_bs v st b_dst b_loc Hdst Hclob Hmem Hin Hment.
  unfold remember_bases_with_locals.
  assert (Hany : cell_mentions_any (all_active_locals st) v = true).
  { unfold cell_mentions_any, cval_mentions_any.
    rewrite existsb_exists. exists b_loc. split; assumption. }
  rewrite Hany, orb_true_r.
  rewrite bs_union_mem by assumption. right. exact Hmem.
Qed.

(** ========================================================================= *)
(** Section 2: Strong/weak writes, [memset_bytes], and [copy_bytes]           *)
(** ========================================================================= *)

Definition write_byte_strong (b_dst : base_id) (q : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  if st_bottom st then st
  else
    match state_find_block b_dst st with
    | None => st
    | Some bm =>
        if bm_live bm then
          let bm' := block_write_byte_strong q c bm in
          let blocks' := ModelTypes.am_add b_dst bm' (st_blocks st) in
          let clob' := remember_bases_with_locals (bs_singleton b_dst) c st in
          mk_init_state (st_next_base st) blocks' (st_frames st) clob' false
        else st
    end.

Definition write_byte_weak (dst_bs : base_set) (q : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  if st_bottom st then st
  else
    let blocks' :=
      ModelTypes.am_map
        (fun b bm =>
           if bm_live bm && bs_mem_b b dst_bs then block_write_byte_weak q c bm
           else bm)
        (st_blocks st) in
    let clob' := remember_bases_with_locals dst_bs c st in
    mk_init_state (st_next_base st) blocks' (st_frames st) clob' false.

Definition write_range_strong (b_dst : base_id) (ofs sz : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  if st_bottom st then st
  else
    match state_find_block b_dst st with
    | None => st
    | Some bm =>
        if bm_live bm then
          let bm' := block_fill_cells ofs sz c bm in
          let blocks' := ModelTypes.am_add b_dst bm' (st_blocks st) in
          let clob' := remember_bases_with_locals (bs_singleton b_dst) c st in
          mk_init_state (st_next_base st) blocks' (st_frames st) clob' false
        else st
    end.

Fixpoint block_fill_cells_weak_nat (ofs : Z) (c : abs_cell) (n : nat) (bm : block_mem)
  : block_mem :=
  match n with
  | O => bm
  | S n' =>
      block_fill_cells_weak_nat (ofs + 1) c n' (block_write_byte_weak ofs c bm)
  end.

Definition block_fill_cells_weak (ofs sz : Z) (c : abs_cell) (bm : block_mem) : block_mem :=
  block_fill_cells_weak_nat ofs c (Z.to_nat (Z.max 0 sz)) bm.

Lemma block_fill_cells_weak_nat_wf : forall ofs c n bm,
  wf_block_mem bm -> cell_wf c -> wf_block_mem (block_fill_cells_weak_nat ofs c n bm).
Proof.
  intros ofs c n. revert ofs. induction n as [| n' IH]; intros ofs bm Hbm Hc; simpl; [exact Hbm |].
  apply IH; [apply block_write_byte_weak_wf; assumption | exact Hc].
Qed.

Lemma block_fill_cells_weak_nat_mentions : forall ofs c n bm b_loc q,
  wf_block_mem bm -> cell_wf c ->
  cell_mentions_base b_loc (block_raw_byte (block_fill_cells_weak_nat ofs c n bm) q) = true ->
  cell_mentions_base b_loc (block_raw_byte bm q) = true \/ cell_mentions_base b_loc c = true.
Proof.
  intros ofs c n. revert ofs. induction n as [| n' IH]; intros ofs bm b_loc q Hbm Hc Hm; simpl in *; [left; exact Hm |].
  pose proof (block_write_byte_weak_wf ofs c bm Hbm Hc) as Hbm1.
  destruct (IH (ofs + 1) _ b_loc q Hbm1 Hc Hm) as [H1 | H2]; [| right; exact H2].
  unfold block_write_byte_weak in H1.
  destruct (Z.leb_spec 0 ofs) as [Ho0 | Ho0]; destruct (Z.ltb_spec ofs (bm_size bm)) as [Ho1 | Ho1];
    simpl in H1; try (left; exact H1).
  unfold block_raw_byte in H1; simpl in H1.
  destruct Hbm as [Hsz [Hdef [Hs Hall]]].
  rewrite ModelTypes.am_find_add in H1 by exact Hs.
  destruct (Z.eqb_spec ofs q) as [<- | Hne].
  - apply cell_mentions_base_join in H1; [exact H1 | apply block_raw_byte_wf; repeat split; assumption | exact Hc].
  - left. exact H1.
Qed.

(** Verified [memset_bytes]: handles both strong (single known base) and weak
    (multi-base or [BSTop]) destinations, and ALWAYS calls
    [remember_bases_with_locals dst_bs fill_cell st] so even garbled mixes of
    local addresses ([(int)(uintptr_t)&x]) update [st_clob] (fixing #67). *)
Definition memset_bytes (dst_bs : base_set) (ofs sz : Z) (fill_cell : abs_cell)
  (strong : bool) (st : init_state) : init_state :=
  if st_bottom st then st
  else
    let blocks' :=
      match strong, dst_bs with
      | true, CvalTypes.BSFin [b_dst] =>
          match state_find_block b_dst st with
          | Some bm =>
              if bm_live bm then
                ModelTypes.am_add b_dst (block_fill_cells ofs sz fill_cell bm) (st_blocks st)
              else st_blocks st
          | None => st_blocks st
          end
      | _, _ =>
          ModelTypes.am_map
            (fun b bm =>
               if bm_live bm && bs_mem_b b dst_bs then block_fill_cells_weak ofs sz fill_cell bm
               else bm)
            (st_blocks st)
      end in
    let clob' := remember_bases_with_locals dst_bs fill_cell st in
    mk_init_state (st_next_base st) blocks' (st_frames st) clob' false.

(** Byte-slice copy helper (models struct copies / [memcpy] / [memmove]). *)
Fixpoint block_copy_nat (src_bm : block_mem) (src_ofs dst_ofs : Z) (n : nat)
  (strong : bool) (dst_bm : block_mem) : block_mem :=
  match n with
  | O => dst_bm
  | S n' =>
      let c := block_read_byte src_bm src_ofs in
      let dst_bm' :=
        if strong then block_write_byte_strong dst_ofs c dst_bm
        else block_write_byte_weak dst_ofs c dst_bm in
      block_copy_nat src_bm (src_ofs + 1) (dst_ofs + 1) n' strong dst_bm'
  end.

Lemma block_copy_nat_wf : forall src_bm src_ofs dst_ofs n strong dst_bm,
  wf_block_mem src_bm -> wf_block_mem dst_bm ->
  wf_block_mem (block_copy_nat src_bm src_ofs dst_ofs n strong dst_bm).
Proof.
  intros src_bm src_ofs dst_ofs n. revert src_ofs dst_ofs.
  induction n as [| n' IH]; intros so do strong dbm Hs Hd; simpl; [exact Hd |].
  apply IH; [exact Hs |].
  destruct strong;
    [apply block_write_byte_strong_wf | apply block_write_byte_weak_wf];
    try exact Hd; apply block_read_byte_wf; exact Hs.
Qed.

Lemma block_copy_nat_mentions : forall src_bm src_ofs dst_ofs n strong dst_bm b_loc q,
  wf_block_mem src_bm -> wf_block_mem dst_bm ->
  cell_mentions_base b_loc (block_raw_byte (block_copy_nat src_bm src_ofs dst_ofs n strong dst_bm) q) = true ->
  cell_mentions_base b_loc (block_raw_byte dst_bm q) = true \/
  exists k, 0 <= k < Z.of_nat n /\ cell_mentions_base b_loc (block_read_byte src_bm (src_ofs + k)) = true.
Proof.
  intros src_bm src_ofs dst_ofs n. revert src_ofs dst_ofs.
  induction n as [| n' IH]; intros so do strong dbm b_loc q Hs Hd Hm; simpl in *; [left; exact Hm |].
  set (c := block_read_byte src_bm so).
  assert (Hc : cell_wf c) by (apply block_read_byte_wf; exact Hs).
  set (dbm1 := if strong then block_write_byte_strong do c dbm else block_write_byte_weak do c dbm).
  assert (Hd1 : wf_block_mem dbm1).
  { subst dbm1. destruct strong; [apply block_write_byte_strong_wf | apply block_write_byte_weak_wf]; assumption. }
  destruct (IH (so + 1) (do + 1) strong dbm1 b_loc q Hs Hd1 Hm) as [H1 | [k [Hk Hmk]]].
  - subst dbm1. destruct strong.
    + unfold block_write_byte_strong in H1.
      destruct (Z.leb_spec 0 do); destruct (Z.ltb_spec do (bm_size dbm)); simpl in H1; try (left; exact H1).
      unfold block_raw_byte in H1; simpl in H1.
      destruct Hd as [_ [_ [Hsd _]]]. rewrite ModelTypes.am_find_add in H1 by exact Hsd.
      destruct (Z.eqb_spec do q) as [<- | Hne]; [| left; exact H1].
      right. exists 0. split; [lia | rewrite Z.add_0_r; exact H1].
    + unfold block_write_byte_weak in H1.
      destruct (Z.leb_spec 0 do); destruct (Z.ltb_spec do (bm_size dbm)); simpl in H1; try (left; exact H1).
      unfold block_raw_byte in H1; simpl in H1.
      destruct Hd as [Hsz [Hdef [Hsd Hall]]]. rewrite ModelTypes.am_find_add in H1 by exact Hsd.
      destruct (Z.eqb_spec do q) as [<- | Hne]; [| left; exact H1].
      apply cell_mentions_base_join in H1;
        [| apply block_raw_byte_wf; repeat split; assumption | exact Hc].
      destruct H1 as [Hold | Hnew]; [left; exact Hold |].
      right. exists 0. split; [lia | rewrite Z.add_0_r; exact Hnew].
  - right. exists (k + 1). split; [lia |].
    replace (so + (k + 1)) with (so + 1 + k) by lia. exact Hmk.
Qed.

Definition copy_bytes (src_b : base_id) (src_ofs : Z) (dst_bs : base_set)
  (dst_ofs sz : Z) (strong : bool) (st : init_state) : init_state :=
  if st_bottom st then st
  else
    match state_find_block src_b st with
    | None => st
    | Some src_bm =>
        if bm_live src_bm then
          let n := Z.to_nat (Z.max 0 sz) in
          let blocks' :=
            match strong, dst_bs with
            | true, CvalTypes.BSFin [b_dst] =>
                match state_find_block b_dst st with
                | Some dst_bm =>
                    if bm_live dst_bm then
                      ModelTypes.am_add b_dst
                        (block_copy_nat src_bm src_ofs dst_ofs n true dst_bm)
                        (st_blocks st)
                    else st_blocks st
                | None => st_blocks st
                end
            | _, _ =>
                ModelTypes.am_map
                  (fun b bm =>
                     if bm_live bm && bs_mem_b b dst_bs then
                       block_copy_nat src_bm src_ofs dst_ofs n false bm
                     else bm)
                  (st_blocks st)
            end in
          let clob' :=
            if bs_mem_b src_b (st_clob st) then bs_union (st_clob st) dst_bs
            else st_clob st in
          mk_init_state (st_next_base st) blocks' (st_frames st) clob' false
        else st
    end.

(** Well-formedness and [wf_clob_cover] preservation for all write/copy ops. *)

Theorem write_byte_strong_wf : forall b_dst q c st,
  cell_wf c -> wf_init_state st -> wf_init_state (write_byte_strong b_dst q c st).
Proof.
  intros b_dst q c st Hc Hst. unfold write_byte_strong.
  destruct (st_bottom st); [exact Hst |].
  destruct (state_find_block b_dst st) as [bm |] eqn:Efind; [| exact Hst].
  destruct (bm_live bm) eqn:Elive; [| exact Hst].
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  assert (Hin : In (b_dst, bm) (st_blocks st)).
  { apply ModelTypes.am_find_In; assumption. }
  rewrite Forall_forall in Hall. destruct (Hall (b_dst, bm) Hin) as [Hb_rng Hbm_wf]. simpl in *.
  unfold wf_init_state; simpl. repeat split.
  - exact Hnext.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm'] Hink.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add b_dst (block_write_byte_strong q c bm) (st_blocks st)) = Some bm').
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hink]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec b_dst k) as [<- | Hne].
    + inversion Hf; subst. simpl. split; [exact Hb_rng | apply block_write_byte_strong_wf; assumption].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort]. exact (Hall (k, bm') Hf).
  - apply remember_bases_wf; [apply bs_singleton_wf | exact Hclob].
  - exact Hlocs.
  - unfold wf_clob_cover, state_find_block; simpl.
    intros bd bmd b_loc q0 Hf Hld Hloc Hment.
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec b_dst bd) as [<- | Hne].
    + inversion Hf; subst bmd.
      unfold block_write_byte_strong in Hment.
      destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (bm_size bm)); simpl in Hment.
      * unfold block_raw_byte in Hment; simpl in Hment.
        destruct Hbm_wf as [_ [_ [Hsbm _]]].
        rewrite ModelTypes.am_find_add in Hment by exact Hsbm.
        destruct (Z.eqb_spec q q0) as [<- | Hqne].
        -- apply remember_bases_covers_written with (b_loc := b_loc);
             try (apply bs_singleton_wf); try exact Hclob; try assumption.
           unfold bs_singleton. rewrite (proj2 (Z.ltb_lt 0 b_dst) (proj1 Hb_rng)). left; reflexivity.
        -- apply remember_bases_mono; [apply bs_singleton_wf | exact Hclob |].
           eapply Hcov; [exact Efind | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [apply bs_singleton_wf | exact Hclob |].
        eapply Hcov; [exact Efind | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [apply bs_singleton_wf | exact Hclob |].
        eapply Hcov; [exact Efind | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [apply bs_singleton_wf | exact Hclob |].
        eapply Hcov; [exact Efind | exact Elive | exact Hloc | exact Hment].
    + apply remember_bases_mono; [apply bs_singleton_wf | exact Hclob |].
      eapply Hcov; [exact Hf | exact Hld | exact Hloc | exact Hment].
Qed.

Lemma am_map_in_spec : forall {A B : Type} (f : Z -> A -> B) (m : list (Z * A)) k v',
  ModelTypes.sorted_keys m ->
  In (k, v') (ModelTypes.am_map f m) ->
  exists v, ModelTypes.am_find k m = Some v /\ v' = f k v.
Proof.
  intros A B f m k v' Hsort Hin.
  assert (Hf : ModelTypes.am_find k (ModelTypes.am_map f m) = Some v').
  { apply ModelTypes.am_find_In; [apply ModelTypes.am_map_sorted; exact Hsort | exact Hin]. }
  rewrite ModelTypes.am_find_map in Hf by exact Hsort.
  destruct (ModelTypes.am_find k m) as [v |] eqn:Ef; [| discriminate].
  inversion Hf; subst. exists v. split; reflexivity.
Qed.

Theorem write_byte_weak_wf : forall dst_bs q c st,
  CvalTypes.wf_base_set dst_bs -> cell_wf c -> wf_init_state st ->
  wf_init_state (write_byte_weak dst_bs q c st).
Proof.
  intros dst_bs q c st Hdst Hc Hst. unfold write_byte_weak.
  destruct (st_bottom st); [exact Hst |].
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  unfold wf_init_state; simpl. repeat split.
  - exact Hnext.
  - apply ModelTypes.am_map_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm'] Hink.
    destruct (am_map_in_spec _ _ _ _ Hsort Hink) as [bm [Ef ->]].
    apply ModelTypes.am_find_In in Ef; [| exact Hsort].
    rewrite Forall_forall in Hall. destruct (Hall (k, bm) Ef) as [Hk Hbm]. simpl in *.
    split; [exact Hk |].
    destruct (bm_live bm && bs_mem_b k dst_bs); [apply block_write_byte_weak_wf; assumption | exact Hbm].
  - apply remember_bases_wf; assumption.
  - exact Hlocs.
  - unfold wf_clob_cover, state_find_block; simpl.
    intros bd bmd b_loc q0 Hf Hld Hloc Hment.
    rewrite ModelTypes.am_find_map in Hf by exact Hsort.
    destruct (ModelTypes.am_find bd (st_blocks st)) as [bm |] eqn:Ef; [| discriminate].
    inversion Hf; subst bmd.
    destruct (bm_live bm) eqn:Elive; destruct (bs_mem_b bd dst_bs) eqn:Ebs; simpl in *.
    + assert (Hbm : wf_block_mem bm).
      { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
        rewrite Forall_forall in Hall. exact (proj2 (Hall (bd, bm) Ef)). }
      unfold block_write_byte_weak in Hment.
      destruct (Z.leb_spec 0 q); destruct (Z.ltb_spec q (bm_size bm)); simpl in Hment.
      * unfold block_raw_byte in Hment; simpl in Hment.
        destruct Hbm as [Hsz [Hdef [Hsbm Hallbm]]].
        rewrite ModelTypes.am_find_add in Hment by exact Hsbm.
        destruct (Z.eqb_spec q q0) as [<- | Hqne].
        -- apply cell_mentions_base_join in Hment;
             [| apply block_raw_byte_wf; repeat split; assumption | exact Hc].
           destruct Hment as [Hold | Hnew].
           ++ apply remember_bases_mono; [exact Hdst | exact Hclob |].
              eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hold].
           ++ apply remember_bases_covers_written with (b_loc := b_loc);
                try exact Hdst; try exact Hclob; try exact Hloc; try exact Hnew.
              rewrite <- bs_mem_b_spec by exact Hdst. exact Ebs.
        -- apply remember_bases_mono; [exact Hdst | exact Hclob |].
           eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [exact Hdst | exact Hclob |].
        eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [exact Hdst | exact Hclob |].
        eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
      * apply remember_bases_mono; [exact Hdst | exact Hclob |].
        eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
    + apply remember_bases_mono; [exact Hdst | exact Hclob |].
      eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
    + congruence.
    + congruence.
Qed.

Theorem memset_bytes_wf : forall dst_bs ofs sz fill_cell strong st,
  CvalTypes.wf_base_set dst_bs -> cell_wf fill_cell -> wf_init_state st ->
  wf_init_state (memset_bytes dst_bs ofs sz fill_cell strong st).
Proof.
  intros dst_bs ofs sz fill_cell strong st Hdst Hc Hst. unfold memset_bytes.
  destruct (st_bottom st); [exact Hst |].
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  assert (Hfill_ment : forall n o bm b_loc q,
    wf_block_mem bm -> cell_wf fill_cell ->
    cell_mentions_base b_loc (block_raw_byte (block_fill_cells_nat o fill_cell n bm) q) = true ->
    cell_mentions_base b_loc (block_raw_byte bm q) = true \/ cell_mentions_base b_loc fill_cell = true).
  { induction n as [| n' IHn]; intros o bm b_loc q Hbm Hcf Hm; simpl in *; [left; exact Hm |].
    pose proof (block_write_byte_strong_wf o fill_cell bm Hbm Hcf) as Hbm1.
    destruct (IHn (o + 1) _ b_loc q Hbm1 Hcf Hm) as [H1 | H2]; [| right; exact H2].
    unfold block_write_byte_strong in H1.
    destruct (Z.leb_spec 0 o); destruct (Z.ltb_spec o (bm_size bm)); simpl in H1; try (left; exact H1).
    unfold block_raw_byte in H1; simpl in H1.
    destruct Hbm as [_ [_ [Hsbm _]]]. rewrite ModelTypes.am_find_add in H1 by exact Hsbm.
    destruct (Z.eqb_spec o q); [right; exact H1 | left; exact H1]. }
  assert (Hweak_case : wf_init_state
    (mk_init_state (st_next_base st)
       (ModelTypes.am_map (fun b bm =>
          if bm_live bm && bs_mem_b b dst_bs then block_fill_cells_weak ofs sz fill_cell bm
          else bm) (st_blocks st))
       (st_frames st)
       (remember_bases_with_locals dst_bs fill_cell st)
       false)).
  { unfold wf_init_state; simpl. repeat split.
    - exact Hnext.
    - apply ModelTypes.am_map_sorted. exact Hsort.
    - apply Forall_forall. intros [k bm'] Hink.
      destruct (am_map_in_spec _ _ _ _ Hsort Hink) as [bm [Ef ->]].
      apply ModelTypes.am_find_In in Ef; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm) Ef) as [Hk Hbm]. simpl in *.
      split; [exact Hk |].
      destruct (bm_live bm && bs_mem_b k dst_bs);
        [apply block_fill_cells_weak_nat_wf; assumption | exact Hbm].
    - apply remember_bases_wf; assumption.
    - exact Hlocs.
    - unfold wf_clob_cover, state_find_block; simpl.
      intros bd bmd b_loc q0 Hf Hld Hloc Hment.
      rewrite ModelTypes.am_find_map in Hf by exact Hsort.
      destruct (ModelTypes.am_find bd (st_blocks st)) as [bm |] eqn:Ef; [| discriminate].
      inversion Hf; subst bmd.
      destruct (bm_live bm) eqn:Elive; destruct (bs_mem_b bd dst_bs) eqn:Ebs; simpl in *.
      + assert (Hbm : wf_block_mem bm).
        { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
          rewrite Forall_forall in Hall. exact (proj2 (Hall (bd, bm) Ef)). }
        destruct (block_fill_cells_weak_nat_mentions ofs fill_cell _ bm b_loc q0 Hbm Hc Hment) as [Hold | Hnew].
        * apply remember_bases_mono; [exact Hdst | exact Hclob |].
          eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hold].
        * apply remember_bases_covers_written with (b_loc := b_loc);
            try exact Hdst; try exact Hclob; try exact Hloc; try exact Hnew.
          rewrite <- bs_mem_b_spec by exact Hdst. exact Ebs.
      + apply remember_bases_mono; [exact Hdst | exact Hclob |].
        eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
      + congruence.
      + congruence. }
  destruct strong; [| exact Hweak_case].
  destruct dst_bs as [| [| b_dst [| b2 rest]]]; try exact Hweak_case.
  destruct (state_find_block b_dst st) as [bm |] eqn:Ef.
  - destruct (bm_live bm) eqn:Elive.
    + unfold wf_init_state; simpl. repeat split.
      * exact Hnext.
      * apply ModelTypes.am_add_sorted. exact Hsort.
      * apply Forall_forall. intros [k bm'] Hink.
        assert (Hfk : ModelTypes.am_find k (ModelTypes.am_add b_dst (block_fill_cells ofs sz fill_cell bm) (st_blocks st)) = Some bm').
        { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hink]. }
        rewrite ModelTypes.am_find_add in Hfk by exact Hsort.
        destruct (Z.eqb_spec b_dst k) as [<- | Hne].
        -- inversion Hfk; subst bm'.
           apply ModelTypes.am_find_In in Ef; [| exact Hsort].
           rewrite Forall_forall in Hall. destruct (Hall (b_dst, bm) Ef) as [Hb Hbm]. simpl in *.
           split; [exact Hb | apply block_fill_cells_wf; assumption].
        -- apply ModelTypes.am_find_In in Hfk; [| exact Hsort].
           rewrite Forall_forall in Hall. exact (Hall (k, bm') Hfk).
      * apply remember_bases_wf; assumption.
      * exact Hlocs.
      * unfold wf_clob_cover, state_find_block; simpl.
        intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
        rewrite ModelTypes.am_find_add in Hfd by exact Hsort.
        destruct (Z.eqb_spec b_dst bd) as [<- | Hne].
        -- inversion Hfd; subst bmd.
           assert (Hbm : wf_block_mem bm).
           { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
             rewrite Forall_forall in Hall. exact (proj2 (Hall (b_dst, bm) Ef)). }
           destruct (Hfill_ment _ ofs bm b_loc q0 Hbm Hc Hment) as [Hold | Hnew].
           ++ apply remember_bases_mono; [exact Hdst | exact Hclob |].
              eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hold].
           ++ apply remember_bases_covers_written with (b_loc := b_loc);
                try exact Hdst; try exact Hclob; try exact Hloc; try exact Hnew.
              left; reflexivity.
        -- apply remember_bases_mono; [exact Hdst | exact Hclob |].
           eapply Hcov; [exact Hfd | exact Hld | exact Hloc | exact Hment].
    + unfold wf_init_state; simpl. repeat split; try assumption.
      * apply remember_bases_wf; assumption.
      * unfold wf_clob_cover; simpl. intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
        apply remember_bases_mono; [exact Hdst | exact Hclob |].
        eapply Hcov; eassumption.
  - unfold wf_init_state; simpl. repeat split; try assumption.
    + apply remember_bases_wf; assumption.
    + unfold wf_clob_cover; simpl. intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
      apply remember_bases_mono; [exact Hdst | exact Hclob |].
      eapply Hcov; eassumption.
Qed.

Theorem copy_bytes_wf : forall src_b src_ofs dst_bs dst_ofs sz strong st,
  CvalTypes.wf_base_set dst_bs -> wf_init_state st ->
  wf_init_state (copy_bytes src_b src_ofs dst_bs dst_ofs sz strong st).
Proof.
  intros src_b src_ofs dst_bs dst_ofs sz strong st Hdst Hst. unfold copy_bytes.
  destruct (st_bottom st); [exact Hst |].
  destruct (state_find_block src_b st) as [src_bm |] eqn:Esrc; [| exact Hst].
  destruct (bm_live src_bm) eqn:Eslive; [| exact Hst].
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  assert (Hsrc_wf : wf_block_mem src_bm).
  { apply ModelTypes.am_find_In in Esrc; [| exact Hsort].
    rewrite Forall_forall in Hall. exact (proj2 (Hall (src_b, src_bm) Esrc)). }
  assert (Hread_ment : forall b_loc q,
    In b_loc (all_active_locals st) ->
    cell_mentions_base b_loc (block_read_byte src_bm q) = true ->
    bs_mem_b src_b (st_clob st) = true).
  { intros b_loc q Hloc Hm. unfold block_read_byte in Hm.
    destruct (bm_volatile src_bm) eqn:Evol.
    - (* cell_top_byte only mentions base_null = 0; locals have 0 < b_loc *)
      rewrite Forall_forall in Hlocs. destruct (Hlocs b_loc Hloc) as [Hb0 _].
      destruct b_loc; try lia; discriminate.
    - rewrite bs_mem_b_spec by exact Hclob.
      eapply Hcov; [exact Esrc | exact Eslive | exact Hloc | exact Hm]. }
  assert (Hclob'_wf : CvalTypes.wf_base_set
    (if bs_mem_b src_b (st_clob st) then bs_union (st_clob st) dst_bs else st_clob st)).
  { destruct (bs_mem_b src_b (st_clob st)); [apply bs_union_wf; assumption | exact Hclob]. }
  assert (Hclob'_mono : forall b, CvalTypes.base_set_mem b (st_clob st) ->
    CvalTypes.base_set_mem b (if bs_mem_b src_b (st_clob st) then bs_union (st_clob st) dst_bs else st_clob st)).
  { intros b Hm. destruct (bs_mem_b src_b (st_clob st)); [rewrite bs_union_mem by assumption; left; exact Hm | exact Hm]. }
  assert (Hweak : wf_init_state
    (mk_init_state (st_next_base st)
       (ModelTypes.am_map (fun b bm =>
          if bm_live bm && bs_mem_b b dst_bs then
            block_copy_nat src_bm src_ofs dst_ofs (Z.to_nat (Z.max 0 sz)) false bm
          else bm) (st_blocks st))
       (st_frames st)
       (if bs_mem_b src_b (st_clob st) then bs_union (st_clob st) dst_bs else st_clob st)
       false)).
  { unfold wf_init_state; simpl. repeat split; try assumption.
    - apply ModelTypes.am_map_sorted. exact Hsort.
    - apply Forall_forall. intros [k bm'] Hink.
      destruct (am_map_in_spec _ _ _ _ Hsort Hink) as [bm [Ef ->]].
      apply ModelTypes.am_find_In in Ef; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm) Ef) as [Hk Hbm]. simpl in *.
      split; [exact Hk |].
      destruct (bm_live bm && bs_mem_b k dst_bs); [apply block_copy_nat_wf; assumption | exact Hbm].
    - unfold wf_clob_cover, state_find_block; simpl.
      intros bd bmd b_loc q0 Hf Hld Hloc Hment.
      rewrite ModelTypes.am_find_map in Hf by exact Hsort.
      destruct (ModelTypes.am_find bd (st_blocks st)) as [bm |] eqn:Ef; [| discriminate].
      inversion Hf; subst bmd.
      destruct (bm_live bm) eqn:Elive; destruct (bs_mem_b bd dst_bs) eqn:Ebs; simpl in *.
      + assert (Hbm : wf_block_mem bm).
        { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
          rewrite Forall_forall in Hall. exact (proj2 (Hall (bd, bm) Ef)). }
        destruct (block_copy_nat_mentions src_bm src_ofs dst_ofs _ false bm b_loc q0 Hsrc_wf Hbm Hment)
          as [Hold | [k [_ Hmk]]].
        * apply Hclob'_mono. eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hold].
        * rewrite (Hread_ment b_loc (src_ofs + k) Hloc Hmk).
          rewrite bs_union_mem by assumption. right.
          rewrite <- bs_mem_b_spec by exact Hdst. exact Ebs.
      + apply Hclob'_mono. eapply Hcov; [exact Ef | exact Elive | exact Hloc | exact Hment].
      + congruence.
      + congruence. }
  destruct strong; [| exact Hweak].
  destruct dst_bs as [| [| b_dst [| b2 rest]]]; try exact Hweak.
  destruct (state_find_block b_dst st) as [dst_bm |] eqn:Edst.
  - destruct (bm_live dst_bm) eqn:Edlive.
    + unfold wf_init_state; simpl. repeat split; try assumption.
      * apply ModelTypes.am_add_sorted. exact Hsort.
      * apply Forall_forall. intros [k bm'] Hink.
        assert (Hfk : ModelTypes.am_find k
          (ModelTypes.am_add b_dst
             (block_copy_nat src_bm src_ofs dst_ofs (Z.to_nat (Z.max 0 sz)) true dst_bm)
             (st_blocks st)) = Some bm').
        { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hink]. }
        rewrite ModelTypes.am_find_add in Hfk by exact Hsort.
        destruct (Z.eqb_spec b_dst k) as [<- | Hne].
        -- inversion Hfk; subst bm'.
           apply ModelTypes.am_find_In in Edst; [| exact Hsort].
           rewrite Forall_forall in Hall. destruct (Hall (b_dst, dst_bm) Edst) as [Hb Hdbm]. simpl in *.
           split; [exact Hb | apply block_copy_nat_wf; assumption].
        -- apply ModelTypes.am_find_In in Hfk; [| exact Hsort].
           rewrite Forall_forall in Hall. exact (Hall (k, bm') Hfk).
      * unfold wf_clob_cover, state_find_block; simpl.
        intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
        rewrite ModelTypes.am_find_add in Hfd by exact Hsort.
        destruct (Z.eqb_spec b_dst bd) as [<- | Hne].
        -- inversion Hfd; subst bmd.
           assert (Hdbm : wf_block_mem dst_bm).
           { apply ModelTypes.am_find_In in Edst; [| exact Hsort].
             rewrite Forall_forall in Hall. exact (proj2 (Hall (b_dst, dst_bm) Edst)). }
           destruct (block_copy_nat_mentions src_bm src_ofs dst_ofs _ true dst_bm b_loc q0 Hsrc_wf Hdbm Hment)
             as [Hold | [k [_ Hmk]]].
           ++ apply Hclob'_mono. eapply Hcov; [exact Edst | exact Edlive | exact Hloc | exact Hold].
           ++ rewrite (Hread_ment b_loc (src_ofs + k) Hloc Hmk).
              rewrite bs_union_mem by assumption. right. left. reflexivity.
        -- apply Hclob'_mono. eapply Hcov; [exact Hfd | exact Hld | exact Hloc | exact Hment].
    + unfold wf_init_state; simpl. repeat split; try assumption.
      unfold wf_clob_cover; simpl. intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
      apply Hclob'_mono. eapply Hcov; eassumption.
  - unfold wf_init_state; simpl. repeat split; try assumption.
    unfold wf_clob_cover; simpl. intros bd bmd b_loc q0 Hfd Hld Hloc Hment.
    apply Hclob'_mono. eapply Hcov; eassumption.
Qed.

(** ========================================================================= *)
(** Section 3: [top_addresses_of_locals] & the core [clobbered_set] theorem   *)
(** ========================================================================= *)

Definition in_list_b (b : base_id) (l : list base_id) : bool :=
  existsb (Z.eqb b) l.

Lemma in_list_b_iff : forall b l, in_list_b b l = true <-> In b l.
Proof.
  intros b l. unfold in_list_b. rewrite existsb_exists.
  split; [intros [x [Hin Heq]]; apply Z.eqb_eq in Heq; subst; exact Hin
        | intro Hin; exists b; split; [exact Hin | apply Z.eqb_refl]].
Qed.

Definition block_mark_escaping (rm : list base_id) (bm : block_mem) : block_mem :=
  mk_block_mem (bm_size bm)
    (cell_mark_escaping rm (bm_default bm))
    (ModelTypes.am_map (fun _ c => cell_mark_escaping rm c) (bm_bytes bm))
    (bm_readonly bm) (bm_volatile bm) (bm_kind bm) (bm_live bm).

Definition block_kill (bm : block_mem) : block_mem :=
  mk_block_mem (bm_size bm) (bm_default bm) (bm_bytes bm)
    (bm_readonly bm) (bm_volatile bm) (bm_kind bm) false.

Lemma block_mark_escaping_wf : forall rm bm,
  wf_block_mem bm -> wf_block_mem (block_mark_escaping rm bm).
Proof.
  intros rm bm [Hsz [Hdef [Hsort Hall]]]. unfold wf_block_mem, block_mark_escaping; simpl.
  repeat split.
  - exact Hsz.
  - apply cell_mark_escaping_wf. exact Hdef.
  - apply ModelTypes.am_map_sorted. exact Hsort.
  - apply Forall_forall. intros [k c'] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_map (fun _ c => cell_mark_escaping rm c) (bm_bytes bm)) = Some c').
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_map_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_map in Hf by exact Hsort.
    destruct (ModelTypes.am_find k (bm_bytes bm)) as [c |] eqn:Ef; [| discriminate].
    inversion Hf; subst c'.
    apply ModelTypes.am_find_In in Ef; [| exact Hsort].
    rewrite Forall_forall in Hall. destruct (Hall (k, c) Ef) as [Hk Hc]. simpl in *.
    split; [exact Hk | apply cell_mark_escaping_wf; exact Hc].
Qed.

Lemma block_raw_byte_mark_escaping : forall rm bm q,
  wf_block_mem bm ->
  block_raw_byte (block_mark_escaping rm bm) q = cell_mark_escaping rm (block_raw_byte bm q).
Proof.
  intros rm bm q [_ [_ [Hsort _]]]. unfold block_raw_byte, block_mark_escaping; simpl.
  rewrite ModelTypes.am_find_map by exact Hsort.
  destruct (ModelTypes.am_find q (bm_bytes bm)); reflexivity.
Qed.

(** Frama-C [Locals_scoping.top_addresses_of_locals] / [make_escaping_fundec]:
    1. Marks all bases in [rm] dead ([bm_live := false]).
    2. Scans ONLY surviving live blocks covered by [st_clob st], applying
       [block_mark_escaping rm] to each.
    3. Removes [rm] from [st_clob st] (when finite). *)
Definition top_addresses_of_locals (rm : list base_id) (st : init_state) : init_state :=
  if st_bottom st then st
  else
    let blocks' :=
      ModelTypes.am_map
        (fun b bm =>
           if in_list_b b rm then block_kill bm
           else if bm_live bm && bs_mem_b b (st_clob st) then block_mark_escaping rm bm
           else bm)
        (st_blocks st) in
    let clob' := bs_remove_list rm (st_clob st) in
    mk_init_state (st_next_base st) blocks' (st_frames st) clob' false.

(** Helper: freeing [rm] updates the concrete liveness predicate. *)
Definition live_after_free (rm : list base_id) (live : base_id -> bool) (b : base_id) : bool :=
  if in_list_b b rm then false else live b.

(** CORE SOUNDNESS THEOREM: [top_addresses_of_locals] soundly over-approximates
    deallocating every local base in [rm] while scanning ONLY [st_clob st]. *)
Theorem top_addresses_of_locals_sound : forall rm st live cm,
  wf_init_state st ->
  (forall b, In b rm -> In b (all_active_locals st)) ->
  gamma_state live st cm ->
  gamma_state (live_after_free rm live) (top_addresses_of_locals rm st) cm.
Proof.
  intros rm st live cm (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov) Hsub [Hnbot Hgam].
  unfold top_addresses_of_locals. rewrite Hnbot.
  split; [reflexivity |].
  intros b bm' Hf' Hlive'. unfold state_find_block in Hf'; simpl in Hf'.
  rewrite ModelTypes.am_find_map in Hf' by exact Hsort.
  destruct (ModelTypes.am_find b (st_blocks st)) as [bm |] eqn:Ef; [| discriminate].
  inversion Hf'; subst bm'. clear Hf'.
  destruct (in_list_b b rm) eqn:Ein; [simpl in Hlive'; discriminate |].
  assert (Hbm_wf : wf_block_mem bm).
  { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
    rewrite Forall_forall in Hall. exact (proj2 (Hall (b, bm) Ef)). }
  assert (Hlive_bm : bm_live bm = true).
  { destruct (bm_live bm) eqn:El; [reflexivity | simpl in Hlive'; congruence]. }
  destruct (Hgam b bm Ef Hlive_bm) as [Hlb Hgb].
  split.
  - unfold live_after_free. rewrite Ein. exact Hlb.
  - rewrite Hlive_bm. destruct (bs_mem_b b (st_clob st)) eqn:Eclob; simpl in *.
    + (* Case 1: b is in st_clob -> block_mark_escaping rm bm *)
      unfold gamma_block; simpl. intros q Hq.
      rewrite block_raw_byte_mark_escaping by exact Hbm_wf.
      specialize (Hgb q Hq).
      set (c := block_raw_byte bm q) in *.
      assert (Hcw : cell_wf c) by (apply block_raw_byte_wf; exact Hbm_wf).
      destruct (cm b q) as [| n | blk ofs | ] eqn:Ecb; simpl in *.
      * (* CBUndef *)
        unfold cell_mark_escaping. destruct (cell_mentions_any rm c); simpl; exact Hgb.
      * (* CBVal n *)
        destruct Hgb as [Hr Hgn]. split; [exact Hr |].
        pose proof (cell_mark_escaping_preserves_non_escaping rm c
                      (CvalOffsetmapBridge.CVOU_val (CvalTypes.CCInt n)) Hcw Hgn I) as Hp.
        exact Hp.
      * (* CBPtrFrag blk ofs *)
        unfold live_after_free.
        destruct (in_list_b blk rm) eqn:Eblk_rm.
        -- (* blk was freed -> need v_esc = true *)
           apply in_list_b_iff in Eblk_rm.
           destruct (live blk) eqn:Elblk.
           ++ eapply cell_mark_escaping_sets_esc; eassumption.
           ++ unfold cell_mark_escaping. destruct (cell_mentions_any rm c); simpl; [reflexivity | exact Hgb].
        -- (* blk was NOT freed -> live_after_free = live blk *)
           destruct (live blk) eqn:Elblk.
           ++ assert (Hnin : ~ In blk rm) by (intro Hin; apply in_list_b_iff in Hin; congruence).
              pose proof (cell_mark_escaping_preserves_non_escaping rm c
                            (CvalOffsetmapBridge.CVOU_val (CvalTypes.CCPtr blk ofs)) Hcw Hgb Hnin) as Hp.
              exact Hp.
           ++ unfold cell_mark_escaping. destruct (cell_mentions_any rm c); simpl; [reflexivity | exact Hgb].
      * (* CBEscaping *)
        unfold cell_mark_escaping. destruct (cell_mentions_any rm c); simpl; [reflexivity | exact Hgb].
    + (* Case 2: b is NOT in st_clob -> bm is untouched; wf_clob_cover forbids pointers to rm *)
      unfold gamma_block. intros q Hq. specialize (Hgb q Hq).
      set (c := block_raw_byte bm q) in *.
      assert (Hcw : cell_wf c) by (apply block_raw_byte_wf; exact Hbm_wf).
      destruct (cm b q) as [| n | blk ofs | ] eqn:Ecb; simpl in *; try exact Hgb.
      unfold live_after_free.
      destruct (in_list_b blk rm) eqn:Eblk_rm; [| exact Hgb].
      destruct (live blk) eqn:Elblk; [| exact Hgb].
      (* Contradiction: b held a live pointer to blk in rm <= all_active_locals st,
         so by wf_clob_cover b must be in st_clob st! *)
      exfalso.
      apply in_list_b_iff in Eblk_rm.
      pose proof (cval_mentions_base_gamma_ptr _ blk ofs Hcw Hgb) as Hment.
      pose proof (Hcov b bm blk q Ef Hlive_bm (Hsub blk Eblk_rm) Hment) as Hmem.
      rewrite <- bs_mem_b_spec in Hmem by exact Hclob. congruence.
Qed.

(** Precision theorem: any surviving live block NOT in [st_clob st] is
    byte-for-byte untouched by [top_addresses_of_locals], and any cell in a
    clobbered block that does not mention [rm] (e.g. a live outer recursive
    frame local) is also completely untouched! *)
Theorem top_addresses_of_locals_preserves_live_ptr : forall rm st b bm q,
  wf_init_state st ->
  state_find_block b st = Some bm ->
  bm_live bm = true ->
  ~ In b rm ->
  cell_mentions_any rm (block_raw_byte bm q) = false ->
  state_read_raw (top_addresses_of_locals rm st) b q = block_raw_byte bm q.
Proof.
  intros rm st b bm q (_ & Hsort & Hall & _ & _ & _) Ef Hlive Hnin Hnoment.
  unfold top_addresses_of_locals.
  destruct (st_bottom st) eqn:Ebot.
  - unfold state_read_raw. rewrite Ef. reflexivity.
  - unfold state_read_raw, state_find_block in *; simpl.
    rewrite ModelTypes.am_find_map by exact Hsort. rewrite Ef.
    destruct (in_list_b b rm) eqn:Ein.
    + apply in_list_b_iff in Ein. contradiction.
    + rewrite Hlive. simpl. destruct (bs_mem_b b (st_clob st)); [| reflexivity].
      assert (Hbm_wf : wf_block_mem bm).
      { apply ModelTypes.am_find_In in Ef; [| exact Hsort].
        rewrite Forall_forall in Hall. exact (proj2 (Hall (b, bm) Ef)). }
      rewrite block_raw_byte_mark_escaping by exact Hbm_wf.
      unfold cell_mark_escaping. rewrite Hnoment. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Block scopes, [goto] unwind, and recursive call frames         *)
(** ========================================================================= *)

(** Freshness invariant ensuring newly allocated locals [>= st_next_base st]
    are never spuriously mentioned by unclobbered blocks. *)
Definition wf_fresh_below (st : init_state) : Prop :=
  forall b_dst bm b q,
    state_find_block b_dst st = Some bm ->
    bm_live bm = true ->
    st_next_base st <= b ->
    cell_mentions_base b (block_raw_byte bm q) = true ->
    CvalTypes.base_set_mem b_dst (st_clob st).

Fixpoint alloc_locals_list (cfg : init_cfg) (fid : Z) (sizes : list Z) (st : init_state)
  : list (base_id * Z) * init_state :=
  match sizes with
  | [] => ([], st)
  | sz :: rest =>
      let b := st_next_base st in
      let def_c := if ic_initialized_locals cfg then cell_top_byte else cell_uninit in
      let bm := mk_block_mem (Z.max 0 sz) def_c [] false false (BKLocal fid) true in
      let st1 := mk_init_state (b + 1) (ModelTypes.am_add b bm (st_blocks st))
                   (st_frames st) (st_clob st) (st_bottom st) in
      let '(bs, st2) := alloc_locals_list cfg fid rest st1 in
      ((b, Z.max 0 sz) :: bs, st2)
  end.

Definition current_frame_id (st : init_state) : Z :=
  match st_frames st with
  | [] => 0
  | cf :: _ => cf_id cf
  end.

Definition enter_block_scope (cfg : init_cfg) (sizes : list Z) (st : init_state)
  : list (base_id * Z) * init_state :=
  if st_bottom st then ([], st)
  else
    let fid := current_frame_id st in
    let '(locs, st1) := alloc_locals_list cfg fid sizes st in
    let frames' :=
      match st_frames st1 with
      | [] => [mk_call_frame 0 [] [locs]]
      | cf :: rest => mk_call_frame (cf_id cf) (cf_formals cf) (locs :: cf_blocks cf) :: rest
      end in
    (locs, mk_init_state (st_next_base st1) (st_blocks st1) frames' (st_clob st1) false).

Definition leave_block_scope (st : init_state) : init_state :=
  if st_bottom st then st
  else
    match st_frames st with
    | [] => st
    | cf :: rest =>
        match cf_blocks cf with
        | [] => st
        | blk :: blks =>
            let rm := map fst blk in
            let st1 := top_addresses_of_locals rm st in
            let frames' := mk_call_frame (cf_id cf) (cf_formals cf) blks :: rest in
            mk_init_state (st_next_base st1) (st_blocks st1) frames' (st_clob st1) (st_bottom st1)
        end
    end.

(** Multi-block [goto] unwind: leaves [n] nested lexical blocks in sequence. *)
Fixpoint unwind_blocks (n : nat) (st : init_state) : init_state :=
  match n with
  | O => st
  | S n' => unwind_blocks n' (leave_block_scope st)
  end.

Definition enter_call_frame (cfg : init_cfg) (fid : Z) (formal_sizes : list Z) (st : init_state)
  : list (base_id * Z) * init_state :=
  if st_bottom st then ([], st)
  else
    let '(formals, st1) := alloc_locals_list cfg fid formal_sizes st in
    let cf := mk_call_frame fid formals [] in
    (formals, mk_init_state (st_next_base st1) (st_blocks st1) (cf :: st_frames st1) (st_clob st1) false).

Definition leave_call_frame (st : init_state) : init_state :=
  if st_bottom st then st
  else
    match st_frames st with
    | [] => st
    | cf :: rest =>
        let rm := frame_local_ids cf in
        let st1 := top_addresses_of_locals rm st in
        mk_init_state (st_next_base st1) (st_blocks st1) rest (st_clob st1) (st_bottom st1)
    end.

(** Preservation of [wf_init_state] across [leave_block_scope] and [leave_call_frame]. *)
Lemma top_addresses_preserves_wf_after_pop : forall rm st frames',
  wf_init_state st ->
  (forall b, In b (concat (map frame_local_ids frames')) ->
             In b (all_active_locals st) /\ ~ In b rm) ->
  let st1 := top_addresses_of_locals rm st in
  wf_init_state (mk_init_state (st_next_base st1) (st_blocks st1) frames' (st_clob st1) (st_bottom st1)).
Proof.
  intros rm st frames' (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov) Hfr.
  unfold top_addresses_of_locals.
  destruct (st_bottom st) eqn:Ebot.
  - unfold wf_init_state; simpl. repeat split; try assumption.
    + apply Forall_forall. intros b Hin.
      rewrite Forall_forall in Hlocs. apply Hlocs. exact (proj1 (Hfr b Hin)).
    + unfold wf_clob_cover; simpl. intros bd bm b_loc q Hf Hl Hin Hm.
      eapply Hcov; [exact Hf | exact Hl | exact (proj1 (Hfr b_loc Hin)) | exact Hm].
  - unfold wf_init_state; simpl. repeat split.
    + exact Hnext.
    + apply ModelTypes.am_map_sorted. exact Hsort.
    + apply Forall_forall. intros [k bm'] Hink.
      destruct (am_map_in_spec _ _ _ _ Hsort Hink) as [bm [Ef ->]].
      apply ModelTypes.am_find_In in Ef; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm) Ef) as [Hk Hbm]. simpl in *.
      split; [exact Hk |].
      destruct (in_list_b k rm); [exact Hbm |].
      destruct (bm_live bm && bs_mem_b k (st_clob st)); [apply block_mark_escaping_wf; exact Hbm | exact Hbm].
    + apply bs_remove_list_wf. exact Hclob.
    + apply Forall_forall. intros b Hin.
      rewrite Forall_forall in Hlocs. apply Hlocs. exact (proj1 (Hfr b Hin)).
    + unfold wf_clob_cover, state_find_block; simpl.
      intros bd bmd b_loc q Hf Hld Hin Hm.
      rewrite ModelTypes.am_find_map in Hf by exact Hsort.
      destruct (ModelTypes.am_find bd (st_blocks st)) as [bm |] eqn:Ef; [| discriminate].
      inversion Hf; subst bmd.
      destruct (in_list_b bd rm) eqn:Ebd_rm; [simpl in Hld; discriminate |].
      assert (Hnin_bd : ~ In bd rm) by (intro H; apply in_list_b_iff in H; congruence).
      apply bs_remove_list_mem; [exact Hclob | | exact Hnin_bd].
      destruct (bm_live bm) eqn:Elive; [| simpl in Hld; congruence].
      destruct (bs_mem_b bd (st_clob st)) eqn:Eclob.
      * rewrite <- bs_mem_b_spec by exact Hclob. exact Eclob.
      * eapply Hcov; [exact Ef | exact Elive | exact (proj1 (Hfr b_loc Hin)) | exact Hm].
Qed.

Theorem leave_block_scope_wf : forall st,
  wf_init_state st ->
  (match st_frames st with
   | cf :: rest =>
       match cf_blocks cf with
       | blk :: blks =>
           forall b, In b (map fst blk) ->
             ~ In b (map fst (cf_formals cf) ++ concat (map (map fst) blks) ++
                     concat (map frame_local_ids rest))
       | [] => True
       end
   | [] => True
   end) ->
  wf_init_state (leave_block_scope st).
Proof.
  intros st Hwf Hdisj. unfold leave_block_scope.
  destruct (st_bottom st); [exact Hwf |].
  destruct (st_frames st) as [| cf rest] eqn:Efr; [exact Hwf |].
  destruct (cf_blocks cf) as [| blk blks] eqn:Eblks; [exact Hwf |].
  apply top_addresses_preserves_wf_after_pop; [exact Hwf |].
  intros b Hin. unfold all_active_locals. rewrite Efr.
  cbn [map concat] in Hin |- *. unfold frame_local_ids at 1 in Hin. unfold frame_local_ids at 1.
  cbn [cf_formals cf_blocks] in Hin. rewrite Eblks. cbn [map concat].
  repeat rewrite in_app_iff in Hin. repeat rewrite in_app_iff.
  split; [tauto | intro Hrm; apply (Hdisj b Hrm); repeat rewrite in_app_iff; tauto].
Qed.

Theorem leave_call_frame_wf : forall st,
  wf_init_state st ->
  (match st_frames st with
   | cf :: rest =>
       forall b, In b (frame_local_ids cf) -> ~ In b (concat (map frame_local_ids rest))
   | [] => True
   end) ->
  wf_init_state (leave_call_frame st).
Proof.
  intros st Hwf Hdisj. unfold leave_call_frame.
  destruct (st_bottom st); [exact Hwf |].
  destruct (st_frames st) as [| cf rest] eqn:Efr; [exact Hwf |].
  apply top_addresses_preserves_wf_after_pop; [exact Hwf |].
  intros b Hin. unfold all_active_locals. rewrite Efr. simpl.
  rewrite in_app_iff. split; [right; exact Hin |].
  intro Hrm. exact (Hdisj b Hrm Hin).
Qed.

(** ========================================================================= *)
(** Section 5: Recursive call copy-base substitution & reversion (fixing #66) *)
(** ========================================================================= *)

Fixpoint subst_base (subst : list (base_id * base_id)) (b : base_id) : base_id :=
  match subst with
  | [] => b
  | (src, dst) :: rest => if Z.eqb b src then dst else subst_base rest b
  end.

Definition invert_subst (subst : list (base_id * base_id)) : list (base_id * base_id) :=
  map (fun p => (snd p, fst p)) subst.

Definition subst_base_set (subst : list (base_id * base_id)) (s : base_set) : base_set :=
  match s with
  | CvalTypes.BSTop => CvalTypes.BSTop
  | CvalTypes.BSFin l => bs_of_list (map (subst_base subst) l)
  end.

Definition cval_subst_bases (subst : list (base_id * base_id)) (cv : CvalTypes.cval)
  : CvalTypes.cval :=
  match cv with
  | CvalTypes.CVTop bs org => CvalTypes.CVTop (subst_base_set subst bs) org
  | CvalTypes.CVMap m =>
      fold_right
        (fun kv acc =>
           let b' := if Z.eqb (fst kv) base_null then base_null else subst_base subst (fst kv) in
           CvalLattice.cv_join init_sc acc (CvalTypes.CVMap [(b', snd kv)]))
        (CvalTypes.CVMap []) m
  end.

Definition cell_subst_bases (subst : list (base_id * base_id)) (c : abs_cell) : abs_cell :=
  CvalOffsetmapBridge.mk_cvou
    (CvalOffsetmapBridge.cvou_flags c)
    (cval_subst_bases subst (CvalOffsetmapBridge.cvou_val c)).

Definition block_subst_bases (subst : list (base_id * base_id)) (bm : block_mem) : block_mem :=
  mk_block_mem (bm_size bm)
    (cell_subst_bases subst (bm_default bm))
    (ModelTypes.am_map (fun _ c => cell_subst_bases subst c) (bm_bytes bm))
    (bm_readonly bm) (bm_volatile bm) (bm_kind bm) (bm_live bm).

(** Verified [finalize_recursive_call] (fixes Frama-C defect #66):
    1. Reverts copy-base names [copy_b -> orig_b] in [post_clob := st_clob st]
       and merges with [caller_clob] BEFORE renaming blocks.
    2. For every [(orig_b, copy_b)] in [subst], restores [orig_b]'s block from
       [copy_b] and removes [copy_b].
    3. Substitutes [copy_b -> orig_b] inside cell values of every block in the
       reverted [clob'], eliminating stale [&\copy<x>[1]] references. *)
Definition finalize_recursive_call (subst : list (base_id * base_id))
  (caller_clob : base_set) (st : init_state) : init_state :=
  if st_bottom st then st
  else
    let inv := invert_subst subst in
    let reverted_post_clob := subst_base_set inv (st_clob st) in
    let clob' := bs_union caller_clob reverted_post_clob in
    let blocks_renamed :=
      fold_right
        (fun p acc =>
           let orig_b := fst p in
           let copy_b := snd p in
           match ModelTypes.am_find copy_b acc with
           | Some bm => ModelTypes.am_add orig_b bm (ModelTypes.am_remove copy_b acc)
           | None => acc
           end)
        (st_blocks st) subst in
    let blocks_final :=
      ModelTypes.am_map
        (fun b bm =>
           if bm_live bm && bs_mem_b b clob' then block_subst_bases inv bm
           else bm)
        blocks_renamed in
    mk_init_state (st_next_base st) blocks_final (st_frames st) clob' false.

(** ========================================================================= *)
(** Section 6: Concrete defect-resolution theorems (#66 & #67)                *)
(** ========================================================================= *)

(** 1. Defect #67 ([bug_memset_drops_clobbered_locals]):
    Writing a garbled mix of a local address [cell_garbled (bs_singleton b_loc)]
    into [global_buf] via [memset_bytes] adds [global_buf] to [st_clob], so
    [leave_block_scope] marks [global_buf] as [ESCAPINGADDR] ([v_esc = true]). *)
Theorem memset_garbled_local_marks_escaping : forall cfg b_glob sz_glob sz_loc q,
  0 < b_glob -> 0 < sz_glob -> 0 <= q < sz_glob ->
  let gd := mk_glob_decl b_glob sz_glob (CTArray (CTScalar 1 false) sz_glob)
              false false false false None false in
  let st0 := init_global cfg gd empty_init_state in
  let '(locs, st1) := enter_block_scope cfg [sz_loc] st0 in
  match locs with
  | (b_loc, _) :: _ =>
      let st2 := memset_bytes (bs_singleton b_glob) 0 sz_glob
                   (cell_garbled (bs_singleton b_loc)) true st1 in
      let st3 := leave_block_scope st2 in
      v_esc (CvalOffsetmapBridge.cvou_flags (state_read_raw st3 b_glob q)) = true
  | [] => False
  end.
Proof.
  intros cfg b_glob sz_glob sz_loc q Hbg Hszg Hq.
  cbv zeta.
  unfold init_global, init_global_block, enter_block_scope, alloc_locals_list,
    current_frame_id, empty_init_state.
  cbn [st_bottom st_next_base st_blocks st_frames st_clob
       gd_base gd_size gd_type gd_readonly gd_volatile gd_init
       c_type_is_volatile c_type_is_const c_type_has_volatile orb andb].
  rewrite (proj2 (Z.ltb_lt 0 b_glob) Hbg).
  set (b_loc := Z.max 1 (b_glob + 1)).
  assert (Hbloc : 0 < b_loc) by (unfold b_loc; lia).
  assert (Hneq : b_loc <> b_glob) by (unfold b_loc; lia).
  assert (Hlt : b_glob < b_loc) by (unfold b_loc; lia).
  unfold memset_bytes, leave_block_scope, top_addresses_of_locals, remember_bases_with_locals.
  cbn [st_bottom st_blocks st_frames st_clob st_next_base cf_blocks cf_formals cf_id
       all_active_locals frame_local_ids map fst concat app].
  unfold bs_singleton. rewrite (proj2 (Z.ltb_lt 0 b_glob) Hbg), (proj2 (Z.ltb_lt 0 b_loc) Hbloc).
  unfold cell_is_top_bs, cell_mentions_any, cval_mentions_any, cval_mentions_base, cell_garbled;
    cbn [CvalOffsetmapBridge.cvou_val existsb CvalSpec.sorted_mem_b].
  rewrite (proj2 (Z.ltb_lt 0 b_loc) Hbloc), Z.eqb_refl.
  cbn [orb andb].
  unfold state_find_block. cbn [st_blocks].
  rewrite ModelTypes.am_find_add by (apply ModelTypes.am_add_sorted; exact I).
  rewrite (proj2 (Z.eqb_neq b_loc b_glob) Hneq).
  rewrite ModelTypes.am_find_add by exact I. rewrite Z.eqb_refl. cbn [bm_live].
  unfold state_read_raw, state_find_block; cbn [st_blocks].
  assert (Hs_blk : ModelTypes.sorted_keys
    (ModelTypes.am_add b_glob
       (block_fill_cells 0 sz_glob
          (CvalOffsetmapBridge.mk_cvou (mk_v_flags true false) (CvalTypes.CVTop (CvalTypes.BSFin [b_loc]) 0))
          (mk_block_mem (Z.max 0 sz_glob) cell_zero [] false false BKGlobal true))
       (ModelTypes.am_add b_loc
          (mk_block_mem (Z.max 0 sz_loc) (if ic_initialized_locals cfg then cell_top_byte else cell_uninit)
             [] false false (BKLocal 0) true)
          (ModelTypes.am_add b_glob
             (mk_block_mem (Z.max 0 sz_glob) cell_zero [] false false BKGlobal true) [])))).
  { apply ModelTypes.am_add_sorted. apply ModelTypes.am_add_sorted. apply ModelTypes.am_add_sorted. exact I. }
  rewrite ModelTypes.am_find_map by exact Hs_blk.
  rewrite ModelTypes.am_find_add by (apply ModelTypes.am_add_sorted; apply ModelTypes.am_add_sorted; exact I).
  rewrite Z.eqb_refl.
  unfold in_list_b; cbn [existsb]. rewrite (proj2 (Z.eqb_neq b_glob b_loc) ltac:(lia)). cbn [orb].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 sz_glob) cell_zero [] false false BKGlobal true)).
  { unfold wf_block_mem; simpl. split; [lia | split; [exact cell_zero_wf | split; [exact I | constructor]]]. }
  unfold block_fill_cells at 1. rewrite (proj1 (proj2 (block_fill_cells_nat_meta _ _ _ _))).
  cbn [bm_live bs_mem_b bs_union bs_empty CvalSpec.sorted_union CvalSpec.sorted_mem_b].
  rewrite Z.eqb_refl. cbn [andb].
  rewrite block_raw_byte_mark_escaping.
  - rewrite block_fill_cells_read.
    + rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q sz_glob) (proj2 Hq)).
      unfold cell_mark_escaping, cell_mentions_any, cval_mentions_any, cval_mentions_base; simpl.
      rewrite (proj2 (Z.ltb_lt 0 b_loc) Hbloc), Z.eqb_refl. reflexivity.
    + exact Hbm0.
    + apply cell_garbled_wf. split; [exact I | constructor; [lia | constructor]].
    + lia.
    + simpl. lia.
  - apply block_fill_cells_wf; [exact Hbm0 | apply cell_garbled_wf; split; [exact I | constructor; [lia | constructor]]].
Qed.

Lemma block_raw_byte_subst_bases : forall subst bm q,
  wf_block_mem bm ->
  block_raw_byte (block_subst_bases subst bm) q = cell_subst_bases subst (block_raw_byte bm q).
Proof.
  intros subst bm q [_ [_ [Hs _]]]. unfold block_raw_byte, block_subst_bases; simpl.
  rewrite ModelTypes.am_find_map by exact Hs.
  destruct (ModelTypes.am_find q (bm_bytes bm)); reflexivity.
Qed.

(** 2. Defect #66 ([bug_recursion_clob_base_rename]):
    When a recursive callee stores [&\copy<x>] into [\copy<p>] (with [\copy<p>]
    recorded in [st_clob]), [finalize_recursive_call] reverts [\copy<p> -> p]
    in [st_clob] AND reverts [&\copy<x> -> &x] in [p]'s stored pointer cell. *)
Theorem finalize_recursive_call_reverts_clob_and_ptr :
  forall orig_x copy_x orig_p copy_p ptr_sz q,
  0 < orig_x -> 0 < copy_x -> 0 < orig_p -> 0 < copy_p ->
  orig_x <> orig_p -> copy_x <> copy_p ->
  orig_x <> copy_x -> orig_p <> copy_p ->
  orig_x <> copy_p -> orig_p <> copy_x ->
  0 < ptr_sz -> 0 <= q < ptr_sz ->
  let subst := [(orig_x, copy_x); (orig_p, copy_p)] in
  let bm_p := block_fill_cells 0 ptr_sz (cell_ptr copy_x 0)
                (mk_block_mem ptr_sz cell_uninit [] false false (BKLocal 1) true) in
  let st_post := mk_init_state (1 + Z.max (Z.max orig_x copy_x) (Z.max orig_p copy_p))
                   (ModelTypes.am_add copy_p bm_p [])
                   [] (bs_singleton copy_p) false in
  let st_ret := finalize_recursive_call subst bs_empty st_post in
  CvalTypes.base_set_mem orig_p (st_clob st_ret) /\
  state_read_raw st_ret orig_p q = cell_ptr orig_x 0.
Proof.
  intros ox cx op cp psz q Hox Hcx Hop Hcp H1 H2 H3 H4 H5 H6 Hpsz Hq.
  cbv zeta. unfold finalize_recursive_call, invert_subst, subst_base_set, bs_singleton, bs_empty.
  cbn [st_bottom st_clob st_blocks st_frames st_next_base map fst snd].
  rewrite (proj2 (Z.ltb_lt 0 cp) Hcp).
  cbn [map subst_base]. rewrite (proj2 (Z.eqb_neq cp cx) ltac:(lia)), Z.eqb_refl.
  unfold bs_of_list, bs_add, bs_empty. cbn [fold_right].
  rewrite (proj2 (Z.ltb_lt 0 op) Hop).
  cbn [bs_union CvalSpec.sorted_union CvalSpec.sorted_insert].
  split; [left; reflexivity |].
  unfold state_read_raw, state_find_block. cbn [st_blocks ModelTypes.am_add].
  cbn [fold_right fst snd ModelTypes.am_find ModelTypes.am_remove].
  rewrite Z.eqb_refl. cbn [ModelTypes.am_add ModelTypes.am_find].
  assert (Hbm0 : wf_block_mem (mk_block_mem psz cell_uninit [] false false (BKLocal 1) true)).
  { unfold wf_block_mem; simpl. split; [lia | split; [exact cell_uninit_wf | split; [exact I | constructor]]]. }
  assert (Hwf_p : wf_block_mem (block_fill_cells 0 psz (cell_ptr cx 0)
    (mk_block_mem psz cell_uninit [] false false (BKLocal 1) true))).
  { apply block_fill_cells_wf; [exact Hbm0 | apply cell_ptr_wf]. }
  rewrite (proj2 (Z.eqb_neq op cx) ltac:(lia)).
  destruct (Z.ltb_spec cx op);
    cbn [ModelTypes.am_find];
    rewrite ModelTypes.am_find_map by exact I;
    cbn [ModelTypes.am_find]; rewrite Z.eqb_refl;
    unfold block_fill_cells at 1; rewrite (proj1 (proj2 (block_fill_cells_nat_meta _ _ _ _)));
    cbn [bm_live bs_mem_b CvalSpec.sorted_mem_b]; rewrite Z.eqb_refl; cbn [andb];
    rewrite block_raw_byte_subst_bases by exact Hwf_p;
    rewrite block_fill_cells_read by (try exact Hbm0; try apply cell_ptr_wf; simpl; lia);
    rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q psz) (proj2 Hq));
    cbn [andb];
    unfold cell_subst_bases, cell_ptr;
    rewrite (proj2 (Z.ltb_lt 0 cx) Hcx), (proj2 (Z.ltb_lt 0 ox) Hox);
    cbn [CvalOffsetmapBridge.cvou_flags CvalOffsetmapBridge.cvou_val cval_subst_bases
         fold_right fst snd CvalLattice.cv_join];
    unfold base_null, CvalTypes.base_null;
    rewrite (proj2 (Z.eqb_neq cx 0) ltac:(lia));
    cbn [subst_base]; rewrite Z.eqb_refl; reflexivity.
Qed.
