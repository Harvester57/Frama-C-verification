(** * LibEntryInit: verified [-lib-entry] abstract global & formal state construction.

    Models Frama-C 34.0~beta Eva's [-lib-entry] initialization
    ([engine/initialization.ml], [domains/cvalue/cvalue_init.ml]), including:
    - bounded recursive pointer-graph generation parameterized by
      [ic_context_depth], [ic_context_width], and [ic_valid_pointers];
    - sound 3-way [-warn-special-float] handling ([SFAll | SFNoNan | SFFinite])
      using [FvalVerified.FvalSpec] directly (fixing Frama-C defect #65);
    - sound non-[const] union handling that never overwrites overlapping mutable
      union members with a [const] member's initializer (fixing defect #63);
    - sound [fc_mutable] char-array [CIString] handling without aborting
      (fixing defect #64);
    - [void*] garbled-mix hidden target, function-pointer [NULL], zero-length /
      flexible arrays, and [main] formal parameter construction.

    All theorems are 100% discrete and [Closed under the global context]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require IvalSpec.
From FvalVerified Require Import FvalFloat.
From FvalVerified Require FvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.
From InitScopingVerified Require Import InitScopingTypes GlobalInit.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Special-float-aware float abstract values (fixing #65)         *)
(** ========================================================================= *)

Lemma init_f32_prec : 1 < 24. Proof. lia. Qed.
Lemma init_f32_emax : 24 < 128. Proof. lia. Qed.
Lemma init_f64_prec : 1 < 53. Proof. lia. Qed.
Lemma init_f64_emax : 53 < 1024. Proof. lia. Qed.

Definition lib_entry_fval32 (sf : special_float_mode) : FvalSpec.fval 24 128 :=
  match sf with
  | SFAll => FvalSpec.top 24 128
  | SFNoNan => FvalSpec.FItv (flt_neg_inf 24 128) (flt_pos_inf 24 128) false
  | SFFinite => FvalSpec.top_finite 24 128 init_f32_prec init_f32_emax
  end.

Definition lib_entry_fval64 (sf : special_float_mode) : FvalSpec.fval 53 1024 :=
  match sf with
  | SFAll => FvalSpec.top 53 1024
  | SFNoNan => FvalSpec.FItv (flt_neg_inf 53 1024) (flt_pos_inf 53 1024) false
  | SFFinite => FvalSpec.top_finite 53 1024 init_f64_prec init_f64_emax
  end.

Definition lib_entry_float_cell (sf : special_float_mode) (sz : Z) : abs_cell :=
  if Z.eqb sz 4 then
    CvalOffsetmapBridge.mk_cvou (mk_v_flags true false)
      (CvalTypes.CVMap [(base_null, CvalTypes.IFloat32 (lib_entry_fval32 sf))])
  else if Z.eqb sz 8 then
    CvalOffsetmapBridge.mk_cvou (mk_v_flags true false)
      (CvalTypes.CVMap [(base_null, CvalTypes.IFloat64 (lib_entry_fval64 sf))])
  else cell_top_byte.

Lemma flt_le_neg_pos_inf : forall prec emax,
  flt_le (flt_neg_inf prec emax) (flt_pos_inf prec emax).
Proof.
  intros prec emax. unfold flt_le, flt_neg_inf, flt_pos_inf, flt_is_nan, flt_total_compare; simpl.
  repeat split; try reflexivity. intro H; discriminate.
Qed.

Theorem lib_entry_fval32_wf : forall sf, FvalSpec.wf (lib_entry_fval32 sf).
Proof.
  intros []; unfold lib_entry_fval32, FvalSpec.wf, FvalSpec.top, FvalSpec.top_finite.
  - apply flt_le_neg_pos_inf.
  - apply flt_le_neg_pos_inf.
  - apply FvalSpec.top_finite_wf.
Qed.

Theorem lib_entry_fval64_wf : forall sf, FvalSpec.wf (lib_entry_fval64 sf).
Proof.
  intros []; unfold lib_entry_fval64, FvalSpec.wf, FvalSpec.top, FvalSpec.top_finite.
  - apply flt_le_neg_pos_inf.
  - apply flt_le_neg_pos_inf.
  - apply FvalSpec.top_finite_wf.
Qed.

Theorem lib_entry_float_cell_wf : forall sf sz, cell_wf (lib_entry_float_cell sf sz).
Proof.
  intros sf sz. unfold lib_entry_float_cell.
  destruct (Z.eqb sz 4).
  - unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
    split; [exact I |]. constructor; [| constructor].
    unfold CvalTypes.wf_cval_entry, base_null, CvalTypes.base_null; simpl.
    repeat split; try lia; try exact I.
    apply lib_entry_fval32_wf.
  - destruct (Z.eqb sz 8).
    + unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
      split; [exact I |]. constructor; [| constructor].
      unfold CvalTypes.wf_cval_entry, base_null, CvalTypes.base_null; simpl.
      repeat split; try lia; try exact I.
      apply lib_entry_fval64_wf.
    + exact cell_top_byte_wf.
Qed.

Theorem lib_entry_fval64_all_sound : forall (f : flt 53 1024),
  FvalSpec.gamma (lib_entry_fval64 SFAll) f.
Proof.
  intro f. unfold lib_entry_fval64. apply FvalSpec.top_sound; lia.
Qed.

Theorem lib_entry_fval64_nonan_inf_sound : forall (s : bool),
  FvalSpec.gamma (lib_entry_fval64 SFNoNan) (flt_inf 53 1024 s).
Proof.
  intros []; unfold lib_entry_fval64, FvalSpec.gamma, flt_le, flt_neg_inf, flt_pos_inf,
    flt_inf, flt_is_nan, flt_total_compare; simpl;
    repeat split; try reflexivity; intro H; discriminate.
Qed.

Theorem lib_entry_fval64_finite_sound : forall sf (f : flt 53 1024),
  flt_is_finite 53 1024 f = true ->
  FvalSpec.gamma (lib_entry_fval64 sf) f.
Proof.
  intros [] f Hfin.
  - apply FvalSpec.top_sound; lia.
  - unfold lib_entry_fval64, FvalSpec.gamma.
    destruct f as [[] | s | | [] m e Hcan]; simpl in Hfin; try discriminate;
      unfold flt_is_nan, flt_le, flt_neg_inf, flt_pos_inf, flt_total_compare; simpl;
      repeat split; try reflexivity; intro H; discriminate.
  - apply FvalSpec.top_finite_sound; [exact Hfin | ..]; try lia.
Qed.

(** ========================================================================= *)
(** Section 2: Fully-const classification & padding helpers                   *)
(** ========================================================================= *)

(** A global declaration is fully constant (so [-lib-entry] retains its static
    initializer rather than abstracting it) iff it is [const]-qualified at the
    top level, has NO [fc_mutable] attribute, is NOT [extern], and contains NO
    [volatile] qualifiers anywhere.  Crucially:
    - a non-[const] union with a [const] member has [is_fully_const = false];
    - a [const] array with [fc_mutable] elements has [is_fully_const = false]. *)
Definition is_fully_const (gd : glob_decl) : bool :=
  (gd_readonly gd || c_type_is_const (gd_type gd)) &&
  negb (gd_fc_mutable gd) &&
  negb (gd_extern gd) &&
  negb (gd_volatile gd || c_type_has_volatile (gd_type gd)).

Definition lib_entry_padding_cell (pm : padding_mode) : abs_cell :=
  match pm with
  | PadInit => cell_top_byte
  | PadUninit => cell_uninit
  | PadMaybeInit => cell_join cell_top_byte cell_uninit
  end.

Lemma lib_entry_padding_cell_wf : forall pm, cell_wf (lib_entry_padding_cell pm).
Proof.
  intros []; simpl.
  - exact cell_top_byte_wf.
  - exact cell_uninit_wf.
  - apply cell_join_wf; [exact cell_top_byte_wf | exact cell_uninit_wf].
Qed.

(** Register a fresh target block (allocated during [-lib-entry] pointer-graph
    expansion) into [init_state], preserving [wf_init_state]. *)
Definition state_alloc_lib_target (bm : block_mem) (st : init_state) : base_id * init_state :=
  let b := st_next_base st in
  let blocks' := ModelTypes.am_add b bm (st_blocks st) in
  let clob' :=
    match st_frames st with
    | [] => st_clob st
    | _ => bs_add b (st_clob st)
    end in
  (b, mk_init_state (b + 1) blocks' (st_frames st) clob' (st_bottom st)).

Lemma state_alloc_lib_target_wf : forall bm st,
  wf_block_mem bm -> wf_init_state st ->
  let '(b, st') := state_alloc_lib_target bm st in
  0 < b /\ b = st_next_base st /\ wf_init_state st'.
Proof.
  intros bm st Hbm Hst. unfold state_alloc_lib_target.
  destruct Hst as (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  split; [lia | split; [reflexivity |]].
  unfold wf_init_state; simpl. repeat split.
  - lia.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm'] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add (st_next_base st) bm (st_blocks st)) = Some bm').
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec (st_next_base st) k) as [<- | Hne].
    + inversion Hf; subst. simpl. split; [lia | exact Hbm].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm') Hf) as [Hk Hw].
      simpl in *. split; [lia | exact Hw].
  - destruct (st_frames st); [exact Hclob | apply bs_add_wf; exact Hclob].
  - eapply Forall_impl; [| exact Hlocs]. intros b [Hb1 Hb2]. lia.
  - unfold wf_clob_cover, state_find_block; simpl.
    intros b_dst bm' b_loc q Hf Hlive Hin Hment.
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec (st_next_base st) b_dst) as [<- | Hne].
    + destruct (st_frames st) as [| f fs] eqn:Efr.
      * unfold all_active_locals in Hin; simpl in Hin; contradiction.
      * rewrite bs_add_mem by exact Hclob. left. split; [lia | reflexivity].
    + pose proof (Hcov b_dst bm' b_loc q Hf Hlive Hin Hment) as Hmem.
      destruct (st_frames st); [exact Hmem |].
      rewrite bs_add_mem by exact Hclob. right. exact Hmem.
Qed.

(** ========================================================================= *)
(** Section 3: Bounded recursive [-lib-entry] type initialization             *)
(** ========================================================================= *)

(** Summary cell used for tail elements of large arrays beyond [ic_context_width]. *)
Definition lib_entry_summary_cell (cfg : init_cfg) (t : c_type) : abs_cell :=
  match c_type_unqual t with
  | CTScalar _ _ => cell_top_byte
  | CTFloat sz => lib_entry_float_cell (ic_special_float cfg) sz
  | CTFunPtr => cell_zero
  | _ => if c_type_is_fully_arithmetic t then cell_top_byte else cell_garbled CvalTypes.BSTop
  end.

Lemma lib_entry_summary_cell_wf : forall cfg t, cell_wf (lib_entry_summary_cell cfg t).
Proof.
  intros cfg t. unfold lib_entry_summary_cell.
  destruct (c_type_unqual t);
    try exact cell_top_byte_wf;
    try exact cell_zero_wf;
    try apply lib_entry_float_cell_wf;
    destruct (c_type_is_fully_arithmetic t);
    try exact cell_top_byte_wf; apply cell_garbled_wf; exact I.
Qed.

(** Generic bounded indexed iteration over [(block_mem * init_state)]. *)
Fixpoint iter_idx_nat (step : Z -> block_mem -> init_state -> block_mem * init_state)
  (idx : Z) (n : nat) (bm : block_mem) (st : init_state) : block_mem * init_state :=
  match n with
  | O => (bm, st)
  | S n' =>
      let '(bm', st') := step idx bm st in
      iter_idx_nat step (idx + 1) n' bm' st'
  end.

Lemma iter_idx_nat_wf : forall step idx n bm st,
  (forall i b s, wf_block_mem b -> wf_init_state s ->
     let '(b', s') := step i b s in wf_block_mem b' /\ wf_init_state s') ->
  wf_block_mem bm -> wf_init_state st ->
  let '(bm', st') := iter_idx_nat step idx n bm st in
  wf_block_mem bm' /\ wf_init_state st'.
Proof.
  intros step idx n. revert idx.
  induction n as [| n' IH]; intros idx bm st Hstep Hbm Hst; simpl; [split; assumption |].
  pose proof (Hstep idx bm st Hbm Hst) as H1.
  destruct (step idx bm st) as [bm1 st1]. destruct H1 as [Hbm1 Hst1].
  apply IH; assumption.
Qed.

(** Mutual structural recursion over [c_type] and [c_field_list], parameterized
    by an optional recursive pointer-target initializer [rec_ptr].  When
    [rec_ptr = None] (depth limit reached), [CTPtr] falls back to [cell_zero]
    (if [ic_valid_pointers]) or [cell_garbled BSTop]. *)
Fixpoint lib_entry_init_type_rec
  (rec_ptr : option (c_type -> Z -> block_mem -> init_state -> block_mem * init_state))
  (cfg : init_cfg) (t : c_type) (bo : Z) (bm0 : block_mem) (st0 : init_state)
  : block_mem * init_state :=
  let ptr_sz := Z.max 0 (ic_ptr_size cfg) in
  let width := Z.max 1 (ic_context_width cfg) in
  match t with
  | CTScalar sz _ =>
      (block_fill_cells bo sz cell_top_byte bm0, st0)
  | CTFloat sz =>
      (block_fill_cells bo sz (lib_entry_float_cell (ic_special_float cfg) sz) bm0, st0)
  | CTFunPtr =>
      (block_fill_cells bo ptr_sz cell_zero bm0, st0)
  | CTVoidPtr =>
      let tgt_bm := mk_block_mem width (cell_garbled CvalTypes.BSTop) [] false false BKLibTarget true in
      let '(b_tgt, st1) := state_alloc_lib_target tgt_bm st0 in
      let pcell :=
        if ic_valid_pointers cfg then cell_garbled (bs_singleton b_tgt)
        else cell_join cell_zero (cell_garbled (bs_singleton b_tgt)) in
      (block_fill_cells bo ptr_sz pcell bm0, st1)
  | CTPtr target target_const =>
      match rec_ptr with
      | None =>
          let pcell :=
            if ic_valid_pointers cfg then cell_zero
            else cell_garbled CvalTypes.BSTop in
          (block_fill_cells bo ptr_sz pcell bm0, st0)
      | Some step_tgt =>
          let elem_sz := Z.max 1 (c_type_size ptr_sz target) in
          let tgt_sz := width * elem_sz in
          let tgt_vol := c_type_is_volatile target in
          let tgt_def := lib_entry_padding_cell (ic_padding_mode cfg) in
          let tgt_bm0 := mk_block_mem tgt_sz tgt_def [] target_const tgt_vol BKLibTarget true in
          let '(tgt_bm1, st1) :=
            iter_idx_nat
              (fun idx bma sta => step_tgt target (idx * elem_sz) bma sta)
              0 (Z.to_nat width) tgt_bm0 st0 in
          let '(b_tgt, st2) := state_alloc_lib_target tgt_bm1 st1 in
          let pcell :=
            if ic_valid_pointers cfg then cell_ptr b_tgt 0
            else cell_join cell_zero (cell_ptr b_tgt 0) in
          (block_fill_cells bo ptr_sz pcell bm0, st2)
      end
  | CTArray elem len =>
      if Z.leb len 0 then (bm0, st0)
      else
        let elem_sz := c_type_size ptr_sz elem in
        let precise := Z.min len width in
        let '(bm1, st1) :=
          iter_idx_nat
            (fun idx bma sta => lib_entry_init_type_rec rec_ptr cfg elem (bo + idx * elem_sz) bma sta)
            0 (Z.to_nat precise) bm0 st0 in
        let tail_bytes := Z.max 0 ((len - precise) * elem_sz) in
        if Z.ltb 0 tail_bytes then
          (block_fill_cells (bo + precise * elem_sz) tail_bytes
             (lib_entry_summary_cell cfg elem) bm1, st1)
        else (bm1, st1)
  | CTStruct _ fields =>
      lib_entry_init_fields_rec rec_ptr cfg fields bo bm0 st0
  | CTUnion total_sz _ =>
      let ucell :=
        if c_type_is_fully_arithmetic t then cell_top_byte
        else cell_garbled CvalTypes.BSTop in
      (block_fill_cells bo total_sz ucell bm0, st0)
  | CTQual _ _ inner =>
      lib_entry_init_type_rec rec_ptr cfg inner bo bm0 st0
  end
with lib_entry_init_fields_rec
  (rec_ptr : option (c_type -> Z -> block_mem -> init_state -> block_mem * init_state))
  (cfg : init_cfg) (fs : c_field_list) (bo : Z) (bm0 : block_mem) (st0 : init_state)
  : block_mem * init_state :=
  match fs with
  | CFNil => (bm0, st0)
  | CFCons fofs _ bw is_bf ft rest =>
      if is_bf && Z.leb bw 0 then
        lib_entry_init_fields_rec rec_ptr cfg rest bo bm0 st0
      else
        let '(bm1, st1) := lib_entry_init_type_rec rec_ptr cfg ft (bo + fofs) bm0 st0 in
        lib_entry_init_fields_rec rec_ptr cfg rest bo bm1 st1
  end.

Fixpoint lib_entry_init_type (fuel : nat) (cfg : init_cfg) (t : c_type)
  (base_ofs : Z) (bm : block_mem) (st : init_state) : block_mem * init_state :=
  match fuel with
  | O => lib_entry_init_type_rec None cfg t base_ofs bm st
  | S fuel' => lib_entry_init_type_rec (Some (lib_entry_init_type fuel' cfg)) cfg t base_ofs bm st
  end.

Lemma lib_entry_init_type_rec_wf : forall rec_ptr cfg,
  (match rec_ptr with
   | None => True
   | Some f => forall t bo bm st, wf_block_mem bm -> wf_init_state st ->
       let '(bm', st') := f t bo bm st in wf_block_mem bm' /\ wf_init_state st'
   end) ->
  (forall t bo bm st, wf_block_mem bm -> wf_init_state st ->
     let '(bm', st') := lib_entry_init_type_rec rec_ptr cfg t bo bm st in
     wf_block_mem bm' /\ wf_init_state st') /\
  (forall fs bo bm st, wf_block_mem bm -> wf_init_state st ->
     let '(bm', st') := lib_entry_init_fields_rec rec_ptr cfg fs bo bm st in
     wf_block_mem bm' /\ wf_init_state st').
Proof.
  intros rec_ptr cfg Hrec.
  assert (Hmut :
    (forall t bo bm st, wf_block_mem bm -> wf_init_state st ->
       let '(bm', st') := lib_entry_init_type_rec rec_ptr cfg t bo bm st in
       wf_block_mem bm' /\ wf_init_state st') /\
    (forall fs bo bm st, wf_block_mem bm -> wf_init_state st ->
       let '(bm', st') := lib_entry_init_fields_rec rec_ptr cfg fs bo bm st in
       wf_block_mem bm' /\ wf_init_state st') /\
    (forall (_ : c_member_list), True)).
  { apply (c_type_mutind
      (fun t => forall bo bm st, wf_block_mem bm -> wf_init_state st ->
         let '(bm', st') := lib_entry_init_type_rec rec_ptr cfg t bo bm st in
         wf_block_mem bm' /\ wf_init_state st')
      (fun fs => forall bo bm st, wf_block_mem bm -> wf_init_state st ->
         let '(bm', st') := lib_entry_init_fields_rec rec_ptr cfg fs bo bm st in
         wf_block_mem bm' /\ wf_init_state st')
      (fun _ => True)).
    - intros sz sg bo bm st Hbm Hst; simpl.
      split; [apply block_fill_cells_wf; [exact Hbm | exact cell_top_byte_wf] | exact Hst].
    - intros sz bo bm st Hbm Hst; simpl.
      split; [apply block_fill_cells_wf; [exact Hbm | apply lib_entry_float_cell_wf] | exact Hst].
    - intros tgt _ tc bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      destruct rec_ptr as [step_tgt |].
      + set (ptr_sz := Z.max 0 (ic_ptr_size cfg)).
        set (width := Z.max 1 (ic_context_width cfg)).
        set (elem_sz := Z.max 1 (c_type_size ptr_sz tgt)).
        assert (Htgt0 : wf_block_mem (mk_block_mem (width * elem_sz)
          (lib_entry_padding_cell (ic_padding_mode cfg)) [] tc (c_type_is_volatile tgt) BKLibTarget true)).
        { unfold wf_block_mem; simpl. repeat split; try exact I; try constructor.
          - subst width elem_sz. lia.
          - apply lib_entry_padding_cell_wf. }
        pose proof (iter_idx_nat_wf
          (fun idx bma sta => step_tgt tgt (idx * elem_sz) bma sta)
          0 (Z.to_nat width) _ st
          (fun i b s Hb Hs => Hrec tgt (i * elem_sz) b s Hb Hs) Htgt0 Hst) as Harr.
        destruct (iter_idx_nat _ 0 _ _ st) as [tgt_bm1 st1].
        destruct Harr as [Htgt1 Hst1].
        pose proof (state_alloc_lib_target_wf tgt_bm1 st1 Htgt1 Hst1) as Halloc.
        destruct (state_alloc_lib_target tgt_bm1 st1) as [b_tgt st2].
        destruct Halloc as [_ [_ Hst2]]. split; [| exact Hst2].
        apply block_fill_cells_wf; [exact Hbm |].
        destruct (ic_valid_pointers cfg);
          [apply cell_ptr_wf | apply cell_join_wf; [exact cell_zero_wf | apply cell_ptr_wf]].
      + split; [| exact Hst]. apply block_fill_cells_wf; [exact Hbm |].
        destruct (ic_valid_pointers cfg); [exact cell_zero_wf | apply cell_garbled_wf; exact I].
    - intros bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      assert (Htgt : wf_block_mem (mk_block_mem (Z.max 1 (ic_context_width cfg))
        (cell_garbled CvalTypes.BSTop) [] false false BKLibTarget true)).
      { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor. }
      pose proof (state_alloc_lib_target_wf _ st Htgt Hst) as Halloc.
      destruct (state_alloc_lib_target _ st) as [b_tgt st1].
      destruct Halloc as [_ [_ Hst1]]. split; [| exact Hst1].
      apply block_fill_cells_wf; [exact Hbm |].
      destruct (ic_valid_pointers cfg);
        [apply cell_garbled_wf; apply bs_singleton_wf
        | apply cell_join_wf; [exact cell_zero_wf | apply cell_garbled_wf; apply bs_singleton_wf]].
    - intros bo bm st Hbm Hst; simpl.
      split; [apply block_fill_cells_wf; [exact Hbm | exact cell_zero_wf] | exact Hst].
    - intros elem IHe len bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      destruct (Z.leb len 0); [split; assumption |].
      pose proof (iter_idx_nat_wf
        (fun idx bma sta => lib_entry_init_type_rec rec_ptr cfg elem
           (bo + idx * c_type_size (Z.max 0 (ic_ptr_size cfg)) elem) bma sta)
        0 (Z.to_nat (Z.min len (Z.max 1 (ic_context_width cfg)))) bm st
        (fun i b s Hb Hs => IHe _ b s Hb Hs) Hbm Hst) as Hloop.
      destruct (iter_idx_nat _ 0 _ bm st) as [bm1 st1].
      destruct Hloop as [Hbm1 Hst1].
      destruct (Z.ltb 0 _).
      + split; [apply block_fill_cells_wf; [exact Hbm1 | apply lib_entry_summary_cell_wf] | exact Hst1].
      + split; assumption.
    - intros total_sz fs IHfs bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      exact (IHfs bo bm st Hbm Hst).
    - intros total_sz ms _ bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      split; [| exact Hst]. apply block_fill_cells_wf; [exact Hbm |].
      destruct (c_type_is_fully_arithmetic (CTUnion total_sz ms));
        [exact cell_top_byte_wf | apply cell_garbled_wf; exact I].
    - intros ic iv inner IHi bo bm st Hbm Hst; cbn [lib_entry_init_type_rec].
      exact (IHi bo bm st Hbm Hst).
    - intros bo bm st Hbm Hst; simpl. split; assumption.
    - intros fofs bofs bw is_bf ft IHft rest IHrest bo bm st Hbm Hst; cbn [lib_entry_init_fields_rec].
      destruct (is_bf && Z.leb bw 0); [exact (IHrest bo bm st Hbm Hst) |].
      specialize (IHft (bo + fofs) bm st Hbm Hst).
      destruct (lib_entry_init_type_rec rec_ptr cfg ft (bo + fofs) bm st) as [bm1 st1].
      destruct IHft as [Hbm1 Hst1]. exact (IHrest bo bm1 st1 Hbm1 Hst1).
    - exact I.
    - intros; exact I. }
  destruct Hmut as [H1 [H2 _]]. split; assumption.
Qed.

Theorem lib_entry_init_type_wf : forall fuel cfg t base_ofs bm st,
  wf_block_mem bm -> wf_init_state st ->
  let '(bm', st') := lib_entry_init_type fuel cfg t base_ofs bm st in
  wf_block_mem bm' /\ wf_init_state st'.
Proof.
  induction fuel as [| fuel' IH]; intros cfg t base_ofs bm st Hbm Hst; simpl.
  - exact (proj1 (lib_entry_init_type_rec_wf None cfg I) t base_ofs bm st Hbm Hst).
  - exact (proj1 (lib_entry_init_type_rec_wf (Some (lib_entry_init_type fuel' cfg)) cfg
                    (fun t0 bo0 bm0 st0 Hb0 Hs0 => IH cfg t0 bo0 bm0 st0 Hb0 Hs0))
                 t base_ofs bm st Hbm Hst).
Qed.

(** ========================================================================= *)
(** Section 4: Global & formal [-lib-entry] state construction                *)
(** ========================================================================= *)

Definition lib_entry_depth_fuel (cfg : init_cfg) : nat :=
  Z.to_nat (Z.max 0 (ic_context_depth cfg)).

Definition lib_entry_init_global (cfg : init_cfg) (gd : glob_decl) (st : init_state)
  : init_state :=
  if st_bottom st then st
  else if Z.ltb 0 (gd_base gd) then
    if is_fully_const gd then
      init_global cfg gd st
    else
      let sz := Z.max 0 (gd_size gd) in
      let vol := gd_volatile gd || c_type_is_volatile (gd_type gd) in
      let ro := (gd_readonly gd || c_type_is_const (gd_type gd)) && negb (gd_fc_mutable gd) in
      let def_cell :=
        if vol then cell_top_byte
        else lib_entry_padding_cell (ic_padding_mode cfg) in
      let bm0 := mk_block_mem sz def_cell [] ro vol BKGlobal true in
      let '(bm1, st1) :=
        if vol then (bm0, st)
        else lib_entry_init_type (lib_entry_depth_fuel cfg) cfg (gd_type gd) 0 bm0 st in
      let next' := Z.max (st_next_base st1) (gd_base gd + 1) in
      let blocks' := ModelTypes.am_add (gd_base gd) bm1 (st_blocks st1) in
      let clob' :=
        match st_frames st1 with
        | [] => st_clob st1
        | _ => bs_add (gd_base gd) (st_clob st1)
        end in
      mk_init_state next' blocks' (st_frames st1) clob' false
  else st.

Fixpoint lib_entry_init_globals (cfg : init_cfg) (gds : list glob_decl) (st : init_state)
  : init_state :=
  match gds with
  | [] => st
  | gd :: rest => lib_entry_init_globals cfg rest (lib_entry_init_global cfg gd st)
  end.

Record formal_decl : Type := mk_formal_decl {
  fd_base : base_id;
  fd_size : Z;
  fd_type : c_type
}.

Definition wf_formal_decl (fd : formal_decl) : Prop :=
  0 < fd_base fd /\ 0 <= fd_size fd.

Definition lib_entry_init_formal (cfg : init_cfg) (fd : formal_decl) (st : init_state)
  : init_state :=
  if st_bottom st then st
  else if Z.ltb 0 (fd_base fd) then
    let sz := Z.max 0 (fd_size fd) in
    let vol := c_type_is_volatile (fd_type fd) in
    let def_cell := lib_entry_padding_cell (ic_padding_mode cfg) in
    let bm0 := mk_block_mem sz def_cell [] false vol BKFormal true in
    let '(bm1, st1) := lib_entry_init_type (lib_entry_depth_fuel cfg) cfg (fd_type fd) 0 bm0 st in
    let next' := Z.max (st_next_base st1) (fd_base fd + 1) in
    let blocks' := ModelTypes.am_add (fd_base fd) bm1 (st_blocks st1) in
    let clob' :=
      match st_frames st1 with
      | [] => st_clob st1
      | _ => bs_add (fd_base fd) (st_clob st1)
      end in
    mk_init_state next' blocks' (st_frames st1) clob' false
  else st.

Fixpoint lib_entry_init_formals (cfg : init_cfg) (fds : list formal_decl) (st : init_state)
  : init_state :=
  match fds with
  | [] => st
  | fd :: rest => lib_entry_init_formals cfg rest (lib_entry_init_formal cfg fd st)
  end.

Definition lib_entry_program (cfg : init_cfg) (gds : list glob_decl) (fds : list formal_decl)
  : init_state :=
  lib_entry_init_formals cfg fds (lib_entry_init_globals cfg gds empty_init_state).

(** Helper to insert a well-formed block at positive [b] into a well-formed state. *)
Lemma insert_block_wf : forall b bm st,
  0 < b -> wf_block_mem bm -> wf_init_state st ->
  wf_init_state
    (mk_init_state (Z.max (st_next_base st) (b + 1))
       (ModelTypes.am_add b bm (st_blocks st))
       (st_frames st)
       (match st_frames st with [] => st_clob st | _ => bs_add b (st_clob st) end)
       false).
Proof.
  intros b bm st Hb Hbm (Hnext & Hsort & Hall & Hclob & Hlocs & Hcov).
  unfold wf_init_state; simpl. repeat split.
  - lia.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm'] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add b bm (st_blocks st)) = Some bm').
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec b k) as [<- | Hne].
    + inversion Hf; subst. simpl. split; [lia | exact Hbm].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort].
      rewrite Forall_forall in Hall. destruct (Hall (k, bm') Hf) as [Hk Hw].
      simpl in *. split; [lia | exact Hw].
  - destruct (st_frames st); [exact Hclob | apply bs_add_wf; exact Hclob].
  - eapply Forall_impl; [| exact Hlocs]. intros x [Hx1 Hx2]. lia.
  - unfold wf_clob_cover, state_find_block; simpl.
    intros b_dst bm' b_loc q Hf Hlive Hin Hment.
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec b b_dst) as [<- | Hne].
    + destruct (st_frames st) as [| f fs] eqn:Efr.
      * unfold all_active_locals in Hin; simpl in Hin; contradiction.
      * rewrite bs_add_mem by exact Hclob. left. split; [exact Hb | reflexivity].
    + pose proof (Hcov b_dst bm' b_loc q Hf Hlive Hin Hment) as Hmem.
      destruct (st_frames st); [exact Hmem |].
      rewrite bs_add_mem by exact Hclob. right. exact Hmem.
Qed.

Theorem lib_entry_init_global_wf : forall cfg gd st,
  wf_glob_decl gd -> wf_init_state st -> wf_init_state (lib_entry_init_global cfg gd st).
Proof.
  intros cfg gd st Hgd Hst. unfold lib_entry_init_global.
  destruct (st_bottom st); [exact Hst |].
  destruct (Z.ltb_spec 0 (gd_base gd)) as [Hb | Hnb]; [| exact Hst].
  destruct (is_fully_const gd); [apply init_global_wf; assumption |].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (gd_size gd))
    (if gd_volatile gd || c_type_is_volatile (gd_type gd) then cell_top_byte
     else lib_entry_padding_cell (ic_padding_mode cfg))
    [] ((gd_readonly gd || c_type_is_const (gd_type gd)) && negb (gd_fc_mutable gd))
    (gd_volatile gd || c_type_is_volatile (gd_type gd)) BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    destruct (gd_volatile gd || c_type_is_volatile (gd_type gd));
      [exact cell_top_byte_wf | apply lib_entry_padding_cell_wf]. }
  destruct (gd_volatile gd || c_type_is_volatile (gd_type gd)).
  - apply insert_block_wf; assumption.
  - pose proof (lib_entry_init_type_wf (lib_entry_depth_fuel cfg) cfg (gd_type gd) 0 _ st Hbm0 Hst) as Hty.
    destruct (lib_entry_init_type (lib_entry_depth_fuel cfg) cfg (gd_type gd) 0 _ st) as [bm1 st1].
    destruct Hty as [Hbm1 Hst1].
    apply insert_block_wf; assumption.
Qed.

Theorem lib_entry_init_globals_wf : forall cfg gds st,
  Forall wf_glob_decl gds -> wf_init_state st ->
  wf_init_state (lib_entry_init_globals cfg gds st).
Proof.
  intros cfg gds. induction gds as [| gd rest IH]; intros st Hgds Hst; simpl; [exact Hst |].
  inversion Hgds; subst. apply IH; [assumption | apply lib_entry_init_global_wf; assumption].
Qed.

Theorem lib_entry_init_formal_wf : forall cfg fd st,
  wf_formal_decl fd -> wf_init_state st -> wf_init_state (lib_entry_init_formal cfg fd st).
Proof.
  intros cfg fd st [Hb Hsz] Hst. unfold lib_entry_init_formal.
  destruct (st_bottom st); [exact Hst |].
  destruct (Z.ltb_spec 0 (fd_base fd)); [| lia].
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (fd_size fd))
    (lib_entry_padding_cell (ic_padding_mode cfg)) [] false (c_type_is_volatile (fd_type fd))
    BKFormal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply lib_entry_padding_cell_wf. }
  pose proof (lib_entry_init_type_wf (lib_entry_depth_fuel cfg) cfg (fd_type fd) 0 _ st Hbm0 Hst) as Hty.
  destruct (lib_entry_init_type (lib_entry_depth_fuel cfg) cfg (fd_type fd) 0 _ st) as [bm1 st1].
  destruct Hty as [Hbm1 Hst1].
  apply insert_block_wf; assumption.
Qed.

Theorem lib_entry_init_formals_wf : forall cfg fds st,
  Forall wf_formal_decl fds -> wf_init_state st ->
  wf_init_state (lib_entry_init_formals cfg fds st).
Proof.
  intros cfg fds. induction fds as [| fd rest IH]; intros st Hfds Hst; simpl; [exact Hst |].
  inversion Hfds; subst. apply IH; [assumption | apply lib_entry_init_formal_wf; assumption].
Qed.

Theorem lib_entry_program_wf : forall cfg gds fds,
  Forall wf_glob_decl gds -> Forall wf_formal_decl fds ->
  wf_init_state (lib_entry_program cfg gds fds).
Proof.
  intros cfg gds fds Hgds Hfds. unfold lib_entry_program.
  apply lib_entry_init_formals_wf; [exact Hfds |].
  apply lib_entry_init_globals_wf; [exact Hgds | exact empty_init_state_wf].
Qed.

(** ========================================================================= *)
(** Section 5: Soundness theorems addressing live Frama-C defects (#63-#65)   *)
(** ========================================================================= *)

(** 1. Non-[const] union with a [const] member and a mutable member (#63):
    [lib_entry_init_global] leaves the union as [cell_top_byte] across its
    entire size, never overwriting the overlapping mutable member with the
    [const] member's initializer. *)
Theorem lib_entry_union_const_member_sound : forall cfg b sz init q n live,
  0 < b -> 0 <= sz -> 0 <= q < sz -> 0 <= n < 256 ->
  let u_ty := CTUnion sz (CMCons 1 (CTQual true false (CTScalar sz true))
                         (CMCons 2 (CTScalar sz true) CMNil)) in
  let gd := mk_glob_decl b sz u_ty false false false false init true in
  let st := lib_entry_init_global cfg gd empty_init_state in
  state_read_byte st b q = cell_top_byte /\
  gamma_cell live (state_read_byte st b q) (CBVal n).
Proof.
  intros cfg b sz init q n live Hb Hsz Hq Hn.
  cbv zeta. unfold lib_entry_init_global, is_fully_const.
  cbn [empty_init_state st_bottom gd_base gd_size gd_type gd_readonly gd_volatile gd_extern gd_fc_mutable
       c_type_is_const c_type_is_volatile c_type_has_volatile c_members_have_volatile
       orb andb negb].
  rewrite (proj2 (Z.ltb_lt 0 b) Hb).
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 sz)
    (lib_entry_padding_cell (ic_padding_mode cfg)) [] false false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply lib_entry_padding_cell_wf. }
  assert (Hfill : forall fuel,
    lib_entry_init_type fuel cfg
      (CTUnion sz (CMCons 1 (CTQual true false (CTScalar sz true))
                  (CMCons 2 (CTScalar sz true) CMNil))) 0
      (mk_block_mem (Z.max 0 sz) (lib_entry_padding_cell (ic_padding_mode cfg)) [] false false BKGlobal true)
      empty_init_state =
    (block_fill_cells 0 sz cell_top_byte
       (mk_block_mem (Z.max 0 sz) (lib_entry_padding_cell (ic_padding_mode cfg)) [] false false BKGlobal true),
     empty_init_state)).
  { intros [| f']; reflexivity. }
  rewrite Hfill. unfold state_read_byte, state_find_block.
  cbn [empty_init_state st_blocks ModelTypes.am_add ModelTypes.am_find].
  rewrite Z.eqb_refl. unfold block_read_byte.
  assert (Hvol : bm_volatile (block_fill_cells 0 sz cell_top_byte
    (mk_block_mem (Z.max 0 sz) (lib_entry_padding_cell (ic_padding_mode cfg)) [] false false BKGlobal true)) = false).
  { exact (proj2 (proj2 (proj2 (block_fill_cells_nat_meta _ _ _ _)))). }
  rewrite Hvol.
  rewrite block_fill_cells_read by (try exact Hbm0; try exact cell_top_byte_wf; simpl; lia).
  rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q sz) (proj2 Hq)).
  cbn [andb]. split; [reflexivity | apply gamma_cell_top_byte; exact Hn].
Qed.

(** 2. [const] char array with [fc_mutable] element type + [CIString] (#64):
    [lib_entry_init_global] never aborts or yields Bottom; it produces a live,
    mutable block with [cell_top_byte] across all bytes. *)
Theorem lib_entry_fc_mutable_strinit_sound : forall cfg b len bs q n live,
  0 < b -> 0 < len -> 0 <= q < len -> 0 <= n < 256 ->
  let arr_ty := CTArray (CTScalar 1 true) len in
  let gd := mk_glob_decl b len arr_ty true false false true (Some (CIString bs len)) true in
  let st := lib_entry_init_global cfg gd empty_init_state in
  st_bottom st = false /\
  (exists bm, state_find_block b st = Some bm /\ bm_readonly bm = false /\ bm_live bm = true) /\
  gamma_cell live (state_read_byte st b q) (CBVal n).
Proof.
  intros cfg b len bs q n live Hb Hlen Hq Hn.
  cbv zeta. unfold lib_entry_init_global, is_fully_const.
  cbn [empty_init_state st_bottom gd_base gd_size gd_type gd_readonly gd_volatile gd_extern gd_fc_mutable
       c_type_is_const c_type_is_volatile c_type_has_volatile orb andb negb].
  rewrite (proj2 (Z.ltb_lt 0 b) Hb).
  set (bm0 := mk_block_mem (Z.max 0 len) (lib_entry_padding_cell (ic_padding_mode cfg))
                [] false false BKGlobal true).
  assert (Hbm0 : wf_block_mem bm0).
  { unfold wf_block_mem, bm0; simpl. repeat split; try lia; try exact I; try constructor.
    apply lib_entry_padding_cell_wf. }
  assert (Hfill_arr : forall fuel,
    let '(bm1, st1) := lib_entry_init_type fuel cfg (CTArray (CTScalar 1 true) len) 0 bm0 empty_init_state in
    st1 = empty_init_state /\
    bm_size bm1 = Z.max 0 len /\ bm_readonly bm1 = false /\ bm_volatile bm1 = false /\
    bm_live bm1 = true /\ wf_block_mem bm1 /\
    (forall q0, 0 <= q0 < len -> block_raw_byte bm1 q0 = cell_top_byte)).
  { intros fuel.
    assert (Hstep : forall rec_ptr idx n bma,
      wf_block_mem bma -> bm_size bma = Z.max 0 len ->
      bm_readonly bma = false -> bm_volatile bma = false -> bm_live bma = true ->
      0 <= idx -> idx + Z.of_nat n <= len ->
      let '(bmb, stb) :=
        iter_idx_nat (fun i bmx stx => lib_entry_init_type_rec rec_ptr cfg (CTScalar 1 true) (0 + i * 1) bmx stx)
          idx n bma empty_init_state in
      stb = empty_init_state /\
      bm_size bmb = Z.max 0 len /\ bm_readonly bmb = false /\ bm_volatile bmb = false /\
      bm_live bmb = true /\ wf_block_mem bmb /\
      (forall q0, 0 <= q0 < len ->
         block_raw_byte bmb q0 =
         if Z.leb idx q0 && Z.ltb q0 (idx + Z.of_nat n) then cell_top_byte
         else block_raw_byte bma q0)).
    { intros rec_ptr idx n0. revert idx. induction n0 as [| n' IH]; intros idx bma Hwfa Hsza Hroa Hvola Hlivea Hidx Hbd; cbn [iter_idx_nat].
      - repeat (split; [reflexivity || assumption |]). intros q0 _.
        destruct (Z.leb_spec idx q0); destruct (Z.ltb_spec q0 (idx + Z.of_nat 0));
          simpl; try lia; reflexivity.
      - cbn [lib_entry_init_type_rec].
        set (bma1 := block_fill_cells (0 + idx * 1) 1 cell_top_byte bma).
        assert (Hwf1 : wf_block_mem bma1) by (apply block_fill_cells_wf; [exact Hwfa | exact cell_top_byte_wf]).
        destruct (block_fill_cells_nat_meta (0 + idx * 1) cell_top_byte (Z.to_nat (Z.max 0 1)) bma)
          as (Hm1 & Hm2 & Hm3 & Hm4).
        specialize (IH (idx + 1) bma1 Hwf1 ltac:(unfold bma1, block_fill_cells; lia)
                      ltac:(unfold bma1, block_fill_cells; congruence)
                      ltac:(unfold bma1, block_fill_cells; congruence)
                      ltac:(unfold bma1, block_fill_cells; congruence)
                      ltac:(lia) ltac:(lia)).
        fold bma1.
        destruct (iter_idx_nat _ (idx + 1) n' bma1 empty_init_state) as [bmb stb].
        destruct IH as (H0 & H1 & H2 & H3 & H4 & H5 & H6).
        split; [exact H0 | split; [exact H1 | split; [exact H2 | split; [exact H3 |
        split; [exact H4 | split; [exact H5 |]]]]]].
        intros q0 Hq0. rewrite H6 by exact Hq0.
        unfold bma1. rewrite block_fill_cells_read by (try exact Hwfa; try exact cell_top_byte_wf; lia).
        destruct (Z.leb_spec (idx + 1) q0); destruct (Z.ltb_spec q0 (idx + 1 + Z.of_nat n'));
          destruct (Z.leb_spec idx q0); destruct (Z.ltb_spec q0 (idx + Z.of_nat (S n')));
          destruct (Z.leb_spec (0 + idx * 1) q0); destruct (Z.ltb_spec q0 (0 + idx * 1 + 1));
          simpl; try lia; reflexivity. }
    assert (Hrec : forall rec_ptr,
      let '(bm1, st1) := lib_entry_init_type_rec rec_ptr cfg (CTArray (CTScalar 1 true) len) 0 bm0 empty_init_state in
      st1 = empty_init_state /\
      bm_size bm1 = Z.max 0 len /\ bm_readonly bm1 = false /\ bm_volatile bm1 = false /\
      bm_live bm1 = true /\ wf_block_mem bm1 /\
      (forall q0, 0 <= q0 < len -> block_raw_byte bm1 q0 = cell_top_byte)).
    { intro rec_ptr.
      unfold lib_entry_init_type_rec at 1; fold lib_entry_init_type_rec.
      cbn [c_type_size]. rewrite (Z.max_r 0 1) by lia.
      rewrite (proj2 (Z.leb_gt len 0) Hlen).
      specialize (Hstep rec_ptr 0 (Z.to_nat (Z.min len (Z.max 1 (ic_context_width cfg)))) bm0
                        Hbm0 eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia)).
      destruct (iter_idx_nat _ 0 _ bm0 empty_init_state) as [bm1 st1].
      destruct Hstep as (Heq1 & Hs1 & Hr1 & Hv1 & Hl1 & Hw1 & Hrd1).
      destruct (Z.ltb_spec 0 (Z.max 0 ((len - Z.min len (Z.max 1 (ic_context_width cfg))) * 1))) as [Htail | Hnotail].
      - unfold lib_entry_summary_cell; cbn [c_type_unqual].
        split; [exact Heq1 |
        split; [unfold block_fill_cells; rewrite (proj1 (block_fill_cells_nat_meta _ _ _ _)); exact Hs1 |
        split; [unfold block_fill_cells; rewrite (proj1 (proj2 (proj2 (block_fill_cells_nat_meta _ _ _ _)))); exact Hr1 |
        split; [unfold block_fill_cells; rewrite (proj2 (proj2 (proj2 (block_fill_cells_nat_meta _ _ _ _)))); exact Hv1 |
        split; [unfold block_fill_cells; rewrite (proj1 (proj2 (block_fill_cells_nat_meta _ _ _ _))); exact Hl1 |
        split; [apply block_fill_cells_wf; [exact Hw1 | exact cell_top_byte_wf] |]]]]]].
        intros q0 Hq0.
        rewrite block_fill_cells_read by (try exact Hw1; try exact cell_top_byte_wf; lia).
        rewrite Hrd1 by exact Hq0.
        destruct (Z.leb_spec (0 + Z.min len (Z.max 1 (ic_context_width cfg)) * 1) q0);
        destruct (Z.ltb_spec q0 (0 + Z.min len (Z.max 1 (ic_context_width cfg)) * 1 +
                   Z.max 0 ((len - Z.min len (Z.max 1 (ic_context_width cfg))) * 1)));
        destruct (Z.leb_spec 0 q0);
        destruct (Z.ltb_spec q0 (0 + Z.of_nat (Z.to_nat (Z.min len (Z.max 1 (ic_context_width cfg))))));
        simpl; try lia; reflexivity.
      - split; [exact Heq1 | split; [exact Hs1 | split; [exact Hr1 | split; [exact Hv1 |
        split; [exact Hl1 | split; [exact Hw1 |]]]]]].
        intros q0 Hq0. rewrite Hrd1 by exact Hq0.
        destruct (Z.leb_spec 0 q0);
        destruct (Z.ltb_spec q0 (0 + Z.of_nat (Z.to_nat (Z.min len (Z.max 1 (ic_context_width cfg))))));
        simpl; try lia; reflexivity. }
    destruct fuel as [| f']; cbn [lib_entry_init_type]; apply Hrec. }
  specialize (Hfill_arr (lib_entry_depth_fuel cfg)).
  fold bm0.
  destruct (lib_entry_init_type (lib_entry_depth_fuel cfg) cfg (CTArray (CTScalar 1 true) len) 0 bm0 empty_init_state)
    as [bm1 st1].
  destruct Hfill_arr as (Heq1 & Hsz1 & Hro1 & Hvol1 & Hlive1 & Hwf1 & Hrd1).
  subst st1.
  split; [reflexivity | split].
  - exists bm1. unfold state_find_block; simpl. rewrite Z.eqb_refl. auto.
  - unfold state_read_byte, state_find_block.
    cbn [empty_init_state st_blocks ModelTypes.am_add ModelTypes.am_find]. rewrite Z.eqb_refl.
    unfold block_read_byte. rewrite Hvol1, Hrd1 by exact Hq.
    apply gamma_cell_top_byte. exact Hn.
Qed.

(** 3. Fully [const] non-volatile non-extern non-[fc_mutable] globals retain
    their concrete static initializer under [-lib-entry]. *)
Theorem lib_entry_const_global_concrete : forall cfg gd st,
  is_fully_const gd = true ->
  lib_entry_init_global cfg gd st = init_global cfg gd st.
Proof.
  intros cfg gd st Hfc. unfold lib_entry_init_global, init_global.
  destruct (st_bottom st); [reflexivity |].
  destruct (Z.ltb 0 (gd_base gd)); [rewrite Hfc; reflexivity | reflexivity].
Qed.

(** 4. Depth-0 pointer initialization under [-lib-entry]: when [ic_context_depth = 0]
    and [ic_valid_pointers = false], a pointer global receives [cell_garbled BSTop],
    soundly over-approximating both [NULL] and any live pointer. *)
Theorem lib_entry_depth_zero_ptr_sound : forall cfg b tgt tc q blk ofs live,
  ic_context_depth cfg = 0 ->
  ic_valid_pointers cfg = false ->
  0 < ic_ptr_size cfg ->
  0 < b -> 0 < blk -> live blk = true -> 0 <= q < ic_ptr_size cfg ->
  let gd := mk_glob_decl b (ic_ptr_size cfg) (CTPtr tgt tc) false false false false None false in
  let st := lib_entry_init_global cfg gd empty_init_state in
  state_read_byte st b q = cell_garbled CvalTypes.BSTop /\
  gamma_cell live (state_read_byte st b q) (CBPtrFrag blk ofs).
Proof.
  intros cfg b tgt tc q blk ofs live Hd Hvp Hpsz Hb Hblk Hlive Hq.
  cbv zeta. unfold lib_entry_init_global, is_fully_const, lib_entry_depth_fuel.
  rewrite Hd. change (Z.to_nat (Z.max 0 0)) with O.
  cbn [empty_init_state st_bottom gd_base gd_size gd_type gd_readonly gd_volatile gd_extern gd_fc_mutable
       c_type_is_const c_type_is_volatile c_type_has_volatile orb andb negb].
  rewrite (proj2 (Z.ltb_lt 0 b) Hb).
  cbn [lib_entry_init_type lib_entry_init_type_rec].
  rewrite Hvp.
  assert (Hbm0 : wf_block_mem (mk_block_mem (Z.max 0 (ic_ptr_size cfg))
    (lib_entry_padding_cell (ic_padding_mode cfg)) [] false false BKGlobal true)).
  { unfold wf_block_mem; simpl. repeat split; try lia; try exact I; try constructor.
    apply lib_entry_padding_cell_wf. }
  unfold state_read_byte, state_find_block.
  cbn [empty_init_state st_blocks ModelTypes.am_add ModelTypes.am_find]. rewrite Z.eqb_refl.
  unfold block_read_byte.
  assert (Hvol : bm_volatile (block_fill_cells 0 (Z.max 0 (ic_ptr_size cfg))
    (cell_garbled CvalTypes.BSTop)
    (mk_block_mem (Z.max 0 (ic_ptr_size cfg)) (lib_entry_padding_cell (ic_padding_mode cfg))
       [] false false BKGlobal true)) = false).
  { exact (proj2 (proj2 (proj2 (block_fill_cells_nat_meta _ _ _ _)))). }
  rewrite Hvol.
  rewrite block_fill_cells_read by (try exact Hbm0; try (apply cell_garbled_wf; exact I); simpl; lia).
  rewrite Z.max_r by lia.
  rewrite Z.add_0_l, (proj2 (Z.leb_le 0 q) (proj1 Hq)), (proj2 (Z.ltb_lt q (ic_ptr_size cfg)) (proj2 Hq)).
  cbn [andb]. split; [reflexivity |].
  unfold gamma_cell. rewrite Hlive. simpl. split; assumption.
Qed.
