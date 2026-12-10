(** * MultidimGlueCexp: verified Eva expression/offset/location lowering,
    3-tier bound fallback, bit-scaled pointer offsets, and domain transfer
    dispatch for MultidimGlue_core.

    Moves the non-trivial offset/index lowering, volatile field rejection,
    bit-offset scaling, recursion fallback, logic-assign / initialization bit
    classification, and valuation reinforcement narrowing out of
    [verified_multidim.ml] into machine-checked Rocq (100% closed under the
    global context, zero Float usage). *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory.
From HptmapVerified Require Import HptTree HptSet.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory MultidimDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: 3-tier bound extraction and checked [aoffset] lowering         *)
(** ========================================================================= *)

(** 3-tier bound extraction for an array index expression [be]:
    1. Prefer [bound_of_exp_guarded o be] (symbolic wraparound-guarded bound).
    2. Fall back to constant bounds from an external Cvalue interval [cval_itv].
    3. Fall back to constant bounds from the verified oracle [co_eval_exp o be]. *)
Definition md_cexp_bound_bounds (o : oracle) (be : bexp)
    (cval_itv : option IvalSpec.itv) : option (mbound * mbound) :=
  match bound_of_exp_guarded o be with
  | Some b => Some (b, b)
  | None =>
      match cval_itv with
      | Some iv =>
          match IvalSpec.min iv, IvalSpec.max iv with
          | Some lo, Some hi => Some (BConst lo, BConst hi)
          | _, _ => None
          end
      | None =>
          let iv := co_eval_exp o be in
          match IvalSpec.min iv, IvalSpec.max iv with
          | Some lo, Some hi => Some (BConst lo, BConst hi)
          | _, _ => None
          end
      end
  end.

Theorem md_cexp_bound_bounds_guarded_exact : forall o be civ b,
  bound_of_exp_guarded o be = Some b ->
  md_cexp_bound_bounds o be civ = Some (b, b).
Proof.
  intros o be civ b Hb. unfold md_cexp_bound_bounds. rewrite Hb. reflexivity.
Qed.

Theorem md_cexp_bound_bounds_cval_bounds : forall o be iv lo hi,
  bound_of_exp_guarded o be = None ->
  IvalSpec.min iv = Some lo -> IvalSpec.max iv = Some hi ->
  md_cexp_bound_bounds o be (Some iv) = Some (BConst lo, BConst hi).
Proof.
  intros o be iv lo hi Hn Hlo Hhi. unfold md_cexp_bound_bounds.
  rewrite Hn, Hlo, Hhi. reflexivity.
Qed.

(** Raw Eva offset syntax carrying only structural fields and pre-translated
    index [bexp] + optional Cvalue interval. *)
Inductive md_raw_offset : Type :=
| MRONoOffset (host_ty : mtyp)
| MROField (comp_id : Z) (is_struct : bool) (fid : Z) (is_volatile : bool) (rest : md_raw_offset)
| MROIndex (host_ty elem_ty : mtyp) (is_array : bool)
           (idx_be : bexp) (idx_cval_itv : option IvalSpec.itv) (rest : md_raw_offset).

(** Verified lowering of raw Eva offsets to checked [aoffset], rejecting
    volatile fields, non-array hosts, unbounded indices, and out-of-bounds
    array accesses ([ao_in_bounds]). *)
Fixpoint md_cexp_aoffset_of_raw (o : oracle) (off : md_raw_offset) : option aoffset :=
  match off with
  | MRONoOffset host_ty => Some (ANoOffset host_ty)
  | MROField cid is_st fid is_vol rest =>
      if is_vol then None
      else
        match md_cexp_aoffset_of_raw o rest with
        | Some sub_ao => Some (AField cid is_st fid sub_ao)
        | None => None
        end
  | MROIndex host_ty elem_ty is_arr idx_be idx_civ rest =>
      if is_arr then
        match md_cexp_aoffset_of_raw o rest, md_cexp_bound_bounds o idx_be idx_civ with
        | Some sub_ao, Some (lo_b, hi_b) =>
            let ao := AIndex lo_b hi_b elem_ty sub_ao in
            if ao_in_bounds o host_ty ao then Some ao else None
        | _, _ => None
        end
      else None
  end.

Theorem md_cexp_aoffset_volatile_rejected : forall o cid is_st fid rest,
  md_cexp_aoffset_of_raw o (MROField cid is_st fid true rest) = None.
Proof. intros; reflexivity. Qed.

Theorem md_cexp_aoffset_nonarray_rejected : forall o ht et be civ rest,
  md_cexp_aoffset_of_raw o (MROIndex ht et false be civ rest) = None.
Proof. intros; reflexivity. Qed.

Theorem md_cexp_aoffset_index_in_bounds : forall o ht et be civ rest ao,
  md_cexp_aoffset_of_raw o (MROIndex ht et true be civ rest) = Some ao ->
  ao_in_bounds o ht ao = true.
Proof.
  intros o ht et be civ rest ao H. simpl in H.
  destruct (md_cexp_aoffset_of_raw o rest) as [sub |]; [| discriminate].
  destruct (md_cexp_bound_bounds o be civ) as [[lo hi] |]; [| discriminate].
  destruct (ao_in_bounds o ht (AIndex lo hi et sub)) eqn:Eb; [| discriminate].
  inversion H; subst. exact Eb.
Qed.

(** ========================================================================= *)
(** Section 2: Bit-offset scaling and [cloc] construction                     *)
(** ========================================================================= *)

Definition md_itv_scale8 (iv : IvalSpec.itv) : IvalSpec.itv :=
  let m := if Z.leb (IvalSpec.modu iv) 0 then 1 else IvalSpec.modu iv in
  let r := Z.modulo (IvalSpec.rem iv) m in
  IvalSpec.mk_itv
    (option_map (Z.mul 8) (IvalSpec.min iv))
    (option_map (Z.mul 8) (IvalSpec.max iv))
    (8 * r)
    (8 * m).

(** Pure, ref-free conversion of a pointer base map (byte intervals) into
    bit-scaled [(base_id * itv)] pairs, skipping NULL (base 0) and failing
    ([None]) if any non-null entry has an unconvertible offset ([None]) or
    if the resulting non-null list is empty. *)
Fixpoint md_cexp_bits_pts_go (entries : list (base_id * option IvalSpec.itv))
    (acc : list (base_id * IvalSpec.itv)) : option (list (base_id * IvalSpec.itv)) :=
  match entries with
  | [] => match acc with [] => None | _ => Some acc end
  | (b, oiv) :: rest =>
      if Z.eqb b 0 then md_cexp_bits_pts_go rest acc
      else
        match oiv with
        | None => None
        | Some iv => md_cexp_bits_pts_go rest ((b, md_itv_scale8 iv) :: acc)
        end
  end.

Definition md_cexp_bits_pts (entries : list (base_id * option IvalSpec.itv))
    : option (list (base_id * IvalSpec.itv)) :=
  md_cexp_bits_pts_go entries [].

Theorem md_cexp_bits_pts_nonempty : forall entries pts,
  md_cexp_bits_pts entries = Some pts -> pts <> [].
Proof.
  intros entries pts H. unfold md_cexp_bits_pts in H.
  assert (Hgen : forall l acc res, md_cexp_bits_pts_go l acc = Some res -> res <> []).
  { induction l as [| [b oiv] r IH]; intros acc res Hg; simpl in Hg.
    - destruct acc; [discriminate | inversion Hg; subst; discriminate].
    - destruct (Z.eqb b 0); [eapply IH; exact Hg |].
      destruct oiv; [eapply IH; exact Hg | discriminate]. }
  eapply Hgen; exact H.
Qed.

Theorem md_cexp_bits_pts_no_null : forall entries pts b iv,
  md_cexp_bits_pts entries = Some pts -> In (b, iv) pts -> b <> 0.
Proof.
  intros entries pts b iv H Hin. unfold md_cexp_bits_pts in H.
  assert (Hgen : forall l acc res,
            (forall b0 iv0, In (b0, iv0) acc -> b0 <> 0) ->
            md_cexp_bits_pts_go l acc = Some res ->
            forall b0 iv0, In (b0, iv0) res -> b0 <> 0).
  { induction l as [| [b1 oiv1] r IH]; intros acc res Hacc Hg b0 iv0 Hin0; simpl in Hg.
    - destruct acc; [discriminate | inversion Hg; subst; exact (Hacc b0 iv0 Hin0)].
    - destruct (Z.eqb_spec b1 0) as [-> | Hne].
      + exact (IH acc res Hacc Hg b0 iv0 Hin0).
      + destruct oiv1 as [iv1 |]; [| discriminate].
        eapply (IH ((b1, md_itv_scale8 iv1) :: acc) res); [| exact Hg | exact Hin0].
        intros bx ivx [Heq | Hr]; [inversion Heq; subst; exact Hne | exact (Hacc bx ivx Hr)]. }
  exact (Hgen entries [] pts (fun _ _ Hfalse => False_ind _ Hfalse) H b iv Hin).
Qed.

(** Verified [cloc] construction for a variable lvalue [Var(b, off)]. *)
Definition md_cexp_cloc_of_var_raw (o : oracle) (b : base_id) (off : md_raw_offset) : cloc :=
  cloc_of_lval_var b (md_cexp_aoffset_of_raw o off).

(** Verified [cloc] construction for a dereference lvalue [Mem(ptr, off)]. *)
Definition md_cexp_cloc_of_mem_raw (cenv : comp_env) (bt : base_id -> option mtyp)
    (o : oracle) (pointed_ty : mtyp) (idx_opt : option mbound)
    (off : md_raw_offset) (ptr_entries : list (base_id * option IvalSpec.itv))
    : option cloc :=
  match md_cexp_bits_pts ptr_entries with
  | None => None
  | Some pts =>
      let sub_ao := md_cexp_aoffset_of_raw o off in
      let cl := cloc_of_lval_mem cenv bt o pointed_ty idx_opt sub_ao pts in
      match cl with
      | [] => None
      | _ => Some cl
      end
  end.

(** Verified [cloc] for imprecise/logic-assign base lists: skips NULL (0),
    erases whole touched bases via [None] offset, returns [None] if empty. *)
Fixpoint md_cexp_cloc_of_bases_go (bs : list base_id) (acc : cloc) : option cloc :=
  match bs with
  | [] => match acc with [] => None | _ => Some acc end
  | b :: rest =>
      if Z.eqb b 0 then md_cexp_cloc_of_bases_go rest acc
      else md_cexp_cloc_of_bases_go rest ((b, None) :: acc)
  end.

Definition md_cexp_cloc_of_bases (bs : list base_id) : option cloc :=
  md_cexp_cloc_of_bases_go bs [].

(** ========================================================================= *)
(** Section 3: Domain extract, assume, assign, call, logic-assign, init       *)
(** ========================================================================= *)

Inductive md_extract_res : Type :=
| MDExtTop
| MDExtBottom
| MDExtVal (mv : mval) (surely_init : bool).

Definition md_cexp_extract_lval (is_scalar is_volatile : bool) (o : oracle)
    (st : cm_state) (cl_opt : option cloc) : md_extract_res :=
  if negb is_scalar || is_volatile then MDExtTop
  else
    match cl_opt with
    | None => MDExtTop
    | Some cl =>
        match cm_get o st cl with
        | None => MDExtBottom
        | Some mv =>
            match mv_v mv with
            | SBot => MDExtBottom
            | _ => MDExtVal mv (mv_is_initialized mv)
            end
        end
    end.

Theorem md_cexp_extract_lval_volatile_top : forall is_sc o st cl,
  md_cexp_extract_lval is_sc true o st cl = MDExtTop.
Proof. intros; unfold md_cexp_extract_lval; rewrite orb_true_r; reflexivity. Qed.

Theorem md_cexp_extract_lval_nonscalar_top : forall is_vol o st cl,
  md_cexp_extract_lval false is_vol o st cl = MDExtTop.
Proof. intros; reflexivity. Qed.

(** Valuation reinforcement narrow combinator with escaping fallback to
    [mv_uninit]. *)
Definition md_cexp_assume_reduce (incoming : mval) (escaping : bool)
    (mv' : mval) : option mval :=
  match mv_narrow incoming mv' with
  | Some v => Some v
  | None => if escaping then Some mv_uninit else None
  end.

Definition md_cexp_assume_step_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (o : oracle) (cl_opt : option cloc) (incoming : mval) (escaping : bool)
    (st : cm_state) : option cm_state :=
  dom_assume_hc hc c iw o cl_opt (md_cexp_assume_reduce incoming escaping) st.

Theorem md_cexp_assume_step_hc_wf : forall hc c iw o cl inc esc st st',
  cm_hc_spec hc -> wf_cm_state st ->
  md_cexp_assume_step_hc hc c iw o cl inc esc st = Some st' ->
  wf_cm_state st'.
Proof.
  intros hc c iw o cl inc esc st st' Hhc Hwf H.
  eapply dom_assume_hc_wf; eassumption.
Qed.

Theorem md_cexp_assume_step_hc_ref_inv : forall hc c iw o cl inc esc st st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  md_cexp_assume_step_hc hc c iw o cl inc esc st = Some st' ->
  ref_inv st'.
Proof.
  intros hc c iw o cl inc esc st st' Hhc Hwf Hinv H.
  eapply dom_assume_hc_ref_inv; eassumption.
Qed.

(** Assignment with 0-size lvalue guard. *)
Definition md_cexp_assign_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (size_is_zero : bool)
    (dst : option cloc) (src_exp : option bexp) (av : dom_assigned_val)
    (st : cm_state) : cm_state :=
  if size_is_zero then st
  else dom_assign_hc hc c iw bt o dst src_exp av st.

Theorem md_cexp_assign_hc_wf : forall hc c iw bt o z0 dst se av st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (md_cexp_assign_hc hc c iw bt o z0 dst se av st).
Proof.
  intros hc c iw bt o [|] dst se av st Hhc Hwf; simpl;
    [exact Hwf | apply dom_assign_hc_wf; assumption].
Qed.

Theorem md_cexp_assign_hc_ref_inv : forall hc c iw bt o z0 dst se av st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (md_cexp_assign_hc hc c iw bt o z0 dst se av st).
Proof.
  intros hc c iw bt o [|] dst se av st Hhc Hwf Hinv; simpl;
    [exact Hinv | apply dom_assign_hc_ref_inv; assumption].
Qed.

(** Recursion-guarded [start_call] and [finalize_call] (sound fallback to
    [cm_top] on recursion instead of aborting). *)
Definition md_cexp_start_call_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (is_recursive : bool)
    (args : list dom_arg) (st : cm_state) : cm_state :=
  if is_recursive then cm_top
  else dom_start_call_hc hc c iw bt o args st.

Definition md_cexp_finalize_call_hc (is_recursive : bool) (post : cm_state) : cm_state :=
  if is_recursive then cm_top else post.

Theorem md_cexp_start_call_hc_wf : forall hc c iw bt o is_rec args st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (md_cexp_start_call_hc hc c iw bt o is_rec args st).
Proof.
  intros hc c iw bt o [|] args st Hhc Hwf; simpl;
    [apply cm_top_wf | apply dom_start_call_hc_wf; assumption].
Qed.

Theorem md_cexp_start_call_hc_ref_inv : forall hc c iw bt o is_rec args st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (md_cexp_start_call_hc hc c iw bt o is_rec args st).
Proof.
  intros hc c iw bt o [|] args st Hhc Hwf Hinv; simpl;
    [apply cm_top_ref_inv | apply dom_start_call_hc_ref_inv; assumption].
Qed.

Theorem md_cexp_finalize_call_hc_wf : forall is_rec post,
  wf_cm_state post -> wf_cm_state (md_cexp_finalize_call_hc is_rec post).
Proof.
  intros [|] post Hwf; simpl; [apply cm_top_wf | exact Hwf].
Qed.

(** Logic assign and variable initialization bit classification. *)
Definition md_cexp_logic_assign_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (dst : option cloc)
    (assigns_empty_from : bool) (st : cm_state) : cm_state :=
  let b := if assigns_empty_from then BAny (BasesSet []) SurelyInit else bit_top in
  dom_assign_hc hc c iw bt o dst None (DErase b) st.

Definition md_cexp_init_var_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (dst : option cloc)
    (is_zero : bool) (st : cm_state) : cm_state :=
  let b := if is_zero then BZero SurelyInit else bit_top in
  dom_assign_hc hc c iw bt o dst None (DErase b) st.

Definition md_cexp_init_var_type_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (v : base_id) (ty : mtyp)
    (st : cm_state) : cm_state :=
  dom_assign_hc hc c iw bt o (Some (cloc_of_var v ty)) None (DErase bit_top) st.

Theorem md_cexp_logic_assign_hc_wf : forall hc c iw bt o dst ef st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (md_cexp_logic_assign_hc hc c iw bt o dst ef st).
Proof.
  intros hc c iw bt o dst ef st Hhc Hwf.
  apply dom_assign_hc_wf; assumption.
Qed.

Theorem md_cexp_init_var_hc_wf : forall hc c iw bt o dst iz st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (md_cexp_init_var_hc hc c iw bt o dst iz st).
Proof.
  intros hc c iw bt o dst iz st Hhc Hwf.
  apply dom_assign_hc_wf; assumption.
Qed.
