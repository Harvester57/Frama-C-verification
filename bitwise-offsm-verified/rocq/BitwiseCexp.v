(** * BitwiseCexp: verified expression/cast/reduced-product dispatch,
    store/extract normalization, and canonical offsetmap comparison/hashing
    for BitwiseOffsm_core.

    Moves all non-trivial value/cast/reduced-product protocol logic (including
    the [#38] pure-float vs integer-zero guard, the Eva [Shiftlt] unwrapped-CVal
    protocol, [rewrap_integer] width-guarded strengthening, single-slice
    coarsening, and multi-location [extract_lval] folding) out of
    [verified_bitwise.ml] into machine-checked Rocq. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel.
From HptmapVerified Require Import HptTree HptSet.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue OffsmDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Value injection, cast dispatch, and single-slice normalization *)
(** ========================================================================= *)

Definition bw_cexp_is_single_slice (o : offsetmap) : bool :=
  match o with
  | [_] => true
  | _ => false
  end.

(** Coarsen single-slice offsetmaps to [Top] when [store_redundant = false],
    matching Frama-C [Offsm_domain]'s redundancy avoidance. *)
Definition bw_cexp_norm_val (store_redundant : bool) (v : offsm_or_top) : offsm_or_top :=
  match v with
  | Top => Top
  | O om =>
      if negb store_redundant && bw_cexp_is_single_slice om then Top
      else O om
  end.

Theorem bw_cexp_norm_val_wf : forall store_redundant w v,
  wf_offsm_val w v -> wf_offsm_val w (bw_cexp_norm_val store_redundant v).
Proof.
  intros sr w [om |] Hw; simpl in *; [| exact Hw].
  destruct (negb sr && bw_cexp_is_single_slice om); [unfold wf_offsm_val; destruct Hw as [Hpos _]; lia | exact Hw].
Qed.

Theorem bw_cexp_norm_val_sound : forall store_redundant le w v cw,
  gamma_offsm_val le w v cw ->
  gamma_offsm_val le w (bw_cexp_norm_val store_redundant v) cw.
Proof.
  intros sr le w [om |] cw Hg; simpl in *; [| exact I].
  destruct (negb sr && bw_cexp_is_single_slice om); [exact I | exact Hg].
Qed.

(** Width-guarded integer injection (non-positive widths yield [Top]). *)
Definition bw_cexp_inject_int (size i : Z) : offsm_or_top :=
  if Z.leb size 0 then Top
  else O (ov_inject size (vou_singleton i)).

Theorem bw_cexp_inject_int_wf : forall size i,
  0 <= size -> wf_offsm_val size (bw_cexp_inject_int size i).
Proof.
  intros size i Hnn. unfold bw_cexp_inject_int.
  destruct (Z.leb_spec size 0) as [Hle | Hpos]; [exact Hnn |].
  simpl. split; [exact Hpos | split; [apply ov_inject_wf; apply vou_singleton_wf
                                     | apply ov_inject_size; lia]].
Qed.

Theorem bw_cexp_inject_int_nonpos_top : forall size i,
  size <= 0 -> bw_cexp_inject_int size i = Top.
Proof.
  intros size i Hle. unfold bw_cexp_inject_int.
  destruct (Z.leb_spec size 0); [reflexivity | lia].
Qed.

(** Unified cast dispatch covering both [_Bool] narrowing casts and general
    scalar casts ([STInt]/[STPtr]/[STFloat]), returning [Top] on unsupported
    types. *)
Definition bw_cexp_forward_cast (le : bool) (src_t dst_t : option scalar_type)
    (dst_is_bool : bool) (o : offsm_or_top) : offsm_or_top :=
  match o, src_t, dst_t with
  | O m, Some (STInt old_sz signed), Some (STInt new_sz dst_signed) =>
      if dst_is_bool then ov_cast le old_sz new_sz signed m
      else ov_forward_cast le (STInt old_sz signed) (STInt new_sz dst_signed) o
  | O _, Some st_src, Some st_dst =>
      ov_forward_cast le st_src st_dst o
  | _, _, _ => Top
  end.

Theorem bw_cexp_forward_cast_int_wf : forall le old_sz sg new_sz dsg dst_is_bool m,
  wf_offsetmap m -> 0 < old_sz -> 0 < new_sz -> om_size m = old_sz ->
  wf_offsm_val new_sz
    (bw_cexp_forward_cast le (Some (STInt old_sz sg)) (Some (STInt new_sz dsg))
       dst_is_bool (O m)).
Proof.
  intros le old_sz sg new_sz dsg dst_is_bool m Hw Ho Hn Hs.
  simpl. destruct dst_is_bool.
  - pose proof (ov_cast_wf le old_sz new_sz sg m Hw) as Hc.
    replace (Z.max 0 new_sz) with new_sz in Hc by lia. exact Hc.
  - unfold ov_forward_cast. simpl.
    destruct (Z.eqb_spec (om_size m) old_sz); [| lia].
    pose proof (ov_cast_wf le old_sz new_sz sg m Hw) as Hc.
    replace (Z.max 0 new_sz) with new_sz in Hc by lia. exact Hc.
Qed.

Theorem bw_cexp_forward_cast_int_sound : forall le old_sz sg new_sz dsg dst_is_bool m cw,
  wf_offsetmap m -> 0 < old_sz -> 0 < new_sz -> om_size m = old_sz ->
  gamma_offsm_val le old_sz (O m) cw ->
  gamma_offsm_val le new_sz
    (bw_cexp_forward_cast le (Some (STInt old_sz sg)) (Some (STInt new_sz dsg))
       dst_is_bool (O m))
    (cword_cast le old_sz new_sz sg cw).
Proof.
  intros le old_sz sg new_sz dsg dst_is_bool m cw Hw Ho Hn Hs Hg.
  simpl. destruct dst_is_bool.
  - apply ov_cast_sound; assumption.
  - unfold ov_forward_cast. simpl.
    destruct (Z.eqb_spec (om_size m) old_sz); [| lia].
    apply ov_cast_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: Reduced-product protocol (Cvalue <-> BitwiseOffsm_core)        *)
(** ========================================================================= *)

(** Lift a Cvalue + optional exact IEEE-754 singleton float bits into an
    [offsm_or_top] when the current bitwise value is [Top]. *)
Definition bw_cexp_to_offsm (st : scalar_type) (cv : CvalTypes.cval)
    (f32_bits f64_bits : option Z) (o : offsm_or_top) : offsm_or_top :=
  match o with
  | O _ => o
  | Top =>
      match st, f32_bits, f64_bits with
      | STFloat false, Some b32, _ => ov_float32_bits_to_offsm b32
      | STFloat true, _, Some b64 => ov_float64_bits_to_offsm b64
      | _, _, _ => ov_to_offsm st cv Top
      end
  end.

Inductive bw_unop_plan : Type :=
| UnopUseCore (pv : prod_val)
| UnopNarrowNative (o_in : offsm_or_top) (pv : prod_val).

(** Reduced-product unary operation plan fixing [#38]: when [is_pure_float]
    holds, the adapter must use the verified core result directly rather than
    invoking unpatched native [Cvalue.V.bitwise_signed_not] (which crashes on
    float intervals); for integer values (including [Ival.zero], where
    [is_pure_float = false]), the adapter narrows the native result. *)
Definition bw_cexp_reduced_unop_plan (le : bool) (st : scalar_type) (op : bw_unop)
    (cv : CvalTypes.cval) (is_pure_float : bool)
    (f32_bits f64_bits : option Z) (o : offsm_or_top) : bw_unop_plan :=
  let o1 := bw_cexp_to_offsm st cv f32_bits f64_bits o in
  let p' := ov_reduced_unop le st op {| pv_cval := cv; pv_offsm := o1 |} in
  if is_pure_float then UnopUseCore p'
  else UnopNarrowNative o1 p'.

Theorem bw_cexp_reduced_unop_plan_float_uses_core :
  forall le st op cv f32 f64 o,
    exists pv, bw_cexp_reduced_unop_plan le st op cv true f32 f64 o = UnopUseCore pv.
Proof.
  intros le st op cv f32 f64 o. unfold bw_cexp_reduced_unop_plan. eexists; reflexivity.
Qed.

Theorem bw_cexp_reduced_unop_plan_int_narrows :
  forall le st op cv f32 f64 o,
    exists o1 pv, bw_cexp_reduced_unop_plan le st op cv false f32 f64 o = UnopNarrowNative o1 pv.
Proof.
  intros le st op cv f32 f64 o. unfold bw_cexp_reduced_unop_plan. eexists; eexists; reflexivity.
Qed.

(** Binary reduced-product operand preparation: shift RHS is NOT converted to
    a bitwise offsetmap (it is a shift amount, not a bit-pattern operand). *)
Definition bw_cexp_reduced_binop_prep (st : scalar_type) (bop : bw_binop)
    (lv rv : CvalTypes.cval)
    (l_f32 l_f64 r_f32 r_f64 : option Z)
    (lo ro : offsm_or_top) : offsm_or_top * offsm_or_top :=
  let lo' := bw_cexp_to_offsm st lv l_f32 l_f64 lo in
  let ro' :=
    match bop with
    | BwShiftlt | BwShiftrt => ro
    | _ => bw_cexp_to_offsm st rv r_f32 r_f64 ro
    end
  in
  (lo', ro').

Theorem bw_cexp_binop_prep_shift_preserves_rhs :
  forall st lv rv lf32 lf64 rf32 rf64 lo ro,
    snd (bw_cexp_reduced_binop_prep st BwShiftlt lv rv lf32 lf64 rf32 rf64 lo ro) = ro /\
    snd (bw_cexp_reduced_binop_prep st BwShiftrt lv rv lf32 lf64 rf32 rf64 lo ro) = ro.
Proof.
  intros; split; reflexivity.
Qed.

Inductive bw_binop_finish : Type :=
| BinopKeepNativeCval (o' : offsm_or_top)
| BinopNarrowCval (pv : prod_val).

(** Eva [Abstract_value.S] protocol for [Shiftlt]: [CVal.forward_binop]
    returns the unwrapped mathematical left-shift [x * 2^s], and modular
    wrapping happens later in [rewrap_integer] (or signed overflow truncation).
    Thus [BwShiftlt] attaches the wrapped bitwise offsetmap while preserving
    the unwrapped native [CVal] until [bw_cexp_rewrap_integer] strengthens it. *)
Definition bw_cexp_reduced_binop_finish (le : bool) (st : scalar_type) (bop : bw_binop)
    (lv rv cv_res : CvalTypes.cval) (lo ro : offsm_or_top) : bw_binop_finish :=
  let p' := ov_reduced_binop le st bop
              {| pv_cval := lv; pv_offsm := lo |}
              {| pv_cval := rv; pv_offsm := ro |} cv_res in
  match bop with
  | BwShiftlt => BinopKeepNativeCval (pv_offsm p')
  | _ => BinopNarrowCval p'
  end.

Theorem bw_cexp_binop_finish_shiftlt_keeps_native :
  forall le st lv rv cv_res lo ro,
    exists o', bw_cexp_reduced_binop_finish le st BwShiftlt lv rv cv_res lo ro =
               BinopKeepNativeCval o'.
Proof.
  intros; unfold bw_cexp_reduced_binop_finish; eexists; reflexivity.
Qed.

(** Width-guarded [rewrap_integer] strengthening: strengthens [cv] via
    [ov_strengthen_v] only when [o = O m] has exact bit-width [om_size m = w]. *)
Definition bw_cexp_rewrap_integer (le : bool) (w : Z) (signed : bool)
    (cv : CvalTypes.cval) (o : offsm_or_top) : option CvalTypes.cval :=
  match o with
  | O m =>
      if Z.eqb (om_size m) w then
        Some (ov_strengthen_v le (STInt w signed) cv o)
      else None
  | Top => None
  end.

Theorem bw_cexp_rewrap_integer_mismatch_none : forall le w sg cv m,
  om_size m <> w -> bw_cexp_rewrap_integer le w sg cv (O m) = None.
Proof.
  intros le w sg cv m Hne. unfold bw_cexp_rewrap_integer.
  destruct (Z.eqb_spec (om_size m) w); [contradiction | reflexivity].
Qed.

Theorem bw_cexp_rewrap_integer_sound_int : forall le w sg cv o cv' z,
  0 < w -> wf_offsm_val w o ->
  CvalTypes.wf_cval 200 cv ->
  CvalTypes.gamma_cval cv (CvalTypes.CCInt z) ->
  gamma_offsm_int le w sg o z ->
  bw_cexp_rewrap_integer le w sg cv o = Some cv' ->
  CvalTypes.gamma_cval cv' (CvalTypes.CCInt z).
Proof.
  intros le w sg cv [m |] cv' z Hw Hwo Hwcv Hgc Hgi Heq; unfold bw_cexp_rewrap_integer in Heq; [| discriminate].
  destruct (Z.eqb_spec (om_size m) w) as [Hs | Hne]; [| discriminate].
  inversion Heq; subst cv'.
  exact (ov_strengthen_v_sound_int le w sg cv (O m) z Hw Hwo Hwcv Hgc Hgi).
Qed.

Inductive bw_cast_finish : Type :=
| CastKeepNative
| CastStrengthenOnly (cv' : CvalTypes.cval)
| CastNarrowBoth (pv : prod_val).

(** Reduced-product cast dispatch: [_Bool] casts strengthen only from the
    post-cast offsetmap [o_res], while general casts run [ov_reduced_cast]. *)
Definition bw_cexp_reduced_cast_finish (le : bool)
    (src_t dst_t : option scalar_type) (dst_is_bool : bool)
    (cv_in cv_res : CvalTypes.cval) (o_in o_res : offsm_or_top) : bw_cast_finish :=
  match src_t, dst_t, o_in with
  | Some st_src, Some st_dst, O _ =>
      if dst_is_bool then
        match o_res with
        | Top => CastKeepNative
        | O _ => CastStrengthenOnly (ov_strengthen_v le st_dst cv_res o_res)
        end
      else
        CastNarrowBoth (ov_reduced_cast le st_src st_dst {| pv_cval := cv_in; pv_offsm := o_in |} cv_res)
  | _, _, _ => CastKeepNative
  end.

Theorem bw_cexp_reduced_cast_top_keeps_native : forall le src_t dst_t is_b cv1 cv2 o_res,
  bw_cexp_reduced_cast_finish le src_t dst_t is_b cv1 cv2 Top o_res = CastKeepNative.
Proof.
  intros le [s |] [d |] is_b cv1 cv2 o_res; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Domain store, multi-location extract, and overwrite dispatch   *)
(** ========================================================================= *)

Definition bw_cexp_store_loc_hc (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (le store_redundant : bool)
    (loc : location) (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store_hc intern env le true loc (bw_cexp_norm_val store_redundant v) st.

Theorem bw_cexp_store_loc_hc_wf : forall intern env le sr loc sz v st,
  (forall t, intern t = t) ->
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  0 < sz -> wf_offsm_val sz v ->
  wf_bw_state env (bw_cexp_store_loc_hc intern env le sr loc v st).
Proof.
  intros intern env le sr loc sz v st Hint He Hst Hloc Hsz Hv.
  unfold bw_cexp_store_loc_hc.
  apply (bw_store_hc_wf intern env le true loc sz); try assumption.
  apply bw_cexp_norm_val_wf; exact Hv.
Qed.

Theorem bw_cexp_store_loc_hc_sound :
  forall intern env le sr dst sz v st cs M' b o cw,
    (forall t, intern t = t) ->
    wf_env env -> wf_bw_state env st -> wf_loc dst ->
    0 < sz -> wf_offsm_val sz v ->
    gamma_bw_state env le st cs ->
    gamma_loc dst b o -> cs_live cs b = true ->
    gamma_offsm_val le sz v cw ->
    (match loc_size dst with
     | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
     | STop => bi_validity (env b) <> VInvalid
     end) ->
    (match loc_size dst with
     | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
     | STop => True
     end) ->
    gamma_bw_state env le (bw_cexp_store_loc_hc intern env le sr dst v st) (cs_set_mem cs b M').
Proof.
  intros intern env le sr dst sz v st cs M' b o cw Hint He Hst Hloc Hsz Hv Hg Hgl Hlive Hgv Hacc Hmem.
  unfold bw_cexp_store_loc_hc.
  apply (bw_store_hc_sound intern env le true dst sz (bw_cexp_norm_val sr v) st cs M' b o cw);
    try assumption.
  - apply bw_cexp_norm_val_wf; exact Hv.
  - apply bw_cexp_norm_val_sound; exact Hgv.
Qed.

(** Multi-location [extract_lval] fold with volatile / non-scalar / empty-state
    guards and redundancy coarsening. Returns [None] for empty location set
    (bottom), or [Some v] for the joined [offsm_or_top]. *)
Fixpoint bw_cexp_extract_locs_go (env : model_env) (le sr : bool) (st : bw_state)
    (locs : list location) (acc : option offsm_or_top) : option offsm_or_top :=
  match locs with
  | [] => acc
  | loc :: rest =>
      let v := bw_cexp_norm_val sr (bw_extract_lval env le st loc) in
      let acc' :=
        match acc with
        | None => Some v
        | Some a => Some (ov_join a v)
        end
      in
      bw_cexp_extract_locs_go env le sr st rest acc'
  end.

Definition bw_cexp_is_empty_or_top (st : bw_state) : bool :=
  match st with
  | BWTop | BWMap Empty => true
  | _ => false
  end.

Definition bw_cexp_extract_lval_fold (env : model_env) (le sr : bool)
    (volatile is_scalar : bool) (st : bw_state) (locs : list location)
    : option offsm_or_top :=
  if (negb sr && bw_cexp_is_empty_or_top st) || volatile || negb is_scalar then
    Some Top
  else
    bw_cexp_extract_locs_go env le sr st locs None.

Theorem bw_cexp_extract_lval_volatile_top : forall env le sr is_scalar st locs,
  bw_cexp_extract_lval_fold env le sr true is_scalar st locs = Some Top.
Proof.
  intros; unfold bw_cexp_extract_lval_fold. rewrite orb_true_r. reflexivity.
Qed.

Theorem bw_cexp_extract_lval_nonscalar_top : forall env le sr vol st locs,
  bw_cexp_extract_lval_fold env le sr vol false st locs = Some Top.
Proof.
  intros; unfold bw_cexp_extract_lval_fold. rewrite orb_true_r. reflexivity.
Qed.

(** Complete [overwrite] dispatch handling [BWBottom], [BWTop], [BWMap Empty],
    and [BWMap _] cleanly in Rocq. *)
Definition bw_cexp_overwrite_hc (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (bases : pset) (st by_st : bw_state) : bw_state :=
  match st, by_st with
  | BWBottom, _ | _, BWBottom => BWBottom
  | BWTop, _ | _, BWTop => BWTop
  | BWMap Empty, _ => by_st
  | BWMap _, BWMap _ => bw_overwrite_hc intern fast_eq bases st by_st
  end.

(** ========================================================================= *)
(** Section 4: Canonical structural comparison and hashing for offsetmaps     *)
(** ========================================================================= *)

Definition bw_lex_cmp (c1 c2 : comparison) : comparison :=
  match c1 with Eq => c2 | _ => c1 end.

Definition bw_cmp_bool (a b : bool) : comparison :=
  match a, b with
  | false, false | true, true => Eq
  | false, true => Lt
  | true, false => Gt
  end.

Definition bw_cmp_opt_z (a b : option Z) : comparison :=
  match a, b with
  | None, None => Eq
  | None, Some _ => Lt
  | Some _, None => Gt
  | Some x, Some y => Z.compare x y
  end.

Definition bw_cmp_v_scalar (a b : v_scalar) : comparison :=
  match a, b with
  | VBot, VBot => Eq
  | VBot, _ => Lt
  | _, VBot => Gt
  | VZero, VZero => Eq
  | VZero, _ => Lt
  | _, VZero => Gt
  | VTop, VTop => Eq
  | VTop, _ => Lt
  | _, VTop => Gt
  | VInt mn1 mx1 r1 m1, VInt mn2 mx2 r2 m2 =>
      bw_lex_cmp (bw_cmp_opt_z mn1 mn2)
        (bw_lex_cmp (bw_cmp_opt_z mx1 mx2)
          (bw_lex_cmp (Z.compare r1 r2) (Z.compare m1 m2)))
  end.

Definition bw_cmp_vou (a b : v_or_uninit) : comparison :=
  bw_lex_cmp (bw_cmp_bool (v_init (vou_flags a)) (v_init (vou_flags b)))
    (bw_lex_cmp (bw_cmp_bool (v_esc (vou_flags a)) (v_esc (vou_flags b)))
      (bw_cmp_v_scalar (vou_val a) (vou_val b))).

Definition bw_cmp_slice (a b : slice) : comparison :=
  bw_lex_cmp (Z.compare (sl_lo a) (sl_lo b))
    (bw_lex_cmp (Z.compare (sl_hi a) (sl_hi b))
      (bw_lex_cmp (Z.compare (sl_rem a) (sl_rem b))
        (bw_lex_cmp (Z.compare (sl_modu a) (sl_modu b))
          (bw_cmp_vou (sl_val a) (sl_val b))))).

Fixpoint bw_cmp_offsm (a b : offsetmap) : comparison :=
  match a, b with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | s1 :: r1, s2 :: r2 => bw_lex_cmp (bw_cmp_slice s1 s2) (bw_cmp_offsm r1 r2)
  end.

Definition bw_cmp_offsm_or_top (a b : offsm_or_top) : comparison :=
  match a, b with
  | Top, Top => Eq
  | O _, Top => Lt
  | Top, O _ => Gt
  | O x, O y => bw_cmp_offsm x y
  end.

Definition bw_hash_mask : Z := 1073741823.

Definition bw_hash_mix (h x : Z) : Z :=
  Z.land (Z.lxor (h * 65599) (Z.land x bw_hash_mask)) bw_hash_mask.

Definition bw_hash_opt_z (h : Z) (o : option Z) : Z :=
  match o with
  | None => bw_hash_mix h 0
  | Some z => bw_hash_mix (bw_hash_mix h 1) z
  end.

Definition bw_hash_vou (v : v_or_uninit) : Z :=
  let h0 := bw_hash_mix (if v_init (vou_flags v) then 3 else 1)
                        (if v_esc (vou_flags v) then 5 else 2) in
  match vou_val v with
  | VBot => bw_hash_mix h0 1
  | VZero => bw_hash_mix h0 2
  | VTop => bw_hash_mix h0 3
  | VInt mn mx r m =>
      bw_hash_mix (bw_hash_mix (bw_hash_opt_z (bw_hash_opt_z (bw_hash_mix h0 4) mn) mx) r) m
  end.

Definition bw_hash_slice (s : slice) : Z :=
  bw_hash_mix
    (bw_hash_mix
      (bw_hash_mix
        (bw_hash_mix (bw_hash_mix 7 (sl_lo s)) (sl_hi s))
        (sl_rem s))
      (sl_modu s))
    (bw_hash_vou (sl_val s)).

Definition bw_hash_offsm (o : offsetmap) : Z :=
  fold_left (fun acc s => bw_hash_mix acc (bw_hash_slice s)) o 17.

Definition bw_hash_offsm_or_top (o : offsm_or_top) : Z :=
  match o with
  | Top => 7895
  | O m => bw_hash_mix 31 (bw_hash_offsm m)
  end.

Lemma bw_cmp_bool_refl : forall b, bw_cmp_bool b b = Eq.
Proof. intros []; reflexivity. Qed.

Lemma bw_cmp_opt_z_refl : forall o, bw_cmp_opt_z o o = Eq.
Proof. intros [z |]; simpl; [apply Z.compare_refl | reflexivity]. Qed.

Theorem bw_cmp_offsm_refl : forall m, bw_cmp_offsm m m = Eq.
Proof.
  induction m as [| [lo hi r md [[i e] v]] rest IH]; simpl; [reflexivity |].
  unfold bw_cmp_slice, bw_cmp_vou; simpl.
  rewrite !Z.compare_refl, !bw_cmp_bool_refl; simpl.
  destruct v as [| | | mn mx r0 m0]; simpl;
    try rewrite !bw_cmp_opt_z_refl; try rewrite !Z.compare_refl; simpl; exact IH.
Qed.

Theorem bw_cmp_offsm_or_top_refl : forall o, bw_cmp_offsm_or_top o o = Eq.
Proof.
  intros [m |]; simpl; [apply bw_cmp_offsm_refl | reflexivity].
Qed.
