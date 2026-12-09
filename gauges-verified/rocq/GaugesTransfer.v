From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From GaugesVerified Require Import GaugesTypes GaugesBounds.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Transfer functions of Gauges_core: expression translation with overflow   *)
(** and cast guards, assignment, backward loop-counter reduction, variable    *)
(** evaluation and argument binding.  Mirrors [translate_exp], [assign],      *)
(** [backward_loop] of module [G] and [assume_exp], [extract_lval],           *)
(** [start_call] of module [D] in Frama-C 34.0~beta                           *)
(** [src/plugins/eva/domains/gauges/gauges_domain.ml].                        *)
(**                                                                           *)
(** Only the theorems of [GaugesBounds.v] listed in the Phase 1 contract are  *)
(** used.  Lower-level facts proved here carry the prefix [gt_].              *)
(**                                                                           *)
(** Named design assumptions of the concrete semantics:                       *)
(**  A1. An arithmetic node whose ideal result is a pointer into a variable   *)
(**      (non-null base) keeps that result unchanged, whatever its type.      *)
(**      This is upstream's "we consider pointers offsets never overflow".    *)
(**  A2. An arithmetic node of pointer type whose ideal result is an          *)
(**      absolute address (null base) is wrapped as an unsigned integer of    *)
(**      the pointer width and raises no overflow alarm.  This is what the    *)
(**      evaluator does ([handle_overflow] sends [TSPtr] to [assume_pointer], *)
(**      which rewraps to [pointer_range]).                                   *)
(**  A3. A cast of a pointer into a variable to an integer type narrower      *)
(**      than a pointer gives an integer about which nothing is known (the    *)
(**      low bits of an address); a cast to an integer type at least as wide  *)
(**      as a pointer, or to a pointer type, keeps the pointer.  This is      *)
(**      [Cvalue.V.cast_int_to_int] ([to_int]: garbled mix below the pointer  *)
(**      size).                                                               *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Scalar types, configuration, expressions                               *)
(** ------------------------------------------------------------------------- *)

(** [Eval_typ.classify_as_scalar]: an integer type ([TSInt]), a pointer type
    ([TSPtr], unsigned with the width of a pointer), or anything else (float,
    aggregate: [GTOther]). *)
Inductive gtyp : Type :=
| GTInt (bits : Z) (signed : bool)
| GTPtr
| GTOther.

(** The two kernel options read by [fits_in_type] and the pointer width. *)
Record gconfig : Type := mk_gconfig {
  cfg_signed_overflow : bool;
  cfg_unsigned_overflow : bool;
  cfg_ptr_bits : Z
}.

(** [Kernel.SignedOverflow] is on and [Kernel.UnsignedOverflow] is off by
    default. *)
Definition gconfig_default : gconfig := mk_gconfig true false 64.

Definition cfg_wf (cfg : gconfig) : Prop := 1 <= cfg_ptr_bits cfg.

Definition gtyp_wf (ty : gtyp) : Prop :=
  match ty with
  | GTInt bits _ => 1 <= bits
  | GTPtr => True
  | GTOther => True
  end.

Definition cfg_overflow_alarm (cfg : gconfig) (signed : bool) : bool :=
  if signed then cfg_signed_overflow cfg else cfg_unsigned_overflow cfg.

(** The integer range of a scalar type ([ir] upstream). *)
Definition gtyp_range (cfg : gconfig) (ty : gtyp) : option (Z * bool) :=
  match ty with
  | GTInt bits sg => Some (bits, sg)
  | GTPtr => Some (cfg_ptr_bits cfg, false)
  | GTOther => None
  end.

(** The binary operators [aux_binop] translates.  [GPlusPI] and [GMinusPI]
    carry [ptr_size e1], the size in bytes of the pointed type. *)
Inductive gbinop : Type :=
| GPlusA
| GMinusA
| GMult
| GPlusPI (size : Z)
| GMinusPI (size : Z).

(** Expressions, one constructor per case of [aux_gauge].  Every node carries
    its type and an oracle: the value [to_v] gives for that very
    sub-expression, [None] when it is not representable (float, several
    bases, variable validity).
    - [GELeaf]: everything [aux_gauge] gives up on (constants, address-of,
      comparisons, shifts, divisions, bitwise operators, an lvalue for which
      [loc_to_base] fails, pointer arithmetic whose pointed size is unknown).
    - [GEVar]: an lvalue that [loc_to_base] maps to the tracked base [b].
    - [GECast]: a cast to the node's type.
    - [GENeg]: unary minus.
    - [GEBin]: one of the five translated binary operators. *)
Inductive gexp : Type :=
| GELeaf (ty : gtyp) (o : option gval)
| GEVar (ty : gtyp) (o : option gval) (b : base_id)
| GECast (ty : gtyp) (o : option gval) (e : gexp)
| GENeg (ty : gtyp) (o : option gval) (e : gexp)
| GEBin (ty : gtyp) (o : option gval) (op : gbinop) (e1 e2 : gexp).

Definition gexp_typ (e : gexp) : gtyp :=
  match e with
  | GELeaf ty _ => ty
  | GEVar ty _ _ => ty
  | GECast ty _ _ => ty
  | GENeg ty _ _ => ty
  | GEBin ty _ _ _ _ => ty
  end.

Definition gexp_oracle (e : gexp) : option gval :=
  match e with
  | GELeaf _ o => o
  | GEVar _ o _ => o
  | GECast _ o _ => o
  | GENeg _ o _ => o
  | GEBin _ o _ _ _ => o
  end.

Definition gt_oracle_wf (o : option gval) : Prop :=
  match o with
  | Some v => wf_gv v
  | None => True
  end.

(** Syntactic well-formedness: oracle values and types are well formed, and
    the operand of a unary minus has the type of the node.  Upstream checks
    the result of a unary minus against the type of the OPERAND
    ([UnOp (Neg, e, _) -> fits_in_type e.typ ...], where the inner [e] shadows
    the node), while the evaluator wraps at the type of the node; the two
    agree on a typed AST, hence the side condition. *)
Fixpoint gexp_wf (e : gexp) : Prop :=
  gt_oracle_wf (gexp_oracle e) /\
  gtyp_wf (gexp_typ e) /\
  match e with
  | GELeaf _ _ => True
  | GEVar _ _ _ => True
  | GECast _ _ e1 => gexp_wf e1
  | GENeg ty _ e1 => gexp_typ e1 = ty /\ gexp_wf e1
  | GEBin _ _ _ e1 e2 => gexp_wf e1 /\ gexp_wf e2
  end.

(** ------------------------------------------------------------------------- *)
(** 2. Concrete semantics                                                     *)
(** ------------------------------------------------------------------------- *)

Definition gt_range_lo (bits : Z) (signed : bool) : Z :=
  if signed then - 2 ^ (bits - 1) else 0.

Definition gt_range_hi (bits : Z) (signed : bool) : Z :=
  if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1.

Definition gt_in_range (bits : Z) (signed : bool) (z : Z) : Prop :=
  gt_range_lo bits signed <= z <= gt_range_hi bits signed.

Definition gt_range_itv (bits : Z) (signed : bool) : IvalSpec.itv :=
  IvalSpec.inject_range (Some (gt_range_lo bits signed)) (Some (gt_range_hi bits signed)).

Definition gt_is_null (c : gconc) : bool := Z.eqb (fst c) base_null.

(** Value [c] of an arithmetic node of type [ty] whose ideal (unbounded)
    result is [ci].
    - Integer type, integer result: when the overflow alarm of the type's
      signedness is on, the execution exists only if the ideal result is in
      range (otherwise the analysis stops it with an alarm); the value is
      the wrapped result (which is the ideal one when it is in range).
    - Pointer type, absolute address: wrapped at the pointer width, no
      alarm (A2).
    - Non-null base: unchanged (A1).
    - Any other type: nothing is known. *)
Definition gt_arith_result (cfg : gconfig) (ty : gtyp) (ci c : gconc) : Prop :=
  match ty with
  | GTInt bits sg =>
      if gt_is_null ci
      then (cfg_overflow_alarm cfg sg = true -> gt_in_range bits sg (snd ci)) /\
           c = (base_null, IvalSpec.z_cast bits sg (snd ci))
      else c = ci
  | GTPtr =>
      if gt_is_null ci
      then c = (base_null, IvalSpec.z_cast (cfg_ptr_bits cfg) false (snd ci))
      else c = ci
  | GTOther => True
  end.

(** Value [c] of a cast to [ty] of the value [ci].  A cast always wraps an
    integer; a pointer is kept by a type wide enough and lost otherwise
    (A3). *)
Definition gt_cast_result (cfg : gconfig) (ty : gtyp) (ci c : gconc) : Prop :=
  match ty with
  | GTInt bits sg =>
      if gt_is_null ci
      then c = (base_null, IvalSpec.z_cast bits sg (snd ci))
      else if Z.leb (cfg_ptr_bits cfg) bits then c = ci else fst c = base_null
  | GTPtr =>
      if gt_is_null ci
      then c = (base_null, IvalSpec.z_cast (cfg_ptr_bits cfg) false (snd ci))
      else c = ci
  | GTOther => True
  end.

(** Ideal results.  Operand shapes outside the integer / pointer-plus-integer
    cases (two pointers added, a pointer negated or multiplied) leave the
    result unconstrained: the translation must then rely on the oracle. *)
Definition gt_neg_ideal (c1 ci : gconc) : Prop :=
  fst c1 = base_null -> ci = (base_null, - snd c1).

Definition gt_binop_ideal (op : gbinop) (c1 c2 ci : gconc) : Prop :=
  match op with
  | GPlusA => (fst c1 = base_null \/ fst c2 = base_null) -> ci = gc_add c1 c2
  | GMinusA => fst c2 = base_null -> ci = (fst c1, snd c1 - snd c2)
  | GMult => fst c1 = base_null -> fst c2 = base_null -> ci = (base_null, snd c1 * snd c2)
  | GPlusPI size => fst c2 = base_null -> ci = (fst c1, snd c1 + size * snd c2)
  | GMinusPI size => fst c2 = base_null -> ci = (fst c1, snd c1 - size * snd c2)
  end.

Definition gt_oracle_ok (o : option gval) (c : gconc) : Prop :=
  match o with
  | Some v => gamma_gv v c
  | None => True
  end.

(** [gexp_sem cfg env e c]: in the environment [env], the expression [e]
    evaluates to [c], and along that evaluation the value of every node lies
    in the oracle annotation of the node.  It is a relation: an execution
    stopped by an overflow alarm has no value, and the unconstrained cases
    above have several.  With every oracle set to [None] this is the plain
    semantics of the expression. *)
Fixpoint gexp_sem (cfg : gconfig) (env : base_id -> gconc) (e : gexp) (c : gconc) : Prop :=
  gt_oracle_ok (gexp_oracle e) c /\
  match e with
  | GELeaf _ _ => True
  | GEVar _ _ b => c = env b
  | GECast ty _ e1 =>
      exists c1, gexp_sem cfg env e1 c1 /\ gt_cast_result cfg ty c1 c
  | GENeg ty _ e1 =>
      exists c1 ci,
        gexp_sem cfg env e1 c1 /\ gt_neg_ideal c1 ci /\ gt_arith_result cfg ty ci c
  | GEBin ty _ op e1 e2 =>
      exists c1 c2 ci,
        gexp_sem cfg env e1 c1 /\ gexp_sem cfg env e2 c2 /\
        gt_binop_ideal op c1 c2 ci /\ gt_arith_result cfg ty ci c
  end.

(** ------------------------------------------------------------------------- *)
(** 3. Translation of expressions ([translate_exp])                           *)
(** ------------------------------------------------------------------------- *)

Definition gt_bind {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with
  | Some a => f a
  | None => None
  end.

(** [aux e = try aux_gauge e with Untranslatable -> Gauge.ct (to_v e)]. *)
Definition gt_fallback (o : option gval) (p : option gauge) : option gauge :=
  match p with
  | Some g => Some g
  | None => option_map gauge_ct o
  end.

(** Upstream's [gauge_from_state]: the coefficient list stops at the first
    [MultipleIterations] loop whose map has no binding for [b]. *)
Fixpoint g_coeffs_truncated (b : base_id) (l : list (loop_id * iter_info)) : list gbounds :=
  match l with
  | [] => []
  | (_, PreciseIteration _) :: q => gb_zero :: g_coeffs_truncated b q
  | (_, MultipleIterations _ coeffs) :: q =>
      match am_find b coeffs with
      | Some c => c :: g_coeffs_truncated b q
      | None => []
      end
  end.

Definition g_gauge_from_state_upstream (s : gstate) (b : base_id) : option gauge :=
  match am_find b (gs_mv s) with
  | Some v => Some (mk_gauge v (g_coeffs_truncated b (gs_loops s)))
  | None => None
  end.

Definition gt_is_ptr_typ (ty : gtyp) : bool :=
  match ty with
  | GTPtr => true
  | _ => false
  end.

Definition gt_keeps_ptr (cfg : gconfig) (ty : gtyp) : bool :=
  match ty with
  | GTInt bits _ => Z.leb (cfg_ptr_bits cfg) bits
  | GTPtr => true
  | GTOther => false
  end.

(** [fits_in_type]: is the range check skipped?  Upstream skips it for an
    operation that is not a cast when the overflow alarm of the type's
    signedness is on.  The verified version ([strict = true]) never skips it
    for a pointer type, because pointer arithmetic raises no overflow alarm
    (A2). *)
Definition gt_fits_skip (strict : bool) (cfg : gconfig) (is_cast : bool) (ty : gtyp)
    (sg : bool) : bool :=
  negb is_cast && cfg_overflow_alarm cfg sg && negb (strict && gt_is_ptr_typ ty).

(** [fits_in_type]: the range check.  An integer gauge must evaluate inside
    the range of the type.  Upstream accepts every pointer gauge; the
    verified version refuses a pointer cast to a narrower integer type
    (A3). *)
Definition gt_fits_check (strict : bool) (cfg : gconfig) (s : gstate) (is_cast : bool)
    (ty : gtyp) (bits : Z) (sg : bool) (g : gauge) : option gauge :=
  let v := g_eval_gauge s g in
  if Z.eqb (gv_base v) base_null then
    if IvalSpec.is_included (gv_itv v) (gt_range_itv bits sg) then Some g else None
  else if strict && is_cast && negb (gt_keeps_ptr cfg ty) then None else Some g.

Definition g_fits_gen (strict : bool) (cfg : gconfig) (s : gstate) (is_cast : bool)
    (ty : gtyp) (g : gauge) : option gauge :=
  match gtyp_range cfg ty with
  | None => None
  | Some (bits, sg) =>
      if gt_fits_skip strict cfg is_cast ty sg then Some g
      else gt_fits_check strict cfg s is_cast ty bits sg g
  end.

Definition g_binop_gauge (op : gbinop) (g1 g2 : gauge) : option gauge :=
  match op with
  | GPlusA => gauge_add g1 g2
  | GMinusA => gauge_sub g1 g2
  | GMult => gauge_mul g1 g2
  | GPlusPI size => gt_bind (gauge_mul_ct size g2) (gauge_add g1)
  | GMinusPI size =>
      gt_bind (gauge_mul_ct size g2) (fun m => gt_bind (gauge_neg m) (gauge_add g1))
  end.

(** [translate_exp].  [strict = false] is upstream ([gauge_from_state],
    unguarded [fits_in_type]); [strict = true] is the verified version (total
    [g_extract_gauge], guarded [fits_in_type]). *)
Fixpoint g_translate_gen (strict : bool) (cfg : gconfig) (s : gstate) (e : gexp)
  : option gauge :=
  gt_fallback (gexp_oracle e)
    (match e with
     | GELeaf _ _ => None
     | GEVar _ _ b =>
         if strict then g_extract_gauge s b else g_gauge_from_state_upstream s b
     | GECast ty _ e1 =>
         gt_bind (g_translate_gen strict cfg s e1) (g_fits_gen strict cfg s true ty)
     | GENeg _ _ e1 =>
         gt_bind (g_translate_gen strict cfg s e1)
           (fun g1 =>
              gt_bind (gauge_neg g1) (g_fits_gen strict cfg s false (gexp_typ e1)))
     | GEBin ty _ op e1 e2 =>
         gt_bind (g_translate_gen strict cfg s e1)
           (fun g1 =>
              gt_bind (g_translate_gen strict cfg s e2)
                (fun g2 =>
                   gt_bind (g_binop_gauge op g1 g2) (g_fits_gen strict cfg s false ty)))
     end).

Definition g_fits_in_type : gconfig -> gstate -> bool -> gtyp -> gauge -> option gauge :=
  g_fits_gen true.
Definition g_fits_in_type_upstream : gconfig -> gstate -> bool -> gtyp -> gauge -> option gauge :=
  g_fits_gen false.

Definition g_translate_exp : gconfig -> gstate -> gexp -> option gauge :=
  g_translate_gen true.
Definition g_translate_exp_upstream : gconfig -> gstate -> gexp -> option gauge :=
  g_translate_gen false.

(** ------------------------------------------------------------------------- *)
(** 4. Elementary facts                                                       *)
(** ------------------------------------------------------------------------- *)

Lemma gt_null_eta : forall c : gconc, fst c = base_null -> (base_null, snd c) = c.
Proof.
  intros [b z] H. cbn [fst snd] in *. subst b. reflexivity.
Qed.

Lemma gt_gamma_gauge_base : forall lams g c,
  gamma_gauge lams g c -> fst c = gv_base (g_ct g).
Proof.
  intros lams g c [c0 [ds [[Hb _] _]]]. exact Hb.
Qed.

Lemma gt_in_scaled_zero_inv : forall lam d, in_scaled lam gb_zero d -> d = 0.
Proof.
  intros lam d [_ [Hlo Hhi]]. cbn [gb_zero gb_lo gb_hi] in Hlo, Hhi. lia.
Qed.

Lemma gt_disp_all_zero : forall lams cs ds,
  (forall c, In c cs -> c = gb_zero) -> disp_ok cs lams ds -> sum_list ds = 0.
Proof.
  induction lams as [| lam lq IH]; intros cs ds Hz Hd.
  - destruct ds as [| d dq]; cbn [disp_ok] in Hd; [reflexivity | contradiction].
  - destruct ds as [| d dq]; cbn [disp_ok] in Hd; [contradiction |].
    destruct Hd as [H1 H2].
    assert (Hhd : hd gb_zero cs = gb_zero).
    { destruct cs as [| c q]; cbn [hd]; [reflexivity | apply Hz; left; reflexivity]. }
    rewrite Hhd in H1. apply gt_in_scaled_zero_inv in H1.
    assert (Htl : sum_list dq = 0).
    { apply (IH (tl cs) dq); [| exact H2].
      intros c Hc. apply Hz. destruct cs as [| c' q]; cbn [tl] in Hc;
        [contradiction | right; exact Hc]. }
    unfold sum_list in *. cbn [fold_right]. lia.
Qed.

Lemma gt_gamma_gauge_nil : forall lams v c,
  gamma_gauge lams (mk_gauge v []) c -> gamma_gv v c.
Proof.
  intros lams v c [c0 [ds [[Hb Hi] [Hd Hs]]]].
  cbn [g_ct g_coeffs fst snd] in *.
  assert (Hz : sum_list ds = 0).
  { apply (gt_disp_all_zero lams [] ds); [| exact Hd]. intros x Hx. destruct Hx. }
  split; [exact Hb |].
  replace (snd c) with c0 by lia. exact Hi.
Qed.

(** The environment is read only at the bases bound in the state. *)
Lemma gt_gamma_gstate_env_ext : forall s env env' lams,
  (forall b v, am_find b (gs_mv s) = Some v -> env' b = env b) ->
  gamma_gstate s (mk_gcs env lams) ->
  gamma_gstate s (mk_gcs env' lams).
Proof.
  intros s env env' lams Hext [Hl Hv]. split; [exact Hl |].
  intros b v Hf. cbn [gc_env gc_lams] in *.
  rewrite (Hext b v Hf). apply Hv. exact Hf.
Qed.

Lemma gt_z_cast_id : forall bits sg z,
  1 <= bits -> gt_in_range bits sg z -> IvalSpec.z_cast bits sg z = z.
Proof.
  intros bits sg z Hb Hr.
  destruct (IvalArith.pow2_size_rel bits Hb) as [Hpos Hpow].
  unfold gt_in_range, gt_range_lo, gt_range_hi in Hr. unfold IvalSpec.z_cast.
  destruct sg; cbv beta iota zeta in *.
  - rewrite Z.mod_small by lia. lia.
  - apply Z.mod_small. lia.
Qed.

Lemma gt_range_itv_wf : forall bits sg, 1 <= bits -> IvalSpec.wf (gt_range_itv bits sg).
Proof.
  intros bits sg Hb.
  destruct (IvalArith.pow2_size_rel bits Hb) as [Hpos Hpow].
  unfold gt_range_itv. apply IvalSpec.inject_range_wf.
  unfold gt_range_lo, gt_range_hi. destruct sg; cbv beta iota; lia.
Qed.

Lemma gt_range_check_sound : forall bits sg v c,
  1 <= bits -> wf_gv v -> gamma_gv v c ->
  IvalSpec.is_included (gv_itv v) (gt_range_itv bits sg) = true ->
  gt_in_range bits sg (snd c).
Proof.
  intros bits sg v c Hb Hwf [_ Hg] Hinc.
  pose proof (IvalSpec.is_included_sound _ _ Hwf (gt_range_itv_wf bits sg Hb) Hinc _ Hg) as H.
  unfold gt_range_itv in H. apply IvalSpec.inject_range_sound in H.
  exact H.
Qed.

Lemma gt_gc_add_null_r : forall c1 c2 : gconc,
  fst c2 = base_null -> gc_add c1 c2 = (fst c1, snd c1 + snd c2).
Proof.
  intros [b1 z1] [b2 z2] H. unfold gc_add. cbn [fst snd] in *. subst b2.
  destruct (Z.eqb_spec b1 base_null); congruence.
Qed.

Lemma gt_gc_sub_null_r : forall c1 c2 : gconc,
  fst c2 = base_null -> gc_add c1 (gc_neg c2) = (fst c1, snd c1 - snd c2).
Proof.
  intros c1 c2 H. rewrite gt_gc_add_null_r by exact H.
  unfold gc_neg. cbn [fst snd]. replace (snd c1 + - snd c2) with (snd c1 - snd c2) by lia.
  reflexivity.
Qed.

Lemma gt_gc_neg_null : forall c : gconc,
  fst c = base_null -> gc_neg c = (base_null, - snd c).
Proof.
  intros [b z] H. unfold gc_neg. cbn [fst snd] in *. subst b. reflexivity.
Qed.

Lemma gt_gauge_add_some : forall g1 g2 g,
  gauge_add g1 g2 = Some g ->
  gv_base (g_ct g1) = base_null \/ gv_base (g_ct g2) = base_null.
Proof.
  intros g1 g2 g. unfold gauge_add, gv_add.
  destruct (Z.eqb_spec (gv_base (g_ct g1)) base_null) as [H1 | H1]; [left; exact H1 |].
  destruct (Z.eqb_spec (gv_base (g_ct g2)) base_null) as [H2 | H2]; [right; exact H2 |].
  intro H. discriminate H.
Qed.

Lemma gt_gauge_neg_some : forall g g',
  gauge_neg g = Some g' -> gv_base (g_ct g) = base_null.
Proof.
  intros g g'. unfold gauge_neg, gv_neg.
  destruct (Z.eqb_spec (gv_base (g_ct g)) base_null) as [H1 | H1]; [intros _; exact H1 |].
  intro H. discriminate H.
Qed.

Lemma gt_gauge_mul_ct_some : forall k g g',
  gauge_mul_ct k g = Some g' -> gv_base (g_ct g) = base_null.
Proof.
  intros k g g'. unfold gauge_mul_ct, gv_scale.
  destruct (Z.eqb_spec (gv_base (g_ct g)) base_null) as [H1 | H1]; [intros _; exact H1 |].
  intro H. discriminate H.
Qed.

Lemma gt_project_int_null : forall v k,
  gv_project_int v = Some k -> gv_base v = base_null.
Proof.
  intros v k. unfold gv_project_int.
  destruct (Z.eqb_spec (gv_base v) base_null) as [H1 | H1]; [intros _; exact H1 |].
  intro H. discriminate H.
Qed.

Lemma gt_gauge_mul_some : forall g1 g2 g,
  gauge_mul g1 g2 = Some g ->
  gv_base (g_ct g1) = base_null /\ gv_base (g_ct g2) = base_null.
Proof.
  intros g1 g2 g. unfold gauge_mul.
  destruct (g_coeffs g1) as [| c1 q1].
  - destruct (gv_project_int (g_ct g1)) as [k |] eqn:Hk; [| intro H; discriminate H].
    intro H. split; [eapply gt_project_int_null; exact Hk | eapply gt_gauge_mul_ct_some; exact H].
  - destruct (g_coeffs g2) as [| c2 q2]; [| intro H; discriminate H].
    destruct (gv_project_int (g_ct g2)) as [k |] eqn:Hk; [| intro H; discriminate H].
    intro H. split; [eapply gt_gauge_mul_ct_some; exact H | eapply gt_project_int_null; exact Hk].
Qed.

Lemma gt_gauge_sub_some : forall g1 g2 g,
  gauge_sub g1 g2 = Some g -> gv_base (g_ct g2) = base_null.
Proof.
  intros g1 g2 g. unfold gauge_sub.
  destruct (gauge_neg g2) as [n |] eqn:Hn; [| intro H; discriminate H].
  intros _. eapply gt_gauge_neg_some. exact Hn.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Soundness of [fits_in_type]                                            *)
(** ------------------------------------------------------------------------- *)

Lemma gt_fits_eq : forall strict cfg s is_cast ty g g',
  g_fits_gen strict cfg s is_cast ty g = Some g' -> g' = g.
Proof.
  intros strict cfg s is_cast ty g g'. unfold g_fits_gen, gt_fits_check.
  destruct (gtyp_range cfg ty) as [[bits sg] |]; [| intro H; discriminate H].
  cbv zeta.
  repeat match goal with
         | |- context [if ?x then _ else _] => destruct x
         end;
    intro H; try discriminate H; inversion H; reflexivity.
Qed.

Lemma gt_fits_check_null : forall strict cfg s is_cast ty bits sg g g',
  gv_base (g_eval_gauge s g) = base_null ->
  gt_fits_check strict cfg s is_cast ty bits sg g = Some g' ->
  IvalSpec.is_included (gv_itv (g_eval_gauge s g)) (gt_range_itv bits sg) = true.
Proof.
  intros strict cfg s is_cast ty bits sg g g' Hn. unfold gt_fits_check. cbv zeta.
  rewrite Hn, Z.eqb_refl.
  destruct (IvalSpec.is_included (gv_itv (g_eval_gauge s g)) (gt_range_itv bits sg));
    [reflexivity | intro H; discriminate H].
Qed.

Lemma gt_fits_check_nonnull : forall strict cfg s is_cast ty bits sg g g',
  gv_base (g_eval_gauge s g) <> base_null ->
  gt_fits_check strict cfg s is_cast ty bits sg g = Some g' ->
  strict && is_cast && negb (gt_keeps_ptr cfg ty) = false.
Proof.
  intros strict cfg s is_cast ty bits sg g g' Hn. unfold gt_fits_check. cbv zeta.
  destruct (Z.eqb_spec (gv_base (g_eval_gauge s g)) base_null) as [E | E]; [contradiction |].
  destruct (strict && is_cast && negb (gt_keeps_ptr cfg ty));
    [intro H; discriminate H | reflexivity].
Qed.

Lemma gt_fits_skip_cast : forall strict cfg ty sg,
  gt_fits_skip strict cfg true ty sg = false.
Proof.
  intros. reflexivity.
Qed.

Lemma gt_fits_skip_strict_ptr : forall cfg is_cast sg,
  gt_fits_skip true cfg is_cast GTPtr sg = false.
Proof.
  intros cfg is_cast sg. unfold gt_fits_skip. cbn [gt_is_ptr_typ andb negb].
  apply andb_false_r.
Qed.

Lemma gt_fits_skip_alarm : forall strict cfg is_cast ty sg,
  gt_fits_skip strict cfg is_cast ty sg = true -> cfg_overflow_alarm cfg sg = true.
Proof.
  intros strict cfg is_cast ty sg. unfold gt_fits_skip.
  destruct (cfg_overflow_alarm cfg sg); [reflexivity |].
  rewrite andb_false_r. intro H. discriminate H.
Qed.

(** The checked branch on an integer gauge: the wrapped value is the ideal
    one. *)
Lemma gt_checked_null : forall cfg s lams strict is_cast ty bits sg g g' ci,
  1 <= bits -> wf_gstate s -> wf_gauge g ->
  gamma_loops (gs_loops s) lams -> gamma_gauge lams g ci ->
  fst ci = base_null ->
  gt_fits_check strict cfg s is_cast ty bits sg g = Some g' ->
  gamma_gauge lams g (base_null, IvalSpec.z_cast bits sg (snd ci)).
Proof.
  intros cfg s lams strict is_cast ty bits sg g g' ci Hb Hwfs Hwfg Hl Hg Hn Hf.
  pose proof (g_eval_gauge_sound s g lams ci Hwfs Hwfg Hl Hg) as Hev.
  pose proof (g_eval_gauge_wf s g Hwfs Hwfg) as Hevwf.
  assert (Hvn : gv_base (g_eval_gauge s g) = base_null).
  { destruct Hev as [Hbase _]. congruence. }
  pose proof (gt_fits_check_null _ _ _ _ _ _ _ _ _ Hvn Hf) as Hinc.
  rewrite (gt_z_cast_id bits sg (snd ci) Hb
             (gt_range_check_sound bits sg _ ci Hb Hevwf Hev Hinc)).
  rewrite (gt_null_eta ci Hn). exact Hg.
Qed.

Lemma gt_fits_arith_sound : forall cfg s lams ty g g' ci c,
  cfg_wf cfg -> gtyp_wf ty -> wf_gstate s -> wf_gauge g ->
  gamma_loops (gs_loops s) lams -> gamma_gauge lams g ci ->
  gt_arith_result cfg ty ci c ->
  g_fits_in_type cfg s false ty g = Some g' ->
  gamma_gauge lams g c.
Proof.
  intros cfg s lams ty g g' ci c Hcfg Hty Hwfs Hwfg Hl Hg Hres Hf.
  pose proof (g_eval_gauge_sound s g lams ci Hwfs Hwfg Hl Hg) as Hev.
  assert (Hbase : fst ci = gv_base (g_eval_gauge s g)) by (destruct Hev; assumption).
  unfold g_fits_in_type, g_fits_gen in Hf. unfold gt_arith_result, gt_is_null in Hres.
  destruct ty as [bits sg | |]; cbn [gtyp_range gtyp_wf] in *; [| | discriminate Hf].
  - destruct (gt_fits_skip true cfg false (GTInt bits sg) sg) eqn:Hskip.
    + apply gt_fits_skip_alarm in Hskip.
      destruct (Z.eqb_spec (fst ci) base_null) as [Hn | Hn].
      * destruct Hres as [Hr Hc]. subst c.
        rewrite (gt_z_cast_id bits sg (snd ci) Hty (Hr Hskip)).
        rewrite (gt_null_eta ci Hn). exact Hg.
      * subst c. exact Hg.
    + destruct (Z.eqb_spec (fst ci) base_null) as [Hn | Hn].
      * destruct Hres as [_ Hc]. subst c.
        eapply gt_checked_null; eassumption.
      * subst c. exact Hg.
  - rewrite gt_fits_skip_strict_ptr in Hf.
    destruct (Z.eqb_spec (fst ci) base_null) as [Hn | Hn].
    + subst c. eapply gt_checked_null; eassumption.
    + subst c. exact Hg.
Qed.

Lemma gt_fits_cast_sound : forall cfg s lams ty g g' ci c,
  cfg_wf cfg -> gtyp_wf ty -> wf_gstate s -> wf_gauge g ->
  gamma_loops (gs_loops s) lams -> gamma_gauge lams g ci ->
  gt_cast_result cfg ty ci c ->
  g_fits_in_type cfg s true ty g = Some g' ->
  gamma_gauge lams g c.
Proof.
  intros cfg s lams ty g g' ci c Hcfg Hty Hwfs Hwfg Hl Hg Hres Hf.
  pose proof (g_eval_gauge_sound s g lams ci Hwfs Hwfg Hl Hg) as Hev.
  assert (Hbase : fst ci = gv_base (g_eval_gauge s g)) by (destruct Hev; assumption).
  unfold g_fits_in_type, g_fits_gen in Hf. unfold gt_cast_result, gt_is_null in Hres.
  destruct ty as [bits sg | |]; cbn [gtyp_range gtyp_wf] in *; [| | discriminate Hf];
    rewrite gt_fits_skip_cast in Hf.
  - destruct (Z.eqb_spec (fst ci) base_null) as [Hn | Hn].
    + subst c. eapply gt_checked_null; eassumption.
    + assert (Hvn : gv_base (g_eval_gauge s g) <> base_null) by congruence.
      pose proof (gt_fits_check_nonnull _ _ _ _ _ _ _ _ _ Hvn Hf) as Hk.
      cbn [andb gt_keeps_ptr] in Hk. apply negb_false_iff in Hk.
      rewrite Hk in Hres. subst c. exact Hg.
  - destruct (Z.eqb_spec (fst ci) base_null) as [Hn | Hn].
    + subst c. eapply gt_checked_null; eassumption.
    + subst c. exact Hg.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. Soundness of the translation                                           *)
(** ------------------------------------------------------------------------- *)

Lemma gt_binop_gauge_wf : forall op g1 g2 g,
  wf_gauge g1 -> wf_gauge g2 -> g_binop_gauge op g1 g2 = Some g -> wf_gauge g.
Proof.
  intros op g1 g2 g Hw1 Hw2 Hb. destruct op as [| | | size | size]; cbn [g_binop_gauge] in Hb.
  - exact (gauge_add_wf g1 g2 g Hw1 Hw2 Hb).
  - exact (gauge_sub_wf g1 g2 g Hw1 Hw2 Hb).
  - exact (gauge_mul_wf g1 g2 g Hw1 Hw2 Hb).
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    exact (gauge_add_wf g1 m g Hw1 (gauge_mul_ct_wf size g2 m Hw2 Hm) Hb).
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    destruct (gauge_neg m) as [n |] eqn:Hn; cbn [gt_bind] in Hb; [| discriminate Hb].
    exact (gauge_add_wf g1 n g Hw1
             (gauge_neg_wf m n (gauge_mul_ct_wf size g2 m Hw2 Hm) Hn) Hb).
Qed.

Lemma gt_binop_gauge_sound : forall lams op g1 g2 g c1 c2 ci,
  wf_gauge g1 -> wf_gauge g2 ->
  gamma_gauge lams g1 c1 -> gamma_gauge lams g2 c2 ->
  g_binop_gauge op g1 g2 = Some g ->
  gt_binop_ideal op c1 c2 ci ->
  gamma_gauge lams g ci.
Proof.
  intros lams op g1 g2 g c1 c2 ci Hw1 Hw2 Hg1 Hg2 Hb Hid.
  pose proof (gt_gamma_gauge_base _ _ _ Hg1) as Hb1.
  pose proof (gt_gamma_gauge_base _ _ _ Hg2) as Hb2.
  destruct op as [| | | size | size]; cbn [g_binop_gauge gt_binop_ideal] in *.
  - rewrite Hid.
    + exact (gauge_add_sound lams g1 g2 g c1 c2 Hw1 Hw2 Hb Hg1 Hg2).
    + destruct (gt_gauge_add_some _ _ _ Hb) as [H | H]; [left | right]; congruence.
  - assert (Hn : fst c2 = base_null).
    { rewrite Hb2. eapply gt_gauge_sub_some. exact Hb. }
    rewrite (Hid Hn). rewrite <- (gt_gc_sub_null_r c1 c2 Hn).
    exact (gauge_sub_sound lams g1 g2 g c1 c2 Hw1 Hw2 Hb Hg1 Hg2).
  - destruct (gt_gauge_mul_some _ _ _ Hb) as [Hn1 Hn2].
    rewrite Hid by congruence.
    exact (gauge_mul_sound lams g1 g2 g c1 c2 Hw1 Hw2 Hb Hg1 Hg2).
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    assert (Hn : fst c2 = base_null).
    { rewrite Hb2. eapply gt_gauge_mul_ct_some. exact Hm. }
    rewrite (Hid Hn).
    pose proof (gauge_mul_ct_wf size g2 m Hw2 Hm) as Hwm.
    pose proof (gauge_mul_ct_sound lams size g2 m c2 Hw2 Hm Hg2) as Hgm.
    pose proof (gauge_add_sound lams g1 m g c1 (gc_scale size c2) Hw1 Hwm Hb Hg1 Hgm) as Hr.
    rewrite (gt_gc_add_null_r c1 (gc_scale size c2) Hn) in Hr.
    exact Hr.
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    destruct (gauge_neg m) as [n |] eqn:Hneg; cbn [gt_bind] in Hb; [| discriminate Hb].
    assert (Hn : fst c2 = base_null).
    { rewrite Hb2. eapply gt_gauge_mul_ct_some. exact Hm. }
    rewrite (Hid Hn).
    pose proof (gauge_mul_ct_wf size g2 m Hw2 Hm) as Hwm.
    pose proof (gauge_mul_ct_sound lams size g2 m c2 Hw2 Hm Hg2) as Hgm.
    pose proof (gauge_neg_wf m n Hwm Hneg) as Hwn.
    pose proof (gauge_neg_sound lams m n (gc_scale size c2) Hwm Hneg Hgm) as Hgn.
    pose proof (gauge_add_sound lams g1 n g c1 (gc_neg (gc_scale size c2))
                  Hw1 Hwn Hb Hg1 Hgn) as Hr.
    rewrite (gt_gc_sub_null_r c1 (gc_scale size c2) Hn) in Hr.
    exact Hr.
Qed.

Lemma gt_fallback_wf : forall o p g,
  gt_oracle_wf o -> gt_fallback o p = Some g ->
  (forall g0, p = Some g0 -> wf_gauge g0) -> wf_gauge g.
Proof.
  intros o p g Hwo Hf Hp. destruct p as [g0 |]; cbn [gt_fallback] in Hf.
  - inversion Hf; subst. apply Hp. reflexivity.
  - destruct o as [v |]; cbn [option_map gt_oracle_wf] in *; [| discriminate Hf].
    inversion Hf; subst. apply gauge_ct_wf. exact Hwo.
Qed.

Lemma gt_fallback_sound : forall lams o p g c,
  gt_oracle_ok o c -> gt_fallback o p = Some g ->
  (forall g0, p = Some g0 -> gamma_gauge lams g0 c) -> gamma_gauge lams g c.
Proof.
  intros lams o p g c Hok Hf Hp. destruct p as [g0 |]; cbn [gt_fallback] in Hf.
  - inversion Hf; subst. apply Hp. reflexivity.
  - destruct o as [v |]; cbn [option_map gt_oracle_ok] in *; [| discriminate Hf].
    inversion Hf; subst. apply gauge_ct_sound. exact Hok.
Qed.

Theorem g_translate_exp_wf : forall cfg s e g,
  wf_gstate s -> gexp_wf e -> g_translate_exp cfg s e = Some g -> wf_gauge g.
Proof.
  intros cfg s e.
  induction e as [ty o | ty o b | ty o e1 IH1 | ty o e1 IH1 | ty o op e1 IH1 e2 IH2];
    intros g Hwfs Hwfe Htr;
    destruct Hwfe as [Hwo [Hwty Hsub]];
    unfold g_translate_exp in *; cbn [g_translate_gen gexp_oracle] in Htr;
    refine (gt_fallback_wf _ _ _ Hwo Htr _); intros g0 Hp.
  - discriminate Hp.
  - eapply g_extract_gauge_wf; eassumption.
  - destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0. apply IH1; [exact Hwfs | exact Hsub | reflexivity].
  - destruct Hsub as [_ Hsub].
    destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (gauge_neg g1) as [n |] eqn:Hn; cbn [gt_bind] in Hp; [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0.
    eapply gauge_neg_wf; [| exact Hn]. apply IH1; [exact Hwfs | exact Hsub | reflexivity].
  - destruct Hsub as [Hsub1 Hsub2].
    destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_translate_gen true cfg s e2) as [g2 |] eqn:H2; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_binop_gauge op g1 g2) as [gb |] eqn:Hb; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0.
    eapply gt_binop_gauge_wf; [| | exact Hb].
    + apply IH1; [exact Hwfs | exact Hsub1 | reflexivity].
    + apply IH2; [exact Hwfs | exact Hsub2 | reflexivity].
Qed.

(** Soundness of [translate_exp]: the gauge contains every value the
    expression can take in a concrete state of the abstract state. *)
Theorem g_translate_exp_sound : forall cfg s cs e g c,
  cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
  gamma_gstate s cs ->
  gexp_sem cfg (gc_env cs) e c ->
  g_translate_exp cfg s e = Some g ->
  gamma_gauge (gc_lams cs) g c.
Proof.
  intros cfg s cs e.
  induction e as [ty o | ty o b | ty o e1 IH1 | ty o e1 IH1 | ty o op e1 IH1 e2 IH2];
    intros g c Hcfg Hwfs Hwfe Hgam Hsem Htr;
    pose proof (proj1 Hgam) as Hl;
    destruct Hwfe as [Hwo [Hwty Hsub]]; destruct Hsem as [Hok Hnode];
    unfold g_translate_exp in *; cbn [g_translate_gen gexp_oracle] in Htr;
    refine (gt_fallback_sound _ _ _ _ _ Hok Htr _); intros g0 Hp.
  - discriminate Hp.
  - subst c. eapply g_extract_gauge_sound; eassumption.
  - destruct Hnode as [c1 [Hs1 Hres]].
    destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    pose proof (gt_fits_eq _ _ _ _ _ _ _ Hp) as Heq. subst g0.
    exact (gt_fits_cast_sound cfg s (gc_lams cs) ty g1 g1 c1 c Hcfg Hwty Hwfs
             (g_translate_exp_wf cfg s e1 g1 Hwfs Hsub H1) Hl
             (IH1 g1 c1 Hcfg Hwfs Hsub Hgam Hs1 eq_refl) Hres Hp).
  - destruct Hsub as [Hty Hsub]. destruct Hnode as [c1 [ci [Hs1 [Hid Hres]]]].
    destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (gauge_neg g1) as [n |] eqn:Hn; cbn [gt_bind] in Hp; [| discriminate Hp].
    pose proof (gt_fits_eq _ _ _ _ _ _ _ Hp) as Heq. subst g0.
    rewrite Hty in Hp.
    pose proof (g_translate_exp_wf cfg s e1 g1 Hwfs Hsub H1) as Hw1.
    pose proof (IH1 g1 c1 Hcfg Hwfs Hsub Hgam Hs1 eq_refl) as Hg1.
    assert (Hn1 : fst c1 = base_null).
    { rewrite (gt_gamma_gauge_base _ _ _ Hg1). eapply gt_gauge_neg_some. exact Hn. }
    assert (Hgn : gamma_gauge (gc_lams cs) n ci).
    { rewrite (Hid Hn1). rewrite <- (gt_gc_neg_null c1 Hn1).
      exact (gauge_neg_sound (gc_lams cs) g1 n c1 Hw1 Hn Hg1). }
    exact (gt_fits_arith_sound cfg s (gc_lams cs) ty n n ci c Hcfg Hwty Hwfs
             (gauge_neg_wf g1 n Hw1 Hn) Hl Hgn Hres Hp).
  - destruct Hsub as [Hsub1 Hsub2].
    destruct Hnode as [c1 [c2 [ci [Hs1 [Hs2 [Hid Hres]]]]]].
    destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_translate_gen true cfg s e2) as [g2 |] eqn:H2; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_binop_gauge op g1 g2) as [gb |] eqn:Hb; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    pose proof (gt_fits_eq _ _ _ _ _ _ _ Hp) as Heq. subst g0.
    pose proof (g_translate_exp_wf cfg s e1 g1 Hwfs Hsub1 H1) as Hw1.
    pose proof (g_translate_exp_wf cfg s e2 g2 Hwfs Hsub2 H2) as Hw2.
    pose proof (IH1 g1 c1 Hcfg Hwfs Hsub1 Hgam Hs1 eq_refl) as Hg1.
    pose proof (IH2 g2 c2 Hcfg Hwfs Hsub2 Hgam Hs2 eq_refl) as Hg2.
    exact (gt_fits_arith_sound cfg s (gc_lams cs) ty gb gb ci c Hcfg Hwty Hwfs
             (gt_binop_gauge_wf op g1 g2 gb Hw1 Hw2 Hb) Hl
             (gt_binop_gauge_sound (gc_lams cs) op g1 g2 gb c1 c2 ci
                Hw1 Hw2 Hg1 Hg2 Hb Hid)
             Hres Hp).
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. Assignment ([G.assign], [D.assign], [D.kill])                          *)
(** ------------------------------------------------------------------------- *)

(** The destination of an assignment, as the location computed by the other
    domains describes it:
    - [GDVar b]: [loc_to_base] succeeds, the whole tracked scalar [b] is
      written;
    - [GDBases bs]: an imprecise location, [bs] being the tracked bases it may
      overlap ([fold_topset_ok kill_base]);
    - [GDTop]: a location with unknown bases ([Error_Top], [G.top]). *)
Inductive gdest : Type :=
| GDVar (b : base_id)
| GDBases (bs : list base_id)
| GDTop.

Definition g_kill_list_hc (h : gauges_hc_hooks) (bs : list base_id) (s : gstate) : gstate :=
  fold_left (fun acc b => g_kill_base_hc h b acc) bs s.

Definition g_kill_list (bs : list base_id) (s : gstate) : gstate :=
  g_kill_list_hc gauges_hc_hooks_default bs s.

(** [G.assign].  Upstream's [store_gauge] asserts that a coefficient facing a
    [PreciseIteration] loop is zero; the frozen [g_store_gauge] fails instead,
    and the base is then killed. *)
Definition g_assign_gen_hc (h : gauges_hc_hooks) (strict : bool) (cfg : gconfig)
    (s : gstate) (d : gdest) (e : gexp) : gstate :=
  match d with
  | GDVar b =>
      match g_translate_gen strict cfg s e with
      | Some g =>
          match g_store_gauge_hc h b g s with
          | Some s' => s'
          | None => g_kill_base_hc h b s
          end
      | None => g_kill_base_hc h b s
      end
  | GDBases bs => g_kill_list_hc h bs s
  | GDTop => g_top s
  end.

Definition g_assign_gen (strict : bool) (cfg : gconfig) (s : gstate) (d : gdest) (e : gexp)
  : gstate :=
  g_assign_gen_hc gauges_hc_hooks_default strict cfg s d e.

Definition g_assign : gconfig -> gstate -> gdest -> gexp -> gstate := g_assign_gen true.
Definition g_assign_hc (h : gauges_hc_hooks) : gconfig -> gstate -> gdest -> gexp -> gstate :=
  g_assign_gen_hc h true.
Definition g_assign_upstream : gconfig -> gstate -> gdest -> gexp -> gstate :=
  g_assign_gen false.

(** The environments an assignment can produce. *)
Definition gdest_post (cfg : gconfig) (d : gdest) (e : gexp)
    (env env' : base_id -> gconc) : Prop :=
  match d with
  | GDVar b => exists c, gexp_sem cfg env e c /\ forall x, env' x = env_set env b c x
  | GDBases bs => forall x, ~ In x bs -> env' x = env x
  | GDTop => True
  end.

Theorem g_kill_list_wf : forall bs s, wf_gstate s -> wf_gstate (g_kill_list bs s).
Proof.
  unfold g_kill_list, g_kill_list_hc. induction bs as [| a q IH]; intros s Hwf; cbn [fold_left].
  - exact Hwf.
  - apply IH. apply g_kill_base_wf. exact Hwf.
Qed.

Theorem g_kill_list_sound : forall bs s cs env',
  wf_gstate s ->
  gamma_gstate s cs ->
  (forall x, ~ In x bs -> env' x = gc_env cs x) ->
  gamma_gstate (g_kill_list bs s) (mk_gcs env' (gc_lams cs)).
Proof.
  unfold g_kill_list, g_kill_list_hc.
  induction bs as [| a q IH]; intros s cs env' Hwf Hg Henv; cbn [fold_left].
  - destruct cs as [env lams]. cbn [gc_env gc_lams] in *.
    apply (gt_gamma_gstate_env_ext s env env' lams); [| exact Hg].
    intros b v _. apply Henv. intros [].
  - pose proof (g_kill_base_sound a s cs (env' a) Hwf Hg) as Hk.
    apply (IH (g_kill_base a s) (mk_gcs (env_set (gc_env cs) a (env' a)) (gc_lams cs)) env'
             (g_kill_base_wf a s Hwf) Hk).
    intros x Hx. cbn [gc_env]. unfold env_set.
    destruct (Z.eqb_spec x a) as [E | E]; [subst x; reflexivity |].
    apply Henv. intros [H | H]; [congruence | contradiction].
Qed.

Theorem g_assign_wf : forall cfg s d e,
  wf_gstate s -> gexp_wf e -> wf_gstate (g_assign cfg s d e).
Proof.
  intros cfg s d e Hwfs Hwfe. unfold g_assign, g_assign_gen, g_assign_gen_hc. destruct d as [b | bs |].
  - destruct (g_translate_gen true cfg s e) as [g |] eqn:Ht.
    + destruct (g_store_gauge_hc gauges_hc_hooks_default b g s) as [s' |] eqn:Hs.
      * eapply g_store_gauge_wf; [exact Hwfs | | exact Hs].
        exact (g_translate_exp_wf cfg s e g Hwfs Hwfe Ht).
      * apply g_kill_base_wf. exact Hwfs.
    + apply g_kill_base_wf. exact Hwfs.
  - apply g_kill_list_wf. exact Hwfs.
  - apply g_top_wf. exact Hwfs.
Qed.

Theorem g_assign_var_sound : forall cfg s cs b e c,
  cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
  gamma_gstate s cs ->
  gexp_sem cfg (gc_env cs) e c ->
  gamma_gstate (g_assign cfg s (GDVar b) e)
    (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).
Proof.
  intros cfg s cs b e c Hcfg Hwfs Hwfe Hg Hsem. unfold g_assign, g_assign_gen, g_assign_gen_hc.
  destruct (g_translate_gen true cfg s e) as [g |] eqn:Ht.
  - destruct (g_store_gauge_hc gauges_hc_hooks_default b g s) as [s' |] eqn:Hs.
    + eapply g_store_gauge_sound; [exact Hwfs | | exact Hs | exact Hg |].
      * exact (g_translate_exp_wf cfg s e g Hwfs Hwfe Ht).
      * exact (g_translate_exp_sound cfg s cs e g c Hcfg Hwfs Hwfe Hg Hsem Ht).
    + apply g_kill_base_sound; assumption.
  - apply g_kill_base_sound; assumption.
Qed.

(** Soundness of the assignment for the three kinds of destination. *)
Theorem g_assign_sound : forall cfg s cs d e env',
  cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
  gamma_gstate s cs ->
  gdest_post cfg d e (gc_env cs) env' ->
  gamma_gstate (g_assign cfg s d e) (mk_gcs env' (gc_lams cs)).
Proof.
  intros cfg s cs d e env' Hcfg Hwfs Hwfe Hg Hpost. destruct d as [b | bs |].
  - destruct Hpost as [c [Hsem Henv]].
    apply (gt_gamma_gstate_env_ext _ (env_set (gc_env cs) b c)).
    + intros x v _. apply Henv.
    + apply g_assign_var_sound; assumption.
  - unfold g_assign, g_assign_gen, g_assign_gen_hc. apply g_kill_list_sound; assumption.
  - unfold g_assign, g_assign_gen, g_assign_gen_hc. apply g_top_sound. exact Hg.
Qed.

(** Self-updates [x := x + k] and [x := x - k]: the constant is a leaf whose
    oracle is the singleton [k]. *)
Definition gexp_incr (ty : gtyp) (b : base_id) (k : Z) : gexp :=
  GEBin ty None GPlusA (GEVar ty None b) (GELeaf ty (Some (gv_of_int k))).

Definition gexp_decr (ty : gtyp) (b : base_id) (k : Z) : gexp :=
  GEBin ty None GMinusA (GEVar ty None b) (GELeaf ty (Some (gv_of_int k))).

Lemma gt_gv_of_int_gamma : forall k, gamma_gv (gv_of_int k) (base_null, k).
Proof.
  intros k. split; [reflexivity |].
  exact (proj2 (IvalSpec.inject_singleton_sound k k) eq_refl).
Qed.

Lemma gt_gv_of_int_wf : forall k, wf_gv (gv_of_int k).
Proof.
  intros k. exact (IvalSpec.inject_singleton_wf k).
Qed.

Lemma gexp_incr_wf : forall ty b k, gtyp_wf ty -> gexp_wf (gexp_incr ty b k).
Proof.
  intros ty b k Hty. unfold gexp_incr.
  cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
  repeat match goal with |- _ /\ _ => split end;
    try exact I; try exact Hty; apply gt_gv_of_int_wf.
Qed.

Lemma gexp_decr_wf : forall ty b k, gtyp_wf ty -> gexp_wf (gexp_decr ty b k).
Proof.
  intros ty b k Hty. unfold gexp_decr.
  cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
  repeat match goal with |- _ /\ _ => split end;
    try exact I; try exact Hty; apply gt_gv_of_int_wf.
Qed.

Lemma gexp_incr_sem : forall cfg env bits sg b k z,
  1 <= bits -> env b = (base_null, z) -> gt_in_range bits sg (z + k) ->
  gexp_sem cfg env (gexp_incr (GTInt bits sg) b k) (base_null, z + k).
Proof.
  intros cfg env bits sg b k z Hb Henv Hr. unfold gexp_incr.
  cbn [gexp_sem gexp_oracle gt_oracle_ok].
  split; [exact I |].
  exists (base_null, z), (base_null, k), (base_null, z + k).
  split; [split; [exact I | symmetry; exact Henv] |].
  split; [split; [apply gt_gv_of_int_gamma | exact I] |].
  split.
  - intros _. unfold gc_add. cbn [fst snd]. rewrite Z.eqb_refl. reflexivity.
  - unfold gt_arith_result, gt_is_null. cbn [fst snd]. rewrite Z.eqb_refl.
    split; [intros _; exact Hr |].
    rewrite (gt_z_cast_id bits sg (z + k) Hb Hr). reflexivity.
Qed.

Lemma gexp_decr_sem : forall cfg env bits sg b k z,
  1 <= bits -> env b = (base_null, z) -> gt_in_range bits sg (z - k) ->
  gexp_sem cfg env (gexp_decr (GTInt bits sg) b k) (base_null, z - k).
Proof.
  intros cfg env bits sg b k z Hb Henv Hr. unfold gexp_decr.
  cbn [gexp_sem gexp_oracle gt_oracle_ok].
  split; [exact I |].
  exists (base_null, z), (base_null, k), (base_null, z - k).
  split; [split; [exact I | symmetry; exact Henv] |].
  split; [split; [apply gt_gv_of_int_gamma | exact I] |].
  split.
  - intros _. reflexivity.
  - unfold gt_arith_result, gt_is_null. cbn [fst snd]. rewrite Z.eqb_refl.
    split; [intros _; exact Hr |].
    rewrite (gt_z_cast_id bits sg (z - k) Hb Hr). reflexivity.
Qed.

(** [x := x + k] on an integer variable whose new value is in range: the
    resulting state contains the incremented environment. *)
Theorem g_assign_incr_sound : forall cfg s cs bits sg b k z,
  cfg_wf cfg -> 1 <= bits -> wf_gstate s ->
  gamma_gstate s cs ->
  gc_env cs b = (base_null, z) -> gt_in_range bits sg (z + k) ->
  gamma_gstate (g_assign cfg s (GDVar b) (gexp_incr (GTInt bits sg) b k))
    (mk_gcs (env_set (gc_env cs) b (base_null, z + k)) (gc_lams cs)).
Proof.
  intros cfg s cs bits sg b k z Hcfg Hb Hwfs Hg Henv Hr.
  apply g_assign_var_sound; try assumption.
  - apply gexp_incr_wf. exact Hb.
  - apply gexp_incr_sem; assumption.
Qed.

Theorem g_assign_decr_sound : forall cfg s cs bits sg b k z,
  cfg_wf cfg -> 1 <= bits -> wf_gstate s ->
  gamma_gstate s cs ->
  gc_env cs b = (base_null, z) -> gt_in_range bits sg (z - k) ->
  gamma_gstate (g_assign cfg s (GDVar b) (gexp_decr (GTInt bits sg) b k))
    (mk_gcs (env_set (gc_env cs) b (base_null, z - k)) (gc_lams cs)).
Proof.
  intros cfg s cs bits sg b k z Hcfg Hb Hwfs Hg Henv Hr.
  apply g_assign_var_sound; try assumption.
  - apply gexp_decr_wf. exact Hb.
  - apply gexp_decr_sem; assumption.
Qed.

(** Concrete instances: one loop with a counter in [0 .. 10], the variable
    [1] equal to [0 + 1 * lambda]. *)
Definition gt_ex_state : gstate :=
  mk_gs (Leaf 1 (gv_of_int 0))
        [(7, MultipleIterations (mk_gb (Some 0) (Some 10)) (Leaf 1 (mk_gb (Some 1) (Some 1))))].

Example g_assign_incr_example :
  g_extract_gauge
    (g_assign gconfig_default gt_ex_state (GDVar 1) (gexp_incr (GTInt 32 true) 1 3)) 1
  = Some (mk_gauge (mk_gv base_null (IvalSpec.mk_itv (Some 3) (Some 3) 0 1))
            [mk_gb (Some 1) (Some 1)]).
Proof. vm_compute. reflexivity. Qed.

Example g_assign_decr_example :
  g_extract_gauge
    (g_assign gconfig_default gt_ex_state (GDVar 1) (gexp_decr (GTInt 32 true) 1 2)) 1
  = Some (mk_gauge (mk_gv base_null (IvalSpec.mk_itv (Some (-2)) (Some (-2)) 0 1))
            [mk_gb (Some 1) (Some 1)]).
Proof. vm_compute. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** 8. Evaluation of a tracked variable ([D.extract_lval])                    *)
(** ------------------------------------------------------------------------- *)

(** [None] is [Cvalue.V.top]. *)
Definition g_eval_var (s : gstate) (b : base_id) : option gval :=
  option_map (g_eval_gauge s) (g_extract_gauge s b).

Theorem g_eval_var_wf : forall s b v,
  wf_gstate s -> g_eval_var s b = Some v -> wf_gv v.
Proof.
  intros s b v Hwfs. unfold g_eval_var.
  destruct (g_extract_gauge s b) as [g |] eqn:Hg; cbn [option_map]; intro H;
    [| discriminate H].
  inversion H; subst. apply g_eval_gauge_wf; [exact Hwfs |].
  eapply g_extract_gauge_wf; eassumption.
Qed.

Theorem g_eval_var_sound : forall s cs b v,
  wf_gstate s -> gamma_gstate s cs ->
  g_eval_var s b = Some v -> gamma_gv v (gc_env cs b).
Proof.
  intros s cs b v Hwfs Hgam. unfold g_eval_var.
  destruct (g_extract_gauge s b) as [g |] eqn:Hg; cbn [option_map]; intro H;
    [| discriminate H].
  inversion H; subst.
  apply (g_eval_gauge_sound s g (gc_lams cs)).
  - exact Hwfs.
  - eapply g_extract_gauge_wf; eassumption.
  - exact (proj1 Hgam).
  - eapply g_extract_gauge_sound; eassumption.
Qed.

Example g_eval_var_example :
  g_eval_var
    (g_assign gconfig_default gt_ex_state (GDVar 1) (gexp_incr (GTInt 32 true) 1 3)) 1
  = Some (mk_gv base_null (IvalSpec.mk_itv (Some 3) (Some 13) 0 1)).
Proof. vm_compute. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** 9. Backward reduction of a loop counter ([G.backward_loop])               *)
(** ------------------------------------------------------------------------- *)

Inductive gbackward : Type :=
| GBNone
| GBBottom
| GBReduced (s : gstate).

Definition gt_nz_coeff (b : base_id) (ii : iter_info) : option (gbounds * gbounds) :=
  match ii with
  | PreciseIteration _ => None
  | MultipleIterations nb coeffs =>
      match am_find b coeffs with
      | Some c => if gb_equal c gb_zero then None else Some (c, nb)
      | None => None
      end
  end.

(** [gather]: the loops whose coefficient for [b] is not zero. *)
Fixpoint g_gather (b : base_id) (l : list (loop_id * iter_info))
  : list (loop_id * gbounds * gbounds) :=
  match l with
  | [] => []
  | (sid, ii) :: q =>
      match gt_nz_coeff b ii with
      | Some (c, nb) => (sid, c, nb) :: g_gather b q
      | None => g_gather b q
      end
  end.

(** [replace]: set the counter bounds of the first [MultipleIterations] loop
    whose identifier is [sid].  Upstream's [assert false] on the empty list is
    the empty list here; it is not reached when [sid] comes from
    [g_gather]. *)
Fixpoint g_replace_nb (sid : loop_id) (nb : gbounds) (l : list (loop_id * iter_info))
  : list (loop_id * iter_info) :=
  match l with
  | [] => []
  | (sid', ii) :: q =>
      match ii with
      | PreciseIteration _ => (sid', ii) :: g_replace_nb sid nb q
      | MultipleIterations _ coeffs =>
          if Z.eqb sid sid' then (sid, MultipleIterations nb coeffs) :: q
          else (sid', ii) :: g_replace_nb sid nb q
      end
  end.

Definition gt_single {A : Type} (l : list A) : option A :=
  match l with
  | [x] => Some x
  | _ => None
  end.

(** [backward_loop state b v].  [Cvalue.V.sub_pointwise v ctb] is the interval
    difference when the bases agree.  When they differ upstream gets
    [Ival.bottom] and [Bounds.from_ival] raises [Error_Bottom]; the model
    answers "no reduction" (the case has no concrete state). *)
Definition g_backward_loop (s : gstate) (b : base_id) (v : gval) : gbackward :=
  match am_find b (gs_mv s) with
  | None => GBNone
  | Some ctb =>
      if Z.eqb (gv_base v) (gv_base ctb) then
        let d := IvalArith.sub (gv_itv v) (gv_itv ctb) in
        match gt_single (g_gather b (gs_loops s)) with
        | Some (sid, c, nb) =>
            match gb_narrow (gb_backward_nb c (gb_from_itv d)) nb with
            | None => GBBottom
            | Some n =>
                if gb_equal nb n then GBNone
                else GBReduced (mk_gs (gs_mv s) (g_replace_nb sid n (gs_loops s)))
            end
        | None => GBNone
        end
      else GBNone
  end.

Lemma gt_single_some : forall (A : Type) (l : list A) x, gt_single l = Some x -> l = [x].
Proof.
  intros A l x. destruct l as [| a [| a' q]]; cbn [gt_single]; intro H;
    try discriminate H. inversion H. reflexivity.
Qed.

Lemma gt_nz_none : forall b ii, gt_nz_coeff b ii = None -> coeff_of b ii = gb_zero.
Proof.
  intros b ii. destruct ii as [n | nb coeffs]; cbn [gt_nz_coeff coeff_of];
    [reflexivity |].
  destruct (am_find b coeffs) as [c |]; [| reflexivity].
  destruct (gb_equal c gb_zero) eqn:E; [| intro H; discriminate H].
  intros _. apply gb_equal_eq. exact E.
Qed.

Lemma gt_nz_some : forall b ii c nb,
  gt_nz_coeff b ii = Some (c, nb) ->
  exists coeffs, ii = MultipleIterations nb coeffs /\ coeff_of b ii = c.
Proof.
  intros b ii c nb. destruct ii as [n | nb0 coeffs]; cbn [gt_nz_coeff coeff_of];
    [intro H; discriminate H |].
  destruct (am_find b coeffs) as [c0 |]; [| intro H; discriminate H].
  destruct (gb_equal c0 gb_zero); [intro H; discriminate H |].
  intro H. inversion H; subst. exists coeffs. split; reflexivity.
Qed.

Lemma gt_gather_nil_coeffs : forall b l,
  g_gather b l = [] -> forall c, In c (coeffs_of b l) -> c = gb_zero.
Proof.
  intros b l. unfold coeffs_of. induction l as [| [sid ii] q IH]; intros Hg c Hc.
  - destruct Hc.
  - cbn [g_gather] in Hg. cbn [map snd In] in Hc.
    destruct (gt_nz_coeff b ii) as [[c0 nb0] |] eqn:E; [discriminate Hg |].
    destruct Hc as [Hc | Hc].
    + subst c. apply gt_nz_none. exact E.
    + apply IH; assumption.
Qed.

Lemma gt_gather_in : forall b sid c nb l,
  In (sid, c, nb) (g_gather b l) -> In sid (map fst l).
Proof.
  intros b sid c nb l. induction l as [| [s0 ii] q IH]; intro H.
  - destruct H.
  - cbn [g_gather] in H. cbn [map fst In].
    destruct (gt_nz_coeff b ii) as [[c0 nb0] |].
    + destruct H as [H | H]; [left; congruence | right; apply IH; exact H].
    + right. apply IH. exact H.
Qed.

Lemma gt_gather_wf : forall b sid c nb l,
  Forall (fun sl => wf_iter_info (snd sl)) l ->
  In (sid, c, nb) (g_gather b l) -> wf_nb nb.
Proof.
  intros b sid c nb l Hl. induction Hl as [| [s0 ii] q Hx Hq IH]; intro H.
  - destruct H.
  - cbn [g_gather] in H.
    destruct (gt_nz_coeff b ii) as [[c0 nb0] |] eqn:E.
    + destruct H as [H | H]; [| apply IH; exact H].
      inversion H; subst.
      destruct (gt_nz_some _ _ _ _ E) as [coeffs [Hii _]]. subst ii.
      exact (proj1 Hx).
    + apply IH. exact H.
Qed.

Lemma gt_replace_coeffs : forall b sid n l,
  coeffs_of b (g_replace_nb sid n l) = coeffs_of b l.
Proof.
  intros b sid n l. unfold coeffs_of. induction l as [| [s0 ii] q IH]; [reflexivity |].
  cbn [g_replace_nb]. destruct ii as [k | nb coeffs].
  - cbn [map snd coeff_of]. f_equal. exact IH.
  - destruct (Z.eqb sid s0).
    + reflexivity.
    + cbn [map snd coeff_of]. f_equal. exact IH.
Qed.

Lemma gt_replace_wf : forall sid n l,
  Forall (fun sl => wf_iter_info (snd sl)) l -> wf_nb n ->
  Forall (fun sl => wf_iter_info (snd sl)) (g_replace_nb sid n l).
Proof.
  intros sid n l Hl Hn. induction Hl as [| [s0 ii] q Hx Hq IH]; [constructor |].
  cbn [g_replace_nb]. destruct ii as [k | nb coeffs].
  - constructor; [exact Hx | exact IH].
  - destruct (Z.eqb sid s0).
    + constructor; [| exact Hq]. split; [exact Hn | exact (proj2 Hx)].
    + constructor; [exact Hx | exact IH].
Qed.

Lemma gt_backward_core : forall b sid c nb l lams ds,
  NoDup (map fst l) -> gamma_loops l lams ->
  disp_ok (coeffs_of b l) lams ds ->
  g_gather b l = [(sid, c, nb)] ->
  exists lam,
    0 <= lam /\ gamma_gb nb lam /\ in_scaled lam c (sum_list ds) /\
    forall n, gamma_gb n lam -> gamma_loops (g_replace_nb sid n l) lams.
Proof.
  intros b sid c nb. unfold gamma_loops, coeffs_of.
  induction l as [| [s0 ii] q IH]; intros lams ds Hnd Hl Hd Hg.
  - discriminate Hg.
  - inversion Hl as [| x lam l' lq Hlam Hlq]; subst.
    destruct ds as [| d dq]; cbn [map snd disp_ok hd tl] in Hd; [contradiction |].
    destruct Hd as [Hd1 Hd2].
    cbn [map fst] in Hnd. inversion Hnd as [| x l' Hnotin Hnd']; subst.
    cbn [g_gather] in Hg.
    destruct (gt_nz_coeff b ii) as [[c0 nb0] |] eqn:E.
    + assert (Hq : g_gather b q = []) by congruence.
      assert (Hs0 : s0 = sid) by congruence.
      assert (Hc0 : c0 = c) by congruence.
      assert (Hnb0 : nb0 = nb) by congruence.
      subst s0 c0 nb0.
      destruct (gt_nz_some _ _ _ _ E) as [coeffs [Hii Hco]]. subst ii.
      destruct Hlam as [Hpos Hnb].
      assert (Hz : sum_list dq = 0).
      { apply (gt_disp_all_zero lq (coeffs_of b q) dq);
          [apply gt_gather_nil_coeffs; exact Hq | exact Hd2]. }
      exists lam. split; [exact Hpos |]. split; [exact Hnb |]. split.
      * unfold sum_list in *. cbn [fold_right]. rewrite Hz, Z.add_0_r.
        rewrite Hco in Hd1. exact Hd1.
      * intros n Hn. cbn [g_replace_nb]. rewrite Z.eqb_refl.
        constructor; [split; [exact Hpos | exact Hn] | exact Hlq].
    + destruct (IH lq dq Hnd' Hlq Hd2 Hg) as [lam' [Hp [Hnb [Hsc Hrep]]]].
      assert (Hd0 : d = 0).
      { apply (gt_in_scaled_zero_inv lam). rewrite (gt_nz_none _ _ E) in Hd1. exact Hd1. }
      exists lam'. split; [exact Hp |]. split; [exact Hnb |]. split.
      * unfold sum_list in *. cbn [fold_right]. subst d. rewrite Z.add_0_l. exact Hsc.
      * intros n Hn. cbn [g_replace_nb]. destruct ii as [k | nb1 coeffs1].
        -- constructor; [exact Hlam | apply Hrep; exact Hn].
        -- destruct (Z.eqb_spec sid s0) as [He | He].
           ++ exfalso. apply Hnotin. subst s0.
              apply (gt_gather_in b sid c nb q). rewrite Hg. left. reflexivity.
           ++ constructor; [exact Hlam | apply Hrep; exact Hn].
Qed.

(** Soundness of [backward_loop].  The loop identifiers of the stack must be
    pairwise distinct: [replace] finds the loop by identifier.  The outcome is
    never bottom on an inhabited state, and a reduced state still contains
    the concrete state. *)
Theorem g_backward_loop_sound : forall s cs b v,
  wf_gstate s -> wf_gv v -> NoDup (map fst (gs_loops s)) ->
  gamma_gstate s cs -> gamma_gv v (gc_env cs b) ->
  g_backward_loop s b v <> GBBottom /\
  (forall s', g_backward_loop s b v = GBReduced s' ->
              wf_gstate s' /\ gamma_gstate s' cs).
Proof.
  intros s cs b v [Hwmv Hwl] Hwv Hnd [Hl Hvals] Hv. unfold g_backward_loop.
  destruct (am_find b (gs_mv s)) as [ctb |] eqn:Hf;
    [| split; [discriminate | intros s' H; discriminate H]].
  destruct (Z.eqb (gv_base v) (gv_base ctb));
    [| split; [discriminate | intros s' H; discriminate H]].
  cbv zeta.
  destruct (gt_single (g_gather b (gs_loops s))) as [[[sid c] nb] |] eqn:Hsg;
    [| split; [discriminate | intros s' H; discriminate H]].
  apply gt_single_some in Hsg.
  destruct (Hvals b ctb Hf) as [c0 [ds [Hc0 [Hd Hsum]]]].
  cbn [g_ct g_coeffs fst snd] in Hc0, Hd.
  destruct (gt_backward_core b sid c nb _ _ _ Hnd Hl Hd Hsg)
    as [lam [Hpos [Hnb [Hsc Hrep]]]].
  assert (Hdd : IvalSpec.gamma (IvalArith.sub (gv_itv v) (gv_itv ctb)) (sum_list ds)).
  { replace (sum_list ds) with (snd (gc_env cs b) - c0) by lia.
    apply IvalArith.sub_sound;
      [exact Hwv | exact (am_wf_val _ _ _ _ _ Hwmv Hf) | exact (proj2 Hv) | exact (proj2 Hc0)]. }
  pose proof (gb_backward_nb_sound c _ lam (sum_list ds) Hpos Hsc
                (gb_from_itv_sound _ _ Hdd)) as Hbk.
  destruct (gb_narrow_sound _ _ lam Hbk Hnb) as [n [Hnar Hn]]. rewrite Hnar.
  destruct (gb_equal nb n).
  - split; [discriminate | intros s' H; discriminate H].
  - split; [discriminate |]. intros s' H. inversion H; subst s'; clear H. split.
    + split; cbn [gs_mv gs_loops]; [exact Hwmv |].
      apply gt_replace_wf; [exact Hwl |].
      eapply gb_narrow_wf_nb_r; [| exact Hnar].
      eapply gt_gather_wf; [exact Hwl | rewrite Hsg; left; reflexivity].
    + split; cbn [gs_mv gs_loops]; [apply Hrep; exact Hn |].
      intros b' v' Hf'. rewrite gt_replace_coeffs. apply Hvals. exact Hf'.
Qed.

(** [D.assume_exp] on an lvalue that [loc_to_base] maps to [b], with the
    reduced value [v].  [None] is bottom.  The cases where upstream leaves the
    state unchanged without calling [backward_loop] (reduction flag unset,
    expression that is not an lvalue, untracked location, value that is bottom
    or not representable) are the caller's: it simply does not call
    [g_assume]. *)
Definition g_assume (s : gstate) (b : base_id) (v : gval) : option gstate :=
  match g_backward_loop s b v with
  | GBNone => Some s
  | GBBottom => None
  | GBReduced s' => Some s'
  end.

Theorem g_assume_sound : forall s cs b v,
  wf_gstate s -> wf_gv v -> NoDup (map fst (gs_loops s)) ->
  gamma_gstate s cs -> gamma_gv v (gc_env cs b) ->
  exists s', g_assume s b v = Some s' /\ wf_gstate s' /\ gamma_gstate s' cs.
Proof.
  intros s cs b v Hwfs Hwv Hnd Hg Hv.
  destruct (g_backward_loop_sound s cs b v Hwfs Hwv Hnd Hg Hv) as [Hnb Hred].
  unfold g_assume. destruct (g_backward_loop s b v) as [| | s'].
  - exists s. split; [reflexivity | split; assumption].
  - contradiction Hnb. reflexivity.
  - exists s'. split; [reflexivity | apply Hred; reflexivity].
Qed.

(** Loop identifiers are untouched by the reduction. *)
Lemma gt_replace_ids : forall sid n l, map fst (g_replace_nb sid n l) = map fst l.
Proof.
  intros sid n l. induction l as [| [s0 ii] q IH]; [reflexivity |].
  cbn [g_replace_nb]. destruct ii as [k | nb coeffs].
  - cbn [map fst]. f_equal. exact IH.
  - destruct (Z.eqb_spec sid s0) as [E | E].
    + subst s0. reflexivity.
    + cbn [map fst]. f_equal. exact IH.
Qed.

Theorem g_assume_loop_ids : forall s b v s',
  g_assume s b v = Some s' -> map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros s b v s'. unfold g_assume, g_backward_loop.
  destruct (am_find b (gs_mv s)) as [ctb |]; [| intro H; inversion H; reflexivity].
  destruct (Z.eqb (gv_base v) (gv_base ctb)); [| intro H; inversion H; reflexivity].
  cbv zeta.
  destruct (gt_single (g_gather b (gs_loops s))) as [[[sid c] nb] |];
    [| intro H; inversion H; reflexivity].
  destruct (gb_narrow (gb_backward_nb c
              (gb_from_itv (IvalArith.sub (gv_itv v) (gv_itv ctb)))) nb) as [n |];
    [| intro H; discriminate H].
  destruct (gb_equal nb n); intro H; inversion H; [reflexivity |].
  cbn [gs_loops]. apply gt_replace_ids.
Qed.

(** ------------------------------------------------------------------------- *)
(** 10. Binding of call arguments ([D.start_call])                            *)
(** ------------------------------------------------------------------------- *)

(** [aux_arg]: [store_gauge b (Gauge.ct v) state] when the formal is tracked
    and its value representable ([Some v]); the state is left unchanged
    otherwise. *)
Definition g_bind_arg_hc (h : gauges_hc_hooks) (b : base_id) (ov : option gval)
    (s : gstate) : gstate :=
  match ov with
  | Some v =>
      match g_store_gauge_hc h b (gauge_ct v) s with
      | Some s' => s'
      | None => s
      end
  | None => s
  end.

Definition g_bind_arg (b : base_id) (ov : option gval) (s : gstate) : gstate :=
  g_bind_arg_hc gauges_hc_hooks_default b ov s.

Definition g_bind_args_hc (h : gauges_hc_hooks) (args : list (base_id * option gval))
    (s : gstate) : gstate :=
  fold_left (fun acc a => g_bind_arg_hc h (fst a) (snd a) acc) args s.

Definition g_bind_args (args : list (base_id * option gval)) (s : gstate) : gstate :=
  g_bind_args_hc gauges_hc_hooks_default args s.

(** The shipped call handling ([IntraproceduralNonReferenced]) starts the
    callee from the empty state. *)
Definition g_start_call_hc (h : gauges_hc_hooks) (args : list (base_id * option gval)) : gstate :=
  g_bind_args_hc h args g_empty.

Definition g_start_call (args : list (base_id * option gval)) : gstate :=
  g_start_call_hc gauges_hc_hooks_default args.

Lemma gt_store_coeffs_nil : forall b l, g_store_coeffs b l [] <> None.
Proof.
  intros b l. induction l as [| [sid ii] q IH];
    unfold g_store_coeffs in *; cbn [g_store_coeffs_hc hd tl].
  - discriminate.
  - destruct (g_store_coeffs_hc gauges_hc_hooks_default b q []) as [q' |];
      [| contradiction IH; reflexivity].
    destruct ii as [n | nb coeffs]; [| discriminate].
    change (gb_equal gb_zero gb_zero) with true. discriminate.
Qed.

(** Storing a constant gauge never fails. *)
Theorem g_store_gauge_ct_total : forall b v s, g_store_gauge b (gauge_ct v) s <> None.
Proof.
  intros b v s. unfold g_store_gauge, g_store_gauge_hc, gauge_ct. cbn [g_coeffs g_ct].
  pose proof (gt_store_coeffs_nil b (gs_loops s)) as H. unfold g_store_coeffs in H.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) []) as [l |];
    [discriminate | contradiction H; reflexivity].
Qed.

Theorem g_bind_arg_wf : forall b ov s,
  wf_gstate s -> gt_oracle_wf ov -> wf_gstate (g_bind_arg b ov s).
Proof.
  intros b ov s Hwfs Hwo. unfold g_bind_arg, g_bind_arg_hc. destruct ov as [v |]; [| exact Hwfs].
  destruct (g_store_gauge_hc gauges_hc_hooks_default b (gauge_ct v) s) as [s' |] eqn:Hs; [| exact Hwfs].
  eapply g_store_gauge_wf; [exact Hwfs | apply gauge_ct_wf; exact Hwo | exact Hs].
Qed.

(** A bound argument: the formal takes a value of [v]. *)
Theorem g_bind_arg_sound : forall b v s cs c,
  wf_gstate s -> wf_gv v -> gamma_gstate s cs -> gamma_gv v c ->
  gamma_gstate (g_bind_arg b (Some v) s)
    (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).
Proof.
  intros b v s cs c Hwfs Hwv Hg Hc. unfold g_bind_arg, g_bind_arg_hc.
  destruct (g_store_gauge_hc gauges_hc_hooks_default b (gauge_ct v) s) as [s' |] eqn:Hs.
  - eapply g_store_gauge_sound;
      [exact Hwfs | apply gauge_ct_wf; exact Hwv | exact Hs | exact Hg |].
    apply gauge_ct_sound. exact Hc.
  - exfalso. exact (g_store_gauge_ct_total b v s Hs).
Qed.

(** An argument that is not bound leaves the state unchanged: this is sound
    when the formal is not bound in the state (always the case upstream: the
    callee starts from the empty state and formals are distinct). *)
Theorem g_bind_arg_none_sound : forall b s cs c,
  am_find b (gs_mv s) = None -> gamma_gstate s cs ->
  gamma_gstate (g_bind_arg b None s)
    (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).
Proof.
  intros b s cs c Hnone Hg. cbn [g_bind_arg g_bind_arg_hc].
  destruct cs as [env lams]. cbn [gc_env gc_lams] in *.
  apply (gt_gamma_gstate_env_ext s env _ lams); [| exact Hg].
  intros x v Hx. unfold env_set.
  destruct (Z.eqb_spec x b) as [E | E]; [| reflexivity].
  subst x. rewrite Hnone in Hx. discriminate Hx.
Qed.

Lemma gt_env_set_same : forall (env : base_id -> gconc) b x, env_set env b (env b) x = env x.
Proof.
  intros env b x. unfold env_set. destruct (Z.eqb_spec x b) as [E | E];
    [subst x; reflexivity | reflexivity].
Qed.

Theorem g_bind_args_wf : forall args s,
  wf_gstate s -> (forall b v, In (b, Some v) args -> wf_gv v) ->
  wf_gstate (g_bind_args args s).
Proof.
  unfold g_bind_args, g_bind_args_hc. induction args as [| [b ov] q IH]; intros s Hwfs Hargs;
    cbn [fold_left fst snd].
  - exact Hwfs.
  - apply IH.
    + apply g_bind_arg_wf; [exact Hwfs |]. destruct ov as [v |]; [| exact I].
      apply (Hargs b v). left. reflexivity.
    + intros b' v' Hin. apply (Hargs b' v'). right. exact Hin.
Qed.

(** Binding a list of arguments: every concrete state of the input whose
    environment gives each bound formal a value of its argument is in the
    result. *)
Theorem g_bind_args_sound : forall args s cs,
  wf_gstate s -> gamma_gstate s cs ->
  (forall b v, In (b, Some v) args -> wf_gv v /\ gamma_gv v (gc_env cs b)) ->
  gamma_gstate (g_bind_args args s) cs.
Proof.
  unfold g_bind_args, g_bind_args_hc. induction args as [| [b ov] q IH]; intros s cs Hwfs Hg Hargs;
    cbn [fold_left fst snd].
  - exact Hg.
  - assert (Hq : forall b' v', In (b', Some v') q ->
                 wf_gv v' /\ gamma_gv v' (gc_env cs b')).
    { intros b' v' Hin. apply (Hargs b' v'). right. exact Hin. }
    destruct ov as [v |].
    + destruct (Hargs b v (or_introl eq_refl)) as [Hwv Hv].
      apply IH; [apply g_bind_arg_wf; assumption | | exact Hq].
      pose proof (g_bind_arg_sound b v s cs (gc_env cs b) Hwfs Hwv Hg Hv) as Hb.
      destruct cs as [env lams]. cbn [gc_env gc_lams] in *.
      apply (gt_gamma_gstate_env_ext _ (env_set env b (env b)) env lams); [| exact Hb].
      intros x w _. symmetry. apply gt_env_set_same.
    + apply IH; [exact Hwfs | exact Hg | exact Hq].
Qed.

Theorem g_start_call_wf : forall args,
  (forall b v, In (b, Some v) args -> wf_gv v) -> wf_gstate (g_start_call args).
Proof.
  intros args Hargs. apply g_bind_args_wf; [apply g_empty_wf | exact Hargs].
Qed.

Theorem g_start_call_sound : forall args env,
  (forall b v, In (b, Some v) args -> wf_gv v /\ gamma_gv v (env b)) ->
  gamma_gstate (g_start_call args) (mk_gcs env []).
Proof.
  intros args env Hargs. unfold g_start_call, g_start_call_hc.
  apply g_bind_args_sound; [apply g_empty_wf | apply g_empty_sound | exact Hargs].
Qed.

(** ------------------------------------------------------------------------- *)
(** 11. Upstream behaviours that are not sound in this model                  *)
(** ------------------------------------------------------------------------- *)

(** Each statement below is a closed witness: an abstract state, a concrete
    state inside its concretization, and an upstream result that excludes
    the concrete value. *)

(** 11.1 Cast of a pointer to a narrower integer type.  [fits_in_type] keeps
    every gauge whose value is a pointer ("we consider pointers offsets never
    overflow"), also under a cast to a 8-bit integer.  The variable [1] holds
    the address of base [2]; the cast gives an integer, the gauge says it is
    still the address. *)
Definition gt_ce_cast_state : gstate :=
  mk_gs (Leaf 1 (mk_gv 2 (IvalSpec.inject_singleton 0))) [].
Definition gt_ce_cast_exp : gexp := GECast (GTInt 8 true) None (GEVar GTPtr None 1).
Definition gt_ce_cast_cs : gcstate := mk_gcs (fun _ => (2, 0)) [].

Theorem g_translate_exp_upstream_cast_unsound :
  cfg_wf gconfig_default /\
  wf_gstate gt_ce_cast_state /\
  gexp_wf gt_ce_cast_exp /\
  gamma_gstate gt_ce_cast_state gt_ce_cast_cs /\
  gexp_sem gconfig_default (gc_env gt_ce_cast_cs) gt_ce_cast_exp (base_null, 5) /\
  exists g,
    g_translate_exp_upstream gconfig_default gt_ce_cast_state gt_ce_cast_exp = Some g /\
    ~ gamma_gauge (gc_lams gt_ce_cast_cs) g (base_null, 5).
Proof.
  split; [unfold cfg_wf; cbn [cfg_ptr_bits gconfig_default]; lia |].
  split.
  { split; [| constructor].
    split; [apply wf_some; constructor |].
    intros b v H. unfold gt_ce_cast_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst. exact (IvalSpec.inject_singleton_wf 0). }
  split.
  { unfold gt_ce_cast_exp. cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf gtyp_wf].
    repeat match goal with |- _ /\ _ => split end; try exact I. lia. }
  split.
  { split; [constructor |].
    intros b v H. unfold gt_ce_cast_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst.
    exists 0, []. split; [split; [reflexivity |] | split; [exact I | reflexivity]].
    exact (proj2 (IvalSpec.inject_singleton_sound 0 0) eq_refl). }
  split.
  { unfold gt_ce_cast_exp. cbn [gexp_sem gexp_oracle gt_oracle_ok].
    split; [exact I |]. exists (2, 0).
    split; [split; [exact I | reflexivity] |].
    vm_compute. reflexivity. }
  eexists. split; [vm_compute; reflexivity |].
  intro H. apply gt_gamma_gauge_base in H. vm_compute in H. discriminate H.
Qed.

(** 11.2 Pointer arithmetic on an absolute address with the unsigned overflow
    alarm on. *)
Definition gt_ce_ptr_cfg : gconfig := mk_gconfig true true 64.
Definition gt_ce_ptr_state : gstate := mk_gs (Leaf 1 (gv_of_int 0)) [].
Definition gt_ce_ptr_exp : gexp :=
  GEBin GTPtr None (GMinusPI 1) (GEVar GTPtr None 1)
    (GELeaf (GTInt 32 true) (Some (gv_of_int 1))).
Definition gt_ce_ptr_cs : gcstate := mk_gcs (fun _ => (base_null, 0)) [].

Theorem g_translate_exp_upstream_ptr_arith_unsound :
  cfg_wf gt_ce_ptr_cfg /\
  wf_gstate gt_ce_ptr_state /\
  gexp_wf gt_ce_ptr_exp /\
  gamma_gstate gt_ce_ptr_state gt_ce_ptr_cs /\
  gexp_sem gt_ce_ptr_cfg (gc_env gt_ce_ptr_cs) gt_ce_ptr_exp
    (base_null, 18446744073709551615) /\
  exists g,
    g_translate_exp_upstream gt_ce_ptr_cfg gt_ce_ptr_state gt_ce_ptr_exp = Some g /\
    ~ gamma_gauge (gc_lams gt_ce_ptr_cs) g (base_null, 18446744073709551615).
Proof.
  split; [unfold cfg_wf; cbn [cfg_ptr_bits gt_ce_ptr_cfg]; lia |].
  split.
  { split; [| constructor].
    split; [apply wf_some; constructor |].
    intros b v H. unfold gt_ce_ptr_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst. apply gt_gv_of_int_wf. }
  split.
  { unfold gt_ce_ptr_exp. cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf gtyp_wf].
    repeat match goal with |- _ /\ _ => split end; try exact I;
      try apply gt_gv_of_int_wf. lia. }
  split.
  { split; [constructor |].
    intros b v H. unfold gt_ce_ptr_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
    destruct (Z.eqb b 1); [| discriminate H].
    inversion H; subst.
    exists 0, []. split; [| split; [exact I | reflexivity]].
    apply gt_gv_of_int_gamma. }
  split.
  { unfold gt_ce_ptr_exp. cbn [gexp_sem gexp_oracle gt_oracle_ok].
    split; [exact I |].
    exists (base_null, 0), (base_null, 1), (base_null, -1).
    split; [split; [exact I | reflexivity] |].
    split; [split; [apply gt_gv_of_int_gamma | exact I] |].
    split; [intros _; reflexivity |].
    vm_compute. reflexivity. }
  eexists. split; [vm_compute; reflexivity |].
  intro H. apply gt_gamma_gauge_nil in H. destruct H as [_ [_ [Hhi _]]].
  vm_compute in Hhi. apply Hhi. reflexivity.
Qed.

(** 11.3 [gauge_from_state] truncates the coefficient list at the first
    [MultipleIterations] loop with no binding for the base. *)
Definition gt_ce_trunc_state : gstate :=
  mk_gs (Leaf 1 (gv_of_int 0))
        [(10, MultipleIterations (mk_gb (Some 0) (Some 5)) am_empty);
         (20, MultipleIterations (mk_gb (Some 0) (Some 5)) (Leaf 1 (mk_gb (Some 1) (Some 1))))].
Definition gt_ce_trunc_cs : gcstate := mk_gcs (fun _ => (base_null, 3)) [0; 3].
Definition gt_ce_trunc_exp : gexp := GEVar (GTInt 32 true) None 1.

Theorem g_translate_exp_upstream_truncation_unsound :
  wf_gstate gt_ce_trunc_state /\
  gexp_wf gt_ce_trunc_exp /\
  gamma_gstate gt_ce_trunc_state gt_ce_trunc_cs /\
  gexp_sem gconfig_default (gc_env gt_ce_trunc_cs) gt_ce_trunc_exp (base_null, 3) /\
  exists g,
    g_translate_exp_upstream gconfig_default gt_ce_trunc_state gt_ce_trunc_exp = Some g /\
    ~ gamma_gauge (gc_lams gt_ce_trunc_cs) g (base_null, 3).
Proof.
  split.
  { split.
    - split; [apply wf_some; constructor |].
      intros b v H. unfold gt_ce_trunc_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
      destruct (Z.eqb b 1); [| discriminate H].
      inversion H; subst. apply gt_gv_of_int_wf.
    - unfold gt_ce_trunc_state. cbn [gs_loops].
      constructor; [| constructor; [| constructor]].
      + split; [split; cbn [snd wf_gb gb_lo gb_hi]; lia |].
        apply am_wf_empty.
      + split; [split; cbn [snd wf_gb gb_lo gb_hi]; lia |].
        split; [apply wf_some; constructor |].
        intros b v H. unfold am_find, pt_find in H. cbn [pt_find_aux] in H.
        destruct (Z.eqb b 1); [| discriminate H].
        inversion H; subst. unfold wf_gb. cbn [gb_lo gb_hi]. lia. }
  split.
  { unfold gt_ce_trunc_exp. cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf gtyp_wf].
    repeat match goal with |- _ /\ _ => split end; try exact I. lia. }
  split.
  { split.
    - unfold gamma_loops, gt_ce_trunc_state, gt_ce_trunc_cs. cbn [gs_loops gc_lams].
      constructor; [| constructor; [| constructor]];
        (split; [lia |]);
        unfold gamma_gb, IvalSpec.bound_le, IvalSpec.bound_ge;
        cbn [snd nb_of gb_lo gb_hi]; lia.
    - intros b v H. unfold gt_ce_trunc_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
      destruct (Z.eqb_spec b 1) as [E | E]; [| discriminate H].
      subst b. inversion H; subst.
      exists 0, [0; 3]. split; [apply gt_gv_of_int_gamma |].
      split; [| reflexivity].
      vm_compute. repeat split; intros; try assumption; try reflexivity; discriminate. }
  split.
  { unfold gt_ce_trunc_exp. cbn [gexp_sem gexp_oracle gt_oracle_ok].
    split; [exact I | reflexivity]. }
  eexists. split; [vm_compute; reflexivity |].
  intro H. apply gt_gamma_gauge_nil in H. destruct H as [_ [_ [Hhi _]]].
  vm_compute in Hhi. apply Hhi. reflexivity.
Qed.

(** The truncation is harmless on a state where every [MultipleIterations]
    loop binds the base ([store_gauge] and the slope inference bind every such
    loop, so states built by the transfer functions have this shape). *)
Definition gt_dense (b : base_id) (l : list (loop_id * iter_info)) : Prop :=
  Forall (fun sl =>
            match snd sl with
            | PreciseIteration _ => True
            | MultipleIterations _ coeffs => am_find b coeffs <> None
            end) l.

Theorem g_coeffs_truncated_dense : forall b l,
  gt_dense b l -> g_coeffs_truncated b l = coeffs_of b l.
Proof.
  intros b l H. unfold coeffs_of. induction H as [| [sid ii] q Hx Hq IH]; [reflexivity |].
  cbn [g_coeffs_truncated map snd coeff_of]. cbn [snd] in Hx.
  destruct ii as [n | nb coeffs]; cbn [g_coeffs_truncated coeff_of].
  - f_equal. exact IH.
  - destruct (am_find b coeffs) as [c |]; [| contradiction Hx; reflexivity].
    f_equal. exact IH.
Qed.

Theorem g_gauge_from_state_upstream_dense : forall s b,
  gt_dense b (gs_loops s) -> g_gauge_from_state_upstream s b = g_extract_gauge s b.
Proof.
  intros s b H. unfold g_gauge_from_state_upstream, g_extract_gauge.
  rewrite (g_coeffs_truncated_dense b _ H). reflexivity.
Qed.

(** 11.4 [replace] finds the loop to reduce by its identifier.  With two
    loops of the same identifier in the stack (not reachable with the shipped
    call handling, where a loop is entered once), the bounds computed for
    the outer loop land on the inner one.  This is why
    [g_backward_loop_sound] asks for distinct identifiers.  Inner loop [7]
    (counter 5, coefficient zero), outer loop [7] (counter 8, coefficient
    one), variable [1] equal to 8. *)
Definition gt_ce_dup_state : gstate :=
  mk_gs (Leaf 1 (gv_of_int 0))
        [(7, MultipleIterations (mk_gb (Some 0) (Some 5)) (Leaf 1 gb_zero));
         (7, MultipleIterations (mk_gb (Some 0) (Some 9)) (Leaf 1 (mk_gb (Some 1) (Some 1))))].
Definition gt_ce_dup_cs : gcstate := mk_gcs (fun _ => (base_null, 8)) [5; 8].

Theorem g_backward_loop_duplicate_ids_unsound :
  wf_gstate gt_ce_dup_state /\
  gamma_gstate gt_ce_dup_state gt_ce_dup_cs /\
  gamma_gv (gv_of_int 8) (gc_env gt_ce_dup_cs 1) /\
  exists s',
    g_backward_loop gt_ce_dup_state 1 (gv_of_int 8) = GBReduced s' /\
    ~ gamma_gstate s' gt_ce_dup_cs.
Proof.
  split.
  { split.
    - split; [apply wf_some; constructor |].
      intros b v H. unfold gt_ce_dup_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
      destruct (Z.eqb b 1); [| discriminate H].
      inversion H; subst. apply gt_gv_of_int_wf.
    - unfold gt_ce_dup_state. cbn [gs_loops].
      constructor; [| constructor; [| constructor]];
        (split; [split; cbn [snd wf_gb gb_lo gb_hi]; lia |]);
        (split; [apply wf_some; constructor |]);
        intros b v H; unfold am_find, pt_find in H; cbn [pt_find_aux] in H;
        (destruct (Z.eqb b 1); [| discriminate H]);
        inversion H; subst; unfold wf_gb, gb_zero; cbn [gb_lo gb_hi]; lia. }
  split.
  { split.
    - unfold gamma_loops, gt_ce_dup_state, gt_ce_dup_cs. cbn [gs_loops gc_lams].
      constructor; [| constructor; [| constructor]];
        (split; [lia |]);
        unfold gamma_gb, IvalSpec.bound_le, IvalSpec.bound_ge;
        cbn [snd nb_of gb_lo gb_hi]; lia.
    - intros b v H. unfold gt_ce_dup_state, am_find, pt_find in H. cbn [gs_mv pt_find_aux] in H.
      destruct (Z.eqb_spec b 1) as [E | E]; [| discriminate H].
      subst b. inversion H; subst.
      exists 0, [0; 8]. split; [apply gt_gv_of_int_gamma |].
      split; [| reflexivity].
      vm_compute. repeat split; intros; try assumption; try reflexivity; discriminate. }
  split; [apply gt_gv_of_int_gamma |].
  eexists. split; [vm_compute; reflexivity |].
  intros [Hl _]. unfold gamma_loops, gt_ce_dup_cs in Hl. cbn [gs_loops gc_lams] in Hl.
  inversion Hl as [| x y l l' Hxy Hrest]; subst.
  destruct Hxy as [_ [Hlo _]]. vm_compute in Hlo. apply Hlo. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 12. The store of a translated gauge never fails                           *)
(** ------------------------------------------------------------------------- *)

(** Upstream's [store_gauge] asserts that the coefficient facing a
    [PreciseIteration] loop is zero.  Every translated gauge satisfies it, so
    the failure branch of [g_assign] is never taken. *)
Fixpoint gt_coeffs_ok (l : list (loop_id * iter_info)) (cs : list gbounds) : Prop :=
  match l with
  | [] => True
  | (_, ii) :: q =>
      (match ii with
       | PreciseIteration _ => hd gb_zero cs = gb_zero
       | MultipleIterations _ _ => True
       end) /\ gt_coeffs_ok q (tl cs)
  end.

Lemma gt_coeffs_ok_nil : forall l, gt_coeffs_ok l [].
Proof.
  induction l as [| [sid ii] q IH]; cbn [gt_coeffs_ok hd tl]; [exact I |].
  split; [destruct ii; [reflexivity | exact I] | exact IH].
Qed.

Lemma gt_coeffs_ok_extract : forall b l, gt_coeffs_ok l (coeffs_of b l).
Proof.
  intros b l. unfold coeffs_of.
  induction l as [| [sid ii] q IH]; cbn [gt_coeffs_ok map hd tl snd]; [exact I |].
  split; [destruct ii; [reflexivity | exact I] | exact IH].
Qed.

Lemma gt_coeffs_ok_map : forall f, f gb_zero = gb_zero ->
  forall l cs, gt_coeffs_ok l cs -> gt_coeffs_ok l (map f cs).
Proof.
  intros f Hf. induction l as [| [sid ii] q IH]; intros cs H; cbn [gt_coeffs_ok] in *;
    [exact I |].
  destruct H as [H1 H2]. split.
  - destruct ii as [n | nb coeffs]; [| exact I].
    destruct cs as [| c r]; cbn [map hd] in *; [reflexivity | rewrite H1; exact Hf].
  - destruct cs as [| c r]; cbn [map tl] in *; [apply gt_coeffs_ok_nil | apply IH; exact H2].
Qed.

Lemma gt_coeffs_ok_map2 : forall l cs1 cs2,
  gt_coeffs_ok l cs1 -> gt_coeffs_ok l cs2 ->
  gt_coeffs_ok l (coeffs_map2 gb_add cs1 cs2).
Proof.
  induction l as [| [sid ii] q IH]; intros cs1 cs2 H1 H2; [exact I |].
  destruct cs1 as [| c1 r1]; [exact H2 |].
  destruct cs2 as [| c2 r2]; [exact H1 |].
  cbn [coeffs_map2 gt_coeffs_ok hd tl] in *.
  destruct H1 as [A1 B1]. destruct H2 as [A2 B2]. split.
  - destruct ii as [n | nb coeffs]; [| exact I]. rewrite A1, A2. reflexivity.
  - apply IH; assumption.
Qed.

Lemma gt_gb_mul_ct_zero : forall k, gb_mul_ct k gb_zero = gb_zero.
Proof.
  intros k. unfold gb_mul_ct, gb_zero. cbn [gb_lo gb_hi option_map].
  rewrite Z.mul_0_r. destruct (Z.leb k 0); reflexivity.
Qed.

Lemma gt_ok_gauge_add : forall l g1 g2 g,
  gauge_add g1 g2 = Some g ->
  gt_coeffs_ok l (g_coeffs g1) -> gt_coeffs_ok l (g_coeffs g2) ->
  gt_coeffs_ok l (g_coeffs g).
Proof.
  intros l g1 g2 g. unfold gauge_add.
  destruct (gv_add (g_ct g1) (g_ct g2)) as [v |]; intro H; [| discriminate H].
  inversion H; subst. cbn [g_coeffs]. apply gt_coeffs_ok_map2.
Qed.

Lemma gt_ok_gauge_neg : forall l g g',
  gauge_neg g = Some g' -> gt_coeffs_ok l (g_coeffs g) -> gt_coeffs_ok l (g_coeffs g').
Proof.
  intros l g g'. unfold gauge_neg.
  destruct (gv_neg (g_ct g)) as [v |]; intro H; [| discriminate H].
  inversion H; subst. cbn [g_coeffs]. apply (gt_coeffs_ok_map gb_neg eq_refl).
Qed.

Lemma gt_ok_gauge_mul_ct : forall l k g g',
  gauge_mul_ct k g = Some g' -> gt_coeffs_ok l (g_coeffs g) -> gt_coeffs_ok l (g_coeffs g').
Proof.
  intros l k g g'. unfold gauge_mul_ct.
  destruct (gv_scale k (g_ct g)) as [v |]; intro H; [| discriminate H].
  inversion H; subst. cbn [g_coeffs].
  apply (gt_coeffs_ok_map (gb_mul_ct k) (gt_gb_mul_ct_zero k)).
Qed.

Lemma gt_ok_gauge_mul : forall l g1 g2 g,
  gauge_mul g1 g2 = Some g ->
  gt_coeffs_ok l (g_coeffs g1) -> gt_coeffs_ok l (g_coeffs g2) ->
  gt_coeffs_ok l (g_coeffs g).
Proof.
  intros l g1 g2 g Hm H1 H2. unfold gauge_mul in Hm.
  destruct (g_coeffs g1) as [| c1 q1] eqn:E1.
  - destruct (gv_project_int (g_ct g1)) as [k |]; [| discriminate Hm].
    exact (gt_ok_gauge_mul_ct l k g2 g Hm H2).
  - destruct (g_coeffs g2) as [| c2 q2] eqn:E2; [| discriminate Hm].
    destruct (gv_project_int (g_ct g2)) as [k |]; [| discriminate Hm].
    rewrite <- E1 in H1. exact (gt_ok_gauge_mul_ct l k g1 g Hm H1).
Qed.

Lemma gt_ok_binop_gauge : forall l op g1 g2 g,
  g_binop_gauge op g1 g2 = Some g ->
  gt_coeffs_ok l (g_coeffs g1) -> gt_coeffs_ok l (g_coeffs g2) ->
  gt_coeffs_ok l (g_coeffs g).
Proof.
  intros l op g1 g2 g Hb H1 H2.
  destruct op as [| | | size | size]; cbn [g_binop_gauge] in Hb.
  - exact (gt_ok_gauge_add l g1 g2 g Hb H1 H2).
  - unfold gauge_sub in Hb.
    destruct (gauge_neg g2) as [n |] eqn:Hn; [| discriminate Hb].
    exact (gt_ok_gauge_add l g1 n g Hb H1 (gt_ok_gauge_neg l g2 n Hn H2)).
  - exact (gt_ok_gauge_mul l g1 g2 g Hb H1 H2).
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    exact (gt_ok_gauge_add l g1 m g Hb H1 (gt_ok_gauge_mul_ct l size g2 m Hm H2)).
  - destruct (gauge_mul_ct size g2) as [m |] eqn:Hm; cbn [gt_bind] in Hb; [| discriminate Hb].
    destruct (gauge_neg m) as [n |] eqn:Hn; cbn [gt_bind] in Hb; [| discriminate Hb].
    exact (gt_ok_gauge_add l g1 n g Hb H1
             (gt_ok_gauge_neg l m n Hn (gt_ok_gauge_mul_ct l size g2 m Hm H2))).
Qed.

Lemma gt_fallback_ok : forall l o p g,
  gt_fallback o p = Some g ->
  (forall g0, p = Some g0 -> gt_coeffs_ok l (g_coeffs g0)) ->
  gt_coeffs_ok l (g_coeffs g).
Proof.
  intros l o p g Hf Hp. destruct p as [g0 |]; cbn [gt_fallback] in Hf.
  - inversion Hf; subst. apply Hp. reflexivity.
  - destruct o as [v |]; cbn [option_map] in Hf; [| discriminate Hf].
    inversion Hf; subst. apply gt_coeffs_ok_nil.
Qed.

Lemma gt_translate_coeffs_ok : forall cfg s e g,
  g_translate_exp cfg s e = Some g -> gt_coeffs_ok (gs_loops s) (g_coeffs g).
Proof.
  intros cfg s e. unfold g_translate_exp.
  induction e as [ty o | ty o b | ty o e1 IH1 | ty o e1 IH1 | ty o op e1 IH1 e2 IH2];
    intros g Htr; cbn [g_translate_gen gexp_oracle] in Htr;
    refine (gt_fallback_ok _ _ _ _ Htr _); intros g0 Hp.
  - discriminate Hp.
  - unfold g_extract_gauge in Hp.
    destruct (am_find b (gs_mv s)) as [v |]; [| discriminate Hp].
    inversion Hp; subst. cbn [g_coeffs]. apply gt_coeffs_ok_extract.
  - destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0. apply IH1. reflexivity.
  - destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (gauge_neg g1) as [n |] eqn:Hn; cbn [gt_bind] in Hp; [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0.
    exact (gt_ok_gauge_neg _ g1 n Hn (IH1 g1 eq_refl)).
  - destruct (g_translate_gen true cfg s e1) as [g1 |] eqn:H1; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_translate_gen true cfg s e2) as [g2 |] eqn:H2; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    destruct (g_binop_gauge op g1 g2) as [gb |] eqn:Hb; cbn [gt_bind] in Hp;
      [| discriminate Hp].
    apply gt_fits_eq in Hp. subst g0.
    exact (gt_ok_binop_gauge _ op g1 g2 gb Hb (IH1 g1 eq_refl) (IH2 g2 eq_refl)).
Qed.

Lemma gt_store_coeffs_ok : forall b l cs,
  gt_coeffs_ok l cs -> g_store_coeffs b l cs <> None.
Proof.
  intros b. induction l as [| [sid ii] q IH]; intros cs H;
    unfold g_store_coeffs in *; cbn [g_store_coeffs_hc]; [discriminate |].
  cbn [gt_coeffs_ok] in H. destruct H as [H1 H2].
  pose proof (IH (tl cs) H2) as Hq.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q' |];
    [| contradiction Hq; reflexivity].
  destruct ii as [n | nb coeffs]; [| discriminate].
  rewrite H1. change (gb_equal gb_zero gb_zero) with true. discriminate.
Qed.

Theorem g_translate_exp_store_total : forall cfg s e g b,
  g_translate_exp cfg s e = Some g -> g_store_gauge b g s <> None.
Proof.
  intros cfg s e g b Ht. unfold g_store_gauge, g_store_gauge_hc.
  pose proof (gt_store_coeffs_ok b _ _ (gt_translate_coeffs_ok cfg s e g Ht)) as H.
  unfold g_store_coeffs in H.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l |];
    [discriminate | contradiction H; reflexivity].
Qed.

(** [g_assign] on a tracked variable is the store whenever the translation
    succeeds, exactly as upstream. *)
Theorem g_assign_var_store : forall cfg s b e g,
  g_translate_exp cfg s e = Some g ->
  g_store_gauge b g s = Some (g_assign cfg s (GDVar b) e).
Proof.
  intros cfg s b e g Ht. unfold g_assign, g_assign_gen, g_assign_gen_hc.
  unfold g_translate_exp in Ht. rewrite Ht.
  pose proof (g_translate_exp_store_total cfg s e g b Ht) as H.
  unfold g_store_gauge in *.
  destruct (g_store_gauge_hc gauges_hc_hooks_default b g s) as [s' |];
    [reflexivity | contradiction H; reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** 13. The transfer functions keep the loop identifiers                      *)
(** ------------------------------------------------------------------------- *)

(** [g_backward_loop_sound] needs pairwise distinct loop identifiers, which
    the frozen [wf_gstate] does not state.  No transfer function of this file
    changes the identifiers of the loop stack, so the property only has to be
    established by the loop lifecycle. *)

Lemma gt_kill_base_ids : forall b s,
  map fst (gs_loops (g_kill_base b s)) = map fst (gs_loops s).
Proof.
  intros b s. unfold g_kill_base, g_kill_base_hc. cbn [gs_loops]. rewrite map_map.
  apply map_ext. intros [sid ii]. destruct ii; reflexivity.
Qed.

Lemma gt_top_ids : forall s, map fst (gs_loops (g_top s)) = map fst (gs_loops s).
Proof.
  intros s. unfold g_top. cbn [gs_loops]. rewrite map_map.
  apply map_ext. intros [sid ii]. destruct ii; reflexivity.
Qed.

Lemma gt_store_coeffs_ids : forall b l cs l',
  g_store_coeffs b l cs = Some l' -> map fst l' = map fst l.
Proof.
  intros b. induction l as [| [sid ii] q IH]; intros cs l' H;
    unfold g_store_coeffs in *; cbn [g_store_coeffs_hc] in H.
  - inversion H. reflexivity.
  - destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q' |] eqn:E;
      [| discriminate H].
    pose proof (IH _ _ E) as Hq.
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate H].
      inversion H; subst. cbn [map fst]. f_equal. exact Hq.
    + inversion H; subst. cbn [map fst]. f_equal. exact Hq.
Qed.

Theorem g_store_gauge_loop_ids : forall b g s s',
  g_store_gauge b g s = Some s' -> map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros b g s s'. unfold g_store_gauge, g_store_gauge_hc.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l |] eqn:E;
    intro H; [| discriminate H].
  inversion H; subst. cbn [gs_loops]. exact (gt_store_coeffs_ids b _ _ _ E).
Qed.

Theorem g_kill_list_loop_ids : forall bs s,
  map fst (gs_loops (g_kill_list bs s)) = map fst (gs_loops s).
Proof.
  unfold g_kill_list, g_kill_list_hc. induction bs as [| a q IH]; intros s; cbn [fold_left].
  - reflexivity.
  - rewrite IH. apply gt_kill_base_ids.
Qed.

Theorem g_assign_gen_loop_ids : forall strict cfg s d e,
  map fst (gs_loops (g_assign_gen strict cfg s d e)) = map fst (gs_loops s).
Proof.
  intros strict cfg s d e. unfold g_assign_gen, g_assign_gen_hc. destruct d as [b | bs |].
  - destruct (g_translate_gen strict cfg s e) as [g |]; [| apply gt_kill_base_ids].
    destruct (g_store_gauge_hc gauges_hc_hooks_default b g s) as [s' |] eqn:E;
      [| apply gt_kill_base_ids].
    exact (g_store_gauge_loop_ids b g s s' E).
  - apply g_kill_list_loop_ids.
  - apply gt_top_ids.
Qed.

Theorem g_assign_loop_ids : forall cfg s d e,
  map fst (gs_loops (g_assign cfg s d e)) = map fst (gs_loops s).
Proof.
  intros cfg s d e. apply g_assign_gen_loop_ids.
Qed.

Theorem g_bind_arg_loop_ids : forall b ov s,
  map fst (gs_loops (g_bind_arg b ov s)) = map fst (gs_loops s).
Proof.
  intros b ov s. unfold g_bind_arg, g_bind_arg_hc. destruct ov as [v |]; [| reflexivity].
  destruct (g_store_gauge_hc gauges_hc_hooks_default b (gauge_ct v) s) as [s' |] eqn:E; [| reflexivity].
  exact (g_store_gauge_loop_ids b _ s s' E).
Qed.

Theorem g_bind_args_loop_ids : forall args s,
  map fst (gs_loops (g_bind_args args s)) = map fst (gs_loops s).
Proof.
  unfold g_bind_args, g_bind_args_hc. induction args as [| [b ov] q IH]; intros s;
    cbn [fold_left fst snd].
  - reflexivity.
  - rewrite IH. apply g_bind_arg_loop_ids.
Qed.

Theorem g_start_call_loops : forall args, gs_loops (g_start_call args) = [].
Proof.
  intros args. unfold g_start_call, g_start_call_hc.
  pose proof (g_bind_args_loop_ids args g_empty) as H.
  cbn [g_empty gs_loops map] in H. apply map_eq_nil in H. exact H.
Qed.

(** ------------------------------------------------------------------------- *)
(** 14. Parametric hash-consing observational equivalence for transfers       *)
(** ------------------------------------------------------------------------- *)

Theorem g_kill_list_hc_eq : forall h bs s,
  wf_gauges_hc_hooks h -> wf_gstate s -> g_kill_list_hc h bs s = g_kill_list bs s.
Proof.
  intros h bs. induction bs as [| b q IH]; intros s Hh Hwf;
    unfold g_kill_list in *; cbn [g_kill_list_hc fold_left]; [reflexivity |].
  rewrite (g_kill_base_hc_eq h b s Hh Hwf).
  apply IH; [exact Hh | apply g_kill_base_wf; exact Hwf].
Qed.

Theorem g_assign_hc_eq : forall h cfg s d e,
  wf_gauges_hc_hooks h -> wf_gstate s -> g_assign_hc h cfg s d e = g_assign cfg s d e.
Proof.
  intros h cfg s d e Hh Hwf.
  unfold g_assign_hc, g_assign, g_assign_gen, g_assign_gen_hc.
  destruct d as [b | bs |].
  - destruct (g_translate_gen true cfg s e) as [g|].
    + rewrite (g_store_gauge_hc_eq h b g s Hh Hwf).
      unfold g_store_gauge.
      destruct (g_store_gauge_hc gauges_hc_hooks_default b g s);
        [reflexivity | apply g_kill_base_hc_eq; assumption].
    + apply g_kill_base_hc_eq; assumption.
  - apply g_kill_list_hc_eq; assumption.
  - reflexivity.
Qed.

Lemma g_bind_arg_hc_eq : forall h b ov s,
  wf_gauges_hc_hooks h -> wf_gstate s -> g_bind_arg_hc h b ov s = g_bind_arg b ov s.
Proof.
  intros h b [v|] s Hh Hwf; unfold g_bind_arg, g_bind_arg_hc; [| reflexivity].
  rewrite (g_store_gauge_hc_eq h b (gauge_ct v) s Hh Hwf). reflexivity.
Qed.

Lemma g_bind_args_hc_eq : forall h args s,
  wf_gauges_hc_hooks h -> wf_gstate s ->
  (forall b v, In (b, Some v) args -> wf_gv v) ->
  g_bind_args_hc h args s = g_bind_args args s.
Proof.
  intros h args. induction args as [| [b ov] q IH]; intros s Hh Hwf Hargs;
    unfold g_bind_args in *; cbn [g_bind_args_hc fold_left fst snd]; [reflexivity |].
  rewrite (g_bind_arg_hc_eq h b ov s Hh Hwf).
  apply IH; [exact Hh | |].
  - apply g_bind_arg_wf; [exact Hwf |].
    destruct ov as [v|]; [apply (Hargs b v); left; reflexivity | exact I].
  - intros b' v' Hin. apply (Hargs b' v'). right. exact Hin.
Qed.

Theorem g_start_call_hc_eq : forall h args,
  wf_gauges_hc_hooks h ->
  (forall b v, In (b, Some v) args -> wf_gv v) ->
  g_start_call_hc h args = g_start_call args.
Proof.
  intros h args Hh Hargs. unfold g_start_call, g_start_call_hc.
  apply g_bind_args_hc_eq; [exact Hh | apply g_empty_wf | exact Hargs].
Qed.
