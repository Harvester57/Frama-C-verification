(** * EacslExtLogic: Logic Functions, Inductive Predicates, Normalizer, Arrays, Interlang

    Models and verifies:
    - [code_generator/logic_functions.ml]: interval-safe monomorphization and
      memoization of generated C logic functions (#260).
    - [analyses/inductive.ml]: injective mode inversion (rejecting non-injective
      integer division in Complete mode, #261) and pattern-before-hypothesis
      constructor evaluation order (#262).
    - [analyses/logic_normalizer.ml]: whole-program normalization covering both
      code annotations and called global [Dfun_or_pred] bodies (#263).
    - [code_generator/logic_array.ml]: structural element-type joining for array
      equality under [-e-acsl-O-gmp-only] (#264).
    - [interlang/interlang.ml]: semantics-preserving optimization retaining
      [Coerce] widths and signedness (#265).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Logic function memoization with parameter intervals (#260)     *)
(* ========================================================================= *)

Inductive c_arith_ty : Type :=
  | TyU32
  | TyI32
  | TyI64
  | TyGmp.

Definition c_arith_ty_eqb (a b : c_arith_ty) : bool :=
  match a, b with
  | TyU32, TyU32 | TyI32, TyI32 | TyI64, TyI64 | TyGmp, TyGmp => true
  | _, _ => false
  end.

Definition ty_fits (ty : c_arith_ty) (lo hi : Z) : bool :=
  match ty with
  | TyU32 => (0 <=? lo) && (hi <=? 4294967295)
  | TyI32 => (-2147483648 <=? lo) && (hi <=? 2147483647)
  | TyI64 => (-9223372036854775808 <=? lo) && (hi <=? 9223372036854775807)
  | TyGmp => true
  end.

(** Select the narrowest type holding [lo + k .. hi + k] for body [(x + k) < bound]. *)
Definition select_body_ty (lo hi k : Z) : c_arith_ty :=
  if ty_fits TyU32 (lo + k) (hi + k) then TyU32
  else if ty_fits TyI32 (lo + k) (hi + k) then TyI32
  else if ty_fits TyI64 (lo + k) (hi + k) then TyI64
  else TyGmp.

Definition eval_add_in_ty (ty : c_arith_ty) (x k : Z) : Z :=
  match ty with
  | TyU32 => (x + k) mod 4294967296
  | TyI32 => ((x + k + 2147483648) mod 4294967296) - 2147483648
  | TyI64 => ((x + k + 9223372036854775808) mod 18446744073709551616) - 9223372036854775808
  | TyGmp => x + k
  end.

Definition eval_pred_add_lt (ty : c_arith_ty) (x k bound : Z) : bool :=
  eval_add_in_ty ty x k <? bound.

Definition spec_pred_add_lt (x k bound : Z) : bool :=
  (x + k) <? bound.

(** Verified memoization: key includes both parameter C type AND parameter
    interval [(lo, hi)], so call 2 compiles for its own interval when
    [(lo2, hi2) <> (lo1, hi1)]. *)
Definition logic_fn_body_ty_verified
    (param_ty1 : c_arith_ty) (lo1 hi1 : Z)
    (param_ty2 : c_arith_ty) (lo2 hi2 : Z) (k : Z) : c_arith_ty :=
  if c_arith_ty_eqb param_ty1 param_ty2 && (lo1 =? lo2) && (hi1 =? hi2)
  then select_body_ty lo1 hi1 k
  else select_body_ty lo2 hi2 k.

(** Upstream [logic_functions.ml:306-344]: memo key is C types only; when
    [param_ty1 = param_ty2], call 2 reuses call 1's compiled body type. *)
Definition logic_fn_body_ty_upstream
    (param_ty1 : c_arith_ty) (lo1 hi1 : Z)
    (param_ty2 : c_arith_ty) (lo2 hi2 : Z) (k : Z) : c_arith_ty :=
  if c_arith_ty_eqb param_ty1 param_ty2
  then select_body_ty lo1 hi1 k
  else select_body_ty lo2 hi2 k.

Lemma eval_add_in_ty_exact : forall ty x k lo hi,
  lo <= x <= hi ->
  ty_fits ty (lo + k) (hi + k) = true ->
  eval_add_in_ty ty x k = x + k.
Proof.
  intros ty x k lo hi Hx Hfit.
  destruct ty; simpl in *; try reflexivity;
    apply andb_prop in Hfit as [H1 H2];
    apply Z.leb_le in H1; apply Z.leb_le in H2.
  - apply Z.mod_small. lia.
  - rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Theorem select_body_ty_exact : forall lo hi x k,
  lo <= x <= hi ->
  eval_add_in_ty (select_body_ty lo hi k) x k = x + k.
Proof.
  intros lo hi x k Hx. unfold select_body_ty.
  destruct (ty_fits TyU32 (lo + k) (hi + k)) eqn:Hu;
    [eapply eval_add_in_ty_exact; eauto |].
  destruct (ty_fits TyI32 (lo + k) (hi + k)) eqn:Hi;
    [eapply eval_add_in_ty_exact; eauto |].
  destruct (ty_fits TyI64 (lo + k) (hi + k)) eqn:Hl;
    [eapply eval_add_in_ty_exact; eauto |].
  reflexivity.
Qed.

Theorem logic_fn_memo_verified_sound : forall t1 lo1 hi1 t2 lo2 hi2 x k bound,
  lo2 <= x <= hi2 ->
  eval_pred_add_lt (logic_fn_body_ty_verified t1 lo1 hi1 t2 lo2 hi2 k) x k bound =
  spec_pred_add_lt x k bound.
Proof.
  intros t1 lo1 hi1 t2 lo2 hi2 x k bound Hx.
  unfold logic_fn_body_ty_verified, eval_pred_add_lt, spec_pred_add_lt.
  destruct (c_arith_ty_eqb t1 t2 && (lo1 =? lo2) && (hi1 =? hi2)) eqn:Heq.
  - apply andb_prop in Heq as [Heq Hhi].
    apply andb_prop in Heq as [_ Hlo].
    apply Z.eqb_eq in Hlo. apply Z.eqb_eq in Hhi. subst.
    rewrite select_body_ty_exact by exact Hx. reflexivity.
  - rewrite select_body_ty_exact by exact Hx. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: Inductive predicate division inversion (#261)                  *)
(* ========================================================================= *)

(** Mathematical specification of [half_odd(n)]:
    [exists k, 0 <= k /\ k mod 2 = 1 /\ Z.quot k 2 = n]. *)
Definition spec_half_odd (n : Z) : Prop :=
  exists k, 0 <= k /\ Z.rem k 2 = 1 /\ Z.quot k 2 = n.

Definition spec_half_odd_b (n : Z) : bool :=
  0 <=? n.

Theorem spec_half_odd_dec : forall n,
  spec_half_odd n <-> spec_half_odd_b n = true.
Proof.
  intros n. unfold spec_half_odd, spec_half_odd_b.
  rewrite Z.leb_le. split.
  - intros [k [Hk [_ Hq]]].
    rewrite <- Hq. apply Z.quot_pos; lia.
  - intros Hn. exists (2 * n + 1). repeat split; try lia.
    + rewrite Z.rem_eq by lia.
      assert (Hqm : Z.quot (2 * n + 1) 2 = n).
      { symmetry. apply Z.quot_unique with 1; lia. }
      rewrite Hqm. lia.
    + symmetry. apply Z.quot_unique with 1; lia.
Qed.

(** Mode inversion for conclusion argument [k op c == formal] in [Complete] mode:
    only injective operations ([Plus], [Minus]) admit a unique substitution. *)
Inductive inv_op : Type :=
  | InvAdd
  | InvSub
  | InvDiv.

Definition mode_invert_complete_verified (op : inv_op) (formal c : Z) : option Z :=
  match op with
  | InvAdd => Some (formal - c)
  | InvSub => Some (formal + c)
  | InvDiv => None
  end.

(** Upstream [inductive.ml:293-296]: unsoundly inverts [k / c == formal] as
    [Some (formal * c)] in [Complete] mode. *)
Definition mode_invert_complete_upstream (op : inv_op) (formal c : Z) : option Z :=
  match op with
  | InvAdd => Some (formal - c)
  | InvSub => Some (formal + c)
  | InvDiv => Some (formal * c)
  end.

Definition eval_inv_op (op : inv_op) (k c : Z) : Z :=
  match op with
  | InvAdd => k + c
  | InvSub => k - c
  | InvDiv => Z.quot k c
  end.

(** Complete-mode inversion is sound only when the single candidate [k0]
    captures every solution [k] of [eval_inv_op op k c = formal]. *)
Definition complete_inversion_sound
    (inv : inv_op -> Z -> Z -> option Z) : Prop :=
  forall op formal c k0,
    c > 0 ->
    inv op formal c = Some k0 ->
    forall k, eval_inv_op op k c = formal -> k = k0.

Theorem mode_invert_complete_verified_sound :
  complete_inversion_sound mode_invert_complete_verified.
Proof.
  intros op formal c k0 Hc Hinv k Hev.
  destruct op; simpl in *; try discriminate; injection Hinv as <-; lia.
Qed.

(** Upstream compiled [half_odd(n)] using [k := n * 2]. *)
Definition half_odd_upstream (n : Z) : bool :=
  let k := n * 2 in
  (0 <=? k) && (Z.rem k 2 =? 1) && (Z.quot k 2 =? n).

Theorem half_odd_upstream_always_false : forall n,
  half_odd_upstream n = false.
Proof.
  intros n. unfold half_odd_upstream.
  assert (Hr : Z.rem (n * 2) 2 = 0).
  { rewrite Z.rem_eq by lia.
    rewrite Z.quot_mul by lia. lia. }
  rewrite Hr. simpl. rewrite andb_false_r. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: Inductive constructor evaluation order (#262)                  *)
(* ========================================================================= *)

Inductive eval_res : Type :=
  | RTrue
  | RFalse
  | RRteDiv0.

(** Evaluate constructor [case c1: 10 / x == 2 ==> P(x, 1)] at [(x, tag)]:
    - Verified: check conclusion pattern [tag == 1] FIRST, then hypothesis [10 / x == 2].
    - Upstream ([inductive.ml:508-517]): [flush_conds] folds [(!eqs @ conds)] with
      [fold_right], placing hypothesis [10 / x == 2] BEFORE [tag == 1]. *)
Definition eval_ctor_verified (x tag : Z) : eval_res :=
  if Z.eqb tag 1 then
    if Z.eqb x 0 then RRteDiv0
    else if Z.eqb (Z.quot 10 x) 2 then RTrue else RFalse
  else RFalse.

Definition eval_ctor_upstream (x tag : Z) : eval_res :=
  if Z.eqb x 0 then RRteDiv0
  else if Z.eqb (Z.quot 10 x) 2 then
    if Z.eqb tag 1 then RTrue else RFalse
  else RFalse.

Theorem eval_ctor_verified_nonmatching_tag_safe : forall x tag,
  tag <> 1 -> eval_ctor_verified x tag = RFalse.
Proof.
  intros x tag Hne. unfold eval_ctor_verified.
  destruct (Z.eqb_spec tag 1); [contradiction | reflexivity].
Qed.

Theorem eval_ctor_verified_agrees_when_nonzero : forall x tag,
  x <> 0 -> eval_ctor_verified x tag = eval_ctor_upstream x tag.
Proof.
  intros x tag Hnz. unfold eval_ctor_verified, eval_ctor_upstream.
  destruct (Z.eqb_spec x 0); [contradiction |].
  destruct (Z.eqb tag 1), (Z.eqb (Z.quot 10 x) 2); reflexivity.
Qed.

(* ========================================================================= *)
(* Section 4: Logic_normalizer traversal over global logic functions (#263)  *)
(* ========================================================================= *)

Inductive lterm : Type :=
  | LTConst (z : Z)
  | LTNumof (lo hi : Z)
  | LTSum (lo hi : Z)
  | LTCall (fid : nat).

Definition has_numof (t : lterm) : bool :=
  match t with
  | LTNumof _ _ => true
  | _ => false
  end.

Definition normalize_lterm (t : lterm) : lterm :=
  match t with
  | LTNumof lo hi => LTSum lo hi
  | other => other
  end.

Record logic_prog := mk_logic_prog {
  lp_funs : list (nat * lterm);
  lp_annots : list lterm
}.

Definition prog_has_numof (p : logic_prog) : bool :=
  existsb (fun kv => has_numof (snd kv)) (lp_funs p) ||
  existsb has_numof (lp_annots p).

(** Verified normalizer rewrites both [lp_annots] and global [lp_funs]. *)
Definition normalize_prog_verified (p : logic_prog) : logic_prog :=
  mk_logic_prog
    (map (fun kv => (fst kv, normalize_lterm (snd kv))) (lp_funs p))
    (map normalize_lterm (lp_annots p)).

(** Upstream [logic_normalizer.ml:295]: [vannotation _ = Cil.SkipChildren]
    normalizes [lp_annots] while leaving [lp_funs] untouched. *)
Definition normalize_prog_upstream (p : logic_prog) : logic_prog :=
  mk_logic_prog (lp_funs p) (map normalize_lterm (lp_annots p)).

Lemma normalize_lterm_no_numof : forall t, has_numof (normalize_lterm t) = false.
Proof. intros [| | |]; reflexivity. Qed.

Theorem normalize_prog_verified_eliminates_numof : forall p,
  prog_has_numof (normalize_prog_verified p) = false.
Proof.
  intros [fs anns]. unfold prog_has_numof, normalize_prog_verified. simpl.
  apply orb_false_intro.
  - induction fs as [|[k t] tl IH]; simpl; [reflexivity |].
    rewrite normalize_lterm_no_numof. exact IH.
  - induction anns as [|t tl IH]; simpl; [reflexivity |].
    rewrite normalize_lterm_no_numof. exact IH.
Qed.

(* ========================================================================= *)
(* Section 5: Logic_array element comparison typing under Gmp_only (#264)    *)
(* ========================================================================= *)

(** Models [logic_array.ml:178-186] + [typing.ml:54,81]:
    Comparing two C arrays of element types [(t1, t2)] produces a C call whose
    argument types [(arg1_ty, arg2_ty)] must match the comparison operator type
    [cmp_ty]. Under [gmp_only = true]:
    - Verified: compares C ints directly when [t1 = t2], or converts operands to
      [TyGmp] when [cmp_ty = TyGmp].
    - Upstream: physical inequality of freshly allocated [C_integer IInt] values
      yields [cmp_ty = TyGmp] while passing raw unconverted [TyI32] operands. *)
Definition array_cmp_plan := (c_arith_ty * c_arith_ty * c_arith_ty)%type.

Definition array_cmp_type_safe (plan : array_cmp_plan) : bool :=
  let '(cmp_ty, a1, a2) := plan in
  c_arith_ty_eqb cmp_ty a1 && c_arith_ty_eqb cmp_ty a2.

Definition array_cmp_plan_verified
    (gmp_only : bool) (t1 t2 : c_arith_ty) : array_cmp_plan :=
  if gmp_only then (TyGmp, TyGmp, TyGmp)
  else if c_arith_ty_eqb t1 t2 then (t1, t1, t1)
  else (TyI64, TyI64, TyI64).

Definition array_cmp_plan_upstream
    (gmp_only : bool) (t1 t2 : c_arith_ty) : array_cmp_plan :=
  if gmp_only then (TyGmp, t1, t2)
  else if c_arith_ty_eqb t1 t2 then (t1, t1, t1)
  else (TyI64, TyI64, TyI64).

Lemma c_arith_ty_eqb_refl : forall t, c_arith_ty_eqb t t = true.
Proof. intros []; reflexivity. Qed.

Theorem array_cmp_plan_verified_safe : forall gmp_only t1 t2,
  array_cmp_type_safe (array_cmp_plan_verified gmp_only t1 t2) = true.
Proof.
  intros [] t1 t2; unfold array_cmp_plan_verified, array_cmp_type_safe; simpl.
  - reflexivity.
  - destruct (c_arith_ty_eqb t1 t2); simpl; try rewrite c_arith_ty_eqb_refl; reflexivity.
Qed.

(* ========================================================================= *)
(* Section 6: Interlang optimization & Coerce preservation (#265)            *)
(* ========================================================================= *)

Inductive il_exp : Type :=
  | ILConst (ty : c_arith_ty) (v : Z)
  | ILVar (ty : c_arith_ty) (v : Z)
  | ILCoerce (dst : c_arith_ty) (e : il_exp)
  | ILIf (c : il_exp) (e1 e2 : il_exp).

Fixpoint il_typeof (e : il_exp) : c_arith_ty :=
  match e with
  | ILConst ty _ => ty
  | ILVar ty _ => ty
  | ILCoerce dst _ => dst
  | ILIf _ e1 _ => il_typeof e1
  end.

Definition il_strip_coerce (e : il_exp) : il_exp :=
  match e with
  | ILCoerce _ inner => inner
  | other => other
  end.

(** Verified [ILIf] constant folding preserves any outer [Coerce] on the chosen
    branch; upstream [interlang.ml:284-309] strips [Coerce] via [under_coerce]. *)
Definition il_opt_verified (e : il_exp) : il_exp :=
  match e with
  | ILIf (ILConst _ c) e1 e2 => if Z.eqb c 0 then e2 else e1
  | other => other
  end.

Definition il_opt_upstream (e : il_exp) : il_exp :=
  match e with
  | ILIf (ILConst _ c) e1 e2 =>
    if Z.eqb c 0 then il_strip_coerce e2 else il_strip_coerce e1
  | other => other
  end.

(** C99 6.3.1.8 usual arithmetic conversion for equality [e1 == e2]:
    comparing [TyI32] with [TyU32] converts the signed [int] to [unsigned int]
    (modulo 2^32), whereas [TyI64] with [TyU32] widens both to signed 64-bit. *)
Fixpoint il_eval_raw (e : il_exp) : Z :=
  match e with
  | ILConst _ v => v
  | ILVar _ v => v
  | ILCoerce _ inner => il_eval_raw inner
  | ILIf c e1 e2 => if Z.eqb (il_eval_raw c) 0 then il_eval_raw e2 else il_eval_raw e1
  end.

Definition c_convert_pair (t1 t2 : c_arith_ty) (v1 v2 : Z) : Z * Z :=
  match t1, t2 with
  | TyI32, TyU32 => (v1 mod 4294967296, v2 mod 4294967296)
  | TyU32, TyI32 => (v1 mod 4294967296, v2 mod 4294967296)
  | _, _ => (v1, v2)
  end.

Definition il_eval_eq (e1 e2 : il_exp) : bool :=
  let '(v1, v2) := c_convert_pair (il_typeof e1) (il_typeof e2)
                                  (il_eval_raw e1) (il_eval_raw e2) in
  Z.eqb v1 v2.

Theorem il_opt_verified_preserves_type : forall c e1 e2,
  il_typeof e1 = il_typeof e2 ->
  il_typeof (il_opt_verified (ILIf (ILConst TyI32 c) e1 e2)) =
  il_typeof (ILIf (ILConst TyI32 c) e1 e2).
Proof.
  intros c e1 e2 Heq. simpl. destruct (Z.eqb c 0); [symmetry; exact Heq | reflexivity].
Qed.

Theorem il_opt_verified_preserves_eq : forall c e1 e2 rhs,
  il_typeof e1 = il_typeof e2 ->
  il_eval_eq (il_opt_verified (ILIf (ILConst TyI32 c) e1 e2)) rhs =
  il_eval_eq (ILIf (ILConst TyI32 c) e1 e2) rhs.
Proof.
  intros c e1 e2 rhs Heq. unfold il_eval_eq. simpl.
  destruct (Z.eqb c 0); [rewrite Heq |]; reflexivity.
Qed.
