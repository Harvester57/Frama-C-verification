(** * ApronTypes: core types, integer ranges, C99 semantics, and Apron ASTs
    for [ApronGlue_core].

    Models the integer type descriptors, overflow policies, C expression ASTs,
    Apron [Texpr1]/[Tcons1] expression and constraint ASTs, and their exact
    denotational semantics used across [ApronTranslate], [ApronDomain],
    [ApronGlueCompCertBridge], and [NegativeWitnesses]. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Variable identifiers, integer ranges, and overflow policy              *)
(** ------------------------------------------------------------------------- *)

Definition var_id : Type := Z.

(** Integer type descriptor, extending [Eval_typ.integer_range] with explicit
    [_Bool] tracking so C99 6.3.1.2 normalization is never conflated with
    modular arithmetic. *)
Record int_range : Type := mk_int_range {
  ir_bits : Z;
  ir_signed : bool;
  ir_is_bool : bool;
}.

Definition wf_range (r : int_range) : Prop :=
  (r.(ir_is_bool) = true -> r.(ir_signed) = false /\ r.(ir_bits) >= 1) /\
  (r.(ir_is_bool) = false -> r.(ir_bits) >= 1).

Record overflow_cfg : Type := mk_overflow_cfg {
  warn_signed_overflow : bool;
  warn_unsigned_overflow : bool;
}.

Definition default_overflow_cfg : overflow_cfg :=
  mk_overflow_cfg true false.

Definition overflow_forbidden (cfg : overflow_cfg) (r : int_range) : bool :=
  if r.(ir_is_bool) then false
  else if r.(ir_signed) then cfg.(warn_signed_overflow)
  else cfg.(warn_unsigned_overflow).

(** Concrete [(inf, sup, size)] bounds of an integer range, mirroring
    [Apron_domain.bounds_of_typ]. For [_Bool], the value domain is [{0, 1}]. *)
Definition range_inf (r : int_range) : Z :=
  if r.(ir_is_bool) then 0
  else if r.(ir_signed) then - (2 ^ (r.(ir_bits) - 1))
  else 0.

Definition range_sup (r : int_range) : Z :=
  if r.(ir_is_bool) then 1
  else if r.(ir_signed) then (2 ^ (r.(ir_bits) - 1)) - 1
  else (2 ^ r.(ir_bits)) - 1.

Definition range_size (r : int_range) : Z :=
  if r.(ir_is_bool) then 2
  else 2 ^ r.(ir_bits).

Definition in_range (r : int_range) (v : Z) : Prop :=
  range_inf r <= v <= range_sup r.

Definition in_range_b (r : int_range) (v : Z) : bool :=
  (range_inf r <=? v) && (v <=? range_sup r).

(** Exact inclusion check mirroring [Eval_typ.range_inclusion], refined for
    [_Bool] so [_Bool] fits in any non-bool range of width >= 2 (signed) or
    >= 1 (unsigned), and only [_Bool] fits in [_Bool]. *)
Definition range_inclusion (r1 r2 : int_range) : bool :=
  if r2.(ir_is_bool) then r1.(ir_is_bool)
  else if r1.(ir_is_bool) then
    if r2.(ir_signed) then 2 <=? r2.(ir_bits) else 1 <=? r2.(ir_bits)
  else
    match r1.(ir_signed), r2.(ir_signed) with
    | true, true | false, false => r1.(ir_bits) <=? r2.(ir_bits)
    | true, false => false
    | false, true => r1.(ir_bits) <=? r2.(ir_bits) - 1
    end.

(** C99 modular wraparound / [_Bool] normalization. *)
Definition c99_wrap (r : int_range) (v : Z) : Z :=
  if r.(ir_is_bool) then
    if Z.eqb v 0 then 0 else 1
  else
    let inf := range_inf r in
    let sz := range_size r in
    inf + Z.modulo (v - inf) sz.

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof.
  intros n Hn. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma pow2_succ : forall n, 0 <= n -> 2 ^ (n + 1) = 2 * 2 ^ n.
Proof.
  intros n Hn. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia.
Qed.

Lemma range_size_pos : forall r, wf_range r -> 0 < range_size r.
Proof.
  intros [b s ib] [Hb Hnb]. unfold range_size; simpl in *.
  destruct ib; [lia |].
  apply pow2_pos. specialize (Hnb eq_refl). lia.
Qed.

Lemma range_bounds_relation : forall r,
  wf_range r -> range_sup r = range_inf r + range_size r - 1.
Proof.
  intros [b s ib] [Hb Hnb]. unfold range_inf, range_sup, range_size; simpl in *.
  destruct ib; [lia |].
  specialize (Hnb eq_refl).
  destruct s; [| lia].
  replace b with ((b - 1) + 1) at 3 by lia.
  rewrite pow2_succ by lia. lia.
Qed.

Lemma pow2_mono : forall a b, 0 <= a -> a <= b -> 2 ^ a <= 2 ^ b.
Proof.
  intros a b Ha Hab. apply Z.pow_le_mono_r; lia.
Qed.

Theorem range_inclusion_sound : forall r1 r2 v,
  wf_range r1 -> wf_range r2 ->
  range_inclusion r1 r2 = true ->
  in_range r1 v -> in_range r2 v.
Proof.
  intros [b1 s1 ib1] [b2 s2 ib2] v [Hb1 Hnb1] [Hb2 Hnb2] Hinc Hin.
  unfold range_inclusion, in_range, range_inf, range_sup in *; simpl in *.
  destruct ib2.
  - destruct ib1; [exact Hin | discriminate].
  - specialize (Hnb2 eq_refl).
    destruct ib1.
    + destruct s2.
      * apply Z.leb_le in Hinc.
        assert (H1 : 1 <= 2 ^ (b2 - 1)).
        { change 1 with (2 ^ 0). apply pow2_mono; lia. }
        assert (H2 : 2 <= 2 ^ (b2 - 1)).
        { change 2 with (2 ^ 1). apply pow2_mono; lia. }
        lia.
      * apply Z.leb_le in Hinc.
        assert (H2 : 2 <= 2 ^ b2).
        { change 2 with (2 ^ 1). apply pow2_mono; lia. }
        lia.
    + specialize (Hnb1 eq_refl).
      destruct s1, s2; try discriminate; apply Z.leb_le in Hinc.
      * assert (Hp : 2 ^ (b1 - 1) <= 2 ^ (b2 - 1)) by (apply pow2_mono; lia).
        lia.
      * assert (Hp : 2 ^ b1 <= 2 ^ (b2 - 1)) by (apply pow2_mono; lia).
        assert (H0 : 0 < 2 ^ (b2 - 1)) by (apply pow2_pos; lia).
        lia.
      * assert (Hp : 2 ^ b1 <= 2 ^ b2) by (apply pow2_mono; lia).
        lia.
Qed.

Theorem c99_wrap_in_range : forall r v,
  wf_range r -> in_range r (c99_wrap r v).
Proof.
  intros r v Hwf. unfold in_range, c99_wrap.
  destruct r.(ir_is_bool) eqn:Hib.
  - unfold range_inf, range_sup; rewrite Hib.
    destruct (Z.eqb v 0); lia.
  - pose proof (range_size_pos r Hwf) as Hsz.
    pose proof (range_bounds_relation r Hwf) as Hrel.
    pose proof (Z.mod_pos_bound (v - range_inf r) (range_size r) Hsz) as Hmod.
    lia.
Qed.

Theorem c99_wrap_idempotent : forall r v,
  wf_range r -> in_range r v -> c99_wrap r v = v.
Proof.
  intros r v Hwf Hin. unfold c99_wrap, in_range in *.
  destruct r.(ir_is_bool) eqn:Hib.
  - unfold range_inf, range_sup in Hin; rewrite Hib in Hin.
    destruct (Z.eqb_spec v 0); lia.
  - pose proof (range_bounds_relation r Hwf) as Hrel.
    rewrite Z.mod_small by lia. lia.
Qed.

Theorem c99_wrap_shift : forall r v k,
  wf_range r -> r.(ir_is_bool) = false ->
  in_range r (v - k * range_size r) ->
  c99_wrap r v = v - k * range_size r.
Proof.
  intros r v k Hwf Hnb Hin.
  unfold c99_wrap, in_range in *. rewrite Hnb.
  pose proof (range_size_pos r Hwf) as Hsz.
  pose proof (range_bounds_relation r Hwf) as Hrel.
  replace (v - range_inf r) with ((v - k * range_size r - range_inf r) + k * range_size r) by lia.
  rewrite Z.mod_add by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma c99_wrap_mod_eq : forall r a,
  wf_range r -> r.(ir_is_bool) = false ->
  (c99_wrap r a) mod (range_size r) = a mod (range_size r).
Proof.
  intros r a Hwf Hnb.
  unfold c99_wrap; rewrite Hnb.
  rewrite Zplus_mod, Zmod_mod, <- Zplus_mod.
  f_equal; lia.
Qed.

Lemma c99_wrap_congruent_add : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a + c99_wrap r b) = c99_wrap r (a + b).
Proof.
  intros r a b Hwf Hnb.
  unfold c99_wrap at 1 4; rewrite Hnb. f_equal.
  rewrite Zminus_mod, Zplus_mod, !c99_wrap_mod_eq by assumption.
  rewrite <- Zplus_mod, <- Zminus_mod. reflexivity.
Qed.

Lemma c99_wrap_congruent_sub : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a - c99_wrap r b) = c99_wrap r (a - b).
Proof.
  intros r a b Hwf Hnb.
  unfold c99_wrap at 1 4; rewrite Hnb. f_equal.
  rewrite Zminus_mod.
  rewrite (Zminus_mod (c99_wrap r a) (c99_wrap r b)).
  rewrite !c99_wrap_mod_eq by assumption.
  rewrite <- (Zminus_mod a b), <- Zminus_mod. reflexivity.
Qed.

Lemma c99_wrap_congruent_mul : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a * c99_wrap r b) = c99_wrap r (a * b).
Proof.
  intros r a b Hwf Hnb.
  unfold c99_wrap at 1 4; rewrite Hnb. f_equal.
  rewrite Zminus_mod, Zmult_mod, !c99_wrap_mod_eq by assumption.
  rewrite <- Zmult_mod, <- Zminus_mod. reflexivity.
Qed.

Lemma c99_wrap_congruent_neg : forall r a,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (- c99_wrap r a) = c99_wrap r (- a).
Proof.
  intros r a Hwf Hnb.
  unfold c99_wrap at 1 3; rewrite Hnb. f_equal.
  replace (- c99_wrap r a - range_inf r) with (0 - c99_wrap r a - range_inf r) by lia.
  replace (- a - range_inf r) with (0 - a - range_inf r) by lia.
  rewrite Zminus_mod, (Zminus_mod 0 (c99_wrap r a)), c99_wrap_mod_eq by assumption.
  rewrite <- (Zminus_mod 0 a), <- Zminus_mod. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Apron Intervals, Texpr1, Tcons1 ASTs and denotational semantics        *)
(** ------------------------------------------------------------------------- *)

Inductive apron_itv : Type :=
| AItvBot : apron_itv
| AItv : option Z -> option Z -> apron_itv.

Definition aitv_top : apron_itv := AItv None None.

Definition aitv_is_bottom (i : apron_itv) : bool :=
  match i with
  | AItvBot => true
  | AItv (Some lo) (Some hi) => hi <? lo
  | AItv _ _ => false
  end.

Definition aitv_is_top (i : apron_itv) : bool :=
  match i with
  | AItv None None => true
  | _ => false
  end.

Definition aitv_of_bounds (lo hi : option Z) : apron_itv :=
  match lo, hi with
  | Some l, Some h => if h <? l then AItvBot else AItv (Some l) (Some h)
  | _, _ => AItv lo hi
  end.

Definition aitv_singleton (v : Z) : apron_itv :=
  AItv (Some v) (Some v).

Definition gamma_aitv (i : apron_itv) (v : Z) : Prop :=
  match i with
  | AItvBot => False
  | AItv lo hi => IvalSpec.bound_le lo v /\ IvalSpec.bound_ge hi v
  end.

Lemma aitv_top_gamma : forall v, gamma_aitv aitv_top v.
Proof. intros v. split; exact I. Qed.

Lemma aitv_of_bounds_gamma : forall lo hi v,
  IvalSpec.bound_le lo v -> IvalSpec.bound_ge hi v -> gamma_aitv (aitv_of_bounds lo hi) v.
Proof.
  intros lo hi v Hlo Hhi. unfold aitv_of_bounds, IvalSpec.bound_le, IvalSpec.bound_ge in *.
  destruct lo as [l|], hi as [h|]; simpl in *; try (split; assumption).
  destruct (Z.ltb_spec h l); [lia | split; simpl; lia].
Qed.

Lemma aitv_is_bottom_sound : forall i v,
  aitv_is_bottom i = true -> ~ gamma_aitv i v.
Proof.
  intros i v Hb Hg. destruct i as [|lo hi]; simpl in *; [exact Hg |].
  destruct lo as [l|], hi as [h|]; try discriminate.
  apply Z.ltb_lt in Hb. destruct Hg as [H1 H2].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in H1, H2; lia.
Qed.

Inductive apron_unop : Type :=
| AUNeg : apron_unop.

Inductive apron_binop : Type :=
| ABAdd : apron_binop
| ABSub : apron_binop
| ABMul : apron_binop
| ABDiv : apron_binop
| ABMod : apron_binop.

Inductive apron_rel : Type :=
| AREq : apron_rel
| ARDiseq : apron_rel
| ARSupeq : apron_rel
| ARSup : apron_rel.

Inductive apron_texpr : Type :=
| ATCst : Z -> apron_texpr
| ATItv : apron_itv -> apron_texpr
| ATVar : var_id -> apron_texpr
| ATUnop : apron_unop -> apron_texpr -> apron_texpr
| ATBinop : apron_binop -> apron_texpr -> apron_texpr -> apron_texpr.

Record apron_tcons : Type := mk_apron_tcons {
  tc_expr : apron_texpr;
  tc_rel : apron_rel;
}.

(** Concrete relational denotation of [apron_texpr].
    - [ATCst c] denotes [{c}].
    - [ATItv iv] denotes [{v | gamma_aitv iv v}].
    - [ATVar x] denotes [{rho x}].
    - [ABAdd/ABSub/ABMul] denote exact mathematical integer arithmetic.
    - [ABDiv] with [Texpr1.Int, Texpr1.Rnd] denotes any integer rounding
      direction of [v1 / v2] (specifically enclosing C99 [Z.quot v1 v2]
      and mathematical [Z.div v1 v2], and arbitrary Z if [v2 = 0]).
    - [ABMod] with [Texpr1.Int, Texpr1.Rnd] encloses C99 [Z.rem v1 v2]. *)
Inductive eval_texpr (rho : var_id -> Z) : apron_texpr -> Z -> Prop :=
| ET_Cst : forall c, eval_texpr rho (ATCst c) c
| ET_Itv : forall iv v, gamma_aitv iv v -> eval_texpr rho (ATItv iv) v
| ET_Var : forall x, eval_texpr rho (ATVar x) (rho x)
| ET_Neg : forall e v, eval_texpr rho e v -> eval_texpr rho (ATUnop AUNeg e) (- v)
| ET_Add : forall e1 e2 v1 v2,
    eval_texpr rho e1 v1 -> eval_texpr rho e2 v2 ->
    eval_texpr rho (ATBinop ABAdd e1 e2) (v1 + v2)
| ET_Sub : forall e1 e2 v1 v2,
    eval_texpr rho e1 v1 -> eval_texpr rho e2 v2 ->
    eval_texpr rho (ATBinop ABSub e1 e2) (v1 - v2)
| ET_Mul : forall e1 e2 v1 v2,
    eval_texpr rho e1 v1 -> eval_texpr rho e2 v2 ->
    eval_texpr rho (ATBinop ABMul e1 e2) (v1 * v2)
| ET_Div : forall e1 e2 v1 v2 q,
    eval_texpr rho e1 v1 -> eval_texpr rho e2 v2 ->
    v2 <> 0 ->
    (q = Z.quot v1 v2 \/ q = Z.div v1 v2) ->
    eval_texpr rho (ATBinop ABDiv e1 e2) q
| ET_Mod : forall e1 e2 v1 v2 r,
    eval_texpr rho e1 v1 -> eval_texpr rho e2 v2 ->
    v2 <> 0 ->
    r = Z.rem v1 v2 ->
    eval_texpr rho (ATBinop ABMod e1 e2) r.

Definition eval_apron_rel (op : apron_rel) (v : Z) : Prop :=
  match op with
  | AREq => v = 0
  | ARDiseq => v <> 0
  | ARSupeq => v >= 0
  | ARSup => v > 0
  end.

Definition eval_tcons (rho : var_id -> Z) (c : apron_tcons) : Prop :=
  exists v, eval_texpr rho c.(tc_expr) v /\ eval_apron_rel c.(tc_rel) v.

(** ------------------------------------------------------------------------- *)
(** 3. C Expression AST and Concrete C99 Semantics                            *)
(** ------------------------------------------------------------------------- *)

Inductive c_typ : Type :=
| CTInt : int_range -> c_typ
| CTFloat : c_typ
| CTPtr : c_typ
| CTStruct : c_typ.

Definition is_integral_typ (t : c_typ) : bool :=
  match t with
  | CTInt _ => true
  | _ => false
  end.

Inductive c_lval : Type :=
| LVVar : var_id -> int_range -> c_lval
| LVVolatile : var_id -> int_range -> c_lval
| LVBitfield : var_id -> int_range -> c_lval
| LVMem : c_typ -> c_lval.

Inductive c_unop : Type :=
| CUNeg : c_unop
| CUBNot : c_unop
| CULNot : c_unop.

Inductive c_binop : Type :=
| CBPlus : c_binop
| CBMinus : c_binop
| CBMult : c_binop
| CBDiv : c_binop
| CBMod : c_binop
| CBShl : c_binop
| CBShr : c_binop
| CBBAnd : c_binop
| CBBOr : c_binop
| CBBXor : c_binop.

Inductive c_rel : Type :=
| CRLe : c_rel
| CRLt : c_rel
| CRGe : c_rel
| CRGt : c_rel
| CREq : c_rel
| CRNe : c_rel.

Definition opposite_c_rel (r : c_rel) : c_rel :=
  match r with
  | CRLe => CRGt
  | CRLt => CRGe
  | CRGe => CRLt
  | CRGt => CRLe
  | CREq => CRNe
  | CRNe => CREq
  end.

Definition eval_c_rel (r : c_rel) (x y : Z) : Prop :=
  match r with
  | CRLe => x <= y
  | CRLt => x < y
  | CRGe => x >= y
  | CRGt => x > y
  | CREq => x = y
  | CRNe => x <> y
  end.

Theorem opposite_c_rel_spec : forall r x y,
  eval_c_rel (opposite_c_rel r) x y <-> ~ eval_c_rel r x y.
Proof.
  intros r x y; destruct r; simpl; lia.
Qed.

Inductive c_exp : Type :=
| CEConst : Z -> int_range -> c_exp
| CELval : c_lval -> c_exp
| CEUnop : c_unop -> c_exp -> int_range -> c_exp
| CEBinop : c_binop -> c_exp -> c_exp -> int_range -> c_exp
| CECmp : c_rel -> c_exp -> c_exp -> int_range -> c_exp
| CECast : c_typ -> c_exp -> c_exp
| CEAddrOf : var_id -> c_exp
| CEFloat : c_exp.

Definition c_exp_typ (e : c_exp) : c_typ :=
  match e with
  | CEConst _ r => CTInt r
  | CELval (LVVar _ r) => CTInt r
  | CELval (LVVolatile _ r) => CTInt r
  | CELval (LVBitfield _ r) => CTInt r
  | CELval (LVMem t) => t
  | CEUnop _ _ r => CTInt r
  | CEBinop _ _ _ r => CTInt r
  | CECmp _ _ _ r => CTInt r
  | CECast t _ => t
  | CEAddrOf _ => CTPtr
  | CEFloat => CTFloat
  end.

(** Helper applying C99 overflow policy to an arithmetic result [raw] at type
    [r]: if [overflow_forbidden cfg r] is true, [raw] must lie in [in_range r]
    (otherwise UB); if false, [raw] wraps via [c99_wrap r raw]. *)
Definition c99_apply_result (cfg : overflow_cfg) (r : int_range) (raw res : Z) : Prop :=
  if overflow_forbidden cfg r then
    in_range r raw /\ res = raw
  else
    res = c99_wrap r raw.

(** Expressions whose concrete value is supplied by the external evaluation
    environment (volatile reads, bitfields, pointer dereferences, bitwise
    operations, float-to-int casts, address expressions). *)
Definition is_ext_cexp (e : c_exp) : bool :=
  match e with
  | CELval (LVVolatile _ _) => true
  | CELval (LVBitfield _ _) => true
  | CELval (LVMem _) => true
  | CEUnop CUBNot _ _ => true
  | CEBinop (CBShl | CBShr | CBBAnd | CBBOr | CBBXor) _ _ _ => true
  | CECast (CTInt _) e1 => negb (is_integral_typ (c_exp_typ e1))
  | CEAddrOf _ => true
  | CEFloat => true
  | _ => false
  end.

(** Concrete C99 integer expression semantics, parameterized over an abstract
    environment [rho] for tracked non-volatile scalar variables and an external
    value map [ext_val] for out-of-scope leaf expressions (volatile/bitfield/
    pointer dereferences/bitwise/float casts). *)
Inductive eval_cexp (cfg : overflow_cfg) (rho : var_id -> Z)
    (ext_val : c_exp -> Z -> Prop) : c_exp -> Z -> Prop :=
| EC_Const : forall c r,
    in_range r c ->
    eval_cexp cfg rho ext_val (CEConst c r) c
| EC_Var : forall x r,
    in_range r (rho x) ->
    eval_cexp cfg rho ext_val (CELval (LVVar x r)) (rho x)
| EC_Ext : forall e v,
    is_ext_cexp e = true ->
    ext_val e v ->
    eval_cexp cfg rho ext_val e v
| EC_Neg : forall e r v1 res,
    c_exp_typ e = CTInt r ->
    eval_cexp cfg rho ext_val e v1 ->
    c99_apply_result cfg r (- v1) res ->
    eval_cexp cfg rho ext_val (CEUnop CUNeg e r) res
| EC_LNot : forall e r v1 res,
    eval_cexp cfg rho ext_val e v1 ->
    res = (if Z.eqb v1 0 then 1 else 0) ->
    eval_cexp cfg rho ext_val (CEUnop CULNot e r) res
| EC_Plus : forall e1 e2 r v1 v2 res,
    c_exp_typ e1 = CTInt r -> c_exp_typ e2 = CTInt r ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    c99_apply_result cfg r (v1 + v2) res ->
    eval_cexp cfg rho ext_val (CEBinop CBPlus e1 e2 r) res
| EC_Minus : forall e1 e2 r v1 v2 res,
    c_exp_typ e1 = CTInt r -> c_exp_typ e2 = CTInt r ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    c99_apply_result cfg r (v1 - v2) res ->
    eval_cexp cfg rho ext_val (CEBinop CBMinus e1 e2 r) res
| EC_Mult : forall e1 e2 r v1 v2 res,
    c_exp_typ e1 = CTInt r -> c_exp_typ e2 = CTInt r ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    c99_apply_result cfg r (v1 * v2) res ->
    eval_cexp cfg rho ext_val (CEBinop CBMult e1 e2 r) res
| EC_Div : forall e1 e2 r v1 v2 res,
    c_exp_typ e1 = CTInt r -> c_exp_typ e2 = CTInt r ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    v2 <> 0 ->
    c99_apply_result cfg r (Z.quot v1 v2) res ->
    eval_cexp cfg rho ext_val (CEBinop CBDiv e1 e2 r) res
| EC_Mod : forall e1 e2 r v1 v2 res,
    c_exp_typ e1 = CTInt r -> c_exp_typ e2 = CTInt r ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    v2 <> 0 ->
    c99_apply_result cfg r (Z.rem v1 v2) res ->
    eval_cexp cfg rho ext_val (CEBinop CBMod e1 e2 r) res
| EC_Cmp : forall op e1 e2 rc r_out v1 v2 res,
    c_exp_typ e1 = CTInt rc -> c_exp_typ e2 = CTInt rc ->
    eval_cexp cfg rho ext_val e1 v1 ->
    eval_cexp cfg rho ext_val e2 v2 ->
    ((eval_c_rel op v1 v2 /\ res = 1) \/ (~ eval_c_rel op v1 v2 /\ res = 0)) ->
    eval_cexp cfg rho ext_val (CECmp op e1 e2 r_out) res
| EC_Cast : forall dst e v1,
    eval_cexp cfg rho ext_val e v1 ->
    eval_cexp cfg rho ext_val (CECast (CTInt dst) e) (c99_wrap dst v1).

(** Standard C integer range presets. *)
Definition range_bool : int_range := mk_int_range 1 false true.
Definition range_u8 : int_range := mk_int_range 8 false false.
Definition range_s8 : int_range := mk_int_range 8 true false.
Definition range_s32 : int_range := mk_int_range 32 true false.
Definition range_u32 : int_range := mk_int_range 32 false false.
Definition range_s64 : int_range := mk_int_range 64 true false.
Definition range_u64 : int_range := mk_int_range 64 false false.

Lemma wf_range_presets :
  wf_range range_bool /\ wf_range range_u8 /\ wf_range range_s8 /\
  wf_range range_s32 /\ wf_range range_u32 /\ wf_range range_s64 /\ wf_range range_u64.
Proof.
  unfold wf_range, range_bool, range_u8, range_s8, range_s32, range_u32, range_s64, range_u64.
  repeat split; simpl; intros; try discriminate; try (split; [reflexivity | lia]); lia.
Qed.

(** Helper: integer range well-formedness on all subexpressions of a [c_exp]. *)
Fixpoint wf_cexp (e : c_exp) : Prop :=
  match e with
  | CEConst _ r => wf_range r
  | CELval (LVVar _ r) => wf_range r
  | CELval (LVVolatile _ r) => wf_range r
  | CELval (LVBitfield _ r) => wf_range r
  | CELval (LVMem (CTInt r)) => wf_range r
  | CELval (LVMem _) => True
  | CEUnop CULNot e1 r => wf_range r /\ in_range r 0 /\ in_range r 1 /\ wf_cexp e1
  | CEUnop _ e1 r => wf_range r /\ wf_cexp e1
  | CEBinop _ e1 e2 r => wf_range r /\ wf_cexp e1 /\ wf_cexp e2
  | CECmp _ e1 e2 r => wf_range r /\ in_range r 0 /\ in_range r 1 /\ wf_cexp e1 /\ wf_cexp e2
  | CECast (CTInt r) e1 => wf_range r /\ wf_cexp e1
  | CECast _ e1 => wf_cexp e1
  | CEAddrOf _ => True
  | CEFloat => True
  end.
