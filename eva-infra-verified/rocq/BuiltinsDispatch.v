(** * BuiltinsDispatch: formal model of [builtins.ml], [builtins_misc.ml],
    and [Frama_C_abstract_cardinal/min/max] ([builtins_split.ml]).

    Verifies:
    - [builtins.ml]:
      - [inconsistent_builtin_typ] unrolling function-type typedefs (fixing
        the [Assert_failure] at [builtins.ml:164], #152);
      - [compute_arguments] checking extra-argument arity for non-variadic
        builtins on weakly compatible function pointers (fixing spurious
        abort, #152);
      - [process_result] preserving [post_clob] ([Locals_scoping.clobbered_set])
        for [Result] builtins (fixing missed escaping/dangling alarms, #151)
        and filtering bottom states from [States];
    - [builtins_misc.ml]:
      - [frama_c_assert] checking scalar type and [V.bottom] (fixing
        [Self.fatal] crash on structs containing zero and silent false-true
        on uninitialized structs, #153);
    - [builtins_split.ml]:
      - Total [frama_c_abstract_cardinal], [frama_c_abstract_min], and
        [frama_c_abstract_max] over intervals, top, floats, and pointers. *)

From Stdlib Require Import ZArith List Bool Lia.
From EvaInfraVerified Require Import EvaAstSpec EvalTypWiden.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [builtins.ml] prototype checking and extra-argument dispatch   *)
(** ========================================================================= *)

Record builtin_sig : Type := mk_builtin_sig {
  bs_ret_id : Z;
  bs_arity : Z;
  bs_variadic : bool;
}.

(** Upstream [inconsistent_builtin_typ] ([builtins.ml:153-164]):
    matches [.tnode] without unrolling [CTNamed], hitting [assert false]
    (modeled as [None]) on function-type typedefs (#152), and ignores
    [is_variadic]. *)
Definition inconsistent_builtin_typ_upstream (fn_typ : ctyp) (expected : builtin_sig)
  : option bool :=
  match fn_typ with
  | CTFun ret_id arity _ =>
    Some (negb (Z.eqb ret_id (bs_ret_id expected) && Z.eqb arity (bs_arity expected)))
  | _ => None (* models [assert false] at builtins.ml:164 *)
  end.

(** Verified [inconsistent_builtin_typ]: unrolls [CTNamed] and checks
    return type, arity, and variadic flag. *)
Definition inconsistent_builtin_typ (fn_typ : ctyp) (expected : builtin_sig) : bool :=
  match unroll_typ fn_typ with
  | CTFun ret_id arity is_var =>
    negb (Z.eqb ret_id (bs_ret_id expected) &&
          Z.eqb arity (bs_arity expected) &&
          Bool.eqb is_var (bs_variadic expected))
  | _ => true
  end.

Theorem inconsistent_builtin_typ_typedef_match : forall tid q r n v,
  inconsistent_builtin_typ (CTNamed tid (CTFun r n v) q) (mk_builtin_sig r n v) = false.
Proof.
  intros tid q r n v.
  unfold inconsistent_builtin_typ; simpl.
  rewrite !Z.eqb_refl, Bool.eqb_reflx; reflexivity.
Qed.

Theorem inconsistent_builtin_typ_rejects_non_fun : forall t s,
  is_fun_typ t = false ->
  inconsistent_builtin_typ t s = true.
Proof.
  intros t s Hnf.
  unfold inconsistent_builtin_typ, is_fun_typ in *.
  destruct (unroll_typ t); try discriminate; reflexivity.
Qed.

(** [compute_arguments] extra-argument handling ([builtins.ml:248-256, 297-300]):
    upstream appends [call.rest] even on non-variadic builtins, aborting Eva
    with [Invalid_nb_of_args] when called via a weakly compatible function
    pointer (#152).  Verified dispatch passes only the declared formal
    arguments to non-variadic builtins (or rejects the override cleanly). *)
Inductive dispatch_outcome (A : Type) : Type :=
| DOk (v : A)
| DAbortInvalidArgs (expected found : Z).

Arguments DOk {A} _.
Arguments DAbortInvalidArgs {A} _ _.

Definition dispatch_args_upstream (expected_arity : Z) (is_variadic : bool)
  (formal_args rest_args : list Z) : dispatch_outcome (list Z) :=
  let all := formal_args ++ rest_args in
  let found := Z.of_nat (length all) in
  if is_variadic || Z.eqb found expected_arity
  then DOk all
  else DAbortInvalidArgs expected_arity found.

Definition dispatch_args (expected_arity : Z) (is_variadic : bool)
  (formal_args rest_args : list Z) : dispatch_outcome (list Z) :=
  let used := if is_variadic then formal_args ++ rest_args else formal_args in
  let found := Z.of_nat (length used) in
  if is_variadic || Z.eqb found expected_arity
  then DOk used
  else DAbortInvalidArgs expected_arity found.

Theorem dispatch_args_ignores_extra_on_non_variadic : forall formals rest,
  dispatch_args (Z.of_nat (length formals)) false formals rest = DOk formals.
Proof.
  intros formals rest.
  unfold dispatch_args; simpl.
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: [builtins.ml] [process_result] clobbered-set & bottom filter   *)
(** ========================================================================= *)

Record cval_state : Type := mk_cval_state {
  cs_reachable : bool;
  cs_ret_val : option Z;
  cs_clobbered : list Z; (* bases that may contain local addresses *)
}.

Inductive builtin_call_result : Type :=
| BStates (states : list cval_state)
| BResult (vals : list Z)
| BFull (pairs : list (option Z * cval_state)) (extra_clob : list Z).

(** Upstream [process_result] ([builtins.ml:259-281]):
    - For [BResult], resets [clob] to [[]] instead of preserving [post_clob] (#151);
    - For [BStates], does not filter unreachable ([cs_reachable = false]) states. *)
Definition process_result_upstream (post : cval_state) (res : builtin_call_result)
  : list cval_state :=
  match res with
  | BStates ss => map (fun s => mk_cval_state (cs_reachable s) (cs_ret_val s) []) ss
  | BResult vs => map (fun v => mk_cval_state (cs_reachable post) (Some v) []) vs
  | BFull ps eclob =>
    flat_map (fun '(rv, s) =>
      if cs_reachable s
      then [mk_cval_state true rv (eclob ++ cs_clobbered s)]
      else []) ps
  end.

(** Verified [process_result]:
    - Preserves [cs_clobbered post] on [BResult] (so escaping locals written
      by the specification's [assigns] clause are tracked by [Locals_scoping]);
    - Filters unreachable states across all three constructors. *)
Definition process_result (post : cval_state) (res : builtin_call_result)
  : list cval_state :=
  match res with
  | BStates ss => filter cs_reachable ss
  | BResult vs =>
    if cs_reachable post
    then map (fun v => mk_cval_state true (Some v) (cs_clobbered post)) vs
    else []
  | BFull ps eclob =>
    flat_map (fun '(rv, s) =>
      if cs_reachable s
      then [mk_cval_state true rv (eclob ++ cs_clobbered s)]
      else []) ps
  end.

Theorem process_result_preserves_clobbered : forall post vs s b,
  In b (cs_clobbered post) ->
  In s (process_result post (BResult vs)) ->
  In b (cs_clobbered s).
Proof.
  intros post vs s b Hb Hin.
  unfold process_result in Hin.
  destruct (cs_reachable post); [| inversion Hin].
  apply in_map_iff in Hin as [v [Heq _]].
  subst s; simpl; exact Hb.
Qed.

Theorem process_result_no_bottom_states : forall post res s,
  In s (process_result post res) ->
  cs_reachable s = true.
Proof.
  intros post res s Hin.
  destruct res; simpl in Hin.
  - apply filter_In in Hin as [_ Hr]; exact Hr.
  - destruct (cs_reachable post); [| inversion Hin].
    apply in_map_iff in Hin as [v [Heq _]]; subst s; reflexivity.
  - apply in_flat_map in Hin as [[rv st] [_ Hst]].
    destruct (cs_reachable st); [| inversion Hst].
    destruct Hst as [Heq | []]; subst s; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: [builtins_misc.ml] [Frama_C_assert] scalar & bottom checks     *)
(** ========================================================================= *)

Inductive assert_arg : Type :=
| AABottom
| AAZero
| AAMayZero (nonzero_present : bool)
| AANonZero.

Inductive assert_verdict : Type :=
| AVTrue
| AVUnknown
| AVFalseBottom
| AVTypeError
| AVFatalCrash.

(** Upstream [frama_C_assert] ([builtins_misc.ml:11-42]):
    - On [AABottom] (uninitialized struct), neither [is_zero] nor
      [contains_zero] holds, so it falls into the [else] branch -> [AVTrue]! (#153)
    - On [AAMayZero] with non-scalar type (struct [{0, 1}]), calls
      [Eva_ast.normalize_condition] -> [zero_typed] -> [Self.fatal] ([AVFatalCrash]). (#153) *)
Definition frama_c_assert_upstream (is_scalar : bool) (arg : assert_arg) : assert_verdict :=
  match arg with
  | AAZero => AVFalseBottom
  | AAMayZero _ =>
    if is_scalar then AVUnknown else AVFatalCrash
  | AABottom => AVTrue (* bug: falls into else branch! *)
  | AANonZero => AVTrue
  end.

(** Verified [frama_c_assert]: rejects non-scalar arguments cleanly with
    [AVTypeError], maps [AABottom] to [AVFalseBottom] (never [AVTrue]),
    and preserves exact scalar truthiness. *)
Definition frama_c_assert (is_scalar : bool) (arg : assert_arg) : assert_verdict :=
  if negb is_scalar then AVTypeError
  else
    match arg with
    | AABottom => AVFalseBottom
    | AAZero => AVFalseBottom
    | AAMayZero _ => AVUnknown
    | AANonZero => AVTrue
    end.

Theorem frama_c_assert_never_crashes : forall is_scalar arg,
  frama_c_assert is_scalar arg <> AVFatalCrash.
Proof.
  intros [] []; simpl; discriminate.
Qed.

Theorem frama_c_assert_bottom_not_true : forall is_scalar,
  frama_c_assert is_scalar AABottom <> AVTrue.
Proof.
  intros []; simpl; discriminate.
Qed.

Theorem frama_c_assert_scalar_sound : forall arg,
  (arg = AANonZero -> frama_c_assert true arg = AVTrue) /\
  (arg = AAZero -> frama_c_assert true arg = AVFalseBottom) /\
  (arg = AABottom -> frama_c_assert true arg = AVFalseBottom).
Proof.
  intro arg; repeat split; intro H; subst; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: [Frama_C_abstract_cardinal / min / max] totality               *)
(** ========================================================================= *)

Inductive abs_query_val : Type :=
| AQVIntRange (lo hi : Z) (* lo <= hi *)
| AQVTopInt
| AQVFloat
| AQVPointer.

(** [Frama_C_abstract_cardinal]: exact cardinality [hi - lo + 1] for bounded
    integer ranges, [-1] otherwise. *)
Definition abstract_cardinal (v : abs_query_val) : Z :=
  match v with
  | AQVIntRange lo hi => if Z.leb lo hi then hi - lo + 1 else 0
  | _ => -1
  end.

(** [Frama_C_abstract_min] / [Frama_C_abstract_max]: [Some lo]/[Some hi] for
    non-empty integer ranges, [None] ([Top_int]) for unbounded/float/pointer. *)
Definition abstract_min (v : abs_query_val) : option Z :=
  match v with
  | AQVIntRange lo hi => if Z.leb lo hi then Some lo else None
  | _ => None
  end.

Definition abstract_max (v : abs_query_val) : option Z :=
  match v with
  | AQVIntRange lo hi => if Z.leb lo hi then Some hi else None
  | _ => None
  end.

Theorem abstract_cardinal_pos_on_nonempty : forall lo hi,
  lo <= hi ->
  1 <= abstract_cardinal (AQVIntRange lo hi).
Proof.
  intros lo hi Hle; unfold abstract_cardinal.
  destruct (Z.leb_spec lo hi); lia.
Qed.

Theorem abstract_min_le_max : forall v mn mx,
  abstract_min v = Some mn ->
  abstract_max v = Some mx ->
  mn <= mx.
Proof.
  intros [] mn mx H1 H2; simpl in *; try discriminate.
  destruct (Z.leb_spec lo hi); [| discriminate].
  inversion H1; inversion H2; subst; exact H.
Qed.
