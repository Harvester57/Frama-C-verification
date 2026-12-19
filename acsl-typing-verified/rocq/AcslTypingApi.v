(* AcslTypingApi.v -- Stage 40 (AcslTyping_core).

   The extracted interface ACSL_TYPING_CORE: verified operations and,
   with the suffix [_upstream], the faithful models of the defective
   upstream functions, exported side by side for the differential
   suite (../diff/). Each verified operation is a thin wrapper over a
   proved definition; the [api_*_spec] theorems restate the guarantees
   at the interface. *)

From Stdlib Require Import ZArith QArith List Bool.
From AcslTypingVerified Require Import
  AcslTypes AcslUnify AcslLogicConst AcslFold AcslCoerce AcslSpec
  AcslInductive AcslTyping AcslScope.
Import ListNotations.
Open Scope Z_scope.

(* Types and ranges *)
Definition api_ik_min (k : ikind) : Z := ik_min k.
Definition api_ik_max (k : ikind) : Z := ik_max k.
Definition api_wrap (k : ikind) (z : Z) : Z := wrap k z.
Definition api_in_range (k : ikind) (z : Z) : bool := in_range k z.

(* Polymorphic types *)
Definition api_unify (a b : ltype) : option subst := unify a b.
Definition api_is_instance (a b : ltype) : bool := is_instance a b.
Definition api_apply_subst (s : subst) (t : ltype) : ltype := apply s t.

(* Predicates and smart constructors (logic_const.ml) *)
Definition api_env_of_list (l : list Z) : env := fun n => nth n l 0.
Definition api_teval (e : env) (t : term) : Z := teval e t.
Definition api_peval (e : env) (p : pred) : option bool := peval e p.
Definition api_pand (p q : pred) : pred := pand p q.
Definition api_por (p q : pred) : pred := por p q.
Definition api_pnot (p : pred) : pred := pnot p.
Definition api_pxor (p q : pred) : pred := pxor p q.
Definition api_pxor_upstream (p q : pred) : pred := pxor_upstream p q.
Definition api_pimplies (p q : pred) : pred := pimplies p q.
Definition api_pif (c p q : pred) : pred := pif c p q.
Definition api_piff (p q : pred) : pred := piff p q.
Definition api_pforall (vs : list nat) (p : pred) : pred := pforall vs p.
Definition api_pexists (vs : list nat) (p : pred) : pred := pexists vs p.

(* Constant folding (constFoldTermToInt) *)
Definition api_fold (t : fterm) : option Z := fold t.
Definition api_fold_upstream (t : fterm) : fres := fold_upstream t.
Definition api_fsem (e : nat -> Z) (t : fterm) : Z := fsem e t.

(* Literals and numeric coercion *)
Definition api_c_literal (fk : fkind) (m : positive) (e : Z) : lreal := c_literal fk m e.
Definition api_suffixed_literal (fk : fkind) (m : positive) (e : Z) : lreal :=
  acsl_suffixed_literal fk m e.
Definition api_denote (t : cterm) : Q := denote t.
Definition api_numeric_coerce (lt : ltarget) (t : cterm) : cterm := numeric_coerce lt t.
Definition api_numeric_coerce_upstream (lt : ltarget) (t : cterm) : cterm :=
  numeric_coerce_upstream lt t.
Definition api_qeq (a b : Q) : bool := Qeq_bool a b.
Definition api_is_exact_float (r : lreal) : bool := is_exact_float r.
Definition api_is_exact_float_upstream (r : lreal) : bool := is_exact_float_upstream r.
Definition api_fits_in_int_width (is_bool signed : bool) (bits v : Z) : bool :=
  fits_in_width is_bool signed bits v.
Definition api_fits_in_int_width_upstream (is_bool signed : bool) (bits v : Z) : bool :=
  fits_in_width_upstream is_bool signed bits v.
Definition api_truncate_int_width (is_bool signed : bool) (bits v : Z) : Z * bool :=
  truncate_int_width is_bool signed bits v.
Definition api_truncate_int_width_upstream (is_bool signed : bool) (bits v : Z) : Z * bool :=
  truncate_int_width_upstream is_bool signed bits v.
Definition api_type_acsl_wchar (signed : bool) (bits : Z) (codes : list Z) : Z :=
  type_acsl_wchar signed bits codes.
Definition api_type_acsl_wchar_upstream (codes : list Z) : Z :=
  type_acsl_wchar_upstream codes.
Definition api_check_acsl_narrow_char_codes (codes : list Z) : bool :=
  check_acsl_narrow_char_codes codes.
Definition api_check_acsl_narrow_char_codes_upstream (codes : list Z) : bool :=
  check_acsl_narrow_char_codes_upstream codes.

(* Contract merging *)
Definition api_is_same_behavior (b1 b2 : behavior) : bool := is_same_behavior b1 b2.
Definition api_is_same_behavior_upstream (b1 b2 : behavior) : bool :=
  is_same_behavior_upstream b1 b2.
Definition api_merge_behavior (o f : behavior) : behavior * bool := merge_behavior o f.
Definition api_merge_behavior_upstream (o f : behavior) : behavior * bool :=
  merge_behavior_upstream o f.
Definition api_merge_allocation (a b : allocation) : allocation * bool := merge_allocation a b.

(* Inductive definitions *)
Definition api_check_def (cases : list concl) : bool := check_def cases.
Definition api_check_def_upstream (cases : list concl) : bool := check_def_upstream cases.

(* Typing *)
Definition api_implicit_int (t1 t2 : ctype) : bool := implicit_int t1 t2.
Definition api_implicit_int_upstream (t1 t2 : ctype) : bool := implicit_int_upstream t1 t2.
Definition api_arith_binop_type (t1 t2 : ltype) : option ltype := arith_binop_type t1 t2.
Definition api_elab_cast (explicit : bool) (s d : ltype) : cast_elab := elab_cast explicit s d.
Definition api_run_cast (c : cast_elab) (v : lval) : option lval := run_cast c v.
Definition api_type_ptr_sub (t1 t2 : ctype) : option ltype := type_ptr_sub t1 t2.
Definition api_type_ptr_sub_upstream (t1 t2 : ctype) : option ltype :=
  type_ptr_sub_upstream t1 t2.

(* Scoping and labels *)
Definition api_lookup (s : scope) (n : nat) : option binding := lookup s n.
Definition api_psubst (v : nat) (u : term) (p : pred) : pred := psubst v u p.
Definition api_label_ok (k : clause_kind) (l : label) : bool := label_ok k l.
Definition api_default_label (k : clause_kind) : label := default_label k.

(* ------------------------------------------------------------------ *)
(* Interface guarantees.                                               *)
(* ------------------------------------------------------------------ *)

Theorem api_fold_spec : forall t z l,
  api_fold t = Some z -> api_fsem (api_env_of_list l) t = z.
Proof. intros t z l H. apply fold_sound. exact H. Qed.

Theorem api_peval_spec : forall l p b,
  api_peval (api_env_of_list l) p = Some b ->
  (holds (api_env_of_list l) p <-> b = true).
Proof. intros l p b H. apply peval_sound. exact H. Qed.

Theorem api_pxor_spec : forall l p q,
  api_peval (api_env_of_list l) p <> None -> api_peval (api_env_of_list l) q <> None ->
  (holds (api_env_of_list l) (api_pxor p q) <-> holds (api_env_of_list l) (PXor p q)).
Proof. intros l p q. apply pxor_sound. Qed.

Theorem api_numeric_coerce_spec : forall lt t,
  api_qeq (api_denote (api_numeric_coerce lt t)) (api_denote t) = true.
Proof.
  intros lt t. apply Qeq_bool_iff. apply numeric_coerce_preserves.
Qed.

Theorem api_merge_spec : forall o f r,
  api_merge_behavior o f = (r, false) ->
  forall c, has_clause o c \/ has_clause f c -> has_clause r c.
Proof. exact merge_complete. Qed.

Theorem api_check_def_spec : forall cases,
  api_check_def cases = true -> exists P, forall y, P y <-> step cases P y.
Proof.
  intros cases H. destruct (check_def_has_lfp cases H) as [P [HP _]]. exists P. exact HP.
Qed.

Theorem api_unify_spec : forall a b s,
  api_unify a b = Some s -> apply s a = apply s b.
Proof. exact unify_sound. Qed.

Theorem api_type_ptr_sub_spec : forall t1 t2 ty,
  api_type_ptr_sub t1 t2 = Some ty -> exists u, pointee t1 = Some u /\ pointee t2 = Some u.
Proof. intros t1 t2 ty H. exact (proj2 (type_ptr_sub_compatible t1 t2 ty H)). Qed.

Theorem api_implicit_int_spec : forall t1 t2 v,
  api_implicit_int t1 t2 = true -> c_in_range t1 v = true -> c_in_range t2 v = true.
Proof. exact implicit_ok_preserves. Qed.

Theorem api_wrap_spec : forall k z, api_in_range k (api_wrap k z) = true.
Proof. exact wrap_in_range. Qed.

Theorem api_is_exact_float_spec : forall r,
  api_is_exact_float r = true ->
  api_qeq (lit_denote r) (r_nearest r) = true /\
  api_qeq (r_upper r) (r_lower r) = true /\
  r_finite r = true.
Proof.
  intros r H. apply is_exact_float_spec in H as [H1 [H2 H3]].
  unfold api_qeq. rewrite !Qeq_bool_iff. auto.
Qed.

Theorem api_truncate_int_width_spec : forall is_bool signed bits v,
  0 < bits ->
  api_fits_in_int_width is_bool signed bits
    (fst (api_truncate_int_width is_bool signed bits v)) = true.
Proof.
  exact truncate_int_width_in_range.
Qed.

Theorem api_type_acsl_wchar_spec : forall signed bits codes,
  0 < bits ->
  api_fits_in_int_width false signed bits
    (api_type_acsl_wchar signed bits codes) = true.
Proof.
  exact type_acsl_wchar_in_range.
Qed.

Theorem api_check_acsl_narrow_char_codes_spec : forall codes,
  api_check_acsl_narrow_char_codes codes = true ->
  Forall (fun v => 0 <= v <= 255) codes.
Proof.
  exact check_acsl_narrow_char_codes_sound.
Qed.
