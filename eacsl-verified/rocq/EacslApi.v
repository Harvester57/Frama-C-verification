(** * EacslApi: flat OCaml-extractable operations of Eacsl_core

    Every [api_*] value takes and returns plain [Z], [bool], lists, pairs,
    options or the syntax of [EacslTypes]; no dependent types, no Reals.
    Upstream models of the confirmed live defects carry the [_upstream]
    suffix.

    Encodings:
    - integer kinds: [cty_code]: 0 = int, 1 = long, 2 = GMP, 3 = rational,
      4 = float, 5 = double, 6 = other; a C kind as [(bits, signed)];
    - memory: a list of blocks [(base, size, flags, initialized offsets)],
      flags bit 0 = alive, bit 1 = read-only, bit 2 = heap;
    - outcomes: 0 = pass, 1 = abort, 2 = undefined behavior;
    - 3-valued truth: 1 = true, 0 = false, -1 = undefined. *)

From Stdlib Require Import ZArith Bool List QArith.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory EacslTranslate EacslFloat.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Encodings                                                                 *)
(** ------------------------------------------------------------------------- *)

Definition cty_code (t : cty) : Z :=
  match t with
  | CInt 32 true => 0
  | CInt 64 true => 1
  | Gmpz => 2
  | RealQ => 3
  | CFloat false => 4
  | CFloat true => 5
  | _ => 6
  end.

Definition flag (f k : Z) : bool := Z.testbit f k.

Definition block_of (b : Z * Z * Z * list Z) : block :=
  let '(base, size, flags, inits) := b in
  mk_block base size (flag flags 0) (flag flags 1) (flag flags 2)
           (fun o => existsb (Z.eqb o) inits).

Definition mem_of (l : list (Z * Z * Z * list Z)) : mem := map block_of l.

Definition nth_z (l : list Z) (n : nat) : Z := nth n l 0.

Definition load_of (vals : list (Z * Z)) (a _ : Z) : Z :=
  match find (fun p => Z.eqb (fst p) a) vals with Some (_, v) => v | None => 0 end.

Definition state_of (vars ptrs : list Z) (vals : list (Z * Z)) (m : list (Z * Z * Z * list Z)) : state :=
  mk_state (nth_z vars) (nth_z ptrs) (load_of vals) (mem_of m).

Definition outcome_code (o : outcome) : Z := match o with ONormal => 0 | OAbort => 1 | OUB => 2 end.
Definition tri_code (o : option bool) : Z := match o with Some true => 1 | Some false => 0 | None => -1 end.
Definition itv_pair (i : itv) : Z * Z := (ilo i, ihi i).
Definition binder_of (bits : Z) (signed has_binder : bool) : option (Z * bool) :=
  if has_binder then Some (bits, signed) else None.

(** ------------------------------------------------------------------------- *)
(** Integer typing ([interval.ml], [typing.ml])                               *)
(** ------------------------------------------------------------------------- *)

Definition api_cint_min (bits : Z) (signed : bool) : Z := cint_min bits signed.
Definition api_cint_max (bits : Z) (signed : bool) : Z := cint_max bits signed.
Definition api_in_cint (bits : Z) (signed : bool) (v : Z) : bool := in_cint bits signed v.
Definition api_wrap (bits : Z) (signed : bool) (v : Z) : Z := wrap bits signed v.
Definition api_eval_binop (op : binop) (a b : Z) : option Z := eval_binop op a b.
Definition api_c_div_overflow (bits : Z) (signed : bool) (op : binop) (a b : Z) : bool :=
  c_div_overflow bits signed op a b.

Definition api_itv_add (alo ahi blo bhi : Z) : Z * Z := itv_pair (itv_add (mk_itv alo ahi) (mk_itv blo bhi)).
Definition api_itv_sub (alo ahi blo bhi : Z) : Z * Z := itv_pair (itv_sub (mk_itv alo ahi) (mk_itv blo bhi)).
Definition api_itv_mul (alo ahi blo bhi : Z) : Z * Z := itv_pair (itv_mul (mk_itv alo ahi) (mk_itv blo bhi)).
Definition api_itv_quot (alo ahi : Z) : Z * Z := itv_pair (itv_quot (mk_itv alo ahi)).
Definition api_itv_shl (alo ahi blo bhi : Z) : Z * Z := itv_pair (itv_shl (mk_itv alo ahi) (mk_itv blo bhi)).
Definition api_itv_shr (alo ahi : Z) : Z * Z := itv_pair (itv_shr (mk_itv alo ahi)).
Definition api_type_of_itv (lo hi : Z) : Z := cty_code (type_of_itv (Some (mk_itv lo hi))).

Definition tenv_of (vitv : list (Z * Z)) (ditv : list (Z * Z)) : tenv :=
  mk_tenv (fun x => let '(l, h) := nth x vitv (0, 0) in mk_itv l h)
          (fun x => let '(l, h) := nth x ditv (0, 0) in mk_itv l h).

Definition api_interval_of_term (vitv ditv : list (Z * Z)) (t : term) : option (Z * Z) :=
  option_map itv_pair (interval_of_term (tenv_of vitv ditv) [] t).

Definition api_type_of_term (vitv ditv : list (Z * Z)) (t : term) : Z :=
  cty_code (type_of_term (tenv_of vitv ditv) [] t).

Definition api_machine_eval (bits : Z) (signed : bool) (vars ptrs : list Z) (vals : list (Z * Z))
    (m : list (Z * Z * Z * list Z)) (t : term) : option Z :=
  machine_eval bits signed (state_of vars ptrs vals m) [] t.

Definition api_rem_type (alo ahi blo bhi : Z) : Z :=
  cty_code (rem_type (mk_itv alo ahi) (mk_itv blo bhi)).
Definition api_rem_type_upstream (alo ahi blo bhi : Z) : Z :=
  cty_code (rem_type_upstream (mk_itv alo ahi) (mk_itv blo bhi)).

Definition api_quantif_guard_ok (bits : Z) (signed has_binder : bool) (llo lhi hlo hhi : Z) : bool :=
  let '(c, b) := quantif_guard_types (binder_of bits signed has_binder) (mk_itv llo lhi) (mk_itv hlo hhi) in
  operand_ok c b.
Definition api_quantif_guard_ok_upstream (bits : Z) (signed has_binder : bool) (llo lhi hlo hhi : Z) : bool :=
  let '(c, b) := quantif_guard_types_upstream (binder_of bits signed has_binder)
                   (mk_itv llo lhi) (mk_itv hlo hhi) in
  operand_ok c b.

Definition api_range_size_ok (esz n1lo n1hi n2lo n2hi : Z) : bool :=
  let '(c, a, b) := range_size_types esz (mk_itv n1lo n1hi) (mk_itv n2lo n2hi) in
  operand_ok c a && operand_ok c b.
Definition api_range_size_ok_upstream (esz n1lo n1hi n2lo n2hi : Z) : bool :=
  let '(c, a, b) := range_size_types_upstream esz (mk_itv n1lo n1hi) (mk_itv n2lo n2hi) in
  operand_ok c a && operand_ok c b.

Definition lt_of (is_real : bool) : ltype := if is_real then LReal else LInteger.

Definition api_arith_translates (lo hi : Z) (is_real ops_integral : bool) : bool :=
  match translate_arith_dispatch (real_binop_type (Some (mk_itv lo hi)) (lt_of is_real) ops_integral)
          (lt_of is_real) with
  | Some _ => true | None => false end.
Definition api_arith_translates_upstream (lo hi : Z) (is_real ops_integral : bool) : bool :=
  match translate_arith_dispatch (real_binop_type_upstream (Some (mk_itv lo hi)) (lt_of is_real) ops_integral)
          (lt_of is_real) with
  | Some _ => true | None => false end.

Definition lk_of (k : Z) : lval_kind :=
  if Z.eqb k 0 then LvVar else if Z.eqb k 1 then LvField else LvBitfield.

Definition api_gmp_init_ok (lk bits : Z) (signed : bool) : bool :=
  match gmp_init_verified (lk_of lk) (CInt bits signed) with Some _ => true | None => false end.
Definition api_gmp_init_ok_upstream (lk bits : Z) (signed : bool) : bool :=
  match gmp_init_upstream (lk_of lk) (CInt bits signed) with Some _ => true | None => false end.

(** ------------------------------------------------------------------------- *)
(** ACSL semantics and RAC translation                                        *)
(** ------------------------------------------------------------------------- *)

Definition api_eval_term (vars ptrs : list Z) (vals : list (Z * Z)) (m : list (Z * Z * Z * list Z))
    (t : term) : option Z :=
  eval_term (state_of vars ptrs vals m) [] t.

Definition api_eval_pred (vars ptrs : list Z) (vals : list (Z * Z)) (m : list (Z * Z * Z * list Z))
    (p : pred) : Z :=
  tri_code (eval_pred (state_of vars ptrs vals m) [] p).

Definition api_rac_exec (vars ptrs : list Z) (vals : list (Z * Z)) (m : list (Z * Z * Z * list Z))
    (p : pred) : Z :=
  outcome_code (rac_exec (state_of vars ptrs vals m) p).

Definition api_rac_exec_typed (vitv ditv : list (Z * Z)) (vars ptrs : list Z)
    (vals : list (Z * Z)) (m : list (Z * Z * Z * list Z)) (p : pred) : Z :=
  outcome_code (rac_exec_typed (tenv_of vitv ditv) (state_of vars ptrs vals m) p).

Definition api_rac_exec_regs_upstream (vars ptrs : list Z) (vals : list (Z * Z))
    (m : list (Z * Z * Z * list Z)) (p : pred) : Z :=
  outcome_code (rac_exec_regs_upstream (state_of vars ptrs vals m) p).

Definition api_rac_exec_init_upstream (vars ptrs : list Z) (vals : list (Z * Z))
    (m : list (Z * Z * Z * list Z)) (p : pred) : Z :=
  outcome_code (rac_exec_init_upstream (state_of vars ptrs vals m) p).

Definition res_code (r : res) : Z * Z :=
  match r with RVal v => (0, v) | RAbort => (1, 0) | RUB => (2, 0) end.

Definition api_rac_forall (bits : Z) (signed has_binder : bool) (llo lhi hlo hhi : Z)
    (vars : list Z) (lo hi : term) (body : pred) : Z * Z :=
  res_code (eval_cexp (state_of vars [] [] []) []
    (tr_forall_typed (binder_of bits signed has_binder) (mk_itv llo lhi) (mk_itv hlo hhi) lo hi body)).
Definition api_rac_forall_upstream (bits : Z) (signed has_binder : bool) (llo lhi hlo hhi : Z)
    (vars : list Z) (lo hi : term) (body : pred) : Z * Z :=
  res_code (eval_cexp (state_of vars [] [] []) []
    (tr_forall_upstream (binder_of bits signed has_binder) (mk_itv llo lhi) (mk_itv hlo hhi) lo hi body)).

Definition api_rac_valid_range (esz n1lo n1hi n2lo n2hi : Z) (vars ptrs : list Z)
    (m : list (Z * Z * Z * list Z)) (x : nat) (lo hi : term) : Z * Z :=
  res_code (eval_cexp (state_of vars ptrs [] m) []
    (tr_mem_typed MValid x esz (mk_itv n1lo n1hi) (mk_itv n2lo n2hi) lo hi)).
Definition api_rac_valid_range_upstream (esz n1lo n1hi n2lo n2hi : Z) (vars ptrs : list Z)
    (m : list (Z * Z * Z * list Z)) (x : nat) (lo hi : term) : Z * Z :=
  res_code (eval_cexp (state_of vars ptrs [] m) []
    (tr_mem_upstream MValid x esz (mk_itv n1lo n1hi) (mk_itv n2lo n2hi) lo hi)).

Definition api_rac_exists_conj (vars : list Z) (lo hi : term) (cs : list pred) : Z * Z :=
  res_code (eval_cexp (state_of vars [] [] []) [] (tr_exists_conj lo hi cs)).
Definition api_rac_exists_conj_upstream (vars : list Z) (lo hi : term) (cs : list pred) : Z * Z :=
  res_code (eval_cexp (state_of vars [] [] []) [] (tr_exists_conj_upstream lo hi cs)).

Definition api_rac_exists_ast (vars : list Z) (p : pred) : option (Z * Z) :=
  option_map (fun e => res_code (eval_cexp (state_of vars [] [] []) [] e)) (tr_exists_ast p).
Definition api_rac_exists_ast_upstream (vars : list Z) (p : pred) : option (Z * Z) :=
  option_map (fun e => res_code (eval_cexp (state_of vars [] [] []) [] e)) (tr_exists_ast_upstream p).

(** ------------------------------------------------------------------------- *)
(** Observation memory                                                        *)
(** ------------------------------------------------------------------------- *)

Definition api_sem_valid (m : list (Z * Z * Z * list Z)) (a n : Z) : bool := sem_valid (mem_of m) a n.
Definition api_sem_valid_read (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  sem_valid_read (mem_of m) a n.
Definition api_sem_initialized (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  sem_initialized (mem_of m) a n.
Definition api_rac_valid (m : list (Z * Z * Z * list Z)) (a n : Z) : bool := rac_valid (mem_of m) a n.
Definition api_rac_valid_read (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  rac_valid_read (mem_of m) a n.
Definition api_rac_initialized (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  rac_initialized (mem_of m) a n.
Definition api_rac_initialized_upstream (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  rac_initialized_upstream (mem_of m) a n.
Definition api_base_addr (m : list (Z * Z * Z * list Z)) (a : Z) : option Z := rt_base_addr (mem_of m) a.
Definition api_offset (m : list (Z * Z * Z * list Z)) (a : Z) : option Z := rt_offset (mem_of m) a.
Definition api_block_length (m : list (Z * Z * Z * list Z)) (a : Z) : option Z :=
  rt_block_length (mem_of m) a.
Definition api_freeable (m : list (Z * Z * Z * list Z)) (a : Z) : bool := rt_freeable (mem_of m) a.
Definition api_separated (a1 n1 a2 n2 : Z) : bool := sem_separated a1 n1 a2 n2.
Definition api_clamp_size (n : Z) : Z := clamp_size n.

(** Slice: keep the blocks whose base is listed. *)
Definition api_slice_valid (keep : list Z) (m : list (Z * Z * Z * list Z)) (a n : Z) : bool :=
  sem_valid (slice (fun b => existsb (Z.eqb b) keep) (mem_of m)) a n.

(** Temporal: allocate [base,size], free it, allocate it again; returns
    [(valid new pointer, dangling old pointer)]. *)
Definition api_temporal_reuse (clock base size : Z) : bool * bool :=
  let m0 := mk_tmem [] clock in
  let '(m1, p_old) := t_alloc m0 base size in
  let m2 := t_free m1 base in
  let '(m3, p_new) := t_alloc m2 base size in
  (t_valid m3 p_new, t_dangling m3 p_old).

Definition api_shadow_access_ok (off a : Z) : bool := shadow_word_access_ok off a.
Definition api_shadow_access_ok_upstream (off a : Z) : bool := shadow_word_access_ok_upstream off a.

(** ------------------------------------------------------------------------- *)
(** Floating point                                                            *)
(** ------------------------------------------------------------------------- *)

Definition q_pair (q : Q) : Z * Z := (Qnum q, Zpos (Qden q)).

Definition api_f64_to_q (bits : Z) : option (Z * Z) := option_map q_pair (bf_to_Q (f64_of_bits bits)).
Definition api_f32_to_q (bits : Z) : option (Z * Z) := option_map q_pair (bf_to_Q (f32_of_bits bits)).
Definition api_f64_eq_real (a b : Z) : Z := tri_code (q_eq (f64_of_bits a) (f64_of_bits b)).
Definition api_f64_lt_real (a b : Z) : Z := tri_code (q_lt (f64_of_bits a) (f64_of_bits b)).
Definition api_f64_is_finite (a : Z) : bool := is_finite_q (f64_of_bits a).
Definition api_f64_is_nan (a : Z) : bool := BinarySingleNaN.is_nan (f64_of_bits a).
Definition api_q_trunc (num den : Z) : Z := q_trunc (Qmake num (Z.to_pos den)).
Definition api_print_g12 (num den : Z) : Z * Z := q_pair (print_g12 (Qmake num (Z.to_pos den))).
Definition api_emit_literal (bits : Z) : Z := bits_of_f64 (emit_literal (f64_of_bits bits)).
Definition api_emit_literal_upstream (bits : Z) : Z := bits_of_f64 (emit_literal_upstream (f64_of_bits bits)).
Definition api_c_feq (a b : Z) : bool := c_feq (f64_of_bits a) (f64_of_bits b).

Definition api_parse_real_constant (bs : list Z) : Z * (Z * Z) :=
  match parse_real_constant bs with
  | RCOk q => (0, q_pair q)
  | RCSuffixed => (1, (0, 1))
  | RCInvalid => (2, (0, 1))
  end.

Definition api_parse_real_constant_upstream (bs : list Z) : option (list Z) :=
  decimal_to_fractional_upstream bs.

Definition api_q_to_f64 (num den : Z) : Z :=
  bits_of_f64 (q_to_f64 (Qmake num (Z.to_pos den))).

Definition api_q_to_f32 (num den : Z) : Z :=
  bits_of_f32 (q_to_f32 (Qmake num (Z.to_pos den))).

Definition api_q_to_f32_double_round_upstream (num den : Z) : Z :=
  bits_of_f32 (q_to_f32_double_round_upstream (Qmake num (Z.to_pos den))).

Definition api_q_cast_decision (is_float : bool) (prec : Z) : Z :=
  q_cast_decision is_float prec.

(** ------------------------------------------------------------------------- *)
(** Sanity theorems on the encodings                                          *)
(** ------------------------------------------------------------------------- *)

Theorem api_rac_exec_never_ub : forall vars ptrs vals m p, api_rac_exec vars ptrs vals m p <> 2.
Proof.
  intros; unfold api_rac_exec, outcome_code.
  pose proof (rac_no_ub (state_of vars ptrs vals m) p) as H.
  destruct (rac_exec (state_of vars ptrs vals m) p); [discriminate | discriminate | contradiction].
Qed.

Theorem api_rac_exec_sound : forall vars ptrs vals m p,
  api_rac_exec vars ptrs vals m p = 0 -> api_eval_pred vars ptrs vals m p = 1.
Proof.
  intros vars ptrs vals m p H; unfold api_rac_exec, api_eval_pred, outcome_code, tri_code in *.
  destruct (rac_exec (state_of vars ptrs vals m) p) eqn:E; try discriminate.
  rewrite (rac_sound _ _ E). reflexivity.
Qed.

Theorem api_rac_exec_typed_never_ub : forall vitv ditv vars ptrs vals m p,
  state_typed (tenv_of vitv ditv) (state_of vars ptrs vals m) ->
  api_rac_exec_typed vitv ditv vars ptrs vals m p <> 2.
Proof.
  intros vitv ditv vars ptrs vals m p Hs; unfold api_rac_exec_typed, outcome_code.
  pose proof (rac_typed_no_ub (tenv_of vitv ditv) (state_of vars ptrs vals m) p Hs) as H.
  destruct (rac_exec_typed (tenv_of vitv ditv) (state_of vars ptrs vals m) p); [discriminate | discriminate | contradiction].
Qed.

Theorem api_rac_exec_typed_sound : forall vitv ditv vars ptrs vals m p,
  state_typed (tenv_of vitv ditv) (state_of vars ptrs vals m) ->
  api_rac_exec_typed vitv ditv vars ptrs vals m p = 0 ->
  api_eval_pred vars ptrs vals m p = 1.
Proof.
  intros vitv ditv vars ptrs vals m p Hs H; unfold api_rac_exec_typed, api_eval_pred, outcome_code, tri_code in *.
  destruct (rac_exec_typed (tenv_of vitv ditv) (state_of vars ptrs vals m) p) eqn:E; try discriminate.
  rewrite (rac_typed_sound _ _ _ Hs E); reflexivity.
Qed.

Theorem api_rac_initialized_matches_sem : forall m a n,
  api_rac_initialized m a n = api_sem_initialized m a n.
Proof. intros; apply rac_initialized_correct. Qed.

Theorem api_rac_valid_matches_sem : forall m a n, api_rac_valid m a n = api_sem_valid m a n.
Proof. intros; apply rac_valid_correct. Qed.

Theorem api_emit_literal_identity : forall bits, api_emit_literal bits = bits_of_f64 (f64_of_bits bits).
Proof. reflexivity. Qed.

Theorem api_parse_real_constant_0_1L_suffixed :
  fst (api_parse_real_constant [48; 46; 49; 76]) = 1.
Proof. vm_compute. reflexivity. Qed.

Theorem api_q_cast_decision_f32_f64 :
  api_q_cast_decision true 24 = 0 /\ api_q_cast_decision true 53 = 1.
Proof. split; reflexivity. Qed.
