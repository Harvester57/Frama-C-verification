(* LexerhackEnv.v -- Stage 45 (Parser_core).

   Verified pure-functional scoped typedef/identifier environment,
   nested typedef_decl stack, balanced C99 for-init and ghost-prototype
   scopes, and Parse_env #line reference scanner (D5 #335), paired with
   faithful upstream models. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Verified pure-functional Lexerhack environment (D5a-d #335).     *)
(* ------------------------------------------------------------------ *)

Record lh_env := mkLHEnv {
  lh_frames : list (list (Z * sym_class));
  lh_typedef_stack : list bool;
}.

Definition lh_empty : lh_env :=
  mkLHEnv [[]] [].

Definition lh_push (env : lh_env) : lh_env :=
  mkLHEnv ([] :: lh_frames env) (lh_typedef_stack env).

Definition lh_pop (env : lh_env) : lh_env :=
  match lh_frames env with
  | _ :: tl => mkLHEnv tl (lh_typedef_stack env)
  | [] => env
  end.

Definition lh_bind (id : Z) (cls : sym_class) (env : lh_env) : lh_env :=
  match lh_frames env with
  | f :: tl => mkLHEnv (((id, cls) :: f) :: tl) (lh_typedef_stack env)
  | [] => mkLHEnv [[(id, cls)]] (lh_typedef_stack env)
  end.

Definition lh_add_type (id : Z) (env : lh_env) : lh_env :=
  lh_bind id SymType env.

Definition lh_add_ident (id : Z) (env : lh_env) : lh_env :=
  lh_bind id SymIdent env.

Fixpoint frame_lookup (id : Z) (f : list (Z * sym_class)) : option sym_class :=
  match f with
  | [] => None
  | (k, v) :: tl =>
    if Z.eqb id k then Some v else frame_lookup id tl
  end.

Fixpoint frames_lookup (id : Z) (fs : list (list (Z * sym_class))) : sym_class :=
  match fs with
  | [] => SymIdent
  | f :: tl =>
    match frame_lookup id f with
    | Some cls => cls
    | None => frames_lookup id tl
    end
  end.

Definition lh_classify (env : lh_env) (id : Z) : sym_class :=
  frames_lookup id (lh_frames env).

Definition lh_enter_typedef (env : lh_env) (is_td : bool) : lh_env :=
  mkLHEnv (lh_frames env) (is_td :: lh_typedef_stack env).

Definition lh_exit_typedef (env : lh_env) : lh_env :=
  match lh_typedef_stack env with
  | _ :: tl => mkLHEnv (lh_frames env) tl
  | [] => env
  end.

Definition lh_is_typedef (env : lh_env) : bool :=
  match lh_typedef_stack env with
  | b :: _ => b
  | [] => false
  end.

Definition lh_eval_for_scope (env : lh_env) (init_id : Z) : lh_env :=
  lh_pop (lh_add_ident init_id (lh_push env)).

Definition lh_eval_ghost_proto (env : lh_env) (param_ids : list Z) : lh_env :=
  let env1 := lh_push env in
  let env2 := fold_left (fun e p => lh_add_ident p e) param_ids env1 in
  lh_pop env2.

(* ------------------------------------------------------------------ *)
(* 2. Faithful upstream models of D5a-d (#335).                        *)
(* ------------------------------------------------------------------ *)

Record lh_env_upstream := mkLHEnvUp {
  lhu_table : list (Z * sym_class);
  lhu_undo : list (list (Z * option sym_class));
  lhu_typedef_decl : bool;
}.

Definition lh_empty_upstream : lh_env_upstream :=
  mkLHEnvUp [] [[]] false.

Fixpoint assoc_lookup (id : Z) (tbl : list (Z * sym_class)) : option sym_class :=
  match tbl with
  | [] => None
  | (k, v) :: tl => if Z.eqb id k then Some v else assoc_lookup id tl
  end.

Fixpoint assoc_remove (id : Z) (tbl : list (Z * sym_class))
  : list (Z * sym_class) :=
  match tbl with
  | [] => []
  | (k, v) :: tl =>
    if Z.eqb id k then assoc_remove id tl else (k, v) :: assoc_remove id tl
  end.

Definition assoc_set (id : Z) (cls : sym_class) (tbl : list (Z * sym_class))
  : list (Z * sym_class) :=
  (id, cls) :: assoc_remove id tbl.

Definition assoc_restore_one (tbl : list (Z * sym_class))
  (entry : Z * option sym_class) : list (Z * sym_class) :=
  let '(id, prev) := entry in
  match prev with
  | Some cls => assoc_set id cls tbl
  | None => assoc_remove id tbl
  end.

Definition lh_classify_upstream (env : lh_env_upstream) (id : Z) : sym_class :=
  match assoc_lookup id (lhu_table env) with
  | Some cls => cls
  | None => SymIdent
  end.

Definition lh_push_upstream (env : lh_env_upstream) : lh_env_upstream :=
  mkLHEnvUp (lhu_table env) ([] :: lhu_undo env) (lhu_typedef_decl env).

Definition lh_pop_upstream (env : lh_env_upstream) : lh_env_upstream :=
  match lhu_undo env with
  | u :: tl =>
    mkLHEnvUp (fold_left assoc_restore_one u (lhu_table env))
              tl (lhu_typedef_decl env)
  | [] => env
  end.

(* D5a: add_type updates global table without recording an undo entry. *)
Definition lh_add_type_upstream (id : Z) (env : lh_env_upstream)
  : lh_env_upstream :=
  mkLHEnvUp (assoc_set id SymType (lhu_table env))
            (lhu_undo env) (lhu_typedef_decl env).

Definition lh_add_ident_upstream (id : Z) (env : lh_env_upstream)
  : lh_env_upstream :=
  let prev := assoc_lookup id (lhu_table env) in
  let undo' :=
    match lhu_undo env with
    | u :: tl => ((id, prev) :: u) :: tl
    | [] => [[(id, prev)]]
    end in
  mkLHEnvUp (assoc_set id SymIdent (lhu_table env))
            undo' (lhu_typedef_decl env).

(* D5b: single-bool typedef_decl clobbered to false by a nested decl. *)
Definition lh_typedef_nested_upstream (env : lh_env_upstream)
  : lh_env_upstream :=
  mkLHEnvUp (lhu_table env) (lhu_undo env) false.

(* D5c: ghost_parameter pushes a context without a matching pop. *)
Definition lh_ghost_proto_upstream (env : lh_env_upstream)
  (param_ids : list Z) : lh_env_upstream :=
  let env1 := lh_push_upstream env in
  fold_left (fun e p => lh_add_ident_upstream p e) param_ids env1.

(* D5d: for-init calls add_ident without pushing/popping a scope. *)
Definition lh_for_init_upstream (env : lh_env_upstream) (init_id : Z)
  : lh_env_upstream :=
  lh_add_ident_upstream init_id env.

(* ------------------------------------------------------------------ *)
(* 3. Verified Lexerhack theorems.                                     *)
(* ------------------------------------------------------------------ *)

Theorem lh_push_pop_preserves_classify : forall env id,
  lh_classify (lh_pop (lh_push env)) id = lh_classify env id.
Proof.
  intros env id. reflexivity.
Qed.

Theorem lh_inner_type_restores_outer_ident : forall env id x,
  lh_classify (lh_pop (lh_add_type id (lh_push env))) x = lh_classify env x.
Proof.
  intros env id x. reflexivity.
Qed.

Theorem lh_typedef_stack_nested_preserved : forall env,
  lh_is_typedef (lh_exit_typedef (lh_enter_typedef (lh_enter_typedef env true) false)) = true.
Proof.
  intro env. reflexivity.
Qed.

Theorem lh_for_scope_restores_outer : forall env init_id x,
  lh_classify (lh_eval_for_scope env init_id) x = lh_classify env x.
Proof.
  intros env init_id x. reflexivity.
Qed.

Lemma fold_add_ident_preserves_tail : forall params top tl ts,
  exists top',
    lh_frames (fold_left (fun e p => lh_add_ident p e) params (mkLHEnv (top :: tl) ts))
      = top' :: tl.
Proof.
  induction params as [| p ps IH]; intros top tl ts; simpl.
  - exists top. reflexivity.
  - apply IH.
Qed.

Theorem lh_ghost_proto_balanced : forall env params,
  lh_frames (lh_eval_ghost_proto env params) = lh_frames env.
Proof.
  intros env params. unfold lh_eval_ghost_proto, lh_push, lh_pop.
  destruct (fold_add_ident_preserves_tail params [] (lh_frames env) (lh_typedef_stack env))
    as [top' Htop'].
  rewrite Htop'. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Parse_env.scan_source_for_references (#line scanner, D5e #335).  *)
(* ------------------------------------------------------------------ *)

Definition ch_i : Z := 105.
Definition ch_l_lc : Z := 108.
Definition ch_n : Z := 110.
Definition ch_e_lc : Z := 101.

Definition is_hblank (b : Z) : bool :=
  Z.eqb b ch_space || Z.eqb b ch_tab.

Fixpoint skip_hblanks (s : bstring) : bstring :=
  match s with
  | b :: tl => if is_hblank b then skip_hblanks tl else b :: tl
  | [] => []
  end.

Fixpoint skip_dec_digits (s : bstring) : nat * bstring :=
  match s with
  | b :: tl =>
    if is_dec_digit b then
      let '(n, rest) := skip_dec_digits tl in
      (S n, rest)
    else (0%nat, b :: tl)
  | [] => (0%nat, [])
  end.

Fixpoint strip_trailing_cr_rev (r : bstring) : bstring :=
  match r with
  | b :: tl => if Z.eqb b ch_cr then strip_trailing_cr_rev tl else b :: tl
  | [] => []
  end.

Definition strip_trailing_cr (s : bstring) : bstring :=
  rev (strip_trailing_cr_rev (rev s)).

Lemma strip_trailing_cr_app_cr : forall s,
  strip_trailing_cr (s ++ [ch_cr]) = strip_trailing_cr s.
Proof.
  intro s. unfold strip_trailing_cr.
  rewrite rev_app_distr. reflexivity.
Qed.

Fixpoint scan_ref_quoted (acc : bstring) (s : bstring)
  : option (bstring * bstring) :=
  match s with
  | [] => None
  | b :: tl =>
    if Z.eqb b ch_dquote then Some (rev acc, tl)
    else if Z.eqb b ch_bslash then
      match tl with
      | [] => None
      | b2 :: tl2 =>
        if Z.eqb b2 ch_bslash then scan_ref_quoted (ch_bslash :: acc) tl2
        else if Z.eqb b2 ch_dquote then scan_ref_quoted (ch_dquote :: acc) tl2
        else scan_ref_quoted (b2 :: ch_bslash :: acc) tl2
      end
    else scan_ref_quoted (b :: acc) tl
  end.

Fixpoint check_trailing_flags_aux (fuel : nat) (s : bstring) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
    let s1 := skip_hblanks s in
    match s1 with
    | [] => true
    | _ :: _ =>
      let '(n, rest) := skip_dec_digits s1 in
      match n with
      | O => false
      | S _ =>
        match rest with
        | [] => true
        | b :: _ =>
          if is_hblank b then check_trailing_flags_aux fuel' rest
          else false
        end
      end
    end
  end.

Definition check_trailing_flags (s : bstring) : bool :=
  check_trailing_flags_aux (S (length s)) s.

Definition skip_optional_line_kw (s : bstring) : bstring :=
  match s with
  | c1 :: c2 :: c3 :: c4 :: b :: rest =>
    if Z.eqb c1 ch_l_lc && Z.eqb c2 ch_i && Z.eqb c3 ch_n && Z.eqb c4 ch_e_lc
       && is_hblank b then
      skip_hblanks rest
    else s
  | _ => s
  end.

Definition scan_line_ref (line : bstring) : option bstring :=
  let s0 := skip_hblanks (strip_trailing_cr line) in
  match s0 with
  | b0 :: rest0 =>
    if Z.eqb b0 ch_hash then
      let s1 := skip_optional_line_kw (skip_hblanks rest0) in
      let '(ndig, rest1) := skip_dec_digits s1 in
      match ndig, rest1 with
      | S _, b1 :: rest1' =>
        if is_hblank b1 then
          match skip_hblanks rest1' with
          | bq :: rest2 =>
            if Z.eqb bq ch_dquote then
              match scan_ref_quoted [] rest2 with
              | Some (fname, tail) =>
                if check_trailing_flags tail then Some fname else None
              | None => None
              end
            else None
          | [] => None
          end
        else None
      | _, _ => None
      end
    else None
  | [] => None
  end.

(* Faithful upstream model of parse_env.ml:54-69:
   - does not strip trailing '\r' (CRLF fails),
   - does not unescape '\\' inside filename,
   - requires exactly ONE trailing flag (rejects 0 flags and >= 2 flags). *)
Fixpoint scan_ref_quoted_raw (acc : bstring) (s : bstring)
  : option (bstring * bstring) :=
  match s with
  | [] => None
  | b :: tl =>
    if Z.eqb b ch_dquote then Some (rev acc, tl)
    else scan_ref_quoted_raw (b :: acc) tl
  end.

Definition check_single_flag_upstream (s : bstring) : bool :=
  match s with
  | b :: tl =>
    if Z.eqb b ch_space then
      let '(n, rest) := skip_dec_digits tl in
      match n, rest with
      | S _, [] => true
      | _, _ => false
      end
    else false
  | [] => false
  end.

Definition scan_line_ref_upstream (line : bstring) : option bstring :=
  match line with
  | b0 :: rest0 =>
    if Z.eqb b0 ch_hash then
      let s1 := skip_hblanks rest0 in
      let '(ndig, rest1) := skip_dec_digits s1 in
      match ndig, rest1 with
      | S _, b1 :: rest1' =>
        if Z.eqb b1 ch_space then
          match rest1' with
          | bq :: rest2 =>
            if Z.eqb bq ch_dquote then
              match scan_ref_quoted_raw [] rest2 with
              | Some (fname, tail) =>
                if check_single_flag_upstream tail then Some fname else None
              | None => None
              end
            else None
          | [] => None
          end
        else None
      | _, _ => None
      end
    else None
  | [] => None
  end.

Theorem scan_line_ref_handles_crlf_and_flags : forall line,
  scan_line_ref (line ++ [ch_cr]) = scan_line_ref line.
Proof.
  intro line. unfold scan_line_ref.
  rewrite strip_trailing_cr_app_cr. reflexivity.
Qed.
