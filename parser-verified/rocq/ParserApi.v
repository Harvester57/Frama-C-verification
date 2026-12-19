(* ParserApi.v -- Stage 45 (Parser_core).

   The extracted interface PARSER_CORE: verified C & ACSL front-end parsing
   operations and, with the suffix [_upstream], the faithful models of the
   defective upstream Frama-C functions, exported side by side for extraction
   and the differential suite (../diff/). Every verified operation is a thin
   wrapper over a proved definition; the [api_*_spec] theorems restate the
   guarantees at the interface.

   Zero custom axioms, zero admitted proofs. Every Theorem is strictly
   Closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import
  ParserTypes CLexerCore LexerhackEnv CParserCore
  LogicPreprocess LogicLexerCore LogicParserCore.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Environment lookup helpers for first-order OCaml callers.           *)
(* ------------------------------------------------------------------ *)

Fixpoint assoc_z_lookup (k : Z) (xs : list (Z * Z)) : Z :=
  match xs with
  | [] => 0
  | (id, v) :: tl => if Z.eqb k id then v else assoc_z_lookup k tl
  end.

Fixpoint assoc_ty_lookup (k : Z) (xs : list (Z * c_int_kind)) : c_int_kind :=
  match xs with
  | [] => CIKInt
  | (id, ty) :: tl => if Z.eqb k id then ty else assoc_ty_lookup k tl
  end.

Definition api_env_of_list (xs : list (Z * Z)) : Z -> Z :=
  fun k => assoc_z_lookup k xs.

Definition api_ty_of_list (xs : list (Z * c_int_kind)) : Z -> c_int_kind :=
  fun k => assoc_ty_lookup k xs.

(* ------------------------------------------------------------------ *)
(* 1. CLexerCore (D1 #331, D2 #332).                                   *)
(* ------------------------------------------------------------------ *)

Definition api_lex_c_int (s : bstring) : res c_int_lit :=
  lex_c_int s.

Definition api_scan_comment_or_annot (s : bstring)
  : res (bool * bstring * bstring) :=
  scan_comment_or_annot s.

Definition api_scan_comment_or_annot_upstream (s : bstring)
  : res (bool * bstring * bstring) :=
  scan_comment_or_annot_upstream s.

Definition api_scan_linedir_filename (s : bstring) : res (bstring * bstring) :=
  scan_linedir_filename s.

Definition api_scan_linedir_filename_upstream (s : bstring)
  : res (bstring * bstring) :=
  scan_linedir_filename_upstream s.

Definition api_scan_ghost_else (after_ghost : bstring) : res bool :=
  scan_ghost_else after_ghost.

Definition api_scan_ghost_else_upstream (after_ghost : bstring) : res bool :=
  scan_ghost_else_upstream after_ghost.

Definition api_step_oneline_ghost
  (in_ghost line_has_embedded_annot : bool) : bool :=
  step_oneline_ghost in_ghost line_has_embedded_annot.

Definition api_step_oneline_ghost_upstream
  (in_ghost line_has_embedded_annot : bool) : bool :=
  step_oneline_ghost_upstream in_ghost line_has_embedded_annot.

Definition api_decode_utf8_codepoints (bs : bstring) : res (list Z) :=
  decode_utf8_codepoints bs.

Definition api_decode_utf8_bytes_upstream (bs : bstring) : res (list Z) :=
  decode_utf8_bytes_upstream bs.

Definition api_decode_c_hex_escape
  (esc_char : Z) (digits : bstring) (max_val : Z) : res Z :=
  decode_c_hex_escape esc_char digits max_val.

Definition api_decode_c_hex_escape_upstream
  (esc_char : Z) (digits : bstring) (max_val : Z) : res Z :=
  decode_c_hex_escape_upstream esc_char digits max_val.

(* ------------------------------------------------------------------ *)
(* 2. LexerhackEnv (D5 #335).                                          *)
(* ------------------------------------------------------------------ *)

Definition api_lh_empty : lh_env := lh_empty.

Definition api_lh_push (env : lh_env) : lh_env := lh_push env.

Definition api_lh_pop (env : lh_env) : lh_env := lh_pop env.

Definition api_lh_add_type (id : Z) (env : lh_env) : lh_env :=
  lh_add_type id env.

Definition api_lh_add_ident (id : Z) (env : lh_env) : lh_env :=
  lh_add_ident id env.

Definition api_lh_classify (env : lh_env) (id : Z) : sym_class :=
  lh_classify env id.

Definition api_lh_enter_typedef (env : lh_env) (is_td : bool) : lh_env :=
  lh_enter_typedef env is_td.

Definition api_lh_exit_typedef (env : lh_env) : lh_env :=
  lh_exit_typedef env.

Definition api_lh_is_typedef (env : lh_env) : bool :=
  lh_is_typedef env.

Definition api_lh_eval_for_scope (env : lh_env) (init_id : Z) : lh_env :=
  lh_eval_for_scope env init_id.

Definition api_lh_eval_ghost_proto (env : lh_env) (param_ids : list Z) : lh_env :=
  lh_eval_ghost_proto env param_ids.

Definition api_scan_line_ref (line : bstring) : option bstring :=
  scan_line_ref line.

Definition api_lh_empty_upstream : lh_env_upstream := lh_empty_upstream.

Definition api_lh_push_upstream (env : lh_env_upstream) : lh_env_upstream :=
  lh_push_upstream env.

Definition api_lh_pop_upstream (env : lh_env_upstream) : lh_env_upstream :=
  lh_pop_upstream env.

Definition api_lh_add_type_upstream (id : Z) (env : lh_env_upstream)
  : lh_env_upstream :=
  lh_add_type_upstream id env.

Definition api_lh_add_ident_upstream (id : Z) (env : lh_env_upstream)
  : lh_env_upstream :=
  lh_add_ident_upstream id env.

Definition api_lh_classify_upstream (env : lh_env_upstream) (id : Z)
  : sym_class :=
  lh_classify_upstream env id.

Definition api_lh_typedef_nested_upstream (env : lh_env_upstream)
  : lh_env_upstream :=
  lh_typedef_nested_upstream env.

Definition api_lh_ghost_proto_upstream
  (env : lh_env_upstream) (param_ids : list Z) : lh_env_upstream :=
  lh_ghost_proto_upstream env param_ids.

Definition api_lh_for_init_upstream (env : lh_env_upstream) (init_id : Z)
  : lh_env_upstream :=
  lh_for_init_upstream env init_id.

Definition api_scan_line_ref_upstream (line : bstring) : option bstring :=
  scan_line_ref_upstream line.

(* ------------------------------------------------------------------ *)
(* 3. CParserCore (D3 #333, D4 #334).                                  *)
(* ------------------------------------------------------------------ *)

Definition api_parse_c_expr (toks : list c_tok) : res c_expr :=
  parse_c_expr toks.

Definition api_eval_c_expr (env : Z -> Z) (e : c_expr) : option Z :=
  eval_c_expr env e.

Definition api_parse_param_paren (env : lh_env) (ret_ty : c_type) (id : Z)
  : c_param_decl :=
  parse_param_paren env ret_ty id.

Definition api_parse_param_paren_upstream
  (env : lh_env) (ret_ty : c_type) (id : Z) : c_param_decl :=
  parse_param_paren_upstream env ret_ty id.

Definition api_attach_decl_spec (dk : c_decl_kind) (spec : option Z)
  : res (option Z) :=
  attach_decl_spec dk spec.

Definition api_attach_decl_spec_upstream (dk : c_decl_kind) (spec : option Z)
  : res (option Z) :=
  attach_decl_spec_upstream dk spec.

Definition api_attach_ghost_spec (spec_id : Z) (stmts : list c_stmt_item)
  : c_stmt_item :=
  attach_ghost_spec spec_id stmts.

Definition api_attach_ghost_spec_upstream
  (spec_id : Z) (stmts : list c_stmt_item) : c_stmt_item :=
  attach_ghost_spec_upstream spec_id stmts.

Definition api_attach_label_spec (spec_id lbl : Z) (body : c_stmt_item)
  : c_stmt_item :=
  attach_label_spec spec_id lbl body.

Definition api_attach_label_spec_upstream (spec_id lbl : Z) (body : c_stmt_item)
  : c_stmt_item :=
  attach_label_spec_upstream spec_id lbl body.

Definition api_stmts_inside_contract (sid : Z) (root : c_stmt_item)
  : list c_stmt_item :=
  stmts_inside_contract sid root.

Definition api_jump_target_stmt (target : Z) (root : c_stmt_item)
  : option c_stmt_item :=
  jump_target_stmt target root.

(* ------------------------------------------------------------------ *)
(* 4. LogicPreprocess (D6 #336, D7 #337).                              *)
(* ------------------------------------------------------------------ *)

Definition api_pp_scan_annotations (src : bstring) : list (bool * bstring) :=
  pp_scan_annotations src.

Definition api_pp_emit_oneline (body : bstring) : bstring :=
  pp_emit_oneline body.

Definition api_pp_emit_oneline_upstream (body : bstring) : bstring :=
  pp_emit_oneline_upstream body.

Definition api_has_premature_close (s : bstring) : bool :=
  has_premature_close s.

Definition api_pp_encode_utf8 (s : bstring) : bstring :=
  pp_encode_utf8 s.

Definition api_pp_encode_utf8_upstream (s : bstring) : bstring :=
  pp_encode_utf8_upstream s.

Definition api_pp_decode_utf8 (s : bstring) : res bstring :=
  pp_decode_utf8 s.

Definition api_pp_decode_utf8_upstream (s : bstring) : res bstring :=
  pp_decode_utf8_upstream s.

Definition api_pp_strip_line_directive (lines : list bstring) : list bstring :=
  pp_strip_line_directive lines.

Definition api_pp_strip_line_directive_upstream
  (lines : list bstring) : list bstring :=
  pp_strip_line_directive_upstream lines.

Definition api_pp_close_annot_comment (comment : bstring) : bstring :=
  pp_close_annot_comment comment.

Definition api_pp_close_annot_comment_upstream (comment : bstring) : bstring :=
  pp_close_annot_comment_upstream comment.

Definition api_ends_with_line_splice (s : bstring) : bool :=
  ends_with_line_splice s.

(* ------------------------------------------------------------------ *)
(* 5. LogicLexerCore (D8 #338, D9 #339).                               *)
(* ------------------------------------------------------------------ *)

Definition api_lex_acsl_hex_escape (digits : bstring) (is_wide : bool)
  : res (list Z) :=
  lex_acsl_hex_escape digits is_wide.

Definition api_lex_acsl_hex_escape_upstream (digits : bstring) (is_wide : bool)
  : res (list Z) :=
  lex_acsl_hex_escape_upstream digits is_wide.

Definition api_acsl_char_list_value (is_wide : bool) (cs : list Z) : Z :=
  acsl_char_list_value is_wide cs.

Definition api_lex_acsl_oct_escape (digits : bstring) : res Z :=
  lex_acsl_oct_escape digits.

Definition api_lex_acsl_oct_escape_upstream (digits : bstring) : res Z :=
  lex_acsl_oct_escape_upstream digits.

Definition api_lex_acsl_hex_code (digits : bstring) (max_val : Z) : res Z :=
  lex_acsl_hex_code digits max_val.

Definition api_lex_acsl_oct_code (digits : bstring) (max_val : Z) : res Z :=
  lex_acsl_oct_code digits max_val.

Definition api_acsl_char_code_in_range (is_wide : bool) (v : Z) : bool :=
  acsl_char_code_in_range is_wide v.

Definition api_acsl_wchar_trunc_value (signed : bool) (bits : Z) (cs : list Z) : Z :=
  acsl_wchar_trunc_value signed bits cs.

Definition api_lex_acsl_simple_escape (c : Z) : res Z :=
  lex_acsl_simple_escape c.

Definition api_lex_acsl_simple_escape_upstream (c : Z) : res (list Z) :=
  lex_acsl_simple_escape_upstream c.

Definition api_lex_acsl_ucn (cp : Z) : res Z :=
  lex_acsl_ucn cp.

Definition api_lex_acsl_ucn_upstream (cp : Z) : res Z :=
  lex_acsl_ucn_upstream cp.

Definition api_lex_utf8_step (bs : bstring) : res (bstring * bstring) :=
  lex_utf8_step bs.

Definition api_lex_utf8_greedy_upstream (bs : bstring)
  : res (bstring * bstring) :=
  lex_utf8_greedy_upstream bs.

Definition api_lex_acsl_stream_with_state (raw : list acsl_tok)
  : list acsl_lex_state * list acsl_tok :=
  lex_acsl_stream_with_state raw.

Definition api_lex_acsl_stream (raw : list acsl_tok) : list acsl_tok :=
  lex_acsl_stream raw.

Definition api_lex_acsl_stream_upstream
  (st_in : list acsl_lex_state) (raw : list acsl_tok)
  : list acsl_lex_state * list acsl_tok :=
  lex_acsl_stream_upstream st_in raw.

(* ------------------------------------------------------------------ *)
(* 6. LogicParserCore (D10 #340, D11 #341).                            *)
(* ------------------------------------------------------------------ *)

Definition api_desugar_rel_chain
  (first : acsl_expr) (steps : list (acsl_rel * acsl_expr)) : res acsl_expr :=
  desugar_rel_chain first steps.

Definition api_parse_acsl_expr (toks : list acsl_tok) : res acsl_expr :=
  parse_acsl_expr toks.

Definition api_parse_acsl_unary_plus_upstream
  (toks : list acsl_tok) : res acsl_expr :=
  parse_acsl_unary_plus_upstream toks.

Definition api_eval_acsl_expr (env : Z -> Z) (e : acsl_expr) : option Z :=
  eval_acsl_expr env e.

Definition api_acsl_expr_type
  (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : c_int_kind :=
  acsl_expr_type ty_of_var e.

Definition api_acsl_sizeof_expr
  (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : Z :=
  acsl_sizeof_expr ty_of_var e.

Definition api_acsl_sizeof_expr_upstream
  (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : Z :=
  acsl_sizeof_expr_upstream ty_of_var e.

Definition api_has_loop_assigns_for (b : Z) (annots : list loop_annot) : bool :=
  has_loop_assigns_for b annots.

Definition api_has_loop_alloc_for (b : Z) (annots : list loop_annot) : bool :=
  has_loop_alloc_for b annots.

Definition api_concat_loop_assigns_alloc
  (bhvs2 : list Z) (a2 fa2 : option (list Z)) (annots : list loop_annot)
  : list loop_annot :=
  concat_loop_assigns_alloc bhvs2 a2 fa2 annots.

Definition api_concat_loop_assigns_alloc_upstream
  (bhvs2 : list Z) (a2 fa2 : option (list Z)) (annots : list loop_annot)
  : list loop_annot :=
  concat_loop_assigns_alloc_upstream bhvs2 a2 fa2 annots.

Definition api_classify_acsl_annot (clauses : list spec_clause)
  : acsl_annot_kind :=
  classify_acsl_annot clauses.

Definition api_classify_acsl_annot_upstream (clauses : list spec_clause)
  : acsl_annot_kind :=
  classify_acsl_annot_upstream clauses.

Definition api_escape_acsl_label (s : bstring) : bstring :=
  escape_acsl_label s.

Definition api_escape_acsl_label_upstream (s : bstring) : bstring :=
  escape_acsl_label_upstream s.

Definition api_parse_inductive_cases
  (tvars : list Z) (cases_used : list (list Z)) : res (list Z) :=
  parse_inductive_cases tvars cases_used.

Definition api_parse_inductive_cases_upstream
  (tvars : list Z) (cases_used : list (list Z)) : res (list Z) :=
  parse_inductive_cases_upstream tvars cases_used.

(* ------------------------------------------------------------------ *)
(* Interface guarantees (all Closed under the global context).         *)
(* ------------------------------------------------------------------ *)

Theorem api_lex_c_int_spec : forall s lit,
  api_lex_c_int s = Ok lit -> 0 <= cil_val lit.
Proof.
  exact lex_c_int_nonneg.
Qed.

Theorem api_decode_c_hex_escape_spec : forall ec ds mv v,
  api_decode_c_hex_escape ec ds mv = Ok v -> 0 <= v <= mv.
Proof.
  exact decode_c_hex_escape_bounds.
Qed.

Theorem api_lh_scope_spec : forall env id x,
  api_lh_classify (api_lh_pop (api_lh_add_type id (api_lh_push env))) x =
  api_lh_classify env x.
Proof.
  exact lh_inner_type_restores_outer_ident.
Qed.

Theorem api_scan_line_ref_spec : forall line,
  api_scan_line_ref (line ++ [ch_cr]) = api_scan_line_ref line.
Proof.
  exact scan_line_ref_handles_crlf_and_flags.
Qed.

Theorem api_parse_param_paren_spec : forall env ret_ty id,
  api_lh_classify env id = SymType ->
  api_parse_param_paren env ret_ty id =
  ParamAbstract (CTPtr (CTFn ret_ty [CTInt CIKInt])).
Proof.
  exact parse_param_paren_typedef_is_fnptr.
Qed.

Theorem api_attach_decl_spec_spec : forall dk sid out,
  api_attach_decl_spec dk (Some sid) = Ok out -> out = Some sid.
Proof.
  exact attach_decl_spec_never_drops.
Qed.

Theorem api_pp_utf8_roundtrip_spec : forall s,
  Forall (fun b => 0 <= b < 256) s ->
  api_pp_decode_utf8 (api_pp_encode_utf8 s) = Ok s.
Proof.
  exact pp_utf8_roundtrip.
Qed.

Theorem api_pp_emit_oneline_spec : forall body,
  api_has_premature_close (api_pp_emit_oneline body) = false.
Proof.
  intro body.
  destruct (pp_emit_oneline_never_injects_code body) as [_ [_ [H _]]].
  exact H.
Qed.

Theorem api_lex_acsl_hex_escape_spec : forall digits is_wide cs,
  api_lex_acsl_hex_escape digits is_wide = Ok cs ->
  exists v, cs = [v] /\ 0 <= v <= max_hex_val is_wide.
Proof.
  exact lex_acsl_hex_single_char.
Qed.

Theorem api_lex_acsl_hex_code_spec : forall digits max_val v,
  api_lex_acsl_hex_code digits max_val = Ok v -> 0 <= v <= max_val.
Proof.
  exact lex_acsl_hex_code_bounds.
Qed.

Theorem api_acsl_wchar_trunc_value_spec : forall signed bits cs,
  0 < bits ->
  let v := api_acsl_wchar_trunc_value signed bits cs in
  (if signed then - 2 ^ (bits - 1) <= v <= 2 ^ (bits - 1) - 1
   else 0 <= v <= 2 ^ bits - 1).
Proof.
  exact acsl_wchar_trunc_value_range.
Qed.

Theorem api_lex_acsl_stream_spec : forall x,
  api_lex_acsl_stream
    [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi] =
  [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi].
Proof.
  intro x.
  destruct (lex_acsl_stream_preserves_requires_var_in_expr x) as [H _].
  exact H.
Qed.

Theorem api_concat_loop_assigns_alloc_spec : forall b bhvs2 locs2 flocs2 annots,
  z_mem b bhvs2 = true ->
  api_has_loop_assigns_for b
    (api_concat_loop_assigns_alloc bhvs2 (Some locs2) (Some flocs2) annots) = true /\
  api_has_loop_alloc_for b
    (api_concat_loop_assigns_alloc bhvs2 (Some locs2) (Some flocs2) annots) = true.
Proof.
  intros b bhvs2 locs2 flocs2 annots Hmem.
  split.
  - apply concat_loop_adds_new_assigns. exact Hmem.
  - apply concat_loop_adds_new_alloc. exact Hmem.
Qed.

Theorem api_unary_plus_sizeof_spec : forall tys c e,
  api_ty_of_list tys c = CIKChar ->
  api_parse_acsl_expr [ATokPlus; ATokIdent c] = Ok e ->
  api_acsl_sizeof_expr (api_ty_of_list tys) e = 4.
Proof.
  intros tys c e Hty Hparse.
  eapply acsl_unary_plus_promotes_char_sizeof; [exact Hty | exact Hparse].
Qed.
