From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From ParserVerified Require
  ParserTypes CLexerCore LexerhackEnv CParserCore LogicPreprocess LogicLexerCore LogicParserCore NegativeWitnesses ParserApi ParserCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of Parser_core (213 theorems).
    ParserTypes (1), CLexerCore (13), LexerhackEnv (6), CParserCore (11), LogicPreprocess (16), LogicLexerCore (22), LogicParserCore (35), NegativeWitnesses (68), ParserApi (12), ParserCompCertBridge (29). *)
(** ========================================================================= *)

(* ParserTypes (1 theorems) *)
Print Assumptions ParserTypes.bstring_eqb_iff.

(* CLexerCore (13 theorems) *)
Print Assumptions CLexerCore.lex_c_int_nonneg.
Print Assumptions CLexerCore.lex_c_int_hex_exact.
Print Assumptions CLexerCore.lex_c_int_oct_exact.
Print Assumptions CLexerCore.lex_c_int_dec_exact.
Print Assumptions CLexerCore.scan_comment_or_annot_empty_preserves_rest.
Print Assumptions CLexerCore.scan_linedir_filename_no_newline_leak.
Print Assumptions CLexerCore.scan_ghost_else_never_crashes.
Print Assumptions CLexerCore.scan_ghost_else_requires_separator.
Print Assumptions CLexerCore.step_oneline_ghost_always_exits.
Print Assumptions CLexerCore.decode_utf8_ascii_id.
Print Assumptions CLexerCore.decode_utf8_2byte_exact.
Print Assumptions CLexerCore.decode_c_hex_escape_bounds.
Print Assumptions CLexerCore.decode_c_hex_escape_rejects_upper_X.

(* LexerhackEnv (6 theorems) *)
Print Assumptions LexerhackEnv.lh_push_pop_preserves_classify.
Print Assumptions LexerhackEnv.lh_inner_type_restores_outer_ident.
Print Assumptions LexerhackEnv.lh_typedef_stack_nested_preserved.
Print Assumptions LexerhackEnv.lh_for_scope_restores_outer.
Print Assumptions LexerhackEnv.lh_ghost_proto_balanced.
Print Assumptions LexerhackEnv.scan_line_ref_handles_crlf_and_flags.

(* CParserCore (11 theorems) *)
Print Assumptions CParserCore.c_prec_mul_over_add.
Print Assumptions CParserCore.c_assoc_sub_left.
Print Assumptions CParserCore.c_prec_shift_over_rel.
Print Assumptions CParserCore.c_prec_rel_over_eq.
Print Assumptions CParserCore.c_prec_bitand_over_bitor.
Print Assumptions CParserCore.c_assoc_ternary_right.
Print Assumptions CParserCore.eval_c_expr_deterministic.
Print Assumptions CParserCore.parse_param_paren_typedef_is_fnptr.
Print Assumptions CParserCore.attach_decl_spec_never_drops.
Print Assumptions CParserCore.attach_ghost_spec_covers_all.
Print Assumptions CParserCore.attach_label_spec_entry_reachable.

(* LogicPreprocess (16 theorems) *)
Print Assumptions LogicPreprocess.pp_scan_ignores_annot_in_string.
Print Assumptions LogicPreprocess.pp_scan_ignores_annot_in_char.
Print Assumptions LogicPreprocess.pp_scan_ignores_annot_in_comment.
Print Assumptions LogicPreprocess.pp_scan_ignores_annot_in_oneline_comment.
Print Assumptions LogicPreprocess.pp_scan_ignores_doxygen.
Print Assumptions LogicPreprocess.pp_emit_oneline_never_injects_code.
Print Assumptions LogicPreprocess.pp_emit_oneline_upstream_premature_close.
Print Assumptions LogicPreprocess.pp_emit_oneline_scan_roundtrip.
Print Assumptions LogicPreprocess.pp_encode_utf8_ascii.
Print Assumptions LogicPreprocess.pp_utf8_roundtrip.
Print Assumptions LogicPreprocess.pp_decode_utf8_no_crash.
Print Assumptions LogicPreprocess.pp_utf8_upstream_defects.
Print Assumptions LogicPreprocess.pp_strip_line_directive_preserves_non_hash.
Print Assumptions LogicPreprocess.pp_strip_line_directive_drops_hash.
Print Assumptions LogicPreprocess.pp_close_annot_comment_no_splice.
Print Assumptions LogicPreprocess.pp_close_annot_comment_upstream_splices.

(* LogicLexerCore (22 theorems) *)
Print Assumptions LogicLexerCore.pop_lex_state_pops_one.
Print Assumptions LogicLexerCore.lex_acsl_hex_single_char.
Print Assumptions LogicLexerCore.lex_acsl_hex_no_crash.
Print Assumptions LogicLexerCore.lex_acsl_hex_041_is_65.
Print Assumptions LogicLexerCore.lex_acsl_hex_wide_1234_is_4660.
Print Assumptions LogicLexerCore.lex_acsl_oct_escape_bounds.
Print Assumptions LogicLexerCore.lex_acsl_oct_escape_no_crash.
Print Assumptions LogicLexerCore.lex_acsl_hex_code_bounds.
Print Assumptions LogicLexerCore.lex_acsl_hex_code_no_crash.
Print Assumptions LogicLexerCore.lex_acsl_oct_code_bounds.
Print Assumptions LogicLexerCore.lex_acsl_oct_code_no_crash.
Print Assumptions LogicLexerCore.acsl_wchar_trunc_value_range.
Print Assumptions LogicLexerCore.acsl_wchar_trunc_value_ffffffff.
Print Assumptions LogicLexerCore.lex_acsl_simple_escape_rejects_unknown.
Print Assumptions LogicLexerCore.lex_acsl_simple_escape_upstream_falls_through.
Print Assumptions LogicLexerCore.lex_acsl_ucn_valid_scalar.
Print Assumptions LogicLexerCore.lex_acsl_ucn_no_crash.
Print Assumptions LogicLexerCore.lex_acsl_oct_ucn_upstream_crashes.
Print Assumptions LogicLexerCore.lex_utf8_step_splits_consecutive_ops.
Print Assumptions LogicLexerCore.lex_utf8_step_preserves_concat.
Print Assumptions LogicLexerCore.lex_utf8_step_no_crash.
Print Assumptions LogicLexerCore.lex_acsl_stream_fresh_state_no_leak.
Print Assumptions LogicLexerCore.lex_acsl_stream_preserves_check_var_in_ternary.
Print Assumptions LogicLexerCore.lex_acsl_stream_preserves_requires_var_in_expr.
Print Assumptions LogicLexerCore.lex_acsl_stream_merges_clause_header.
Print Assumptions LogicLexerCore.lex_acsl_stream_upstream_eats_requires_var.
Print Assumptions LogicLexerCore.lex_acsl_stream_nested_parens_in_ternary.
Print Assumptions LogicLexerCore.lex_acsl_stream_upstream_leaks_ternary_state.

(* LogicParserCore (35 theorems) *)
Print Assumptions LogicParserCore.acsl_prec_and_over_or.
Print Assumptions LogicParserCore.acsl_prec_and_over_or_left.
Print Assumptions LogicParserCore.acsl_assoc_imp_right.
Print Assumptions LogicParserCore.acsl_assoc_iff_left.
Print Assumptions LogicParserCore.acsl_prec_rel_over_and.
Print Assumptions LogicParserCore.acsl_prec_mul_over_add.
Print Assumptions LogicParserCore.acsl_assoc_ternary_right.
Print Assumptions LogicParserCore.acsl_unary_plus_promotes_char_sizeof.
Print Assumptions LogicParserCore.acsl_unary_plus_upstream_erases_promotion.
Print Assumptions LogicParserCore.acsl_sizeof_expr_upstream_erases_uplus.
Print Assumptions LogicParserCore.desugar_rel_chain_monotone_lt_sound.
Print Assumptions LogicParserCore.desugar_rel_chain_monotone_lt_eval_vars.
Print Assumptions LogicParserCore.desugar_rel_chain_rejects_mixed_lt_gt.
Print Assumptions LogicParserCore.desugar_rel_chain_rejects_eq_ne.
Print Assumptions LogicParserCore.desugar_rel_chain_rejects_ne_ne.
Print Assumptions LogicParserCore.desugar_rel_chain_rejects_lt_eq_gt.
Print Assumptions LogicParserCore.desugar_rel_chain_single_ne_ok.
Print Assumptions LogicParserCore.parse_acsl_expr_rel_chain_lt_le.
Print Assumptions LogicParserCore.parse_acsl_expr_rejects_mixed_rel_chain.
Print Assumptions LogicParserCore.concat_loop_preserves_existing_assigns.
Print Assumptions LogicParserCore.concat_loop_preserves_existing_alloc.
Print Assumptions LogicParserCore.concat_loop_adds_new_assigns.
Print Assumptions LogicParserCore.concat_loop_adds_new_alloc.
Print Assumptions LogicParserCore.concat_loop_upstream_drops_assigns_witness.
Print Assumptions LogicParserCore.concat_loop_upstream_drops_alloc_witness.
Print Assumptions LogicParserCore.classify_acsl_annot_preserves_non_ext_clauses.
Print Assumptions LogicParserCore.classify_acsl_annot_upstream_drops_leading_ext.
Print Assumptions LogicParserCore.escape_acsl_label_no_backslash3.
Print Assumptions LogicParserCore.escape_acsl_label_escapes_leading_squote.
Print Assumptions LogicParserCore.escape_acsl_label_escapes_leading_dquote.
Print Assumptions LogicParserCore.escape_acsl_label_upstream_corrupts_squote.
Print Assumptions LogicParserCore.parse_inductive_cases_restores_scope.
Print Assumptions LogicParserCore.parse_inductive_cases_keeps_tvars_in_scope.
Print Assumptions LogicParserCore.parse_inductive_cases_rejects_unbound_tvar.
Print Assumptions LogicParserCore.parse_inductive_cases_upstream_rejects_poly.

(* NegativeWitnesses (68 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_clexer_comment_eat_empty_annot.
Print Assumptions NegativeWitnesses.fixed_clexer_comment_eat_empty_annot_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_comment_eat_linedir.
Print Assumptions NegativeWitnesses.fixed_clexer_comment_eat_linedir_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_comment_eat_ghostelse.
Print Assumptions NegativeWitnesses.fixed_clexer_comment_eat_ghostelse_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_comment_eat_oneline_ghost.
Print Assumptions NegativeWitnesses.fixed_clexer_comment_eat_oneline_ghost_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_wide_hex_escape_utf8.
Print Assumptions NegativeWitnesses.fixed_clexer_wide_hex_escape_utf8_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_wide_hex_escape_upper_X.
Print Assumptions NegativeWitnesses.fixed_clexer_wide_hex_escape_upper_X_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_clexer_wide_hex_escape_wrap64.
Print Assumptions NegativeWitnesses.fixed_clexer_wide_hex_escape_wrap64_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cparser_param_typedef.
Print Assumptions NegativeWitnesses.fixed_cparser_param_typedef_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cparser_spec_drop_misattach_typedef.
Print Assumptions NegativeWitnesses.fixed_cparser_spec_drop_misattach_typedef_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cparser_spec_drop_misattach_ghost.
Print Assumptions NegativeWitnesses.fixed_cparser_spec_drop_misattach_ghost_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cparser_spec_drop_misattach_label.
Print Assumptions NegativeWitnesses.fixed_cparser_spec_drop_misattach_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lexerhack_context_desync_add_type.
Print Assumptions NegativeWitnesses.fixed_lexerhack_context_desync_add_type_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lexerhack_context_desync_typedef_decl.
Print Assumptions NegativeWitnesses.fixed_lexerhack_context_desync_typedef_decl_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lexerhack_context_desync_for_init.
Print Assumptions NegativeWitnesses.fixed_lexerhack_context_desync_for_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lexerhack_context_desync_ghost_proto.
Print Assumptions NegativeWitnesses.fixed_lexerhack_context_desync_ghost_proto_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lexerhack_context_desync_parse_env.
Print Assumptions NegativeWitnesses.fixed_lexerhack_context_desync_parse_env_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_preprocess_oneline_inject.
Print Assumptions NegativeWitnesses.fixed_logic_preprocess_oneline_inject_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_preprocess_sentinels_linedrop_collision.
Print Assumptions NegativeWitnesses.refute_buggy_logic_preprocess_sentinels_linedrop_crash.
Print Assumptions NegativeWitnesses.fixed_logic_preprocess_sentinels_linedrop_utf8_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_preprocess_sentinels_linedrop_linedrop.
Print Assumptions NegativeWitnesses.fixed_logic_preprocess_sentinels_linedrop_linedrop_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_preprocess_sentinels_linedrop_splice.
Print Assumptions NegativeWitnesses.fixed_logic_preprocess_sentinels_linedrop_splice_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_hex_narrow.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_hex_wide.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_hex_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_oct_crash.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_oct_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_wchar_trunc.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_wchar_trunc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_narrow_hex_range.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_narrow_hex_range_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_ucn_crash.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_ucn_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_hex_oct_ucn_utf8_greedy.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_hex_oct_ucn_utf8_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_logic_lexer_hex_oct_ucn_values.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_check_merge_stack_merge.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_check_merge_stack_merge_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_lexer_check_merge_stack_leak.
Print Assumptions NegativeWitnesses.fixed_logic_lexer_check_merge_stack_leak_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_logic_lexer_check_merge_stack_downstream_colon2.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_loop_ext_drop_assigns.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_loop_ext_drop_alloc.
Print Assumptions NegativeWitnesses.fixed_logic_parser_loop_ext_drop_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_logic_parser_loop_ext_drop_alloc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_loop_ext_drop_ext.
Print Assumptions NegativeWitnesses.fixed_logic_parser_loop_ext_drop_ext_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_unary_plus_sizeof.
Print Assumptions NegativeWitnesses.fixed_logic_parser_unary_plus_sizeof_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_unary_plus_label.
Print Assumptions NegativeWitnesses.fixed_logic_parser_unary_plus_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_parser_unary_plus_inductive.
Print Assumptions NegativeWitnesses.fixed_logic_parser_unary_plus_inductive_satisfies_spec.

(* ParserApi (12 theorems) *)
Print Assumptions ParserApi.api_lex_c_int_spec.
Print Assumptions ParserApi.api_decode_c_hex_escape_spec.
Print Assumptions ParserApi.api_lh_scope_spec.
Print Assumptions ParserApi.api_scan_line_ref_spec.
Print Assumptions ParserApi.api_parse_param_paren_spec.
Print Assumptions ParserApi.api_attach_decl_spec_spec.
Print Assumptions ParserApi.api_pp_utf8_roundtrip_spec.
Print Assumptions ParserApi.api_pp_emit_oneline_spec.
Print Assumptions ParserApi.api_lex_acsl_hex_escape_spec.
Print Assumptions ParserApi.api_lex_acsl_hex_code_spec.
Print Assumptions ParserApi.api_acsl_wchar_trunc_value_spec.
Print Assumptions ParserApi.api_lex_acsl_stream_spec.
Print Assumptions ParserApi.api_concat_loop_assigns_alloc_spec.
Print Assumptions ParserApi.api_unary_plus_sizeof_spec.

(* ParserCompCertBridge (29 theorems) *)
Print Assumptions ParserCompCertBridge.bridge_lex_c_int_u64_exact.
Print Assumptions ParserCompCertBridge.bridge_lex_c_int_i32_exact.
Print Assumptions ParserCompCertBridge.bridge_lex_c_int_radices_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_hex_u64_int64.
Print Assumptions ParserCompCertBridge.bridge_hex_escape_u64_wraparound_compcert.
Print Assumptions ParserCompCertBridge.bridge_q_of_binary_b2r.
Print Assumptions ParserCompCertBridge.bridge_hex_float_0x1_8p1_exact.
Print Assumptions ParserCompCertBridge.bridge_dec_float_0_5_exact.
Print Assumptions ParserCompCertBridge.bridge_dec_float_0_1_inexact.
Print Assumptions ParserCompCertBridge.bridge_eval_c_add_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_sub_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_mul_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_div_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_mod_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_and_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_xor_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_or_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_div_neg7_2_compcert.
Print Assumptions ParserCompCertBridge.bridge_eval_c_cop_sem_div.
Print Assumptions ParserCompCertBridge.bridge_eval_c_cop_sem_mod.
Print Assumptions ParserCompCertBridge.bridge_eval_c_cop_sem_bitwise.
Print Assumptions ParserCompCertBridge.bridge_parse_c_expr_prec_compcert.
Print Assumptions ParserCompCertBridge.bridge_c_int_kind_sizeof.
Print Assumptions ParserCompCertBridge.bridge_int_promote_typeconv.
Print Assumptions ParserCompCertBridge.bridge_usual_arith_conv_compcert.
Print Assumptions ParserCompCertBridge.bridge_unary_plus_promotion_compcert.
Print Assumptions ParserCompCertBridge.bridge_fn_param_decay_typeconv.
Print Assumptions ParserCompCertBridge.bridge_param_typedef_distinct_compcert_type.
Print Assumptions ParserCompCertBridge.bridge_param_ident_agrees_compcert_type.

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Int32 Int64.

Extract Inductive positive => "Zarith_shim.z"
  [ "Zarith_shim.z_2p1"
    "Zarith_shim.z_2p"
    "Zarith_shim.z_one" ]
  "Zarith_shim.z_pos_case".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" "Zarith_shim.z_opp" ]
  "Zarith_shim.z_case".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" ]
  "Zarith_shim.z_n_case".

Extract Inductive nat => "int"
  [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n = 0 then fO () else fS (n - 1))".

Extract Inductive comparison => "int"
  [ "0" "(-1)" "1" ]
  "(fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())".

Extract Inlined Constant Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Z.abs => "Zarith_shim.z_abs".
Extract Inlined Constant Z.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Z.pred => "Zarith_shim.z_pred".
Extract Inlined Constant Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Z.geb => "Zarith_shim.z_geb".
Extract Inlined Constant Z.gtb => "Zarith_shim.z_gtb".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo =>
  "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.land => "Zarith_shim.z_land".
Extract Inlined Constant Z.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Z.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Z.lnot => "Zarith_shim.z_lnot".
Extract Inlined Constant Z.log2 => "Zarith_shim.z_log2".
Extract Inlined Constant Z.shiftr => "Zarith_shim.z_shiftr".
Extract Inlined Constant Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".

Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".

Extract Inlined Constant Corelib.BinNums.IntDef.Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(* PARSER_CORE: 97 operations (60 verified + 37 _upstream). *)
Extraction "parser_core_rocq.ml"
  ParserApi.api_env_of_list
  ParserApi.api_ty_of_list
  ParserApi.api_lex_c_int
  ParserApi.api_scan_comment_or_annot
  ParserApi.api_scan_comment_or_annot_upstream
  ParserApi.api_scan_linedir_filename
  ParserApi.api_scan_linedir_filename_upstream
  ParserApi.api_scan_ghost_else
  ParserApi.api_scan_ghost_else_upstream
  ParserApi.api_step_oneline_ghost
  ParserApi.api_step_oneline_ghost_upstream
  ParserApi.api_decode_utf8_codepoints
  ParserApi.api_decode_utf8_bytes_upstream
  ParserApi.api_decode_c_hex_escape
  ParserApi.api_decode_c_hex_escape_upstream
  ParserApi.api_lh_empty
  ParserApi.api_lh_push
  ParserApi.api_lh_pop
  ParserApi.api_lh_add_type
  ParserApi.api_lh_add_ident
  ParserApi.api_lh_classify
  ParserApi.api_lh_enter_typedef
  ParserApi.api_lh_exit_typedef
  ParserApi.api_lh_is_typedef
  ParserApi.api_lh_eval_for_scope
  ParserApi.api_lh_eval_ghost_proto
  ParserApi.api_scan_line_ref
  ParserApi.api_lh_empty_upstream
  ParserApi.api_lh_push_upstream
  ParserApi.api_lh_pop_upstream
  ParserApi.api_lh_add_type_upstream
  ParserApi.api_lh_add_ident_upstream
  ParserApi.api_lh_classify_upstream
  ParserApi.api_lh_typedef_nested_upstream
  ParserApi.api_lh_ghost_proto_upstream
  ParserApi.api_lh_for_init_upstream
  ParserApi.api_scan_line_ref_upstream
  ParserApi.api_parse_c_expr
  ParserApi.api_eval_c_expr
  ParserApi.api_parse_param_paren
  ParserApi.api_parse_param_paren_upstream
  ParserApi.api_attach_decl_spec
  ParserApi.api_attach_decl_spec_upstream
  ParserApi.api_attach_ghost_spec
  ParserApi.api_attach_ghost_spec_upstream
  ParserApi.api_attach_label_spec
  ParserApi.api_attach_label_spec_upstream
  ParserApi.api_stmts_inside_contract
  ParserApi.api_jump_target_stmt
  ParserApi.api_pp_scan_annotations
  ParserApi.api_pp_emit_oneline
  ParserApi.api_pp_emit_oneline_upstream
  ParserApi.api_has_premature_close
  ParserApi.api_pp_encode_utf8
  ParserApi.api_pp_encode_utf8_upstream
  ParserApi.api_pp_decode_utf8
  ParserApi.api_pp_decode_utf8_upstream
  ParserApi.api_pp_strip_line_directive
  ParserApi.api_pp_strip_line_directive_upstream
  ParserApi.api_pp_close_annot_comment
  ParserApi.api_pp_close_annot_comment_upstream
  ParserApi.api_ends_with_line_splice
  ParserApi.api_lex_acsl_hex_escape
  ParserApi.api_lex_acsl_hex_escape_upstream
  ParserApi.api_acsl_char_list_value
  ParserApi.api_lex_acsl_oct_escape
  ParserApi.api_lex_acsl_oct_escape_upstream
  ParserApi.api_lex_acsl_hex_code
  ParserApi.api_lex_acsl_oct_code
  ParserApi.api_acsl_char_code_in_range
  ParserApi.api_acsl_wchar_trunc_value
  ParserApi.api_lex_acsl_simple_escape
  ParserApi.api_lex_acsl_simple_escape_upstream
  ParserApi.api_lex_acsl_ucn
  ParserApi.api_lex_acsl_ucn_upstream
  ParserApi.api_lex_utf8_step
  ParserApi.api_lex_utf8_greedy_upstream
  ParserApi.api_lex_acsl_stream_with_state
  ParserApi.api_lex_acsl_stream
  ParserApi.api_lex_acsl_stream_upstream
  ParserApi.api_desugar_rel_chain
  ParserApi.api_parse_acsl_expr
  ParserApi.api_parse_acsl_unary_plus_upstream
  ParserApi.api_eval_acsl_expr
  ParserApi.api_acsl_expr_type
  ParserApi.api_acsl_sizeof_expr
  ParserApi.api_acsl_sizeof_expr_upstream
  ParserApi.api_has_loop_assigns_for
  ParserApi.api_has_loop_alloc_for
  ParserApi.api_concat_loop_assigns_alloc
  ParserApi.api_concat_loop_assigns_alloc_upstream
  ParserApi.api_classify_acsl_annot
  ParserApi.api_classify_acsl_annot_upstream
  ParserApi.api_escape_acsl_label
  ParserApi.api_escape_acsl_label_upstream
  ParserApi.api_parse_inductive_cases
  ParserApi.api_parse_inductive_cases_upstream.
