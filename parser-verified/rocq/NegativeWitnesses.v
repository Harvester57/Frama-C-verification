(* NegativeWitnesses.v -- Stage 45 (Parser_core).

   Refutations of the 11 live Frama-C 35.0~~dev (Bromine) C & ACSL front-end
   parsing defects confirmed by [../diff/live/manifest.json] (#331-#341).

   For every defect, this file proves paired theorems:
   - [refute_buggy_<stem>*]: the faithful model of the upstream rule violates
     its specification (stated as a negation [~ ...]);
   - [fixed_<stem>*_satisfies_spec]: the verified rule satisfies the same
     specification.
   [companion_<stem>_*] theorems record concrete witness values.

   Catalogue (one line per defect; parsed by verify.sh gate 6):

   WITNESS stem=clexer_comment_eat class=bug lines=src/kernel/internals/parsing/clexer.mll:338-340,391-405,483-487,775-781,817,891-894 diff=bug_clexer_comment_eat
   WITNESS stem=clexer_wide_hex_escape class=bug lines=src/kernel/internals/parsing/clexer.mll:285-294,461,544-566,797-814 diff=bug_clexer_wide_hex_escape
   WITNESS stem=cparser_param_typedef class=bug lines=src/kernel/internals/parsing/cparser.mly:1363-1386,1409-1421,1486-1507 diff=bug_cparser_param_typedef
   WITNESS stem=cparser_spec_drop_misattach class=bug lines=src/kernel/internals/parsing/cparser.mly:110-115,900-953,980-994,1069-1078 diff=bug_cparser_spec_drop_misattach
   WITNESS stem=lexerhack_context_desync class=bug lines=src/kernel/internals/parsing/clexer.mll:217-250,src/kernel/internals/parsing/cparser.mly:1064,1135,src/kernel/internals/parsing/parse_env.ml:54-69 diff=bug_lexerhack_context_desync
   WITNESS stem=logic_preprocess_oneline_inject class=bug lines=src/kernel/internals/parsing/logic_preprocess.mll:135-139,477-503 diff=bug_logic_preprocess_oneline_inject
   WITNESS stem=logic_preprocess_sentinels_linedrop class=bug lines=src/kernel/internals/parsing/logic_preprocess.mll:47-72,119-124,170-173,365-444,496-503 diff=bug_logic_preprocess_sentinels_linedrop
   WITNESS stem=logic_lexer_hex_oct_ucn class=bug lines=src/kernel/internals/parsing/logic_lexer.mll:68-91,275,390-393,440-446,521-570 diff=bug_logic_lexer_hex_oct_ucn
   WITNESS stem=logic_lexer_check_merge_stack class=bug lines=src/kernel/internals/parsing/logic_lexer.mll:15-24,297-318,425-432,474-479,511-518,627-654 diff=bug_logic_lexer_check_merge_stack
   WITNESS stem=logic_parser_loop_ext_drop class=bug lines=src/kernel/internals/parsing/logic_parser.mly:213-270,1490-1494,1522,1561-1594,2115-2130 diff=bug_logic_parser_loop_ext_drop
   WITNESS stem=logic_parser_unary_plus class=bug lines=src/kernel/internals/parsing/logic_parser.mly:115-138,277-282,607,1829-1834,1957-1965 diff=bug_logic_parser_unary_plus

   Zero custom axioms, zero admitted proofs. Every Theorem is strictly
   Closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import
  ParserTypes CLexerCore LexerhackEnv CParserCore
  LogicPreprocess LogicLexerCore LogicParserCore.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* D1 (#331): clexer comment/annot eat, #line backslash, ghostelse, //@ ghost *)
(* ========================================================================= *)

Definition empty_annot_spec
  (f : bstring -> res (bool * bstring * bstring)) : Prop :=
  forall rest,
    f ([ch_slash; ch_star; ch_at; ch_star; ch_slash] ++ rest) =
    Ok (true, [], rest).

Theorem refute_buggy_clexer_comment_eat_empty_annot :
  ~ empty_annot_spec scan_comment_or_annot_upstream.
Proof.
  intro H.
  specialize (H [ch_x; ch_semi; ch_star; ch_slash]).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_clexer_comment_eat_empty_annot_satisfies_spec :
  empty_annot_spec scan_comment_or_annot.
Proof.
  exact scan_comment_or_annot_empty_preserves_rest.
Qed.

Definition linedir_no_nl_spec
  (f : bstring -> res (bstring * bstring)) : Prop :=
  forall s fname rest,
    f s = Ok (fname, rest) -> ~ In ch_nl fname.

(* Witness string: opening quote, a, two backslashes, quote, newline, x, quote. *)
Definition d1_linedir_witness : bstring :=
  [ch_dquote; ch_a; ch_bslash; ch_bslash; ch_dquote; ch_nl; ch_x; ch_dquote].

Theorem refute_buggy_clexer_comment_eat_linedir :
  ~ linedir_no_nl_spec scan_linedir_filename_upstream.
Proof.
  intro H.
  specialize (H d1_linedir_witness
                [ch_a; ch_bslash; ch_dquote; ch_nl; ch_x] [] eq_refl).
  apply H. simpl. right; right; right; left. reflexivity.
Qed.

Theorem fixed_clexer_comment_eat_linedir_satisfies_spec :
  linedir_no_nl_spec scan_linedir_filename.
Proof.
  exact scan_linedir_filename_no_newline_leak.
Qed.

Definition ghost_else_no_crash_spec (f : bstring -> res bool) : Prop :=
  forall s, f s <> Err ErrCrash.

Definition d1_else_kw : bstring :=
  [CLexerCore.ch_e; CLexerCore.ch_l; CLexerCore.ch_s; CLexerCore.ch_e].

Theorem refute_buggy_clexer_comment_eat_ghostelse :
  ~ ghost_else_no_crash_spec scan_ghost_else_upstream.
Proof.
  intro H. exact (H d1_else_kw eq_refl).
Qed.

Theorem fixed_clexer_comment_eat_ghostelse_satisfies_spec :
  ghost_else_no_crash_spec scan_ghost_else.
Proof.
  exact scan_ghost_else_never_crashes.
Qed.

Definition oneline_ghost_exit_spec (f : bool -> bool -> bool) : Prop :=
  forall g a, f g a = false.

Theorem refute_buggy_clexer_comment_eat_oneline_ghost :
  ~ oneline_ghost_exit_spec step_oneline_ghost_upstream.
Proof.
  intro H. specialize (H true true). discriminate.
Qed.

Theorem fixed_clexer_comment_eat_oneline_ghost_satisfies_spec :
  oneline_ghost_exit_spec step_oneline_ghost.
Proof.
  exact step_oneline_ghost_always_exits.
Qed.

(* ========================================================================= *)
(* D2 (#332): clexer UTF-8 wide literal split, \X escape, 64-bit hex wrap    *)
(* ========================================================================= *)

Definition utf8_2byte_spec (f : bstring -> res (list Z)) : Prop :=
  forall b1 b2,
    194 <= b1 <= 223 ->
    128 <= b2 <= 191 ->
    f [b1; b2] = Ok [(b1 - 192) * 64 + (b2 - 128)].

Theorem refute_buggy_clexer_wide_hex_escape_utf8 :
  ~ utf8_2byte_spec decode_utf8_bytes_upstream.
Proof.
  intro H.
  specialize (H 195 169 ltac:(lia) ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_clexer_wide_hex_escape_utf8_satisfies_spec :
  utf8_2byte_spec decode_utf8_codepoints.
Proof.
  exact decode_utf8_2byte_exact.
Qed.

Definition c_hex_reject_upper_spec (f : Z -> bstring -> Z -> res Z) : Prop :=
  forall ds mv, f ch_X ds mv = Err ErrInvalidEscape.

Theorem refute_buggy_clexer_wide_hex_escape_upper_X :
  ~ c_hex_reject_upper_spec decode_c_hex_escape_upstream.
Proof.
  intro H.
  specialize (H [LogicPreprocess.ch_4; CLexerCore.ch_1] 255).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_clexer_wide_hex_escape_upper_X_satisfies_spec :
  c_hex_reject_upper_spec decode_c_hex_escape.
Proof.
  exact decode_c_hex_escape_rejects_upper_X.
Qed.

Definition c_hex_no_wrap_spec (f : Z -> bstring -> Z -> res Z) : Prop :=
  forall ds mv v,
    f ch_x ds mv = Ok v ->
    eval_hex_digits_res 0 ds = Ok v /\ 0 <= v <= mv.

(* Witness hex digits: 0x10000000000000041 (17 digits, wraps mod 2^64 to 65). *)
Definition d2_wrap64_digits : bstring :=
  [CLexerCore.ch_1; ch_0; ch_0; ch_0; ch_0; ch_0; ch_0; ch_0;
   ch_0; ch_0; ch_0; ch_0; ch_0; ch_0; ch_0; LogicPreprocess.ch_4; CLexerCore.ch_1].

Theorem refute_buggy_clexer_wide_hex_escape_wrap64 :
  ~ c_hex_no_wrap_spec decode_c_hex_escape_upstream.
Proof.
  intro H.
  destruct (H d2_wrap64_digits 255 65 eq_refl) as [Heval _].
  vm_compute in Heval. discriminate.
Qed.

Theorem fixed_clexer_wide_hex_escape_wrap64_satisfies_spec :
  c_hex_no_wrap_spec decode_c_hex_escape.
Proof.
  intros ds mv v H.
  split.
  - unfold decode_c_hex_escape in H.
    rewrite Z.eqb_refl in H.
    destruct ds as [| b tl]; [discriminate |].
    destruct (eval_hex_digits_res 0 (b :: tl)) as [val | e] eqn:Ev; [| discriminate].
    destruct (Z.leb val mv); [| discriminate].
    inversion H; subst; reflexivity.
  - eapply decode_c_hex_escape_bounds. exact H.
Qed.

(* ========================================================================= *)
(* D3 (#333): cparser ISO C99 6.7.5.3p11 int (T) parameter disambiguation    *)
(* ========================================================================= *)

Definition param_paren_spec
  (f : lh_env -> c_type -> Z -> c_param_decl) : Prop :=
  forall env ret_ty id,
    lh_classify env id = SymType ->
    f env ret_ty id = ParamAbstract (CTPtr (CTFn ret_ty [CTInt CIKInt])).

Theorem refute_buggy_cparser_param_typedef :
  ~ param_paren_spec parse_param_paren_upstream.
Proof.
  intro H.
  specialize (H (lh_add_type 1 lh_empty) (CTInt CIKInt) 1 eq_refl).
  discriminate.
Qed.

Theorem fixed_cparser_param_typedef_satisfies_spec :
  param_paren_spec parse_param_paren.
Proof.
  exact parse_param_paren_typedef_is_fnptr.
Qed.

(* ========================================================================= *)
(* D4 (#334): cparser spec drop on typedef/local, ghost narrowing, label     *)
(* ========================================================================= *)

Definition decl_spec_no_drop_spec
  (f : c_decl_kind -> option Z -> res (option Z)) : Prop :=
  forall dk sid out,
    f dk (Some sid) = Ok out -> out = Some sid.

Theorem refute_buggy_cparser_spec_drop_misattach_typedef :
  ~ decl_spec_no_drop_spec attach_decl_spec_upstream.
Proof.
  intro H.
  specialize (H DeclTypedef 1 None eq_refl).
  discriminate.
Qed.

Theorem fixed_cparser_spec_drop_misattach_typedef_satisfies_spec :
  decl_spec_no_drop_spec attach_decl_spec.
Proof.
  exact attach_decl_spec_never_drops.
Qed.

Definition ghost_spec_cover_spec
  (f : Z -> list c_stmt_item -> c_stmt_item) : Prop :=
  forall sid stmts s,
    In s stmts ->
    In s (stmts_inside_contract sid (f sid stmts)).

Theorem refute_buggy_cparser_spec_drop_misattach_ghost :
  ~ ghost_spec_cover_spec attach_ghost_spec_upstream.
Proof.
  intro H.
  specialize (H 1 [StmtAssign 1; StmtAssign 2] (StmtAssign 2)).
  assert (Hin : In (StmtAssign 2) [StmtAssign 1; StmtAssign 2])
    by (right; left; reflexivity).
  specialize (H Hin). simpl in H.
  destruct H as [Heq | []]. discriminate.
Qed.

Theorem fixed_cparser_spec_drop_misattach_ghost_satisfies_spec :
  ghost_spec_cover_spec attach_ghost_spec.
Proof.
  exact attach_ghost_spec_covers_all.
Qed.

Definition label_spec_entry_spec
  (f : Z -> Z -> c_stmt_item -> c_stmt_item) : Prop :=
  forall sid lbl body,
    jump_target_stmt lbl (f sid lbl body) = Some (StmtContract sid body).

Theorem refute_buggy_cparser_spec_drop_misattach_label :
  ~ label_spec_entry_spec attach_label_spec_upstream.
Proof.
  intro H.
  specialize (H 1 10 (StmtAssign 2)).
  simpl in H. discriminate.
Qed.

Theorem fixed_cparser_spec_drop_misattach_label_satisfies_spec :
  label_spec_entry_spec attach_label_spec.
Proof.
  exact attach_label_spec_entry_reachable.
Qed.

(* ========================================================================= *)
(* D5 (#335): lexerhack add_type/typedef_decl/for-init/ghost & Parse_env     *)
(* ========================================================================= *)

Theorem refute_buggy_lexerhack_context_desync_add_type :
  ~ (forall env id x,
       lh_classify_upstream (lh_pop_upstream (lh_add_type_upstream id (lh_push_upstream env))) x =
       lh_classify_upstream env x).
Proof.
  intro H.
  specialize (H lh_empty_upstream 1 1).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lexerhack_context_desync_add_type_satisfies_spec :
  forall env id x,
    lh_classify (lh_pop (lh_add_type id (lh_push env))) x = lh_classify env x.
Proof.
  exact lh_inner_type_restores_outer_ident.
Qed.

Theorem refute_buggy_lexerhack_context_desync_typedef_decl :
  ~ (forall env,
       lhu_typedef_decl env = true ->
       lhu_typedef_decl (lh_typedef_nested_upstream env) = true).
Proof.
  intro H.
  specialize (H (mkLHEnvUp [] [[]] true) eq_refl).
  discriminate.
Qed.

Theorem fixed_lexerhack_context_desync_typedef_decl_satisfies_spec :
  forall env,
    lh_is_typedef (lh_exit_typedef (lh_enter_typedef (lh_enter_typedef env true) false)) = true.
Proof.
  exact lh_typedef_stack_nested_preserved.
Qed.

Theorem refute_buggy_lexerhack_context_desync_for_init :
  ~ (forall env id x,
       lh_classify_upstream (lh_for_init_upstream env id) x =
       lh_classify_upstream env x).
Proof.
  intro H.
  specialize (H (lh_add_type_upstream 1 lh_empty_upstream) 1 1).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lexerhack_context_desync_for_init_satisfies_spec :
  forall env init_id x,
    lh_classify (lh_eval_for_scope env init_id) x = lh_classify env x.
Proof.
  exact lh_for_scope_restores_outer.
Qed.

Theorem refute_buggy_lexerhack_context_desync_ghost_proto :
  ~ (forall env params,
       List.length (lhu_undo (lh_ghost_proto_upstream env params)) =
       List.length (lhu_undo env)).
Proof.
  intro H.
  specialize (H lh_empty_upstream [1]).
  simpl in H. discriminate.
Qed.

Theorem fixed_lexerhack_context_desync_ghost_proto_satisfies_spec :
  forall env params,
    lh_frames (lh_eval_ghost_proto env params) = lh_frames env.
Proof.
  exact lh_ghost_proto_balanced.
Qed.

(* Witness #line reference with two GCC flags: # 1 "a" 1 3 *)
Definition d5_line_ref_two_flags : bstring :=
  [ch_hash; ch_space; CLexerCore.ch_1; ch_space; ch_dquote; ch_a; ch_dquote;
   ch_space; CLexerCore.ch_1; ch_space; LogicPreprocess.ch_3].

Definition line_ref_crlf_flags_spec (f : bstring -> option bstring) : Prop :=
  (forall line, f (line ++ [ch_cr]) = f line) /\
  f d5_line_ref_two_flags = Some [ch_a].

Theorem refute_buggy_lexerhack_context_desync_parse_env :
  ~ line_ref_crlf_flags_spec scan_line_ref_upstream.
Proof.
  intros [_ Hflags].
  vm_compute in Hflags. discriminate.
Qed.

Theorem fixed_lexerhack_context_desync_parse_env_satisfies_spec :
  line_ref_crlf_flags_spec scan_line_ref.
Proof.
  split.
  - exact scan_line_ref_handles_crlf_and_flags.
  - vm_compute. reflexivity.
Qed.

(* ========================================================================= *)
(* D6 (#336): logic_preprocess //@ ... */ one-line code injection            *)
(* ========================================================================= *)

Definition oneline_no_inject_spec (f : bstring -> bstring) : Prop :=
  forall body, has_premature_close (f body) = false.

(* Witness body inside //@: "*/x=0;" *)
Definition d6_inject_body : bstring :=
  [ch_star; ch_slash; ch_x; ch_eq; ch_0; ch_semi].

Theorem refute_buggy_logic_preprocess_oneline_inject :
  ~ oneline_no_inject_spec pp_emit_oneline_upstream.
Proof.
  intro H.
  specialize (H d6_inject_body).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_preprocess_oneline_inject_satisfies_spec :
  oneline_no_inject_spec pp_emit_oneline.
Proof.
  intro body.
  destruct (pp_emit_oneline_never_injects_code body) as [_ [_ [H _]]].
  exact H.
Qed.

(* ========================================================================= *)
(* D7 (#337): logic_preprocess sentinels, Char.chr crash, -P drop, \ splice  *)
(* ========================================================================= *)

Definition utf8_codec_roundtrip_spec
  (enc : bstring -> bstring) (dec : bstring -> res bstring) : Prop :=
  forall s,
    Forall (fun b => 0 <= b < 256) s ->
    dec (enc s) = Ok s.

Definition d7_sentinel_input : bstring :=
  fc_utf8_prefix ++ [LogicPreprocess.ch_6; LogicPreprocess.ch_5].

Theorem refute_buggy_logic_preprocess_sentinels_linedrop_collision :
  ~ utf8_codec_roundtrip_spec pp_encode_utf8_upstream pp_decode_utf8_upstream.
Proof.
  intro H.
  assert (Hvalid : Forall (fun b => 0 <= b < 256) d7_sentinel_input).
  { repeat constructor; unfold ch_under, ch_F, LogicPreprocess.ch_C, ch_U,
      LogicPreprocess.ch_T, LogicPreprocess.ch_8,
      LogicPreprocess.ch_6, LogicPreprocess.ch_5; lia. }
  specialize (H d7_sentinel_input Hvalid).
  vm_compute in H. discriminate.
Qed.

Theorem refute_buggy_logic_preprocess_sentinels_linedrop_crash :
  ~ (forall s, pp_decode_utf8_upstream s <> Err ErrCrash).
Proof.
  intro H.
  specialize (H (pp_encode_utf8_upstream [146; LogicPreprocess.ch_1])).
  destruct pp_utf8_upstream_defects as [Hcrash _].
  exact (H Hcrash).
Qed.

Theorem fixed_logic_preprocess_sentinels_linedrop_utf8_satisfies_spec :
  utf8_codec_roundtrip_spec pp_encode_utf8 pp_decode_utf8 /\
  (forall s, pp_decode_utf8 s <> Err ErrCrash).
Proof.
  split.
  - exact pp_utf8_roundtrip.
  - exact pp_decode_utf8_no_crash.
Qed.

Definition strip_line_dir_spec (f : list bstring -> list bstring) : Prop :=
  forall l rest,
    bstring_prefixb [ch_hash] l = false ->
    f (l :: rest) = l :: rest.

Theorem refute_buggy_logic_preprocess_sentinels_linedrop_linedrop :
  ~ strip_line_dir_spec pp_strip_line_directive_upstream.
Proof.
  intro H.
  specialize (H [ch_a] [] eq_refl).
  discriminate.
Qed.

Theorem fixed_logic_preprocess_sentinels_linedrop_linedrop_satisfies_spec :
  strip_line_dir_spec pp_strip_line_directive.
Proof.
  exact pp_strip_line_directive_preserves_non_hash.
Qed.

Definition close_annot_no_splice_spec (f : bstring -> bstring) : Prop :=
  forall comment, ends_with_line_splice (f comment) = false.

Theorem refute_buggy_logic_preprocess_sentinels_linedrop_splice :
  ~ close_annot_no_splice_spec pp_close_annot_comment_upstream.
Proof.
  intro H.
  specialize (H [ch_a; ch_bslash]).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_preprocess_sentinels_linedrop_splice_satisfies_spec :
  close_annot_no_splice_spec pp_close_annot_comment.
Proof.
  exact pp_close_annot_comment_no_splice.
Qed.

(* ========================================================================= *)
(* D8 (#338): logic_lexer \x041/L'\x1234', \400, \uD800, greedy UTF-8        *)
(* ========================================================================= *)

Definition acsl_hex_single_spec
  (f : bstring -> bool -> res (list Z)) : Prop :=
  forall digits is_wide cs,
    f digits is_wide = Ok cs ->
    exists v, cs = [v] /\ 0 <= v <= max_hex_val is_wide.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_hex_narrow :
  ~ acsl_hex_single_spec lex_acsl_hex_escape_upstream.
Proof.
  intro H.
  destruct (H [ch_0; LogicLexerCore.ch_4; LogicLexerCore.ch_1] false [4; 1] eq_refl)
    as [v [Heq _]].
  discriminate.
Qed.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_hex_wide :
  ~ acsl_hex_single_spec lex_acsl_hex_escape_upstream.
Proof.
  intro H.
  destruct (H [LogicLexerCore.ch_1; LogicLexerCore.ch_2;
               LogicLexerCore.ch_3; LogicLexerCore.ch_4] true [18; 52] eq_refl)
    as [v [Heq _]].
  discriminate.
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_hex_satisfies_spec :
  acsl_hex_single_spec lex_acsl_hex_escape.
Proof.
  exact lex_acsl_hex_single_char.
Qed.

Definition acsl_oct_no_crash_spec (f : bstring -> res Z) : Prop :=
  forall digits, f digits <> Err ErrCrash.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_oct_crash :
  ~ acsl_oct_no_crash_spec lex_acsl_oct_escape_upstream.
Proof.
  intro H.
  exact (H [LogicLexerCore.ch_4; ch_0; ch_0] eq_refl).
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_oct_satisfies_spec :
  acsl_oct_no_crash_spec lex_acsl_oct_escape.
Proof.
  exact lex_acsl_oct_escape_no_crash.
Qed.

(* #59: wide-character truncation to wchar_t and narrow-char escape bounds *)
Definition acsl_wchar_trunc_spec (f : list Z -> Z) : Prop :=
  forall cs, let v := f cs in - 2147483648 <= v <= 2147483647.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_wchar_trunc :
  ~ acsl_wchar_trunc_spec (acsl_char_list_value true).
Proof.
  intro H. specialize (H [4294967295]).
  cbn in H. lia.
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_wchar_trunc_satisfies_spec :
  acsl_wchar_trunc_spec (acsl_wchar_trunc_value true 32).
Proof.
  intro cs. exact (acsl_wchar_trunc_value_range true 32 cs ltac:(lia)).
Qed.

Definition acsl_narrow_escape_spec (f : bstring -> res Z) : Prop :=
  forall ds v, f ds = Ok v -> 0 <= v <= 255.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_narrow_hex_range :
  ~ acsl_narrow_escape_spec (fun ds => lex_acsl_hex_code ds 9223372036854775807).
Proof.
  intro H. specialize (H [LogicLexerCore.ch_1; ch_0; ch_0] 256 eq_refl).
  lia.
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_narrow_hex_range_satisfies_spec :
  acsl_narrow_escape_spec (fun ds => lex_acsl_hex_code ds 255).
Proof.
  intros ds v H. exact (lex_acsl_hex_code_bounds ds 255 v H).
Qed.

Definition acsl_ucn_no_crash_spec (f : Z -> res Z) : Prop :=
  forall cp, f cp <> Err ErrCrash.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_ucn_crash :
  ~ acsl_ucn_no_crash_spec lex_acsl_ucn_upstream.
Proof.
  intro H.
  exact (H 55296 eq_refl).
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_ucn_satisfies_spec :
  acsl_ucn_no_crash_spec lex_acsl_ucn.
Proof.
  exact lex_acsl_ucn_no_crash.
Qed.

Definition utf8_step_single_spec
  (f : bstring -> res (bstring * bstring)) : Prop :=
  forall bs tok rem,
    f bs = Ok (tok, rem) ->
    tok ++ rem = bs /\ (1 <= List.length tok <= 4)%nat.

Theorem refute_buggy_logic_lexer_hex_oct_ucn_utf8_greedy :
  ~ utf8_step_single_spec lex_utf8_greedy_upstream.
Proof.
  intro H.
  destruct (H [194; 172; 194; 172; 194; 172]
              [194; 172; 194; 172; 194; 172] [] eq_refl) as [_ Hlen].
  simpl in Hlen. lia.
Qed.

Theorem fixed_logic_lexer_hex_oct_ucn_utf8_satisfies_spec :
  utf8_step_single_spec lex_utf8_step.
Proof.
  exact lex_utf8_step_preserves_concat.
Qed.

Theorem companion_logic_lexer_hex_oct_ucn_values :
  acsl_char_list_value false [65] = 65 /\
  acsl_char_list_value false [4; 1] = 1025 /\
  acsl_char_list_value true [4660] = 4660 /\
  acsl_char_list_value true [18; 52] = 77309411380 /\
  lex_utf8_step [194; 172; 194; 172] = Ok ([194; 172], [194; 172]) /\
  lex_utf8_greedy_upstream [194; 172; 194; 172] = Ok ([194; 172; 194; 172], []).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* D9 (#339): logic_lexer check/admit requires merge & state_stack leak      *)
(* ========================================================================= *)

Definition acsl_check_requires_expr_spec
  (f : list acsl_tok -> list acsl_tok) : Prop :=
  forall x,
    f [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi] =
    [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi].

Theorem refute_buggy_logic_lexer_check_merge_stack_merge :
  ~ acsl_check_requires_expr_spec (fun raw => snd (lex_acsl_stream_upstream [STNormal] raw)).
Proof.
  intro H.
  specialize (H 1).
  simpl in H. discriminate.
Qed.

Theorem fixed_logic_lexer_check_merge_stack_merge_satisfies_spec :
  acsl_check_requires_expr_spec lex_acsl_stream.
Proof.
  intro x.
  destruct (lex_acsl_stream_preserves_requires_var_in_expr x) as [H _].
  exact H.
Qed.

Definition acsl_state_stack_clean_spec
  (f : list acsl_tok -> list acsl_lex_state * list acsl_tok) : Prop :=
  forall a b,
    fst (f [ATokCheck; ATokQMark; ATokIdent a; ATokColon; ATokIdent b; ATokSemi]) =
    [STNormal].

Theorem refute_buggy_logic_lexer_check_merge_stack_leak :
  ~ acsl_state_stack_clean_spec (lex_acsl_stream_upstream [STNormal]).
Proof.
  intro H.
  specialize (H 1 2).
  simpl in H. discriminate.
Qed.

Theorem fixed_logic_lexer_check_merge_stack_leak_satisfies_spec :
  acsl_state_stack_clean_spec lex_acsl_stream_with_state.
Proof.
  intros a b. reflexivity.
Qed.

Theorem companion_logic_lexer_check_merge_stack_downstream_colon2 :
  forall a b bhv x,
    let st_leaked :=
      fst (lex_acsl_stream_upstream [STNormal]
             [ATokCheck; ATokQMark; ATokIdent a; ATokColon; ATokIdent b; ATokSemi]) in
    st_leaked = [STTest; STNormal] /\
    snd (lex_acsl_stream_upstream st_leaked
           [ATokIdent bhv; ATokColon; ATokAssert; ATokIdent x; ATokSemi]) =
    [ATokIdent bhv; ATokColon2; ATokAssert; ATokIdent x; ATokSemi].
Proof.
  exact lex_acsl_stream_upstream_leaks_ternary_state.
Qed.

(* ========================================================================= *)
(* D10 (#340): logic_parser concat_loop_assigns_alloc & \unloaded::tag drop  *)
(* ========================================================================= *)

Definition loop_assigns_add_spec
  (f : list Z -> option (list Z) -> option (list Z) -> list loop_annot -> list loop_annot) : Prop :=
  forall b bhvs2 locs2 fa2 annots,
    z_mem b bhvs2 = true ->
    has_loop_assigns_for b (f bhvs2 (Some locs2) fa2 annots) = true.

Definition loop_alloc_add_spec
  (f : list Z -> option (list Z) -> option (list Z) -> list loop_annot -> list loop_annot) : Prop :=
  forall b bhvs2 a2 flocs2 annots,
    z_mem b bhvs2 = true ->
    has_loop_alloc_for b (f bhvs2 a2 (Some flocs2) annots) = true.

Theorem refute_buggy_logic_parser_loop_ext_drop_assigns :
  ~ loop_assigns_add_spec concat_loop_assigns_alloc_upstream.
Proof.
  intro H.
  specialize (H 1 [1] [20] (Some [30]) [mkLoopAnnot [1] (LCAllocates [10])] eq_refl).
  rewrite concat_loop_upstream_drops_assigns_witness in H.
  discriminate.
Qed.

Theorem refute_buggy_logic_parser_loop_ext_drop_alloc :
  ~ loop_alloc_add_spec concat_loop_assigns_alloc_upstream.
Proof.
  intro H.
  specialize (H 1 [1] (Some [20]) [30] [mkLoopAnnot [1] (LCAssigns [10])] eq_refl).
  rewrite concat_loop_upstream_drops_alloc_witness in H.
  discriminate.
Qed.

Theorem fixed_logic_parser_loop_ext_drop_assigns_satisfies_spec :
  loop_assigns_add_spec concat_loop_assigns_alloc.
Proof.
  exact concat_loop_adds_new_assigns.
Qed.

Theorem fixed_logic_parser_loop_ext_drop_alloc_satisfies_spec :
  loop_alloc_add_spec concat_loop_assigns_alloc.
Proof.
  exact concat_loop_adds_new_alloc.
Qed.

Definition contract_keep_non_ext_spec
  (f : list spec_clause -> acsl_annot_kind) : Prop :=
  forall clauses c,
    In c clauses ->
    is_non_ext_clause c = true ->
    exists kept, f clauses = AKSpec kept /\ In c kept.

Theorem refute_buggy_logic_parser_loop_ext_drop_ext :
  ~ contract_keep_non_ext_spec classify_acsl_annot_upstream.
Proof.
  intro H.
  assert (Hin : In (SCRequires 2) [SCExt 1; SCRequires 2])
    by (right; left; reflexivity).
  destruct (H [SCExt 1; SCRequires 2] (SCRequires 2) Hin eq_refl) as [kept [Heq _]].
  discriminate.
Qed.

Theorem fixed_logic_parser_loop_ext_drop_ext_satisfies_spec :
  contract_keep_non_ext_spec classify_acsl_annot.
Proof.
  exact classify_acsl_annot_preserves_non_ext_clauses.
Qed.

(* ========================================================================= *)
(* D11 (#341): logic_parser unary '+' sizeof(+c), "it's" \3 label, inductive *)
(* ========================================================================= *)

Definition unary_plus_promo_spec
  (f : list acsl_tok -> res acsl_expr) : Prop :=
  forall ty_of_var c e,
    ty_of_var c = CIKChar ->
    f [ATokPlus; ATokIdent c] = Ok e ->
    acsl_sizeof_expr ty_of_var e = 4.

Theorem refute_buggy_logic_parser_unary_plus_sizeof :
  ~ unary_plus_promo_spec parse_acsl_unary_plus_upstream.
Proof.
  intro H.
  specialize (H (fun _ => CIKChar) 1 (AEVar 1) eq_refl eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_parser_unary_plus_sizeof_satisfies_spec :
  unary_plus_promo_spec parse_acsl_expr.
Proof.
  exact acsl_unary_plus_promotes_char_sizeof.
Qed.

Definition label_no_bslash3_spec (f : bstring -> bstring) : Prop :=
  forall s,
    bstring_containsb [ch_bslash; LogicParserCore.ch_3] s = false ->
    bstring_containsb [ch_bslash; LogicParserCore.ch_3] (f s) = false.

(* Witness label string: "it's" *)
Definition d11_its_label : bstring :=
  [LexerhackEnv.ch_i; LogicLexerCore.ch_t; ch_squote; CLexerCore.ch_s].

Theorem refute_buggy_logic_parser_unary_plus_label :
  ~ label_no_bslash3_spec escape_acsl_label_upstream.
Proof.
  intro H.
  specialize (H d11_its_label eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_parser_unary_plus_label_satisfies_spec :
  label_no_bslash3_spec escape_acsl_label.
Proof.
  exact escape_acsl_label_no_backslash3.
Qed.

Definition poly_inductive_scope_spec
  (f : list Z -> list (list Z) -> res (list Z)) : Prop :=
  forall tvars cases_used,
    (forall cs v, In cs cases_used -> In v cs -> In v tvars) ->
    f tvars cases_used = Ok tvars.

Theorem refute_buggy_logic_parser_unary_plus_inductive :
  ~ poly_inductive_scope_spec parse_inductive_cases_upstream.
Proof.
  intro H.
  assert (Hbound : forall cs v, In cs [[1]] -> In v cs -> In v [1]).
  { intros cs v Hcs Hv. destruct Hcs as [<- | []]. exact Hv. }
  specialize (H [1] [[1]] Hbound).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_parser_unary_plus_inductive_satisfies_spec :
  poly_inductive_scope_spec parse_inductive_cases.
Proof.
  exact parse_inductive_cases_keeps_tvars_in_scope.
Qed.
