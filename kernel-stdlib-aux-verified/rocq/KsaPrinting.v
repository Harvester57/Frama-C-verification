From Stdlib Require Import ZArith Bool List Lia.
From KernelStdlibAuxVerified Require Import KsaBase.
From KernelStdlibAuxVerified Require Export KsaPrintingCore.
Import ListNotations.

Open Scope Z_scope.

(** * KsaPrinting: Formal Verification of Frama-C AST Printing (Stage 47, Part 2)

    Re-exports KsaPrintingCore (KSA-PRINT-01..03) and verifies:
      4. KSA-PRINT-04 (GH #406): Inline Asm C-string octal escape encoding
      5. KSA-PRINT-05 (GH #408): Ghost UnspecifiedSequence comment safety
      6. KSA-PRINT-06 (GH #409): ACSL lexpr_inner, needs_quote, names, ACons sep
      7. General C/ACSL expression precedence round-trip & literal/scope safety
*)

(** ========================================================================= *)
(** * Section 4: Inline Asm C-String Escape Printing (KSA-PRINT-04, GH #406)  *)
(** ========================================================================= *)

Definition is_octal_digit (c : Z) : bool := Z.leb 48 c && Z.leb c 55.

Definition is_printable_c_char (b : Z) : bool :=
  Z.leb 32 b && Z.leb b 126 && negb (Z.eqb b 34) && negb (Z.eqb b 92).

(** Verified C99 3-digit octal escape encoder (no ambiguity with following digits). *)
Definition encode_c_byte_octal (b : Z) : bstring :=
  if Z.eqb b 34 then [92; 34]
  else if Z.eqb b 92 then [92; 92]
  else if Z.eqb b 10 then [92; 110]
  else if Z.eqb b 9 then [92; 116]
  else if Z.eqb b 13 then [92; 114]
  else if is_printable_c_char b then [b]
  else [92; 48 + b / 64; 48 + (b / 8) mod 8; 48 + b mod 8].

Definition encode_c_string (bs : bstring) : bstring :=
  flat_map encode_c_byte_octal bs.

(** Faithful upstream OCaml Format %S / String.escaped (decimal escapes \ddd). *)
Definition encode_ocaml_byte_upstream (b : Z) : bstring :=
  if Z.eqb b 34 then [92; 34]
  else if Z.eqb b 92 then [92; 92]
  else if Z.eqb b 10 then [92; 110]
  else if Z.eqb b 9 then [92; 116]
  else if Z.eqb b 13 then [92; 114]
  else if Z.eqb b 8 then [92; 98]
  else if is_printable_c_char b then [b]
  else [92; 48 + b / 100; 48 + (b / 10) mod 10; 48 + b mod 10].

Definition encode_asm_string_upstream (bs : bstring) : bstring :=
  flat_map encode_ocaml_byte_upstream bs.

Definition ksa_cons (b : Z) (r : ksa_res bstring) : ksa_res bstring :=
  match r with KOk bs => KOk (b :: bs) | KErr e => KErr e end.

(** ISO C99 6.4.4.4 / 6.4.5 string literal escape decoder (greedy 1-3 octal). *)
Fixpoint decode_c_string (cs : bstring) : ksa_res bstring :=
  match cs with
  | [] => KOk []
  | c :: rest =>
      if Z.eqb c 92 then
        match rest with
        | [] => KErr KErrSyntax
        | e1 :: r1 =>
            if Z.eqb e1 34 then ksa_cons 34 (decode_c_string r1)
            else if Z.eqb e1 92 then ksa_cons 92 (decode_c_string r1)
            else if Z.eqb e1 110 then ksa_cons 10 (decode_c_string r1)
            else if Z.eqb e1 116 then ksa_cons 9 (decode_c_string r1)
            else if Z.eqb e1 114 then ksa_cons 13 (decode_c_string r1)
            else if Z.eqb e1 98 then ksa_cons 8 (decode_c_string r1)
            else if is_octal_digit e1 then
              match r1 with
              | e2 :: r2 =>
                  if is_octal_digit e2 then
                    match r2 with
                    | e3 :: r3 =>
                        if is_octal_digit e3 then
                          let v := 64 * (e1 - 48) + 8 * (e2 - 48) + (e3 - 48) in
                          if Z.ltb v 256 then ksa_cons v (decode_c_string r3)
                          else KErr KErrOutOfBounds
                        else ksa_cons (8 * (e1 - 48) + (e2 - 48)) (decode_c_string r2)
                    | [] => KOk [8 * (e1 - 48) + (e2 - 48)]
                    end
                  else ksa_cons (e1 - 48) (decode_c_string r1)
              | [] => KOk [e1 - 48]
              end
            else KErr KErrSyntax
        end
      else if is_printable_c_char c then ksa_cons c (decode_c_string rest)
      else KErr KErrSyntax
  end.

Lemma octal_reconstruct : forall b,
  0 <= b < 256 ->
  0 <= b / 64 < 8 /\ 0 <= (b / 8) mod 8 < 8 /\ 0 <= b mod 8 < 8 /\
  64 * (b / 64) + 8 * ((b / 8) mod 8) + b mod 8 = b.
Proof.
  intros b Hb.
  assert (Hdm1 : b = 8 * (b / 8) + b mod 8) by (apply Z.div_mod; lia).
  assert (Hm1 : 0 <= b mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hq1 : 0 <= b / 8 < 32) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hdm2 : b / 8 = 8 * ((b / 8) / 8) + (b / 8) mod 8) by (apply Z.div_mod; lia).
  assert (Hm2 : 0 <= (b / 8) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hdiv64 : (b / 8) / 8 = b / 64) by (rewrite Z.div_div; [reflexivity | lia | lia]).
  rewrite Hdiv64 in Hdm2.
  assert (Hq2 : 0 <= b / 64 < 4) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  lia.
Qed.

Lemma decode_c_string_byte_app : forall b rest,
  0 <= b < 256 ->
  decode_c_string (encode_c_byte_octal b ++ rest) = ksa_cons b (decode_c_string rest).
Proof.
  intros b rest Hb. unfold encode_c_byte_octal.
  destruct (Z.eqb b 34) eqn:E34; [apply Z.eqb_eq in E34; subst; reflexivity |].
  destruct (Z.eqb b 92) eqn:E92; [apply Z.eqb_eq in E92; subst; reflexivity |].
  destruct (Z.eqb b 10) eqn:E10; [apply Z.eqb_eq in E10; subst; reflexivity |].
  destruct (Z.eqb b 9) eqn:E9; [apply Z.eqb_eq in E9; subst; reflexivity |].
  destruct (Z.eqb b 13) eqn:E13; [apply Z.eqb_eq in E13; subst; reflexivity |].
  destruct (is_printable_c_char b) eqn:Epr; [simpl; rewrite E92, Epr; reflexivity |].
  cbn [decode_c_string app]. destruct (octal_reconstruct b Hb) as [H1 [H2 [H3 Hrec]]].
  assert (Ho1 : is_octal_digit (48 + b / 64) = true)
    by (unfold is_octal_digit; rewrite andb_true_iff, !Z.leb_le; lia).
  assert (Ho2 : is_octal_digit (48 + (b / 8) mod 8) = true)
    by (unfold is_octal_digit; rewrite andb_true_iff, !Z.leb_le; lia).
  assert (Ho3 : is_octal_digit (48 + b mod 8) = true)
    by (unfold is_octal_digit; rewrite andb_true_iff, !Z.leb_le; lia).
  assert (Hne : forall k, (k = 34 \/ k = 92 \/ k = 110 \/ k = 116 \/ k = 114 \/ k = 98) ->
                Z.eqb (48 + b / 64) k = false) by (intros k Hk; apply Z.eqb_neq; lia).
  rewrite (Hne 34), (Hne 92), (Hne 110), (Hne 116), (Hne 114), (Hne 98) by lia.
  rewrite Ho1, Ho2, Ho3.
  replace (64 * (48 + b / 64 - 48) + 8 * (48 + (b / 8) mod 8 - 48) + (48 + b mod 8 - 48))
    with b by lia.
  assert (Hlt : Z.ltb b 256 = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt. reflexivity.
Qed.

Theorem encode_c_string_roundtrip : forall bs,
  Forall (fun b => 0 <= b < 256) bs ->
  decode_c_string (encode_c_string bs) = KOk bs.
Proof.
  intros bs Hbs. induction Hbs as [| b rest Hb Hrest IH]; [reflexivity |].
  unfold encode_c_string. simpl.
  rewrite decode_c_string_byte_app by exact Hb.
  fold (encode_c_string rest). rewrite IH. reflexivity.
Qed.

Record asm_fields : Type := mk_asm_fields {
  af_tmpls : list bstring;
  af_outputs : list bstring;
  af_inputs : list bstring;
  af_clobbers : list bstring;
}.

Definition encode_asm_fields (a : asm_fields) : asm_fields :=
  mk_asm_fields
    (map encode_c_string (af_tmpls a))
    (map encode_c_string (af_outputs a))
    (map encode_c_string (af_inputs a))
    (map encode_c_string (af_clobbers a)).

Definition encode_asm_fields_upstream (a : asm_fields) : asm_fields :=
  mk_asm_fields
    (map encode_asm_string_upstream (af_tmpls a))
    (map encode_asm_string_upstream (af_outputs a))
    (map encode_asm_string_upstream (af_inputs a))
    (map encode_asm_string_upstream (af_clobbers a)).

Fixpoint decode_bstring_list (xs : list bstring) : ksa_res (list bstring) :=
  match xs with
  | [] => KOk []
  | s :: rest =>
      match decode_c_string s, decode_bstring_list rest with
      | KOk s', KOk rest' => KOk (s' :: rest')
      | KErr e, _ | _, KErr e => KErr e
      end
  end.

Lemma encode_decode_bstring_list : forall xs,
  Forall (Forall (fun b => 0 <= b < 256)) xs ->
  decode_bstring_list (map encode_c_string xs) = KOk xs.
Proof.
  intros xs Hxs. induction Hxs as [| s rest Hs Hrest IH]; simpl; [reflexivity |].
  rewrite encode_c_string_roundtrip by exact Hs. rewrite IH. reflexivity.
Qed.

Theorem encode_asm_fields_roundtrip : forall a,
  Forall (Forall (fun b => 0 <= b < 256)) (af_tmpls a) ->
  Forall (Forall (fun b => 0 <= b < 256)) (af_outputs a) ->
  Forall (Forall (fun b => 0 <= b < 256)) (af_inputs a) ->
  Forall (Forall (fun b => 0 <= b < 256)) (af_clobbers a) ->
  let enc := encode_asm_fields a in
  decode_bstring_list (af_tmpls enc) = KOk (af_tmpls a) /\
  decode_bstring_list (af_outputs enc) = KOk (af_outputs a) /\
  decode_bstring_list (af_inputs enc) = KOk (af_inputs a) /\
  decode_bstring_list (af_clobbers enc) = KOk (af_clobbers a).
Proof.
  intros a Ht Ho Hi Hc. repeat split; apply encode_decode_bstring_list; assumption.
Qed.

Theorem ksa_print_04_upstream_corrupts_asm_bytes :
  decode_c_string (encode_asm_string_upstream [11; 27]) = KOk [9; 23] /\
  decode_c_string (encode_asm_string_upstream [28]) = KOk [2; 56] /\
  decode_c_string (encode_asm_string_upstream [255]) = KOk [173] /\
  decode_c_string (encode_c_string [11; 27; 28; 255; 48]) = KOk [11; 27; 28; 255; 48].
Proof.
  repeat split; reflexivity.
Qed.

(** ========================================================================= *)
(** * Section 5: Ghost Comment Safety (KSA-PRINT-05, GH #408)                 *)
(** ========================================================================= *)

Definition display_comment (in_ghost keep_comments : bool) : bool :=
  negb in_ghost && keep_comments.

Definition tok_unspec_comment : bstring :=
  [123; 32; 47; 42; 32; 115; 101; 113; 117; 101; 110; 99; 101; 32; 42; 47].

Definition tok_lbrace : bstring := [123].

(** Faithful upstream cil_printer.ml:1488-1495: ignores display_comment/in_ghost. *)
Definition unspec_seq_open_upstream (req_braces in_ghost keep_comments : bool) : bstring :=
  if req_braces then tok_unspec_comment else [].

(** Verified fix: checks display_comment (negb in_ghost && keep_comments). *)
Definition unspec_seq_open (req_braces in_ghost keep_comments : bool) : bstring :=
  if req_braces then
    if display_comment in_ghost keep_comments then tok_unspec_comment else tok_lbrace
  else [].

Fixpoint contains_pair (a b : Z) (s : bstring) : bool :=
  match s with
  | [] => false
  | x :: tl =>
      match tl with
      | [] => false
      | y :: _ => (Z.eqb x a && Z.eqb y b) || contains_pair a b tl
      end
  end.

Definition contains_comment_close (s : bstring) : bool := contains_pair 42 47 s.
Definition contains_comment_open (s : bstring) : bool := contains_pair 47 42 s.

Fixpoint scan_ghost_comment (s : bstring) : ksa_res (bstring * bstring) :=
  match s with
  | [] => KErr KErrSyntax
  | x :: tl =>
      match tl with
      | [] => KErr KErrSyntax
      | y :: rest =>
          if Z.eqb x 42 && Z.eqb y 47 then KOk ([], rest)
          else match scan_ghost_comment tl with
               | KOk (body, rem) => KOk (x :: body, rem)
               | KErr e => KErr e
               end
      end
  end.

Lemma scan_ghost_comment_clean : forall body rem,
  contains_comment_close body = false ->
  (match rev body with 42 :: _ => False | _ => True end) ->
  scan_ghost_comment (body ++ 42 :: 47 :: rem) = KOk (body, rem).
Proof.
  induction body as [| x xs IH]; intros rem Hnc Hne; simpl; [reflexivity |].
  destruct xs as [| y ys].
  - simpl in *. destruct (Z.eqb x 42) eqn:Ex; [apply Z.eqb_eq in Ex; subst; contradiction | reflexivity].
  - unfold contains_comment_close in Hnc. simpl in Hnc. rewrite orb_false_iff in Hnc. destruct Hnc as [Hxy Hrest].
    simpl. rewrite Hxy.
    assert (Hne' : match rev (y :: ys) with 42 :: _ => False | _ => True end).
    { simpl in Hne |- *. destruct (rev ys); simpl in Hne |- *; exact Hne. }
    specialize (IH rem Hrest Hne'). simpl in IH. rewrite IH. reflexivity.
Qed.

Theorem ghost_unspec_seq_no_comment_delims : forall req kc,
  contains_comment_close (unspec_seq_open req true kc) = false /\
  contains_comment_open (unspec_seq_open req true kc) = false.
Proof.
  intros [] []; split; reflexivity.
Qed.

Theorem ghost_unspec_seq_preserves_comment_boundary : forall req kc body,
  contains_comment_close body = false ->
  (match rev body with 42 :: _ => False | _ => True end) ->
  scan_ghost_comment (unspec_seq_open req true kc ++ body ++ [42; 47]) =
    KOk (unspec_seq_open req true kc ++ body, []).
Proof.
  intros req kc body Hnc Hne. rewrite app_assoc.
  apply scan_ghost_comment_clean.
  - destruct req; simpl; [destruct body; [reflexivity | exact Hnc] | exact Hnc].
  - destruct req; simpl; [destruct (rev body); [exact I | exact Hne] | exact Hne].
Qed.

Theorem ksa_print_05_upstream_closes_ghost_comment : forall kc body,
  contains_comment_close (unspec_seq_open_upstream true true kc) = true /\
  scan_ghost_comment (unspec_seq_open_upstream true true kc ++ body ++ [42; 47]) =
    KOk ([123; 32; 47; 42; 32; 115; 101; 113; 117; 101; 110; 99; 101; 32], body ++ [42; 47]).
Proof.
  intros kc body. split; reflexivity.
Qed.

(** ========================================================================= *)
(** * Section 6: ACSL Compound Terms, Labels, Names, ACons (KSA-PRINT-06 #409)*)
(** ========================================================================= *)

(** ** 6a. Tunion / TUpdate / Tcomprehension lexpr_inner parenthesization *)

Inductive acsl_compound_kind : Type := ACKUnion | ACKUpdate | ACKComp.

Definition needs_lexpr_inner_parens (p : Z) : bool := Z.leb LPREC_COMP p.

Definition needs_lexpr_inner_parens_upstream (k : acsl_compound_kind) (p : Z) : bool :=
  match k with
  | ACKUnion | ACKUpdate => false
  | ACKComp => Z.leb LPREC_BITOR p
  end.

Definition lexpr_inner_parseable (parenthesized : bool) (p : Z) : bool :=
  parenthesized || Z.ltb p LPREC_COMP.

Theorem acsl_compound_term_always_parseable : forall p,
  lexpr_inner_parseable (needs_lexpr_inner_parens p) p = true.
Proof.
  intro p. unfold lexpr_inner_parseable, needs_lexpr_inner_parens.
  destruct (Z.leb LPREC_COMP p) eqn:E; [reflexivity |].
  apply Z.leb_gt in E. rewrite orb_false_l. apply Z.ltb_lt. lia.
Qed.

Theorem ksa_print_06_upstream_compound_prec_fails :
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUnion LPREC_COMP) LPREC_COMP = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUnion LPREC_BITOR) LPREC_BITOR = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUnion LPREC_COND) LPREC_COND = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUnion LPREC_LET) LPREC_LET = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUpdate LPREC_COND) LPREC_COND = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKUpdate LPREC_LET) LPREC_LET = false /\
  lexpr_inner_parseable (needs_lexpr_inner_parens_upstream ACKComp LPREC_COMP) LPREC_COMP = false.
Proof.
  repeat split; reflexivity.
Qed.

(** ** 6b. Digit-leading ACSL label quoting (cil_printer.ml:102-104) *)

Definition is_ascii_alpha (c : Z) : bool :=
  (Z.leb 65 c && Z.leb c 90) || (Z.leb 97 c && Z.leb c 122).

Definition is_ascii_digit (c : Z) : bool := Z.leb 48 c && Z.leb c 57.
Definition is_ident_start (c : Z) : bool := is_ascii_alpha c || Z.eqb c 95.
Definition is_ident_cont (c : Z) : bool := is_ident_start c || is_ascii_digit c.

Definition is_valid_acsl_ident (s : bstring) : bool :=
  match s with
  | [] => false
  | c :: rest => is_ident_start c && forallb is_ident_cont rest
  end.

Definition needs_quote_upstream (s : bstring) : bool :=
  match s with [] => true | _ => negb (forallb is_ident_cont s) end.

Definition needs_quote (s : bstring) : bool := negb (is_valid_acsl_ident s).

Definition print_acsl_label_with (nq : bstring -> bool) (s : bstring) : bstring :=
  if nq s then 34 :: encode_c_string s ++ [34] else s.

Definition print_acsl_label := print_acsl_label_with needs_quote.
Definition print_acsl_label_upstream := print_acsl_label_with needs_quote_upstream.

Fixpoint strip_trailing_quote (s : bstring) : option bstring :=
  match s with
  | [] => None
  | c :: rest =>
      match rest with
      | [] => if Z.eqb c 34 then Some [] else None
      | _ :: _ =>
          match strip_trailing_quote rest with Some r => Some (c :: r) | None => None end
      end
  end.

Definition parse_acsl_label (s : bstring) : ksa_res bstring :=
  match s with
  | c :: rest =>
      if Z.eqb c 34 then
        match strip_trailing_quote rest with
        | Some inner => decode_c_string inner
        | None => KErr KErrSyntax
        end
      else if is_valid_acsl_ident s then KOk s else KErr KErrSyntax
  | [] => KErr KErrSyntax
  end.

Lemma strip_trailing_quote_app : forall s, strip_trailing_quote (s ++ [34]) = Some s.
Proof.
  induction s as [| c rest IH]; simpl; [reflexivity |].
  destruct (rest ++ [34]) as [| x xs] eqn:E; [destruct rest; discriminate |].
  rewrite IH. reflexivity.
Qed.

Theorem acsl_label_print_parse_roundtrip : forall s,
  Forall (fun b => 0 <= b < 256) s ->
  parse_acsl_label (print_acsl_label s) = KOk s.
Proof.
  intros s Hs. unfold print_acsl_label, print_acsl_label_with, needs_quote, parse_acsl_label.
  destruct (is_valid_acsl_ident s) eqn:Hid; simpl.
  - destruct s as [| c rest]; [discriminate |].
    destruct (Z.eqb c 34) eqn:Ec34.
    + apply Z.eqb_eq in Ec34. subst c. simpl in Hid. discriminate.
    + rewrite Hid. reflexivity.
  - rewrite strip_trailing_quote_app. apply encode_c_string_roundtrip. exact Hs.
Qed.

Theorem ksa_print_06_upstream_digit_labels_fail :
  parse_acsl_label (print_acsl_label_upstream [49; 50; 51]) = KErr KErrSyntax /\
  parse_acsl_label (print_acsl_label_upstream [48; 97]) = KErr KErrSyntax /\
  parse_acsl_label (print_acsl_label [49; 50; 51]) = KOk [49; 50; 51] /\
  parse_acsl_label (print_acsl_label [48; 97]) = KOk [48; 97].
Proof.
  repeat split; reflexivity.
Qed.

(** ** 6c. Preserving TDataCons list-literal names and pand_list predicate names *)

Record named_elem : Type := mk_named_elem { ne_names : list Z; ne_val : Z }.

Definition print_list_literal_upstream (xs : list named_elem) : list named_elem :=
  map (fun e => mk_named_elem [] (ne_val e)) xs.

Definition print_list_literal (xs : list named_elem) : list named_elem := xs.

Inductive named_pred : Type :=
| NPRel (names : list Z) (a b : Z)
| NPAnd (names : list Z) (p1 p2 : named_pred)
| NPChain (a b c : Z).

Fixpoint collect_pred_names (p : named_pred) : list Z :=
  match p with
  | NPRel ns _ _ => ns
  | NPAnd ns p1 p2 => ns ++ collect_pred_names p1 ++ collect_pred_names p2
  | NPChain _ _ _ => []
  end.

Definition fold_pand_chain_upstream (p : named_pred) : named_pred :=
  match p with
  | NPAnd [] (NPRel _ a b1) (NPRel _ b2 c) => if Z.eqb b1 b2 then NPChain a b1 c else p
  | _ => p
  end.

Definition fold_pand_chain (p : named_pred) : named_pred :=
  match p with
  | NPAnd [] (NPRel [] a b1) (NPRel [] b2 c) => if Z.eqb b1 b2 then NPChain a b1 c else p
  | _ => p
  end.

Theorem acsl_names_preserved :
  (forall xs, map ne_names (print_list_literal xs) = map ne_names xs) /\
  (forall p, collect_pred_names (fold_pand_chain p) = collect_pred_names p).
Proof.
  split; [intro xs; reflexivity |].
  intros [ns a b | ns p1 p2 | a b c]; simpl; try reflexivity.
  destruct ns; [| reflexivity].
  destruct p1 as [[| n1 nr1] a1 b1 | |]; try reflexivity.
  destruct p2 as [[| n2 nr2] a2 b2 | |]; try reflexivity.
  destruct (Z.eqb b1 a2); reflexivity.
Qed.

Theorem ksa_print_06_upstream_drops_acsl_names :
  map ne_names (print_list_literal_upstream [mk_named_elem [10] 1; mk_named_elem [] 2]) = [[]; []] /\
  collect_pred_names (fold_pand_chain_upstream (NPAnd [] (NPRel [1] 10 20) (NPRel [2] 20 30))) = [] /\
  collect_pred_names (fold_pand_chain (NPAnd [] (NPRel [1] 10 20) (NPRel [2] 20 30))) = [1; 2].
Proof.
  repeat split; reflexivity.
Qed.

(** ** 6d. Attribute-param ACons comma separator (cil_printer.ml:2314-2317) *)

Inductive attrparam : Type :=
| APInt (n : Z)
| APId (id : Z)
| APCons (name : Z) (args : attrparam_list)
with attrparam_list : Type :=
| APLNil
| APLCons (a : attrparam) (rest : attrparam_list).

Inductive ap_tok : Type := APTInt (n : Z) | APTId (id : Z) | APTLParen | APTRParen | APTComma.

Fixpoint print_attrparam_with (use_comma : bool) (a : attrparam) : list ap_tok :=
  match a with
  | APInt n => [APTInt n]
  | APId id => [APTId id]
  | APCons name args =>
      [APTId name; APTLParen] ++ print_attrparam_list_with use_comma args ++ [APTRParen]
  end
with print_attrparam_list_with (use_comma : bool) (args : attrparam_list) : list ap_tok :=
  match args with
  | APLNil => []
  | APLCons x APLNil => print_attrparam_with use_comma x
  | APLCons x rest =>
      print_attrparam_with use_comma x ++
      (if use_comma then [APTComma] else []) ++
      print_attrparam_list_with use_comma rest
  end.

Definition print_attrparam := print_attrparam_with true.
Definition print_attrparam_upstream := print_attrparam_with false.

Fixpoint parse_attrparam_k (fuel : nat) (ts : list ap_tok)
  : ksa_res (attrparam * list ap_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | APTInt v :: rest => KOk (APInt v, rest)
      | APTId id :: APTLParen :: APTRParen :: rest => KOk (APCons id APLNil, rest)
      | APTId id :: APTLParen :: rest =>
          match parse_attrparam_list_k n rest with
          | KOk (args, APTRParen :: r1) => KOk (APCons id args, r1)
          | KOk _ => KErr KErrSyntax
          | KErr e => KErr e
          end
      | APTId id :: rest => KOk (APId id, rest)
      | _ => KErr KErrSyntax
      end
  end
with parse_attrparam_list_k (fuel : nat) (ts : list ap_tok)
  : ksa_res (attrparam_list * list ap_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match parse_attrparam_k n ts with
      | KOk (a, APTComma :: r1) =>
          match parse_attrparam_list_k n r1 with
          | KOk (args, r2) => KOk (APLCons a args, r2)
          | KErr e => KErr e
          end
      | KOk (a, r1) => KOk (APLCons a APLNil, r1)
      | KErr e => KErr e
      end
  end.

Definition parse_attrparam (ts : list ap_tok) : ksa_res attrparam :=
  match parse_attrparam_k (2 * length ts + 2)%nat ts with
  | KOk (a, []) => KOk a
  | KOk _ => KErr KErrSyntax
  | KErr e => KErr e
  end.

Fixpoint ap_fuel (a : attrparam) : nat :=
  match a with APInt _ | APId _ => 1%nat | APCons _ args => S (ap_list_fuel args) end
with ap_list_fuel (args : attrparam_list) : nat :=
  match args with APLNil => 1%nat | APLCons a rest => S (Nat.max (ap_fuel a) (ap_list_fuel rest)) end.

Fixpoint attrparam_roundtrip_aux (a : attrparam) {struct a} :
  forall fuel rest,
    (ap_fuel a <= fuel)%nat ->
    (match rest with APTLParen :: _ => False | _ => True end) ->
    parse_attrparam_k fuel (print_attrparam a ++ rest) = KOk (a, rest)
with attrparam_list_roundtrip_aux (args : attrparam_list) {struct args} :
  forall fuel rest,
    args <> APLNil ->
    (ap_list_fuel args <= fuel)%nat ->
    (match rest with APTComma :: _ | APTLParen :: _ => False | _ => True end) ->
    parse_attrparam_list_k fuel (print_attrparam_list_with true args ++ rest) = KOk (args, rest).
Proof.
  - destruct a as [v | id | name args]; intros fuel rest Hfuel Hnr;
      destruct fuel as [| n]; simpl in Hfuel; try lia; [reflexivity | |].
    + simpl. destruct rest as [| [] tr]; try contradiction; reflexivity.
    + pose proof (attrparam_list_roundtrip_aux args) as IH_args.
      cbn [print_attrparam print_attrparam_with parse_attrparam_k app].
      rewrite <- app_assoc. cbn [app].
      destruct args as [| a0 ar]; [reflexivity |].
      pose proof (IH_args n (APTRParen :: rest)
                    ltac:(discriminate) ltac:(lia) I) as Hlst.
      remember (print_attrparam_list_with true (APLCons a0 ar) ++ APTRParen :: rest) as ts eqn:E.
      destruct ts as [| tk tr].
      * destruct ar; simpl in E; destruct a0; simpl in E; discriminate.
      * assert (Hne : tk <> APTRParen).
        { destruct ar; simpl in E; destruct a0; simpl in E; inversion E; discriminate. }
        destruct tk; try (exfalso; apply Hne; reflexivity);
        (rewrite Hlst; reflexivity).
  - destruct args as [| a0 ar]; intros fuel rest Hne Hfuel Hnr; [congruence |].
    destruct fuel as [| n]; simpl in Hfuel; try lia.
    pose proof (attrparam_list_roundtrip_aux ar) as IH_ar.
    destruct ar as [| a1 ar1].
    + simpl. fold (print_attrparam a0).
      rewrite (attrparam_roundtrip_aux a0 n rest ltac:(lia)
                 ltac:(destruct rest as [| [] tr]; try contradiction; exact I)).
      destruct rest as [| [] tr]; try contradiction; reflexivity.
    + change (print_attrparam_list_with true (APLCons a0 (APLCons a1 ar1)))
        with (print_attrparam a0 ++ [APTComma] ++ print_attrparam_list_with true (APLCons a1 ar1)).
      rewrite <- !app_assoc. cbn [parse_attrparam_list_k app].
      rewrite (attrparam_roundtrip_aux a0 n (APTComma :: print_attrparam_list_with true (APLCons a1 ar1) ++ rest) ltac:(lia) I).
      rewrite (IH_ar n rest ltac:(discriminate) ltac:(lia) Hnr).
      reflexivity.
Qed.

Fixpoint ap_fuel_le_len (a : attrparam) {struct a} :
  (ap_fuel a <= 2 * length (print_attrparam a))%nat
with ap_list_fuel_le_len (args : attrparam_list) {struct args} :
  (ap_list_fuel args <= 2 * length (print_attrparam_list_with true args) + 1)%nat.
Proof.
  - destruct a as [v | id | name args]; simpl; [lia | lia |].
    rewrite length_app. simpl. pose proof (ap_list_fuel_le_len args). lia.
  - destruct args as [| a0 ar]; [simpl; lia |].
    pose proof (ap_list_fuel_le_len ar) as IH_ar.
    pose proof (ap_fuel_le_len a0) as IH_a0.
    assert (Hpos : (1 <= length (print_attrparam a0))%nat) by (destruct a0; simpl; lia).
    destruct ar as [| a1 ar1].
    + simpl. unfold print_attrparam in IH_a0, Hpos. lia.
    + change (print_attrparam_list_with true (APLCons a0 (APLCons a1 ar1)))
        with (print_attrparam a0 ++ [APTComma] ++ print_attrparam_list_with true (APLCons a1 ar1)).
      change (ap_list_fuel (APLCons a0 (APLCons a1 ar1)))
        with (S (Nat.max (ap_fuel a0) (ap_list_fuel (APLCons a1 ar1)))).
      rewrite !length_app. cbn [length]. lia.
Qed.

Theorem attrparam_print_parse_roundtrip : forall a,
  parse_attrparam (print_attrparam a) = KOk a.
Proof.
  intro a. unfold parse_attrparam.
  rewrite <- (app_nil_r (print_attrparam a)).
  rewrite attrparam_roundtrip_aux; [reflexivity | | exact I].
  rewrite app_nil_r. pose proof (ap_fuel_le_len a). lia.
Qed.

Theorem ksa_print_06_upstream_acons_drops_comma :
  let w := APCons 1 (APLCons (APInt 1) (APLCons (APInt 2) APLNil)) in
  parse_attrparam (print_attrparam_upstream w) = KErr KErrSyntax /\
  parse_attrparam (print_attrparam w) = KOk w.
Proof.
  split; reflexivity.
Qed.

(** ========================================================================= *)
(** * Section 7: General Expression Precedence & Literal/Scope Preservation   *)
(** ========================================================================= *)

(** ** 7a. C99 Expression Precedence Round-Trip (Unary/Binary/Ternary/Comma) *)

Inductive c_unop : Type := CUNeg | CUNot | CUBitNot.
Inductive c_binop : Type := CBMul | CBAdd | CBLt | CBAnd | CBComma.

Inductive c_expr : Type :=
| CEVar (id : Z)
| CEInt (v : Z) (k : c_int_kind)
| CEUnary (op : c_unop) (e : c_expr)
| CEBin (op : c_binop) (e1 e2 : c_expr)
| CETernary (c t f : c_expr).

Definition c_binop_prec (op : c_binop) : Z :=
  match op with CBMul => 40 | CBAdd => 50 | CBLt => 70 | CBAnd => 80 | CBComma => 95 end.

Definition c_expr_prec (e : c_expr) : Z :=
  match e with
  | CEVar _ | CEInt _ _ => 0
  | CEUnary _ _ => 30
  | CEBin op _ _ => c_binop_prec op
  | CETernary _ _ _ => 85
  end.

Definition c_expr_rbound (e : c_expr) : Z :=
  match e with CETernary _ _ _ => 86 | _ => c_expr_prec e end.

Inductive ce_tok : Type :=
| CETVar (id : Z) | CETInt (v : Z) (k : c_int_kind)
| CETUnop (op : c_unop) | CETBin (op : c_binop)
| CETQMark | CETColon | CETLParen | CETRParen.

Definition ce_next_prec (ts : list ce_tok) : Z :=
  match ts with CETBin op :: _ => c_binop_prec op | CETQMark :: _ => 85 | _ => 1000 end.

Definition wrap_ce_parens (need : bool) (ts : list ce_tok) : list ce_tok :=
  if need then [CETLParen] ++ ts ++ [CETRParen] else ts.

Fixpoint print_c_expr_raw (e : c_expr) : list ce_tok :=
  match e with
  | CEVar id => [CETVar id]
  | CEInt v k => [CETInt v k]
  | CEUnary op e1 =>
      CETUnop op :: wrap_ce_parens (Z.leb 31 (c_expr_prec e1)) (print_c_expr_raw e1)
  | CEBin op e1 e2 =>
      let p := c_binop_prec op in
      wrap_ce_parens (Z.leb (p + 1) (c_expr_prec e1)) (print_c_expr_raw e1)
        ++ [CETBin op]
        ++ wrap_ce_parens (Z.leb p (c_expr_prec e2)) (print_c_expr_raw e2)
  | CETernary c t f =>
      wrap_ce_parens (Z.leb 85 (c_expr_prec c)) (print_c_expr_raw c)
        ++ [CETQMark] ++ print_c_expr_raw t
        ++ [CETColon] ++ wrap_ce_parens (Z.leb 86 (c_expr_prec f)) (print_c_expr_raw f)
  end.

Definition print_c_expr_ctx (ctx_prec : Z) (e : c_expr) : list ce_tok :=
  wrap_ce_parens (Z.leb ctx_prec (c_expr_prec e)) (print_c_expr_raw e).

Definition print_c_expr (e : c_expr) : list ce_tok := print_c_expr_raw e.

Fixpoint parse_c_expr_prec (fuel : nat) (max_prec : Z) (ts : list ce_tok)
  : ksa_res (c_expr * list ce_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match parse_c_expr_primary n ts with
      | KOk (lhs, r1) => parse_c_expr_infix n max_prec lhs r1
      | KErr e => KErr e
      end
  end
with parse_c_expr_primary (fuel : nat) (ts : list ce_tok)
  : ksa_res (c_expr * list ce_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | CETVar id :: rest => KOk (CEVar id, rest)
      | CETInt v k :: rest => KOk (CEInt v k, rest)
      | CETUnop op :: rest =>
          match parse_c_expr_prec n 30 rest with
          | KOk (e1, r1) => KOk (CEUnary op e1, r1)
          | KErr e => KErr e
          end
      | CETLParen :: rest =>
          match parse_c_expr_prec n 100 rest with
          | KOk (e1, CETRParen :: r1) => KOk (e1, r1)
          | KOk _ => KErr KErrSyntax
          | KErr e => KErr e
          end
      | _ => KErr KErrSyntax
      end
  end
with parse_c_expr_infix (fuel : nat) (max_prec : Z) (lhs : c_expr) (ts : list ce_tok)
  : ksa_res (c_expr * list ce_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | CETBin op :: rest =>
          let p := c_binop_prec op in
          if Z.leb p max_prec then
            match parse_c_expr_prec n (p - 1) rest with
            | KOk (rhs, r1) => parse_c_expr_infix n max_prec (CEBin op lhs rhs) r1
            | KErr e => KErr e
            end
          else KOk (lhs, ts)
      | CETQMark :: rest =>
          if Z.leb 85 max_prec then
            match parse_c_expr_prec n 100 rest with
            | KOk (t, CETColon :: r1) =>
                match parse_c_expr_prec n 85 r1 with
                | KOk (f, r2) => parse_c_expr_infix n max_prec (CETernary lhs t f) r2
                | KErr e => KErr e
                end
            | KOk _ => KErr KErrSyntax
            | KErr e => KErr e
            end
          else KOk (lhs, ts)
      | _ => KOk (lhs, ts)
      end
  end.

Definition parse_c_expr (ts : list ce_tok) : ksa_res c_expr :=
  match parse_c_expr_prec (8 * length ts + 10)%nat 100 ts with
  | KOk (e, []) => KOk e
  | KOk _ => KErr KErrSyntax
  | KErr err => KErr err
  end.

Fixpoint ce_fuel (e : c_expr) : nat :=
  match e with
  | CEVar _ | CEInt _ _ => 3%nat
  | CEUnary _ e1 => (ce_fuel e1 + 6)%nat
  | CEBin _ e1 e2 => (ce_fuel e1 + ce_fuel e2 + 6)%nat
  | CETernary c t f => (ce_fuel c + ce_fuel t + ce_fuel f + 8)%nat
  end.

Lemma c_expr_prec_bounds : forall e, 0 <= c_expr_prec e <= 95 /\ 0 <= c_expr_rbound e <= 95.
Proof.
  destruct e; try (destruct op); simpl; lia.
Qed.

Lemma parse_c_expr_infix_stop : forall n max_prec lhs rest,
  max_prec < ce_next_prec rest ->
  parse_c_expr_infix (S n) max_prec lhs rest = KOk (lhs, rest).
Proof.
  intros n max_prec lhs [| tk tr] Hlt; simpl in *; [reflexivity |].
  destruct tk; try reflexivity;
  [destruct (Z.leb (c_binop_prec op) max_prec) eqn:E | destruct (Z.leb 85 max_prec) eqn:E];
  try (apply Z.leb_le in E; lia); reflexivity.
Qed.

Lemma c_expr_print_parse_aux : forall e max_prec rest fuel,
  (ce_fuel e <= fuel)%nat ->
  c_expr_prec e <= max_prec ->
  c_expr_rbound e <= ce_next_prec rest ->
  exists fuel',
    (fuel - ce_fuel e <= fuel')%nat /\
    parse_c_expr_prec fuel max_prec (print_c_expr_raw e ++ rest) =
      parse_c_expr_infix fuel' max_prec e rest.
Proof.
  induction e as [id | v k | op e1 IH1 | op e1 IH1 e2 IH2 | c IHc t IHt f IHf];
    intros max_prec rest fuel Hfuel Hmp Hnext.
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia. exists (S n). split; [cbn [ce_fuel]; lia | reflexivity].
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia. exists (S n). split; [cbn [ce_fuel]; lia | reflexivity].
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia.
    cbn [print_c_expr_raw parse_c_expr_prec parse_c_expr_primary app].
    fold (print_c_expr_ctx 31 e1).
    assert (Hlt30 : 30 < ce_next_prec rest)
      by (destruct rest as [| tk tr]; simpl; try lia; destruct tk; try lia; destruct op0; simpl; lia).
    assert (H1 : parse_c_expr_prec n 30 (print_c_expr_ctx 31 e1 ++ rest) = KOk (e1, rest)).
    { unfold print_c_expr_ctx, wrap_ce_parens. destruct (Z.leb 31 (c_expr_prec e1)) eqn:Ep1.
      - destruct n as [| [| m]]; try lia.
        cbn [parse_c_expr_prec parse_c_expr_primary app]. rewrite <- app_assoc. cbn [app].
        destruct (IH1 100 (CETRParen :: rest) m) as [f1 [Hf1 Heq1]];
          [lia | pose proof (c_expr_prec_bounds e1); lia | pose proof (c_expr_prec_bounds e1); simpl; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_c_expr_infix_stop by (simpl; lia).
        rewrite parse_c_expr_infix_stop by exact Hlt30. reflexivity.
      - apply Z.leb_gt in Ep1.
        destruct (IH1 30 rest n) as [f1 [Hf1 Heq1]]; [lia | lia | destruct e1; simpl in *; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_c_expr_infix_stop by exact Hlt30. reflexivity. }
    rewrite H1. exists (S n). split; [cbn [ce_fuel]; lia | reflexivity].
  - simpl in Hfuel, Hmp, Hnext. cbn [print_c_expr_raw].
    set (p := c_binop_prec op). rewrite <- !app_assoc. cbn [app].
    fold (print_c_expr_ctx (p + 1) e1) (print_c_expr_ctx p e2).
    set (tail_e1 := CETBin op :: print_c_expr_ctx p e2 ++ rest).
    assert (H1 : exists f1, (fuel - ce_fuel e1 - 2 <= f1)%nat /\
      parse_c_expr_prec fuel max_prec (print_c_expr_ctx (p + 1) e1 ++ tail_e1) =
      parse_c_expr_infix f1 max_prec e1 tail_e1).
    { unfold print_c_expr_ctx, wrap_ce_parens. destruct (Z.leb (p + 1) (c_expr_prec e1)) eqn:Ep1.
      - destruct fuel as [| [| n]]; try lia.
        cbn [parse_c_expr_prec parse_c_expr_primary app]. rewrite <- !app_assoc. cbn [app].
        destruct (IH1 100 (CETRParen :: tail_e1) n) as [f1 [Hf1 Heq1]];
          [lia | pose proof (c_expr_prec_bounds e1); lia | pose proof (c_expr_prec_bounds e1); simpl; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_c_expr_infix_stop by (simpl; lia). exists (S n). split; [lia | reflexivity].
      - apply Z.leb_gt in Ep1.
        assert (Hrb1 : c_expr_rbound e1 <= p)
          by (destruct e1; simpl in *; try lia; unfold p in *; destruct op; simpl in *; lia).
        destruct (IH1 max_prec tail_e1 fuel) as [f1 [Hf1 Heq1]];
          [lia | lia | unfold tail_e1; simpl; fold p; exact Hrb1 |].
        exists f1. split; [lia | exact Heq1]. }
    destruct H1 as [f1 [Hf1 Heq1]]. rewrite Heq1. unfold tail_e1.
    destruct f1 as [| f1']; [lia |]. cbn [parse_c_expr_infix]. fold p.
    destruct (Z.leb p max_prec) eqn:Epm; [| apply Z.leb_gt in Epm; lia].
    assert (H2 : parse_c_expr_prec f1' (p - 1) (print_c_expr_ctx p e2 ++ rest) = KOk (e2, rest)).
    { unfold print_c_expr_ctx, wrap_ce_parens. destruct (Z.leb p (c_expr_prec e2)) eqn:Ep2.
      - destruct f1' as [| [| m]]; try lia.
        cbn [parse_c_expr_prec parse_c_expr_primary app]. rewrite <- app_assoc. cbn [app].
        destruct (IH2 100 (CETRParen :: rest) m) as [f2 [Hf2 Heq2]];
          [lia | pose proof (c_expr_prec_bounds e2); lia | pose proof (c_expr_prec_bounds e2); simpl; lia |].
        rewrite Heq2. destruct f2 as [| f2']; [lia |].
        rewrite parse_c_expr_infix_stop by (simpl; lia).
        rewrite parse_c_expr_infix_stop by lia. reflexivity.
      - apply Z.leb_gt in Ep2.
        assert (Hrb2 : c_expr_rbound e2 <= ce_next_prec rest)
          by (destruct e2; simpl in *; lia).
        destruct (IH2 (p - 1) rest f1') as [f2 [Hf2 Heq2]]; [lia | lia | exact Hrb2 |].
        rewrite Heq2. destruct f2 as [| f2']; [lia |].
        rewrite parse_c_expr_infix_stop by lia. reflexivity. }
    rewrite H2. exists f1'. split; [cbn [ce_fuel]; lia | reflexivity].
  - simpl in Hfuel, Hmp, Hnext. cbn [print_c_expr_raw]. rewrite <- !app_assoc. cbn [app].
    fold (print_c_expr_ctx 85 c) (print_c_expr_ctx 86 f).
    set (tail_c := CETQMark :: print_c_expr_raw t ++ CETColon :: print_c_expr_ctx 86 f ++ rest).
    assert (H1 : exists f1, (fuel - ce_fuel c - 2 <= f1)%nat /\
      parse_c_expr_prec fuel max_prec (print_c_expr_ctx 85 c ++ tail_c) =
      parse_c_expr_infix f1 max_prec c tail_c).
    { unfold print_c_expr_ctx, wrap_ce_parens. destruct (Z.leb 85 (c_expr_prec c)) eqn:Epc.
      - destruct fuel as [| [| n]]; try lia.
        cbn [parse_c_expr_prec parse_c_expr_primary app]. rewrite <- !app_assoc. cbn [app].
        destruct (IHc 100 (CETRParen :: tail_c) n) as [f1 [Hf1 Heq1]];
          [lia | pose proof (c_expr_prec_bounds c); lia | pose proof (c_expr_prec_bounds c); simpl; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_c_expr_infix_stop by (simpl; lia). exists (S n). split; [lia | reflexivity].
      - apply Z.leb_gt in Epc.
        destruct (IHc max_prec tail_c fuel) as [f1 [Hf1 Heq1]];
          [lia | lia | unfold tail_c; destruct c; simpl in *; lia |].
        exists f1. split; [lia | exact Heq1]. }
    destruct H1 as [f1 [Hf1 Heq1]]. rewrite Heq1. destruct f1 as [| f1']; [lia |].
    unfold tail_c. cbn [parse_c_expr_infix].
    destruct (Z.leb 85 max_prec) eqn:E85; [| apply Z.leb_gt in E85; lia].
    destruct (IHt 100 (CETColon :: print_c_expr_ctx 86 f ++ rest) f1') as [ft [Hft Heqt]];
      [lia | pose proof (c_expr_prec_bounds t); lia | pose proof (c_expr_prec_bounds t); simpl; lia |].
    rewrite Heqt. destruct ft as [| ft']; [lia |].
    rewrite parse_c_expr_infix_stop by (simpl; lia).
    assert (Hf : parse_c_expr_prec f1' 85 (print_c_expr_ctx 86 f ++ rest) = KOk (f, rest)).
    { unfold print_c_expr_ctx, wrap_ce_parens. destruct (Z.leb 86 (c_expr_prec f)) eqn:Epf.
      - destruct f1' as [| [| m]]; try lia.
        cbn [parse_c_expr_prec parse_c_expr_primary app]. rewrite <- app_assoc. cbn [app].
        destruct (IHf 100 (CETRParen :: rest) m) as [ff [Hff Heqf]];
          [lia | pose proof (c_expr_prec_bounds f); lia | pose proof (c_expr_prec_bounds f); simpl; lia |].
        rewrite Heqf. destruct ff as [| ff']; [lia |].
        rewrite parse_c_expr_infix_stop by (simpl; lia).
        rewrite parse_c_expr_infix_stop by lia. reflexivity.
      - apply Z.leb_gt in Epf.
        destruct (IHf 85 rest f1') as [ff [Hff Heqf]]; [lia | lia | destruct f; simpl in *; lia |].
        rewrite Heqf. destruct ff as [| ff']; [lia |].
        rewrite parse_c_expr_infix_stop by lia. reflexivity. }
    rewrite Hf. exists f1'. split; [cbn [ce_fuel]; lia | reflexivity].
Qed.

Lemma ce_fuel_le_len : forall e, (ce_fuel e <= 8 * length (print_c_expr_raw e))%nat.
Proof.
  assert (Hwrap : forall b ts, (length ts <= length (wrap_ce_parens b ts))%nat).
  { intros [] ts; unfold wrap_ce_parens; [rewrite !length_app; simpl; lia | lia]. }
  induction e as [id | v k | op e1 IH1 | op e1 IH1 e2 IH2 | c IHc t IHt f IHf];
    cbn [ce_fuel print_c_expr_raw]; try (cbn [length]; lia).
  - cbn [length]. pose proof (Hwrap (Z.leb 31 (c_expr_prec e1)) (print_c_expr_raw e1)). lia.
  - rewrite !length_app. cbn [length].
    pose proof (Hwrap (Z.leb (c_binop_prec op + 1) (c_expr_prec e1)) (print_c_expr_raw e1)).
    pose proof (Hwrap (Z.leb (c_binop_prec op) (c_expr_prec e2)) (print_c_expr_raw e2)). lia.
  - rewrite !length_app. cbn [length].
    pose proof (Hwrap (Z.leb 85 (c_expr_prec c)) (print_c_expr_raw c)).
    pose proof (Hwrap (Z.leb 86 (c_expr_prec f)) (print_c_expr_raw f)). lia.
Qed.

Theorem c_expr_print_parse_roundtrip : forall e,
  parse_c_expr (print_c_expr e) = KOk e.
Proof.
  intro e. unfold parse_c_expr, print_c_expr.
  rewrite <- (app_nil_r (print_c_expr_raw e)).
  destruct (c_expr_print_parse_aux e 100 [] (8 * length (print_c_expr_raw e ++ []) + 10)%nat)
    as [f' [Hf' Heq]].
  - rewrite app_nil_r. pose proof (ce_fuel_le_len e). lia.
  - pose proof (c_expr_prec_bounds e). lia.
  - pose proof (c_expr_prec_bounds e). simpl. lia.
  - rewrite Heq. destruct f' as [| f1].
    + rewrite app_nil_r in Hf'. pose proof (ce_fuel_le_len e). lia.
    + rewrite parse_c_expr_infix_stop; [reflexivity | simpl; lia].
Qed.

(** ** 7b. ACSL Predicate Precedence Round-Trip (!, &&, ^^, ||, ==>, <==>) *)

Inductive acsl_binop : Type := ABAnd | ABXor | ABOr | ABImplies | ABIff.

Inductive acsl_pred : Type :=
| APAtom (id : Z)
| APNot (p : acsl_pred)
| APBin (op : acsl_binop) (p1 p2 : acsl_pred).

Definition acsl_binop_prec (op : acsl_binop) : Z :=
  match op with ABAnd => 75 | ABXor => 78 | ABOr => 80 | ABImplies => 85 | ABIff => 90 end.

Definition acsl_binop_right_assoc (op : acsl_binop) : bool :=
  match op with ABImplies => true | _ => false end.

Definition acsl_pred_prec (p : acsl_pred) : Z :=
  match p with APAtom _ => 0 | APNot _ => 30 | APBin op _ _ => acsl_binop_prec op end.

Definition acsl_pred_rbound (p : acsl_pred) : Z :=
  match p with APBin ABImplies _ _ => 86 | _ => acsl_pred_prec p end.

Inductive apred_tok : Type :=
| APTAtom (id : Z) | APTNot | APTBin (op : acsl_binop) | APTLP | APTRP.

Definition apred_next_prec (ts : list apred_tok) : Z :=
  match ts with APTBin op :: _ => acsl_binop_prec op | _ => 1000 end.

Definition wrap_ap_parens (need : bool) (ts : list apred_tok) : list apred_tok :=
  if need then [APTLP] ++ ts ++ [APTRP] else ts.

Fixpoint print_acsl_pred_raw (p : acsl_pred) : list apred_tok :=
  match p with
  | APAtom id => [APTAtom id]
  | APNot p1 =>
      APTNot :: wrap_ap_parens (Z.leb 31 (acsl_pred_prec p1)) (print_acsl_pred_raw p1)
  | APBin op p1 p2 =>
      let pr := acsl_binop_prec op in
      if acsl_binop_right_assoc op then
        wrap_ap_parens (Z.leb pr (acsl_pred_prec p1)) (print_acsl_pred_raw p1)
          ++ [APTBin op]
          ++ wrap_ap_parens (Z.leb (pr + 1) (acsl_pred_prec p2)) (print_acsl_pred_raw p2)
      else
        wrap_ap_parens (Z.leb (pr + 1) (acsl_pred_prec p1)) (print_acsl_pred_raw p1)
          ++ [APTBin op]
          ++ wrap_ap_parens (Z.leb pr (acsl_pred_prec p2)) (print_acsl_pred_raw p2)
  end.

Definition print_acsl_pred_ctx (ctx_prec : Z) (p : acsl_pred) : list apred_tok :=
  wrap_ap_parens (Z.leb ctx_prec (acsl_pred_prec p)) (print_acsl_pred_raw p).

Definition print_acsl_pred (p : acsl_pred) : list apred_tok := print_acsl_pred_raw p.

Fixpoint parse_acsl_pred_prec (fuel : nat) (max_prec : Z) (ts : list apred_tok)
  : ksa_res (acsl_pred * list apred_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match parse_acsl_pred_primary n ts with
      | KOk (lhs, r1) => parse_acsl_pred_infix n max_prec lhs r1
      | KErr e => KErr e
      end
  end
with parse_acsl_pred_primary (fuel : nat) (ts : list apred_tok)
  : ksa_res (acsl_pred * list apred_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | APTAtom id :: rest => KOk (APAtom id, rest)
      | APTNot :: rest =>
          match parse_acsl_pred_prec n 30 rest with
          | KOk (p1, r1) => KOk (APNot p1, r1)
          | KErr e => KErr e
          end
      | APTLP :: rest =>
          match parse_acsl_pred_prec n 100 rest with
          | KOk (p1, APTRP :: r1) => KOk (p1, r1)
          | KOk _ => KErr KErrSyntax
          | KErr e => KErr e
          end
      | _ => KErr KErrSyntax
      end
  end
with parse_acsl_pred_infix (fuel : nat) (max_prec : Z) (lhs : acsl_pred) (ts : list apred_tok)
  : ksa_res (acsl_pred * list apred_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | APTBin op :: rest =>
          let pr := acsl_binop_prec op in
          if Z.leb pr max_prec then
            let rhs_prec := if acsl_binop_right_assoc op then pr else pr - 1 in
            match parse_acsl_pred_prec n rhs_prec rest with
            | KOk (rhs, r1) => parse_acsl_pred_infix n max_prec (APBin op lhs rhs) r1
            | KErr e => KErr e
            end
          else KOk (lhs, ts)
      | _ => KOk (lhs, ts)
      end
  end.

Definition parse_acsl_pred (ts : list apred_tok) : ksa_res acsl_pred :=
  match parse_acsl_pred_prec (8 * length ts + 10)%nat 100 ts with
  | KOk (p, []) => KOk p
  | KOk _ => KErr KErrSyntax
  | KErr e => KErr e
  end.

Fixpoint apred_fuel (p : acsl_pred) : nat :=
  match p with
  | APAtom _ => 3%nat
  | APNot p1 => (apred_fuel p1 + 6)%nat
  | APBin _ p1 p2 => (apred_fuel p1 + apred_fuel p2 + 6)%nat
  end.

Lemma acsl_pred_prec_bounds : forall p, 0 <= acsl_pred_prec p <= 90 /\ 0 <= acsl_pred_rbound p <= 90.
Proof.
  destruct p; try (destruct op); simpl; lia.
Qed.

Lemma parse_acsl_pred_infix_stop : forall n max_prec lhs rest,
  max_prec < apred_next_prec rest ->
  parse_acsl_pred_infix (S n) max_prec lhs rest = KOk (lhs, rest).
Proof.
  intros n max_prec lhs [| tk tr] Hlt; simpl in *; [reflexivity |].
  destruct tk; try reflexivity.
  destruct (Z.leb (acsl_binop_prec op) max_prec) eqn:E; [apply Z.leb_le in E; lia | reflexivity].
Qed.

Lemma acsl_pred_print_parse_aux : forall p max_prec rest fuel,
  (apred_fuel p <= fuel)%nat ->
  acsl_pred_prec p <= max_prec ->
  acsl_pred_rbound p <= apred_next_prec rest ->
  exists fuel',
    (fuel - apred_fuel p <= fuel')%nat /\
    parse_acsl_pred_prec fuel max_prec (print_acsl_pred_raw p ++ rest) =
      parse_acsl_pred_infix fuel' max_prec p rest.
Proof.
  induction p as [id | p1 IH1 | op p1 IH1 p2 IH2];
    intros max_prec rest fuel Hfuel Hmp Hnext.
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia. exists (S n). split; [cbn [apred_fuel]; lia | reflexivity].
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia.
    cbn [print_acsl_pred_raw parse_acsl_pred_prec parse_acsl_pred_primary app].
    fold (print_acsl_pred_ctx 31 p1).
    assert (Hlt30 : 30 < apred_next_prec rest)
      by (destruct rest as [| tk tr]; simpl; try lia; destruct tk; try lia; destruct op; simpl; lia).
    assert (H1 : parse_acsl_pred_prec n 30 (print_acsl_pred_ctx 31 p1 ++ rest) = KOk (p1, rest)).
    { unfold print_acsl_pred_ctx, wrap_ap_parens. destruct (Z.leb 31 (acsl_pred_prec p1)) eqn:Ep1.
      - destruct n as [| [| m]]; try lia.
        cbn [parse_acsl_pred_prec parse_acsl_pred_primary app]. rewrite <- app_assoc. cbn [app].
        destruct (IH1 100 (APTRP :: rest) m) as [f1 [Hf1 Heq1]];
          [lia | pose proof (acsl_pred_prec_bounds p1); lia | pose proof (acsl_pred_prec_bounds p1); simpl; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_acsl_pred_infix_stop by (simpl; lia).
        rewrite parse_acsl_pred_infix_stop by exact Hlt30. reflexivity.
      - apply Z.leb_gt in Ep1.
        destruct (IH1 30 rest n) as [f1 [Hf1 Heq1]];
          [lia | lia | destruct p1; simpl in *; [lia | lia | destruct op; simpl in *; lia] |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_acsl_pred_infix_stop by exact Hlt30. reflexivity. }
    rewrite H1. exists (S n). split; [cbn [apred_fuel]; lia | reflexivity].
  - simpl in Hfuel, Hmp, Hnext. cbn [print_acsl_pred_raw].
    destruct (acsl_binop_right_assoc op) eqn:Era.
    + destruct op; try discriminate. simpl in *. rewrite <- !app_assoc. cbn [app].
      fold (print_acsl_pred_ctx 85 p1) (print_acsl_pred_ctx 86 p2).
      set (tail_p1 := APTBin ABImplies :: print_acsl_pred_ctx 86 p2 ++ rest).
      assert (H1 : exists f1, (fuel - apred_fuel p1 - 2 <= f1)%nat /\
        parse_acsl_pred_prec fuel max_prec (print_acsl_pred_ctx 85 p1 ++ tail_p1) =
        parse_acsl_pred_infix f1 max_prec p1 tail_p1).
      { unfold print_acsl_pred_ctx, wrap_ap_parens. destruct (Z.leb 85 (acsl_pred_prec p1)) eqn:Ep1.
        - destruct fuel as [| [| n]]; try lia.
          cbn [parse_acsl_pred_prec parse_acsl_pred_primary app]. rewrite <- !app_assoc. cbn [app].
          destruct (IH1 100 (APTRP :: tail_p1) n) as [f1 [Hf1 Heq1]];
            [lia | pose proof (acsl_pred_prec_bounds p1); lia | pose proof (acsl_pred_prec_bounds p1); simpl; lia |].
          rewrite Heq1. destruct f1 as [| f1']; [lia |].
          rewrite parse_acsl_pred_infix_stop by (simpl; lia). exists (S n). split; [lia | reflexivity].
        - apply Z.leb_gt in Ep1.
          destruct (IH1 max_prec tail_p1 fuel) as [f1 [Hf1 Heq1]];
            [lia | lia | unfold tail_p1; destruct p1; simpl in *; [lia | lia | destruct op; simpl in *; lia] |].
          exists f1. split; [lia | exact Heq1]. }
      destruct H1 as [f1 [Hf1 Heq1]]. rewrite Heq1. unfold tail_p1.
      destruct f1 as [| f1']; [lia |]. cbn [parse_acsl_pred_infix acsl_binop_prec acsl_binop_right_assoc].
      destruct (Z.leb 85 max_prec) eqn:E85; [| apply Z.leb_gt in E85; lia].
      assert (H2 : parse_acsl_pred_prec f1' 85 (print_acsl_pred_ctx 86 p2 ++ rest) = KOk (p2, rest)).
      { unfold print_acsl_pred_ctx, wrap_ap_parens. destruct (Z.leb 86 (acsl_pred_prec p2)) eqn:Ep2.
        - destruct f1' as [| [| m]]; try lia.
          cbn [parse_acsl_pred_prec parse_acsl_pred_primary app]. rewrite <- app_assoc. cbn [app].
          destruct (IH2 100 (APTRP :: rest) m) as [f2 [Hf2 Heq2]];
            [lia | pose proof (acsl_pred_prec_bounds p2); lia | pose proof (acsl_pred_prec_bounds p2); simpl; lia |].
          rewrite Heq2. destruct f2 as [| f2']; [lia |].
          rewrite parse_acsl_pred_infix_stop by (simpl; lia).
          rewrite parse_acsl_pred_infix_stop by lia. reflexivity.
        - apply Z.leb_gt in Ep2.
          destruct (IH2 85 rest f1') as [f2 [Hf2 Heq2]];
            [lia | lia | destruct p2; simpl in *; [lia | lia | destruct op; simpl in *; lia] |].
          rewrite Heq2. destruct f2 as [| f2']; [lia |].
          rewrite parse_acsl_pred_infix_stop by lia. reflexivity. }
      rewrite H2. exists f1'. split; [cbn [apred_fuel]; lia | reflexivity].
    + set (pr := acsl_binop_prec op). rewrite <- !app_assoc. cbn [app].
      fold (print_acsl_pred_ctx (pr + 1) p1) (print_acsl_pred_ctx pr p2).
      set (tail_p1 := APTBin op :: print_acsl_pred_ctx pr p2 ++ rest).
      assert (H1 : exists f1, (fuel - apred_fuel p1 - 2 <= f1)%nat /\
        parse_acsl_pred_prec fuel max_prec (print_acsl_pred_ctx (pr + 1) p1 ++ tail_p1) =
        parse_acsl_pred_infix f1 max_prec p1 tail_p1).
      { unfold print_acsl_pred_ctx, wrap_ap_parens. destruct (Z.leb (pr + 1) (acsl_pred_prec p1)) eqn:Ep1.
        - destruct fuel as [| [| n]]; try lia.
          cbn [parse_acsl_pred_prec parse_acsl_pred_primary app]. rewrite <- !app_assoc. cbn [app].
          destruct (IH1 100 (APTRP :: tail_p1) n) as [f1 [Hf1 Heq1]];
            [lia | pose proof (acsl_pred_prec_bounds p1); lia | pose proof (acsl_pred_prec_bounds p1); simpl; lia |].
          rewrite Heq1. destruct f1 as [| f1']; [lia |].
          rewrite parse_acsl_pred_infix_stop by (simpl; lia). exists (S n). split; [lia | reflexivity].
        - apply Z.leb_gt in Ep1.
          assert (Hrb1 : acsl_pred_rbound p1 <= pr)
            by (destruct p1; simpl in *; try lia; destruct op0; simpl in *; try lia;
                unfold pr in *; destruct op; simpl in *; try discriminate; lia).
          destruct (IH1 max_prec tail_p1 fuel) as [f1 [Hf1 Heq1]];
            [lia | lia | unfold tail_p1; simpl; fold pr; exact Hrb1 |].
          exists f1. split; [lia | exact Heq1]. }
      destruct H1 as [f1 [Hf1 Heq1]]. rewrite Heq1. unfold tail_p1.
      destruct f1 as [| f1']; [lia |]. cbn [parse_acsl_pred_infix]. fold pr. rewrite Era.
      destruct (Z.leb pr max_prec) eqn:Epm; [| apply Z.leb_gt in Epm; lia].
      assert (Hpr_le : pr <= apred_next_prec rest)
        by (unfold pr; destruct op; simpl in *; try discriminate; lia).
      assert (H2 : parse_acsl_pred_prec f1' (pr - 1) (print_acsl_pred_ctx pr p2 ++ rest) = KOk (p2, rest)).
      { unfold print_acsl_pred_ctx, wrap_ap_parens. destruct (Z.leb pr (acsl_pred_prec p2)) eqn:Ep2.
        - destruct f1' as [| [| m]]; try lia.
          cbn [parse_acsl_pred_prec parse_acsl_pred_primary app]. rewrite <- app_assoc. cbn [app].
          destruct (IH2 100 (APTRP :: rest) m) as [f2 [Hf2 Heq2]];
            [lia | pose proof (acsl_pred_prec_bounds p2); lia | pose proof (acsl_pred_prec_bounds p2); simpl; lia |].
          rewrite Heq2. destruct f2 as [| f2']; [lia |].
          rewrite parse_acsl_pred_infix_stop by (simpl; lia).
          rewrite parse_acsl_pred_infix_stop by lia. reflexivity.
        - apply Z.leb_gt in Ep2.
          assert (Hrb2 : acsl_pred_rbound p2 <= apred_next_prec rest)
            by (destruct p2; simpl in *; try lia; destruct op0; simpl in *; try lia;
                unfold pr in *; destruct op; simpl in *; try discriminate; lia).
          destruct (IH2 (pr - 1) rest f1') as [f2 [Hf2 Heq2]]; [lia | lia | exact Hrb2 |].
          rewrite Heq2. destruct f2 as [| f2']; [lia |].
          rewrite parse_acsl_pred_infix_stop by lia. reflexivity. }
      rewrite H2. exists f1'. split; [cbn [apred_fuel]; lia | reflexivity].
Qed.

Lemma apred_fuel_le_len : forall p, (apred_fuel p <= 8 * length (print_acsl_pred_raw p))%nat.
Proof.
  assert (Hwrap : forall b ts, (length ts <= length (wrap_ap_parens b ts))%nat).
  { intros [] ts; unfold wrap_ap_parens; [rewrite !length_app; simpl; lia | lia]. }
  induction p as [id | p1 IH1 | op p1 IH1 p2 IH2];
    cbn [apred_fuel print_acsl_pred_raw]; try (cbn [length]; lia).
  - cbn [length]. pose proof (Hwrap (Z.leb 31 (acsl_pred_prec p1)) (print_acsl_pred_raw p1)). lia.
  - destruct (acsl_binop_right_assoc op); rewrite !length_app; cbn [length].
    + pose proof (Hwrap (Z.leb (acsl_binop_prec op) (acsl_pred_prec p1)) (print_acsl_pred_raw p1)).
      pose proof (Hwrap (Z.leb (acsl_binop_prec op + 1) (acsl_pred_prec p2)) (print_acsl_pred_raw p2)). lia.
    + pose proof (Hwrap (Z.leb (acsl_binop_prec op + 1) (acsl_pred_prec p1)) (print_acsl_pred_raw p1)).
      pose proof (Hwrap (Z.leb (acsl_binop_prec op) (acsl_pred_prec p2)) (print_acsl_pred_raw p2)). lia.
Qed.

Theorem acsl_pred_print_parse_roundtrip : forall p,
  parse_acsl_pred (print_acsl_pred p) = KOk p.
Proof.
  intro p. unfold parse_acsl_pred, print_acsl_pred.
  rewrite <- (app_nil_r (print_acsl_pred_raw p)).
  destruct (acsl_pred_print_parse_aux p 100 [] (8 * length (print_acsl_pred_raw p ++ []) + 10)%nat)
    as [f' [Hf' Heq]].
  - rewrite app_nil_r. pose proof (apred_fuel_le_len p). lia.
  - pose proof (acsl_pred_prec_bounds p). lia.
  - pose proof (acsl_pred_prec_bounds p). simpl. lia.
  - rewrite Heq. destruct f' as [| f1].
    + rewrite app_nil_r in Hf'. pose proof (apred_fuel_le_len p). lia.
    + rewrite parse_acsl_pred_infix_stop; [reflexivity | simpl; lia].
Qed.

(** ** 7c. Integer Literal Suffix & Lexical Scope Preservation *)

Definition is_std_lit_kind (k : c_int_kind) : bool :=
  match k with
  | CIKInt | CIKUInt | CIKLong | CIKULong | CIKLongLong | CIKULongLong => true
  | _ => false
  end.

Definition print_c_int_suffix (k : c_int_kind) : bstring :=
  match k with
  | CIKInt => [] | CIKUInt => [85] | CIKLong => [76]
  | CIKULong => [85; 76] | CIKLongLong => [76; 76] | CIKULongLong => [85; 76; 76]
  | _ => []
  end.

Definition parse_c_int_suffix (s : bstring) : ksa_res c_int_kind :=
  match s with
  | [] => KOk CIKInt | [85] => KOk CIKUInt | [76] => KOk CIKLong
  | [85; 76] => KOk CIKULong | [76; 76] => KOk CIKLongLong | [85; 76; 76] => KOk CIKULongLong
  | _ => KErr KErrSyntax
  end.

Theorem c_int_literal_suffix_preserves_kind_and_range : forall k v,
  is_std_lit_kind k = true ->
  c_int_in_range k v = true ->
  parse_c_int_suffix (print_c_int_suffix k) = KOk k /\
  c_int_min k <= v <= c_int_max k.
Proof.
  intros k v Hstd Hrng. split.
  - destruct k; simpl in Hstd; try discriminate; reflexivity.
  - apply c_int_in_range_iff. exact Hrng.
Qed.

Definition scope_env : Type := list (Z * Z).

Fixpoint lookup_scope (env : scope_env) (x : Z) : option Z :=
  match env with
  | [] => None
  | (k, v) :: rest => if Z.eqb k x then Some v else lookup_scope rest x
  end.

Definition print_fresh_binder (outer : scope_env) (x new_id v : Z) : scope_env :=
  (new_id, v) :: outer.

Theorem scope_disambiguation_preserves_outer_binding : forall outer x new_id v,
  new_id <> x ->
  lookup_scope (print_fresh_binder outer x new_id v) x = lookup_scope outer x /\
  lookup_scope (print_fresh_binder outer x new_id v) new_id = Some v.
Proof.
  intros outer x new_id v Hne. unfold print_fresh_binder. simpl. split.
  - destruct (Z.eqb new_id x) eqn:E; [apply Z.eqb_eq in E; congruence | reflexivity].
  - rewrite Z.eqb_refl. reflexivity.
Qed.
