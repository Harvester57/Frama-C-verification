(* LogicLexerCore.v -- Stage 45 (Parser_core).

   Formally verified ACSL lexer front end modeling
   src/kernel/internals/parsing/logic_lexer.mll (defects D8 #338 and
   D9 #339):
   - Full-sequence base-16 ACSL hex escape decoder with narrow/wide width
     checking (D8a #338).
   - Bounds-checked octal escape decoder and strict C99 simple escape
     decoder rejecting unrecognized escapes (D8b/c #338).
   - Unicode scalar value validator for \u / \U UCN escapes (D8c #338).
   - Single-codepoint RFC 3629 UTF-8 scanner preventing greedy operator
     fusion (D8d #338).
   - Pure functional state_stack without cross-annotation state leaks and
     context-safe ATokCheck/ATokAdmit + ATokRequires merging (D9 #339).
   - Faithful _upstream models for negative-witness refutation. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Local ASCII constants.                                              *)
(* ------------------------------------------------------------------ *)

Definition ch_bel : Z := 7.
Definition ch_bs : Z := 8.
Definition ch_1 : Z := 49.
Definition ch_2 : Z := 50.
Definition ch_3 : Z := 51.
Definition ch_4 : Z := 52.
Definition ch_8 : Z := 56.
Definition ch_b : Z := 98.
Definition ch_n : Z := 110.
Definition ch_r : Z := 114.
Definition ch_t : Z := 116.
Definition ch_v : Z := 118.

(* ------------------------------------------------------------------ *)
(* 1. ACSL hex escape decoder (D8a #338).                              *)
(* ------------------------------------------------------------------ *)

Definition max_hex_val (is_wide : bool) : Z :=
  if is_wide then 4294967295 else 255.

Fixpoint parse_hex_digits_go (acc : Z) (ds : bstring) : option Z :=
  match ds with
  | [] => Some acc
  | d :: tl =>
    match hex_digit_val d with
    | Some v => parse_hex_digits_go (acc * 16 + v) tl
    | None => None
    end
  end.

Lemma parse_hex_digits_go_nonneg : forall ds acc v,
  0 <= acc ->
  parse_hex_digits_go acc ds = Some v ->
  0 <= v.
Proof.
  induction ds as [| d tl IH]; intros acc v Hacc H; simpl in H.
  - inversion H; subst; lia.
  - destruct (hex_digit_val d) as [dv |] eqn:Ed; [| discriminate].
    pose proof (hex_digit_val_bound d dv Ed) as Hdv.
    apply (IH (acc * 16 + dv) v); [lia | exact H].
Qed.

Definition lex_acsl_hex_escape (digits : bstring) (is_wide : bool) : res (list Z) :=
  match digits with
  | [] => Err ErrInvalidEscape
  | _ :: _ =>
    match parse_hex_digits_go 0 digits with
    | None => Err ErrInvalidEscape
    | Some v =>
      if Z.leb v (max_hex_val is_wide) then Ok [v] else Err ErrHexOverflow
    end
  end.

Fixpoint lex_acsl_hex_chunks_upstream (ds : bstring) : res (list Z) :=
  match ds with
  | [] => Ok []
  | [d1] =>
    match hex_digit_val d1 with
    | Some v1 => Ok [v1]
    | None => Err ErrInvalidEscape
    end
  | d1 :: d2 :: rest =>
    match hex_digit_val d1, hex_digit_val d2 with
    | Some v1, Some v2 =>
      match lex_acsl_hex_chunks_upstream rest with
      | Ok tl => Ok ((v1 * 16 + v2) :: tl)
      | Err e => Err e
      end
    | _, _ => Err ErrInvalidEscape
    end
  end.

Definition lex_acsl_hex_escape_upstream (digits : bstring) (_is_wide : bool)
  : res (list Z) :=
  match digits with
  | [] => Err ErrInvalidEscape
  | _ :: _ => lex_acsl_hex_chunks_upstream digits
  end.

Definition acsl_char_shift (is_wide : bool) : Z :=
  if is_wide then 4294967296 else 256.

Fixpoint acsl_char_list_value_go (base acc : Z) (cs : list Z) : Z :=
  match cs with
  | [] => acc
  | c :: tl => acsl_char_list_value_go base (acc * base + c) tl
  end.

Definition acsl_char_list_value (is_wide : bool) (cs : list Z) : Z :=
  acsl_char_list_value_go (acsl_char_shift is_wide) 0 cs.

Theorem lex_acsl_hex_single_char : forall digits is_wide cs,
  lex_acsl_hex_escape digits is_wide = Ok cs ->
  exists v, cs = [v] /\ 0 <= v <= max_hex_val is_wide.
Proof.
  intros digits is_wide cs H.
  unfold lex_acsl_hex_escape in H.
  destruct digits as [| d tl]; [discriminate |].
  destruct (parse_hex_digits_go 0 (d :: tl)) as [v |] eqn:Ep; [| discriminate].
  destruct (Z.leb v (max_hex_val is_wide)) eqn:Eb; [| discriminate].
  inversion H; subst.
  apply Z.leb_le in Eb.
  pose proof (parse_hex_digits_go_nonneg (d :: tl) 0 v ltac:(lia) Ep) as Hnn.
  exists v. split; [reflexivity | lia].
Qed.

Theorem lex_acsl_hex_no_crash : forall digits is_wide,
  lex_acsl_hex_escape digits is_wide <> Err ErrCrash.
Proof.
  intros digits is_wide. unfold lex_acsl_hex_escape.
  destruct digits; [discriminate |].
  destruct (parse_hex_digits_go 0 _); [| discriminate].
  destruct (Z.leb _ _); discriminate.
Qed.

Theorem lex_acsl_hex_041_is_65 :
  lex_acsl_hex_escape [ch_0; ch_4; ch_1] false = Ok [65] /\
  acsl_char_list_value false [65] = 65 /\
  lex_acsl_hex_escape_upstream [ch_0; ch_4; ch_1] false = Ok [4; 1] /\
  acsl_char_list_value false [4; 1] = 1025.
Proof.
  repeat split; reflexivity.
Qed.

Theorem lex_acsl_hex_wide_1234_is_4660 :
  lex_acsl_hex_escape [ch_1; ch_2; ch_3; ch_4] true = Ok [4660] /\
  acsl_char_list_value true [4660] = 4660 /\
  lex_acsl_hex_escape_upstream [ch_1; ch_2; ch_3; ch_4] true = Ok [18; 52] /\
  acsl_char_list_value true [18; 52] = 77309411380.
Proof.
  repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. ACSL octal & simple escape decoders (D8b/c #338).                *)
(* ------------------------------------------------------------------ *)

Fixpoint parse_oct_digits_go (acc : Z) (ds : bstring) : option Z :=
  match ds with
  | [] => Some acc
  | d :: tl =>
    if is_oct_digit d then
      parse_oct_digits_go (acc * 8 + (d - ch_0)) tl
    else
      None
  end.

Lemma parse_oct_digits_go_nonneg : forall ds acc v,
  0 <= acc ->
  parse_oct_digits_go acc ds = Some v ->
  0 <= v.
Proof.
  induction ds as [| d tl IH]; intros acc v Hacc H; simpl in H.
  - inversion H; subst; lia.
  - destruct (is_oct_digit d) eqn:Ed; [| discriminate].
    unfold is_oct_digit in Ed.
    apply andb_true_iff in Ed as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    apply (IH (acc * 8 + (d - ch_0)) v); [lia | exact H].
Qed.

Definition lex_acsl_oct_escape (digits : bstring) : res Z :=
  match digits with
  | [_] | [_; _] | [_; _; _] =>
    match parse_oct_digits_go 0 digits with
    | None => Err ErrInvalidEscape
    | Some v =>
      if Z.leb v 255 then Ok v else Err ErrOctalOverflow
    end
  | _ => Err ErrInvalidEscape
  end.

Definition lex_acsl_oct_escape_upstream (digits : bstring) : res Z :=
  match digits with
  | [_] | [_; _] | [_; _; _] =>
    match parse_oct_digits_go 0 digits with
    | None => Err ErrInvalidEscape
    | Some v =>
      if Z.leb v 255 then Ok v else Err ErrCrash
    end
  | _ => Err ErrInvalidEscape
  end.

Theorem lex_acsl_oct_escape_bounds : forall digits v,
  lex_acsl_oct_escape digits = Ok v ->
  0 <= v <= 255.
Proof.
  intros digits v H.
  unfold lex_acsl_oct_escape in H.
  destruct digits as [| d1 [| d2 [| d3 [| d4 r]]]]; try discriminate;
    destruct (parse_oct_digits_go 0 _) as [val |] eqn:Ep; try discriminate;
    destruct (Z.leb val 255) eqn:Eb; try discriminate;
    inversion H; subst;
    apply Z.leb_le in Eb;
    pose proof (parse_oct_digits_go_nonneg _ 0 v ltac:(lia) Ep) as Hnn;
    lia.
Qed.

Theorem lex_acsl_oct_escape_no_crash : forall digits,
  lex_acsl_oct_escape digits <> Err ErrCrash.
Proof.
  intro digits. unfold lex_acsl_oct_escape.
  destruct digits as [| d1 [| d2 [| d3 [| d4 r]]]]; try discriminate;
    destruct (parse_oct_digits_go 0 _); try discriminate;
    destruct (Z.leb _ 255); discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* 2b. Arbitrary-bound ACSL hex/octal codes & wchar truncation (#59).  *)
(* ------------------------------------------------------------------ *)

Definition lex_acsl_hex_code (digits : bstring) (max_val : Z) : res Z :=
  match digits with
  | [] => Err ErrInvalidEscape
  | _ :: _ =>
    match parse_hex_digits_go 0 digits with
    | None => Err ErrInvalidEscape
    | Some v =>
      if Z.leb v max_val then Ok v else Err ErrHexOverflow
    end
  end.

Definition lex_acsl_oct_code (digits : bstring) (max_val : Z) : res Z :=
  match digits with
  | [_] | [_; _] | [_; _; _] =>
    match parse_oct_digits_go 0 digits with
    | None => Err ErrInvalidEscape
    | Some v =>
      if Z.leb v max_val then Ok v else Err ErrOctalOverflow
    end
  | _ => Err ErrInvalidEscape
  end.

Definition acsl_char_code_in_range (is_wide : bool) (v : Z) : bool :=
  if is_wide then (0 <=? v) && (v <=? 9223372036854775807)
  else (0 <=? v) && (v <=? 255).

Definition acsl_wchar_trunc_value (signed : bool) (bits : Z) (cs : list Z) : Z :=
  if Z.ltb 0 bits then
    let m := 2 ^ bits in
    let raw := acsl_char_list_value_go m 0 cs in
    let r := raw mod m in
    if signed then
      if r <=? (2 ^ (bits - 1) - 1) then r else r - m
    else r
  else 0.

Theorem lex_acsl_hex_code_bounds : forall digits max_val v,
  lex_acsl_hex_code digits max_val = Ok v ->
  0 <= v <= max_val.
Proof.
  intros digits max_val v H. unfold lex_acsl_hex_code in H.
  destruct digits as [| d tl]; [discriminate |].
  destruct (parse_hex_digits_go 0 (d :: tl)) as [val |] eqn:Ep; [| discriminate].
  destruct (Z.leb val max_val) eqn:Eb; [| discriminate].
  inversion H; subst. apply Z.leb_le in Eb.
  pose proof (parse_hex_digits_go_nonneg (d :: tl) 0 v ltac:(lia) Ep) as Hnn.
  lia.
Qed.

Theorem lex_acsl_hex_code_no_crash : forall digits max_val,
  lex_acsl_hex_code digits max_val <> Err ErrCrash.
Proof.
  intros digits max_val. unfold lex_acsl_hex_code.
  destruct digits; [discriminate |].
  destruct (parse_hex_digits_go 0 _); [| discriminate].
  destruct (Z.leb _ _); discriminate.
Qed.

Theorem lex_acsl_oct_code_bounds : forall digits max_val v,
  lex_acsl_oct_code digits max_val = Ok v ->
  0 <= v <= max_val.
Proof.
  intros digits max_val v H. unfold lex_acsl_oct_code in H.
  destruct digits as [| d1 [| d2 [| d3 [| d4 r]]]]; try discriminate;
    destruct (parse_oct_digits_go 0 _) as [val |] eqn:Ep; try discriminate;
    destruct (Z.leb val max_val) eqn:Eb; try discriminate;
    inversion H; subst; apply Z.leb_le in Eb;
    pose proof (parse_oct_digits_go_nonneg _ 0 v ltac:(lia) Ep) as Hnn; lia.
Qed.

Theorem lex_acsl_oct_code_no_crash : forall digits max_val,
  lex_acsl_oct_code digits max_val <> Err ErrCrash.
Proof.
  intros digits max_val. unfold lex_acsl_oct_code.
  destruct digits as [| d1 [| d2 [| d3 [| d4 r]]]]; try discriminate;
    destruct (parse_oct_digits_go 0 _); try discriminate;
    destruct (Z.leb _ _); discriminate.
Qed.

Theorem acsl_wchar_trunc_value_range : forall signed bits cs,
  0 < bits ->
  let v := acsl_wchar_trunc_value signed bits cs in
  (if signed then - 2 ^ (bits - 1) <= v <= 2 ^ (bits - 1) - 1
   else 0 <= v <= 2 ^ bits - 1).
Proof.
  intros signed bits cs Hbits v. subst v. unfold acsl_wchar_trunc_value.
  assert (Hlt : (0 <? bits) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt.
  assert (Hm : 2 ^ bits = 2 * 2 ^ (bits - 1)).
  { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
  assert (Hh : 0 < 2 ^ (bits - 1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound (acsl_char_list_value_go (2 ^ bits) 0 cs) (2 ^ bits) ltac:(lia)) as Hr.
  destruct signed; [| lia].
  destruct (Z.leb_spec ((acsl_char_list_value_go (2 ^ bits) 0 cs) mod (2 ^ bits)) (2 ^ (bits - 1) - 1));
    lia.
Qed.

Theorem acsl_wchar_trunc_value_ffffffff :
  acsl_wchar_trunc_value true 32 [4294967295] = -1.
Proof. reflexivity. Qed.

Definition lex_acsl_simple_escape_opt (c : Z) : option Z :=
  if Z.eqb c ch_a then Some ch_bel
  else if Z.eqb c ch_b then Some ch_bs
  else if Z.eqb c ch_f then Some ch_ff
  else if Z.eqb c ch_n then Some ch_nl
  else if Z.eqb c ch_r then Some ch_cr
  else if Z.eqb c ch_t then Some ch_tab
  else if Z.eqb c ch_v then Some ch_vt
  else if Z.eqb c ch_bslash then Some ch_bslash
  else if Z.eqb c ch_squote then Some ch_squote
  else if Z.eqb c ch_dquote then Some ch_dquote
  else if Z.eqb c ch_qmark then Some ch_qmark
  else if Z.eqb c ch_0 then Some 0
  else None.

Definition is_valid_simple_escape (c : Z) : bool :=
  match lex_acsl_simple_escape_opt c with
  | Some _ => true
  | None => false
  end.

Definition lex_acsl_simple_escape (c : Z) : res Z :=
  match lex_acsl_simple_escape_opt c with
  | Some v => Ok v
  | None => Err ErrInvalidEscape
  end.

Definition lex_acsl_simple_escape_upstream (c : Z) : res (list Z) :=
  match lex_acsl_simple_escape_opt c with
  | Some v => Ok [v]
  | None => Ok [ch_bslash; c]
  end.

Theorem lex_acsl_simple_escape_rejects_unknown : forall c,
  is_valid_simple_escape c = false ->
  lex_acsl_simple_escape c = Err ErrInvalidEscape.
Proof.
  intros c H.
  unfold is_valid_simple_escape, lex_acsl_simple_escape in *.
  destruct (lex_acsl_simple_escape_opt c); [discriminate | reflexivity].
Qed.

Theorem lex_acsl_simple_escape_upstream_falls_through : forall c,
  is_valid_simple_escape c = false ->
  lex_acsl_simple_escape_upstream c = Ok [ch_bslash; c].
Proof.
  intros c H.
  unfold is_valid_simple_escape, lex_acsl_simple_escape_upstream in *.
  destruct (lex_acsl_simple_escape_opt c); [discriminate | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* 3. ACSL UCN scalar validator (D8c #338).                            *)
(* ------------------------------------------------------------------ *)

Definition is_valid_unicode_scalar (cp : Z) : bool :=
  Z.leb 0 cp && Z.leb cp 1114111 &&
  negb (Z.leb 55296 cp && Z.leb cp 57343).

Definition lex_acsl_ucn (cp : Z) : res Z :=
  if is_valid_unicode_scalar cp then Ok cp else Err ErrInvalidUCN.

Definition lex_acsl_ucn_upstream (cp : Z) : res Z :=
  if is_valid_unicode_scalar cp then Ok cp else Err ErrCrash.

Theorem lex_acsl_ucn_valid_scalar : forall cp v,
  lex_acsl_ucn cp = Ok v ->
  v = cp /\ 0 <= v <= 1114111 /\ (v < 55296 \/ 57343 < v).
Proof.
  intros cp v H.
  unfold lex_acsl_ucn in H.
  destruct (is_valid_unicode_scalar cp) eqn:Ev; [| discriminate].
  inversion H; subst.
  unfold is_valid_unicode_scalar in Ev.
  apply andb_true_iff in Ev as [Hr Hns].
  apply andb_true_iff in Hr as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
  apply negb_true_iff in Hns.
  apply andb_false_iff in Hns as [Hs | Hs];
    apply Z.leb_gt in Hs; repeat split; lia.
Qed.

Theorem lex_acsl_ucn_no_crash : forall cp,
  lex_acsl_ucn cp <> Err ErrCrash.
Proof.
  intro cp. unfold lex_acsl_ucn.
  destruct (is_valid_unicode_scalar cp); discriminate.
Qed.

Theorem lex_acsl_oct_ucn_upstream_crashes :
  lex_acsl_oct_escape_upstream [ch_4; ch_0; ch_0] = Err ErrCrash /\
  lex_acsl_oct_escape [ch_4; ch_0; ch_0] = Err ErrOctalOverflow /\
  lex_acsl_ucn_upstream 55296 = Err ErrCrash /\
  lex_acsl_ucn 55296 = Err ErrInvalidUCN /\
  lex_acsl_ucn_upstream 1114112 = Err ErrCrash /\
  lex_acsl_ucn 1114112 = Err ErrInvalidUCN.
Proof.
  repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Single-codepoint UTF-8 scanner (D8d #338).                       *)
(* ------------------------------------------------------------------ *)

Definition is_utf8_cont (b : Z) : bool :=
  Z.leb 128 b && Z.leb b 191.

Definition lex_utf8_step (bs : bstring) : res (bstring * bstring) :=
  match bs with
  | [] => Err ErrUnexpectedEOF
  | b0 :: r0 =>
    if Z.leb 0 b0 && Z.leb b0 127 then
      Ok ([b0], r0)
    else if Z.leb 194 b0 && Z.leb b0 223 then
      match r0 with
      | b1 :: r1 =>
        if is_utf8_cont b1 then Ok ([b0; b1], r1)
        else Err ErrInvalidUCN
      | [] => Err ErrInvalidUCN
      end
    else if Z.leb 224 b0 && Z.leb b0 239 then
      match r0 with
      | b1 :: b2 :: r2 =>
        let ok_b1 :=
          if Z.eqb b0 224 then Z.leb 160 b1 && Z.leb b1 191
          else if Z.eqb b0 237 then Z.leb 128 b1 && Z.leb b1 159
          else is_utf8_cont b1 in
        if ok_b1 && is_utf8_cont b2 then Ok ([b0; b1; b2], r2)
        else Err ErrInvalidUCN
      | _ => Err ErrInvalidUCN
      end
    else if Z.leb 240 b0 && Z.leb b0 244 then
      match r0 with
      | b1 :: b2 :: b3 :: r3 =>
        let ok_b1 :=
          if Z.eqb b0 240 then Z.leb 144 b1 && Z.leb b1 191
          else if Z.eqb b0 244 then Z.leb 128 b1 && Z.leb b1 143
          else is_utf8_cont b1 in
        if ok_b1 && is_utf8_cont b2 && is_utf8_cont b3 then
          Ok ([b0; b1; b2; b3], r3)
        else Err ErrInvalidUCN
      | _ => Err ErrInvalidUCN
      end
    else
      Err ErrInvalidUCN
  end.

Fixpoint take_high_bytes (bs : bstring) : bstring * bstring :=
  match bs with
  | [] => ([], [])
  | b :: rest =>
    if Z.leb 128 b then
      let '(hi, rem) := take_high_bytes rest in
      (b :: hi, rem)
    else
      ([], b :: rest)
  end.

Definition lex_utf8_greedy_upstream (bs : bstring) : res (bstring * bstring) :=
  match bs with
  | [] => Err ErrUnexpectedEOF
  | b :: rest =>
    if Z.leb 128 b then
      Ok (take_high_bytes (b :: rest))
    else
      Ok ([b], rest)
  end.

Theorem lex_utf8_step_splits_consecutive_ops :
  lex_utf8_step [194; 172; 194; 172] = Ok ([194; 172], [194; 172]) /\
  lex_utf8_step [194; 172] = Ok ([194; 172], []) /\
  lex_utf8_greedy_upstream [194; 172; 194; 172] = Ok ([194; 172; 194; 172], []).
Proof.
  repeat split; reflexivity.
Qed.

Theorem lex_utf8_step_preserves_concat : forall bs tok rem,
  lex_utf8_step bs = Ok (tok, rem) ->
  tok ++ rem = bs /\ (1 <= List.length tok <= 4)%nat.
Proof.
  intros bs tok rem H.
  unfold lex_utf8_step in H.
  destruct bs as [| b0 r0]; [discriminate |].
  destruct (Z.leb 0 b0 && Z.leb b0 127).
  - inversion H; subst; split; [reflexivity | simpl; lia].
  - destruct (Z.leb 194 b0 && Z.leb b0 223).
    + destruct r0 as [| b1 r1]; [discriminate |].
      destruct (is_utf8_cont b1); [| discriminate].
      inversion H; subst; split; [reflexivity | simpl; lia].
    + destruct (Z.leb 224 b0 && Z.leb b0 239).
      * destruct r0 as [| b1 [| b2 r2]]; try discriminate.
        destruct ((if Z.eqb b0 224 then _ else if Z.eqb b0 237 then _ else _) && is_utf8_cont b2);
          [| discriminate].
        inversion H; subst; split; [reflexivity | simpl; lia].
      * destruct (Z.leb 240 b0 && Z.leb b0 244); [| discriminate].
        destruct r0 as [| b1 [| b2 [| b3 r3]]]; try discriminate.
        destruct ((if Z.eqb b0 240 then _ else if Z.eqb b0 244 then _ else _) && is_utf8_cont b2 && is_utf8_cont b3);
          [| discriminate].
        inversion H; subst; split; [reflexivity | simpl; lia].
Qed.

Theorem lex_utf8_step_no_crash : forall bs,
  lex_utf8_step bs <> Err ErrCrash.
Proof.
  intro bs. unfold lex_utf8_step.
  destruct bs as [| b0 r0]; [discriminate |].
  destruct (Z.leb 0 b0 && Z.leb b0 127); [discriminate |].
  destruct (Z.leb 194 b0 && Z.leb b0 223).
  - destruct r0 as [| b1 r1]; [discriminate |].
    destruct (is_utf8_cont b1); discriminate.
  - destruct (Z.leb 224 b0 && Z.leb b0 239).
    + destruct r0 as [| b1 [| b2 r2]]; try discriminate.
      destruct ((if Z.eqb b0 224 then _ else if Z.eqb b0 237 then _ else _) && is_utf8_cont b2);
        discriminate.
    + destruct (Z.leb 240 b0 && Z.leb b0 244); [| discriminate].
      destruct r0 as [| b1 [| b2 [| b3 r3]]]; try discriminate.
      destruct ((if Z.eqb b0 240 then _ else if Z.eqb b0 244 then _ else _) && is_utf8_cont b2 && is_utf8_cont b3);
        discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. Pure functional state_stack & context-safe ATokCheck/ATokAdmit   *)
(*    merging (D9 #339).                                               *)
(* ------------------------------------------------------------------ *)

Definition pop_lex_state (st : list acsl_lex_state) : list acsl_lex_state :=
  match st with
  | _ :: (h :: t) => h :: t
  | _ => [STNormal]
  end.

Theorem pop_lex_state_pops_one : forall x y rest,
  pop_lex_state (x :: y :: rest) = y :: rest /\
  pop_lex_state [x] = [STNormal] /\
  pop_lex_state [] = [STNormal].
Proof.
  intros x y rest. repeat split; reflexivity.
Qed.

Definition is_expr_continuation (t : acsl_tok) : bool :=
  match t with
  | ATokPlus | ATokMinus | ATokStar | ATokSlash | ATokPercent
  | ATokLt | ATokLe | ATokGt | ATokGe | ATokEqEq | ATokNe
  | ATokAmpAmp | ATokHatHat | ATokPipePipe | ATokImp | ATokIff
  | ATokQMark | ATokRParen | ATokSemi => true
  | _ => false
  end.

Definition can_merge_polarity_requires (at_header : bool) (rest : list acsl_tok)
  : bool :=
  if at_header then
    match rest with
    | [] => false
    | next :: _ => negb (is_expr_continuation next)
    end
  else
    false.

Definition step_state_verified
  (st : list acsl_lex_state) (t : acsl_tok)
  : list acsl_lex_state * acsl_tok * bool :=
  match t with
  | ATokQMark => (STTest :: st, ATokQMark, false)
  | ATokLParen => (STNormal :: st, ATokLParen, false)
  | ATokRParen => (pop_lex_state st, ATokRParen, false)
  | ATokColon =>
    match st with
    | STTest :: tl =>
      (match tl with [] => [STNormal] | _ => tl end, ATokColon2, false)
    | _ => (st, ATokColon, true)
    end
  | ATokSemi => (st, ATokSemi, true)
  | _ => (st, t, false)
  end.

Fixpoint lex_acsl_stream_go
  (st : list acsl_lex_state) (at_header : bool) (raw : list acsl_tok) {struct raw}
  : list acsl_lex_state * list acsl_tok :=
  match raw with
  | [] => (st, [])
  | t :: r1 =>
    match t, r1 with
    | ATokCheck, ATokRequires :: rest =>
      if can_merge_polarity_requires at_header rest then
        let '(st', out) := lex_acsl_stream_go st false rest in
        (st', ATokCheckRequires :: out)
      else
        let '(st', out) := lex_acsl_stream_go st false r1 in
        (st', ATokCheck :: out)
    | ATokAdmit, ATokRequires :: rest =>
      if can_merge_polarity_requires at_header rest then
        let '(st', out) := lex_acsl_stream_go st false rest in
        (st', ATokAdmitRequires :: out)
      else
        let '(st', out) := lex_acsl_stream_go st false r1 in
        (st', ATokAdmit :: out)
    | _, _ =>
      let '(st1, t1, hdr1) := step_state_verified st t in
      let '(st', out) := lex_acsl_stream_go st1 hdr1 r1 in
      (st', t1 :: out)
    end
  end.

Definition lex_acsl_stream_with_state (raw : list acsl_tok)
  : list acsl_lex_state * list acsl_tok :=
  lex_acsl_stream_go [STNormal] true raw.

Definition lex_acsl_stream (raw : list acsl_tok) : list acsl_tok :=
  snd (lex_acsl_stream_with_state raw).

(* Upstream model of logic_lexer.mll:15-24, 297-318, 425-432, 627-654:
   - Unconditionally merges ATokCheck/ATokAdmit + ATokRequires.
   - Lookahead after ATokCheck/ATokAdmit mutates state_stack BEFORE the
     peeked token is processed again by the main dispatch.
   - Threads st_in across annotations without resetting to [STNormal]. *)

Definition step_state_upstream
  (st : list acsl_lex_state) (t : acsl_tok)
  : list acsl_lex_state * acsl_tok :=
  match t with
  | ATokQMark => (STTest :: st, ATokQMark)
  | ATokLParen => (STNormal :: st, ATokLParen)
  | ATokRParen => (pop_lex_state st, ATokRParen)
  | ATokColon =>
    match st with
    | STTest :: tl =>
      (match tl with [] => [STNormal] | _ => tl end, ATokColon2)
    | _ => (st, ATokColon)
    end
  | _ => (st, t)
  end.

Fixpoint lex_acsl_stream_upstream
  (st_in : list acsl_lex_state) (raw : list acsl_tok) {struct raw}
  : list acsl_lex_state * list acsl_tok :=
  match raw with
  | [] => (st_in, [])
  | t :: r1 =>
    match t, r1 with
    | ATokCheck, ATokRequires :: rest =>
      let '(st', out) := lex_acsl_stream_upstream st_in rest in
      (st', ATokCheckRequires :: out)
    | ATokAdmit, ATokRequires :: rest =>
      let '(st', out) := lex_acsl_stream_upstream st_in rest in
      (st', ATokAdmitRequires :: out)
    | ATokCheck, t2 :: _ =>
      let st1 := fst (step_state_upstream st_in t2) in
      let '(st', out) := lex_acsl_stream_upstream st1 r1 in
      (st', ATokCheck :: out)
    | ATokAdmit, t2 :: _ =>
      let st1 := fst (step_state_upstream st_in t2) in
      let '(st', out) := lex_acsl_stream_upstream st1 r1 in
      (st', ATokAdmit :: out)
    | _, _ =>
      let '(st1, t1) := step_state_upstream st_in t in
      let '(st', out) := lex_acsl_stream_upstream st1 r1 in
      (st', t1 :: out)
    end
  end.

Theorem lex_acsl_stream_fresh_state_no_leak : forall bhv x,
  lex_acsl_stream [ATokIdent bhv; ATokColon; ATokAssert; ATokIdent x; ATokSemi] =
  [ATokIdent bhv; ATokColon; ATokAssert; ATokIdent x; ATokSemi] /\
  fst (lex_acsl_stream_with_state
         [ATokCheck; ATokQMark; ATokIdent 1; ATokColon; ATokIdent 2; ATokSemi]) =
  [STNormal].
Proof.
  intros bhv x. split; reflexivity.
Qed.

Theorem lex_acsl_stream_preserves_check_var_in_ternary : forall a b,
  lex_acsl_stream_with_state
    [ATokAssert; ATokCheck; ATokQMark; ATokIdent a; ATokColon; ATokIdent b; ATokSemi] =
  ([STNormal],
   [ATokAssert; ATokCheck; ATokQMark; ATokIdent a; ATokColon2; ATokIdent b; ATokSemi]) /\
  lex_acsl_stream_with_state
    [ATokCheck; ATokQMark; ATokIdent a; ATokColon; ATokIdent b; ATokSemi] =
  ([STNormal],
   [ATokCheck; ATokQMark; ATokIdent a; ATokColon2; ATokIdent b; ATokSemi]).
Proof.
  intros a b. split; reflexivity.
Qed.

Theorem lex_acsl_stream_preserves_requires_var_in_expr : forall x,
  lex_acsl_stream
    [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi] =
  [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi] /\
  lex_acsl_stream
    [ATokCheck; ATokRequires; ATokPlus; ATokIdent x; ATokGt; ATokInt 0; ATokSemi] =
  [ATokCheck; ATokRequires; ATokPlus; ATokIdent x; ATokGt; ATokInt 0; ATokSemi].
Proof.
  intros x. split; reflexivity.
Qed.

Theorem lex_acsl_stream_merges_clause_header : forall x,
  lex_acsl_stream
    [ATokCheck; ATokRequires; ATokIdent x; ATokGt; ATokInt 0; ATokSemi] =
  [ATokCheckRequires; ATokIdent x; ATokGt; ATokInt 0; ATokSemi] /\
  lex_acsl_stream
    [ATokAdmit; ATokRequires; ATokIdent x; ATokGt; ATokInt 0; ATokSemi] =
  [ATokAdmitRequires; ATokIdent x; ATokGt; ATokInt 0; ATokSemi].
Proof.
  intros x. split; reflexivity.
Qed.

Theorem lex_acsl_stream_upstream_eats_requires_var : forall x,
  snd (lex_acsl_stream_upstream [STNormal]
         [ATokCheck; ATokRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi]) =
  [ATokCheckRequires; ATokMinus; ATokIdent x; ATokLt; ATokInt 0; ATokSemi].
Proof.
  intro x. reflexivity.
Qed.

Theorem lex_acsl_stream_nested_parens_in_ternary : forall a b c,
  lex_acsl_stream_with_state
    [ATokIdent a; ATokQMark; ATokLParen; ATokIdent b; ATokRParen; ATokColon; ATokIdent c; ATokSemi] =
  ([STNormal],
   [ATokIdent a; ATokQMark; ATokLParen; ATokIdent b; ATokRParen; ATokColon2; ATokIdent c; ATokSemi]).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem lex_acsl_stream_upstream_leaks_ternary_state : forall a b bhv x,
  let st_leaked :=
    fst (lex_acsl_stream_upstream [STNormal]
           [ATokCheck; ATokQMark; ATokIdent a; ATokColon; ATokIdent b; ATokSemi]) in
  st_leaked = [STTest; STNormal] /\
  snd (lex_acsl_stream_upstream st_leaked
         [ATokIdent bhv; ATokColon; ATokAssert; ATokIdent x; ATokSemi]) =
  [ATokIdent bhv; ATokColon2; ATokAssert; ATokIdent x; ATokSemi].
Proof.
  intros a b bhv x. split; reflexivity.
Qed.
