(* LogicPreprocess.v -- Stage 45 (Parser_core).

   Formally verified ACSL preprocessor front end modeling
   src/kernel/internals/parsing/logic_preprocess.mll (defects D6 #336 and
   D7 #337):
   - Total finite-state -pp-annot scanner isolating C strings, C character
     literals, C comments, and Doxygen comments from ACSL annotations.
   - Non-interfering //@ one-line annotation preservation (D6 #336).
   - Collision-free self-delimiting ASCII/UTF-8 byte-stuffing codec with
     proven exact round-trip and zero crash paths (D7a #337).
   - Conditional #line directive stripping preserving annotations under -P
     (D7b #337).
   - Trailing-backslash escaping in annot_comment preventing line-splicing
     of annot_end (D7c #337).
   - Faithful _upstream models for negative-witness refutation. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Local ASCII constants and small byte helpers.                       *)
(* ------------------------------------------------------------------ *)

Definition ch_1 : Z := 49.
Definition ch_2 : Z := 50.
Definition ch_3 : Z := 51.
Definition ch_4 : Z := 52.
Definition ch_5 : Z := 53.
Definition ch_6 : Z := 54.
Definition ch_8 : Z := 56.
Definition ch_C : Z := 67.
Definition ch_T : Z := 84.
Definition ch_tilde : Z := 126.

Definition is_ascii_byte (b : Z) : bool :=
  Z.leb 0 b && Z.leb b 127.

Definition is_valid_byte (b : Z) : bool :=
  Z.leb 0 b && Z.leb b 255.

(* ------------------------------------------------------------------ *)
(* 1. Total finite-state -pp-annot scanner.                            *)
(* ------------------------------------------------------------------ *)

Inductive pp_state : Type :=
  | PPMain
  | PPCComment
  | PPCOneLine
  | PPCString
  | PPCChar
  | PPBlockAnnot
  | PPOneLineAnnot.

Definition is_doxygen_brace (b : Z) : bool :=
  Z.eqb b ch_lbrace || Z.eqb b ch_rbrace.

Fixpoint pp_scan_go (st : pp_state) (acc : bstring) (src : bstring) {struct src}
  : list (bool * bstring) :=
  match src with
  | [] =>
    match st with
    | PPOneLineAnnot => [(true, rev acc)]
    | _ => []
    end
  | c1 :: r1 =>
    match st with
    | PPMain =>
      if Z.eqb c1 ch_dquote then
        pp_scan_go PPCString [] r1
      else if Z.eqb c1 ch_squote then
        pp_scan_go PPCChar [] r1
      else if Z.eqb c1 ch_slash then
        match r1 with
        | c2 :: r2 =>
          if Z.eqb c2 ch_slash then
            match r2 with
            | c3 :: r3 =>
              if Z.eqb c3 ch_at then
                match r3 with
                | c4 :: r4 =>
                  if is_doxygen_brace c4 then
                    pp_scan_go PPCOneLine [] r4
                  else
                    pp_scan_go PPOneLineAnnot [] r3
                | [] => [(true, [])]
                end
              else
                pp_scan_go PPCOneLine [] r2
            | [] => []
            end
          else if Z.eqb c2 ch_star then
            match r2 with
            | c3 :: r3 =>
              if Z.eqb c3 ch_at then
                match r3 with
                | c4 :: r4 =>
                  if is_doxygen_brace c4 then
                    pp_scan_go PPCComment [] r4
                  else
                    pp_scan_go PPBlockAnnot [] r3
                | [] => []
                end
              else
                pp_scan_go PPCComment [] r2
            | [] => []
            end
          else
            pp_scan_go PPMain [] r1
        | [] => []
        end
      else
        pp_scan_go PPMain [] r1
    | PPCComment =>
      if Z.eqb c1 ch_star then
        match r1 with
        | c2 :: r2 =>
          if Z.eqb c2 ch_slash then
            pp_scan_go PPMain [] r2
          else
            pp_scan_go PPCComment [] r1
        | [] => []
        end
      else
        pp_scan_go PPCComment [] r1
    | PPCOneLine =>
      if Z.eqb c1 ch_nl then
        pp_scan_go PPMain [] r1
      else
        pp_scan_go PPCOneLine [] r1
    | PPCString =>
      if Z.eqb c1 ch_bslash then
        match r1 with
        | [] => []
        | _ :: r2 => pp_scan_go PPCString [] r2
        end
      else if Z.eqb c1 ch_dquote then
        pp_scan_go PPMain [] r1
      else
        pp_scan_go PPCString [] r1
    | PPCChar =>
      if Z.eqb c1 ch_bslash then
        match r1 with
        | [] => []
        | _ :: r2 => pp_scan_go PPCChar [] r2
        end
      else if Z.eqb c1 ch_squote then
        pp_scan_go PPMain [] r1
      else
        pp_scan_go PPCChar [] r1
    | PPBlockAnnot =>
      if Z.eqb c1 ch_star then
        match r1 with
        | c2 :: r2 =>
          if Z.eqb c2 ch_slash then
            (false, rev acc) :: pp_scan_go PPMain [] r2
          else
            pp_scan_go PPBlockAnnot (c1 :: acc) r1
        | [] => []
        end
      else
        pp_scan_go PPBlockAnnot (c1 :: acc) r1
    | PPOneLineAnnot =>
      if Z.eqb c1 ch_nl then
        (true, rev acc) :: pp_scan_go PPMain [] r1
      else
        pp_scan_go PPOneLineAnnot (c1 :: acc) r1
    end
  end.

Definition pp_scan_annotations (src : bstring) : list (bool * bstring) :=
  pp_scan_go PPMain [] src.

Lemma pp_scan_go_string_skip : forall body rest acc,
  ~ In ch_dquote body ->
  ~ In ch_bslash body ->
  pp_scan_go PPCString acc (body ++ ch_dquote :: rest) =
  pp_scan_go PPMain [] rest.
Proof.
  induction body as [| c tl IH]; intros rest acc Hq Hb; simpl.
  - reflexivity.
  - assert (Hc_b : Z.eqb c ch_bslash = false).
    { apply Z.eqb_neq. intro Heq. apply Hb. left. exact Heq. }
    assert (Hc_q : Z.eqb c ch_dquote = false).
    { apply Z.eqb_neq. intro Heq. apply Hq. left. exact Heq. }
    rewrite Hc_b, Hc_q.
    apply IH.
    + intro Hin. apply Hq. right. exact Hin.
    + intro Hin. apply Hb. right. exact Hin.
Qed.

Lemma pp_scan_go_char_skip : forall body rest acc,
  ~ In ch_squote body ->
  ~ In ch_bslash body ->
  pp_scan_go PPCChar acc (body ++ ch_squote :: rest) =
  pp_scan_go PPMain [] rest.
Proof.
  induction body as [| c tl IH]; intros rest acc Hq Hb; simpl.
  - reflexivity.
  - assert (Hc_b : Z.eqb c ch_bslash = false).
    { apply Z.eqb_neq. intro Heq. apply Hb. left. exact Heq. }
    assert (Hc_q : Z.eqb c ch_squote = false).
    { apply Z.eqb_neq. intro Heq. apply Hq. left. exact Heq. }
    rewrite Hc_b, Hc_q.
    apply IH.
    + intro Hin. apply Hq. right. exact Hin.
    + intro Hin. apply Hb. right. exact Hin.
Qed.

Lemma pp_scan_go_ccomment_skip : forall body rest acc,
  bstring_containsb [ch_star; ch_slash] body = false ->
  pp_scan_go PPCComment acc (body ++ ch_star :: ch_slash :: rest) =
  pp_scan_go PPMain [] rest.
Proof.
  induction body as [| c tl IH]; intros rest acc Hnc; simpl.
  - reflexivity.
  - simpl in Hnc.
    apply orb_false_iff in Hnc as [Hpre Hrec].
    destruct (Z.eqb c ch_star) eqn:Ec.
    + apply Z.eqb_eq in Ec. subst c.
      destruct tl as [| c2 tl2].
      * reflexivity.
      * destruct (Z.eqb c2 ch_slash) eqn:Ec2.
        -- apply Z.eqb_eq in Ec2. subst c2. discriminate.
        -- cbn [app]. rewrite Ec2. apply IH. exact Hrec.
    + apply IH. exact Hrec.
Qed.

Lemma pp_scan_go_oneline_comment_skip : forall body rest acc,
  ~ In ch_nl body ->
  pp_scan_go PPCOneLine acc (body ++ ch_nl :: rest) =
  pp_scan_go PPMain [] rest.
Proof.
  induction body as [| c tl IH]; intros rest acc Hnl; simpl.
  - reflexivity.
  - assert (Hc : Z.eqb c ch_nl = false).
    { apply Z.eqb_neq. intro Heq. apply Hnl. left. exact Heq. }
    rewrite Hc.
    apply IH. intro Hin. apply Hnl. right. exact Hin.
Qed.

Theorem pp_scan_ignores_annot_in_string : forall body,
  ~ In ch_dquote body ->
  ~ In ch_bslash body ->
  pp_scan_annotations ([ch_dquote] ++ body ++ [ch_dquote]) = [].
Proof.
  intros body Hq Hb.
  unfold pp_scan_annotations. simpl.
  rewrite (pp_scan_go_string_skip body [] [] Hq Hb).
  reflexivity.
Qed.

Theorem pp_scan_ignores_annot_in_char : forall body,
  ~ In ch_squote body ->
  ~ In ch_bslash body ->
  pp_scan_annotations ([ch_squote] ++ body ++ [ch_squote]) = [].
Proof.
  intros body Hq Hb.
  unfold pp_scan_annotations. simpl.
  rewrite (pp_scan_go_char_skip body [] [] Hq Hb).
  reflexivity.
Qed.

Lemma pp_scan_annotations_ccomment_step : forall c rest,
  c <> ch_at ->
  pp_scan_annotations (ch_slash :: ch_star :: c :: rest) =
  pp_scan_go PPCComment [] (c :: rest).
Proof.
  intros c rest Hc.
  unfold pp_scan_annotations.
  assert (Hcat : Z.eqb c ch_at = false) by (apply Z.eqb_neq; exact Hc).
  change (pp_scan_go PPMain [] (ch_slash :: ch_star :: c :: rest)) with
    (if Z.eqb c ch_at then
       match rest with
       | c4 :: r4 =>
         if is_doxygen_brace c4 then pp_scan_go PPCComment [] r4
         else pp_scan_go PPBlockAnnot [] rest
       | [] => []
       end
     else pp_scan_go PPCComment [] (c :: rest)).
  rewrite Hcat. reflexivity.
Qed.

Lemma pp_scan_annotations_oneline_comment_step : forall c rest,
  c <> ch_at ->
  pp_scan_annotations (ch_slash :: ch_slash :: c :: rest) =
  pp_scan_go PPCOneLine [] (c :: rest).
Proof.
  intros c rest Hc.
  unfold pp_scan_annotations.
  assert (Hcat : Z.eqb c ch_at = false) by (apply Z.eqb_neq; exact Hc).
  change (pp_scan_go PPMain [] (ch_slash :: ch_slash :: c :: rest)) with
    (if Z.eqb c ch_at then
       match rest with
       | c4 :: r4 =>
         if is_doxygen_brace c4 then pp_scan_go PPCOneLine [] r4
         else pp_scan_go PPOneLineAnnot [] rest
       | [] => [(true, [])]
       end
     else pp_scan_go PPCOneLine [] (c :: rest)).
  rewrite Hcat. reflexivity.
Qed.

Theorem pp_scan_ignores_annot_in_comment : forall c body,
  c <> ch_at ->
  bstring_containsb [ch_star; ch_slash] (c :: body) = false ->
  pp_scan_annotations ([ch_slash; ch_star; c] ++ body ++ [ch_star; ch_slash]) = [].
Proof.
  intros c body Hc Hnc.
  cbn [app].
  rewrite (pp_scan_annotations_ccomment_step c _ Hc).
  change (c :: body ++ [ch_star; ch_slash])
    with ((c :: body) ++ ch_star :: ch_slash :: []).
  rewrite (pp_scan_go_ccomment_skip (c :: body) [] [] Hnc).
  reflexivity.
Qed.

Theorem pp_scan_ignores_annot_in_oneline_comment : forall c body,
  c <> ch_at ->
  ~ In ch_nl (c :: body) ->
  pp_scan_annotations ([ch_slash; ch_slash; c] ++ body ++ [ch_nl]) = [].
Proof.
  intros c body Hc Hnl.
  cbn [app].
  rewrite (pp_scan_annotations_oneline_comment_step c _ Hc).
  change (c :: body ++ [ch_nl]) with ((c :: body) ++ ch_nl :: []).
  rewrite (pp_scan_go_oneline_comment_skip (c :: body) [] [] Hnl).
  reflexivity.
Qed.

Theorem pp_scan_ignores_doxygen : forall d body,
  (d = ch_lbrace \/ d = ch_rbrace) ->
  bstring_containsb [ch_star; ch_slash] body = false ->
  pp_scan_annotations ([ch_slash; ch_star; ch_at; d] ++ body ++ [ch_star; ch_slash]) = [].
Proof.
  intros d body Hd Hnc.
  unfold pp_scan_annotations. simpl.
  assert (Hdox : is_doxygen_brace d = true).
  { unfold is_doxygen_brace. destruct Hd as [H | H]; subst d; reflexivity. }
  rewrite Hdox.
  change (body ++ [ch_star; ch_slash]) with (body ++ ch_star :: ch_slash :: []).
  rewrite (pp_scan_go_ccomment_skip body [] [] Hnc).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. //@ one-line annotation reconstruction (D6 #336).                *)
(* ------------------------------------------------------------------ *)

Definition strip_newlines (s : bstring) : bstring :=
  filter (fun b => negb (Z.eqb b ch_nl) && negb (Z.eqb b ch_cr)) s.

Definition pp_emit_oneline (body : bstring) : bstring :=
  [ch_slash; ch_slash; ch_at] ++ strip_newlines body ++ [ch_nl].

Definition pp_emit_oneline_upstream (body : bstring) : bstring :=
  [ch_slash; ch_star; ch_at] ++ body ++ [ch_star; ch_slash].

Fixpoint strip_trailing_block_close (s : bstring) : bstring :=
  match s with
  | [] => []
  | [x] => [x]
  | [x; y] =>
    if Z.eqb x ch_star && Z.eqb y ch_slash then [] else [x; y]
  | x :: tl => x :: strip_trailing_block_close tl
  end.

Definition has_premature_close (s : bstring) : bool :=
  match s with
  | c1 :: c2 :: c3 :: rest =>
    if Z.eqb c1 ch_slash && Z.eqb c2 ch_star && Z.eqb c3 ch_at then
      bstring_containsb [ch_star; ch_slash] (strip_trailing_block_close rest)
    else
      false
  | _ => false
  end.

Lemma strip_trailing_block_close_app : forall body,
  strip_trailing_block_close (body ++ [ch_star; ch_slash]) = body.
Proof.
  induction body as [| x xs IH].
  - reflexivity.
  - destruct xs as [| y ys].
    + reflexivity.
    + cbn [app].
      destruct (ys ++ [ch_star; ch_slash]) as [| z zs] eqn:Ez.
      * apply app_eq_nil in Ez as [_ Hnil]. discriminate.
      * change (strip_trailing_block_close (x :: y :: z :: zs))
          with (x :: strip_trailing_block_close (y :: z :: zs)).
        rewrite <- Ez.
        change (y :: ys ++ [ch_star; ch_slash])
          with ((y :: ys) ++ [ch_star; ch_slash]).
        rewrite IH. reflexivity.
Qed.

Lemma strip_newlines_no_nl : forall body,
  ~ In ch_nl (strip_newlines body).
Proof.
  induction body as [| x xs IH]; simpl.
  - intro H. exact H.
  - destruct (negb (Z.eqb x ch_nl) && negb (Z.eqb x ch_cr)) eqn:E.
    + simpl. intros [Heq | Hin].
      * subst x. rewrite Z.eqb_refl in E. discriminate.
      * apply IH. exact Hin.
    + exact IH.
Qed.

Theorem pp_emit_oneline_never_injects_code : forall body,
  bstring_prefixb [ch_slash; ch_slash; ch_at] (pp_emit_oneline body) = true /\
  bstring_prefixb [ch_slash; ch_star; ch_at] (pp_emit_oneline body) = false /\
  has_premature_close (pp_emit_oneline body) = false /\
  ~ In ch_nl (strip_newlines body).
Proof.
  intro body.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  apply strip_newlines_no_nl.
Qed.

Theorem pp_emit_oneline_upstream_premature_close : forall body,
  has_premature_close (pp_emit_oneline_upstream body) =
  bstring_containsb [ch_star; ch_slash] body.
Proof.
  intro body.
  unfold has_premature_close, pp_emit_oneline_upstream. simpl.
  rewrite strip_trailing_block_close_app.
  reflexivity.
Qed.

Lemma pp_scan_go_oneline_annot_collect : forall body rest acc,
  ~ In ch_nl body ->
  pp_scan_go PPOneLineAnnot acc (body ++ ch_nl :: rest) =
  (true, rev acc ++ body) :: pp_scan_go PPMain [] rest.
Proof.
  induction body as [| c tl IH]; intros rest acc Hnl; simpl.
  - rewrite app_nil_r. reflexivity.
  - assert (Hc : Z.eqb c ch_nl = false).
    { apply Z.eqb_neq. intro Heq. apply Hnl. left. exact Heq. }
    rewrite Hc.
    rewrite IH.
    + simpl. rewrite <- app_assoc. reflexivity.
    + intro Hin. apply Hnl. right. exact Hin.
Qed.

Lemma pp_scan_annotations_oneline_annot_step : forall c rest,
  is_doxygen_brace c = false ->
  pp_scan_annotations (ch_slash :: ch_slash :: ch_at :: c :: rest) =
  pp_scan_go PPOneLineAnnot [] (c :: rest).
Proof.
  intros c rest Hdox.
  unfold pp_scan_annotations.
  change (pp_scan_go PPMain [] (ch_slash :: ch_slash :: ch_at :: c :: rest)) with
    (if is_doxygen_brace c then pp_scan_go PPCOneLine [] rest
     else pp_scan_go PPOneLineAnnot [] (c :: rest)).
  rewrite Hdox. reflexivity.
Qed.

Theorem pp_emit_oneline_scan_roundtrip : forall c body,
  is_doxygen_brace c = false ->
  ~ In ch_nl (c :: body) ->
  ~ In ch_cr (c :: body) ->
  pp_scan_annotations (pp_emit_oneline (c :: body)) = [(true, c :: body)].
Proof.
  intros c body Hdox Hnl Hcr.
  assert (Hstrip : strip_newlines (c :: body) = c :: body).
  { induction (c :: body) as [| x xs IH]; simpl in *.
    - reflexivity.
    - assert (Hx1 : Z.eqb x ch_nl = false).
      { apply Z.eqb_neq. intro Heq. apply Hnl. left. exact Heq. }
      assert (Hx2 : Z.eqb x ch_cr = false).
      { apply Z.eqb_neq. intro Heq. apply Hcr. left. exact Heq. }
      rewrite Hx1, Hx2. simpl. f_equal.
      apply IH.
      + intro H. apply Hnl. right. exact H.
      + intro H. apply Hcr. right. exact H. }
  unfold pp_emit_oneline.
  rewrite Hstrip. cbn [app].
  rewrite (pp_scan_annotations_oneline_annot_step c _ Hdox).
  change (c :: body ++ [ch_nl]) with ((c :: body) ++ ch_nl :: []).
  rewrite (pp_scan_go_oneline_annot_collect (c :: body) [] [] Hnl).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Collision-free delimited UTF-8/sentinel codec (D7a #337).        *)
(* ------------------------------------------------------------------ *)

Definition hex_digit_char (n : Z) : Z :=
  if Z.ltb n 10 then ch_0 + n else ch_A + (n - 10).

Lemma hex_digit_val_of_char : forall n,
  0 <= n < 16 ->
  hex_digit_val (hex_digit_char n) = Some n.
Proof.
  intros n Hn.
  assert (Hcases :
    n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/
    n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15)
    by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> |
    [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]]];
    reflexivity.
Qed.

Lemma hex_digit_char_ascii : forall n,
  0 <= n < 16 ->
  0 <= hex_digit_char n < 128 /\ hex_digit_char n <> ch_tilde.
Proof.
  intros n Hn. unfold hex_digit_char, ch_0, ch_A, ch_tilde.
  destruct (Z.ltb n 10) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

(* Verified codec:
   - Escape introducer is '~' (126): '~' -> "~~".
   - Any high byte b >= 128 -> ['~'; hex_hi; hex_lo] (2 fixed hex digits).
   - Any other ASCII byte b (0 <= b < 128, b <> 126) -> [b]. *)

Definition pp_encode_byte (b : Z) : bstring :=
  if Z.eqb b ch_tilde then
    [ch_tilde; ch_tilde]
  else if Z.leb 128 b then
    [ch_tilde; hex_digit_char (b / 16); hex_digit_char (b mod 16)]
  else
    [b].

Fixpoint pp_encode_utf8 (s : bstring) : bstring :=
  match s with
  | [] => []
  | b :: rest => pp_encode_byte b ++ pp_encode_utf8 rest
  end.

Fixpoint pp_decode_utf8 (s : bstring) : res bstring :=
  match s with
  | [] => Ok []
  | b :: rest =>
    if Z.eqb b ch_tilde then
      match rest with
      | [] => Err ErrInvalidEscape
      | c1 :: r1 =>
        if Z.eqb c1 ch_tilde then
          match pp_decode_utf8 r1 with
          | Ok out => Ok (ch_tilde :: out)
          | Err e => Err e
          end
        else
          match r1 with
          | [] => Err ErrInvalidEscape
          | c2 :: r2 =>
            match hex_digit_val c1, hex_digit_val c2 with
            | Some h1, Some h2 =>
              match pp_decode_utf8 r2 with
              | Ok out => Ok ((h1 * 16 + h2) :: out)
              | Err e => Err e
              end
            | _, _ => Err ErrInvalidEscape
            end
          end
      end
    else
      match pp_decode_utf8 rest with
      | Ok out => Ok (b :: out)
      | Err e => Err e
      end
  end.

Theorem pp_encode_utf8_ascii : forall s,
  Forall (fun b => 0 <= b < 256) s ->
  Forall (fun b => 0 <= b < 128) (pp_encode_utf8 s).
Proof.
  induction s as [| b tl IH]; intro H; simpl.
  - constructor.
  - inversion H as [| ? ? Hb Htl]; subst.
    unfold pp_encode_byte.
    destruct (Z.eqb b ch_tilde) eqn:Et.
    + repeat constructor; try (unfold ch_tilde; lia); apply IH; exact Htl.
    + destruct (Z.leb 128 b) eqn:Ehi.
      * apply Z.leb_le in Ehi.
        assert (Hq : 0 <= b / 16 < 16) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
        assert (Hr : 0 <= b mod 16 < 16) by (apply Z.mod_pos_bound; lia).
        destruct (hex_digit_char_ascii (b / 16) Hq) as [Ha1 _].
        destruct (hex_digit_char_ascii (b mod 16) Hr) as [Ha2 _].
        repeat constructor; try (unfold ch_tilde; lia); try lia.
        apply IH. exact Htl.
      * apply Z.leb_gt in Ehi.
        constructor; [lia | apply IH; exact Htl].
Qed.

Theorem pp_utf8_roundtrip : forall s,
  Forall (fun b => 0 <= b < 256) s ->
  pp_decode_utf8 (pp_encode_utf8 s) = Ok s.
Proof.
  induction s as [| b tl IH]; intro H.
  - reflexivity.
  - inversion H as [| ? ? Hb Htl]; subst.
    simpl. unfold pp_encode_byte.
    destruct (Z.eqb b ch_tilde) eqn:Et.
    + apply Z.eqb_eq in Et. subst b.
      simpl.
      rewrite (IH Htl). reflexivity.
    + destruct (Z.leb 128 b) eqn:Ehi.
      * apply Z.leb_le in Ehi.
        assert (Hq : 0 <= b / 16 < 16) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
        assert (Hr : 0 <= b mod 16 < 16) by (apply Z.mod_pos_bound; lia).
        destruct (hex_digit_char_ascii (b / 16) Hq) as [_ Hneq].
        simpl.
        assert (Hnt : Z.eqb (hex_digit_char (b / 16)) ch_tilde = false)
          by (apply Z.eqb_neq; exact Hneq).
        rewrite Hnt.
        rewrite (hex_digit_val_of_char (b / 16) Hq).
        rewrite (hex_digit_val_of_char (b mod 16) Hr).
        rewrite (IH Htl).
        f_equal. f_equal.
        pose proof (Z.div_mod b 16 ltac:(lia)) as Hdm. lia.
      * simpl. rewrite Et.
        rewrite (IH Htl). reflexivity.
Qed.

Theorem pp_decode_utf8_no_crash : forall s,
  pp_decode_utf8 s <> Err ErrCrash.
Proof.
  intro s.
  cut (forall n, (List.length s <= n)%nat -> pp_decode_utf8 s <> Err ErrCrash).
  { intro H. apply (H (List.length s)). lia. }
  intro n. revert s.
  induction n as [| n IH]; intros s Hlen.
  - destruct s; simpl in *; [discriminate | lia].
  - destruct s as [| b rest]; simpl in *; [discriminate |].
    destruct (Z.eqb b ch_tilde).
    + destruct rest as [| c1 r1]; [discriminate |].
      destruct (Z.eqb c1 ch_tilde).
      * destruct (pp_decode_utf8 r1) eqn:E; [discriminate |].
        intro Heq. inversion Heq; subst.
        apply (IH r1); [simpl in Hlen; lia | exact E].
      * destruct r1 as [| c2 r2]; [discriminate |].
        destruct (hex_digit_val c1); [| discriminate].
        destruct (hex_digit_val c2); [| discriminate].
        destruct (pp_decode_utf8 r2) eqn:E; [discriminate |].
        intro Heq. inversion Heq; subst.
        apply (IH r2); [simpl in Hlen; lia | exact E].
    + destruct (pp_decode_utf8 rest) eqn:E; [discriminate |].
      intro Heq. inversion Heq; subst.
      apply (IH rest); [simpl in Hlen; lia | exact E].
Qed.

(* Upstream model of logic_preprocess.mll:47-72 (__FC_UTF8_<dec>). *)

Definition fc_utf8_prefix : bstring :=
  [ch_under; ch_under; ch_F; ch_C; ch_under; ch_U; ch_T; ch_F; ch_8; ch_under].

Definition dec_digits_of_byte (b : Z) : bstring :=
  if Z.ltb b 10 then
    [ch_0 + b]
  else if Z.ltb b 100 then
    [ch_0 + (b / 10); ch_0 + (b mod 10)]
  else
    [ch_0 + (b / 100); ch_0 + ((b / 10) mod 10); ch_0 + (b mod 10)].

Fixpoint pp_encode_utf8_upstream (s : bstring) : bstring :=
  match s with
  | [] => []
  | b :: rest =>
    if Z.leb 128 b then
      fc_utf8_prefix ++ dec_digits_of_byte b ++ pp_encode_utf8_upstream rest
    else
      b :: pp_encode_utf8_upstream rest
  end.

Fixpoint take_dec_digits (s : bstring) : bstring * bstring :=
  match s with
  | b :: rest =>
    if is_dec_digit b then
      let '(ds, rem) := take_dec_digits rest in
      (b :: ds, rem)
    else
      ([], b :: rest)
  | [] => ([], [])
  end.

Fixpoint parse_dec_digits_go (acc : Z) (ds : bstring) : Z :=
  match ds with
  | [] => acc
  | d :: tl => parse_dec_digits_go (acc * 10 + (d - ch_0)) tl
  end.

Fixpoint drop_bytes (n : nat) (s : bstring) : bstring :=
  match n, s with
  | O, _ => s
  | S n', _ :: tl => drop_bytes n' tl
  | S _, [] => []
  end.

Fixpoint pp_decode_utf8_upstream_fuel (fuel : nat) (s : bstring) : res bstring :=
  match fuel with
  | O =>
    match s with
    | [] => Ok []
    | _ => Err ErrCrash
    end
  | S fuel' =>
    match s with
    | [] => Ok []
    | b :: rest =>
      if bstring_prefixb fc_utf8_prefix s then
        let after_pre := drop_bytes (List.length fc_utf8_prefix) s in
        let '(ds, rem) := take_dec_digits after_pre in
        match ds with
        | [] =>
          match pp_decode_utf8_upstream_fuel fuel' rest with
          | Ok out => Ok (b :: out)
          | Err e => Err e
          end
        | _ :: _ =>
          let v := parse_dec_digits_go 0 ds in
          if Z.leb 0 v && Z.ltb v 256 then
            match pp_decode_utf8_upstream_fuel fuel' rem with
            | Ok out => Ok (v :: out)
            | Err e => Err e
            end
          else
            Err ErrCrash
        end
      else
        match pp_decode_utf8_upstream_fuel fuel' rest with
        | Ok out => Ok (b :: out)
        | Err e => Err e
        end
    end
  end.

Definition pp_decode_utf8_upstream (s : bstring) : res bstring :=
  pp_decode_utf8_upstream_fuel (List.length s) s.

Theorem pp_utf8_upstream_defects :
  pp_decode_utf8_upstream (pp_encode_utf8_upstream [146; ch_1]) = Err ErrCrash /\
  pp_decode_utf8 (pp_encode_utf8 [146; ch_1]) = Ok [146; ch_1] /\
  pp_decode_utf8_upstream (pp_encode_utf8_upstream (fc_utf8_prefix ++ [ch_6; ch_5])) = Ok [ch_A] /\
  pp_decode_utf8 (pp_encode_utf8 (fc_utf8_prefix ++ [ch_6; ch_5])) =
    Ok (fc_utf8_prefix ++ [ch_6; ch_5]) /\
  pp_decode_utf8_upstream (pp_encode_utf8_upstream [226; 137; 164; ch_0]) = Err ErrCrash /\
  pp_decode_utf8 (pp_encode_utf8 [226; 137; 164; ch_0]) = Ok [226; 137; 164; ch_0].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Conditional #line directive stripping (D7b #337).                *)
(* ------------------------------------------------------------------ *)

Definition pp_strip_line_directive (lines : list bstring) : list bstring :=
  match lines with
  | [] => []
  | l :: rest =>
    if bstring_prefixb [ch_hash] l then rest else l :: rest
  end.

Definition pp_strip_line_directive_upstream (lines : list bstring) : list bstring :=
  match lines with
  | [] => []
  | _ :: rest => rest
  end.

Theorem pp_strip_line_directive_preserves_non_hash : forall l rest,
  bstring_prefixb [ch_hash] l = false ->
  pp_strip_line_directive (l :: rest) = l :: rest.
Proof.
  intros l rest H. unfold pp_strip_line_directive. rewrite H. reflexivity.
Qed.

Theorem pp_strip_line_directive_drops_hash : forall l rest,
  bstring_prefixb [ch_hash] l = true ->
  pp_strip_line_directive (l :: rest) = rest.
Proof.
  intros l rest H. unfold pp_strip_line_directive. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. Trailing-backslash escaping in annot_comment (D7c #337).         *)
(* ------------------------------------------------------------------ *)

Fixpoint last_byte (s : bstring) : option Z :=
  match s with
  | [] => None
  | [x] => Some x
  | _ :: tl => last_byte tl
  end.

Definition ends_with_bslash (s : bstring) : bool :=
  match last_byte s with
  | Some b => Z.eqb b ch_bslash
  | None => false
  end.

Fixpoint ends_with_pair (a b : Z) (s : bstring) : bool :=
  match s with
  | [] => false
  | [_] => false
  | [x; y] => Z.eqb x a && Z.eqb y b
  | _ :: tl => ends_with_pair a b tl
  end.

Definition ends_with_line_splice (s : bstring) : bool :=
  ends_with_pair ch_bslash ch_nl s.

Definition pp_close_annot_comment (comment : bstring) : bstring :=
  if ends_with_bslash comment then
    comment ++ [ch_space; ch_nl]
  else
    comment ++ [ch_nl].

Definition pp_close_annot_comment_upstream (comment : bstring) : bstring :=
  comment ++ [ch_nl].

Lemma ends_with_pair_app2 : forall a b s x y,
  ends_with_pair a b (s ++ [x; y]) = (Z.eqb x a && Z.eqb y b).
Proof.
  intros a b s x y.
  induction s as [| c tl IH].
  - reflexivity.
  - destruct tl as [| c2 tl2].
    + reflexivity.
    + cbn [app].
      destruct (tl2 ++ [x; y]) as [| z zs] eqn:Ez.
      * apply app_eq_nil in Ez as [_ Hnil]. discriminate.
      * change (ends_with_pair a b (c :: c2 :: z :: zs))
          with (ends_with_pair a b (c2 :: z :: zs)).
        rewrite <- Ez.
        change (c2 :: tl2 ++ [x; y]) with ((c2 :: tl2) ++ [x; y]).
        exact IH.
Qed.

Lemma ends_with_pair_app1 : forall a b s y,
  ends_with_pair a b (s ++ [y]) =
  match last_byte s with
  | Some x => Z.eqb x a && Z.eqb y b
  | None => false
  end.
Proof.
  intros a b s y.
  induction s as [| c tl IH].
  - reflexivity.
  - destruct tl as [| c2 tl2].
    + reflexivity.
    + cbn [app last_byte].
      destruct (tl2 ++ [y]) as [| z zs] eqn:Ez.
      * apply app_eq_nil in Ez as [_ Hnil]. discriminate.
      * change (ends_with_pair a b (c :: c2 :: z :: zs))
          with (ends_with_pair a b (c2 :: z :: zs)).
        rewrite <- Ez.
        change (c2 :: tl2 ++ [y]) with ((c2 :: tl2) ++ [y]).
        exact IH.
Qed.

Theorem pp_close_annot_comment_no_splice : forall comment,
  ends_with_line_splice (pp_close_annot_comment comment) = false.
Proof.
  intro comment.
  unfold ends_with_line_splice, pp_close_annot_comment.
  destruct (ends_with_bslash comment) eqn:Eb.
  - rewrite ends_with_pair_app2. reflexivity.
  - rewrite ends_with_pair_app1.
    unfold ends_with_bslash in Eb.
    destruct (last_byte comment) as [x |].
    + rewrite Eb. reflexivity.
    + reflexivity.
Qed.

Theorem pp_close_annot_comment_upstream_splices : forall comment,
  ends_with_bslash comment = true ->
  ends_with_line_splice (pp_close_annot_comment_upstream comment) = true.
Proof.
  intros comment Eb.
  unfold ends_with_line_splice, pp_close_annot_comment_upstream.
  rewrite ends_with_pair_app1.
  unfold ends_with_bslash in Eb.
  destruct (last_byte comment) as [x |]; [| discriminate].
  rewrite Eb, Z.eqb_refl. reflexivity.
Qed.
