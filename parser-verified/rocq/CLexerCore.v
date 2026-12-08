(* CLexerCore.v -- Stage 45 (Parser_core).

   Verified C99 lexer core covering integer literals, comment/annotation
   boundaries (D1a #331), #line filename scanning (D1b #331), ghost-else
   and one-line ghost boundaries (D1c/D1d #331), UTF-8 wide literal
   decoding (D2a #332), and C99 hex escape decoding (D2b/c #332), paired
   with faithful upstream models for differential auditing and negative
   witnesses. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Additional ASCII byte constants.                                    *)
(* ------------------------------------------------------------------ *)

Definition ch_1 : Z := 49.
Definition ch_B : Z := 66.
Definition ch_L : Z := 76.
Definition ch_b : Z := 98.
Definition ch_e : Z := 101.
Definition ch_l : Z := 108.
Definition ch_s : Z := 115.

Definition c_int_max_u64 : Z := 18446744073709551615.
Definition u64_modulus : Z := 18446744073709551616.

(* ------------------------------------------------------------------ *)
(* 1. C99 integer literal lexer.                                       *)
(* ------------------------------------------------------------------ *)

Definition is_bin_digit (b : Z) : bool :=
  Z.eqb b ch_0 || Z.eqb b ch_1.

Definition is_u_char (b : Z) : bool :=
  Z.eqb b ch_u || Z.eqb b ch_U.

Definition is_l_char (b : Z) : bool :=
  Z.eqb b ch_l || Z.eqb b ch_L.

Definition digit_val_base (base : c_int_base) (b : Z) : option Z :=
  match base with
  | BaseBin =>
    if Z.eqb b ch_0 then Some 0
    else if Z.eqb b ch_1 then Some 1
    else None
  | BaseOct =>
    if is_oct_digit b then Some (b - ch_0) else None
  | BaseDec =>
    if is_dec_digit b then Some (b - ch_0) else None
  | BaseHex =>
    hex_digit_val b
  end.

Definition base_radix (base : c_int_base) : Z :=
  match base with
  | BaseBin => 2
  | BaseOct => 8
  | BaseDec => 10
  | BaseHex => 16
  end.

Lemma digit_val_base_bound : forall base b v,
  digit_val_base base b = Some v -> 0 <= v < base_radix base.
Proof.
  intros base b v H. destruct base; simpl in *.
  - unfold is_dec_digit in H.
    destruct (Z.leb ch_0 b && Z.leb b ch_9) eqn:E; [| discriminate].
    apply andb_true_iff in E as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    inversion H; unfold ch_0, ch_9 in *; lia.
  - unfold is_oct_digit in H.
    destruct (Z.leb ch_0 b && Z.leb b ch_7) eqn:E; [| discriminate].
    apply andb_true_iff in E as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    inversion H; unfold ch_0, ch_7 in *; lia.
  - apply hex_digit_val_bound in H. exact H.
  - destruct (Z.eqb b ch_0) eqn:E0.
    + inversion H; lia.
    + destruct (Z.eqb b ch_1) eqn:E1; inversion H; lia.
Qed.

Fixpoint split_digits (base : c_int_base) (s : bstring) : list Z * bstring :=
  match s with
  | [] => ([], [])
  | b :: tl =>
    match digit_val_base base b with
    | Some d =>
      let '(ds, rest) := split_digits base tl in
      (d :: ds, rest)
    | None => ([], b :: tl)
    end
  end.

Fixpoint eval_digits_acc (radix : Z) (acc : Z) (ds : list Z) : Z :=
  match ds with
  | [] => acc
  | d :: tl => eval_digits_acc radix (acc * radix + d) tl
  end.

Definition eval_digits (radix : Z) (ds : list Z) : Z :=
  eval_digits_acc radix 0 ds.

Lemma eval_digits_acc_nonneg : forall radix ds acc,
  0 <= radix ->
  0 <= acc ->
  Forall (fun d => 0 <= d) ds ->
  0 <= eval_digits_acc radix acc ds.
Proof.
  intros radix ds. induction ds as [| d tl IH]; intros acc Hr Hacc Hds; simpl.
  - exact Hacc.
  - inversion Hds; subst.
    apply IH; [exact Hr | nia | exact H2].
Qed.

Lemma split_digits_all_valid : forall base s ds rest,
  split_digits base s = (ds, rest) ->
  Forall (fun d => 0 <= d < base_radix base) ds.
Proof.
  intros base s. induction s as [| b tl IH]; intros ds rest H; simpl in H.
  - inversion H; constructor.
  - destruct (digit_val_base base b) as [d |] eqn:Ed.
    + destruct (split_digits base tl) as [ds' rest'] eqn:Etl.
      inversion H; subst. constructor.
      * eapply digit_val_base_bound. exact Ed.
      * eapply IH. reflexivity.
    + inversion H; constructor.
Qed.

Definition parse_int_suffix (s : bstring) : option c_int_suffix :=
  match s with
  | [] => Some SufNone
  | [c1] =>
    if is_u_char c1 then Some SufU
    else if is_l_char c1 then Some SufL
    else None
  | [c1; c2] =>
    if is_l_char c1 && Z.eqb c1 c2 then Some SufLL
    else if (is_u_char c1 && is_l_char c2) || (is_l_char c1 && is_u_char c2) then
      Some SufUL
    else None
  | [c1; c2; c3] =>
    if (is_u_char c1 && is_l_char c2 && Z.eqb c2 c3)
       || (is_l_char c1 && Z.eqb c1 c2 && is_u_char c3) then
      Some SufULL
    else None
  | _ => None
  end.

Lemma suffix_first_byte_not_digit : forall base c tl suf,
  parse_int_suffix (c :: tl) = Some suf ->
  digit_val_base base c = None.
Proof.
  intros base c tl suf Hsuf.
  assert (Hul : is_u_char c = true \/ is_l_char c = true).
  { destruct tl as [| c2 [| c3 [| c4 tl']]]; simpl in Hsuf; try discriminate.
    - destruct (is_u_char c) eqn:Eu; [left; reflexivity |].
      destruct (is_l_char c) eqn:El; [right; reflexivity | discriminate].
    - destruct (is_l_char c && Z.eqb c c2) eqn:E1.
      + apply andb_true_iff in E1 as [El _]. right. exact El.
      + destruct ((is_u_char c && is_l_char c2) || (is_l_char c && is_u_char c2)) eqn:E2;
          [| discriminate].
        apply orb_true_iff in E2 as [Ha | Hb].
        * apply andb_true_iff in Ha as [Eu _]. left. exact Eu.
        * apply andb_true_iff in Hb as [El _]. right. exact El.
    - destruct ((is_u_char c && is_l_char c2 && Z.eqb c2 c3)
                || (is_l_char c && Z.eqb c c2 && is_u_char c3)) eqn:E3;
        [| discriminate].
      apply orb_true_iff in E3 as [Ha | Hb].
      + apply andb_true_iff in Ha as [Ha1 _].
        apply andb_true_iff in Ha1 as [Eu _]. left. exact Eu.
      + apply andb_true_iff in Hb as [Hb1 _].
        apply andb_true_iff in Hb1 as [El _]. right. exact El. }
  assert (Hc : c = ch_u \/ c = ch_U \/ c = ch_l \/ c = ch_L).
  { destruct Hul as [Hu | Hl]; unfold is_u_char, is_l_char in *.
    - apply orb_true_iff in Hu as [H1 | H2]; apply Z.eqb_eq in H1 || apply Z.eqb_eq in H2;
        auto.
    - apply orb_true_iff in Hl as [H1 | H2]; apply Z.eqb_eq in H1 || apply Z.eqb_eq in H2;
        auto. }
  destruct Hc as [-> | [-> | [-> | ->]]]; destruct base; reflexivity.
Qed.

Fixpoint map_digits_opt (base : c_int_base) (s : bstring) : option (list Z) :=
  match s with
  | [] => Some []
  | b :: tl =>
    match digit_val_base base b, map_digits_opt base tl with
    | Some d, Some ds => Some (d :: ds)
    | _, _ => None
    end
  end.

Lemma split_digits_app_suffix : forall base db ds suf_bs suf,
  map_digits_opt base db = Some ds ->
  parse_int_suffix suf_bs = Some suf ->
  split_digits base (db ++ suf_bs) = (ds, suf_bs).
Proof.
  intros base db. induction db as [| b tl IH]; intros ds suf_bs suf Hmap Hsuf; simpl in *.
  - inversion Hmap; subst. destruct suf_bs as [| c ctl].
    + reflexivity.
    + simpl. rewrite (suffix_first_byte_not_digit base c ctl suf Hsuf). reflexivity.
  - destruct (digit_val_base base b) as [d |] eqn:Ed; [| discriminate].
    destruct (map_digits_opt base tl) as [ds' |] eqn:Etl; [| discriminate].
    inversion Hmap; subst.
    erewrite IH; [reflexivity | reflexivity | exact Hsuf].
Qed.

Definition finish_c_int (base : c_int_base) (ds : list Z) (suf_bs : bstring)
  : res c_int_lit :=
  match parse_int_suffix suf_bs with
  | None => Err ErrSyntax
  | Some suf =>
    let v := eval_digits (base_radix base) ds in
    if Z.leb v c_int_max_u64 then
      Ok (mkCIntLit base v suf)
    else
      Err ErrHexOverflow
  end.

Definition lex_c_int (s : bstring) : res c_int_lit :=
  match s with
  | [] => Err ErrSyntax
  | b0 :: rest =>
    if Z.eqb b0 ch_0 then
      match rest with
      | b1 :: rest2 =>
        if Z.eqb b1 ch_x || Z.eqb b1 ch_X then
          let '(ds, suf_bs) := split_digits BaseHex rest2 in
          match ds with
          | [] => Err ErrSyntax
          | _ :: _ => finish_c_int BaseHex ds suf_bs
          end
        else if Z.eqb b1 ch_b || Z.eqb b1 ch_B then
          let '(ds, suf_bs) := split_digits BaseBin rest2 in
          match ds with
          | [] => Err ErrSyntax
          | _ :: _ => finish_c_int BaseBin ds suf_bs
          end
        else
          let '(ds, suf_bs) := split_digits BaseOct rest in
          finish_c_int BaseOct ds suf_bs
      | [] =>
        Ok (mkCIntLit BaseOct 0 SufNone)
      end
    else if is_dec_digit b0 then
      let '(ds, suf_bs) := split_digits BaseDec (b0 :: rest) in
      match ds with
      | [] => Err ErrSyntax
      | _ :: _ => finish_c_int BaseDec ds suf_bs
      end
    else
      Err ErrSyntax
  end.

Lemma finish_c_int_nonneg : forall base ds suf_bs lit,
  Forall (fun d => 0 <= d) ds ->
  finish_c_int base ds suf_bs = Ok lit ->
  0 <= cil_val lit.
Proof.
  intros base ds suf_bs lit Hds H.
  unfold finish_c_int in H.
  destruct (parse_int_suffix suf_bs) as [suf |]; [| discriminate].
  destruct (Z.leb (eval_digits (base_radix base) ds) c_int_max_u64); [| discriminate].
  inversion H; subst; simpl.
  apply eval_digits_acc_nonneg; [destruct base; simpl; lia | lia | exact Hds].
Qed.

Theorem lex_c_int_nonneg : forall s lit,
  lex_c_int s = Ok lit -> 0 <= cil_val lit.
Proof.
  intros s lit H. unfold lex_c_int in H.
  destruct s as [| b0 rest]; [discriminate |].
  destruct (Z.eqb b0 ch_0) eqn:E0.
  - destruct rest as [| b1 rest2].
    + inversion H; simpl; lia.
    + destruct (Z.eqb b1 ch_x || Z.eqb b1 ch_X) eqn:Ex.
      * destruct (split_digits BaseHex rest2) as [ds suf_bs] eqn:Esp.
        destruct ds as [| d dt]; [discriminate |].
        eapply finish_c_int_nonneg; [| exact H].
        eapply Forall_impl; [| eapply split_digits_all_valid; exact Esp].
        simpl; lia.
      * destruct (Z.eqb b1 ch_b || Z.eqb b1 ch_B) eqn:Eb.
        -- destruct (split_digits BaseBin rest2) as [ds suf_bs] eqn:Esp.
           destruct ds as [| d dt]; [discriminate |].
           eapply finish_c_int_nonneg; [| exact H].
           eapply Forall_impl; [| eapply split_digits_all_valid; exact Esp].
           simpl; lia.
        -- destruct (split_digits BaseOct (b1 :: rest2)) as [ds suf_bs] eqn:Esp.
           eapply finish_c_int_nonneg; [| exact H].
           eapply Forall_impl; [| eapply split_digits_all_valid; exact Esp].
           simpl; lia.
  - destruct (is_dec_digit b0) eqn:Ed; [| discriminate].
    destruct (split_digits BaseDec (b0 :: rest)) as [ds suf_bs] eqn:Esp.
    destruct ds as [| d dt]; [discriminate |].
    eapply finish_c_int_nonneg; [| exact H].
    eapply Forall_impl; [| eapply split_digits_all_valid; exact Esp].
    simpl; lia.
Qed.

Theorem lex_c_int_hex_exact : forall db ds suf_bs suf,
  ds <> [] ->
  map_digits_opt BaseHex db = Some ds ->
  parse_int_suffix suf_bs = Some suf ->
  eval_digits 16 ds <= c_int_max_u64 ->
  lex_c_int (ch_0 :: ch_x :: db ++ suf_bs) =
    Ok (mkCIntLit BaseHex (eval_digits 16 ds) suf).
Proof.
  intros db ds suf_bs suf Hne Hmap Hsuf Hle.
  unfold lex_c_int.
  rewrite Z.eqb_refl. simpl.
  erewrite split_digits_app_suffix; [| exact Hmap | exact Hsuf].
  destruct ds as [| d dt]; [contradiction |].
  unfold finish_c_int. rewrite Hsuf. simpl.
  apply Z.leb_le in Hle. rewrite Hle. reflexivity.
Qed.

Theorem lex_c_int_oct_exact : forall db ds suf_bs suf,
  map_digits_opt BaseOct db = Some ds ->
  parse_int_suffix suf_bs = Some suf ->
  eval_digits 8 ds <= c_int_max_u64 ->
  lex_c_int (ch_0 :: db ++ suf_bs) =
    Ok (mkCIntLit BaseOct (eval_digits 8 ds) suf).
Proof.
  intros db ds suf_bs suf Hmap Hsuf Hle.
  unfold lex_c_int. rewrite Z.eqb_refl.
  destruct (db ++ suf_bs) as [| b1 rest2] eqn:Eapp.
  - destruct db; [| discriminate].
    simpl in Eapp. subst suf_bs.
    simpl in Hmap, Hsuf. inversion Hmap; inversion Hsuf; subst.
    reflexivity.
  - assert (Hnotxb : (Z.eqb b1 ch_x || Z.eqb b1 ch_X) = false /\
                     (Z.eqb b1 ch_b || Z.eqb b1 ch_B) = false).
    { destruct db as [| d0 dtl].
      - simpl in Eapp. subst suf_bs.
        assert (Hnd := suffix_first_byte_not_digit BaseOct b1 rest2 suf Hsuf).
        destruct rest2 as [| c2 [| c3 [| c4 tl']]]; simpl in Hsuf; try discriminate.
        + destruct (is_u_char b1) eqn:Eu.
          * unfold is_u_char in Eu.
            apply orb_true_iff in Eu as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
          * destruct (is_l_char b1) eqn:El; [| discriminate].
            unfold is_l_char in El.
            apply orb_true_iff in El as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
        + destruct (is_l_char b1 && Z.eqb b1 c2) eqn:E1.
          * apply andb_true_iff in E1 as [El _]. unfold is_l_char in El.
            apply orb_true_iff in El as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
          * destruct ((is_u_char b1 && is_l_char c2) || (is_l_char b1 && is_u_char c2)) eqn:E2;
              [| discriminate].
            apply orb_true_iff in E2 as [Ha | Hb].
            -- apply andb_true_iff in Ha as [Eu _]. unfold is_u_char in Eu.
               apply orb_true_iff in Eu as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
            -- apply andb_true_iff in Hb as [El _]. unfold is_l_char in El.
               apply orb_true_iff in El as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
        + destruct ((is_u_char b1 && is_l_char c2 && Z.eqb c2 c3)
                    || (is_l_char b1 && Z.eqb b1 c2 && is_u_char c3)) eqn:E3;
            [| discriminate].
          apply orb_true_iff in E3 as [Ha | Hb].
          * apply andb_true_iff in Ha as [Ha1 _]. apply andb_true_iff in Ha1 as [Eu _].
            unfold is_u_char in Eu.
            apply orb_true_iff in Eu as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
          * apply andb_true_iff in Hb as [Hb1 _]. apply andb_true_iff in Hb1 as [El _].
            unfold is_l_char in El.
            apply orb_true_iff in El as [E | E]; apply Z.eqb_eq in E; subst; split; reflexivity.
      - simpl in Eapp. inversion Eapp; subst b1.
        simpl in Hmap. unfold is_oct_digit in Hmap.
        destruct (Z.leb ch_0 d0 && Z.leb d0 ch_7) eqn:Eo; [| discriminate].
        apply andb_true_iff in Eo as [Hlo Hhi].
        apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
        unfold ch_0, ch_7, ch_x, ch_X, ch_b, ch_B in *.
        split; apply orb_false_iff; split; apply Z.eqb_neq; lia. }
    destruct Hnotxb as [Hx Hb].
    rewrite Hx, Hb, <- Eapp.
    erewrite split_digits_app_suffix; [| exact Hmap | exact Hsuf].
    unfold finish_c_int. rewrite Hsuf. simpl.
    apply Z.leb_le in Hle. rewrite Hle. reflexivity.
Qed.

Theorem lex_c_int_dec_exact : forall d0 db ds suf_bs suf,
  ch_1 <= d0 <= ch_9 ->
  map_digits_opt BaseDec (d0 :: db) = Some ds ->
  parse_int_suffix suf_bs = Some suf ->
  eval_digits 10 ds <= c_int_max_u64 ->
  lex_c_int (d0 :: db ++ suf_bs) =
    Ok (mkCIntLit BaseDec (eval_digits 10 ds) suf).
Proof.
  intros d0 db ds suf_bs suf Hd0 Hmap Hsuf Hle.
  unfold lex_c_int.
  assert (Hnz : Z.eqb d0 ch_0 = false).
  { apply Z.eqb_neq. unfold ch_0, ch_1 in *. lia. }
  assert (Hdig : is_dec_digit d0 = true).
  { unfold is_dec_digit, ch_0, ch_1, ch_9 in *.
    apply andb_true_iff; split; apply Z.leb_le; lia. }
  rewrite Hnz, Hdig.
  change (d0 :: db ++ suf_bs) with ((d0 :: db) ++ suf_bs).
  erewrite split_digits_app_suffix; [| exact Hmap | exact Hsuf].
  destruct ds as [| d dt].
  - simpl in Hmap. rewrite Hdig in Hmap.
    destruct (map_digits_opt BaseDec db); discriminate.
  - unfold finish_c_int. rewrite Hsuf. simpl.
    apply Z.leb_le in Hle. rewrite Hle. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. /*@*/ vs /* ... */ comment/annotation scanner (D1a #331).        *)
(* ------------------------------------------------------------------ *)

Fixpoint scan_until_star_slash (acc : bstring) (s : bstring)
  : res (bstring * bstring) :=
  match s with
  | [] => Err ErrUnterminatedComment
  | x :: tl =>
    match tl with
    | [] => Err ErrUnterminatedComment
    | y :: rest =>
      if Z.eqb x ch_star && Z.eqb y ch_slash then
        Ok (rev acc, rest)
      else
        scan_until_star_slash (x :: acc) tl
    end
  end.

Definition scan_comment_or_annot (s : bstring) : res (bool * bstring * bstring) :=
  match s with
  | c1 :: c2 :: rest =>
    if Z.eqb c1 ch_slash && Z.eqb c2 ch_star then
      match rest with
      | c3 :: rest' =>
        if Z.eqb c3 ch_at then
          match rest' with
          | c4 :: _ =>
            if Z.eqb c4 ch_lbrace || Z.eqb c4 ch_rbrace then
              match scan_until_star_slash [] rest with
              | Ok (body, rem) => Ok (false, body, rem)
              | Err e => Err e
              end
            else
              match scan_until_star_slash [] rest' with
              | Ok (body, rem) => Ok (true, body, rem)
              | Err e => Err e
              end
          | [] => Err ErrUnterminatedComment
          end
        else
          match scan_until_star_slash [] rest with
          | Ok (body, rem) => Ok (false, body, rem)
          | Err e => Err e
          end
      | [] => Err ErrUnterminatedComment
      end
    else Err ErrSyntax
  | _ => Err ErrSyntax
  end.

(* Faithful upstream model of clexer.mll:483-487 where "/*@*" steals the
   closing '*' of "/*@*/" and consumes everything until the next "*/". *)
Definition scan_comment_or_annot_upstream (s : bstring)
  : res (bool * bstring * bstring) :=
  match s with
  | c1 :: c2 :: rest =>
    if Z.eqb c1 ch_slash && Z.eqb c2 ch_star then
      match rest with
      | c3 :: rest' =>
        if Z.eqb c3 ch_at then
          match rest' with
          | c4 :: rest'' =>
            if Z.eqb c4 ch_lbrace || Z.eqb c4 ch_rbrace then
              match scan_until_star_slash [] rest with
              | Ok (body, rem) => Ok (false, body, rem)
              | Err e => Err e
              end
            else if Z.eqb c4 ch_star then
              (* Greedy "/*@*" match steals '*' from "/*@*/"! *)
              match scan_until_star_slash [] rest'' with
              | Ok (body, rem) => Ok (true, body, rem)
              | Err e => Err e
              end
            else
              match scan_until_star_slash [] rest' with
              | Ok (body, rem) => Ok (true, body, rem)
              | Err e => Err e
              end
          | [] => Err ErrUnterminatedComment
          end
        else
          match scan_until_star_slash [] rest with
          | Ok (body, rem) => Ok (false, body, rem)
          | Err e => Err e
          end
      | [] => Err ErrUnterminatedComment
      end
    else Err ErrSyntax
  | _ => Err ErrSyntax
  end.

Theorem scan_comment_or_annot_empty_preserves_rest : forall rest,
  scan_comment_or_annot ([ch_slash; ch_star; ch_at; ch_star; ch_slash] ++ rest) =
    Ok (true, [], rest).
Proof.
  intro rest. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. #line filename scanner (D1b #331, clexer.mll:775-781).           *)
(* ------------------------------------------------------------------ *)

Fixpoint scan_linedir_body (acc : bstring) (s : bstring)
  : res (bstring * bstring) :=
  match s with
  | [] => Err ErrUnterminatedString
  | b :: rest =>
    if Z.eqb b ch_dquote then
      Ok (rev acc, rest)
    else if Z.eqb b ch_nl then
      Err ErrUnterminatedString
    else if Z.eqb b ch_bslash then
      match rest with
      | [] => Err ErrUnterminatedString
      | b2 :: rest2 =>
        if Z.eqb b2 ch_bslash then
          scan_linedir_body (ch_bslash :: acc) rest2
        else if Z.eqb b2 ch_dquote then
          scan_linedir_body (ch_dquote :: acc) rest2
        else if Z.eqb b2 ch_nl then
          Err ErrMalformedLineDir
        else
          scan_linedir_body (b2 :: ch_bslash :: acc) rest2
      end
    else
      scan_linedir_body (b :: acc) rest
  end.

Definition scan_linedir_filename (s : bstring) : res (bstring * bstring) :=
  match s with
  | b :: rest =>
    if Z.eqb b ch_dquote then scan_linedir_body [] rest
    else Err ErrMalformedLineDir
  | [] => Err ErrMalformedLineDir
  end.

(* Faithful upstream model of clexer.mll:775-781: lacks "\\" case and
   accepts unescaped '\n' in the wildcard rule. *)
Fixpoint scan_linedir_body_upstream (acc : bstring) (s : bstring)
  : res (bstring * bstring) :=
  match s with
  | [] => Err ErrUnterminatedString
  | b :: rest =>
    if Z.eqb b ch_dquote then
      Ok (rev acc, rest)
    else if Z.eqb b ch_bslash then
      match rest with
      | b2 :: rest2 =>
        if Z.eqb b2 ch_dquote then
          scan_linedir_body_upstream (ch_dquote :: acc) rest2
        else
          scan_linedir_body_upstream (ch_bslash :: acc) rest
      | [] => Err ErrUnterminatedString
      end
    else
      scan_linedir_body_upstream (b :: acc) rest
  end.

Definition scan_linedir_filename_upstream (s : bstring) : res (bstring * bstring) :=
  match s with
  | b :: rest =>
    if Z.eqb b ch_dquote then scan_linedir_body_upstream [] rest
    else Err ErrMalformedLineDir
  | [] => Err ErrMalformedLineDir
  end.

Lemma scan_linedir_body_no_nl_len : forall n s acc fname rest,
  (length s <= n)%nat ->
  ~ In ch_nl acc ->
  scan_linedir_body acc s = Ok (fname, rest) ->
  ~ In ch_nl fname.
Proof.
  intro n. induction n as [| n IH]; intros s acc fname rest Hlen Hacc H.
  - destruct s; [discriminate | simpl in Hlen; lia].
  - destruct s as [| b tl]; simpl in *; [discriminate |].
    destruct (Z.eqb b ch_dquote) eqn:Eq.
    + inversion H; subst. intro Hin. apply in_rev in Hin. exact (Hacc Hin).
    + destruct (Z.eqb b ch_nl) eqn:Enl; [discriminate |].
      destruct (Z.eqb b ch_bslash) eqn:Ebs.
      * destruct tl as [| b2 rest2]; [discriminate |].
        destruct (Z.eqb b2 ch_bslash) eqn:Ebs2.
        -- eapply (IH rest2); [simpl in Hlen; lia | | exact H].
           intros [Heq | Hin]; [unfold ch_bslash, ch_nl in Heq; lia | exact (Hacc Hin)].
        -- destruct (Z.eqb b2 ch_dquote) eqn:Eq2.
           ++ eapply (IH rest2); [simpl in Hlen; lia | | exact H].
              intros [Heq | Hin]; [unfold ch_dquote, ch_nl in Heq; lia | exact (Hacc Hin)].
           ++ destruct (Z.eqb b2 ch_nl) eqn:Enl2; [discriminate |].
              eapply (IH rest2); [simpl in Hlen; lia | | exact H].
              intros [Heq | [Heq2 | Hin]].
              ** apply Z.eqb_neq in Enl2. contradiction.
              ** unfold ch_bslash, ch_nl in Heq2; lia.
              ** exact (Hacc Hin).
      * eapply (IH tl); [lia | | exact H].
        intros [Heq | Hin].
        -- apply Z.eqb_neq in Enl. contradiction.
        -- exact (Hacc Hin).
Qed.

Theorem scan_linedir_filename_no_newline_leak : forall s fname rest,
  scan_linedir_filename s = Ok (fname, rest) ->
  ~ In ch_nl fname.
Proof.
  intros s fname rest H. unfold scan_linedir_filename in H.
  destruct s as [| b tl]; [discriminate |].
  destruct (Z.eqb b ch_dquote); [| discriminate].
  eapply (scan_linedir_body_no_nl_len (length tl) tl []);
    [apply Nat.le_refl | simpl; tauto | exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Ghost-else & one-line ghost scanner (D1c/D1d #331).              *)
(* ------------------------------------------------------------------ *)

Fixpoint skip_ghost_sep (in_cmt : bool) (seen_sep : bool) (s : bstring)
  : res (bool * bstring) :=
  match s with
  | [] =>
    if in_cmt then Err ErrUnterminatedComment else Ok (seen_sep, [])
  | x :: tl =>
    if in_cmt then
      match tl with
      | y :: rest =>
        if Z.eqb x ch_star && Z.eqb y ch_slash then
          skip_ghost_sep false true rest
        else
          skip_ghost_sep true seen_sep tl
      | [] => Err ErrUnterminatedComment
      end
    else
      if is_c_blank x || Z.eqb x ch_nl then
        skip_ghost_sep false true tl
      else
        match tl with
        | y :: rest =>
          if Z.eqb x ch_slash && Z.eqb y ch_star then
            skip_ghost_sep true seen_sep rest
          else
            Ok (seen_sep, x :: tl)
        | [] => Ok (seen_sep, [x])
        end
  end.

Definition starts_with_else_kw (s : bstring) : bool :=
  match s with
  | c1 :: c2 :: c3 :: c4 :: rest =>
    Z.eqb c1 ch_e && Z.eqb c2 ch_l && Z.eqb c3 ch_s && Z.eqb c4 ch_e &&
    match rest with
    | [] => true
    | c5 :: _ => negb (is_ident_char c5)
    end
  | _ => false
  end.

Definition scan_ghost_else (after_ghost : bstring) : res bool :=
  match skip_ghost_sep false false after_ghost with
  | Err e => Err e
  | Ok (seen_sep, rest) =>
    if seen_sep && starts_with_else_kw rest then Ok true
    else Ok false
  end.

(* Faithful upstream model of clexer.mll:338, 817 where empty separator
   between "ghost" and "else" ("ghostelse") triggers an Invalid_argument
   crash instead of failing to match a separated keyword. *)
Definition scan_ghost_else_upstream (after_ghost : bstring) : res bool :=
  match skip_ghost_sep false false after_ghost with
  | Err e => Err e
  | Ok (seen_sep, rest) =>
    if starts_with_else_kw rest then
      if seen_sep then Ok true else Err ErrCrash
    else Ok false
  end.

Lemma skip_ghost_sep_never_crashes_len : forall n s in_cmt seen_sep,
  (length s <= n)%nat ->
  skip_ghost_sep in_cmt seen_sep s <> Err ErrCrash.
Proof.
  intro n. induction n as [| n IH]; intros s in_cmt seen_sep Hlen.
  - destruct s; [| simpl in Hlen; lia].
    simpl. destruct in_cmt; discriminate.
  - destruct s as [| x tl]; simpl in *.
    + destruct in_cmt; discriminate.
    + destruct in_cmt.
      * destruct tl as [| y rest]; [discriminate |].
        destruct (Z.eqb x ch_star && Z.eqb y ch_slash).
        -- apply IH. simpl in Hlen. lia.
        -- apply IH. lia.
      * destruct (is_c_blank x || Z.eqb x ch_nl).
        -- apply IH. lia.
        -- destruct tl as [| y rest]; [discriminate |].
           destruct (Z.eqb x ch_slash && Z.eqb y ch_star).
           ++ apply IH. simpl in Hlen. lia.
           ++ discriminate.
Qed.

Theorem scan_ghost_else_never_crashes : forall s,
  scan_ghost_else s <> Err ErrCrash.
Proof.
  intro s. unfold scan_ghost_else.
  destruct (skip_ghost_sep false false s) as [[seen rest] | e] eqn:E.
  - destruct (seen && starts_with_else_kw rest); discriminate.
  - intro H. inversion H; subst e.
    eapply skip_ghost_sep_never_crashes_len; [apply Nat.le_refl | exact E].
Qed.

Theorem scan_ghost_else_requires_separator : forall rest,
  scan_ghost_else ([ch_e; ch_l; ch_s; ch_e] ++ rest) = Ok false.
Proof.
  intro rest. reflexivity.
Qed.

Definition step_oneline_ghost (in_ghost : bool) (line_has_embedded_annot : bool) : bool :=
  false.

Definition step_oneline_ghost_upstream (in_ghost : bool) (line_has_embedded_annot : bool) : bool :=
  in_ghost && line_has_embedded_annot.

Theorem step_oneline_ghost_always_exits : forall g a,
  step_oneline_ghost g a = false.
Proof.
  intros g a. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. UTF-8 wide literal decoder (D2a #332, clexer.mll:544-566,797).   *)
(* ------------------------------------------------------------------ *)

Definition is_utf8_cont (b : Z) : bool :=
  Z.leb 128 b && Z.leb b 191.

Fixpoint decode_utf8_codepoints (bs : bstring) : res (list Z) :=
  match bs with
  | [] => Ok []
  | b1 :: rest1 =>
    if Z.leb 0 b1 && Z.leb b1 127 then
      match decode_utf8_codepoints rest1 with
      | Ok cps => Ok (b1 :: cps)
      | Err e => Err e
      end
    else if Z.leb 194 b1 && Z.leb b1 223 then
      match rest1 with
      | b2 :: rest2 =>
        if is_utf8_cont b2 then
          let cp := (b1 - 192) * 64 + (b2 - 128) in
          match decode_utf8_codepoints rest2 with
          | Ok cps => Ok (cp :: cps)
          | Err e => Err e
          end
        else Err ErrInvalidUCN
      | [] => Err ErrInvalidUCN
      end
    else if Z.leb 224 b1 && Z.leb b1 239 then
      match rest1 with
      | b2 :: b3 :: rest3 =>
        if is_utf8_cont b2 && is_utf8_cont b3 then
          let cp := (b1 - 224) * 4096 + (b2 - 128) * 64 + (b3 - 128) in
          if Z.leb 2048 cp && negb (Z.leb 55296 cp && Z.leb cp 57343) then
            match decode_utf8_codepoints rest3 with
            | Ok cps => Ok (cp :: cps)
            | Err e => Err e
            end
          else Err ErrInvalidUCN
        else Err ErrInvalidUCN
      | _ => Err ErrInvalidUCN
      end
    else if Z.leb 240 b1 && Z.leb b1 244 then
      match rest1 with
      | b2 :: b3 :: b4 :: rest4 =>
        if is_utf8_cont b2 && is_utf8_cont b3 && is_utf8_cont b4 then
          let cp := (b1 - 240) * 262144 + (b2 - 128) * 4096
                    + (b3 - 128) * 64 + (b4 - 128) in
          if Z.leb 65536 cp && Z.leb cp 1114111 then
            match decode_utf8_codepoints rest4 with
            | Ok cps => Ok (cp :: cps)
            | Err e => Err e
            end
          else Err ErrInvalidUCN
        else Err ErrInvalidUCN
      | _ => Err ErrInvalidUCN
      end
    else Err ErrInvalidUCN
  end.

(* Faithful upstream model of clexer.mll:797-814: emits raw bytes. *)
Definition decode_utf8_bytes_upstream (bs : bstring) : res (list Z) :=
  Ok bs.

Theorem decode_utf8_ascii_id : forall bs,
  Forall (fun b => 0 <= b < 128) bs ->
  decode_utf8_codepoints bs = Ok bs.
Proof.
  induction bs as [| b tl IH]; intro H; simpl.
  - reflexivity.
  - inversion H; subst.
    assert (Ha : Z.leb 0 b && Z.leb b 127 = true).
    { apply andb_true_iff; split; apply Z.leb_le; lia. }
    rewrite Ha. rewrite IH; [reflexivity | exact H3].
Qed.

Theorem decode_utf8_2byte_exact : forall b1 b2,
  194 <= b1 <= 223 ->
  128 <= b2 <= 191 ->
  decode_utf8_codepoints [b1; b2] = Ok [(b1 - 192) * 64 + (b2 - 128)].
Proof.
  intros b1 b2 H1 H2. simpl.
  assert (Ha : Z.leb 0 b1 && Z.leb b1 127 = false).
  { apply andb_false_iff; right; apply Z.leb_gt; lia. }
  assert (Hb : Z.leb 194 b1 && Z.leb b1 223 = true).
  { apply andb_true_iff; split; apply Z.leb_le; lia. }
  assert (Hc : is_utf8_cont b2 = true).
  { unfold is_utf8_cont; apply andb_true_iff; split; apply Z.leb_le; lia. }
  rewrite Ha, Hb, Hc. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 6. C99 hex escape decoder (D2b/c #332, clexer.mll:285-294, 461).    *)
(* ------------------------------------------------------------------ *)

Fixpoint eval_hex_digits_res (acc : Z) (ds : bstring) : res Z :=
  match ds with
  | [] => Ok acc
  | b :: tl =>
    match hex_digit_val b with
    | Some d => eval_hex_digits_res (acc * 16 + d) tl
    | None => Err ErrInvalidEscape
    end
  end.

Definition decode_c_hex_escape (esc_char : Z) (digits : bstring) (max_val : Z)
  : res Z :=
  if Z.eqb esc_char ch_x then
    match digits with
    | [] => Err ErrInvalidEscape
    | _ :: _ =>
      match eval_hex_digits_res 0 digits with
      | Err e => Err e
      | Ok v =>
        if Z.leb v max_val then Ok v else Err ErrHexOverflow
      end
    end
  else Err ErrInvalidEscape.

(* Faithful upstream model of clexer.mll:285-294, 461: accepts both
   lowercase 'x' and uppercase 'X', and wraps the accumulated value
   modulo 2^64 before checking against max_val. *)
Fixpoint eval_hex_digits_u64_res (acc : Z) (ds : bstring) : res Z :=
  match ds with
  | [] => Ok acc
  | b :: tl =>
    match hex_digit_val b with
    | Some d => eval_hex_digits_u64_res (Z.modulo (acc * 16 + d) u64_modulus) tl
    | None => Err ErrInvalidEscape
    end
  end.

Definition decode_c_hex_escape_upstream (esc_char : Z) (digits : bstring)
  (max_val : Z) : res Z :=
  if Z.eqb esc_char ch_x || Z.eqb esc_char ch_X then
    match digits with
    | [] => Err ErrInvalidEscape
    | _ :: _ =>
      match eval_hex_digits_u64_res 0 digits with
      | Err e => Err e
      | Ok v =>
        if Z.leb v max_val then Ok v else Err ErrHexOverflow
      end
    end
  else Err ErrInvalidEscape.

Lemma eval_hex_digits_res_nonneg : forall ds acc v,
  0 <= acc ->
  eval_hex_digits_res acc ds = Ok v ->
  0 <= v.
Proof.
  induction ds as [| b tl IH]; intros acc v Hacc H; simpl in H.
  - inversion H; subst; exact Hacc.
  - destruct (hex_digit_val b) as [d |] eqn:Ed; [| discriminate].
    apply hex_digit_val_bound in Ed.
    eapply IH; [| exact H]. lia.
Qed.

Theorem decode_c_hex_escape_bounds : forall ec ds mv v,
  decode_c_hex_escape ec ds mv = Ok v ->
  0 <= v <= mv.
Proof.
  intros ec ds mv v H. unfold decode_c_hex_escape in H.
  destruct (Z.eqb ec ch_x); [| discriminate].
  destruct ds as [| b tl]; [discriminate |].
  destruct (eval_hex_digits_res 0 (b :: tl)) as [val | e] eqn:Ev; [| discriminate].
  destruct (Z.leb val mv) eqn:Ele; [| discriminate].
  inversion H; subst val.
  apply Z.leb_le in Ele.
  split; [eapply (eval_hex_digits_res_nonneg (b :: tl) 0); [lia | exact Ev] | exact Ele].
Qed.

Theorem decode_c_hex_escape_rejects_upper_X : forall ds mv,
  decode_c_hex_escape ch_X ds mv = Err ErrInvalidEscape.
Proof.
  intros ds mv. reflexivity.
Qed.
