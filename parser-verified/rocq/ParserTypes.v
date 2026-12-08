(* ParserTypes.v -- Stage 45 (Parser_core).

   Shared core data types for the verified C & ACSL lexer/parser front end
   (src/kernel/internals/parsing/). Byte strings are represented as [list Z]
   with ASCII/UTF-8 byte values in 0..255 so extraction via zarith_shim.ml
   is total, exact, and free of OCaml partial char/int overflows. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Byte strings and decidable equality helpers.                        *)
(* ------------------------------------------------------------------ *)

Definition byte := Z.
Definition bstring := list Z.

Fixpoint bstring_eqb (a b : bstring) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && bstring_eqb xs ys
  | _, _ => false
  end.

Lemma bstring_eqb_refl : forall s, bstring_eqb s s = true.
Proof.
  induction s as [| x xs IH]; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl, IH. reflexivity.
Qed.

Theorem bstring_eqb_iff : forall a b, bstring_eqb a b = true <-> a = b.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try discriminate; try reflexivity.
  - apply andb_true_iff in H as [Hx Hxs].
    apply Z.eqb_eq in Hx. apply IH in Hxs. subst. reflexivity.
  - inversion H; subst. rewrite Z.eqb_refl. apply IH. reflexivity.
Qed.

Fixpoint bstring_prefixb (pre s : bstring) : bool :=
  match pre, s with
  | [], _ => true
  | x :: xs, y :: ys => Z.eqb x y && bstring_prefixb xs ys
  | _ :: _, [] => false
  end.

Lemma bstring_prefixb_app : forall pre rest,
  bstring_prefixb pre (pre ++ rest) = true.
Proof.
  induction pre as [| x xs IH]; intros rest; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl, IH. reflexivity.
Qed.

Lemma bstring_prefixb_spec : forall pre s,
  bstring_prefixb pre s = true <-> exists rest, s = pre ++ rest.
Proof.
  induction pre as [| x xs IH]; intros s; simpl; split; intro H.
  - exists s. reflexivity.
  - reflexivity.
  - destruct s as [| y ys]; try discriminate.
    apply andb_true_iff in H as [Hx Hxs].
    apply Z.eqb_eq in Hx. subst y.
    apply IH in Hxs as [rest Hrest]. subst ys.
    exists rest. reflexivity.
  - destruct H as [rest Hrest]. subst s.
    rewrite Z.eqb_refl. apply bstring_prefixb_app.
Qed.

Fixpoint bstring_containsb (needle hay : bstring) : bool :=
  match hay with
  | [] => bstring_prefixb needle []
  | _ :: tl => bstring_prefixb needle hay || bstring_containsb needle tl
  end.

Fixpoint bstring_mem (s : bstring) (xs : list bstring) : bool :=
  match xs with
  | [] => false
  | h :: tl => bstring_eqb s h || bstring_mem s tl
  end.

Lemma bstring_mem_iff : forall s xs,
  bstring_mem s xs = true <-> In s xs.
Proof.
  induction xs as [| h tl IH]; simpl; split; intro H.
  - discriminate.
  - contradiction.
  - apply orb_true_iff in H as [Heq | Hin].
    + left. symmetry. apply bstring_eqb_iff. exact Heq.
    + right. apply IH. exact Hin.
  - apply orb_true_iff. destruct H as [Heq | Hin].
    + left. subst h. apply bstring_eqb_refl.
    + right. apply IH. exact Hin.
Qed.

(* Common ASCII byte constants. *)
Definition ch_tab : Z := 9.
Definition ch_nl : Z := 10.
Definition ch_vt : Z := 11.
Definition ch_ff : Z := 12.
Definition ch_cr : Z := 13.
Definition ch_space : Z := 32.
Definition ch_bang : Z := 33.
Definition ch_dquote : Z := 34.
Definition ch_hash : Z := 35.
Definition ch_squote : Z := 39.
Definition ch_star : Z := 42.
Definition ch_plus : Z := 43.
Definition ch_minus : Z := 45.
Definition ch_dot : Z := 46.
Definition ch_slash : Z := 47.
Definition ch_0 : Z := 48.
Definition ch_7 : Z := 55.
Definition ch_9 : Z := 57.
Definition ch_colon : Z := 58.
Definition ch_semi : Z := 59.
Definition ch_lt : Z := 60.
Definition ch_eq : Z := 61.
Definition ch_gt : Z := 62.
Definition ch_qmark : Z := 63.
Definition ch_at : Z := 64.
Definition ch_A : Z := 65.
Definition ch_F : Z := 70.
Definition ch_U : Z := 85.
Definition ch_X : Z := 88.
Definition ch_Z : Z := 90.
Definition ch_bslash : Z := 92.
Definition ch_under : Z := 95.
Definition ch_a : Z := 97.
Definition ch_f : Z := 102.
Definition ch_u : Z := 117.
Definition ch_x : Z := 120.
Definition ch_z : Z := 122.
Definition ch_lbrace : Z := 123.
Definition ch_rbrace : Z := 125.

Definition is_dec_digit (b : Z) : bool :=
  Z.leb ch_0 b && Z.leb b ch_9.

Definition is_oct_digit (b : Z) : bool :=
  Z.leb ch_0 b && Z.leb b ch_7.

Definition hex_digit_val (b : Z) : option Z :=
  if Z.leb ch_0 b && Z.leb b ch_9 then Some (b - ch_0)
  else if Z.leb ch_a b && Z.leb b ch_f then Some (b - ch_a + 10)
  else if Z.leb ch_A b && Z.leb b ch_F then Some (b - ch_A + 10)
  else None.

Definition is_ident_char (b : Z) : bool :=
  (Z.leb ch_a b && Z.leb b ch_z)
  || (Z.leb ch_A b && Z.leb b ch_Z)
  || (Z.leb ch_0 b && Z.leb b ch_9)
  || Z.eqb b ch_under.

Definition is_c_blank (b : Z) : bool :=
  Z.eqb b ch_space || Z.eqb b ch_tab || Z.eqb b ch_vt
  || Z.eqb b ch_ff || Z.eqb b ch_cr.

Lemma hex_digit_val_bound : forall b v,
  hex_digit_val b = Some v -> 0 <= v < 16.
Proof.
  intros b v H. unfold hex_digit_val in H.
  destruct (Z.leb ch_0 b && Z.leb b ch_9) eqn:E1.
  - apply andb_true_iff in E1 as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    inversion H; unfold ch_0, ch_9 in *; lia.
  - destruct (Z.leb ch_a b && Z.leb b ch_f) eqn:E2.
    + apply andb_true_iff in E2 as [H1 H2].
      apply Z.leb_le in H1. apply Z.leb_le in H2.
      inversion H; unfold ch_a, ch_f in *; lia.
    + destruct (Z.leb ch_A b && Z.leb b ch_F) eqn:E3.
      * apply andb_true_iff in E3 as [H1 H2].
        apply Z.leb_le in H1. apply Z.leb_le in H2.
        inversion H; unfold ch_A, ch_F in *; lia.
      * discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Source positions and structured parser/lexer error results.         *)
(* ------------------------------------------------------------------ *)

Record src_pos := mkPos {
  pos_file : bstring;
  pos_line : Z;
  pos_col : Z;
}.

Inductive parse_err : Type :=
  | ErrUnterminatedComment
  | ErrUnterminatedString
  | ErrInvalidEscape
  | ErrHexOverflow
  | ErrOctalOverflow
  | ErrInvalidUCN
  | ErrEmptyChar
  | ErrUnexpectedEOF
  | ErrUnexpectedToken
  | ErrInconsistentRelChain
  | ErrDroppedSpec
  | ErrMalformedLineDir
  | ErrCrash
  | ErrSyntax.

Inductive res (A : Type) : Type :=
  | Ok (v : A)
  | Err (e : parse_err).

Arguments Ok {A} _.
Arguments Err {A} _.

Definition parse_err_eqb (e1 e2 : parse_err) : bool :=
  match e1, e2 with
  | ErrUnterminatedComment, ErrUnterminatedComment
  | ErrUnterminatedString, ErrUnterminatedString
  | ErrInvalidEscape, ErrInvalidEscape
  | ErrHexOverflow, ErrHexOverflow
  | ErrOctalOverflow, ErrOctalOverflow
  | ErrInvalidUCN, ErrInvalidUCN
  | ErrEmptyChar, ErrEmptyChar
  | ErrUnexpectedEOF, ErrUnexpectedEOF
  | ErrUnexpectedToken, ErrUnexpectedToken
  | ErrInconsistentRelChain, ErrInconsistentRelChain
  | ErrDroppedSpec, ErrDroppedSpec
  | ErrMalformedLineDir, ErrMalformedLineDir
  | ErrCrash, ErrCrash
  | ErrSyntax, ErrSyntax => true
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* C integer/float literals, types, expressions, and statements.       *)
(* ------------------------------------------------------------------ *)

Inductive c_int_base : Type :=
  | BaseDec
  | BaseOct
  | BaseHex
  | BaseBin.

Inductive c_int_suffix : Type :=
  | SufNone
  | SufU
  | SufL
  | SufUL
  | SufLL
  | SufULL.

Record c_int_lit := mkCIntLit {
  cil_base : c_int_base;
  cil_val : Z;
  cil_suf : c_int_suffix;
}.

Inductive c_float_prec : Type :=
  | FSingle
  | FDouble.

Record c_float_lit := mkCFloatLit {
  cfl_hex : bool;
  cfl_mant : positive;
  cfl_exp : Z;
  cfl_prec : c_float_prec;
}.

Inductive c_int_kind : Type :=
  | CIKChar
  | CIKUChar
  | CIKInt
  | CIKUInt
  | CIKLong
  | CIKULong.

Inductive c_type : Type :=
  | CTInt (ik : c_int_kind)
  | CTPtr (t : c_type)
  | CTFn (ret : c_type) (params : list c_type).

Inductive c_param_decl : Type :=
  | ParamNamed (name : Z) (ty : c_type)
  | ParamAbstract (ty : c_type).

Inductive c_unop : Type :=
  | CUPlus
  | CUMinus
  | CUNot
  | CUBNot.

Inductive c_binop : Type :=
  | CBAdd | CBSub | CBMul | CBDiv | CBMod
  | CBShl | CBShr
  | CBLt | CBLe | CBGt | CBGe | CBEq | CBNe
  | CBAnd | CBXor | CBOr
  | CBLAnd | CBLOr.

Inductive c_expr : Type :=
  | CEConst (v : Z)
  | CEVar (id : Z)
  | CEUnop (op : c_unop) (e : c_expr)
  | CEBinop (op : c_binop) (e1 e2 : c_expr)
  | CETernary (c t f : c_expr).

Inductive c_tok : Type :=
  | CTokInt (v : Z)
  | CTokIdent (id : Z)
  | CTokNamedType (id : Z)
  | CTokLParen | CTokRParen
  | CTokPlus | CTokMinus | CTokStar | CTokSlash | CTokPercent
  | CTokShl | CTokShr
  | CTokLt | CTokLe | CTokGt | CTokGe | CTokEqEq | CTokNe
  | CTokAmp | CTokCaret | CTokPipe
  | CTokAmpAmp | CTokPipePipe
  | CTokBang | CTokTilde
  | CTokQMark | CTokColon.

(* ------------------------------------------------------------------ *)
(* Lexerhack symbol classes.                                           *)
(* ------------------------------------------------------------------ *)

Inductive sym_class : Type :=
  | SymIdent
  | SymType.

Definition sym_class_eqb (a b : sym_class) : bool :=
  match a, b with
  | SymIdent, SymIdent | SymType, SymType => true
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* ACSL tokens, expressions, loop annotations, and contracts.          *)
(* ------------------------------------------------------------------ *)

Inductive acsl_polarity : Type :=
  | PAssert
  | PCheck
  | PAdmit.

Inductive acsl_rel : Type :=
  | ARLt | ARLe | ARGt | ARGe | AREq | ARNe.

Inductive acsl_unop : Type :=
  | AUPlus | AUMinus | AUNot | AUBNot.

Inductive acsl_binop : Type :=
  | ABAdd | ABSub | ABMul | ABDiv | ABMod
  | ABShl | ABShr
  | ABBitAnd | ABBitXor | ABBitOr
  | ABLAnd | ABLXor | ABLOr
  | ABImp | ABIff.

Inductive acsl_expr : Type :=
  | AEInt (v : Z)
  | AEVar (id : Z)
  | AEUnop (op : acsl_unop) (e : acsl_expr)
  | AEBinop (op : acsl_binop) (e1 e2 : acsl_expr)
  | AERel (r : acsl_rel) (e1 e2 : acsl_expr)
  | AEIte (c t f : acsl_expr)
  | AESizeof (e : acsl_expr)
  | AEForall (v : Z) (body : acsl_expr)
  | AEExists (v : Z) (body : acsl_expr)
  | AELet (v : Z) (rhs body : acsl_expr).

Inductive acsl_lex_state : Type :=
  | STNormal
  | STTest.

Inductive acsl_tok : Type :=
  | ATokInt (v : Z)
  | ATokIdent (id : Z)
  | ATokCheck
  | ATokAdmit
  | ATokRequires
  | ATokEnsures
  | ATokAssert
  | ATokInvariant
  | ATokCheckRequires
  | ATokAdmitRequires
  | ATokIdentExt (id : Z)
  | ATokQMark
  | ATokColon
  | ATokColon2
  | ATokSemi
  | ATokLParen | ATokRParen
  | ATokPlus | ATokMinus | ATokStar | ATokSlash | ATokPercent
  | ATokBang | ATokTilde
  | ATokLt | ATokLe | ATokGt | ATokGe | ATokEqEq | ATokNe
  | ATokAmpAmp | ATokHatHat | ATokPipePipe
  | ATokImp | ATokIff
  | ATokForall | ATokExists | ATokLet
  | ATokEOF.

Inductive loop_clause_kind : Type :=
  | LCInvariant (id : Z)
  | LCAssigns (locs : list Z)
  | LCAllocates (locs : list Z)
  | LCVariant (id : Z).

Record loop_annot := mkLoopAnnot {
  la_bhvs : list Z;
  la_kind : loop_clause_kind;
}.

Inductive spec_clause : Type :=
  | SCRequires (id : Z)
  | SCEnsures (id : Z)
  | SCAssigns (id : Z)
  | SCExt (plugin_tag : Z).

Inductive acsl_annot_kind : Type :=
  | AKSpec (clauses : list spec_clause)
  | AKCodeAnnot (pol : acsl_polarity) (id : Z)
  | AKDropped.

(* Decidable equality helpers for Z-list behavior sets. *)
Fixpoint z_mem (x : Z) (xs : list Z) : bool :=
  match xs with
  | [] => false
  | h :: tl => Z.eqb x h || z_mem x tl
  end.

Lemma z_mem_iff : forall x xs, z_mem x xs = true <-> In x xs.
Proof.
  induction xs as [| h tl IH]; simpl; split; intro H.
  - discriminate.
  - contradiction.
  - apply orb_true_iff in H as [Heq | Hin].
    + left. symmetry. apply Z.eqb_eq. exact Heq.
    + right. apply IH. exact Hin.
  - apply orb_true_iff. destruct H as [Heq | Hin].
    + left. subst h. apply Z.eqb_refl.
    + right. apply IH. exact Hin.
Qed.
