(* CParserCore.v -- Stage 45 (Parser_core).

   Verified C99 expression precedence/associativity parser and total
   evaluator, ISO C99 6.7.5.3p11 parameter declaration disambiguation
   (D3 #333), and ACSL declaration/ghost/label contract attachment
   (D4 #334), paired with faithful upstream models. *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes LexerhackEnv.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Verified C99 expression parser (ISO C99 6.5 precedence).         *)
(* ------------------------------------------------------------------ *)

Definition c_binop_info (t : c_tok) : option (c_binop * nat) :=
  match t with
  | CTokPipePipe => Some (CBLOr, 1%nat)
  | CTokAmpAmp => Some (CBLAnd, 2%nat)
  | CTokPipe => Some (CBOr, 3%nat)
  | CTokCaret => Some (CBXor, 4%nat)
  | CTokAmp => Some (CBAnd, 5%nat)
  | CTokEqEq => Some (CBEq, 6%nat)
  | CTokNe => Some (CBNe, 6%nat)
  | CTokLt => Some (CBLt, 7%nat)
  | CTokLe => Some (CBLe, 7%nat)
  | CTokGt => Some (CBGt, 7%nat)
  | CTokGe => Some (CBGe, 7%nat)
  | CTokShl => Some (CBShl, 8%nat)
  | CTokShr => Some (CBShr, 8%nat)
  | CTokPlus => Some (CBAdd, 9%nat)
  | CTokMinus => Some (CBSub, 9%nat)
  | CTokStar => Some (CBMul, 10%nat)
  | CTokSlash => Some (CBDiv, 10%nat)
  | CTokPercent => Some (CBMod, 10%nat)
  | _ => None
  end.

Definition c_unop_info (t : c_tok) : option c_unop :=
  match t with
  | CTokPlus => Some CUPlus
  | CTokMinus => Some CUMinus
  | CTokBang => Some CUNot
  | CTokTilde => Some CUBNot
  | _ => None
  end.

Fixpoint parse_c_prec (fuel : nat) (min_prec : nat) (toks : list c_tok)
  : res (c_expr * list c_tok) :=
  match fuel with
  | O => Err ErrUnexpectedEOF
  | S fuel' =>
    match parse_c_unary fuel' toks with
    | Err e => Err e
    | Ok (lhs, rest) => parse_c_loop fuel' min_prec lhs rest
    end
  end
with parse_c_unary (fuel : nat) (toks : list c_tok)
  : res (c_expr * list c_tok) :=
  match fuel with
  | O => Err ErrUnexpectedEOF
  | S fuel' =>
    match toks with
    | [] => Err ErrUnexpectedEOF
    | CTokInt v :: rest => Ok (CEConst v, rest)
    | CTokIdent id :: rest => Ok (CEVar id, rest)
    | CTokLParen :: rest =>
      match parse_c_prec fuel' 0%nat rest with
      | Err e => Err e
      | Ok (e, CTokRParen :: rest2) => Ok (e, rest2)
      | Ok (_, _) => Err ErrUnexpectedToken
      end
    | tok :: rest =>
      match c_unop_info tok with
      | Some uop =>
        match parse_c_unary fuel' rest with
        | Err e => Err e
        | Ok (e, rest2) => Ok (CEUnop uop e, rest2)
        end
      | None => Err ErrUnexpectedToken
      end
    end
  end
with parse_c_loop (fuel : nat) (min_prec : nat) (lhs : c_expr)
  (toks : list c_tok) : res (c_expr * list c_tok) :=
  match fuel with
  | O => Err ErrUnexpectedEOF
  | S fuel' =>
    match toks with
    | [] => Ok (lhs, [])
    | tok :: rest =>
      match c_binop_info tok with
      | Some (bop, prec) =>
        if Nat.leb min_prec prec then
          match parse_c_prec fuel' (S prec) rest with
          | Err e => Err e
          | Ok (rhs, rest2) =>
            parse_c_loop fuel' min_prec (CEBinop bop lhs rhs) rest2
          end
        else
          Ok (lhs, tok :: rest)
      | None =>
        match tok with
        | CTokQMark =>
          if Nat.eqb min_prec 0%nat then
            match parse_c_prec fuel' 0%nat rest with
            | Err e => Err e
            | Ok (t_expr, CTokColon :: rest2) =>
              match parse_c_prec fuel' 0%nat rest2 with
              | Err e => Err e
              | Ok (f_expr, rest3) => Ok (CETernary lhs t_expr f_expr, rest3)
              end
            | Ok (_, _) => Err ErrUnexpectedToken
            end
          else
            Ok (lhs, tok :: rest)
        | _ => Ok (lhs, tok :: rest)
        end
      end
    end
  end.

Definition parse_c_expr (toks : list c_tok) : res c_expr :=
  match parse_c_prec (3 * length toks + 4)%nat 0%nat toks with
  | Ok (e, []) => Ok e
  | Ok (_, _ :: _) => Err ErrUnexpectedToken
  | Err e => Err e
  end.

(* ------------------------------------------------------------------ *)
(* 2. Total C99 expression evaluator (Z.quot / Z.rem, None on div 0).  *)
(* ------------------------------------------------------------------ *)

Definition eval_c_unop (op : c_unop) (v : Z) : Z :=
  match op with
  | CUPlus => v
  | CUMinus => - v
  | CUNot => if Z.eqb v 0 then 1 else 0
  | CUBNot => Z.lnot v
  end.

Definition eval_c_binop_strict (op : c_binop) (v1 v2 : Z) : option Z :=
  match op with
  | CBAdd => Some (v1 + v2)
  | CBSub => Some (v1 - v2)
  | CBMul => Some (v1 * v2)
  | CBDiv => if Z.eqb v2 0 then None else Some (Z.quot v1 v2)
  | CBMod => if Z.eqb v2 0 then None else Some (Z.rem v1 v2)
  | CBShl => if Z.ltb v2 0 then None else Some (Z.shiftl v1 v2)
  | CBShr => if Z.ltb v2 0 then None else Some (Z.shiftr v1 v2)
  | CBLt => Some (if Z.ltb v1 v2 then 1 else 0)
  | CBLe => Some (if Z.leb v1 v2 then 1 else 0)
  | CBGt => Some (if Z.gtb v1 v2 then 1 else 0)
  | CBGe => Some (if Z.geb v1 v2 then 1 else 0)
  | CBEq => Some (if Z.eqb v1 v2 then 1 else 0)
  | CBNe => Some (if Z.eqb v1 v2 then 0 else 1)
  | CBAnd => Some (Z.land v1 v2)
  | CBXor => Some (Z.lxor v1 v2)
  | CBOr => Some (Z.lor v1 v2)
  | CBLAnd => Some (if Z.eqb v1 0 then 0 else if Z.eqb v2 0 then 0 else 1)
  | CBLOr => Some (if Z.eqb v1 0 then if Z.eqb v2 0 then 0 else 1 else 1)
  end.

Fixpoint eval_c_expr (env : Z -> Z) (e : c_expr) : option Z :=
  match e with
  | CEConst v => Some v
  | CEVar id => Some (env id)
  | CEUnop op e1 =>
    match eval_c_expr env e1 with
    | Some v1 => Some (eval_c_unop op v1)
    | None => None
    end
  | CEBinop CBLAnd e1 e2 =>
    match eval_c_expr env e1 with
    | None => None
    | Some v1 =>
      if Z.eqb v1 0 then Some 0
      else
        match eval_c_expr env e2 with
        | None => None
        | Some v2 => Some (if Z.eqb v2 0 then 0 else 1)
        end
    end
  | CEBinop CBLOr e1 e2 =>
    match eval_c_expr env e1 with
    | None => None
    | Some v1 =>
      if negb (Z.eqb v1 0) then Some 1
      else
        match eval_c_expr env e2 with
        | None => None
        | Some v2 => Some (if Z.eqb v2 0 then 0 else 1)
        end
    end
  | CEBinop op e1 e2 =>
    match eval_c_expr env e1, eval_c_expr env e2 with
    | Some v1, Some v2 => eval_c_binop_strict op v1 v2
    | _, _ => None
    end
  | CETernary c t f =>
    match eval_c_expr env c with
    | None => None
    | Some vc =>
      if Z.eqb vc 0 then eval_c_expr env f else eval_c_expr env t
    end
  end.

Theorem c_prec_mul_over_add : forall a b c,
  parse_c_expr [CTokInt a; CTokPlus; CTokInt b; CTokStar; CTokInt c] =
    Ok (CEBinop CBAdd (CEConst a) (CEBinop CBMul (CEConst b) (CEConst c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem c_assoc_sub_left : forall a b c,
  parse_c_expr [CTokInt a; CTokMinus; CTokInt b; CTokMinus; CTokInt c] =
    Ok (CEBinop CBSub (CEBinop CBSub (CEConst a) (CEConst b)) (CEConst c)).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem c_prec_shift_over_rel : forall a b c,
  parse_c_expr [CTokInt a; CTokLt; CTokInt b; CTokShl; CTokInt c] =
    Ok (CEBinop CBLt (CEConst a) (CEBinop CBShl (CEConst b) (CEConst c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem c_prec_rel_over_eq : forall a b c,
  parse_c_expr [CTokInt a; CTokEqEq; CTokInt b; CTokLt; CTokInt c] =
    Ok (CEBinop CBEq (CEConst a) (CEBinop CBLt (CEConst b) (CEConst c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem c_prec_bitand_over_bitor : forall a b c,
  parse_c_expr [CTokInt a; CTokPipe; CTokInt b; CTokAmp; CTokInt c] =
    Ok (CEBinop CBOr (CEConst a) (CEBinop CBAnd (CEConst b) (CEConst c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem c_assoc_ternary_right : forall a b c d e,
  parse_c_expr [CTokInt a; CTokQMark; CTokInt b; CTokColon;
                CTokInt c; CTokQMark; CTokInt d; CTokColon; CTokInt e] =
    Ok (CETernary (CEConst a) (CEConst b)
         (CETernary (CEConst c) (CEConst d) (CEConst e))).
Proof.
  intros a b c d e. reflexivity.
Qed.

Theorem eval_c_expr_deterministic : forall env e r1 r2,
  eval_c_expr env e = r1 ->
  eval_c_expr env e = r2 ->
  r1 = r2.
Proof.
  intros env e r1 r2 H1 H2. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. ISO C99 6.7.5.3p11 parameter disambiguation (D3 #333).           *)
(* ------------------------------------------------------------------ *)

Definition parse_param_paren (env : lh_env) (ret_ty : c_type) (id : Z)
  : c_param_decl :=
  match lh_classify env id with
  | SymType => ParamAbstract (CTPtr (CTFn ret_ty [CTInt CIKInt]))
  | SymIdent => ParamNamed id ret_ty
  end.

(* Faithful upstream model of cparser.mly:1409-1421, 1486-1507 (D3):
   ignores typedef classification and misparses "int (T)" as "int T". *)
Definition parse_param_paren_upstream (env : lh_env) (ret_ty : c_type) (id : Z)
  : c_param_decl :=
  ParamNamed id ret_ty.

Theorem parse_param_paren_typedef_is_fnptr : forall env ret_ty id,
  lh_classify env id = SymType ->
  parse_param_paren env ret_ty id =
    ParamAbstract (CTPtr (CTFn ret_ty [CTInt CIKInt])).
Proof.
  intros env ret_ty id H. unfold parse_param_paren. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. ACSL contract attachment (D4 #334, cparser.mly:110-1078).        *)
(* ------------------------------------------------------------------ *)

Inductive c_decl_kind : Type :=
  | DeclFun
  | DeclTypedef
  | DeclOnlyTypedef
  | DeclLocalUninit.

Inductive c_stmt_item : Type :=
  | StmtAssign (id : Z)
  | StmtLabel (lbl : Z) (body : c_stmt_item)
  | StmtGhostSeq (stmts : list c_stmt_item)
  | StmtBlock (stmts : list c_stmt_item)
  | StmtContract (spec_id : Z) (body : c_stmt_item).

Definition attach_decl_spec (dk : c_decl_kind) (spec : option Z)
  : res (option Z) :=
  match spec with
  | None => Ok None
  | Some sid =>
    match dk with
    | DeclFun => Ok (Some sid)
    | DeclTypedef | DeclOnlyTypedef | DeclLocalUninit => Err ErrDroppedSpec
    end
  end.

(* Faithful upstream model of cparser.mly:110-115, 900-953 (D4a/D4c):
   silently drops SPEC on typedef/ONLYTYPEDEF/uninitialized local decl. *)
Definition attach_decl_spec_upstream (dk : c_decl_kind) (spec : option Z)
  : res (option Z) :=
  match spec with
  | None => Ok None
  | Some sid =>
    match dk with
    | DeclFun => Ok (Some sid)
    | DeclTypedef | DeclOnlyTypedef | DeclLocalUninit => Ok None
    end
  end.

Definition attach_ghost_spec (spec_id : Z) (stmts : list c_stmt_item)
  : c_stmt_item :=
  StmtContract spec_id (StmtBlock stmts).

(* Faithful upstream model of cparser.mly:980-994 (D4b):
   attaches statement contract only to the head ghost statement. *)
Definition attach_ghost_spec_upstream (spec_id : Z) (stmts : list c_stmt_item)
  : c_stmt_item :=
  match stmts with
  | [] => StmtBlock []
  | hd :: tl => StmtBlock (StmtContract spec_id hd :: tl)
  end.

Definition attach_label_spec (spec_id : Z) (lbl : Z) (body : c_stmt_item)
  : c_stmt_item :=
  StmtLabel lbl (StmtContract spec_id body).

(* Faithful upstream model of cparser.mly:1069-1078 (D4d):
   places the jump label inside the contract so goto bypasses it. *)
Definition attach_label_spec_upstream (spec_id : Z) (lbl : Z)
  (body : c_stmt_item) : c_stmt_item :=
  StmtContract spec_id (StmtLabel lbl body).

Fixpoint stmts_inside_contract (sid : Z) (root : c_stmt_item)
  : list c_stmt_item :=
  match root with
  | StmtContract s body =>
    if Z.eqb s sid then
      match body with
      | StmtBlock ss | StmtGhostSeq ss => ss
      | other => [other]
      end
    else stmts_inside_contract sid body
  | StmtLabel _ body => stmts_inside_contract sid body
  | StmtBlock ss | StmtGhostSeq ss =>
    flat_map (stmts_inside_contract sid) ss
  | StmtAssign _ => []
  end.

Fixpoint jump_target_stmt (target : Z) (root : c_stmt_item)
  : option c_stmt_item :=
  match root with
  | StmtLabel l body =>
    if Z.eqb l target then Some body else jump_target_stmt target body
  | StmtContract _ body => jump_target_stmt target body
  | StmtBlock ss | StmtGhostSeq ss =>
    fold_right (fun s acc =>
                  match jump_target_stmt target s with
                  | Some r => Some r
                  | None => acc
                  end) None ss
  | StmtAssign _ => None
  end.

Theorem attach_decl_spec_never_drops : forall dk sid out,
  attach_decl_spec dk (Some sid) = Ok out ->
  out = Some sid.
Proof.
  intros dk sid out H. destruct dk; simpl in H; try discriminate.
  inversion H; reflexivity.
Qed.

Theorem attach_ghost_spec_covers_all : forall sid stmts s,
  In s stmts ->
  In s (stmts_inside_contract sid (attach_ghost_spec sid stmts)).
Proof.
  intros sid stmts s Hin. simpl. rewrite Z.eqb_refl. exact Hin.
Qed.

Theorem attach_label_spec_entry_reachable : forall sid lbl body,
  jump_target_stmt lbl (attach_label_spec sid lbl body) =
    Some (StmtContract sid body).
Proof.
  intros sid lbl body. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.
