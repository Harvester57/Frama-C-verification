(* LogicParserCore.v -- Stage 45 (Parser_core).

   Verified core of Frama-C's ACSL parser (logic_parser.mly, defects D10 #340
   and D11 #341):
   1. Monotone chained relational operator desugaring (logic_parser.mly:100-114,
      456-508).
   2. Full ACSL 1.22 expression precedence & associativity parser and evaluator,
      preserving unary '+' (C99 6.5.3.3p1 integer promotion in sizeof(+c)),
      paired with the upstream model erasing unary '+' (D11a, #341).
   3. Separate-behavior loop assigns/allocates merging
      (concat_loop_assigns_alloc) vs. upstream single-list bug (D10a, #340).
   4. Extension-aware contract classification preserving non-extension clauses
      vs. upstream Unknown_ext contract drop (D10b, #340).
   5. Quote-safe ACSL string label escaping (vs. upstream '\3' corruption, D11b)
      and polymorphic inductive type-variable scoping (vs. upstream premature
      scope exit, D11c, #341). *)

From Stdlib Require Import ZArith Bool List Lia.
From ParserVerified Require Import ParserTypes.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================== *)
(* 1. Chained relational operator desugaring                           *)
(*    (logic_parser.mly:100-114, 456-508)                              *)
(* ================================================================== *)

Inductive rel_sense : Type :=
  | RSNone
  | RSLt
  | RSGt
  | RSEq.

Definition step_rel_sense (cur : rel_sense) (r : acsl_rel) : option rel_sense :=
  match r with
  | ARLt | ARLe =>
      match cur with
      | RSNone | RSEq | RSLt => Some RSLt
      | RSGt => None
      end
  | ARGt | ARGe =>
      match cur with
      | RSNone | RSEq | RSGt => Some RSGt
      | RSLt => None
      end
  | AREq =>
      match cur with
      | RSNone => Some RSEq
      | RSEq => Some RSEq
      | RSLt => Some RSLt
      | RSGt => Some RSGt
      end
  | ARNe => None
  end.

Fixpoint desugar_rel_chain_go
  (acc prev : acsl_expr) (sense : rel_sense)
  (rest : list (acsl_rel * acsl_expr)) : res acsl_expr :=
  match rest with
  | [] => Ok acc
  | (r, next) :: tl =>
      match step_rel_sense sense r with
      | None => Err ErrInconsistentRelChain
      | Some sense' =>
          desugar_rel_chain_go
            (AEBinop ABLAnd acc (AERel r prev next))
            next sense' tl
      end
  end.

Definition desugar_rel_chain
  (first : acsl_expr) (steps : list (acsl_rel * acsl_expr)) : res acsl_expr :=
  match steps with
  | [] => Ok first
  | [(r, e1)] => Ok (AERel r first e1)
  | (r1, e1) :: tl =>
      match step_rel_sense RSNone r1 with
      | None => Err ErrInconsistentRelChain
      | Some s1 => desugar_rel_chain_go (AERel r1 first e1) e1 s1 tl
      end
  end.

(* ================================================================== *)
(* 2. ACSL 1.22 expression precedence/associativity parser, evaluator, *)
(*    and C99 unary '+' integer promotion (D11a, #341)                 *)
(* ================================================================== *)

(* Verified vs. upstream unary '+' constructor (logic_parser.mly:607). *)
Definition mk_unary_plus (e : acsl_expr) : acsl_expr :=
  AEUnop AUPlus e.

Definition mk_unary_plus_upstream (e : acsl_expr) : acsl_expr :=
  e.

Definition pstate : Type := res (acsl_expr * list acsl_tok).

Definition match_mul_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokStar => Some ABMul
  | ATokSlash => Some ABDiv
  | ATokPercent => Some ABMod
  | _ => None
  end.

Definition match_add_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokPlus => Some ABAdd
  | ATokMinus => Some ABSub
  | _ => None
  end.

Definition match_rel_op (t : acsl_tok) : option acsl_rel :=
  match t with
  | ATokLt => Some ARLt
  | ATokLe => Some ARLe
  | ATokGt => Some ARGt
  | ATokGe => Some ARGe
  | ATokEqEq => Some AREq
  | ATokNe => Some ARNe
  | _ => None
  end.

Definition match_land_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokAmpAmp => Some ABLAnd
  | _ => None
  end.

Definition match_lxor_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokHatHat => Some ABLXor
  | _ => None
  end.

Definition match_lor_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokPipePipe => Some ABLOr
  | _ => None
  end.

Definition match_iff_op (t : acsl_tok) : option acsl_binop :=
  match t with
  | ATokIff => Some ABIff
  | _ => None
  end.

Definition parse_primary
  (parse_top : list acsl_tok -> pstate)
  (toks : list acsl_tok) : pstate :=
  match toks with
  | ATokInt v :: rest => Ok (AEInt v, rest)
  | ATokIdent id :: rest => Ok (AEVar id, rest)
  | ATokLParen :: rest =>
      match parse_top rest with
      | Err err => Err err
      | Ok (e, ATokRParen :: rest') => Ok (e, rest')
      | Ok (_, _) => Err ErrUnexpectedToken
      end
  | [] | ATokEOF :: _ => Err ErrUnexpectedEOF
  | _ => Err ErrUnexpectedToken
  end.

Fixpoint parse_unary
  (mk_uplus : acsl_expr -> acsl_expr)
  (fuel : nat)
  (parse_top : list acsl_tok -> pstate)
  (toks : list acsl_tok) : pstate :=
  match toks with
  | ATokPlus :: rest =>
      match fuel with
      | O => Err ErrSyntax
      | S fuel' =>
          match parse_unary mk_uplus fuel' parse_top rest with
          | Err err => Err err
          | Ok (e, rest') => Ok (mk_uplus e, rest')
          end
      end
  | ATokMinus :: rest =>
      match fuel with
      | O => Err ErrSyntax
      | S fuel' =>
          match parse_unary mk_uplus fuel' parse_top rest with
          | Err err => Err err
          | Ok (e, rest') => Ok (AEUnop AUMinus e, rest')
          end
      end
  | ATokBang :: rest =>
      match fuel with
      | O => Err ErrSyntax
      | S fuel' =>
          match parse_unary mk_uplus fuel' parse_top rest with
          | Err err => Err err
          | Ok (e, rest') => Ok (AEUnop AUNot e, rest')
          end
      end
  | ATokTilde :: rest =>
      match fuel with
      | O => Err ErrSyntax
      | S fuel' =>
          match parse_unary mk_uplus fuel' parse_top rest with
          | Err err => Err err
          | Ok (e, rest') => Ok (AEUnop AUBNot e, rest')
          end
      end
  | _ => parse_primary parse_top toks
  end.

Fixpoint parse_lassoc_loop
  (fuel : nat)
  (match_op : acsl_tok -> option acsl_binop)
  (parse_rhs : list acsl_tok -> pstate)
  (lhs : acsl_expr)
  (toks : list acsl_tok) : pstate :=
  match toks with
  | [] => Ok (lhs, [])
  | t :: rest =>
      match match_op t with
      | None => Ok (lhs, toks)
      | Some op =>
          match fuel with
          | O => Err ErrSyntax
          | S fuel' =>
              match parse_rhs rest with
              | Err err => Err err
              | Ok (rhs, rest') =>
                  parse_lassoc_loop fuel' match_op parse_rhs
                    (AEBinop op lhs rhs) rest'
              end
          end
      end
  end.

Fixpoint parse_rel_steps
  (fuel : nat)
  (parse_add : list acsl_tok -> pstate)
  (toks : list acsl_tok) : res (list (acsl_rel * acsl_expr) * list acsl_tok) :=
  match toks with
  | [] => Ok ([], [])
  | t :: rest =>
      match match_rel_op t with
      | None => Ok ([], toks)
      | Some r =>
          match fuel with
          | O => Err ErrSyntax
          | S fuel' =>
              match parse_add rest with
              | Err err => Err err
              | Ok (rhs, rest') =>
                  match parse_rel_steps fuel' parse_add rest' with
                  | Err err => Err err
                  | Ok (steps, rest'') => Ok ((r, rhs) :: steps, rest'')
                  end
              end
          end
      end
  end.

Fixpoint parse_imp
  (fuel : nat)
  (parse_lor : list acsl_tok -> pstate)
  (toks : list acsl_tok) : pstate :=
  match parse_lor toks with
  | Err err => Err err
  | Ok (lhs, rest) =>
      match rest with
      | ATokImp :: rest' =>
          match fuel with
          | O => Err ErrSyntax
          | S fuel' =>
              match parse_imp fuel' parse_lor rest' with
              | Err err => Err err
              | Ok (rhs, rest'') => Ok (AEBinop ABImp lhs rhs, rest'')
              end
          end
      | _ => Ok (lhs, rest)
      end
  end.

Definition parse_ternary
  (parse_top : list acsl_tok -> pstate)
  (parse_iff : list acsl_tok -> pstate)
  (toks : list acsl_tok) : pstate :=
  match parse_iff toks with
  | Err err => Err err
  | Ok (cond, rest) =>
      match rest with
      | ATokQMark :: rest1 =>
          match parse_top rest1 with
          | Err err => Err err
          | Ok (tbr, ATokColon :: rest2) =>
              match parse_top rest2 with
              | Err err => Err err
              | Ok (fbr, rest3) => Ok (AEIte cond tbr fbr, rest3)
              end
          | Ok (_, _) => Err ErrUnexpectedToken
          end
      | _ => Ok (cond, rest)
      end
  end.

(* Full ACSL 1.22 expression parser (lowest to highest precedence):
   1. Binders: \forall v; e, \exists v; e, \let v : rhs; body (or ==)
   2. Ternary: c ? t : f (right-assoc)
   3. Equivalence: <==> (left-assoc)
   4. Implication: ==> (right-assoc)
   5. Logical OR: || (left-assoc)
   6. Logical XOR: ^^ (left-assoc)
   7. Logical AND: && (left-assoc)
   8. Chained relations: <, <=, >, >=, ==, != (via desugar_rel_chain)
   9. Additive: +, - (left-assoc)
   10. Multiplicative: *, /, % (left-assoc)
   11. Unary: +, -, !, ~ (right-assoc)
   12. Primary: int, ident, ( expr ) *)
Fixpoint parse_top_f
  (mk_uplus : acsl_expr -> acsl_expr)
  (fuel : nat)
  (toks : list acsl_tok) : pstate :=
  match fuel with
  | O => Err ErrSyntax
  | S fuel' =>
      let rec_top := parse_top_f mk_uplus fuel' in
      let p_un := parse_unary mk_uplus fuel' rec_top in
      let p_mul ts :=
        match p_un ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_mul_op p_un e r
        end in
      let p_add ts :=
        match p_mul ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_add_op p_mul e r
        end in
      let p_rel ts :=
        match p_add ts with
        | Err e => Err e
        | Ok (first, r) =>
            match parse_rel_steps fuel' p_add r with
            | Err e => Err e
            | Ok (steps, r') =>
                match desugar_rel_chain first steps with
                | Err e => Err e
                | Ok e => Ok (e, r')
                end
            end
        end in
      let p_land ts :=
        match p_rel ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_land_op p_rel e r
        end in
      let p_lxor ts :=
        match p_land ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_lxor_op p_land e r
        end in
      let p_lor ts :=
        match p_lxor ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_lor_op p_lxor e r
        end in
      let p_imp := parse_imp fuel' p_lor in
      let p_iff ts :=
        match p_imp ts with
        | Err e => Err e
        | Ok (e, r) => parse_lassoc_loop fuel' match_iff_op p_imp e r
        end in
      let p_tern := parse_ternary rec_top p_iff in
      match toks with
      | ATokForall :: ATokIdent v :: ATokSemi :: rest =>
          match rec_top rest with
          | Err e => Err e
          | Ok (body, rest') => Ok (AEForall v body, rest')
          end
      | ATokForall :: ATokIdent _ :: ATokIdent v :: ATokSemi :: rest =>
          match rec_top rest with
          | Err e => Err e
          | Ok (body, rest') => Ok (AEForall v body, rest')
          end
      | ATokForall :: _ => Err ErrUnexpectedToken
      | ATokExists :: ATokIdent v :: ATokSemi :: rest =>
          match rec_top rest with
          | Err e => Err e
          | Ok (body, rest') => Ok (AEExists v body, rest')
          end
      | ATokExists :: ATokIdent _ :: ATokIdent v :: ATokSemi :: rest =>
          match rec_top rest with
          | Err e => Err e
          | Ok (body, rest') => Ok (AEExists v body, rest')
          end
      | ATokExists :: _ => Err ErrUnexpectedToken
      | ATokLet :: ATokIdent v :: ATokColon :: rest
      | ATokLet :: ATokIdent v :: ATokEqEq :: rest =>
          match rec_top rest with
          | Err e => Err e
          | Ok (rhs, ATokSemi :: rest1) =>
              match rec_top rest1 with
              | Err e => Err e
              | Ok (body, rest2) => Ok (AELet v rhs body, rest2)
              end
          | Ok (_, _) => Err ErrUnexpectedToken
          end
      | ATokLet :: _ => Err ErrUnexpectedToken
      | _ => p_tern toks
      end
  end.

Definition parse_acsl_expr_with
  (mk_uplus : acsl_expr -> acsl_expr) (toks : list acsl_tok) : res acsl_expr :=
  match toks with
  | [] | [ATokEOF] => Err ErrUnexpectedEOF
  | _ =>
      match parse_top_f mk_uplus (S (length toks)) toks with
      | Err e => Err e
      | Ok (e, []) => Ok e
      | Ok (e, [ATokEOF]) => Ok e
      | Ok (_, _ :: _) => Err ErrUnexpectedToken
      end
  end.

Definition parse_acsl_expr (toks : list acsl_tok) : res acsl_expr :=
  parse_acsl_expr_with mk_unary_plus toks.

Definition parse_acsl_unary_plus_upstream (toks : list acsl_tok) : res acsl_expr :=
  parse_acsl_expr_with mk_unary_plus_upstream toks.

(* C99 LP64 integer sizes and C99 6.5.3.3p1 integer promotions. *)
Definition c_int_kind_sizeof (ik : c_int_kind) : Z :=
  match ik with
  | CIKChar | CIKUChar => 1
  | CIKInt | CIKUInt => 4
  | CIKLong | CIKULong => 8
  end.

Definition c_int_promote (ik : c_int_kind) : c_int_kind :=
  match ik with
  | CIKChar | CIKUChar => CIKInt
  | _ => ik
  end.

Definition c_int_rank (ik : c_int_kind) : Z :=
  match ik with
  | CIKChar => 0
  | CIKUChar => 1
  | CIKInt => 2
  | CIKUInt => 3
  | CIKLong => 4
  | CIKULong => 5
  end.

Definition c_usual_arith_conv (k1 k2 : c_int_kind) : c_int_kind :=
  let p1 := c_int_promote k1 in
  let p2 := c_int_promote k2 in
  if Z.leb (c_int_rank p1) (c_int_rank p2) then p2 else p1.

Fixpoint acsl_expr_type (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : c_int_kind :=
  match e with
  | AEInt _ => CIKInt
  | AEVar id => ty_of_var id
  | AEUnop AUPlus e1 => c_int_promote (acsl_expr_type ty_of_var e1)
  | AEUnop AUMinus e1 => c_int_promote (acsl_expr_type ty_of_var e1)
  | AEUnop AUBNot e1 => c_int_promote (acsl_expr_type ty_of_var e1)
  | AEUnop AUNot _ => CIKInt
  | AEBinop op e1 e2 =>
      match op with
      | ABLAnd | ABLXor | ABLOr | ABImp | ABIff => CIKInt
      | ABShl | ABShr => c_int_promote (acsl_expr_type ty_of_var e1)
      | ABAdd | ABSub | ABMul | ABDiv | ABMod
      | ABBitAnd | ABBitXor | ABBitOr =>
          c_usual_arith_conv
            (acsl_expr_type ty_of_var e1)
            (acsl_expr_type ty_of_var e2)
      end
  | AERel _ _ _ => CIKInt
  | AEIte _ t f =>
      c_usual_arith_conv
        (acsl_expr_type ty_of_var t)
        (acsl_expr_type ty_of_var f)
  | AESizeof _ => CIKULong
  | AEForall _ _ | AEExists _ _ => CIKInt
  | AELet _ _ body => acsl_expr_type ty_of_var body
  end.

Definition acsl_sizeof_expr (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : Z :=
  c_int_kind_sizeof (acsl_expr_type ty_of_var e).

Fixpoint erase_unary_plus (e : acsl_expr) : acsl_expr :=
  match e with
  | AEInt v => AEInt v
  | AEVar id => AEVar id
  | AEUnop AUPlus e1 => erase_unary_plus e1
  | AEUnop op e1 => AEUnop op (erase_unary_plus e1)
  | AEBinop op e1 e2 => AEBinop op (erase_unary_plus e1) (erase_unary_plus e2)
  | AERel r e1 e2 => AERel r (erase_unary_plus e1) (erase_unary_plus e2)
  | AEIte c t f =>
      AEIte (erase_unary_plus c) (erase_unary_plus t) (erase_unary_plus f)
  | AESizeof e1 => AESizeof (erase_unary_plus e1)
  | AEForall v b => AEForall v (erase_unary_plus b)
  | AEExists v b => AEExists v (erase_unary_plus b)
  | AELet v rhs b => AELet v (erase_unary_plus rhs) (erase_unary_plus b)
  end.

Definition acsl_sizeof_expr_upstream
  (ty_of_var : Z -> c_int_kind) (e : acsl_expr) : Z :=
  acsl_sizeof_expr ty_of_var (erase_unary_plus e).

(* Total computational ACSL expression evaluator. *)
Definition z_to_bool (v : Z) : bool := negb (Z.eqb v 0).
Definition bool_to_z (b : bool) : Z := if b then 1 else 0.

Definition eval_acsl_rel (r : acsl_rel) (v1 v2 : Z) : Z :=
  match r with
  | ARLt => bool_to_z (Z.ltb v1 v2)
  | ARLe => bool_to_z (Z.leb v1 v2)
  | ARGt => bool_to_z (Z.gtb v1 v2)
  | ARGe => bool_to_z (Z.geb v1 v2)
  | AREq => bool_to_z (Z.eqb v1 v2)
  | ARNe => bool_to_z (negb (Z.eqb v1 v2))
  end.

Definition eval_acsl_unop (op : acsl_unop) (v : Z) : Z :=
  match op with
  | AUPlus => v
  | AUMinus => -v
  | AUNot => bool_to_z (Z.eqb v 0)
  | AUBNot => Z.lnot v
  end.

Definition eval_acsl_binop (op : acsl_binop) (v1 v2 : Z) : option Z :=
  match op with
  | ABAdd => Some (v1 + v2)
  | ABSub => Some (v1 - v2)
  | ABMul => Some (v1 * v2)
  | ABDiv => if Z.eqb v2 0 then None else Some (Z.quot v1 v2)
  | ABMod => if Z.eqb v2 0 then None else Some (Z.rem v1 v2)
  | ABShl => if Z.ltb v2 0 then None else Some (Z.shiftl v1 v2)
  | ABShr => if Z.ltb v2 0 then None else Some (Z.shiftr v1 v2)
  | ABBitAnd => Some (Z.land v1 v2)
  | ABBitXor => Some (Z.lxor v1 v2)
  | ABBitOr => Some (Z.lor v1 v2)
  | ABLAnd => Some (bool_to_z (z_to_bool v1 && z_to_bool v2))
  | ABLXor => Some (bool_to_z (xorb (z_to_bool v1) (z_to_bool v2)))
  | ABLOr => Some (bool_to_z (z_to_bool v1 || z_to_bool v2))
  | ABImp => Some (bool_to_z (implb (z_to_bool v1) (z_to_bool v2)))
  | ABIff => Some (bool_to_z (Bool.eqb (z_to_bool v1) (z_to_bool v2)))
  end.

Fixpoint eval_acsl_expr (env : Z -> Z) (e : acsl_expr) : option Z :=
  match e with
  | AEInt v => Some v
  | AEVar id => Some (env id)
  | AEUnop op e1 =>
      match eval_acsl_expr env e1 with
      | Some v => Some (eval_acsl_unop op v)
      | None => None
      end
  | AEBinop op e1 e2 =>
      match eval_acsl_expr env e1, eval_acsl_expr env e2 with
      | Some v1, Some v2 => eval_acsl_binop op v1 v2
      | _, _ => None
      end
  | AERel r e1 e2 =>
      match eval_acsl_expr env e1, eval_acsl_expr env e2 with
      | Some v1, Some v2 => Some (eval_acsl_rel r v1 v2)
      | _, _ => None
      end
  | AEIte c t f =>
      match eval_acsl_expr env c with
      | Some vc =>
          if z_to_bool vc then eval_acsl_expr env t else eval_acsl_expr env f
      | None => None
      end
  | AESizeof e1 => Some (acsl_sizeof_expr (fun _ => CIKInt) e1)
  | AELet v rhs body =>
      match eval_acsl_expr env rhs with
      | Some vr =>
          eval_acsl_expr (fun x => if Z.eqb x v then vr else env x) body
      | None => None
      end
  | AEForall _ _ | AEExists _ _ => None
  end.

(* ---- Theorems for Sections 1 and 2 ---- *)

Theorem acsl_prec_and_over_or :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokPipePipe; ATokIdent b; ATokAmpAmp; ATokIdent c] =
    Ok (AEBinop ABLOr (AEVar a) (AEBinop ABLAnd (AEVar b) (AEVar c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem acsl_prec_and_over_or_left :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokAmpAmp; ATokIdent b; ATokPipePipe; ATokIdent c] =
    Ok (AEBinop ABLOr (AEBinop ABLAnd (AEVar a) (AEVar b)) (AEVar c)).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem acsl_assoc_imp_right :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokImp; ATokIdent b; ATokImp; ATokIdent c] =
    Ok (AEBinop ABImp (AEVar a) (AEBinop ABImp (AEVar b) (AEVar c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem acsl_assoc_iff_left :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokIff; ATokIdent b; ATokIff; ATokIdent c] =
    Ok (AEBinop ABIff (AEBinop ABIff (AEVar a) (AEVar b)) (AEVar c)).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem acsl_prec_rel_over_and :
  forall a b c d,
    parse_acsl_expr
      [ATokIdent a; ATokLt; ATokIdent b;
       ATokAmpAmp;
       ATokIdent c; ATokLe; ATokIdent d] =
    Ok (AEBinop ABLAnd
          (AERel ARLt (AEVar a) (AEVar b))
          (AERel ARLe (AEVar c) (AEVar d))).
Proof.
  intros a b c d. reflexivity.
Qed.

Theorem acsl_prec_mul_over_add :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokPlus; ATokIdent b; ATokStar; ATokIdent c] =
    Ok (AEBinop ABAdd (AEVar a) (AEBinop ABMul (AEVar b) (AEVar c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem acsl_assoc_ternary_right :
  forall a b c d e,
    parse_acsl_expr
      [ATokIdent a; ATokQMark; ATokIdent b; ATokColon;
       ATokIdent c; ATokQMark; ATokIdent d; ATokColon; ATokIdent e] =
    Ok (AEIte (AEVar a) (AEVar b) (AEIte (AEVar c) (AEVar d) (AEVar e))).
Proof.
  intros a b c d e. reflexivity.
Qed.

Theorem acsl_unary_plus_promotes_char_sizeof :
  forall ty_of_var c e,
    ty_of_var c = CIKChar ->
    parse_acsl_expr [ATokPlus; ATokIdent c] = Ok e ->
    acsl_sizeof_expr ty_of_var e = 4.
Proof.
  intros ty_of_var c e Hty Hparse.
  simpl in Hparse. inversion Hparse; subst.
  unfold acsl_sizeof_expr. simpl. rewrite Hty. reflexivity.
Qed.

Theorem acsl_unary_plus_upstream_erases_promotion :
  forall ty_of_var c e,
    ty_of_var c = CIKChar ->
    parse_acsl_unary_plus_upstream [ATokPlus; ATokIdent c] = Ok e ->
    acsl_sizeof_expr ty_of_var e = 1.
Proof.
  intros ty_of_var c e Hty Hparse.
  simpl in Hparse. inversion Hparse; subst.
  unfold acsl_sizeof_expr. simpl. rewrite Hty. reflexivity.
Qed.

Theorem acsl_sizeof_expr_upstream_erases_uplus :
  forall ty_of_var c,
    ty_of_var c = CIKChar ->
    acsl_sizeof_expr ty_of_var (mk_unary_plus (AEVar c)) = 4 /\
    acsl_sizeof_expr_upstream ty_of_var (mk_unary_plus (AEVar c)) = 1.
Proof.
  intros ty_of_var c Hty.
  unfold acsl_sizeof_expr_upstream, acsl_sizeof_expr, mk_unary_plus.
  simpl. rewrite Hty. split; reflexivity.
Qed.

Theorem desugar_rel_chain_monotone_lt_sound :
  forall env a b c e,
    desugar_rel_chain a [(ARLt, b); (ARLe, c)] = Ok e ->
    eval_acsl_expr env e =
    eval_acsl_expr env (AEBinop ABLAnd (AERel ARLt a b) (AERel ARLe b c)).
Proof.
  intros env a b c e Hdes.
  simpl in Hdes. inversion Hdes; subst. reflexivity.
Qed.

Theorem desugar_rel_chain_monotone_lt_eval_vars :
  forall env a b c e,
    desugar_rel_chain (AEVar a) [(ARLt, AEVar b); (ARLe, AEVar c)] = Ok e ->
    eval_acsl_expr env e =
    Some (bool_to_z (Z.ltb (env a) (env b) && Z.leb (env b) (env c))).
Proof.
  intros env a b c e Hdes.
  simpl in Hdes. inversion Hdes; subst.
  simpl.
  destruct (Z.ltb (env a) (env b)); destruct (Z.leb (env b) (env c));
    reflexivity.
Qed.

Theorem desugar_rel_chain_rejects_mixed_lt_gt :
  forall a b c,
    desugar_rel_chain a [(ARLt, b); (ARGt, c)] = Err ErrInconsistentRelChain.
Proof.
  intros a b c. reflexivity.
Qed.

Theorem desugar_rel_chain_rejects_eq_ne :
  forall a b c,
    desugar_rel_chain a [(AREq, b); (ARNe, c)] = Err ErrInconsistentRelChain.
Proof.
  intros a b c. reflexivity.
Qed.

Theorem desugar_rel_chain_rejects_ne_ne :
  forall a b c,
    desugar_rel_chain a [(ARNe, b); (ARNe, c)] = Err ErrInconsistentRelChain.
Proof.
  intros a b c. reflexivity.
Qed.

Theorem desugar_rel_chain_rejects_lt_eq_gt :
  forall a b c d,
    desugar_rel_chain a [(ARLt, b); (AREq, c); (ARGt, d)] =
    Err ErrInconsistentRelChain.
Proof.
  intros a b c d. reflexivity.
Qed.

Theorem desugar_rel_chain_single_ne_ok :
  forall a b,
    desugar_rel_chain a [(ARNe, b)] = Ok (AERel ARNe a b).
Proof.
  intros a b. reflexivity.
Qed.

Theorem parse_acsl_expr_rel_chain_lt_le :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokLt; ATokIdent b; ATokLe; ATokIdent c] =
    Ok (AEBinop ABLAnd
          (AERel ARLt (AEVar a) (AEVar b))
          (AERel ARLe (AEVar b) (AEVar c))).
Proof.
  intros a b c. reflexivity.
Qed.

Theorem parse_acsl_expr_rejects_mixed_rel_chain :
  forall a b c,
    parse_acsl_expr
      [ATokIdent a; ATokLt; ATokIdent b; ATokGt; ATokIdent c] =
    Err ErrInconsistentRelChain.
Proof.
  intros a b c. reflexivity.
Qed.

(* ================================================================== *)
(* 3. concat_loop_assigns_alloc (logic_parser.mly:213-270, D10a #340)  *)
(* ================================================================== *)

Definition z_inter (xs ys : list Z) : list Z :=
  filter (fun x => z_mem x ys) xs.

Definition z_diff (xs ys : list Z) : list Z :=
  filter (fun x => negb (z_mem x ys)) xs.

Lemma z_mem_filter : forall f x xs,
  z_mem x (filter f xs) = true <-> z_mem x xs = true /\ f x = true.
Proof.
  intros f x xs. rewrite !z_mem_iff. rewrite filter_In. tauto.
Qed.

Lemma z_mem_inter : forall x xs ys,
  z_mem x (z_inter xs ys) = true <-> z_mem x xs = true /\ z_mem x ys = true.
Proof.
  intros x xs ys. unfold z_inter. apply z_mem_filter.
Qed.

Lemma z_mem_diff : forall x xs ys,
  z_mem x (z_diff xs ys) = true <-> z_mem x xs = true /\ z_mem x ys = false.
Proof.
  intros x xs ys. unfold z_diff. rewrite z_mem_filter.
  rewrite negb_true_iff. tauto.
Qed.

Definition has_loop_assigns_for (b : Z) (annots : list loop_annot) : bool :=
  existsb (fun la =>
    match la_kind la with
    | LCAssigns _ => z_mem b (la_bhvs la)
    | _ => false
    end) annots.

Definition has_loop_alloc_for (b : Z) (annots : list loop_annot) : bool :=
  existsb (fun la =>
    match la_kind la with
    | LCAllocates _ => z_mem b (la_bhvs la)
    | _ => false
    end) annots.

Lemma has_loop_assigns_for_app : forall b l1 l2,
  has_loop_assigns_for b (l1 ++ l2) =
  has_loop_assigns_for b l1 || has_loop_assigns_for b l2.
Proof.
  intros b l1 l2. unfold has_loop_assigns_for. apply existsb_app.
Qed.

Lemma has_loop_alloc_for_app : forall b l1 l2,
  has_loop_alloc_for b (l1 ++ l2) =
  has_loop_alloc_for b l1 || has_loop_alloc_for b l2.
Proof.
  intros b l1 l2. unfold has_loop_alloc_for. apply existsb_app.
Qed.

Definition mk_opt_loop_annot
  (bhvs : list Z) (k : loop_clause_kind) : list loop_annot :=
  match bhvs with
  | [] => []
  | _ => [mkLoopAnnot bhvs k]
  end.

Lemma has_loop_assigns_for_opt_assigns : forall b bhvs locs,
  has_loop_assigns_for b (mk_opt_loop_annot bhvs (LCAssigns locs)) = z_mem b bhvs.
Proof.
  intros b [| h t] locs; simpl; [reflexivity | rewrite orb_false_r; reflexivity].
Qed.

Lemma has_loop_alloc_for_opt_alloc : forall b bhvs locs,
  has_loop_alloc_for b (mk_opt_loop_annot bhvs (LCAllocates locs)) = z_mem b bhvs.
Proof.
  intros b [| h t] locs; simpl; [reflexivity | rewrite orb_false_r; reflexivity].
Qed.

(* Verified merge: tracks SEPARATE remaining behavior lists rem_a and rem_fa. *)
Fixpoint merge_loop_annots_verified
  (rem_a rem_fa : list Z)
  (a2 fa2 : option (list Z))
  (annots : list loop_annot)
  : list loop_annot * list Z * list Z :=
  match annots with
  | [] => ([], rem_a, rem_fa)
  | la :: tl =>
      match la_kind la, a2, fa2 with
      | LCAssigns locs1, Some locs2, _ =>
          let common := z_inter (la_bhvs la) rem_a in
          let only1 := z_diff (la_bhvs la) rem_a in
          let rem_a' := z_diff rem_a (la_bhvs la) in
          let '(tl', final_a, final_fa) :=
            merge_loop_annots_verified rem_a' rem_fa a2 fa2 tl in
          (mk_opt_loop_annot common (LCAssigns (locs1 ++ locs2))
             ++ mk_opt_loop_annot only1 (LCAssigns locs1) ++ tl',
           final_a, final_fa)
      | LCAllocates flocs1, _, Some flocs2 =>
          let common := z_inter (la_bhvs la) rem_fa in
          let only1 := z_diff (la_bhvs la) rem_fa in
          let rem_fa' := z_diff rem_fa (la_bhvs la) in
          let '(tl', final_a, final_fa) :=
            merge_loop_annots_verified rem_a rem_fa' a2 fa2 tl in
          (mk_opt_loop_annot common (LCAllocates (flocs1 ++ flocs2))
             ++ mk_opt_loop_annot only1 (LCAllocates flocs1) ++ tl',
           final_a, final_fa)
      | _, _, _ =>
          let '(tl', final_a, final_fa) :=
            merge_loop_annots_verified rem_a rem_fa a2 fa2 tl in
          (la :: tl', final_a, final_fa)
      end
  end.

Definition concat_loop_assigns_alloc
  (bhvs2 : list Z) (a2 : option (list Z)) (fa2 : option (list Z))
  (annots : list loop_annot) : list loop_annot :=
  let '(merged, rem_a, rem_fa) :=
    merge_loop_annots_verified bhvs2 bhvs2 a2 fa2 annots in
  let tail_a :=
    match a2 with
    | Some locs2 => mk_opt_loop_annot rem_a (LCAssigns locs2)
    | None => []
    end in
  let tail_fa :=
    match fa2 with
    | Some flocs2 => mk_opt_loop_annot rem_fa (LCAllocates flocs2)
    | None => []
    end in
  merged ++ tail_a ++ tail_fa.

(* Upstream model (logic_parser.mly:213-270): threads a SINGLE rem list across
   both LCAssigns and LCAllocates, dropping clauses on overlapping blocks. *)
Fixpoint merge_loop_annots_upstream
  (rem : list Z)
  (a2 fa2 : option (list Z))
  (annots : list loop_annot)
  : list loop_annot * list Z :=
  match annots with
  | [] => ([], rem)
  | la :: tl =>
      match la_kind la, a2, fa2 with
      | LCAssigns locs1, Some locs2, _ =>
          let common := z_inter (la_bhvs la) rem in
          let only1 := z_diff (la_bhvs la) rem in
          let rem' := z_diff rem (la_bhvs la) in
          let '(tl', final_rem) :=
            merge_loop_annots_upstream rem' a2 fa2 tl in
          (mk_opt_loop_annot common (LCAssigns (locs1 ++ locs2))
             ++ mk_opt_loop_annot only1 (LCAssigns locs1) ++ tl',
           final_rem)
      | LCAllocates flocs1, _, Some flocs2 =>
          let common := z_inter (la_bhvs la) rem in
          let only1 := z_diff (la_bhvs la) rem in
          let rem' := z_diff rem (la_bhvs la) in
          let '(tl', final_rem) :=
            merge_loop_annots_upstream rem' a2 fa2 tl in
          (mk_opt_loop_annot common (LCAllocates (flocs1 ++ flocs2))
             ++ mk_opt_loop_annot only1 (LCAllocates flocs1) ++ tl',
           final_rem)
      | _, _, _ =>
          let '(tl', final_rem) :=
            merge_loop_annots_upstream rem a2 fa2 tl in
          (la :: tl', final_rem)
      end
  end.

Definition concat_loop_assigns_alloc_upstream
  (bhvs2 : list Z) (a2 : option (list Z)) (fa2 : option (list Z))
  (annots : list loop_annot) : list loop_annot :=
  let '(merged, rem) :=
    merge_loop_annots_upstream bhvs2 a2 fa2 annots in
  let tail_a :=
    match a2 with
    | Some locs2 => mk_opt_loop_annot rem (LCAssigns locs2)
    | None => []
    end in
  let tail_fa :=
    match fa2 with
    | Some flocs2 => mk_opt_loop_annot rem (LCAllocates flocs2)
    | None => []
    end in
  merged ++ tail_a ++ tail_fa.

Lemma merge_verified_preserves_assigns :
  forall annots rem_a rem_fa a2 fa2 b,
    has_loop_assigns_for b annots = true ->
    has_loop_assigns_for b
      (fst (fst (merge_loop_annots_verified rem_a rem_fa a2 fa2 annots))) = true.
Proof.
  induction annots as [| la tl IH]; intros rem_a rem_fa a2 fa2 b H; simpl in *.
  - discriminate.
  - destruct (la_kind la) as [inv_id | locs1 | flocs1 | var_id] eqn:Hk; simpl in H.
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 fa2 tl) as [[tl' fa] ffa] eqn:E.
      simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa a2 fa2 b) in H.
      rewrite E in H. exact H.
    + apply orb_true_iff in H as [Hhead | Htl]; destruct a2 as [locs2 |].
      * destruct (merge_loop_annots_verified
            (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_assigns_for_app, !has_loop_assigns_for_opt_assigns.
        destruct (z_mem b rem_a) eqn:Hrem.
        -- assert (Hin : z_mem b (z_inter (la_bhvs la) rem_a) = true)
             by (apply z_mem_inter; split; assumption).
           rewrite Hin. reflexivity.
        -- assert (Hin : z_mem b (z_diff (la_bhvs la) rem_a) = true)
             by (apply z_mem_diff; split; assumption).
           rewrite Hin, orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa None fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk, Hhead. reflexivity.
      * destruct (merge_loop_annots_verified
            (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_assigns_for_app.
        apply (IH (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 b) in Htl.
        rewrite E in Htl. simpl in Htl. rewrite Htl, !orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa None fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk. apply (IH rem_a rem_fa None fa2 b) in Htl.
        rewrite E in Htl. simpl in Htl. rewrite Htl, orb_true_r. reflexivity.
    + destruct fa2 as [flocs2 |].
      * destruct (merge_loop_annots_verified
            rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_assigns_for_app.
        apply (IH rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) b) in H.
        rewrite E in H. simpl in H. rewrite H, !orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa a2 None tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa a2 None b) in H.
        rewrite E in H. exact H.
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 fa2 tl) as [[tl' fa] ffa] eqn:E.
      simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa a2 fa2 b) in H.
      rewrite E in H. exact H.
Qed.

Lemma merge_verified_preserves_alloc :
  forall annots rem_a rem_fa a2 fa2 b,
    has_loop_alloc_for b annots = true ->
    has_loop_alloc_for b
      (fst (fst (merge_loop_annots_verified rem_a rem_fa a2 fa2 annots))) = true.
Proof.
  induction annots as [| la tl IH]; intros rem_a rem_fa a2 fa2 b H; simpl in *.
  - discriminate.
  - destruct (la_kind la) as [inv_id | locs1 | flocs1 | var_id] eqn:Hk; simpl in H.
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 fa2 tl) as [[tl' fa] ffa] eqn:E.
      simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa a2 fa2 b) in H.
      rewrite E in H. exact H.
    + destruct a2 as [locs2 |].
      * destruct (merge_loop_annots_verified
            (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_alloc_for_app.
        apply (IH (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 b) in H.
        rewrite E in H. simpl in H. rewrite H, !orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa None fa2 tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa None fa2 b) in H.
        rewrite E in H. exact H.
    + apply orb_true_iff in H as [Hhead | Htl]; destruct fa2 as [flocs2 |].
      * destruct (merge_loop_annots_verified
            rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_alloc_for_app, !has_loop_alloc_for_opt_alloc.
        destruct (z_mem b rem_fa) eqn:Hrem.
        -- assert (Hin : z_mem b (z_inter (la_bhvs la) rem_fa) = true)
             by (apply z_mem_inter; split; assumption).
           rewrite Hin. reflexivity.
        -- assert (Hin : z_mem b (z_diff (la_bhvs la) rem_fa) = true)
             by (apply z_mem_diff; split; assumption).
           rewrite Hin, orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa a2 None tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk, Hhead. reflexivity.
      * destruct (merge_loop_annots_verified
            rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite !has_loop_alloc_for_app.
        apply (IH rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) b) in Htl.
        rewrite E in Htl. simpl in Htl. rewrite Htl, !orb_true_r. reflexivity.
      * destruct (merge_loop_annots_verified rem_a rem_fa a2 None tl)
          as [[tl' fa] ffa] eqn:E.
        simpl. rewrite Hk. apply (IH rem_a rem_fa a2 None b) in Htl.
        rewrite E in Htl. simpl in Htl. rewrite Htl, orb_true_r. reflexivity.
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 fa2 tl) as [[tl' fa] ffa] eqn:E.
      simpl. rewrite Hk. simpl. apply (IH rem_a rem_fa a2 fa2 b) in H.
      rewrite E in H. exact H.
Qed.

Lemma merge_verified_tracks_new_assigns :
  forall annots rem_a rem_fa locs2 fa2 b,
    z_mem b rem_a = true ->
    has_loop_assigns_for b
      (fst (fst (merge_loop_annots_verified rem_a rem_fa (Some locs2) fa2 annots))) = true \/
    z_mem b
      (snd (fst (merge_loop_annots_verified rem_a rem_fa (Some locs2) fa2 annots))) = true.
Proof.
  induction annots as [| la tl IH]; intros rem_a rem_fa locs2 fa2 b Hmem; simpl.
  - right. exact Hmem.
  - destruct (la_kind la) as [inv_id | locs1 | flocs1 | var_id] eqn:Hk.
    + destruct (merge_loop_annots_verified rem_a rem_fa (Some locs2) fa2 tl)
        as [[tl' fa] ffa] eqn:E.
      specialize (IH rem_a rem_fa locs2 fa2 b Hmem). rewrite E in IH. simpl in *.
      rewrite Hk. simpl. exact IH.
    + destruct (merge_loop_annots_verified
          (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) fa2 tl)
        as [[tl' fa] ffa] eqn:E.
      simpl. rewrite !has_loop_assigns_for_app, !has_loop_assigns_for_opt_assigns.
      destruct (z_mem b (la_bhvs la)) eqn:Hla.
      * left. assert (Hin : z_mem b (z_inter (la_bhvs la) rem_a) = true)
          by (apply z_mem_inter; split; assumption).
        rewrite Hin. reflexivity.
      * assert (Hdiff : z_mem b (z_diff rem_a (la_bhvs la)) = true)
          by (apply z_mem_diff; split; assumption).
        specialize (IH (z_diff rem_a (la_bhvs la)) rem_fa locs2 fa2 b Hdiff).
        rewrite E in IH. simpl in IH.
        destruct IH as [Htl | Hrem]; [left; rewrite Htl, !orb_true_r; reflexivity | right; exact Hrem].
    + destruct fa2 as [flocs2 |].
      * destruct (merge_loop_annots_verified
            rem_a (z_diff rem_fa (la_bhvs la)) (Some locs2) (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        specialize (IH rem_a (z_diff rem_fa (la_bhvs la)) locs2 (Some flocs2) b Hmem).
        rewrite E in IH. simpl in *. rewrite !has_loop_assigns_for_app.
        destruct IH as [Htl | Hrem]; [left; rewrite Htl, !orb_true_r; reflexivity | right; exact Hrem].
      * destruct (merge_loop_annots_verified rem_a rem_fa (Some locs2) None tl)
          as [[tl' fa] ffa] eqn:E.
        specialize (IH rem_a rem_fa locs2 None b Hmem).
        rewrite E in IH. simpl in *. rewrite Hk. simpl. exact IH.
    + destruct (merge_loop_annots_verified rem_a rem_fa (Some locs2) fa2 tl)
        as [[tl' fa] ffa] eqn:E.
      specialize (IH rem_a rem_fa locs2 fa2 b Hmem). rewrite E in IH. simpl in *.
      rewrite Hk. simpl. exact IH.
Qed.

Lemma merge_verified_tracks_new_alloc :
  forall annots rem_a rem_fa a2 flocs2 b,
    z_mem b rem_fa = true ->
    has_loop_alloc_for b
      (fst (fst (merge_loop_annots_verified rem_a rem_fa a2 (Some flocs2) annots))) = true \/
    z_mem b
      (snd (merge_loop_annots_verified rem_a rem_fa a2 (Some flocs2) annots)) = true.
Proof.
  induction annots as [| la tl IH]; intros rem_a rem_fa a2 flocs2 b Hmem; simpl.
  - right. exact Hmem.
  - destruct (la_kind la) as [inv_id | locs1 | flocs1 | var_id] eqn:Hk.
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 (Some flocs2) tl)
        as [[tl' fa] ffa] eqn:E.
      specialize (IH rem_a rem_fa a2 flocs2 b Hmem). rewrite E in IH. simpl in *.
      rewrite Hk. simpl. exact IH.
    + destruct a2 as [locs2 |].
      * destruct (merge_loop_annots_verified
            (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        specialize (IH (z_diff rem_a (la_bhvs la)) rem_fa (Some locs2) flocs2 b Hmem).
        rewrite E in IH. simpl in *. rewrite !has_loop_alloc_for_app.
        destruct IH as [Htl | Hrem]; [left; rewrite Htl, !orb_true_r; reflexivity | right; exact Hrem].
      * destruct (merge_loop_annots_verified rem_a rem_fa None (Some flocs2) tl)
          as [[tl' fa] ffa] eqn:E.
        specialize (IH rem_a rem_fa None flocs2 b Hmem).
        rewrite E in IH. simpl in *. rewrite Hk. simpl. exact IH.
    + destruct (merge_loop_annots_verified
          rem_a (z_diff rem_fa (la_bhvs la)) a2 (Some flocs2) tl)
        as [[tl' fa] ffa] eqn:E.
      simpl. rewrite !has_loop_alloc_for_app, !has_loop_alloc_for_opt_alloc.
      destruct (z_mem b (la_bhvs la)) eqn:Hla.
      * left. assert (Hin : z_mem b (z_inter (la_bhvs la) rem_fa) = true)
          by (apply z_mem_inter; split; assumption).
        rewrite Hin. reflexivity.
      * assert (Hdiff : z_mem b (z_diff rem_fa (la_bhvs la)) = true)
          by (apply z_mem_diff; split; assumption).
        specialize (IH rem_a (z_diff rem_fa (la_bhvs la)) a2 flocs2 b Hdiff).
        rewrite E in IH. simpl in IH.
        destruct IH as [Htl | Hrem]; [left; rewrite Htl, !orb_true_r; reflexivity | right; exact Hrem].
    + destruct (merge_loop_annots_verified rem_a rem_fa a2 (Some flocs2) tl)
        as [[tl' fa] ffa] eqn:E.
      specialize (IH rem_a rem_fa a2 flocs2 b Hmem). rewrite E in IH. simpl in *.
      rewrite Hk. simpl. exact IH.
Qed.

Theorem concat_loop_preserves_existing_assigns :
  forall b bhvs2 a2 fa2 annots,
    has_loop_assigns_for b annots = true ->
    has_loop_assigns_for b (concat_loop_assigns_alloc bhvs2 a2 fa2 annots) = true.
Proof.
  intros b bhvs2 a2 fa2 annots H.
  unfold concat_loop_assigns_alloc.
  pose proof (merge_verified_preserves_assigns annots bhvs2 bhvs2 a2 fa2 b H) as Hm.
  destruct (merge_loop_annots_verified bhvs2 bhvs2 a2 fa2 annots) as [[merged rem_a] rem_fa].
  simpl in Hm. rewrite !has_loop_assigns_for_app, Hm. reflexivity.
Qed.

Theorem concat_loop_preserves_existing_alloc :
  forall b bhvs2 a2 fa2 annots,
    has_loop_alloc_for b annots = true ->
    has_loop_alloc_for b (concat_loop_assigns_alloc bhvs2 a2 fa2 annots) = true.
Proof.
  intros b bhvs2 a2 fa2 annots H.
  unfold concat_loop_assigns_alloc.
  pose proof (merge_verified_preserves_alloc annots bhvs2 bhvs2 a2 fa2 b H) as Hm.
  destruct (merge_loop_annots_verified bhvs2 bhvs2 a2 fa2 annots) as [[merged rem_a] rem_fa].
  simpl in Hm. rewrite !has_loop_alloc_for_app, Hm. reflexivity.
Qed.

Theorem concat_loop_adds_new_assigns :
  forall b bhvs2 locs2 fa2 annots,
    z_mem b bhvs2 = true ->
    has_loop_assigns_for b (concat_loop_assigns_alloc bhvs2 (Some locs2) fa2 annots) = true.
Proof.
  intros b bhvs2 locs2 fa2 annots Hmem.
  unfold concat_loop_assigns_alloc.
  pose proof (merge_verified_tracks_new_assigns annots bhvs2 bhvs2 locs2 fa2 b Hmem) as Hm.
  destruct (merge_loop_annots_verified bhvs2 bhvs2 (Some locs2) fa2 annots)
    as [[merged rem_a] rem_fa].
  simpl in Hm.
  rewrite !has_loop_assigns_for_app, has_loop_assigns_for_opt_assigns.
  destruct Hm as [Hmerged | Hrem]; [rewrite Hmerged | rewrite Hrem, orb_true_r]; reflexivity.
Qed.

Theorem concat_loop_adds_new_alloc :
  forall b bhvs2 a2 flocs2 annots,
    z_mem b bhvs2 = true ->
    has_loop_alloc_for b (concat_loop_assigns_alloc bhvs2 a2 (Some flocs2) annots) = true.
Proof.
  intros b bhvs2 a2 flocs2 annots Hmem.
  unfold concat_loop_assigns_alloc.
  pose proof (merge_verified_tracks_new_alloc annots bhvs2 bhvs2 a2 flocs2 b Hmem) as Hm.
  destruct (merge_loop_annots_verified bhvs2 bhvs2 a2 (Some flocs2) annots)
    as [[merged rem_a] rem_fa].
  simpl in Hm.
  rewrite !has_loop_alloc_for_app, has_loop_alloc_for_opt_alloc.
  destruct Hm as [Hmerged | Hrem]; [rewrite Hmerged | rewrite Hrem, !orb_true_r]; reflexivity.
Qed.

Theorem concat_loop_upstream_drops_assigns_witness :
  has_loop_assigns_for 1
    (concat_loop_assigns_alloc_upstream [1] (Some [20]) (Some [30])
       [mkLoopAnnot [1] (LCAllocates [10])]) = false.
Proof.
  reflexivity.
Qed.

Theorem concat_loop_upstream_drops_alloc_witness :
  has_loop_alloc_for 1
    (concat_loop_assigns_alloc_upstream [1] (Some [20]) (Some [30])
       [mkLoopAnnot [1] (LCAssigns [10])]) = false.
Proof.
  reflexivity.
Qed.

(* ================================================================== *)
(* 4. Contract classification with unknown/unloaded plugin extensions  *)
(*    (logic_parser.mly:1490-1494, 1522, 2115-2130, D10b #340)         *)
(* ================================================================== *)

Definition is_non_ext_clause (c : spec_clause) : bool :=
  match c with
  | SCExt _ => false
  | _ => true
  end.

Definition filter_non_ext_clauses (clauses : list spec_clause) : list spec_clause :=
  filter is_non_ext_clause clauses.

(* Verified: unknown extension clauses are ignored without dropping the
   surrounding function contract or subsequent requires/ensures/assigns. *)
Definition classify_acsl_annot (clauses : list spec_clause) : acsl_annot_kind :=
  match clauses with
  | [] => AKDropped
  | _ => AKSpec (filter_non_ext_clauses clauses)
  end.

(* Upstream (logic_parser.mly:1490-1522): leading SCExt raises Unknown_ext and
   returns AKDropped, silently discarding every subsequent contract clause. *)
Definition classify_acsl_annot_upstream (clauses : list spec_clause) : acsl_annot_kind :=
  match clauses with
  | [] => AKDropped
  | SCExt _ :: _ => AKDropped
  | _ => AKSpec (filter_non_ext_clauses clauses)
  end.

Theorem classify_acsl_annot_preserves_non_ext_clauses :
  forall clauses c,
    In c clauses ->
    is_non_ext_clause c = true ->
    exists kept,
      classify_acsl_annot clauses = AKSpec kept /\ In c kept.
Proof.
  intros clauses c Hin Hnonext.
  destruct clauses as [| h tl].
  - contradiction.
  - exists (filter_non_ext_clauses (h :: tl)).
    split.
    + reflexivity.
    + unfold filter_non_ext_clauses. apply filter_In. split; assumption.
Qed.

Theorem classify_acsl_annot_upstream_drops_leading_ext :
  forall tag rest,
    classify_acsl_annot_upstream (SCExt tag :: rest) = AKDropped.
Proof.
  intros tag rest. reflexivity.
Qed.

(* ================================================================== *)
(* 5. String label escaping & polymorphic inductive scoping            *)
(*    (logic_parser.mly:115-138, 277-282, 1829-1834, 1957-1965, D11bc) *)
(* ================================================================== *)

Definition ch_3 : Z := 51.

(* Verified: escapes '\'' and '"' everywhere (including index 0) as "\'" / "\"",
   never corrupting '\'' to "\3". *)
Fixpoint escape_acsl_label (s : bstring) : bstring :=
  match s with
  | [] => []
  | c :: tl =>
      if Z.eqb c ch_squote || Z.eqb c ch_dquote then
        ch_bslash :: c :: escape_acsl_label tl
      else
        c :: escape_acsl_label tl
  end.

(* Upstream (logic_parser.mly:277-282): requires a preceding non-backslash byte
   and replaces '\'' with "\3" ([ch_bslash; 51]). *)
Fixpoint escape_acsl_label_upstream (s : bstring) : bstring :=
  match s with
  | [] => []
  | [c] => [c]
  | c1 :: ((c2 :: tl) as rest) =>
      if negb (Z.eqb c1 ch_bslash) && Z.eqb c2 ch_squote then
        c1 :: ch_bslash :: ch_3 :: escape_acsl_label_upstream tl
      else if negb (Z.eqb c1 ch_bslash) && Z.eqb c2 ch_dquote then
        c1 :: ch_bslash :: ch_dquote :: escape_acsl_label_upstream tl
      else
        c1 :: escape_acsl_label_upstream rest
  end.

Lemma escape_acsl_label_hd_not_ch3 :
  forall s,
    (match s with
     | [] => true
     | c :: _ => negb (Z.eqb c ch_3)
     end) = true ->
    (match escape_acsl_label s with
     | [] => true
     | c :: _ => negb (Z.eqb c ch_3)
     end) = true.
Proof.
  intros [| c tl] H; simpl in *.
  - reflexivity.
  - destruct (Z.eqb c ch_squote || Z.eqb c ch_dquote).
    + reflexivity.
    + exact H.
Qed.

Lemma bstring_prefixb_2 : forall a b s,
  bstring_prefixb [a; b] s =
  match s with
  | x :: y :: _ => Z.eqb a x && Z.eqb b y
  | _ => false
  end.
Proof.
  intros a b [| x [| y tl]]; simpl; [reflexivity | rewrite andb_false_r; reflexivity | rewrite andb_true_r; reflexivity].
Qed.

Theorem escape_acsl_label_no_backslash3 :
  forall s,
    bstring_containsb [ch_bslash; ch_3] s = false ->
    bstring_containsb [ch_bslash; ch_3] (escape_acsl_label s) = false.
Proof.
  induction s as [| c tl IH]; intro H.
  - reflexivity.
  - cbn [bstring_containsb] in H.
    apply orb_false_iff in H as [Hpre Htl].
    specialize (IH Htl).
    cbn [escape_acsl_label].
    destruct (Z.eqb c ch_squote || Z.eqb c ch_dquote) eqn:Hq.
    + cbn [bstring_containsb]. rewrite IH, orb_false_r.
      rewrite !bstring_prefixb_2.
      apply orb_true_iff in Hq as [Hsq | Hdq];
        apply Z.eqb_eq in Hsq || apply Z.eqb_eq in Hdq; subst c;
        destruct (escape_acsl_label tl); reflexivity.
    + cbn [bstring_containsb]. rewrite IH, orb_false_r.
      rewrite bstring_prefixb_2 in Hpre |- *.
      destruct (Z.eqb ch_bslash c) eqn:Ebs.
      * apply Z.eqb_eq in Ebs. subst c.
        destruct tl as [| c2 tl2]; [reflexivity |].
        change ((Z.eqb ch_bslash ch_bslash && Z.eqb ch_3 c2) = false) in Hpre.
        rewrite Z.eqb_refl in Hpre. cbn [andb] in Hpre.
        assert (Hneq : negb (Z.eqb c2 ch_3) = true).
        { rewrite negb_true_iff, Z.eqb_sym. exact Hpre. }
        pose proof (escape_acsl_label_hd_not_ch3 (c2 :: tl2) Hneq) as Hhd.
        destruct (escape_acsl_label (c2 :: tl2)) as [| y ys]; [reflexivity |].
        cbn [negb] in Hhd. rewrite negb_true_iff in Hhd.
        change ((Z.eqb ch_bslash ch_bslash && Z.eqb ch_3 y) = false).
        rewrite Z.eqb_refl, Z.eqb_sym, Hhd. reflexivity.
      * destruct (escape_acsl_label tl); reflexivity.
Qed.

Theorem escape_acsl_label_escapes_leading_squote :
  forall tl,
    escape_acsl_label (ch_squote :: tl) =
    ch_bslash :: ch_squote :: escape_acsl_label tl.
Proof.
  intro tl. reflexivity.
Qed.

Theorem escape_acsl_label_escapes_leading_dquote :
  forall tl,
    escape_acsl_label (ch_dquote :: tl) =
    ch_bslash :: ch_dquote :: escape_acsl_label tl.
Proof.
  intro tl. reflexivity.
Qed.

Theorem escape_acsl_label_upstream_corrupts_squote :
  forall c tl,
    c <> ch_bslash ->
    bstring_containsb [ch_bslash; ch_3]
      (escape_acsl_label_upstream (c :: ch_squote :: tl)) = true.
Proof.
  intros c tl Hneq.
  simpl.
  assert (Hbs : Z.eqb c ch_bslash = false).
  { apply Z.eqb_neq. exact Hneq. }
  rewrite Hbs. simpl.
  rewrite orb_true_r. reflexivity.
Qed.

(* Polymorphic inductive type-variable scoping (logic_parser.mly:1957-1965). *)
Definition tvar_env : Type := list (list Z).

Definition tvar_in_env (v : Z) (env : tvar_env) : bool :=
  existsb (fun frame => z_mem v frame) env.

Definition check_case_tvars (env : tvar_env) (used : list Z) : bool :=
  forallb (fun v => tvar_in_env v env) used.

Definition check_all_cases_tvars
  (env : tvar_env) (cases_used : list (list Z)) : bool :=
  forallb (check_case_tvars env) cases_used.

(* Pure functional scoped parsing: pushes tvars for all indcases and always
   restores outer scope on both Ok and Err. *)
Definition parse_inductive_cases_in_env
  (outer : tvar_env)
  (tvars : list Z)
  (cases_used_tvars : list (list Z)) : res (list Z) * tvar_env :=
  let inner := tvars :: outer in
  if check_all_cases_tvars inner cases_used_tvars then
    (Ok tvars, outer)
  else
    (Err ErrSyntax, outer).

Definition parse_inductive_cases
  (tvars : list Z) (cases_used_tvars : list (list Z)) : res (list Z) :=
  fst (parse_inductive_cases_in_env [] tvars cases_used_tvars).

(* Upstream D11c model (logic_parser.mly:1957-1965): exits tvars scope BEFORE
   parsing indcases, rejecting valid polymorphic inductives. *)
Definition parse_inductive_cases_upstream_in_env
  (outer : tvar_env)
  (tvars : list Z)
  (cases_used_tvars : list (list Z)) : res (list Z) * tvar_env :=
  if check_all_cases_tvars outer cases_used_tvars then
    (Ok tvars, outer)
  else
    (Err ErrSyntax, outer).

Definition parse_inductive_cases_upstream
  (tvars : list Z) (cases_used_tvars : list (list Z)) : res (list Z) :=
  fst (parse_inductive_cases_upstream_in_env [] tvars cases_used_tvars).

Theorem parse_inductive_cases_restores_scope :
  forall outer tvars cases_used_tvars,
    snd (parse_inductive_cases_in_env outer tvars cases_used_tvars) = outer.
Proof.
  intros outer tvars cases_used_tvars.
  unfold parse_inductive_cases_in_env.
  destruct (check_all_cases_tvars (tvars :: outer) cases_used_tvars);
    reflexivity.
Qed.

Theorem parse_inductive_cases_keeps_tvars_in_scope :
  forall tvars cases_used_tvars,
    (forall cs v, In cs cases_used_tvars -> In v cs -> In v tvars) ->
    parse_inductive_cases tvars cases_used_tvars = Ok tvars.
Proof.
  intros tvars cases_used_tvars Hbound.
  unfold parse_inductive_cases, parse_inductive_cases_in_env.
  assert (Hok : check_all_cases_tvars [tvars] cases_used_tvars = true).
  { unfold check_all_cases_tvars. apply forallb_forall.
    intros cs Hcs. unfold check_case_tvars. apply forallb_forall.
    intros v Hv. unfold tvar_in_env. simpl. rewrite orb_false_r.
    apply z_mem_iff. apply (Hbound cs v Hcs Hv). }
  rewrite Hok. reflexivity.
Qed.

Theorem parse_inductive_cases_rejects_unbound_tvar :
  forall tvars cases_used_tvars cs v,
    In cs cases_used_tvars ->
    In v cs ->
    ~ In v tvars ->
    parse_inductive_cases tvars cases_used_tvars = Err ErrSyntax.
Proof.
  intros tvars cases_used_tvars cs v Hcs Hv Hnot.
  unfold parse_inductive_cases, parse_inductive_cases_in_env.
  destruct (check_all_cases_tvars [tvars] cases_used_tvars) eqn:E.
  - unfold check_all_cases_tvars in E.
    rewrite forallb_forall in E.
    specialize (E cs Hcs).
    unfold check_case_tvars in E.
    rewrite forallb_forall in E.
    specialize (E v Hv).
    unfold tvar_in_env in E. simpl in E. rewrite orb_false_r in E.
    apply z_mem_iff in E. contradiction.
  - reflexivity.
Qed.

Theorem parse_inductive_cases_upstream_rejects_poly :
  forall tvars cs v rest,
    In v cs ->
    parse_inductive_cases_upstream tvars (cs :: rest) = Err ErrSyntax.
Proof.
  intros tvars cs v rest Hv.
  unfold parse_inductive_cases_upstream, parse_inductive_cases_upstream_in_env.
  destruct (check_all_cases_tvars [] (cs :: rest)) eqn:E.
  - simpl in E. apply andb_true_iff in E as [Hcs _].
    unfold check_case_tvars in Hcs. rewrite forallb_forall in Hcs.
    specialize (Hcs v Hv). simpl in Hcs. discriminate.
  - reflexivity.
Qed.
