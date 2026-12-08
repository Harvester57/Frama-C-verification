(** * RteStmt: instructions, statements, guard placement

    - [exec_instr]: C99 execution of [Set] and calls (callees are opaque;
      a call through a pointer is undefined unless the pointer designates
      a function of the right arity, C99 6.5.2.2p9).
    - [stmt]: the post-CIL statement fragment ([If], [Loop] with its
      condition, sequences) plus [SAssert], the code annotations RTE adds.
    - [annotate q fl s]: puts the alarms of every instruction and every
      condition right before it, as [Visit] attaches them to the current
      statement ([visit.ml:96-106]). Since CIL lowers [&&], [||] and
      [?:] to [If] statements, the guards of a right operand land inside
      the branch that evaluates it ([annotate_land_example]). *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Instructions                                                            *)
(* ========================================================================= *)

Definition store (m : mem) (b o : Z) (v : val) : mem :=
  {| m_size := m_size m; m_base := m_base m; m_fun := m_fun m;
     m_cont := fun b' o' => if (b' =? b) && (o' =? o) then Some v else m_cont m b' o' |}.

Fixpoint eval_args (fl : flags) (en : env) (m : mem) (l : list exp) : res (list val) :=
  match l with
  | [] => Ok []
  | a :: l' => do v <- eval fl en m a; do vs <- eval_args fl en m l'; Ok (v :: vs)
  end.

Definition write (fl : flags) (en : env) (m : mem) (lv : lval) (v : val) : res mem :=
  do a <- eval_lval fl en m lv;
  do u <- eval_align fl en m lv;
  let t := typeof_lval lv in
  if negb (is_scalar t) then Stuck
  else if negb (valid_access m (fst a) (snd a) t) then Ub UB_mem
  else Ok (store m (fst a) (snd a) v).

(** Default well-typed return value for opaque callees. *)
Definition default_val (t : typ) : val :=
  match unroll t with
  | TInt _ | TEnum _ | TBitfield _ _ => VInt 0
  | TFloat FDouble => VF64 Float.zero
  | TFloat FFloat => VF32 Float32.zero
  | TPtr _ => VPtr 0 0
  | _ => VInt 0
  end.

Definition exec_instr (fl : flags) (en : env) (m : mem) (i : instr) : res mem :=
  match i with
  | ISet lv e => do v <- eval fl en m e; write fl en m lv v
  | ICall ret fn args =>
      do f <- eval fl en m fn;
      do vs <- eval_args fl en m args;
      match f with
      | VFun id =>
          match m_fun m id with
          | Some n => if Nat.eqb n (length args) then
                        match ret with
                        | None => Ok m
                        | Some lv => write fl en m lv (default_val (typeof_lval lv))
                        end
                      else Ub UB_fptr
          | None => Ub UB_fptr
          end
      | _ => Ub UB_fptr
      end
  | IDirectCall ret args =>
      do vs <- eval_args fl en m args;
      match ret with
      | None => Ok m
      | Some lv => write fl en m lv (default_val (typeof_lval lv))
      end
  end.

(* ========================================================================= *)
(* 2. Statements                                                              *)
(* ========================================================================= *)

Inductive stmt :=
  | SSkip
  | SInstr (i : instr)
  | SSeq (s1 s2 : stmt)
  | SIf (c : exp) (s1 s2 : stmt)
  | SLoop (pre : stmt) (c : exp) (body : stmt)   (** [while (pre; c) body] *)
  | SAssert (p : pred).

Inductive outcome :=
  | ONormal (m : mem)
  | OAssertFail      (** an RTE assertion does not hold: execution stops *)
  | OUb (k : ub)
  | OStuck
  | OTimeout.

Definition truthy (v : val) : option bool :=
  match v with
  | VInt z => Some (negb (z =? 0))
  | VPtr b o => Some (negb (is_null b o))
  | VF64 x => Some (negb (Float.cmp Integers.Ceq x Float.zero))
  | VF32 x => Some (negb (Float32.cmp Integers.Ceq x Float32.zero))
  | VFun _ => Some true
  end.

Fixpoint exec (fuel : nat) (fl : flags) (en : env) (m : mem) (s : stmt) {struct fuel} : outcome :=
  match fuel with
  | O => OTimeout
  | S n =>
      match s with
      | SSkip => ONormal m
      | SInstr i =>
          match exec_instr fl en m i with Ok m' => ONormal m' | Ub k => OUb k | Stuck => OStuck end
      | SSeq s1 s2 =>
          match exec n fl en m s1 with ONormal m' => exec n fl en m' s2 | o => o end
      | SIf c s1 s2 =>
          match eval fl en m c with
          | Ok v => match truthy v with
                    | Some true => exec n fl en m s1
                    | Some false => exec n fl en m s2
                    | None => OStuck
                    end
          | Ub k => OUb k
          | Stuck => OStuck
          end
      | SLoop pre c body =>
          match exec n fl en m pre with
          | ONormal m1 =>
              match eval fl en m1 c with
              | Ok v => match truthy v with
                        | Some true =>
                            match exec n fl en m1 body with
                            | ONormal m2 => exec n fl en m2 (SLoop pre c body)
                            | o => o
                            end
                        | Some false => ONormal m1
                        | None => OStuck
                        end
              | Ub k => OUb k
              | Stuck => OStuck
              end
          | o => o
          end
      | SAssert p =>
          match eval_pred fl en m p with Some true => ONormal m | _ => OAssertFail end
      end
  end.

(* ========================================================================= *)
(* 3. Annotation                                                              *)
(* ========================================================================= *)

Fixpoint asserts (q : quirks) (l : gen) : stmt :=
  match l with
  | [] => SSkip
  | (a, _) :: l' => SSeq (SAssert (create_pred q a)) (asserts q l')
  end.

Fixpoint annotate (q : quirks) (fl : flags) (s : stmt) : stmt :=
  match s with
  | SSkip => SSkip
  | SInstr i => SSeq (asserts q (rte_instr q fl i)) (SInstr i)
  | SSeq s1 s2 => SSeq (annotate q fl s1) (annotate q fl s2)
  | SIf c s1 s2 => SSeq (asserts q (rte_exp q fl c)) (SIf c (annotate q fl s1) (annotate q fl s2))
  | SLoop pre c body =>
      SLoop (SSeq (annotate q fl pre) (asserts q (rte_exp q fl c))) c (annotate q fl body)
  | SAssert p => SAssert p
  end.

(** [r = (y != 0) && (x / y > 1)] as CIL lowers it, and the eager
    placement that puts the guards of [x / y] before the whole statement. *)
Definition v_x : var := mkvar 1 (TInt IInt) false false false false.
Definition v_y : var := mkvar 2 (TInt IInt) false false false false.
Definition v_r : var := mkvar 3 (TInt IInt) false false false false.
Definition rd (v : var) : exp := ELval (LV (LVar v) ONo).
Definition c_int (z : Z) : exp := EConst z IInt.
Definition land_lhs : exp := EBinOp Ne (rd v_y) (c_int 0) (TInt IInt).
Definition land_rhs : exp :=
  EBinOp Gt (EBinOp Div (rd v_x) (rd v_y) (TInt IInt)) (c_int 1) (TInt IInt).
Definition land_lowered : stmt :=
  SIf land_lhs (SIf land_rhs (SInstr (ISet (LV (LVar v_r) ONo) (c_int 1)))
                             (SInstr (ISet (LV (LVar v_r) ONo) (c_int 0))))
       (SInstr (ISet (LV (LVar v_r) ONo) (c_int 0))).
Definition land_eager (q : quirks) (fl : flags) : stmt :=
  SSeq (asserts q (rte_exp q fl land_rhs)) (annotate q fl land_lowered).

(** A state with [x = 7], [y = 0]: blocks 1, 2, 3 hold the variables. *)
Definition ex_mem : mem :=
  {| m_size := fun b => if (1 <=? b) && (b <=? 3) then Some 4 else None;
     m_base := fun b => 16 * b;
     m_cont := fun b o => if (o =? 0) then
                            (if b =? 1 then Some (VInt 7) else if b =? 2 then Some (VInt 0)
                             else if b =? 3 then Some (VInt 0) else None)
                          else None;
     m_fun := fun _ => None |}.
Definition ex_env : env := {| e_block := fun i => i |}.
