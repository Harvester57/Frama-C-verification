(** * CertifiedEvaDomain: Multi-width C99 integer, bitwise, cast, and pointer-bounds
      abstract domain proved sound directly against upstream CompCert 3.18
      `Integers`, `Values`, `Ctypes`, `Cop`, and `Clight.eval_expr`.

    Covers:
    - All standard C99 integer widths and signedness:
      int8/uint8, int16/uint16, int32/uint32, int64/uint64, _Bool
    - Arithmetic (+, -, *, /, %) with signed-overflow UB guards vs unsigned wrap-around
    - Bitwise operations (&, |, ^, <<, >>, ~), logical !, unary -, comparisons
    - Integer narrowing/widening/sign casts (Cop.sem_cast)
    - Single-base (`AVPtr`) and multi-base (`AVPtrBound`) pointer offsets + scaling
      with alignment tracking for direct CompCert `Mem.load`/`Mem.store` validity. *)

From Stdlib Require Import ZArith Reals Lia Lra Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding CertifiedEvaFloat.
From CilClightBridge Require Export CertifiedEvaArithAux.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Standard C99 integer width bounds                                      *)
(* ========================================================================= *)

Definition i8_min : Z := -128.
Definition i8_max : Z := 127.
Definition u8_max : Z := 255.
Definition i16_min : Z := -32768.
Definition i16_max : Z := 32767.
Definition u16_max : Z := 65535.
Definition i32_min : Z := -2147483648.
Definition i32_max : Z := 2147483647.
Definition u32_max : Z := 4294967295.
Definition i64_min : Z := -9223372036854775808.
Definition i64_max : Z := 9223372036854775807.
Definition u64_max : Z := 18446744073709551615.

Definition btype_elem_size (t : btype) : Z :=
  match t with
  | BTint BI8 _ _ | BTint BIBool _ _ => 1
  | BTint BI16 _ _ => 2
  | BTint BI32 _ _ => 4
  | BTlong _ _ => 8
  | BTfloat BF32 _ => 4
  | BTfloat BF64 _ => 8
  | BTpointer _ _ => 8
  | _ => 0
  end.

Definition btype_elem_align (t : btype) : Z :=
  btype_elem_size t.

Definition int_bounds_of_btype (t : btype) : option (bool * bool * Z * Z) :=
  (* (is_64, is_signed, min_val, max_val) *)
  match t with
  | BTint BIBool _ false => Some (false, false, 0, 1)
  | BTint BI8 BSigned false => Some (false, true, i8_min, i8_max)
  | BTint BI8 BUnsigned false => Some (false, false, 0, u8_max)
  | BTint BI16 BSigned false => Some (false, true, i16_min, i16_max)
  | BTint BI16 BUnsigned false => Some (false, false, 0, u16_max)
  | BTint BI32 BSigned false => Some (false, true, i32_min, i32_max)
  | BTint BI32 BUnsigned false => Some (false, false, 0, u32_max)
  | BTlong BSigned false => Some (true, true, i64_min, i64_max)
  | BTlong BUnsigned false => Some (true, false, 0, u64_max)
  | _ => None
  end.

(* ========================================================================= *)
(* 2. Abstract values and environments                                       *)
(* ========================================================================= *)

Inductive abs_val : Type :=
  | AVBot
  | AVInt (lo hi : Z)
  | AVUInt (lo hi : Z)
  | AVI64 (lo hi : Z)
  | AVU64 (lo hi : Z)
  | AVPtr (base_id : Z) (off_lo off_hi : Z) (buf_size : Z)
  | AVPtrBound (off_lo off_hi rem_lo align : Z)
  | AVNull
  | AVPtrOpt (off_lo off_hi rem_lo align : Z)
  | AVFloat32
  | AVFloat32Fin (lo hi : Z)
  | AVFloat64
  | AVFloat64Fin (lo hi : Z)
  | AVTop.

Definition abs_env : Type := list (Z * abs_val).

Fixpoint ae_get (ae : abs_env) (id : Z) : abs_val :=
  match ae with
  | nil => AVTop
  | (k, v) :: tl => if Z.eqb k id then v else ae_get tl id
  end.

Definition ae_set (ae : abs_env) (id : Z) (v : abs_val) : abs_env :=
  (id, v) :: ae.

Definition av_le (v1 v2 : abs_val) : bool :=
  match v1, v2 with
  | AVBot, _ => true
  | _, AVTop => true
  | AVInt l1 h1, AVInt l2 h2 =>
      Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | AVUInt l1 h1, AVUInt l2 h2 =>
      Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
      Z.leb l2 l1 && Z.leb h1 h2
  | AVI64 l1 h1, AVI64 l2 h2 =>
      Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | AVU64 l1 h1, AVU64 l2 h2 =>
      Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
      Z.leb l2 l1 && Z.leb h1 h2
  | AVPtr b1 l1 h1 s1, AVPtr b2 l2 h2 s2 =>
      Z.eqb b1 b2 && Z.eqb s1 s2 && Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | AVPtr _ l1 h1 s1, AVPtrBound l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 (s1 - h1) &&
      (Z.eqb a2 1 || (Z.ltb 0 a2 && Z.eqb l1 h1 && Z.eqb (Z.modulo l1 a2) 0))
  | AVPtrBound l1 h1 r1 a1, AVPtrBound l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 r1 && Z.ltb 0 a2 && Z.eqb (Z.modulo a1 a2) 0
  | AVNull, AVNull => true
  | AVNull, AVPtrOpt l2 h2 _ a2 =>
      Z.leb 0 l2 && Z.leb l2 h2 && Z.ltb 0 a2
  | AVPtr _ l1 h1 s1, AVPtrOpt l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 (s1 - h1) &&
      (Z.eqb a2 1 || (Z.ltb 0 a2 && Z.eqb l1 h1 && Z.eqb (Z.modulo l1 a2) 0))
  | AVPtrBound l1 h1 r1 a1, AVPtrOpt l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 r1 && Z.ltb 0 a2 && Z.eqb (Z.modulo a1 a2) 0
  | AVPtrOpt l1 h1 r1 a1, AVPtrOpt l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 r1 && Z.ltb 0 a2 && Z.eqb (Z.modulo a1 a2) 0
  | AVFloat32, AVFloat32 => true
  | AVFloat32Fin l1 h1, AVFloat32 => Z.leb l1 h1
  | AVFloat32Fin l1 h1, AVFloat32Fin l2 h2 =>
      Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | AVFloat64, AVFloat64 => true
  | AVFloat64Fin l1 h1, AVFloat64 => Z.leb l1 h1
  | AVFloat64Fin l1 h1, AVFloat64Fin l2 h2 =>
      Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | _, _ => false
  end.

Fixpoint ae_le (ae1 ae2 : abs_env) : bool :=
  match ae2 with
  | nil => true
  | (k, v2) :: tl => av_le (ae_get ae1 k) v2 && ae_le ae1 tl
  end.

Definition av_is_i32_safe (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | AVInt lo hi => Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max
  | _ => false
  end.

Definition av_is_u32_safe (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | AVUInt lo hi => Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max
  | _ => false
  end.

Definition av_is_i64_safe (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | AVI64 lo hi => Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max
  | _ => false
  end.

Definition av_is_u64_safe (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | AVU64 lo hi => Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max
  | _ => false
  end.

Definition av_full_of_btype (t : btype) : abs_val :=
  match int_bounds_of_btype t with
  | Some (false, true, lo, hi) => AVInt lo hi
  | Some (false, false, lo, hi) => AVUInt lo hi
  | Some (true, true, lo, hi) => AVI64 lo hi
  | Some (true, false, lo, hi) => AVU64 lo hi
  | None => AVTop
  end.

(* ========================================================================= *)
(* 3. Abstract arithmetic, bitwise, cast, and pointer transfer functions     *)
(* ========================================================================= *)

Definition abs_eval_binop_itv (op : bbinop) (l1 h1 l2 h2 : Z) : abs_val :=
  match op with
  | BAdd => AVInt (l1 + l2) (h1 + h2)
  | BSub => AVInt (l1 - h2) (h1 - l2)
  | BMul =>
      let p1 := l1 * l2 in
      let p2 := l1 * h2 in
      let p3 := h1 * l2 in
      let p4 := h1 * h2 in
      AVInt (Z.min (Z.min p1 p2) (Z.min p3 p4))
            (Z.max (Z.max p1 p2) (Z.max p3 p4))
  | BDiv =>
      if Z.ltb 0 l2 then
        AVInt (Z.min (Z.quot l1 l2) (Z.quot l1 h2))
              (Z.max (Z.quot h1 l2) (Z.quot h1 h2))
      else AVTop
  | BMod =>
      if Z.ltb 0 l2 then
        if Z.leb 0 l1 then AVInt 0 (Z.min h1 (h2 - 1))
        else AVInt (-(h2 - 1)) (h2 - 1)
      else AVTop
  | BAnd =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVInt 0 (Z.min h1 h2)
      else if Z.leb 0 l2 then AVInt 0 h2
      else if Z.leb 0 l1 then AVInt 0 h1
      else AVInt i32_min i32_max
  | BOr | BXor =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVInt 0 (Z.min i32_max (Z.max h1 h2 * 2 + 1))
      else AVInt i32_min i32_max
  | BShl =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31 then
        AVInt (Z.shiftl l1 l2) (Z.shiftl h1 h2)
      else AVTop
  | BShr =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32 then
        AVInt (Z.shiftr l1 h2) (Z.shiftr h1 l2)
      else AVTop
  | BEq | BNe | BLt | BGt | BLe | BGe => AVInt 0 1
  end.

Definition abs_eval_binop_u32 (op : bbinop) (l1 h1 l2 h2 : Z) : abs_val :=
  match op with
  | BAdd =>
      if Z.leb (h1 + h2) u32_max then AVUInt (l1 + l2) (h1 + h2)
      else AVUInt 0 u32_max
  | BSub =>
      if Z.leb h2 l1 then AVUInt (l1 - h2) (h1 - l2)
      else AVUInt 0 u32_max
  | BMul =>
      if Z.leb (h1 * h2) u32_max then AVUInt (l1 * l2) (h1 * h2)
      else AVUInt 0 u32_max
  | BDiv =>
      if Z.ltb 0 l2 then AVUInt (Z.div l1 h2) (Z.div h1 l2)
      else AVUInt 0 u32_max
  | BMod =>
      if Z.ltb 0 l2 then AVUInt 0 (Z.min h1 (h2 - 1))
      else AVUInt 0 u32_max
  | BAnd => AVUInt 0 (Z.min h1 h2)
  | BOr | BXor => AVUInt 0 (Z.min u32_max (Z.max h1 h2 * 2 + 1))
  | BShl =>
      if Z.ltb h2 32 then
        if Z.leb (Z.shiftl h1 h2) u32_max then
          AVUInt (Z.shiftl l1 l2) (Z.shiftl h1 h2)
        else AVUInt 0 u32_max
      else AVTop
  | BShr =>
      if Z.ltb h2 32 then
        AVUInt (Z.shiftr l1 h2) (Z.shiftr h1 l2)
      else AVTop
  | BEq | BNe | BLt | BGt | BLe | BGe => AVInt 0 1
  end.

Definition abs_eval_binop_i64 (op : bbinop) (l1 h1 l2 h2 : Z) : abs_val :=
  match op with
  | BAdd => AVI64 (l1 + l2) (h1 + h2)
  | BSub => AVI64 (l1 - h2) (h1 - l2)
  | BMul =>
      let p1 := l1 * l2 in
      let p2 := l1 * h2 in
      let p3 := h1 * l2 in
      let p4 := h1 * h2 in
      AVI64 (Z.min (Z.min p1 p2) (Z.min p3 p4))
            (Z.max (Z.max p1 p2) (Z.max p3 p4))
  | BDiv =>
      if Z.ltb 0 l2 then
        AVI64 (Z.min (Z.quot l1 l2) (Z.quot l1 h2))
              (Z.max (Z.quot h1 l2) (Z.quot h1 h2))
      else AVTop
  | BMod =>
      if Z.ltb 0 l2 then
        if Z.leb 0 l1 then AVI64 0 (Z.min h1 (h2 - 1))
        else AVI64 (-(h2 - 1)) (h2 - 1)
      else AVTop
  | BAnd =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVI64 0 (Z.min h1 h2)
      else if Z.leb 0 l2 then AVI64 0 h2
      else if Z.leb 0 l1 then AVI64 0 h1
      else AVI64 i64_min i64_max
  | BOr | BXor =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVI64 0 (Z.min i64_max (Z.max h1 h2 * 2 + 1))
      else AVI64 i64_min i64_max
  | BShl =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 63 then
        AVI64 (Z.shiftl l1 l2) (Z.shiftl h1 h2)
      else AVTop
  | BShr =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 64 then
        AVI64 (Z.shiftr l1 h2) (Z.shiftr h1 l2)
      else AVTop
  | BEq | BNe | BLt | BGt | BLe | BGe => AVInt 0 1
  end.

Definition abs_eval_binop_u64 (op : bbinop) (l1 h1 l2 h2 : Z) : abs_val :=
  match op with
  | BAdd =>
      if Z.leb (h1 + h2) u64_max then AVU64 (l1 + l2) (h1 + h2)
      else AVU64 0 u64_max
  | BSub =>
      if Z.leb h2 l1 then AVU64 (l1 - h2) (h1 - l2)
      else AVU64 0 u64_max
  | BMul =>
      if Z.leb (h1 * h2) u64_max then AVU64 (l1 * l2) (h1 * h2)
      else AVU64 0 u64_max
  | BDiv =>
      if Z.ltb 0 l2 then AVU64 (Z.div l1 h2) (Z.div h1 l2)
      else AVU64 0 u64_max
  | BMod =>
      if Z.ltb 0 l2 then AVU64 0 (Z.min h1 (h2 - 1))
      else AVU64 0 u64_max
  | BAnd => AVU64 0 (Z.min h1 h2)
  | BOr | BXor => AVU64 0 (Z.min u64_max (Z.max h1 h2 * 2 + 1))
  | BShl =>
      if Z.ltb h2 64 then
        if Z.leb (Z.shiftl h1 h2) u64_max then
          AVU64 (Z.shiftl l1 l2) (Z.shiftl h1 h2)
        else AVU64 0 u64_max
      else AVTop
  | BShr =>
      if Z.ltb h2 64 then
        AVU64 (Z.shiftr l1 h2) (Z.shiftr h1 l2)
      else AVTop
  | BEq | BNe | BLt | BGt | BLe | BGe => AVInt 0 1
  end.

Definition abs_eval_ptr_arith (op : bbinop) (esz : Z) (vp vi : abs_val) : abs_val :=
  let idx_opt :=
    match vi with
    | AVInt l2 h2 => if Z.leb l2 h2 then Some (l2, h2) else None
    | AVUInt l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max then Some (l2, h2) else None
    | AVI64 l2 h2 => if Z.leb l2 h2 then Some (l2, h2) else None
    | AVU64 l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max then Some (l2, h2) else None
    | _ => None
    end in
  match vp, vi with
  | AVBot, _ | _, AVBot => AVBot
  | AVPtr b ol oh sz, _ =>
      match idx_opt with
      | Some (l2, h2) =>
          if Z.ltb 0 esz && Z.leb ol oh then
            match op with
            | BAdd => AVPtr b (ol + l2 * esz) (oh + h2 * esz) sz
            | BSub => AVPtr b (ol - h2 * esz) (oh - l2 * esz) sz
            | _ => AVTop
            end
          else AVTop
      | None => AVTop
      end
  | AVPtrBound ol oh rem al, _ =>
      match idx_opt with
      | Some (l2, h2) =>
          if Z.ltb 0 esz && Z.leb 0 ol && Z.leb ol oh && Z.ltb 0 al then
            let al' := if Z.eqb (Z.modulo esz al) 0 then al else 1 in
            match op with
            | BAdd =>
                if Z.leb 0 (ol + l2 * esz) && Z.leb (h2 * esz) rem then
                  AVPtrBound (ol + l2 * esz) (oh + h2 * esz) (rem - h2 * esz) al'
                else AVTop
            | BSub =>
                if Z.leb 0 (ol - h2 * esz) && Z.leb (-(l2 * esz)) rem then
                  AVPtrBound (ol - h2 * esz) (oh - l2 * esz) (rem + l2 * esz) al'
                else AVTop
            | _ => AVTop
            end
          else AVTop
      | None => AVTop
      end
  | _, _ => AVTop
  end.

Definition is_cmp_binop (op : bbinop) : bool :=
  match op with
  | BEq | BNe | BLt | BGt | BLe | BGe => true
  | _ => false
  end.

Definition is_shift_binop (op : bbinop) : bool :=
  match op with
  | BShl | BShr => true
  | _ => false
  end.

Definition is_int_btype (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false => true
  | _ => false
  end.

Definition shift_lhs_btype (t : btype) : option btype :=
  match t with
  | BTint BI32 BUnsigned false => Some (BTint BI32 BUnsigned false)
  | BTint _ _ false => Some (BTint BI32 BSigned false)
  | BTlong sg false => Some (BTlong sg false)
  | _ => None
  end.

Definition binarith_btype (t1 t2 : btype) : option btype :=
  match t1, t2 with
  | BTint BI32 BUnsigned false, BTint _ _ false
  | BTint _ _ false, BTint BI32 BUnsigned false => Some (BTint BI32 BUnsigned false)
  | BTint _ _ false, BTint _ _ false => Some (BTint BI32 BSigned false)
  | BTlong BSigned false, BTlong BSigned false => Some (BTlong BSigned false)
  | BTlong _ false, BTlong _ false => Some (BTlong BUnsigned false)
  | BTlong sg false, BTint _ _ false
  | BTint _ _ false, BTlong sg false => Some (BTlong sg false)
  | _, _ => None
  end.

Definition av_shift_amt (v : abs_val) : option (Z * Z) :=
  match v with
  | AVInt l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 i32_max then Some (l2, h2) else None
  | AVUInt l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max then Some (l2, h2) else None
  | AVI64 l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 i64_max then Some (l2, h2) else None
  | AVU64 l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max then Some (l2, h2) else None
  | _ => None
  end.

Definition abs_eval_shift (op : bbinop) (v1 v2 : abs_val) : abs_val :=
  match v1, v2 with
  | AVBot, _ | _, AVBot => AVBot
  | _, _ =>
      match av_shift_amt v2 with
      | None => AVTop
      | Some (l2, h2) =>
          match v1 with
          | AVInt l1 h1 =>
              if Z.leb l1 h1 then abs_eval_binop_itv op l1 h1 l2 h2 else AVTop
          | AVUInt l1 h1 =>
              if Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max then
                abs_eval_binop_u32 op l1 h1 l2 h2
              else AVTop
          | AVI64 l1 h1 =>
              if Z.leb l1 h1 then abs_eval_binop_i64 op l1 h1 l2 h2 else AVTop
          | AVU64 l1 h1 =>
              if Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max then
                abs_eval_binop_u64 op l1 h1 l2 h2
              else AVTop
          | _ => AVTop
          end
      end
  end.

Definition abs_eval_binop (op : bbinop) (v1 v2 : abs_val) : abs_val :=
  if is_shift_binop op then abs_eval_shift op v1 v2
  else
    match v1, v2 with
    | AVBot, _ | _, AVBot => AVBot
    | AVInt l1 h1, AVInt l2 h2 =>
        if Z.leb l1 h1 && Z.leb l2 h2 then abs_eval_binop_itv op l1 h1 l2 h2
        else AVTop
    | AVUInt l1 h1, AVUInt l2 h2 =>
        if Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max then
          abs_eval_binop_u32 op l1 h1 l2 h2
        else AVTop
    | AVI64 l1 h1, AVI64 l2 h2 =>
        if Z.leb l1 h1 && Z.leb l2 h2 then abs_eval_binop_i64 op l1 h1 l2 h2
        else AVTop
    | AVU64 l1 h1, AVU64 l2 h2 =>
        if Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max then
          abs_eval_binop_u64 op l1 h1 l2 h2
        else AVTop
    | AVPtr _ _ _ _, _ | AVPtrBound _ _ _ _, _ =>
        abs_eval_ptr_arith op 1 v1 v2
    | _, _ => AVTop
    end.

Definition abs_eval_float_to_int (lo hi : Z) (dst_ty : btype) : abs_val :=
  match dst_ty with
  | BTint BIBool _ false => AVUInt 0 1
  | _ =>
      match int_bounds_of_btype dst_ty with
      | Some (is64, is_sg, dmin, dmax) =>
          let cmin := if is64 then (if is_sg then i64_min else 0) else (if is_sg then i32_min else 0) in
          let cmax := if is64 then (if is_sg then i64_max else u64_max) else (if is_sg then i32_max else u32_max) in
          match f_fin_to_int_bounds lo hi cmin cmax with
          | Some (ilo, ihi) =>
              if Z.leb dmin ilo && Z.leb ihi dmax then
                if is64 then (if is_sg then AVI64 ilo ihi else AVU64 ilo ihi)
                else (if is_sg then AVInt ilo ihi else AVUInt ilo ihi)
              else
                if is64 then (if is_sg then AVI64 dmin dmax else AVU64 0 dmax)
                else (if is_sg then AVInt dmin dmax else AVUInt 0 dmax)
          | None => AVTop
          end
      | None => AVTop
      end
  end.

Definition abs_eval_cast (src_ty dst_ty : btype) (v : abs_val) : abs_val :=
  match v with
  | AVBot => AVBot
  | _ =>
      match src_ty, dst_ty with
      | BTpointer _ false, BTpointer _ false =>
          match v with
          | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop => v
          | _ => AVTop
          end
      | BTfloat BF64 false, BTfloat BF64 false =>
          match v with
          | AVFloat64 | AVFloat64Fin _ _ => v
          | _ => AVTop
          end
      | BTfloat BF32 false, BTfloat BF32 false =>
          match v with
          | AVFloat32 | AVFloat32Fin _ _ => v
          | _ => AVTop
          end
      | BTfloat BF32 false, BTfloat BF64 false =>
          match v with
          | AVFloat32 => AVFloat64
          | AVFloat32Fin lo hi =>
              if f_fin_in_range f64_fin_max lo hi then AVFloat64Fin lo hi else AVFloat64
          | _ => AVTop
          end
      | BTfloat BF64 false, BTfloat BF32 false =>
          match v with
          | AVFloat64 => AVFloat32
          | AVFloat64Fin lo hi =>
              if f_fin_in_range f32_fin_max lo hi then AVFloat32Fin lo hi else AVFloat32
          | _ => AVTop
          end
      | BTfloat BF64 false, _ =>
          match v, dst_ty with
          | AVFloat64, BTint BIBool _ false => AVUInt 0 1
          | AVFloat64Fin lo hi, _ => abs_eval_float_to_int lo hi dst_ty
          | _, _ => AVTop
          end
      | BTfloat BF32 false, _ =>
          match v, dst_ty with
          | AVFloat32, BTint BIBool _ false => AVUInt 0 1
          | AVFloat32Fin lo hi, _ => abs_eval_float_to_int lo hi dst_ty
          | _, _ => AVTop
          end
      | _, _ =>
          let rng_opt :=
            match src_ty, v with
            | BTint _ BSigned false, AVInt lo hi =>
                if Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max then Some (lo, hi) else None
            | BTint _ BUnsigned false, AVUInt lo hi =>
                if Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max then Some (lo, hi) else None
            | BTlong BSigned false, AVI64 lo hi =>
                if Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max then Some (lo, hi) else None
            | BTlong BUnsigned false, AVU64 lo hi =>
                if Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max then Some (lo, hi) else None
            | _, _ => None
            end in
          match rng_opt, int_bounds_of_btype dst_ty with
          | Some (lo, hi), Some (is64, is_sg, dmin, dmax) =>
              match dst_ty with
              | BTint BIBool _ false =>
                  if Z.eqb lo 0 && Z.eqb hi 0 then AVUInt 0 0
                  else if Z.ltb 0 lo || Z.ltb hi 0 then AVUInt 1 1
                  else AVUInt 0 1
              | _ =>
                  if Z.leb dmin lo && Z.leb hi dmax then
                    if is64 then (if is_sg then AVI64 lo hi else AVU64 lo hi)
                    else (if is_sg then AVInt lo hi else AVUInt lo hi)
                  else if negb is_sg then
                    if is64 then AVU64 0 dmax else AVUInt 0 dmax
                  else
                    if is64 then AVI64 dmin dmax else AVInt dmin dmax
              end
          | Some (lo, hi), None =>
              match dst_ty with
              | BTfloat BF64 false =>
                  match int_to_f_fin_bounds f64_fin_max lo hi with
                  | Some (flo, fhi) => AVFloat64Fin flo fhi
                  | None => AVFloat64
                  end
              | BTfloat BF32 false =>
                  match int_to_f_fin_bounds f32_fin_max lo hi with
                  | Some (flo, fhi) => AVFloat32Fin flo fhi
                  | None => AVFloat32
                  end
              | BTpointer _ false =>
                  if Z.eqb lo 0 && Z.eqb hi 0 then AVNull else AVTop
              | _ => AVTop
              end
          | _, _ => AVTop
          end
      end
  end.

Definition abs_eval_int_binop (op : bbinop) (t1 t2 ty : btype) (v1 v2 : abs_val) : abs_val :=
  if is_cmp_binop op then
    match ty with
    | BTint BI32 BSigned false =>
        match binarith_btype t1 t2 with
        | Some tc =>
            let v1' := if btype_eqb t1 tc then v1 else abs_eval_cast t1 tc v1 in
            let v2' := if btype_eqb t2 tc then v2 else abs_eval_cast t2 tc v2 in
            abs_eval_binop op v1' v2'
        | None =>
            match op, t1, t2 with
            | (BEq | BNe), BTpointer _ false, BTpointer _ false =>
                match v1, v2 with
                | AVBot, _ | _, AVBot => AVBot
                | _, _ => AVInt 0 1
                end
            | _, BTfloat BF64 false, BTfloat BF64 false =>
                match v1, v2 with
                | AVBot, _ | _, AVBot => AVBot
                | (AVFloat64 | AVFloat64Fin _ _), (AVFloat64 | AVFloat64Fin _ _) => AVInt 0 1
                | _, _ => AVTop
                end
            | _, BTfloat BF32 false, BTfloat BF32 false =>
                match v1, v2 with
                | AVBot, _ | _, AVBot => AVBot
                | (AVFloat32 | AVFloat32Fin _ _), (AVFloat32 | AVFloat32Fin _ _) => AVInt 0 1
                | _, _ => AVTop
                end
            | _, _, _ => AVTop
            end
        end
    | _ => AVTop
    end
  else if is_shift_binop op then
    match shift_lhs_btype t1 with
    | Some lhs_ty =>
        if btype_eqb lhs_ty ty && is_int_btype t2 then
          let v1' := if btype_eqb t1 lhs_ty then v1 else abs_eval_cast t1 lhs_ty v1 in
          abs_eval_shift op v1' v2
        else AVTop
    | None => AVTop
    end
  else
    match binarith_btype t1 t2 with
    | Some tc =>
        if btype_eqb tc ty then
          let v1' := if btype_eqb t1 tc then v1 else abs_eval_cast t1 tc v1 in
          let v2' := if btype_eqb t2 tc then v2 else abs_eval_cast t2 tc v2 in
          abs_eval_binop op v1' v2'
        else AVTop
    | None =>
        match op, t1, t2, ty with
        | (BAdd | BSub | BMul | BDiv), BTfloat BF64 false, BTfloat BF64 false, BTfloat BF64 false =>
            match v1, v2 with
            | AVBot, _ | _, AVBot => AVBot
            | AVFloat64Fin l1 h1, AVFloat64Fin l2 h2 =>
                match f_fin_binop f64_fin_max op l1 h1 l2 h2 with
                | Some (lo, hi) => AVFloat64Fin lo hi
                | None => AVFloat64
                end
            | AVFloat64, AVFloat64 | AVFloat64, AVFloat64Fin _ _ | AVFloat64Fin _ _, AVFloat64 => AVFloat64
            | _, _ => AVTop
            end
        | (BAdd | BSub | BMul | BDiv), BTfloat BF32 false, BTfloat BF32 false, BTfloat BF32 false =>
            match v1, v2 with
            | AVBot, _ | _, AVBot => AVBot
            | AVFloat32Fin l1 h1, AVFloat32Fin l2 h2 =>
                match f_fin_binop f32_fin_max op l1 h1 l2 h2 with
                | Some (lo, hi) => AVFloat32Fin lo hi
                | None => AVFloat32
                end
            | AVFloat32, AVFloat32 | AVFloat32, AVFloat32Fin _ _ | AVFloat32Fin _ _, AVFloat32 => AVFloat32
            | _, _ => AVTop
            end
        | _, _, _, _ => AVTop
        end
    end.

Fixpoint abs_eval_expr (ae : abs_env) (e : clight_expr) : abs_val :=
  match e with
  | KEConstInt v (BTint BI32 BSigned false) =>
      if Z.leb i32_min v && Z.leb v i32_max then AVInt v v else AVTop
  | KEConstInt v (BTint BI16 BSigned false) =>
      if Z.leb i16_min v && Z.leb v i16_max then AVInt v v else AVTop
  | KEConstInt v (BTint BI8 BSigned false) =>
      if Z.leb i8_min v && Z.leb v i8_max then AVInt v v else AVTop
  | KEConstInt v (BTint BI32 BUnsigned false) =>
      if Z.leb 0 v && Z.leb v u32_max then AVUInt v v else AVTop
  | KEConstInt v (BTint BI16 BUnsigned false) =>
      if Z.leb 0 v && Z.leb v u16_max then AVUInt v v else AVTop
  | KEConstInt v (BTint BI8 BUnsigned false) =>
      if Z.leb 0 v && Z.leb v u8_max then AVUInt v v else AVTop
  | KEConstInt v (BTint BIBool _ false) =>
      if Z.leb 0 v && Z.leb v 1 then AVUInt v v else AVTop
  | KEConstLong v (BTlong BSigned false) =>
      if Z.leb i64_min v && Z.leb v i64_max then AVI64 v v else AVTop
  | KEConstLong v (BTlong BUnsigned false) =>
      if Z.leb 0 v && Z.leb v u64_max then AVU64 v v else AVTop
  | KEConstLong v (BTpointer _ false) =>
      if Z.eqb v 0 then AVNull else AVTop
  | KEConstFloat32 bits (BTfloat BF32 false) =>
      match f32_bits_to_fin_bounds bits with
      | Some (lo, hi) => AVFloat32Fin lo hi
      | None => AVFloat32
      end
  | KEConstFloat64 bits (BTfloat BF64 false) =>
      match f64_bits_to_fin_bounds bits with
      | Some (lo, hi) => AVFloat64Fin lo hi
      | None => AVFloat64
      end
  | KETemp tid (BTint _ _ false)
  | KETemp tid (BTlong _ false)
  | KETemp tid (BTpointer _ false)
  | KETemp tid (BTfloat _ false) =>
      if Z.gtb tid 0 then ae_get ae tid else AVTop
  | KEUnop BNeg a (BTfloat BF64 false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVFloat64Fin lo hi => if Z.leb lo hi then AVFloat64Fin (-hi) (-lo) else AVFloat64
      | AVFloat64 => AVFloat64
      | _ => AVTop
      end
  | KEUnop BNeg a (BTfloat BF32 false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVFloat32Fin lo hi => if Z.leb lo hi then AVFloat32Fin (-hi) (-lo) else AVFloat32
      | AVFloat32 => AVFloat32
      | _ => AVTop
      end
  | KEUnop BNeg a (BTint BI32 BSigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVInt lo hi => if Z.leb lo hi then AVInt (-hi) (-lo) else AVTop
      | _ => AVTop
      end
  | KEUnop BNeg a (BTint BI32 BUnsigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVUInt lo hi =>
          if Z.eqb lo 0 && Z.eqb hi 0 then AVUInt 0 0
          else if Z.ltb 0 lo && Z.leb lo hi && Z.leb hi u32_max then
            AVUInt (u32_max + 1 - hi) (u32_max + 1 - lo)
          else AVUInt 0 u32_max
      | _ => AVTop
      end
  | KEUnop BNeg a (BTlong BSigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVI64 lo hi => if Z.leb lo hi then AVI64 (-hi) (-lo) else AVTop
      | _ => AVTop
      end
  | KEUnop BNeg a (BTlong BUnsigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVU64 _ _ => AVU64 0 u64_max
      | _ => AVTop
      end
  | KEUnop BNotint a (BTint BI32 BSigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVInt lo hi => if Z.leb lo hi then AVInt (-hi - 1) (-lo - 1) else AVTop
      | _ => AVTop
      end
  | KEUnop BNotint a (BTint BI32 BUnsigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVUInt lo hi =>
          if Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max then
            AVUInt (u32_max - hi) (u32_max - lo)
          else AVTop
      | _ => AVTop
      end
  | KEUnop BNotint a (BTlong BSigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVI64 lo hi => if Z.leb lo hi then AVI64 (-hi - 1) (-lo - 1) else AVTop
      | _ => AVTop
      end
  | KEUnop BNotint a (BTlong BUnsigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVU64 lo hi =>
          if Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max then
            AVU64 (u64_max - hi) (u64_max - lo)
          else AVTop
      | _ => AVTop
      end
  | KEUnop BNotbool a (BTint BI32 BSigned false) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | _ => AVInt 0 1
      end
  | KECast a dst_ty =>
      abs_eval_cast (clight_typeof a) dst_ty (abs_eval_expr ae a)
  | KEBinop op a b (BTint BI32 BSigned false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTint BI32 BSigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTint BI32 BUnsigned false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTint BI32 BUnsigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BSigned false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTlong BSigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BUnsigned false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTlong BUnsigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTfloat BF64 false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTfloat BF64 false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTfloat BF32 false) =>
      abs_eval_int_binop op (clight_typeof a) (clight_typeof b)
        (BTfloat BF32 false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTpointer et false) =>
      let esz := btype_elem_size et in
      if Z.ltb 0 esz then abs_eval_ptr_arith op esz (abs_eval_expr ae a) (abs_eval_expr ae b)
      else AVTop
  | _ => AVTop
  end.

(* ========================================================================= *)
(* 4. UB-freedom guards for all integer widths, bitwise, casts, and pointers *)
(* ========================================================================= *)

Definition abs_binop_ub_free_i32s (op : bbinop) (l1 h1 l2 h2 : Z) : bool :=
  if negb (Z.leb l1 h1 && Z.leb l2 h2 &&
           Z.leb i32_min l1 && Z.leb h1 i32_max &&
           Z.leb i32_min l2 && Z.leb h2 i32_max) then false
  else
    match op with
    | BAdd => Z.leb i32_min (l1 + l2) && Z.leb (h1 + h2) i32_max
    | BSub => Z.leb i32_min (l1 - h2) && Z.leb (h1 - l2) i32_max
    | BMul => av_is_i32_safe (abs_eval_binop_itv BMul l1 h1 l2 h2)
    | BDiv | BMod =>
        (Z.ltb 0 l2 || Z.ltb h2 0) &&
        negb (Z.leb l1 i32_min && Z.leb (-1) h2 && Z.leb l2 (-1))
    | BShl =>
        Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31 &&
        Z.leb (Z.shiftl h1 h2) i32_max
    | BShr =>
        Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32
    | BAnd | BOr | BXor | BEq | BNe | BLt | BGt | BLe | BGe => true
    end.

Definition abs_binop_ub_free_u32 (op : bbinop) (l1 h1 l2 h2 : Z) : bool :=
  if negb (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max) then false
  else
    match op with
    | BDiv | BMod => Z.ltb 0 l2
    | BShl | BShr => Z.ltb h2 32
    | _ => true
    end.

Definition abs_binop_ub_free_i64s (op : bbinop) (l1 h1 l2 h2 : Z) : bool :=
  if negb (Z.leb l1 h1 && Z.leb l2 h2 &&
           Z.leb i64_min l1 && Z.leb h1 i64_max &&
           Z.leb i64_min l2 && Z.leb h2 i64_max) then false
  else
    match op with
    | BAdd => Z.leb i64_min (l1 + l2) && Z.leb (h1 + h2) i64_max
    | BSub => Z.leb i64_min (l1 - h2) && Z.leb (h1 - l2) i64_max
    | BMul => av_is_i64_safe (abs_eval_binop_i64 BMul l1 h1 l2 h2)
    | BDiv | BMod =>
        (Z.ltb 0 l2 || Z.ltb h2 0) &&
        negb (Z.leb l1 i64_min && Z.leb (-1) h2 && Z.leb l2 (-1))
    | BShl =>
        Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 63 &&
        Z.leb (Z.shiftl h1 h2) i64_max
    | BShr =>
        Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 64
    | BAnd | BOr | BXor | BEq | BNe | BLt | BGt | BLe | BGe => true
    end.

Definition abs_binop_ub_free_u64 (op : bbinop) (l1 h1 l2 h2 : Z) : bool :=
  if negb (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max) then false
  else
    match op with
    | BDiv | BMod => Z.ltb 0 l2
    | BShl | BShr => Z.ltb h2 64
    | _ => true
    end.

Definition abs_shift_ub_free (op : bbinop) (v1 v2 : abs_val) : bool :=
  match v1, v2 with
  | AVBot, _ | _, AVBot => true
  | _, _ =>
      match av_shift_amt v2 with
      | None => false
      | Some (l2, h2) =>
          match v1 with
          | AVInt l1 h1 =>
              Z.leb l1 h1 && Z.leb i32_min l1 && Z.leb h1 i32_max &&
              Z.leb 0 l1 &&
              match op with
              | BShl => Z.ltb h2 31 && Z.leb (Z.shiftl h1 h2) i32_max
              | BShr => Z.ltb h2 32
              | _ => false
              end
          | AVUInt l1 h1 =>
              Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
              match op with
              | BShl | BShr => Z.ltb h2 32
              | _ => false
              end
          | AVI64 l1 h1 =>
              Z.leb l1 h1 && Z.leb i64_min l1 && Z.leb h1 i64_max &&
              Z.leb 0 l1 &&
              match op with
              | BShl => Z.ltb h2 63 && Z.leb (Z.shiftl h1 h2) i64_max
              | BShr => Z.ltb h2 64
              | _ => false
              end
          | AVU64 l1 h1 =>
              Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
              match op with
              | BShl | BShr => Z.ltb h2 64
              | _ => false
              end
          | _ => false
          end
      end
  end.

Definition abs_binop_ub_free (op : bbinop) (v1 v2 : abs_val) : bool :=
  if is_shift_binop op then abs_shift_ub_free op v1 v2
  else
    match v1, v2 with
    | AVBot, _ | _, AVBot => true
    | AVInt l1 h1, AVInt l2 h2 => abs_binop_ub_free_i32s op l1 h1 l2 h2
    | AVUInt l1 h1, AVUInt l2 h2 => abs_binop_ub_free_u32 op l1 h1 l2 h2
    | AVI64 l1 h1, AVI64 l2 h2 => abs_binop_ub_free_i64s op l1 h1 l2 h2
    | AVU64 l1 h1, AVU64 l2 h2 => abs_binop_ub_free_u64 op l1 h1 l2 h2
    | AVPtr _ ol oh sz, AVInt l2 h2 =>
        match op with
        | BAdd => Z.leb ol oh && Z.leb l2 h2 && Z.leb 0 (ol + l2) && Z.leb (oh + h2) sz
        | BSub => Z.leb ol oh && Z.leb l2 h2 && Z.leb 0 (ol - h2) && Z.leb (oh - l2) sz
        | _ => false
        end
    | _, _ => false
    end.

Definition abs_ptr_arith_ub_free (op : bbinop) (esz : Z) (vp vi : abs_val) : bool :=
  if negb (Z.ltb 0 esz) then false
  else
    match vp, vi with
    | AVBot, _ | _, AVBot => true
    | AVPtr _ ol oh sz, AVInt l2 h2 =>
        Z.leb ol oh && Z.leb l2 h2 &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (oh + h2 * esz) sz
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (oh - l2 * esz) sz
        | _ => false
        end
    | AVPtr _ ol oh sz, AVUInt l2 h2 =>
        Z.leb ol oh && Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (oh + h2 * esz) sz
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (oh - l2 * esz) sz
        | _ => false
        end
    | AVPtr _ ol oh sz, AVI64 l2 h2 =>
        Z.leb ol oh && Z.leb i64_min l2 && Z.leb l2 h2 && Z.leb h2 i64_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (oh + h2 * esz) sz
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (oh - l2 * esz) sz
        | _ => false
        end
    | AVPtr _ ol oh sz, AVU64 l2 h2 =>
        Z.leb ol oh && Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (oh + h2 * esz) sz
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (oh - l2 * esz) sz
        | _ => false
        end
    | AVPtrBound ol oh rem al, AVInt l2 h2 =>
        Z.leb 0 ol && Z.leb ol oh && Z.ltb 0 al && Z.leb l2 h2 &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (h2 * esz) rem && Z.leb (oh + h2 * esz) u64_max
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (-(l2 * esz)) rem && Z.leb (oh - l2 * esz) u64_max
        | _ => false
        end
    | AVPtrBound ol oh rem al, AVUInt l2 h2 =>
        Z.leb 0 ol && Z.leb ol oh && Z.ltb 0 al && Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (h2 * esz) rem && Z.leb (oh + h2 * esz) u64_max
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (-(l2 * esz)) rem && Z.leb (oh - l2 * esz) u64_max
        | _ => false
        end
    | AVPtrBound ol oh rem al, AVI64 l2 h2 =>
        Z.leb 0 ol && Z.leb ol oh && Z.ltb 0 al && Z.leb i64_min l2 && Z.leb l2 h2 && Z.leb h2 i64_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (h2 * esz) rem && Z.leb (oh + h2 * esz) u64_max
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (-(l2 * esz)) rem && Z.leb (oh - l2 * esz) u64_max
        | _ => false
        end
    | AVPtrBound ol oh rem al, AVU64 l2 h2 =>
        Z.leb 0 ol && Z.leb ol oh && Z.ltb 0 al && Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max &&
        match op with
        | BAdd => Z.leb 0 (ol + l2 * esz) && Z.leb (h2 * esz) rem && Z.leb (oh + h2 * esz) u64_max
        | BSub => Z.leb 0 (ol - h2 * esz) && Z.leb (-(l2 * esz)) rem && Z.leb (oh - l2 * esz) u64_max
        | _ => false
        end
    | _, _ => false
    end.

Definition abs_ptr_deref_safe (av : abs_val) (elem_size : Z) : bool :=
  match av with
  | AVBot => true
  | AVPtr _ ol oh sz =>
      Z.ltb 0 elem_size && Z.leb 0 ol && Z.leb ol oh && Z.leb (oh + elem_size) sz
  | AVPtrBound ol oh rem al =>
      Z.ltb 0 elem_size && Z.leb 0 ol && Z.leb ol oh &&
      Z.leb elem_size rem && Z.ltb 0 al &&
      Z.eqb (Z.modulo al elem_size) 0
  | _ => false
  end.

Definition abs_ptr_deref_aligned (av : abs_val) (elem_size elem_align : Z) : bool :=
  match av with
  | AVBot => true
  | AVPtr _ ol oh sz =>
      Z.ltb 0 elem_size && Z.eqb elem_align 1 &&
      Z.leb 0 ol && Z.leb ol oh && Z.leb (oh + elem_size) sz
  | AVPtrBound ol oh rem al =>
      Z.ltb 0 elem_size && Z.ltb 0 elem_align &&
      Z.leb 0 ol && Z.leb ol oh && Z.leb elem_size rem &&
      Z.ltb 0 al && Z.eqb (Z.modulo al elem_align) 0
  | _ => false
  end.

Definition abs_cast_ub_free (src_ty dst_ty : btype) (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | _ =>
      match src_ty, dst_ty with
      | BTpointer _ false, BTpointer _ false =>
          match v with
          | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop => true
          | _ => false
          end
      | BTint _ BSigned false, BTpointer _ false =>
          match v with
          | AVInt lo hi => Z.eqb lo 0 && Z.eqb hi 0
          | _ => false
          end
      | BTint _ BUnsigned false, BTpointer _ false =>
          match v with
          | AVUInt lo hi => Z.eqb lo 0 && Z.eqb hi 0
          | _ => false
          end
      | BTlong BSigned false, BTpointer _ false =>
          match v with
          | AVI64 lo hi => Z.eqb lo 0 && Z.eqb hi 0
          | _ => false
          end
      | BTlong BUnsigned false, BTpointer _ false =>
          match v with
          | AVU64 lo hi => Z.eqb lo 0 && Z.eqb hi 0
          | _ => false
          end
      | _, _ =>
          match abs_eval_cast src_ty dst_ty v with
          | AVBot | AVInt _ _ | AVUInt _ _ | AVI64 _ _ | AVU64 _ _
          | AVNull | AVFloat32 | AVFloat32Fin _ _ | AVFloat64 | AVFloat64Fin _ _ => true
          | _ => false
          end
      end
  end.

Definition abs_int_binop_ub_free (op : bbinop) (t1 t2 ty : btype) (v1 v2 : abs_val) : bool :=
  if is_cmp_binop op then
    match ty with
    | BTint BI32 BSigned false =>
        match binarith_btype t1 t2 with
        | Some tc =>
            let v1' := if btype_eqb t1 tc then v1 else abs_eval_cast t1 tc v1 in
            let v2' := if btype_eqb t2 tc then v2 else abs_eval_cast t2 tc v2 in
            (btype_eqb t1 tc || abs_cast_ub_free t1 tc v1) &&
            (btype_eqb t2 tc || abs_cast_ub_free t2 tc v2) &&
            abs_binop_ub_free op v1' v2'
        | None =>
            match op, t1, t2 with
            | (BEq | BNe), BTpointer _ false, BTpointer _ false => true
            | _, BTfloat BF64 false, BTfloat BF64 false =>
                match v1, v2 with
                | AVBot, _ | _, AVBot
                | (AVFloat64 | AVFloat64Fin _ _), (AVFloat64 | AVFloat64Fin _ _) => true
                | _, _ => false
                end
            | _, BTfloat BF32 false, BTfloat BF32 false =>
                match v1, v2 with
                | AVBot, _ | _, AVBot
                | (AVFloat32 | AVFloat32Fin _ _), (AVFloat32 | AVFloat32Fin _ _) => true
                | _, _ => false
                end
            | _, _, _ => false
            end
        end
    | _ => false
    end
  else if is_shift_binop op then
    match shift_lhs_btype t1 with
    | Some lhs_ty =>
        let v1' := if btype_eqb t1 lhs_ty then v1 else abs_eval_cast t1 lhs_ty v1 in
        btype_eqb lhs_ty ty && is_int_btype t2 &&
        (btype_eqb t1 lhs_ty || abs_cast_ub_free t1 lhs_ty v1) &&
        abs_shift_ub_free op v1' v2
    | None => false
    end
  else
    match binarith_btype t1 t2 with
    | Some tc =>
        let v1' := if btype_eqb t1 tc then v1 else abs_eval_cast t1 tc v1 in
        let v2' := if btype_eqb t2 tc then v2 else abs_eval_cast t2 tc v2 in
        btype_eqb tc ty &&
        (btype_eqb t1 tc || abs_cast_ub_free t1 tc v1) &&
        (btype_eqb t2 tc || abs_cast_ub_free t2 tc v2) &&
        abs_binop_ub_free op v1' v2'
    | None =>
        match op, t1, t2, ty with
        | (BAdd | BSub | BMul | BDiv), BTfloat BF64 false, BTfloat BF64 false, BTfloat BF64 false =>
            match v1, v2 with
            | AVBot, _ | _, AVBot
            | (AVFloat64 | AVFloat64Fin _ _), (AVFloat64 | AVFloat64Fin _ _) => true
            | _, _ => false
            end
        | (BAdd | BSub | BMul | BDiv), BTfloat BF32 false, BTfloat BF32 false, BTfloat BF32 false =>
            match v1, v2 with
            | AVBot, _ | _, AVBot
            | (AVFloat32 | AVFloat32Fin _ _), (AVFloat32 | AVFloat32Fin _ _) => true
            | _, _ => false
            end
        | _, _, _, _ => false
        end
    end.

Fixpoint abs_expr_ub_free (ae : abs_env) (e : clight_expr) : bool :=
  match e with
  | KEConstInt v (BTint BI32 BSigned false) => Z.leb i32_min v && Z.leb v i32_max
  | KEConstInt v (BTint BI16 BSigned false) => Z.leb i16_min v && Z.leb v i16_max
  | KEConstInt v (BTint BI8 BSigned false) => Z.leb i8_min v && Z.leb v i8_max
  | KEConstInt v (BTint BI32 BUnsigned false) => Z.leb 0 v && Z.leb v u32_max
  | KEConstInt v (BTint BI16 BUnsigned false) => Z.leb 0 v && Z.leb v u16_max
  | KEConstInt v (BTint BI8 BUnsigned false) => Z.leb 0 v && Z.leb v u8_max
  | KEConstInt v (BTint BIBool _ false) => Z.leb 0 v && Z.leb v 1
  | KEConstInt v (BTpointer _ false) => Z.eqb v 0
  | KEConstLong v (BTlong BSigned false) => Z.leb i64_min v && Z.leb v i64_max
  | KEConstLong v (BTlong BUnsigned false) => Z.leb 0 v && Z.leb v u64_max
  | KEConstLong v (BTpointer _ false) => Z.eqb v 0
  | KEConstFloat32 _ (BTfloat BF32 false) => true
  | KEConstFloat64 _ (BTfloat BF64 false) => true
  | KETemp tid (BTint _ BSigned false) => Z.gtb tid 0 && av_is_i32_safe (ae_get ae tid)
  | KETemp tid (BTint _ BUnsigned false) => Z.gtb tid 0 && av_is_u32_safe (ae_get ae tid)
  | KETemp tid (BTlong BSigned false) => Z.gtb tid 0 && av_is_i64_safe (ae_get ae tid)
  | KETemp tid (BTlong BUnsigned false) => Z.gtb tid 0 && av_is_u64_safe (ae_get ae tid)
  | KETemp tid (BTpointer _ false) =>
      Z.gtb tid 0 &&
      match ae_get ae tid with
      | AVBot | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop => true
      | _ => false
      end
  | KETemp tid (BTfloat BF64 false) =>
      Z.gtb tid 0 &&
      match ae_get ae tid with
      | AVBot | AVFloat64 | AVFloat64Fin _ _ => true
      | _ => false
      end
  | KETemp tid (BTfloat BF32 false) =>
      Z.gtb tid 0 &&
      match ae_get ae tid with
      | AVBot | AVFloat32 | AVFloat32Fin _ _ => true
      | _ => false
      end
  | KEUnop BNeg a (BTfloat BF64 false) =>
      btype_eqb (clight_typeof a) (BTfloat BF64 false) &&
      abs_expr_ub_free ae a &&
      match abs_eval_expr ae a with
      | AVBot | AVFloat64 | AVFloat64Fin _ _ => true
      | _ => false
      end
  | KEUnop BNeg a (BTfloat BF32 false) =>
      btype_eqb (clight_typeof a) (BTfloat BF32 false) &&
      abs_expr_ub_free ae a &&
      match abs_eval_expr ae a with
      | AVBot | AVFloat32 | AVFloat32Fin _ _ => true
      | _ => false
      end
  | KEUnop BNeg a (BTint BI32 BSigned false) =>
      btype_eqb (clight_typeof a) (BTint BI32 BSigned false) &&
      abs_expr_ub_free ae a &&
      match abs_eval_expr ae a with
      | AVBot => true
      | AVInt lo hi => Z.leb lo hi && Z.ltb i32_min lo && Z.leb hi i32_max
      | _ => false
      end
  | KEUnop BNeg a (BTint BI32 BUnsigned false) =>
      btype_eqb (clight_typeof a) (BTint BI32 BUnsigned false) &&
      abs_expr_ub_free ae a && av_is_u32_safe (abs_eval_expr ae a)
  | KEUnop BNeg a (BTlong BSigned false) =>
      btype_eqb (clight_typeof a) (BTlong BSigned false) &&
      abs_expr_ub_free ae a &&
      match abs_eval_expr ae a with
      | AVBot => true
      | AVI64 lo hi => Z.leb lo hi && Z.ltb i64_min lo && Z.leb hi i64_max
      | _ => false
      end
  | KEUnop BNeg a (BTlong BUnsigned false) =>
      btype_eqb (clight_typeof a) (BTlong BUnsigned false) &&
      abs_expr_ub_free ae a && av_is_u64_safe (abs_eval_expr ae a)
  | KEUnop BNotint a (BTint BI32 BSigned false) =>
      btype_eqb (clight_typeof a) (BTint BI32 BSigned false) &&
      abs_expr_ub_free ae a && av_is_i32_safe (abs_eval_expr ae a)
  | KEUnop BNotint a (BTint BI32 BUnsigned false) =>
      btype_eqb (clight_typeof a) (BTint BI32 BUnsigned false) &&
      abs_expr_ub_free ae a && av_is_u32_safe (abs_eval_expr ae a)
  | KEUnop BNotint a (BTlong BSigned false) =>
      btype_eqb (clight_typeof a) (BTlong BSigned false) &&
      abs_expr_ub_free ae a && av_is_i64_safe (abs_eval_expr ae a)
  | KEUnop BNotint a (BTlong BUnsigned false) =>
      btype_eqb (clight_typeof a) (BTlong BUnsigned false) &&
      abs_expr_ub_free ae a && av_is_u64_safe (abs_eval_expr ae a)
  | KEUnop BNotbool a (BTint BI32 BSigned false) =>
      abs_expr_ub_free ae a &&
      match clight_typeof a, abs_eval_expr ae a with
      | BTint _ BSigned false, v => av_is_i32_safe v
      | BTint _ BUnsigned false, v => av_is_u32_safe v
      | BTlong BSigned false, v => av_is_i64_safe v
      | BTlong BUnsigned false, v => av_is_u64_safe v
      | BTpointer _ false, _ => true
      | BTfloat BF64 false, (AVBot | AVFloat64 | AVFloat64Fin _ _) => true
      | BTfloat BF32 false, (AVBot | AVFloat32 | AVFloat32Fin _ _) => true
      | _, _ => false
      end
  | KECast a dst_ty =>
      abs_expr_ub_free ae a && abs_cast_ub_free (clight_typeof a) dst_ty (abs_eval_expr ae a)
  | KEBinop op a b (BTint BI32 BSigned false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTint BI32 BSigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTint BI32 BUnsigned false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTint BI32 BUnsigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BSigned false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTlong BSigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BUnsigned false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTlong BUnsigned false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTfloat BF64 false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTfloat BF64 false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTfloat BF32 false) =>
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_int_binop_ub_free op (clight_typeof a) (clight_typeof b)
        (BTfloat BF32 false) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTpointer et false) =>
      btype_eqb (clight_typeof a) (BTpointer et false) &&
      is_int_btype (clight_typeof b) &&
      (match clight_typeof b, abs_eval_expr ae b with
       | BTint (BI8 | BI16 | BIBool) _ false, AVUInt _ h2 => Z.leb h2 i32_max
       | _, _ => true
       end) &&
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_ptr_arith_ub_free op (btype_elem_size et) (abs_eval_expr ae a) (abs_eval_expr ae b)
  | _ => false
  end.

(* ========================================================================= *)
(* 5. Concretization (gamma) & CompCert 3.18 soundness proofs                *)
(* ========================================================================= *)

Definition gamma_val (mb : Z -> block * Z) (blk_size : block -> Z)
  (av : abs_val) (v : val) : Prop :=
  match av with
  | AVBot => False
  | AVTop => True
  | AVInt lo hi => exists n, v = Vint n /\ lo <= Int.signed n <= hi
  | AVUInt lo hi => exists n, v = Vint n /\ lo <= Int.unsigned n <= hi
  | AVI64 lo hi => exists n, v = Vlong n /\ lo <= Int64.signed n <= hi
  | AVU64 lo hi => exists n, v = Vlong n /\ lo <= Int64.unsigned n <= hi
  | AVPtr bid ol oh sz =>
      exists ofs,
        v = Vptr (fst (mb bid)) ofs /\
        snd (mb bid) = sz /\
        blk_size (fst (mb bid)) = sz /\
        ol <= Ptrofs.unsigned ofs <= oh
  | AVPtrBound ol oh rem al =>
      exists b ofs,
        v = Vptr b ofs /\
        0 <= ol /\ ol <= Ptrofs.unsigned ofs <= oh /\
        Ptrofs.unsigned ofs + rem <= blk_size b /\
        0 < al /\ (al | Ptrofs.unsigned ofs)
  | AVNull => v = Vlong Int64.zero
  | AVPtrOpt ol oh rem al =>
      v = Vlong Int64.zero \/
      exists b ofs,
        v = Vptr b ofs /\
        0 <= ol /\ ol <= Ptrofs.unsigned ofs <= oh /\
        Ptrofs.unsigned ofs + rem <= blk_size b /\
        0 < al /\ (al | Ptrofs.unsigned ofs)
  | AVFloat32 => exists f, v = Vsingle f
  | AVFloat32Fin lo hi => exists f, v = Vsingle f /\ f32_in_bounds lo hi f
  | AVFloat64 => exists f, v = Vfloat f
  | AVFloat64Fin lo hi => exists f, v = Vfloat f /\ f64_in_bounds lo hi f
  end.

Definition gamma_env (mb : Z -> block * Z) (blk_size : block -> Z)
  (ae : abs_env) (le : Clight.temp_env) : Prop :=
  forall id,
    id > 0 ->
    ae_get ae id <> AVTop ->
    exists v,
      Maps.PTree.get (pos_of_z id) le = Some v /\
      gamma_val mb blk_size (ae_get ae id) v.

Lemma gamma_env_get : forall mb bs ae le id,
  gamma_env mb bs ae le ->
  id > 0 ->
  ae_get ae id <> AVTop ->
  exists v, Maps.PTree.get (pos_of_z id) le = Some v /\
            gamma_val mb bs (ae_get ae id) v.
Proof.
  intros mb bs ae le id Hge Hid Hnt. apply Hge; assumption.
Qed.

Lemma gamma_env_set : forall mb bs ae le id av v,
  gamma_env mb bs ae le ->
  id > 0 ->
  gamma_val mb bs av v ->
  gamma_env mb bs (ae_set ae id av) (Maps.PTree.set (pos_of_z id) v le).
Proof.
  intros mb bs ae le id av v Hge Hid Hgv k Hk Hnt.
  unfold ae_set in *; simpl in *.
  destruct (Z.eqb id k) eqn:E.
  - apply Z.eqb_eq in E. subst k.
    exists v. rewrite Maps.PTree.gss. split; [reflexivity | exact Hgv].
  - apply Z.eqb_neq in E.
    rewrite Maps.PTree.gso.
    + apply Hge; assumption.
    + intro Heq. apply E.
      unfold pos_of_z in Heq.
      destruct id; destruct k; simpl in *; try lia; congruence.
Qed.

Theorem av_le_sound : forall mb bs v1 v2 x,
  av_le v1 v2 = true ->
  gamma_val mb bs v1 x ->
  gamma_val mb bs v2 x.
Proof.
  intros mb bs v1 v2 x Hle Hg.
  destruct v1, v2; simpl in *; try contradiction; try exact I; try discriminate.
  - (* AVInt / AVInt *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[_ Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [n [Hv [H1 H2]]]. exists n. split; [exact Hv | lia].
  - (* AVUInt / AVUInt *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[_ _] _] Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [n [Hv [H1 H2]]]. exists n. split; [exact Hv | lia].
  - (* AVI64 / AVI64 *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[_ Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [n [Hv [H1 H2]]]. exists n. split; [exact Hv | lia].
  - (* AVU64 / AVU64 *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[_ _] _] Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [n [Hv [H1 H2]]]. exists n. split; [exact Hv | lia].
  - (* AVPtr / AVPtr *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[Hb Hs] _] Hl] Hh].
    apply Z.eqb_eq in Hb. apply Z.eqb_eq in Hs.
    apply Z.leb_le in Hl. apply Z.leb_le in Hh. subst.
    destruct Hg as [ofs [Hv [Hsz [Hbs [H1 H2]]]]].
    exists ofs. repeat split; try assumption; lia.
  - (* AVPtr / AVPtrBound *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[Hz Hl] _] Hh] Hr] Ha].
    apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    apply Z.leb_le in Hr.
    destruct Hg as [ofs [Hv [Hsz [Hbs [H1 H2]]]]].
    apply orb_true_iff in Ha. destruct Ha as [Ha1 | Ha2].
    + apply Z.eqb_eq in Ha1. subst.
      exists (fst (mb base_id)), ofs. repeat split; try assumption; try lia.
      apply Z.divide_1_l.
    + repeat rewrite andb_true_iff in Ha2. destruct Ha2 as [[Hpos Heq] Hmod].
      apply Z.ltb_lt in Hpos. apply Z.eqb_eq in Heq. apply Z.eqb_eq in Hmod.
      exists (fst (mb base_id)), ofs. repeat split; try assumption; try lia.
      replace (Ptrofs.unsigned ofs) with off_lo by lia.
      apply Z.mod_divide; [lia | exact Hmod].
  - (* AVPtr / AVPtrOpt *)
    right.
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[Hz Hl] _] Hh] Hr] Ha].
    apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    apply Z.leb_le in Hr.
    destruct Hg as [ofs [Hv [Hsz [Hbs [H1 H2]]]]].
    apply orb_true_iff in Ha. destruct Ha as [Ha1 | Ha2].
    + apply Z.eqb_eq in Ha1. subst.
      exists (fst (mb base_id)), ofs. repeat split; try assumption; try lia.
      apply Z.divide_1_l.
    + repeat rewrite andb_true_iff in Ha2. destruct Ha2 as [[Hpos Heq] Hmod].
      apply Z.ltb_lt in Hpos. apply Z.eqb_eq in Heq. apply Z.eqb_eq in Hmod.
      exists (fst (mb base_id)), ofs. repeat split; try assumption; try lia.
      replace (Ptrofs.unsigned ofs) with off_lo by lia.
      apply Z.mod_divide; [lia | exact Hmod].
  - (* AVPtrBound / AVPtrBound *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[[Hz Hl] _] Hh] Hr] Ha] Hmod].
    apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    apply Z.leb_le in Hr. apply Z.ltb_lt in Ha. apply Z.eqb_eq in Hmod.
    destruct Hg as [b [ofs [Hv [H0 [[H1 H2] [Hrem [Ha1 Hdiv]]]]]]].
    exists b, ofs. repeat split; try assumption; try lia.
    eapply Z.divide_trans; [| exact Hdiv].
    apply Z.mod_divide; [lia | exact Hmod].
  - (* AVPtrBound / AVPtrOpt *)
    right.
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[[Hz Hl] _] Hh] Hr] Ha] Hmod].
    apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    apply Z.leb_le in Hr. apply Z.ltb_lt in Ha. apply Z.eqb_eq in Hmod.
    destruct Hg as [b [ofs [Hv [H0 [[H1 H2] [Hrem [Ha1 Hdiv]]]]]]].
    exists b, ofs. repeat split; try assumption; try lia.
    eapply Z.divide_trans; [| exact Hdiv].
    apply Z.mod_divide; [lia | exact Hmod].
  - (* AVNull / AVNull *)
    exact Hg.
  - (* AVNull / AVPtrOpt *)
    left. exact Hg.
  - (* AVPtrOpt / AVPtrOpt *)
    destruct Hg as [Hnull | [b [ofs [Hv [H0 [[H1 H2] [Hrem [Ha1 Hdiv]]]]]]]].
    + left. exact Hnull.
    + right.
      repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[[Hz Hl] _] Hh] Hr] Ha] Hmod].
      apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
      apply Z.leb_le in Hr. apply Z.ltb_lt in Ha. apply Z.eqb_eq in Hmod.
      exists b, ofs. repeat split; try assumption; try lia.
      eapply Z.divide_trans; [| exact Hdiv].
      apply Z.mod_divide; [lia | exact Hmod].
  - (* AVFloat32 / AVFloat32 *)
    exact Hg.
  - (* AVFloat32Fin / AVFloat32 *)
    destruct Hg as [f [Hv _]]. exists f. exact Hv.
  - (* AVFloat32Fin / AVFloat32Fin *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[_ Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [f [Hv [Hfin [Hb1 Hb2]]]].
    exists f. split; [exact Hv | split; [exact Hfin |]].
    assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
    assert (Hl' : (IZR lo0 / IZR f_scale <= IZR lo / IZR f_scale)%R)
      by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hs | apply IZR_le; exact Hl]).
    assert (Hh' : (IZR hi / IZR f_scale <= IZR hi0 / IZR f_scale)%R)
      by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hs | apply IZR_le; exact Hh]).
    lra.
  - (* AVFloat64 / AVFloat64 *)
    exact Hg.
  - (* AVFloat64Fin / AVFloat64 *)
    destruct Hg as [f [Hv _]]. exists f. exact Hv.
  - (* AVFloat64Fin / AVFloat64Fin *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[_ Hl] Hh].
    apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    destruct Hg as [f [Hv [Hfin [Hb1 Hb2]]]].
    exists f. split; [exact Hv | split; [exact Hfin |]].
    assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
    assert (Hl' : (IZR lo0 / IZR f_scale <= IZR lo / IZR f_scale)%R)
      by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hs | apply IZR_le; exact Hl]).
    assert (Hh' : (IZR hi / IZR f_scale <= IZR hi0 / IZR f_scale)%R)
      by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hs | apply IZR_le; exact Hh]).
    lra.
Qed.

Lemma ae_le_lookup : forall ae1 ae2 k,
  ae_le ae1 ae2 = true ->
  av_le (ae_get ae1 k) (ae_get ae2 k) = true.
Proof.
  intros ae1 ae2 k. induction ae2 as [|[k2 v2] tl IH]; simpl; intro H.
  - destruct (ae_get ae1 k); reflexivity.
  - apply andb_true_iff in H. destruct H as [Hhd Htl].
    destruct (Z.eqb k2 k) eqn:E.
    + apply Z.eqb_eq in E. subst k2. exact Hhd.
    + apply IH. exact Htl.
Qed.

Theorem ae_le_sound : forall mb bs ae1 ae2 le,
  ae_le ae1 ae2 = true ->
  gamma_env mb bs ae1 le ->
  gamma_env mb bs ae2 le.
Proof.
  intros mb bs ae1 ae2 le Hle Hg id Hid Hnt.
  pose proof (ae_le_lookup ae1 ae2 id Hle) as Hv.
  destruct (ae_get ae1 id) eqn:E1;
    try (destruct (Hg id Hid ltac:(rewrite E1; discriminate)) as [v [Hget Hgv]];
         exists v; split; [exact Hget | eapply av_le_sound; [exact Hv | rewrite E1 in Hgv; exact Hgv]]).
  destruct (ae_get ae2 id) eqn:E2; try discriminate; contradiction.
Qed.

