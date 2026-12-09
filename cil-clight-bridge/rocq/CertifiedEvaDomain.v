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

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding.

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
      Z.leb r2 (s1 - h1) && Z.eqb a2 1
  | AVPtrBound l1 h1 r1 a1, AVPtrBound l2 h2 r2 a2 =>
      Z.leb 0 l2 && Z.leb l2 l1 && Z.leb l1 h1 && Z.leb h1 h2 &&
      Z.leb r2 r1 && Z.ltb 0 a2 && Z.eqb (Z.modulo a1 a2) 0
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
      if Z.ltb 0 l2 then AVInt (-(h2 - 1)) (h2 - 1) else AVTop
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
      if Z.ltb 0 l2 then AVI64 (-(h2 - 1)) (h2 - 1) else AVTop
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

Definition abs_eval_binop (op : bbinop) (v1 v2 : abs_val) : abs_val :=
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

Definition abs_eval_cast (src_ty dst_ty : btype) (v : abs_val) : abs_val :=
  match v with
  | AVBot => AVBot
  | _ =>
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
                (* Unsigned narrowing/conversion wraps modulo 2^w *)
                if is64 then AVU64 0 dmax else AVUInt 0 dmax
              else AVTop
          end
      | _, _ => AVTop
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
  | KETemp tid (BTint _ _ false)
  | KETemp tid (BTlong _ false)
  | KETemp tid (BTpointer _ false) =>
      if Z.gtb tid 0 then ae_get ae tid else AVTop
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
      | AVInt _ _ | AVUInt _ _ | AVI64 _ _ | AVU64 _ _ => AVInt 0 1
      | _ => AVTop
      end
  | KECast a dst_ty =>
      abs_eval_cast (clight_typeof a) dst_ty (abs_eval_expr ae a)
  | KEBinop op a b (BTint BI32 BSigned false) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTint BI32 BUnsigned false) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BSigned false) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BUnsigned false) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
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

Definition abs_binop_ub_free (op : bbinop) (v1 v2 : abs_val) : bool :=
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

Definition is_cmp_binop (op : bbinop) : bool :=
  match op with
  | BEq | BNe | BLt | BGt | BLe | BGe => true
  | _ => false
  end.

Definition abs_cast_ub_free (src_ty dst_ty : btype) (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | _ =>
      match abs_eval_cast src_ty dst_ty v with
      | AVBot | AVInt _ _ | AVUInt _ _ | AVI64 _ _ | AVU64 _ _ => true
      | _ => false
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
  | KEConstLong v (BTlong BSigned false) => Z.leb i64_min v && Z.leb v i64_max
  | KEConstLong v (BTlong BUnsigned false) => Z.leb 0 v && Z.leb v u64_max
  | KETemp tid (BTint _ BSigned false) => Z.gtb tid 0 && av_is_i32_safe (ae_get ae tid)
  | KETemp tid (BTint _ BUnsigned false) => Z.gtb tid 0 && av_is_u32_safe (ae_get ae tid)
  | KETemp tid (BTlong BSigned false) => Z.gtb tid 0 && av_is_i64_safe (ae_get ae tid)
  | KETemp tid (BTlong BUnsigned false) => Z.gtb tid 0 && av_is_u64_safe (ae_get ae tid)
  | KETemp tid (BTpointer _ false) =>
      Z.gtb tid 0 &&
      match ae_get ae tid with
      | AVBot | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ => true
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
      | _, _ => false
      end
  | KECast a dst_ty =>
      abs_expr_ub_free ae a && abs_cast_ub_free (clight_typeof a) dst_ty (abs_eval_expr ae a)
  | KEBinop op a b (BTint BI32 BSigned false) =>
      if is_cmp_binop op then
        abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
        btype_eqb (clight_typeof a) (clight_typeof b) &&
        match clight_typeof a with
        | BTint BI32 BSigned false | BTint BI32 BUnsigned false
        | BTlong BSigned false | BTlong BUnsigned false =>
            abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
        | _ => false
        end
      else
        btype_eqb (clight_typeof a) (BTint BI32 BSigned false) &&
        btype_eqb (clight_typeof b) (BTint BI32 BSigned false) &&
        abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
        abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTint BI32 BUnsigned false) =>
      negb (is_cmp_binop op) &&
      btype_eqb (clight_typeof a) (BTint BI32 BUnsigned false) &&
      btype_eqb (clight_typeof b) (BTint BI32 BUnsigned false) &&
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BSigned false) =>
      negb (is_cmp_binop op) &&
      btype_eqb (clight_typeof a) (BTlong BSigned false) &&
      btype_eqb (clight_typeof b) (BTlong BSigned false) &&
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTlong BUnsigned false) =>
      negb (is_cmp_binop op) &&
      btype_eqb (clight_typeof a) (BTlong BUnsigned false) &&
      btype_eqb (clight_typeof b) (BTlong BUnsigned false) &&
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTpointer et false) =>
      btype_eqb (clight_typeof a) (BTpointer et false) &&
      (btype_eqb (clight_typeof b) (BTint BI32 BSigned false) ||
       btype_eqb (clight_typeof b) (BTint BI32 BUnsigned false) ||
       btype_eqb (clight_typeof b) (BTlong BSigned false) ||
       btype_eqb (clight_typeof b) (BTlong BUnsigned false)) &&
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
    apply Z.leb_le in Hr. apply Z.eqb_eq in Ha. subst.
    destruct Hg as [ofs [Hv [Hsz [Hbs [H1 H2]]]]].
    exists (fst (mb base_id)), ofs. repeat split; try assumption; try lia.
    apply Z.divide_1_l.
  - (* AVPtrBound / AVPtrBound *)
    repeat rewrite andb_true_iff in Hle. destruct Hle as [[[[[[Hz Hl] _] Hh] Hr] Ha] Hmod].
    apply Z.leb_le in Hz. apply Z.leb_le in Hl. apply Z.leb_le in Hh.
    apply Z.leb_le in Hr. apply Z.ltb_lt in Ha. apply Z.eqb_eq in Hmod.
    destruct Hg as [b [ofs [Hv [H0 [[H1 H2] [Hrem [Ha1 Hdiv]]]]]]].
    exists b, ofs. repeat split; try assumption; try lia.
    eapply Z.divide_trans; [| exact Hdiv].
    apply Z.mod_divide; [lia | exact Hmod].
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

(* ========================================================================= *)
(* 6. Arithmetic & bitwise helper lemmas for CompCert Int / Int64 / Cop      *)
(* ========================================================================= *)

Lemma z_mul_bounds : forall x y l1 h1 l2 h2,
  l1 <= x <= h1 -> l2 <= y <= h2 ->
  Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2)) <= x * y <=
  Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2)).
Proof.
  intros x y l1 h1 l2 h2 [Hl1 Hh1] [Hl2 Hh2].
  assert (Hstep : forall a b c, b <= c ->
    Z.min (a * b) (a * c) <= a * y <= Z.max (a * b) (a * c) \/ ~ (b <= y <= c)).
  { intros a b c Hbc.
    destruct (Z_le_gt_dec b y); destruct (Z_le_gt_dec y c); try (right; lia).
    left. destruct (Z_le_gt_dec 0 a); split; nia. }
  assert (Hx1 : Z.min (x * l2) (x * h2) <= x * y <= Z.max (x * l2) (x * h2)).
  { destruct (Z_le_gt_dec 0 x); split; nia. }
  assert (Hl2b : Z.min (l1 * l2) (h1 * l2) <= x * l2 <= Z.max (l1 * l2) (h1 * l2)).
  { destruct (Z_le_gt_dec 0 l2); split; nia. }
  assert (Hh2b : Z.min (l1 * h2) (h1 * h2) <= x * h2 <= Z.max (l1 * h2) (h1 * h2)).
  { destruct (Z_le_gt_dec 0 h2); split; nia. }
  lia.
Qed.

(* Clean bit-by-bit proof of Z.land x y <= y for y >= 0 *)
Lemma z_land_le_r_aux : forall n x y,
  0 <= y < 2 ^ Z.of_nat n ->
  0 <= Z.land x y <= y.
Proof.
  induction n as [|n IH]; intros x y [Hy1 Hy2].
  - simpl in Hy2. assert (y = 0) by lia. subst. rewrite Z.land_0_r. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy2 by lia.
    assert (Hdiv : 0 <= Z.div2 y < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (IH (Z.div2 x) (Z.div2 y) Hdiv) as [H1 H2].
    assert (Hland_div : Z.div2 (Z.land x y) = Z.land (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.land_spec, Z.land_spec, !Z.div_pow2_bits by lia. reflexivity. }
    assert (Hland_odd : Z.odd (Z.land x y) = andb (Z.odd x) (Z.odd y)).
    { rewrite <- !Z.bit0_odd. apply Z.land_spec. }
    pose proof (Z.div2_odd (Z.land x y)) as Hd1.
    pose proof (Z.div2_odd y) as Hd2.
    rewrite Hland_div, Hland_odd in Hd1.
    destruct (Z.odd x) eqn:Ex, (Z.odd y) eqn:Ey; rewrite ?Ex, ?Ey in Hd1, Hd2;
      cbv [Z.b2z andb] in Hd1, Hd2; lia.
Qed.

Lemma z_land_nonneg_le_r : forall x y,
  0 <= y -> 0 <= Z.land x y <= y.
Proof.
  intros x y Hy.
  destruct (Z.eq_dec y 0) as [->|Hnz].
  - rewrite Z.land_0_r. lia.
  - apply z_land_le_r_aux with (n := Z.to_nat (Z.succ (Z.log2 y))).
    split; [exact Hy |].
    rewrite Z2Nat.id by (pose proof (Z.log2_nonneg y); lia).
    apply Z.log2_spec. lia.
Qed.

Lemma z_lor_lxor_upper_aux : forall n x y,
  0 <= x < 2 ^ Z.of_nat n ->
  0 <= y < 2 ^ Z.of_nat n ->
  0 <= Z.lor x y < 2 ^ Z.of_nat n /\
  0 <= Z.lxor x y < 2 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros x y [Hx1 Hx2] [Hy1 Hy2].
  - simpl in *. assert (x = 0) by lia. assert (y = 0) by lia. subst.
    rewrite Z.lor_0_l, Z.lxor_0_l. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx2, Hy2 by lia.
    assert (Hdx : 0 <= Z.div2 x < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hdy : 0 <= Z.div2 y < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct (IH (Z.div2 x) (Z.div2 y) Hdx Hdy) as [[Ho1 Ho2] [Hxo1 Hxo2]].
    assert (Hlor_d : Z.div2 (Z.lor x y) = Z.lor (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.lor_spec, Z.lor_spec, !Z.div_pow2_bits by lia. reflexivity. }
    assert (Hlxor_d : Z.div2 (Z.lxor x y) = Z.lxor (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.lxor_spec, Z.lxor_spec, !Z.div_pow2_bits by lia. reflexivity. }
    pose proof (Z.div2_odd (Z.lor x y)) as Hdo.
    pose proof (Z.div2_odd (Z.lxor x y)) as Hdxo.
    rewrite Hlor_d in Hdo. rewrite Hlxor_d in Hdxo.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct (Z.odd (Z.lor x y)) eqn:Eo, (Z.odd (Z.lxor x y)) eqn:Exo;
      rewrite ?Eo, ?Exo in Hdo, Hdxo; cbv [Z.b2z] in Hdo, Hdxo; lia.
Qed.

Lemma z_lor_lxor_nonneg_upper : forall x y,
  0 <= x -> 0 <= y ->
  0 <= Z.lor x y <= Z.max x y * 2 + 1 /\
  0 <= Z.lxor x y <= Z.max x y * 2 + 1.
Proof.
  intros x y Hx Hy.
  set (m := Z.max x y).
  destruct (Z.eq_dec m 0) as [Hm0|Hmnz].
  - assert (x = 0 /\ y = 0) by lia. destruct H as [-> ->].
    rewrite Z.lor_0_l, Z.lxor_0_l. lia.
  - assert (Hmpos : 0 < m) by lia.
    pose proof (Z.log2_spec m Hmpos) as [Hlo Hhi].
    pose proof (z_lor_lxor_upper_aux (Z.to_nat (Z.succ (Z.log2 m))) x y) as Hres.
    rewrite Z2Nat.id in Hres by (pose proof (Z.log2_nonneg m); lia).
    destruct Hres as [[Ho1 Ho2] [Hx1 Hx2]]; try lia.
    rewrite Z.pow_succ_r in Ho2, Hx2 by (apply Z.log2_nonneg).
    split; lia.
Qed.

Lemma z_shiftl_mono : forall l1 x h1 l2 y h2,
  0 <= l1 <= x -> x <= h1 -> 0 <= l2 <= y -> y <= h2 ->
  Z.shiftl l1 l2 <= Z.shiftl x y <= Z.shiftl h1 h2.
Proof.
  intros l1 x h1 l2 y h2 [H0 H1] H2 [H3 H4] H5.
  rewrite !Z.shiftl_mul_pow2 by lia.
  assert (Hp1 : 2 ^ l2 <= 2 ^ y) by (apply Z.pow_le_mono_r; lia).
  assert (Hp2 : 2 ^ y <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
  assert (Hp0 : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

Lemma z_shiftr_mono : forall l1 x h1 l2 y h2,
  0 <= l1 <= x -> x <= h1 -> 0 <= l2 <= y -> y <= h2 ->
  Z.shiftr l1 h2 <= Z.shiftr x y <= Z.shiftr h1 l2.
Proof.
  intros l1 x h1 l2 y h2 [H0 H1] H2 [H3 H4] H5.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hp1 : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2 : 0 < 2 ^ y) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp3 : 0 < 2 ^ h2) by (apply Z.pow_pos_nonneg; lia).
  assert (Hle1 : 2 ^ l2 <= 2 ^ y) by (apply Z.pow_le_mono_r; lia).
  assert (Hle2 : 2 ^ y <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
  split.
  - apply Z.le_trans with (m := l1 / 2 ^ y).
    + apply Z.div_le_compat_l; lia.
    + apply Z.div_le_mono; lia.
  - apply Z.le_trans with (m := h1 / 2 ^ y).
    + apply Z.div_le_mono; lia.
    + apply Z.div_le_compat_l; lia.
Qed.

Lemma z_quot_bounds : forall x y l1 h1 l2 h2,
  l1 <= x <= h1 -> 0 < l2 -> l2 <= y <= h2 ->
  Z.min (Z.quot l1 l2) (Z.quot l1 h2) <= Z.quot x y <=
  Z.max (Z.quot h1 l2) (Z.quot h1 h2).
Proof.
  intros x y l1 h1 l2 h2 [Hx1 Hx2] Hl2 [Hy1 Hy2].
  split.
  - apply Z.le_trans with (m := Z.quot l1 y).
    + destruct (Z_le_gt_dec 0 l1).
      * apply Z.le_trans with (m := Z.quot l1 h2); [apply Z.le_min_r |].
        rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_compat_l; lia.
      * apply Z.le_trans with (m := Z.quot l1 l2); [apply Z.le_min_l |].
        rewrite <- (Z.opp_involutive l1).
        rewrite (Z.quot_opp_l (- l1) l2 ltac:(lia)), (Z.quot_opp_l (- l1) y ltac:(lia)).
        rewrite <- Z.opp_le_mono. rewrite !Z.quot_div_nonneg by lia.
        apply Z.div_le_compat_l; [lia | split; lia].
    + apply Z.quot_le_mono; lia.
  - apply Z.le_trans with (m := Z.quot h1 y).
    + apply Z.quot_le_mono; lia.
    + destruct (Z_le_gt_dec 0 h1).
      * apply Z.le_trans with (m := Z.quot h1 l2); [| apply Z.le_max_l].
        rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_compat_l; lia.
      * apply Z.le_trans with (m := Z.quot h1 h2); [| apply Z.le_max_r].
        rewrite <- (Z.opp_involutive h1).
        rewrite (Z.quot_opp_l (- h1) y ltac:(lia)), (Z.quot_opp_l (- h1) h2 ltac:(lia)).
        rewrite <- Z.opp_le_mono. rewrite !Z.quot_div_nonneg by lia.
        apply Z.div_le_compat_l; [lia | split; lia].
Qed.

Lemma z_rem_bounds : forall x y h2,
  0 < y <= h2 -> -(h2 - 1) <= Z.rem x y <= h2 - 1.
Proof.
  intros x y h2 [Hy1 Hy2].
  pose proof (Z.rem_bound_pos (Z.abs x) y (Z.abs_nonneg x) Hy1) as [H1 H2].
  destruct (Z_le_gt_dec 0 x).
  - rewrite Z.abs_eq in H1, H2 by lia. lia.
  - rewrite Z.abs_neq in H1, H2 by lia.
    rewrite <- (Z.opp_involutive x). rewrite Z.rem_opp_l by lia. lia.
Qed.

Lemma int_signed_neg_exact : forall n,
  Int.min_signed < Int.signed n ->
  Int.signed (Int.neg n) = - Int.signed n.
Proof.
  intros n H.
  assert (Heq : Int.neg n = Int.repr (- Int.signed n)).
  { unfold Int.neg. apply Int.eqm_samerepr.
    apply Int.eqm_neg. apply Int.eqm_sym. apply Int.eqm_signed_unsigned. }
  rewrite Heq.
  pose proof (Int.signed_range n) as [Hlo Hhi].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *. lia.
Qed.

Lemma int_not_signed_exact : forall n,
  Int.signed (Int.not n) = - Int.signed n - 1.
Proof.
  intro n.
  assert (Heq : Int.not n = Int.repr (- Int.signed n - 1)).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_not by exact Hi.
    rewrite <- (Int.repr_signed n) at 1.
    rewrite !Int.testbit_repr by exact Hi.
    rewrite <- Z.lnot_spec by lia. unfold Z.lnot. f_equal; lia. }
  rewrite Heq.
  pose proof (Int.signed_range n) as [Hlo Hhi].
  rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  lia.
Qed.

Lemma int_not_unsigned_exact : forall n,
  Int.unsigned (Int.not n) = u32_max - Int.unsigned n.
Proof.
  intro n.
  assert (Heq : Int.not n = Int.repr (u32_max - Int.unsigned n)).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_not by exact Hi.
    rewrite Int.testbit_repr by exact Hi.
    replace (u32_max - Int.unsigned n) with (Z.lnot (Int.unsigned n) + Int.modulus)
      by (unfold Z.lnot, u32_max; change Int.modulus with 4294967296; lia).
    assert (Hmod : (Z.lnot (Int.unsigned n) + Int.modulus) mod 2 ^ Int.zwordsize =
                   Z.lnot (Int.unsigned n) mod 2 ^ Int.zwordsize)
      by (change (2 ^ Int.zwordsize) with Int.modulus;
          replace (Z.lnot (Int.unsigned n) + Int.modulus) with (Z.lnot (Int.unsigned n) + 1 * Int.modulus) by lia;
          apply Z_mod_plus_full).
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int.unsigned n) + Int.modulus) Int.zwordsize i ltac:(lia)) as H1.
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int.unsigned n)) Int.zwordsize i ltac:(lia)) as H2.
    rewrite Hmod in H1. rewrite (proj2 (Z.ltb_lt i Int.zwordsize) (proj2 Hi)) in H1, H2.
    simpl in H1, H2. rewrite <- H1, H2. rewrite Z.lnot_spec by lia. reflexivity. }
  rewrite Heq.
  pose proof (Int.unsigned_range n) as [Hlo Hhi].
  change Int.modulus with 4294967296 in Hhi. unfold u32_max in *.
  rewrite Int.unsigned_repr; [reflexivity |].
  change Int.max_unsigned with 4294967295. lia.
Qed.

Lemma int64_signed_neg_exact : forall n,
  Int64.min_signed < Int64.signed n ->
  Int64.signed (Int64.neg n) = - Int64.signed n.
Proof.
  intros n H.
  assert (Heq : Int64.neg n = Int64.repr (- Int64.signed n)).
  { unfold Int64.neg. apply Int64.eqm_samerepr.
    apply Int64.eqm_neg. apply Int64.eqm_sym. apply Int64.eqm_signed_unsigned. }
  rewrite Heq.
  pose proof (Int64.signed_range n) as [Hlo Hhi].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *.
  rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *. lia.
Qed.

Lemma int64_not_signed_exact : forall n,
  Int64.signed (Int64.not n) = - Int64.signed n - 1.
Proof.
  intro n.
  assert (Heq : Int64.not n = Int64.repr (- Int64.signed n - 1)).
  { apply Int64.same_bits_eq. intros i Hi.
    rewrite Int64.bits_not by exact Hi.
    rewrite <- (Int64.repr_signed n) at 1.
    rewrite !Int64.testbit_repr by exact Hi.
    rewrite <- Z.lnot_spec by lia. unfold Z.lnot. f_equal; lia. }
  rewrite Heq.
  pose proof (Int64.signed_range n) as [Hlo Hhi].
  rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *.
  lia.
Qed.

Lemma int64_not_unsigned_exact : forall n,
  Int64.unsigned (Int64.not n) = u64_max - Int64.unsigned n.
Proof.
  intro n.
  assert (Heq : Int64.not n = Int64.repr (u64_max - Int64.unsigned n)).
  { apply Int64.same_bits_eq. intros i Hi.
    rewrite Int64.bits_not by exact Hi.
    rewrite Int64.testbit_repr by exact Hi.
    replace (u64_max - Int64.unsigned n) with (Z.lnot (Int64.unsigned n) + Int64.modulus)
      by (unfold Z.lnot, u64_max; change Int64.modulus with 18446744073709551616; lia).
    assert (Hmod : (Z.lnot (Int64.unsigned n) + Int64.modulus) mod 2 ^ Int64.zwordsize =
                   Z.lnot (Int64.unsigned n) mod 2 ^ Int64.zwordsize)
      by (change (2 ^ Int64.zwordsize) with Int64.modulus;
          replace (Z.lnot (Int64.unsigned n) + Int64.modulus) with (Z.lnot (Int64.unsigned n) + 1 * Int64.modulus) by lia;
          apply Z_mod_plus_full).
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int64.unsigned n) + Int64.modulus) Int64.zwordsize i ltac:(lia)) as H1.
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int64.unsigned n)) Int64.zwordsize i ltac:(lia)) as H2.
    rewrite Hmod in H1. rewrite (proj2 (Z.ltb_lt i Int64.zwordsize) (proj2 Hi)) in H1, H2.
    simpl in H1, H2. rewrite <- H1, H2. rewrite Z.lnot_spec by lia. reflexivity. }
  rewrite Heq.
  pose proof (Int64.unsigned_range n) as [Hlo Hhi].
  change Int64.modulus with 18446744073709551616 in Hhi. unfold u64_max in *.
  rewrite Int64.unsigned_repr; [reflexivity |].
  change Int64.max_unsigned with 18446744073709551615. lia.
Qed.

Lemma sem_cast_i32s_id : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Signed (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m = Some (Vint n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i32u_id : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr) m = Some (Vint n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i64s_id : forall n m,
  Cop.sem_cast (Vlong n) (Ctypes.Tlong Ctypes.Signed (to_attr false))
               (Ctypes.Tlong Ctypes.Signed Ctypes.noattr) m = Some (Vlong n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i64u_id : forall n m,
  Cop.sem_cast (Vlong n) (Ctypes.Tlong Ctypes.Unsigned (to_attr false))
               (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr) m = Some (Vlong n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma abs_eval_binop_u32_sound : forall cenv op n1 n2 l1 h1 l2 h2 v m mb bs,
  0 <= l1 <= h1 /\ h1 <= u32_max ->
  0 <= l2 <= h2 /\ h2 <= u32_max ->
  l1 <= Int.unsigned n1 <= h1 ->
  l2 <= Int.unsigned n2 <= h2 ->
  abs_binop_ub_free_u32 op l1 h1 l2 h2 = true ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    (Vint n1) (to_ctype (BTint BI32 BUnsigned false))
    (Vint n2) (to_ctype (BTint BI32 BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop_u32 op l1 h1 l2 h2) v.
Proof.
  intros cenv op n1 n2 l1 h1 l2 h2 v m mb bs [Hr1 Hrm1] [Hr2 Hrm2] Hn1 Hn2 Hub Hsem.
  unfold abs_binop_ub_free_u32 in Hub.
  replace (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max) with true in Hub
    by (symmetry; repeat rewrite andb_true_iff; repeat split; apply Z.leb_le; lia).
  simpl in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop in Hsem;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
      Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift in Hsem;
    simpl in Hsem;
    rewrite ?sem_cast_i32u_id in Hsem;
    try (injection Hsem as <-);
    simpl;
    unfold u32_max in *;
    try (destruct (Int.eq n2 Int.zero) eqn:Ez; [discriminate | injection Hsem as <-]);
    try (destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [injection Hsem as <- | discriminate]).
  - (* BAdd *)
    destruct (Z.leb (h1 + h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.add n1 n2). split; [reflexivity |].
      unfold Int.add. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.add n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.add n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BSub *)
    destruct (Z.leb h2 l1) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.sub n1 n2). split; [reflexivity |].
      unfold Int.sub. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.sub n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.sub n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BMul *)
    destruct (Z.leb (h1 * h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.mul n1 n2). split; [reflexivity |].
      unfold Int.mul. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; nia). nia.
    + exists (Int.mul n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.mul n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BDiv *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int.divu n1 n2). split; [reflexivity |].
    unfold Int.divu.
    assert (Hd1 : l1 / h2 <= Int.unsigned n1 / Int.unsigned n2).
    { apply Z.le_trans with (m := l1 / Int.unsigned n2).
      - apply Z.div_le_compat_l; lia.
      - apply Z.div_le_mono; lia. }
    assert (Hd2 : Int.unsigned n1 / Int.unsigned n2 <= h1 / l2).
    { apply Z.le_trans with (m := h1 / Int.unsigned n2).
      - apply Z.div_le_mono; lia.
      - apply Z.div_le_compat_l; lia. }
    assert (Hdm : h1 / l2 <= 4294967295) by (apply Z.le_trans with (m := h1 / 1); [apply Z.div_le_compat_l; lia | rewrite Z.div_1_r; lia]).
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; split; [apply Z.div_pos; lia | lia]).
    lia.
  - (* BMod *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int.modu n1 n2). split; [reflexivity |].
    unfold Int.modu.
    pose proof (Z.mod_pos_bound (Int.unsigned n1) (Int.unsigned n2) ltac:(lia)) as [Hm1 Hm2].
    assert (Hle1 : Int.unsigned n1 mod Int.unsigned n2 <= Int.unsigned n1).
    { destruct (Z_lt_ge_dec (Int.unsigned n1) (Int.unsigned n2)).
      - rewrite Z.mod_small; lia.
      - lia. }
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    lia.
  - (* BAnd *)
    exists (Int.and n1 n2). split; [reflexivity |].
    unfold Int.and.
    pose proof (z_land_nonneg_le_r (Int.unsigned n1) (Int.unsigned n2) ltac:(lia)) as [Ha1 Ha2].
    pose proof (z_land_nonneg_le_r (Int.unsigned n2) (Int.unsigned n1) ltac:(lia)) as [_ Ha3].
    rewrite Z.land_comm in Ha3.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    lia.
  - (* BOr *)
    exists (Int.or n1 n2). split; [reflexivity |].
    unfold Int.or.
    pose proof (z_lor_lxor_nonneg_upper (Int.unsigned n1) (Int.unsigned n2) ltac:(lia) ltac:(lia)) as [[Ho1 Ho2] _].
    pose proof (Int.unsigned_range (Int.repr (Z.lor (Int.unsigned n1) (Int.unsigned n2)))) as [Hr0 Hrm].
    change Int.modulus with 4294967296 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 4294967295).
    + rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + lia.
  - (* BXor *)
    exists (Int.xor n1 n2). split; [reflexivity |].
    unfold Int.xor.
    pose proof (z_lor_lxor_nonneg_upper (Int.unsigned n1) (Int.unsigned n2) ltac:(lia) ltac:(lia)) as [_ [Hx1 Hx2]].
    pose proof (Int.unsigned_range (Int.repr (Z.lxor (Int.unsigned n1) (Int.unsigned n2)))) as [Hr0 Hrm].
    change Int.modulus with 4294967296 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 4294967295).
    + rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + lia.
  - (* BShl *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 32) Hub).
    destruct (Z.leb (Z.shiftl h1 h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.shl n1 n2). split; [reflexivity |].
      unfold Int.shl.
      pose proof (z_shiftl_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
      assert (Hs0 : 0 <= Z.shiftl l1 l2) by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
      rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.shl n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.shl n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BShr *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 32) Hub). simpl.
    exists (Int.shru n1 n2). split; [reflexivity |].
    unfold Int.shru.
    pose proof (z_shiftr_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= 4294967295).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
  - (* BEq *) destruct (Int.eq n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BNe *) destruct (negb (Int.eq n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLt *) destruct (Int.ltu n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGt *) destruct (Int.ltu n2 n1); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLe *) destruct (negb (Int.ltu n2 n1)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGe *) destruct (negb (Int.ltu n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
Qed.
