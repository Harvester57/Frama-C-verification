(** * CilFloatFold: floating-point constant folding and literals

    Model of the floating-point cases of [Cil.constFold]
    ([cil.ml:3700-3773], casts and [UnOp]) and [Cil.constFoldBinOp]
    ([cil.ml:3955-3972]), and of the parsing of floating-point literals by
    [Typed_float.parse] ([src/lib/floating_point/typed_float.ml:424-512],
    called from [cabs2cil.ml:5756]), against CompCert's [Floats]
    (IEEE-754 [binary64] [float] and [binary32] [float32], Flocq 4.2.2).

    - Integer to [float]: the verified fold is [Float32.of_long] (one
      rounding, C99 6.3.1.4p2); upstream rounds to [binary64] first
      ([Z.to_float]) then to [binary32] ([round_to_single_precision]).
      Both agree when [|n| <= 2^53] ([of_long_double_1]); they differ on
      [2^54 + 2^30 + 1].
    - Hexadecimal literal with an [f] suffix: verified [Float32.from_parsed]
      (one rounding of the exact value, C99 6.4.4.2p3); upstream
      [float_of_string] in [binary64] then rounding to [binary32].
    - Conversion to [_Bool] (6.3.1.2): [0.5] -> 1, [-0.0] -> 0, NaN -> 1.
    - Float to integer: folded only when [Float.to_int] is defined (6.3.1.4p1
      leaves out-of-range and NaN undefined). *)

From Stdlib Require Import ZArith Bool Lia.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From compcert.lib Require Import Integers Floats.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Integer to float                                                          *)
(** ------------------------------------------------------------------------- *)

Definition fold_long_to_single (n : Z) : float32 := Float32.of_long (Int64.repr n).
Definition fold_long_to_single_upstream (n : Z) : float32 :=
  Float32.of_double (Float.of_long (Int64.repr n)).

Definition fold_long_to_double (n : Z) : float := Float.of_long (Int64.repr n).

Definition single_bits (f : float32) : Z := Int.unsigned (Float32.to_bits f).
Definition double_bits (f : float) : Z := Int64.unsigned (Float.to_bits f).

(** Upstream is correct whenever the integer is exactly representable in
    [binary64]. *)
Theorem long_to_single_upstream_ok_small : forall n,
  Z.abs (Int64.signed (Int64.repr n)) <= 2 ^ 53 ->
  fold_long_to_single_upstream n = fold_long_to_single n.
Proof.
  intros n H. unfold fold_long_to_single_upstream, fold_long_to_single.
  symmetry. apply Float32.of_long_double_1. exact H.
Qed.

(** 32-bit [int] sources are always folded correctly by upstream. *)
Theorem int_to_single_upstream_ok : forall n,
  Float32.of_int n = Float32.of_double (Float.of_int n).
Proof. intros n. apply Float32.of_int_double. Qed.

(** The witness of the double rounding: [2^54 + 2^30 + 1] is
    [0x1.000002p54] (bits [0x5A800001]) under one rounding and [0x1p54]
    ([0x5A800000]) after rounding through [binary64]. *)
Definition dr_witness : Z := 18014399583223809.

Theorem long_to_single_witness :
  dr_witness = 2 ^ 54 + 2 ^ 30 + 1 /\
  single_bits (fold_long_to_single dr_witness) = 1518338049 /\
  single_bits (fold_long_to_single_upstream dr_witness) = 1518338048.
Proof. split; [reflexivity|]. split; vm_compute; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Hexadecimal literals                                                      *)
(** ------------------------------------------------------------------------- *)

(** [0x<m>p<e>] with mantissa digits read as the integer [m] and the binary
    exponent adjusted by the number of fractional digits. *)
Definition parse_hex_single (m : positive) (e : Z) : float32 := Float32.from_parsed 2 m e.
Definition parse_hex_single_upstream (m : positive) (e : Z) : float32 :=
  Float32.of_double (Float.from_parsed 2 m e).
Definition parse_hex_double (m : positive) (e : Z) : float := Float.from_parsed 2 m e.

(** [0x1.0000010000000000000001p0f] is [m * 2^-88] with
    [m = 0x10000010000000000000001]: just above the [binary32] midpoint
    between [1] and [1 + 2^-23]; the correctly rounded value is
    [0x1.000002p0] ([0x3F800001]), upstream gives [1.0] ([0x3F800000]). *)
Definition hex_witness_m : positive := 309485028268089142434332673.
Definition hex_witness_e : Z := -88.

Theorem hex_single_witness :
  Zpos hex_witness_m = 2 ^ 88 + 2 ^ 64 + 1 /\
  single_bits (parse_hex_single hex_witness_m hex_witness_e) = 1065353217 /\
  single_bits (parse_hex_single_upstream hex_witness_m hex_witness_e) = 1065353216.
Proof. split; [reflexivity|]. split; vm_compute; reflexivity. Qed.

(** Control: an exactly representable literal ([0x1.000002p0f]) is parsed
    identically by both. *)
Theorem hex_single_control :
  single_bits (parse_hex_single 8388609 (-23)) = 1065353217 /\
  single_bits (parse_hex_single_upstream 8388609 (-23)) = 1065353217.
Proof. split; vm_compute; reflexivity. Qed.

(** Short decimal-free hex literals in [binary64] need a single rounding:
    the upstream [double] path is exact there. *)
Theorem hex_double_subnormal_min :
  double_bits (parse_hex_double 1 (-1074)) = 1.
Proof. vm_compute; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Conversion to [_Bool] (C99 6.3.1.2)                                       *)
(** ------------------------------------------------------------------------- *)

Definition bool_of_double (f : float) : Z :=
  if Float.cmp Ceq f Float.zero then 0 else 1.

Definition f_half : float := Float.of_bits (Int64.repr 4602678819172646912).
Definition f_neg_zero : float := Float.of_bits (Int64.repr 9223372036854775808).
Definition f_nan : float := Float.of_bits (Int64.repr 9221120237041090560).
Definition f_one_e30 : float := Float.of_bits (Int64.repr 5055640609639927018).

Theorem bool_conv_examples :
  bool_of_double f_half = 1 /\
  bool_of_double f_neg_zero = 0 /\
  bool_of_double f_nan = 1 /\
  bool_of_double Float.zero = 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Float to integer                                                          *)
(** ------------------------------------------------------------------------- *)

(** The verified fold of [(int)f]: the C value when it exists, no folding
    otherwise ([cil.ml:3752-3758] refuses [Underflow] / [Overflow] and
    truncated values; the same decision). *)
Definition fold_double_to_int (f : float) : option Z :=
  match Float.to_int f with Some n => Some (Int.signed n) | None => None end.

Theorem fold_double_to_int_refuses :
  fold_double_to_int f_nan = None /\
  fold_double_to_int f_one_e30 = None /\
  fold_double_to_int f_half = Some 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Binary operations                                                         *)
(** ------------------------------------------------------------------------- *)

(** [binary32] operations are folded in [binary64] then rounded
    ([kfloat FFloat (f1 +. f2)]); the verified fold uses [Float32] directly.
    The upstream double path agrees on the examples of the campaign
    (division by zero, signed zero). *)
Definition fold_single_div (a b : float32) : float32 := Float32.div a b.
Definition fold_single_div_upstream (a b : float32) : float32 :=
  Float32.of_double (Float.div (Float.of_single a) (Float.of_single b)).

Definition s_one : float32 := Float32.of_bits (Int.repr 1065353216).
Definition s_neg_zero : float32 := Float32.of_bits (Int.repr 2147483648).
Definition s_three : float32 := Float32.of_bits (Int.repr 1077936128).

Theorem single_div_examples :
  single_bits (fold_single_div s_one s_neg_zero) = 4286578688 /\
  single_bits (fold_single_div_upstream s_one s_neg_zero) = 4286578688 /\
  single_bits (fold_single_div s_one s_three) = single_bits (fold_single_div_upstream s_one s_three).
Proof. repeat split; vm_compute; reflexivity. Qed.
