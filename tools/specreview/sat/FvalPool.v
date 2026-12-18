(** Values for the positive witnesses of fval-verified (tools/specreview/positive.py).

    The floats are the deterministic anchors of the stage's differential harness, [anchor_floats] at
    fval-verified/diff/diff_probe.ml:694, and the abstract values its fixed grid [fval_grid] at
    diff_probe.ml:1231, in their order. They are written for any format [prec, emax]: a float is given
    by its sign, an integer mantissa and an exponent (the value [m * 2^e]), or as one of the format's
    limits (smallest subnormal, largest subnormal, smallest normal, largest finite), and is put in the
    canonical form of the format; a float the format cannot represent exactly is left out. The harness
    runs the formats [Single] (24, 128) and [Double] (53, 1024), which come first among the integers;
    [pool_fprec] covers all four Frama-C precisions ([Single], [Double], [Long_Double], [Real]), and
    [pool_mode] covers the five IEEE-754 rounding modes ([mode_NE], [mode_ZR], [mode_DN], [mode_UP],
    [mode_NA]) used by the outward-rounded soundness theorems. The other integers are the anchors that
    are integers. The CompCert machine integers ([Int], [Int64]) of the conversions are those integers
    taken modulo their width, and the comparisons are the six of [Integers.comparison]. *)

From Stdlib Require Import ZArith List Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Integers.
From FvalVerified Require Import FvalFloat FvalSpec.
From SpecGrid Require Import SpecSat.
Import ListNotations.
Open Scope Z_scope.

Inductive point : Type :=
| PInf (s : bool)
| PZero (s : bool)
| PFin (s : bool) (m : positive) (e : Z)
| PMinSub (s : bool)
| PMaxSub (s : bool)
| PMinNorm (s : bool)
| PMaxFin (s : bool).

(** [m * 2^e] in the canonical form of the format, if the format holds it exactly. *)
Definition canonical (prec emax : Z) (m : positive) (e : Z) : positive * Z :=
  SpecFloat.shl_align m e (SpecFloat.fexp prec emax (Z.pos (SpecFloat.digits2_pos m) + e)).

Definition finite_of (prec emax : Z) (s : bool) (m : positive) (e : Z) : list (flt prec emax) :=
  let '(m', e') := canonical prec emax m e in
  match SpecFloat.bounded prec emax m' e' as b
        return SpecFloat.bounded prec emax m' e' = b -> list (flt prec emax) with
  | true => fun H => [@B754_finite prec emax s m' e' H]
  | false => fun _ => []
  end eq_refl.

Definition limit (prec emax : Z) (p : point) : positive * Z :=
  let emin := 3 - emax - prec in
  match p with
  | PMinSub _ => (1%positive, emin)
  | PMaxSub _ => (Z.to_pos (2 ^ (prec - 1) - 1), emin)
  | PMinNorm _ => (Z.to_pos (2 ^ (prec - 1)), emin)
  | PMaxFin _ => (Z.to_pos (2 ^ prec - 1), emax - prec)
  | PFin _ m e => (m, e)
  | _ => (1%positive, 0)
  end.

Definition floats_of (prec emax : Z) (p : point) : list (flt prec emax) :=
  match p with
  | PInf s => [@B754_infinity prec emax s]
  | PZero s => [@B754_zero prec emax s]
  | PFin s _ _ | PMinSub s | PMaxSub s | PMinNorm s | PMaxFin s =>
      let '(m, e) := limit prec emax p in finite_of prec emax s m e
  end.

(** [anchor_floats], diff_probe.ml:694, in its order. *)
Definition anchors : list point :=
  [ PInf true; PMaxFin true; PFin true 1 24; PFin true 1 31; PFin true 1 15; PFin true 259 (-1);
    PFin true 257 (-1); PFin true 1 7; PFin true 5 (-1); PFin true 1 1; PFin true 3 (-1);
    PFin true 1 0; PFin true 1 (-1); PFin true 1 (-2); PMinNorm true; PMaxSub true; PMinSub true;
    PZero true; PZero false; PMinSub false; PMaxSub false; PMinNorm false; PFin false 1 (-2);
    PFin false 1 (-1); PFin false 1 0; PFin false 3 (-1); PFin false 1 1; PFin false 5 (-1);
    PFin false 127 0; PFin false 255 (-1); PFin false 1 7; PFin false 255 0; PFin false 511 (-1);
    PFin false 1 8; PFin false 32767 0; PFin false 65535 0; PFin false 16777215 0;
    PFin false 1 24; PMaxFin false; PInf false ].

(** [fval_grid], diff_probe.ml:1231, after [FNaN]: lower bound, upper bound, NaN flag. *)
Definition grid : list (point * point * bool) :=
  [ (PInf true, PInf true, false); (PInf true, PInf true, true); (PInf false, PInf false, false);
    (PMaxFin true, PMaxFin true, false); (PZero true, PZero true, false);
    (PZero false, PZero false, false); (PZero true, PZero false, false);
    (PZero true, PZero false, true); (PFin true 1 0, PFin true 1 0, false);
    (PFin false 1 0, PFin false 1 0, false); (PMinSub true, PMinSub false, false);
    (PMaxSub true, PMaxSub false, false); (PMinNorm false, PFin false 5 (-1), false);
    (PFin true 5 (-1), PFin true 1 (-1), false); (PFin false 1 (-1), PFin false 5 (-1), false);
    (PFin true 3 (-1), PFin false 3 (-1), false); (PFin true 3 (-1), PFin false 3 (-1), true);
    (PFin true 259 (-1), PFin false 255 (-1), false);
    (PFin false 16777215 0, PFin false 1 24, false); (PZero false, PMaxFin false, false);
    (PMaxFin true, PMaxFin false, false); (PInf true, PFin true 1 0, false);
    (PFin false 1 0, PInf false, false); (PInf true, PInf false, false);
    (PInf true, PInf false, true) ].

Definition fvals_of (prec emax : Z) : list (fval prec emax) :=
  FNaN ::
  flat_map
    (fun '(lo, hi, n) =>
       flat_map (fun a => map (fun b => FItv a b n) (floats_of prec emax hi)) (floats_of prec emax lo))
    grid.

#[export] Typeclasses Transparent flt flt_of.

#[export] Instance pool_flt (prec emax : Z) : Pool (flt prec emax) :=
  {| pool := flat_map (floats_of prec emax) anchors ++ [@B754_nan prec emax] |}.

#[export] Instance pool_fval (prec emax : Z) : Pool (fval prec emax) := {| pool := fvals_of prec emax |}.

(** The CompCert floats ([Floats.float], [Floats.float32]) are Flocq's [Binary] floats: the same
    anchors, and a NaN of payload 1. *)
Definition binary_of (prec emax : Z) (x : flt prec emax) : list (Binary.binary_float prec emax) :=
  match x with
  | B754_zero s => [@Binary.B754_zero prec emax s]
  | B754_infinity s => [@Binary.B754_infinity prec emax s]
  | B754_nan =>
      match Binary.nan_pl prec 1 as b return Binary.nan_pl prec 1 = b -> list _ with
      | true => fun H => [@Binary.B754_nan prec emax false 1 H]
      | false => fun _ => []
      end eq_refl
  | B754_finite s m e H => [@Binary.B754_finite prec emax s m e H]
  end.

#[export] Instance pool_binary (prec emax : Z) : Pool (Binary.binary_float prec emax) :=
  {| pool := flat_map (binary_of prec emax) (pool (flt prec emax)) |}.

#[export] Instance pool_Z_fval : Pool Z :=
  {| pool :=
       [ 24; 128; 53; 1024; 0; 1; -1; 2; -2; 127; -128; 255; 256; 32767; -32768; 65535;
         16777215; 16777216; -16777216; -2147483648 ] |}.

#[export] Instance pool_int_fval : Pool Integers.Int.int := {| pool := map Integers.Int.repr (pool Z) |}.
#[export] Instance pool_int64_fval : Pool Integers.Int64.int := {| pool := map Integers.Int64.repr (pool Z) |}.
#[export] Instance pool_comparison_fval : Pool Integers.comparison :=
  {| pool := [Integers.Ceq; Integers.Cne; Integers.Clt; Integers.Cle; Integers.Cgt; Integers.Cge] |}.

#[export] Instance pool_fprec : Pool fprec := {| pool := [Single; Double; Long_Double; Real] |}.

#[export] Instance pool_mode : Pool mode :=
  {| pool := [mode_NE; mode_ZR; mode_DN; mode_UP; mode_NA] |}.

#[export] Instance pool_or_bottom (A : Type) {HA : Pool A} : Pool (or_bottom A) :=
  {| pool := Bottom :: map Value (pool A) |}.

#[export] Instance pool_relation : Pool relation := {| pool := [Lt; Le; Gt; Ge; Eq; Ne] |}.

#[export] Instance pool_truth : Pool truth := {| pool := [FvalSpec.True; FvalSpec.False; Unknown] |}.
