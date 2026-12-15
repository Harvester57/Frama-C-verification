(** Values for the positive witnesses of ival-verified (tools/specreview/positive.py).

    The intervals are the deterministic boundary grid of the stage's differential harness,
    [boundary_grid] at ival-verified/diff/diff_probe.ml:876, in its order. Its [mk_itv] rounds each
    bound to the residue (diff_probe.ml, [mk_itv]); every bound below is already on its residue, so the
    values are the ones the harness runs. The integers are the harness's [anchor_points]; the CompCert
    machine integers ([Byte], the 16-bit [Short] of IvalCompCertBridge, [Int], [Int64]) are the same
    integers, taken modulo their width, and the comparisons are the six of [Integers.comparison]. *)

From Stdlib Require Import ZArith List.
From compcert.lib Require Integers.
From IvalVerified Require Import IvalSpec.
From IvalVerified Require IvalCompCertBridge.
From SpecGrid Require Import SpecSat.
Import ListNotations.
Open Scope Z_scope.

#[export] Instance pool_itv : Pool itv :=
  {| pool :=
       [ mk_itv (Some 0) (Some 0) 0 1;
         mk_itv (Some 1) (Some 1) 0 1;
         mk_itv (Some (-1)) (Some (-1)) 0 1;
         mk_itv (Some 2) (Some 2) 0 1;
         mk_itv (Some (-2)) (Some (-2)) 0 1;
         mk_itv (Some (-128)) (Some (-128)) 0 1;
         mk_itv (Some 127) (Some 127) 0 1;
         mk_itv (Some 255) (Some 255) 0 1;
         mk_itv (Some 0) (Some 1) 0 1;
         mk_itv (Some (-1)) (Some 0) 0 1;
         mk_itv (Some (-1)) (Some 1) 0 1;
         mk_itv (Some 1) (Some 10) 0 1;
         mk_itv (Some (-10)) (Some (-1)) 0 1;
         mk_itv (Some (-10)) (Some 0) 0 1;
         mk_itv (Some (-10)) (Some 10) 0 1;
         mk_itv (Some (-128)) (Some 127) 0 1;
         mk_itv (Some 0) (Some 255) 0 1;
         mk_itv (Some (-10)) (Some 10) 0 2;
         mk_itv (Some (-9)) (Some 11) 1 2;
         mk_itv (Some (-15)) (Some 17) 1 4;
         mk_itv (Some 2) (Some 30) 2 4;
         mk_itv (Some (-12)) (Some 12) 0 3;
         mk_itv (Some (-11)) (Some 13) 1 3;
         mk_itv (Some 0) None 0 1;
         mk_itv None (Some 0) 0 1;
         mk_itv (Some 1) None 0 1;
         mk_itv None (Some (-1)) 0 1;
         mk_itv (Some 1) None 1 2;
         mk_itv None (Some (-2)) 0 2;
         mk_itv None None 0 1 ] |}.

Definition anchor_points : list Z :=
  [ 0; 1; -1; 2; -2; 3; -3; 4; -4; 5; -5; 7; -7; 8; -8; 9; -9; 10; -10; 15; -15; 16; -16;
    127; -127; 128; -128; 129; -129; 255; 256; -256; 1000; -1000 ].

#[export] Instance pool_Z_anchor : Pool Z := {| pool := anchor_points |}.

#[export] Instance pool_byte : Pool Integers.Byte.int := {| pool := map Integers.Byte.repr anchor_points |}.
#[export] Instance pool_short : Pool IvalCompCertBridge.Short.int :=
  {| pool := map IvalCompCertBridge.Short.repr anchor_points |}.
#[export] Instance pool_int : Pool Integers.Int.int := {| pool := map Integers.Int.repr anchor_points |}.
#[export] Instance pool_int64 : Pool Integers.Int64.int := {| pool := map Integers.Int64.repr anchor_points |}.

#[export] Instance pool_or_bottom (A : Type) {HA : Pool A} : Pool (or_bottom A) :=
  {| pool := Bottom :: map Value (pool A) |}.

#[export] Instance pool_relation : Pool relation := {| pool := [Lt; Le; Gt; Ge; Eq; Ne] |}.

#[export] Instance pool_truth : Pool truth := {| pool := [IvalSpec.True; IvalSpec.False; Unknown] |}.

#[export] Instance pool_comparison : Pool Integers.comparison :=
  {| pool := [Integers.Ceq; Integers.Cne; Integers.Clt; Integers.Cle; Integers.Cgt; Integers.Cge] |}.
