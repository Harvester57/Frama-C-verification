(** * GaugesCompCertBridge: Gauges_core against upstream CompCert 3.18

    Direct bridge from the gauges domain ([GaugesTypes], [GaugesLattice],
    [GaugesTransfer]) to [compcert.lib.Integers], [compcert.common.Values],
    [compcert.cfrontend.Cop], [compcert.cfrontend.Clight] and
    [compcert.cfrontend.ClightBigstep], with zero manual mirrors: no CompCert
    type, function or semantics is re-declared here.

    Design choices.

    - Tracked variables are Clight temporaries.  The gauges domain tracks
      non-global scalars whose address is not taken, which are exactly the
      temporaries of Clight, so the bridge works on [Clight.temp_env] and
      needs no memory model (the memory only flows through [eval_expr] and
      [exec_stmt] syntactically).
    - Bases.  The temporary [id] is the base [Z.pos id] of the gauges
      environment.  A pointer value [Vptr b ofs] is the concrete value
      [(Z.pos b, Ptrofs.unsigned ofs)]: the block-to-base convention of
      [CvalueVerified.CvalCompCertBridge] and of the engine ([Z.pos blk]).
      The two uses of [Z.pos] live in different name spaces (keys of the
      environment, bases of values) and never meet.
    - Signedness.  A machine integer has no sign; a temporary is read at the
      signedness [sgn id] of its declared type ([Int.signed] / [Int.unsigned],
      [Int64.signed] / [Int64.unsigned]).
    - Undefined values.  [Vundef], floats and singles have no concrete gauges
      value: the environment relation [env_match] does not constrain the
      temporaries that hold them, so every [temp_env] has a matching
      environment.
    - Overflow.  Clight wraps on signed overflow while C99 makes it undefined
      and Frama-C raises an alarm.  The expression theorem is stated for any
      configuration under the premise [bridge_no_alarm]: no node whose
      overflow alarm is enabled leaves its range in the evaluation at hand.
      With both alarms off (the wrapping reading) the premise is trivial
      ([bridge_no_alarm_wrap]); with an alarm on it is the C99 no-overflow
      reading.  The statement and loop theorems use the wrapping
      configuration [bridge_cfg_wrap], which is CompCert's own semantics.
    - Architecture.  The installed coq-compcert 3.18 is the x86_64 port:
      [Archi.ptr64 = true] ([archi_ptr64_true]), so the bridge fixes
      [cfg_ptr_bits = 64].
    - Fragment.  [tr_expr] translates [Etempvar], [Econst_int],
      [Econst_long], [Ebinop Oadd / Osub / Omul] and [Eunop Oneg] at the
      types [Tint I32] and [Tlong] (both signednesses, operands of the type
      of the node), and [Ecast] between 8-, 16-, 32- and 64-bit integer
      types.  Everything else becomes an opaque leaf, about which the
      gauges domain knows nothing (sound: the assignment then kills the
      destination).  Pointer arithmetic is NOT translated: [Ptrofs.add]
      wraps modulo [2^64] while assumption A1 of [GaugesTransfer] keeps a
      pointer offset unbounded, so a faithful statement needs an in-bounds
      premise that only a memory-level argument can supply.  Pointer-valued
      temporaries are covered as values (copies, casts between [Tlong]).

    Dependencies as [Print Assumptions] reports them (see [Extract.v]), in
    three classes.  Closed under the global context: the theorems over
    [Integers] only, the theorems over [temp_env] and abstract states that
    use neither [Cop] nor [Clight] ([bridge_gamma_empty] to
    [bridge_assume_sound], [bridge_loop_entry_sound],
    [bridge_cast_int_int_sound], [bridge_wf_gstate_b_sound],
    [bridge_affine_readout]) and the two computed exit intervals.  The 4
    standard [Stdlib.Reals] ones, through CompCert's floats: the theorems
    over [Cop] and [Clight.eval_expr].  Those 4 plus CompCert's own
    [Events.external_functions_sem] and [Events.inline_assembly_sem]: the
    theorems over [ClightBigstep.exec_stmt].  Nothing is assumed here. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec IvalCompCertBridge.
From GaugesVerified Require Import GaugesTypes GaugesBounds GaugesLattice GaugesTransfer.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: machine integers ([compcert.lib.Integers])                     *)
(** ========================================================================= *)

(** A machine integer read at a signedness. *)
Definition int_val (sg : bool) (i : Int.int) : Z :=
  if sg then Int.signed i else Int.unsigned i.

Definition long_val (sg : bool) (l : Int64.int) : Z :=
  if sg then Int64.signed l else Int64.unsigned l.

Lemma z_cast_mod_compat : forall n w sg x y,
  1 <= n -> n <= w ->
  Z.modulo x (Z.pow 2 w) = Z.modulo y (Z.pow 2 w) ->
  IvalSpec.z_cast n sg x = IvalSpec.z_cast n sg y.
Proof.
  intros n w sg x y Hn Hw Hm.
  destruct (IvalCompCertBridge.z_cast_sub_mod_eq n w x y Hn Hw Hm) as [Hu Hs].
  destruct sg; assumption.
Qed.

Lemma int_val_repr : forall sg z, int_val sg (Int.repr z) = IvalSpec.z_cast 32 sg z.
Proof.
  intros [|] z; cbn [int_val].
  - apply IvalCompCertBridge.compcert_int_signed_repr_eq_z_cast.
  - apply IvalCompCertBridge.compcert_int_unsigned_repr_eq_z_cast.
Qed.

Lemma long_val_repr : forall sg z, long_val sg (Int64.repr z) = IvalSpec.z_cast 64 sg z.
Proof.
  intros [|] z; cbn [long_val].
  - apply IvalCompCertBridge.int64_signed_repr_eq_z_cast.
  - apply IvalCompCertBridge.int64_unsigned_repr_eq_z_cast.
Qed.

Lemma int_val_eqm : forall sg i, Int.eqm (int_val sg i) (Int.unsigned i).
Proof.
  intros [|] i; cbn [int_val].
  - apply Int.eqm_signed_unsigned.
  - apply Int.eqm_refl.
Qed.

Lemma long_val_eqm : forall sg l, Int64.eqm (long_val sg l) (Int64.unsigned l).
Proof.
  intros [|] l; cbn [long_val].
  - apply Int64.eqm_signed_unsigned.
  - apply Int64.eqm_refl.
Qed.

Lemma int_repr_val : forall sg i, Int.repr (int_val sg i) = i.
Proof.
  intros [|] i; cbn [int_val]; [apply Int.repr_signed | apply Int.repr_unsigned].
Qed.

Lemma long_repr_val : forall sg l, Int64.repr (long_val sg l) = l.
Proof.
  intros [|] l; cbn [long_val]; [apply Int64.repr_signed | apply Int64.repr_unsigned].
Qed.

Lemma int_val_mod : forall sg i,
  Z.modulo (int_val sg i) (Z.pow 2 32) = Z.modulo (Int.unsigned i) (Z.pow 2 32).
Proof.
  intros [|] i; cbn [int_val]; [apply IvalCompCertBridge.int_signed_mod_unsigned | reflexivity].
Qed.

Lemma long_val_mod : forall sg l,
  Z.modulo (long_val sg l) (Z.pow 2 64) = Z.modulo (Int64.unsigned l) (Z.pow 2 64).
Proof.
  intros [|] l; cbn [long_val]; [apply IvalCompCertBridge.int64_signed_mod_unsigned | reflexivity].
Qed.

(** *** 32-bit arithmetic: wraparound and the no-overflow reading *)

Theorem bridge_int_add_wrap : forall sg x y,
  int_val sg (Int.add x y) = IvalSpec.z_cast 32 sg (int_val sg x + int_val sg y).
Proof.
  intros sg x y. rewrite <- int_val_repr. unfold Int.add. f_equal.
  apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym; apply int_val_eqm.
Qed.

Theorem bridge_int_sub_wrap : forall sg x y,
  int_val sg (Int.sub x y) = IvalSpec.z_cast 32 sg (int_val sg x - int_val sg y).
Proof.
  intros sg x y. rewrite <- int_val_repr. unfold Int.sub. f_equal.
  apply Int.eqm_samerepr. apply Int.eqm_sub; apply Int.eqm_sym; apply int_val_eqm.
Qed.

Theorem bridge_int_mul_wrap : forall sg x y,
  int_val sg (Int.mul x y) = IvalSpec.z_cast 32 sg (int_val sg x * int_val sg y).
Proof.
  intros sg x y. rewrite <- int_val_repr. unfold Int.mul. f_equal.
  apply Int.eqm_samerepr. apply Int.eqm_mult; apply Int.eqm_sym; apply int_val_eqm.
Qed.

Theorem bridge_int_neg_wrap : forall sg x,
  int_val sg (Int.neg x) = IvalSpec.z_cast 32 sg (- int_val sg x).
Proof.
  intros sg x. rewrite <- int_val_repr. unfold Int.neg. f_equal.
  apply Int.eqm_samerepr. apply Int.eqm_neg. apply Int.eqm_sym. apply int_val_eqm.
Qed.

(** Multiplication by a constant, the only product the gauges keep. *)
Theorem bridge_int_mul_const_wrap : forall sg k x,
  int_val sg (Int.mul (Int.repr k) x) = IvalSpec.z_cast 32 sg (k * int_val sg x).
Proof.
  intros sg k x. rewrite <- int_val_repr. unfold Int.mul. f_equal.
  apply Int.eqm_samerepr. apply Int.eqm_mult.
  - apply Int.eqm_sym. apply Int.eqm_unsigned_repr.
  - apply Int.eqm_sym. apply int_val_eqm.
Qed.

(** C99 6.5p5: signed overflow is undefined.  When the ideal result is in the
    range of the type (always the premise for a signed type in C99; for an
    unsigned type the wrapped form above is the defined behaviour) the
    machine result is the ideal one. *)
Theorem bridge_int_add_no_overflow : forall sg x y,
  gt_in_range 32 sg (int_val sg x + int_val sg y) ->
  int_val sg (Int.add x y) = int_val sg x + int_val sg y.
Proof.
  intros sg x y H. rewrite bridge_int_add_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_int_sub_no_overflow : forall sg x y,
  gt_in_range 32 sg (int_val sg x - int_val sg y) ->
  int_val sg (Int.sub x y) = int_val sg x - int_val sg y.
Proof.
  intros sg x y H. rewrite bridge_int_sub_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_int_mul_no_overflow : forall sg x y,
  gt_in_range 32 sg (int_val sg x * int_val sg y) ->
  int_val sg (Int.mul x y) = int_val sg x * int_val sg y.
Proof.
  intros sg x y H. rewrite bridge_int_mul_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_int_neg_no_overflow : forall sg x,
  gt_in_range 32 sg (- int_val sg x) ->
  int_val sg (Int.neg x) = - int_val sg x.
Proof.
  intros sg x H. rewrite bridge_int_neg_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_int_mul_const_no_overflow : forall sg k x,
  gt_in_range 32 sg (k * int_val sg x) ->
  int_val sg (Int.mul (Int.repr k) x) = k * int_val sg x.
Proof.
  intros sg k x H. rewrite bridge_int_mul_const_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

(** *** 64-bit arithmetic *)

Theorem bridge_long_add_wrap : forall sg x y,
  long_val sg (Int64.add x y) = IvalSpec.z_cast 64 sg (long_val sg x + long_val sg y).
Proof.
  intros sg x y. rewrite <- long_val_repr. unfold Int64.add. f_equal.
  apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym; apply long_val_eqm.
Qed.

Theorem bridge_long_sub_wrap : forall sg x y,
  long_val sg (Int64.sub x y) = IvalSpec.z_cast 64 sg (long_val sg x - long_val sg y).
Proof.
  intros sg x y. rewrite <- long_val_repr. unfold Int64.sub. f_equal.
  apply Int64.eqm_samerepr. apply Int64.eqm_sub; apply Int64.eqm_sym; apply long_val_eqm.
Qed.

Theorem bridge_long_mul_wrap : forall sg x y,
  long_val sg (Int64.mul x y) = IvalSpec.z_cast 64 sg (long_val sg x * long_val sg y).
Proof.
  intros sg x y. rewrite <- long_val_repr. unfold Int64.mul. f_equal.
  apply Int64.eqm_samerepr. apply Int64.eqm_mult; apply Int64.eqm_sym; apply long_val_eqm.
Qed.

Theorem bridge_long_neg_wrap : forall sg x,
  long_val sg (Int64.neg x) = IvalSpec.z_cast 64 sg (- long_val sg x).
Proof.
  intros sg x. rewrite <- long_val_repr. unfold Int64.neg. f_equal.
  apply Int64.eqm_samerepr. apply Int64.eqm_neg. apply Int64.eqm_sym. apply long_val_eqm.
Qed.

Theorem bridge_long_mul_const_wrap : forall sg k x,
  long_val sg (Int64.mul (Int64.repr k) x) = IvalSpec.z_cast 64 sg (k * long_val sg x).
Proof.
  intros sg k x. rewrite <- long_val_repr. unfold Int64.mul. f_equal.
  apply Int64.eqm_samerepr. apply Int64.eqm_mult.
  - apply Int64.eqm_sym. apply Int64.eqm_unsigned_repr.
  - apply Int64.eqm_sym. apply long_val_eqm.
Qed.

Theorem bridge_long_add_no_overflow : forall sg x y,
  gt_in_range 64 sg (long_val sg x + long_val sg y) ->
  long_val sg (Int64.add x y) = long_val sg x + long_val sg y.
Proof.
  intros sg x y H. rewrite bridge_long_add_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_long_sub_no_overflow : forall sg x y,
  gt_in_range 64 sg (long_val sg x - long_val sg y) ->
  long_val sg (Int64.sub x y) = long_val sg x - long_val sg y.
Proof.
  intros sg x y H. rewrite bridge_long_sub_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_long_mul_no_overflow : forall sg x y,
  gt_in_range 64 sg (long_val sg x * long_val sg y) ->
  long_val sg (Int64.mul x y) = long_val sg x * long_val sg y.
Proof.
  intros sg x y H. rewrite bridge_long_mul_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_long_neg_no_overflow : forall sg x,
  gt_in_range 64 sg (- long_val sg x) ->
  long_val sg (Int64.neg x) = - long_val sg x.
Proof.
  intros sg x H. rewrite bridge_long_neg_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

Theorem bridge_long_mul_const_no_overflow : forall sg k x,
  gt_in_range 64 sg (k * long_val sg x) ->
  long_val sg (Int64.mul (Int64.repr k) x) = k * long_val sg x.
Proof.
  intros sg k x H. rewrite bridge_long_mul_const_wrap. apply gt_z_cast_id; [lia | exact H].
Qed.

(** *** Conversions between 8-, 16-, 32- and 64-bit integers *)

(** Narrowing to a signed type of [n] bits ([Int.sign_ext]), whatever the
    signedness the source was read at. *)
Theorem bridge_int_sign_ext_cast : forall n sg x,
  1 <= n <= 32 ->
  int_val true (Int.sign_ext n x) = IvalSpec.z_cast n true (int_val sg x).
Proof.
  intros n sg x Hn.
  destruct (IvalCompCertBridge.compcert_int_sign_ext_eq_z_cast n x Hn) as [Hu Hs].
  destruct sg; cbn [int_val]; assumption.
Qed.

(** Narrowing to an unsigned type of [n] bits ([Int.zero_ext]). *)
Theorem bridge_int_zero_ext_cast : forall n sg x,
  1 <= n <= 32 ->
  int_val false (Int.zero_ext n x) = IvalSpec.z_cast n false (int_val sg x).
Proof.
  intros n sg x Hn.
  destruct (IvalCompCertBridge.compcert_int_zero_ext_eq_z_cast n x Hn) as [Hu Hs].
  destruct sg; cbn [int_val]; assumption.
Qed.

(** A 32-bit integer read at another signedness (casts between [int] and
    [unsigned int] do not change the machine word). *)
Theorem bridge_int_reinterpret_cast : forall sg1 sg2 x,
  int_val sg2 x = IvalSpec.z_cast 32 sg2 (int_val sg1 x).
Proof.
  intros sg1 sg2 x. rewrite <- int_val_repr. f_equal. symmetry. apply int_repr_val.
Qed.

Theorem bridge_long_reinterpret_cast : forall sg1 sg2 x,
  long_val sg2 x = IvalSpec.z_cast 64 sg2 (long_val sg1 x).
Proof.
  intros sg1 sg2 x. rewrite <- long_val_repr. f_equal. symmetry. apply long_repr_val.
Qed.

(** Widening of a 32-bit integer to 64 bits (sign or zero extension according
    to the signedness of the source, as [Cop.cast_int_long]). *)
Theorem bridge_long_of_int_cast : forall sg1 sg2 x,
  long_val sg2 (Int64.repr (int_val sg1 x)) = IvalSpec.z_cast 64 sg2 (int_val sg1 x).
Proof.
  intros sg1 sg2 x. apply long_val_repr.
Qed.

(** Truncation of a 64-bit integer to 32 bits ([Int64.loword]). *)
Theorem bridge_int_of_long_cast : forall sg1 sg2 l,
  int_val sg2 (Int64.loword l) = IvalSpec.z_cast 32 sg2 (long_val sg1 l).
Proof.
  intros sg1 sg2 l. unfold Int64.loword. rewrite int_val_repr.
  apply (z_cast_mod_compat 32 64); [lia | lia |].
  symmetry. apply long_val_mod.
Qed.

(** Truncation of a 64-bit integer to 8 or 16 bits. *)
Theorem bridge_long_sign_ext_cast : forall n sg l,
  1 <= n <= 32 ->
  int_val true (Int.sign_ext n (Int64.loword l)) = IvalSpec.z_cast n true (long_val sg l).
Proof.
  intros n sg l Hn.
  rewrite (bridge_int_sign_ext_cast n false _ Hn).
  rewrite (bridge_int_of_long_cast sg false l).
  apply (z_cast_mod_compat n 32); [lia | lia |].
  unfold IvalSpec.z_cast. apply Z.mod_mod. lia.
Qed.

Theorem bridge_long_zero_ext_cast : forall n sg l,
  1 <= n <= 32 ->
  int_val false (Int.zero_ext n (Int64.loword l)) = IvalSpec.z_cast n false (long_val sg l).
Proof.
  intros n sg l Hn.
  rewrite (bridge_int_zero_ext_cast n false _ Hn).
  rewrite (bridge_int_of_long_cast sg false l).
  apply (z_cast_mod_compat n 32); [lia | lia |].
  unfold IvalSpec.z_cast. apply Z.mod_mod. lia.
Qed.

(** ========================================================================= *)
(** Section 2: C types and values ([Ctypes], [Values], [Cop])                 *)
(** ========================================================================= *)

Definition sgb (s : signedness) : bool :=
  match s with
  | Signed => true
  | Unsigned => false
  end.

(** Width and signedness of the integer types of 8 to 64 bits.  [_Bool] is
    left out: a conversion to [_Bool] is a comparison with zero, not a
    wraparound. *)
Definition int_class (t : type) : option (Z * bool) :=
  match t with
  | Tint I8 s _ => Some (8, sgb s)
  | Tint I16 s _ => Some (16, sgb s)
  | Tint I32 s _ => Some (32, sgb s)
  | Tlong s _ => Some (64, sgb s)
  | _ => None
  end.

(** The types C arithmetic is performed at after the integer promotions:
    [(false, sg)] is [Tint I32], [(true, sg)] is [Tlong]. *)
Definition arith_class (t : type) : option (bool * bool) :=
  match t with
  | Tint I32 s _ => Some (false, sgb s)
  | Tlong s _ => Some (true, sgb s)
  | _ => None
  end.

Definition ac_bits (w : bool) : Z := if w then 64 else 32.

Definition gtyp_of_type (t : type) : gtyp :=
  match int_class t with
  | Some (b, sg) => GTInt b sg
  | None =>
      match t with
      | Tpointer _ _ => GTPtr
      | _ => GTOther
      end
  end.

(** The signedness a value of type [t] is read at. *)
Definition sg_of_type (t : type) : bool :=
  match int_class t with
  | Some (_, sg) => sg
  | None => false
  end.

Definition same_arith (t1 t2 : type) : bool :=
  match arith_class t1, arith_class t2 with
  | Some (w1, s1), Some (w2, s2) => Bool.eqb w1 w2 && Bool.eqb s1 s2
  | _, _ => false
  end.

(** The concrete gauges value of a CompCert value read at a signedness.
    [None]: [Vundef], floats and singles. *)
Definition conc_of_val (sg : bool) (v : val) : option gconc :=
  match v with
  | Vint i => Some (base_null, int_val sg i)
  | Vlong l => Some (base_null, long_val sg l)
  | Vptr b ofs => Some (Z.pos b, Ptrofs.unsigned ofs)
  | _ => None
  end.

Lemma archi_ptr64_true : Archi.ptr64 = true.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma int_class_bits : forall t b sg, int_class t = Some (b, sg) -> 1 <= b.
Proof.
  intros t b sg H. destruct t; try discriminate H.
  - destruct i; inversion H; lia.
  - inversion H; lia.
Qed.

Lemma int_class_gtyp : forall t b sg,
  int_class t = Some (b, sg) -> gtyp_of_type t = GTInt b sg.
Proof.
  intros t b sg H. unfold gtyp_of_type. rewrite H. reflexivity.
Qed.

Lemma int_class_sg : forall t b sg, int_class t = Some (b, sg) -> sg_of_type t = sg.
Proof.
  intros t b sg H. unfold sg_of_type. rewrite H. reflexivity.
Qed.

Lemma arith_class_inv : forall t w sg,
  arith_class t = Some (w, sg) ->
  (w = false /\ exists s a, t = Tint I32 s a /\ sgb s = sg) \/
  (w = true /\ exists s a, t = Tlong s a /\ sgb s = sg).
Proof.
  intros t w sg H. destruct t; try discriminate H.
  - destruct i; try discriminate H. inversion H; subst. left. split; [reflexivity |].
    eexists _, _. split; reflexivity.
  - inversion H; subst. right. split; [reflexivity |].
    eexists _, _. split; reflexivity.
Qed.

Lemma arith_class_int_class : forall t w sg,
  arith_class t = Some (w, sg) -> int_class t = Some (ac_bits w, sg).
Proof.
  intros t w sg H.
  destruct (arith_class_inv t w sg H) as [[-> (s & a & -> & E)] | [-> (s & a & -> & E)]];
    cbn [int_class ac_bits]; rewrite E; reflexivity.
Qed.

Lemma arith_class_gtyp : forall t w sg,
  arith_class t = Some (w, sg) -> gtyp_of_type t = GTInt (ac_bits w) sg.
Proof.
  intros t w sg H. apply int_class_gtyp. apply arith_class_int_class. exact H.
Qed.

Lemma arith_class_sg : forall t w sg, arith_class t = Some (w, sg) -> sg_of_type t = sg.
Proof.
  intros t w sg H. eapply int_class_sg. apply arith_class_int_class. exact H.
Qed.

Lemma same_arith_inv : forall t1 t2,
  same_arith t1 t2 = true ->
  exists w sg, arith_class t1 = Some (w, sg) /\ arith_class t2 = Some (w, sg).
Proof.
  intros t1 t2 H. unfold same_arith in H.
  destruct (arith_class t1) as [[w1 s1] |]; [| discriminate H].
  destruct (arith_class t2) as [[w2 s2] |]; [| discriminate H].
  apply andb_true_iff in H. destruct H as [Hw Hs].
  apply eqb_prop in Hw. apply eqb_prop in Hs. subst. eexists _, _. split; reflexivity.
Qed.

Lemma gtyp_of_type_wf : forall t, gtyp_wf (gtyp_of_type t).
Proof.
  intros t. unfold gtyp_of_type.
  destruct (int_class t) as [[b sg] |] eqn:E.
  - cbn [gtyp_wf]. eapply int_class_bits. exact E.
  - destruct t; exact I.
Qed.

(** *** [Cop.classify_cast] and [Cop.sem_binarith] on the integer types *)

Lemma cc_int_int : forall sz1 s1 a1 sz2 s2 a2 b sg,
  int_class (Tint sz2 s2 a2) = Some (b, sg) ->
  classify_cast (Tint sz1 s1 a1) (Tint sz2 s2 a2) = cast_case_i2i sz2 s2.
Proof.
  intros sz1 s1 a1 sz2 s2 a2 b sg H. unfold classify_cast.
  destruct sz2; try discriminate H; reflexivity.
Qed.

Lemma cc_long_int : forall s1 a1 sz2 s2 a2 b sg,
  int_class (Tint sz2 s2 a2) = Some (b, sg) ->
  classify_cast (Tlong s1 a1) (Tint sz2 s2 a2) = cast_case_l2i sz2 s2.
Proof.
  intros s1 a1 sz2 s2 a2 b sg H.
  destruct sz2; try discriminate H; reflexivity.
Qed.

Lemma cc_long_long : forall s1 a1 s2 a2,
  classify_cast (Tlong s1 a1) (Tlong s2 a2) = cast_case_pointer.
Proof.
  intros s1 a1 s2 a2. reflexivity.
Qed.

Lemma sem_binarith_int32 : forall f fl ff fs s a1 a2 v1 v2 m v,
  sem_binarith f fl ff fs v1 (Tint I32 s a1) v2 (Tint I32 s a2) m = Some v ->
  exists i1 i2, v1 = Vint i1 /\ v2 = Vint i2 /\ f s i1 i2 = Some v.
Proof.
  intros f fl ff fs s a1 a2 v1 v2 m v H.
  assert (Hc : classify_binarith (Tint I32 s a1) (Tint I32 s a2) = bin_case_i s)
    by (destruct s; reflexivity).
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H. cbn [binarith_type] in H.
  unfold sem_cast in H.
  rewrite !(cc_int_int _ _ _ I32 s noattr 32 (sgb s) eq_refl) in H.
  destruct v1; try discriminate H.
  destruct v2; try discriminate H.
  cbn [cast_int_int] in H. eexists _, _. split; [reflexivity | split; [reflexivity | exact H]].
Qed.

Lemma sem_binarith_long : forall f fl ff fs s a1 a2 v1 v2 m v,
  sem_binarith f fl ff fs v1 (Tlong s a1) v2 (Tlong s a2) m = Some v ->
  exists l1 l2, v1 = Vlong l1 /\ v2 = Vlong l2 /\ fl s l1 l2 = Some v.
Proof.
  intros f fl ff fs s a1 a2 v1 v2 m v H.
  assert (Hc : classify_binarith (Tlong s a1) (Tlong s a2) = bin_case_l s)
    by (destruct s; reflexivity).
  unfold sem_binarith in H. cbv zeta in H. rewrite Hc in H. cbn [binarith_type] in H.
  unfold sem_cast in H. rewrite !cc_long_long in H. rewrite !archi_ptr64_true in H.
  destruct v1; try discriminate H;
    destruct v2; try discriminate H.
  eexists _, _. split; [reflexivity | split; [reflexivity | exact H]].
Qed.

(** The translated binary operators and their ideal (unbounded) meaning. *)
Definition tr_binop (op : binary_operation) : option gbinop :=
  match op with
  | Oadd => Some GPlusA
  | Osub => Some GMinusA
  | Omul => Some GMult
  | _ => None
  end.

Definition z_binop (gop : gbinop) (x y : Z) : Z :=
  match gop with
  | GPlusA => x + y
  | GMinusA => x - y
  | GMult => x * y
  | GPlusPI k => x + k * y
  | GMinusPI k => x - k * y
  end.

(** [Cop.sem_binary_operation] for [+], [-], [*] at [Tint I32] or [Tlong]:
    both operands are integers and the result is the wrapped ideal result. *)
Theorem bridge_sem_binop_sound : forall ce op gop t1 t2 w sg v1 v2 m v,
  tr_binop op = Some gop ->
  arith_class t1 = Some (w, sg) -> arith_class t2 = Some (w, sg) ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  exists z1 z2,
    conc_of_val sg v1 = Some (base_null, z1) /\
    conc_of_val sg v2 = Some (base_null, z2) /\
    conc_of_val sg v = Some (base_null, IvalSpec.z_cast (ac_bits w) sg (z_binop gop z1 z2)).
Proof.
  intros ce op gop t1 t2 w sg v1 v2 m v Hop H1 H2 Hs.
  destruct (arith_class_inv _ _ _ H1) as [[-> (s1 & a1 & -> & E1)] | [-> (s1 & a1 & -> & E1)]];
    destruct (arith_class_inv _ _ _ H2) as [[Hw (s2 & a2 & -> & E2)] | [Hw (s2 & a2 & -> & E2)]];
    try discriminate Hw.
  - assert (s2 = s1) by (destruct s1, s2; cbn [sgb] in *; congruence). subst s2 sg.
    destruct op; try discriminate Hop; inversion Hop; subst gop;
      cbn [sem_binary_operation] in Hs.
    + unfold sem_add in Hs.
      change (classify_add (Tint I32 s1 a1) (Tint I32 s1 a2)) with add_default in Hs.
      apply sem_binarith_int32 in Hs. destruct Hs as (i1 & i2 & -> & -> & Hf).
      inversion Hf; subst. exists (int_val (sgb s1) i1), (int_val (sgb s1) i2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_int_add_wrap. auto.
    + unfold sem_sub in Hs.
      change (classify_sub (Tint I32 s1 a1) (Tint I32 s1 a2)) with sub_default in Hs.
      apply sem_binarith_int32 in Hs. destruct Hs as (i1 & i2 & -> & -> & Hf).
      inversion Hf; subst. exists (int_val (sgb s1) i1), (int_val (sgb s1) i2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_int_sub_wrap. auto.
    + unfold sem_mul in Hs.
      apply sem_binarith_int32 in Hs. destruct Hs as (i1 & i2 & -> & -> & Hf).
      inversion Hf; subst. exists (int_val (sgb s1) i1), (int_val (sgb s1) i2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_int_mul_wrap. auto.
  - assert (s2 = s1) by (destruct s1, s2; cbn [sgb] in *; congruence). subst s2 sg.
    destruct op; try discriminate Hop; inversion Hop; subst gop;
      cbn [sem_binary_operation] in Hs.
    + unfold sem_add in Hs.
      change (classify_add (Tlong s1 a1) (Tlong s1 a2)) with add_default in Hs.
      apply sem_binarith_long in Hs. destruct Hs as (l1 & l2 & -> & -> & Hf).
      inversion Hf; subst. exists (long_val (sgb s1) l1), (long_val (sgb s1) l2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_long_add_wrap. auto.
    + unfold sem_sub in Hs.
      change (classify_sub (Tlong s1 a1) (Tlong s1 a2)) with sub_default in Hs.
      apply sem_binarith_long in Hs. destruct Hs as (l1 & l2 & -> & -> & Hf).
      inversion Hf; subst. exists (long_val (sgb s1) l1), (long_val (sgb s1) l2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_long_sub_wrap. auto.
    + unfold sem_mul in Hs.
      apply sem_binarith_long in Hs. destruct Hs as (l1 & l2 & -> & -> & Hf).
      inversion Hf; subst. exists (long_val (sgb s1) l1), (long_val (sgb s1) l2).
      cbn [conc_of_val ac_bits z_binop]. rewrite bridge_long_mul_wrap. auto.
Qed.

(** [Cop.sem_unary_operation Oneg] at [Tint I32] or [Tlong]. *)
Theorem bridge_sem_neg_sound : forall t w sg v1 m v,
  arith_class t = Some (w, sg) ->
  sem_unary_operation Oneg v1 t m = Some v ->
  exists z1,
    conc_of_val sg v1 = Some (base_null, z1) /\
    conc_of_val sg v = Some (base_null, IvalSpec.z_cast (ac_bits w) sg (- z1)).
Proof.
  intros t w sg v1 m v H Hs. cbn [sem_unary_operation] in Hs. unfold sem_neg in Hs.
  destruct (arith_class_inv _ _ _ H) as [[-> (s & a & -> & E)] | [-> (s & a & -> & E)]];
    subst sg.
  - assert (Hc : exists s', classify_neg (Tint I32 s a) = neg_case_i s')
      by (destruct s; eexists; reflexivity).
    destruct Hc as [s' Hc]. rewrite Hc in Hs.
    destruct v1; try discriminate Hs. inversion Hs; subst.
    exists (int_val (sgb s) i). cbn [conc_of_val ac_bits]. rewrite bridge_int_neg_wrap. auto.
  - cbn [classify_neg] in Hs.
    destruct v1; try discriminate Hs. inversion Hs; subst.
    exists (long_val (sgb s) i). cbn [conc_of_val ac_bits]. rewrite bridge_long_neg_wrap. auto.
Qed.

(** [Cop.cast_int_int] agrees with [z_cast] at the width and signedness of
    the target, whatever the signedness the source is read at. *)
Theorem bridge_cast_int_int_sound : forall sz s a b sg2 sg1 i,
  int_class (Tint sz s a) = Some (b, sg2) ->
  int_val sg2 (cast_int_int sz s i) = IvalSpec.z_cast b sg2 (int_val sg1 i).
Proof.
  intros sz s a b sg2 sg1 i H.
  destruct sz; try discriminate H; destruct s; inversion H; subst; cbn [cast_int_int sgb].
  - apply bridge_int_sign_ext_cast. lia.
  - apply bridge_int_zero_ext_cast. lia.
  - apply bridge_int_sign_ext_cast. lia.
  - apply bridge_int_zero_ext_cast. lia.
  - apply bridge_int_reinterpret_cast.
  - apply bridge_int_reinterpret_cast.
Qed.

(** [Cop.sem_cast] between integer types of 8 to 64 bits is the cast of the
    gauges semantics ([gt_cast_result]): an integer is wrapped at the target
    type, and a pointer held in a 64-bit integer is kept by a cast to a
    64-bit integer type (the only such cast CompCert defines on [Vptr]). *)
Theorem bridge_sem_cast_sound : forall cfg v t1 t2 m v' b1 sg1 b2 sg2,
  cfg_ptr_bits cfg = 64 ->
  int_class t1 = Some (b1, sg1) -> int_class t2 = Some (b2, sg2) ->
  sem_cast v t1 t2 m = Some v' ->
  exists c c',
    conc_of_val sg1 v = Some c /\ conc_of_val sg2 v' = Some c' /\
    gt_cast_result cfg (GTInt b2 sg2) c c'.
Proof.
  intros cfg v t1 t2 m v' b1 sg1 b2 sg2 Hptr H1 H2 Hs.
  assert (Hnull : forall z, gt_cast_result cfg (GTInt b2 sg2) (base_null, z)
                              (base_null, IvalSpec.z_cast b2 sg2 z)).
  { intros z. unfold gt_cast_result, gt_is_null. cbn [fst snd]. reflexivity. }
  unfold sem_cast in Hs.
  destruct t2 as [| sz2 s2 a2 | s2 a2 | | | | | |]; try discriminate H2;
    destruct t1 as [| sz1 s1 a1 | s1 a1 | | | | | |]; try discriminate H1.
  - (* int to int *)
    rewrite (cc_int_int sz1 s1 a1 sz2 s2 a2 b2 sg2 H2) in Hs.
    destruct v; try discriminate Hs. inversion Hs; subst v'.
    eexists _, _. cbn [conc_of_val]. split; [reflexivity | split; [reflexivity |]].
    assert (Hsg1 : sgb s1 = sg1) by (destruct sz1; inversion H1; reflexivity).
    assert (Hsg2 : sgb s2 = sg2) by (destruct sz2; inversion H2; reflexivity).
    rewrite (bridge_cast_int_int_sound sz2 s2 a2 b2 sg2 sg1 i H2).
    apply Hnull.
  - (* long to int *)
    rewrite (cc_long_int s1 a1 sz2 s2 a2 b2 sg2 H2) in Hs.
    destruct v; try discriminate Hs. inversion Hs; subst v'.
    inversion H1; subst b1 sg1.
    eexists _, _. cbn [conc_of_val]. split; [reflexivity | split; [reflexivity |]].
    rewrite (bridge_cast_int_int_sound sz2 s2 a2 b2 sg2 false _ H2).
    change (Int.repr (Int64.unsigned i)) with (Int64.loword i).
    rewrite (bridge_int_of_long_cast (sgb s1) false i).
    assert (Hb2 : 1 <= b2 <= 32) by (destruct sz2; inversion H2; lia).
    replace (IvalSpec.z_cast b2 sg2 (IvalSpec.z_cast 32 false (long_val (sgb s1) i)))
      with (IvalSpec.z_cast b2 sg2 (long_val (sgb s1) i)).
    + apply Hnull.
    + apply (z_cast_mod_compat b2 32); [lia | lia |].
      unfold IvalSpec.z_cast. symmetry. apply Z.mod_mod. lia.
  - (* int to long *)
    cbn [classify_cast] in Hs.
    destruct v; try discriminate Hs. inversion Hs; subst v'.
    inversion H2; subst b2 sg2.
    assert (Hsg1 : sgb s1 = sg1) by (destruct sz1; inversion H1; reflexivity).
    eexists _, _. cbn [conc_of_val]. split; [reflexivity | split; [reflexivity |]].
    replace (cast_int_long s1 i) with (Int64.repr (int_val sg1 i))
      by (subst sg1; destruct s1; reflexivity).
    rewrite bridge_long_of_int_cast. apply Hnull.
  - (* long to long: the machine word is kept, a pointer too *)
    rewrite cc_long_long in Hs. rewrite !archi_ptr64_true in Hs.
    inversion H1; subst b1 sg1. inversion H2; subst b2 sg2.
    destruct v; try discriminate Hs; inversion Hs; subst v'.
    + eexists _, _. cbn [conc_of_val]. split; [reflexivity | split; [reflexivity |]].
      rewrite (bridge_long_reinterpret_cast (sgb s1) (sgb s2) i). apply Hnull.
    + eexists _, _. cbn [conc_of_val]. split; [reflexivity | split; [reflexivity |]].
      unfold gt_cast_result, gt_is_null. cbn [fst snd].
      rewrite Hptr. reflexivity.
Qed.

(** [Cop.sem_binary_operation Olt] on two signed operands of the same
    arithmetic type, followed by [Cop.bool_val]: the truth value is the
    comparison of the two integers. *)
Lemma bool_val_of_bool : forall x m,
  bool_val (Val.of_bool x) (Tint I32 Signed noattr) m = Some x.
Proof.
  intros [|] m; reflexivity.
Qed.

Theorem bridge_sem_lt_sound : forall ce t w v1 v2 m v b,
  arith_class t = Some (w, true) ->
  sem_binary_operation ce Olt v1 t v2 t m = Some v ->
  bool_val v (Tint I32 Signed noattr) m = Some b ->
  exists z1 z2,
    conc_of_val true v1 = Some (base_null, z1) /\
    conc_of_val true v2 = Some (base_null, z2) /\
    (b = true <-> z1 < z2).
Proof.
  intros ce t w v1 v2 m v b Ht Hs Hb. cbn [sem_binary_operation] in Hs. unfold sem_cmp in Hs.
  destruct (arith_class_inv _ _ _ Ht) as [[-> (s & a & -> & E)] | [-> (s & a & -> & E)]];
    destruct s; try discriminate E.
  - change (classify_cmp (Tint I32 Signed a) (Tint I32 Signed a)) with cmp_default in Hs.
    apply sem_binarith_int32 in Hs. destruct Hs as (i1 & i2 & -> & -> & Hf).
    cbv beta iota in Hf. cbn [Int.cmp] in Hf. inversion Hf; subst v.
    rewrite bool_val_of_bool in Hb. inversion Hb; subst b.
    exists (Int.signed i1), (Int.signed i2). cbn [conc_of_val int_val].
    split; [reflexivity | split; [reflexivity |]].
    unfold Int.lt. destruct (zlt (Int.signed i1) (Int.signed i2)); split; intro Hx;
      try assumption; try reflexivity; try discriminate Hx; lia.
  - change (classify_cmp (Tlong Signed a) (Tlong Signed a)) with cmp_default in Hs.
    apply sem_binarith_long in Hs. destruct Hs as (l1 & l2 & -> & -> & Hf).
    cbv beta iota in Hf. cbn [Int64.cmp] in Hf. inversion Hf; subst v.
    rewrite bool_val_of_bool in Hb. inversion Hb; subst b.
    exists (Int64.signed l1), (Int64.signed l2). cbn [conc_of_val long_val].
    split; [reflexivity | split; [reflexivity |]].
    unfold Int64.lt. destruct (zlt (Int64.signed l1) (Int64.signed l2)); split; intro Hx;
      try assumption; try reflexivity; try discriminate Hx; lia.
Qed.

(** ========================================================================= *)
(** Section 3: temporaries and the concretization of abstract states          *)
(** ========================================================================= *)

(** [env_match sgn le rho]: the gauges environment [rho] agrees with the
    temporaries [le].  Only the temporaries that hold an integer or a pointer
    are constrained. *)
Definition env_match (sgn : ident -> bool) (le : temp_env) (rho : base_id -> gconc) : Prop :=
  forall id v c,
    le ! id = Some v -> conc_of_val (sgn id) v = Some c -> rho (Z.pos id) = c.

(** Every [temp_env] has a matching environment. *)
Definition env_of_temps (sgn : ident -> bool) (le : temp_env) : base_id -> gconc :=
  fun b =>
    match b with
    | Z.pos id =>
        match le ! id with
        | Some v =>
            match conc_of_val (sgn id) v with
            | Some c => c
            | None => (base_null, 0)
            end
        | None => (base_null, 0)
        end
    | _ => (base_null, 0)
    end.

Lemma env_match_env_of_temps : forall sgn le, env_match sgn le (env_of_temps sgn le).
Proof.
  intros sgn le id v c Hv Hc. unfold env_of_temps. rewrite Hv, Hc. reflexivity.
Qed.

Lemma env_match_set : forall sgn le rho id v c,
  env_match sgn le rho ->
  (forall c', conc_of_val (sgn id) v = Some c' -> c' = c) ->
  env_match sgn (PTree.set id v le) (env_set rho (Z.pos id) c).
Proof.
  intros sgn le rho id v c Hm Hc id' v' c' Hg' Hc'. unfold env_set.
  destruct (peq id' id) as [-> | Hne].
  - rewrite PTree.gss in Hg'. inversion Hg'; subst v'. rewrite Z.eqb_refl.
    symmetry. apply Hc. exact Hc'.
  - rewrite PTree.gso in Hg' by exact Hne.
    replace (Z.eqb (Z.pos id') (Z.pos id)) with false
      by (symmetry; apply Z.eqb_neq; congruence).
    eapply Hm; eassumption.
Qed.

(** The temporaries [le] are a concrete state of the abstract state [s] with
    the ghost loop counters [lams] (innermost first). *)
Definition bridge_gamma (sgn : ident -> bool) (s : gstate) (lams : list Z)
    (le : temp_env) : Prop :=
  exists rho, env_match sgn le rho /\ gamma_gstate s (mk_gcs rho lams).

Theorem bridge_gamma_empty : forall sgn le, bridge_gamma sgn g_empty [] le.
Proof.
  intros sgn le. exists (env_of_temps sgn le).
  split; [apply env_match_env_of_temps | apply g_empty_sound].
Qed.

Theorem bridge_enter_loop_sound : forall sgn l s lams le,
  bridge_gamma sgn s lams le -> bridge_gamma sgn (g_enter_loop l s) (0 :: lams) le.
Proof.
  intros sgn l s lams le (rho & Hm & Hg). exists rho.
  split; [exact Hm | apply g_enter_loop_sound; exact Hg].
Qed.

Theorem bridge_inc_sound : forall sgn s s' lam lams le,
  wf_gstate s -> g_inc s = Some s' ->
  bridge_gamma sgn s (lam :: lams) le -> bridge_gamma sgn s' ((lam + 1) :: lams) le.
Proof.
  intros sgn s s' lam lams le Hwf Hi (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_inc_sound s s' rho lam lams Hwf Hi Hg)].
Qed.

Theorem bridge_leave_loop_sound : forall sgn l s s' lam lams le,
  wf_gstate s -> g_leave_loop l s = Some s' ->
  bridge_gamma sgn s (lam :: lams) le -> bridge_gamma sgn s' lams le.
Proof.
  intros sgn l s s' lam lams le Hwf Hl (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_leave_loop_sound l s s' rho lam lams Hwf Hl Hg)].
Qed.

Theorem bridge_join_sound_l : forall sgn s1 s2 s lams le,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s ->
  bridge_gamma sgn s1 lams le -> bridge_gamma sgn s lams le.
Proof.
  intros sgn s1 s2 s lams le W1 W2 Hj (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_join_sound_l s1 s2 s _ W1 W2 Hj Hg)].
Qed.

Theorem bridge_join_sound_r : forall sgn s1 s2 s lams le,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s ->
  bridge_gamma sgn s2 lams le -> bridge_gamma sgn s lams le.
Proof.
  intros sgn s1 s2 s lams le W1 W2 Hj (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_join_sound_r s1 s2 s _ W1 W2 Hj Hg)].
Qed.

Theorem bridge_widen_sound_l : forall sgn stmt s1 s2 s lams le,
  wf_gstate s1 -> wf_gstate s2 -> g_widen stmt s1 s2 = Some s ->
  bridge_gamma sgn s1 lams le -> bridge_gamma sgn s lams le.
Proof.
  intros sgn stmt s1 s2 s lams le W1 W2 Hw (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_widen_sound_l stmt s1 s2 s _ W1 W2 Hw Hg)].
Qed.

Theorem bridge_widen_sound_r : forall sgn stmt s1 s2 s lams le,
  wf_gstate s1 -> wf_gstate s2 -> g_widen stmt s1 s2 = Some s ->
  bridge_gamma sgn s2 lams le -> bridge_gamma sgn s lams le.
Proof.
  intros sgn stmt s1 s2 s lams le W1 W2 Hw (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_widen_sound_r stmt s1 s2 s _ W1 W2 Hw Hg)].
Qed.

Theorem bridge_is_included_sound : forall sgn s1 s2 lams le,
  wf_gstate s1 -> wf_gstate s2 -> g_is_included s1 s2 = true ->
  bridge_gamma sgn s1 lams le -> bridge_gamma sgn s2 lams le.
Proof.
  intros sgn s1 s2 lams le W1 W2 Hi (rho & Hm & Hg). exists rho.
  split; [exact Hm | exact (g_is_included_sound s1 s2 _ W1 W2 Hi Hg)].
Qed.

(** Binding a formal whose value lies in [v] ([D.start_call]). *)
Theorem bridge_bind_arg_sound : forall sgn s lams le id vv c v,
  wf_gstate s -> wf_gv v -> bridge_gamma sgn s lams le ->
  le ! id = Some vv -> conc_of_val (sgn id) vv = Some c -> gamma_gv v c ->
  bridge_gamma sgn (g_bind_arg (Z.pos id) (Some v) s) lams le.
Proof.
  intros sgn s lams le id vv c v Hwf Hwv (rho & Hm & Hg) Hle Hc Hv. exists rho.
  split; [exact Hm |].
  pose proof (g_bind_arg_sound (Z.pos id) v s (mk_gcs rho lams) c Hwf Hwv Hg Hv) as H.
  cbn [gc_env gc_lams] in H.
  apply (gt_gamma_gstate_env_ext _ (env_set rho (Z.pos id) c)); [| exact H].
  intros b v0 _. unfold env_set. destruct (Z.eqb_spec b (Z.pos id)) as [-> | Hne];
    [| reflexivity].
  eapply Hm; eassumption.
Qed.

(** The interval the domain gives for a tracked temporary contains its
    value ([D.extract_lval]). *)
Theorem bridge_eval_var_sound : forall sgn s lams le id vv c v,
  wf_gstate s -> bridge_gamma sgn s lams le ->
  g_eval_var s (Z.pos id) = Some v ->
  le ! id = Some vv -> conc_of_val (sgn id) vv = Some c ->
  gamma_gv v c.
Proof.
  intros sgn s lams le id vv c v Hwf (rho & Hm & Hg) He Hle Hc.
  rewrite <- (Hm id vv c Hle Hc).
  exact (g_eval_var_sound s (mk_gcs rho lams) (Z.pos id) v Hwf Hg He).
Qed.

(** A guard that bounds a temporary: [G.backward_loop] through [g_assume].
    The loop identifiers of the stack must be pairwise distinct. *)
Theorem bridge_assume_sound : forall sgn s lams le id vv c v,
  wf_gstate s -> wf_gv v -> NoDup (map fst (gs_loops s)) ->
  bridge_gamma sgn s lams le ->
  le ! id = Some vv -> conc_of_val (sgn id) vv = Some c -> gamma_gv v c ->
  exists s',
    g_assume s (Z.pos id) v = Some s' /\ wf_gstate s' /\ bridge_gamma sgn s' lams le.
Proof.
  intros sgn s lams le id vv c v Hwf Hwv Hnd (rho & Hm & Hg) Hle Hc Hv.
  destruct (g_assume_sound s (mk_gcs rho lams) (Z.pos id) v Hwf Hwv Hnd Hg)
    as (s' & Ha & Hw' & Hg').
  { cbn [gc_env]. rewrite (Hm id vv c Hle Hc). exact Hv. }
  exists s'. split; [exact Ha | split; [exact Hw' |]].
  exists rho. split; [exact Hm | exact Hg'].
Qed.

(** ========================================================================= *)
(** Section 4: expressions ([Clight.eval_expr])                               *)
(** ========================================================================= *)

(** Translation of the supported fragment of [Clight.expr] to the expression
    language of [GaugesTransfer].  [sgn] gives the signedness of the declared
    type of each temporary; an [Etempvar] whose annotation disagrees with it
    is not translated.  Constants carry their value as the oracle of a leaf,
    which is what [to_v] gives upstream.  Every other node has no oracle. *)
Fixpoint tr_expr (sgn : ident -> bool) (a : expr) : gexp :=
  match a with
  | Econst_int i t =>
      GELeaf (gtyp_of_type t) (Some (gv_of_int (int_val (sg_of_type t) i)))
  | Econst_long l t =>
      GELeaf (gtyp_of_type t) (Some (gv_of_int (long_val (sg_of_type t) l)))
  | Etempvar id t =>
      if Bool.eqb (sg_of_type t) (sgn id)
      then GEVar (gtyp_of_type t) None (Z.pos id)
      else GELeaf (gtyp_of_type t) None
  | Eunop op a1 t =>
      match op with
      | Oneg =>
          if same_arith (typeof a1) t
          then GENeg (gtyp_of_type t) None (tr_expr sgn a1)
          else GELeaf (gtyp_of_type t) None
      | _ => GELeaf (gtyp_of_type t) None
      end
  | Ebinop op a1 a2 t =>
      match tr_binop op with
      | Some gop =>
          if same_arith (typeof a1) t && same_arith (typeof a2) t
          then GEBin (gtyp_of_type t) None gop (tr_expr sgn a1) (tr_expr sgn a2)
          else GELeaf (gtyp_of_type t) None
      | None => GELeaf (gtyp_of_type t) None
      end
  | Ecast a1 t =>
      match int_class t, int_class (typeof a1) with
      | Some _, Some _ => GECast (gtyp_of_type t) None (tr_expr sgn a1)
      | _, _ => GELeaf (gtyp_of_type t) None
      end
  | _ => GELeaf (gtyp_of_type (typeof a)) None
  end.

Lemma tr_expr_typ : forall sgn a, gexp_typ (tr_expr sgn a) = gtyp_of_type (typeof a).
Proof.
  intros sgn a. destruct a; cbn [tr_expr typeof gexp_typ]; try reflexivity.
  - destruct (Bool.eqb _ _); reflexivity.
  - destruct u; try reflexivity. destruct (same_arith _ _); reflexivity.
  - destruct (tr_binop b); [| reflexivity]. destruct (_ && _); reflexivity.
  - destruct (int_class t) as [p |]; [| reflexivity].
    destruct (int_class (typeof a)) as [q |]; reflexivity.
Qed.

Lemma tr_expr_wf : forall sgn a, gexp_wf (tr_expr sgn a).
Proof.
  intros sgn.
  assert (L : forall t o, gt_oracle_wf o -> gexp_wf (GELeaf (gtyp_of_type t) o)).
  { intros t o Ho. cbn [gexp_wf gexp_oracle gexp_typ].
    split; [exact Ho | split; [apply gtyp_of_type_wf | exact I]]. }
  induction a; cbn [tr_expr]; try (apply L; exact I).
  - apply L. apply gt_gv_of_int_wf.
  - apply L. apply gt_gv_of_int_wf.
  - destruct (Bool.eqb _ _); [| apply L; exact I].
    cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
    split; [exact I | split; [apply gtyp_of_type_wf | exact I]].
  - destruct u; try (apply L; exact I).
    destruct (same_arith (typeof a) t) eqn:E; [| apply L; exact I].
    cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
    split; [exact I | split; [apply gtyp_of_type_wf | split; [| exact IHa]]].
    rewrite tr_expr_typ. apply same_arith_inv in E. destruct E as (w & sg & H1 & H2).
    rewrite (arith_class_gtyp _ _ _ H1), (arith_class_gtyp _ _ _ H2). reflexivity.
  - destruct (tr_binop b); [| apply L; exact I].
    destruct (_ && _); [| apply L; exact I].
    cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
    split; [exact I | split; [apply gtyp_of_type_wf | split; assumption]].
  - destruct (int_class t) as [p |]; [| apply L; exact I].
    destruct (int_class (typeof a)) as [q |]; [| apply L; exact I].
    cbn [gexp_wf gexp_oracle gexp_typ gt_oracle_wf].
    split; [exact I | split; [apply gtyp_of_type_wf | exact IHa]].
Qed.

(** The overflow premise.  [range_ok cfg t z]: if the overflow alarm of the
    signedness of [t] is enabled, the ideal result [z] is in the range of
    [t]. *)
Definition range_ok (cfg : gconfig) (t : type) (z : Z) : Prop :=
  match int_class t with
  | Some (b, sg) => cfg_overflow_alarm cfg sg = true -> gt_in_range b sg z
  | None => True
  end.

(** [bridge_no_alarm cfg ge e le m a]: in the evaluation of [a] in this very
    state, no arithmetic node whose overflow alarm is enabled in [cfg] leaves
    the range of its type.  With an alarm enabled this is the C99 premise
    "no signed overflow" (the execution would otherwise be stopped by the
    alarm); with both alarms off it holds trivially. *)
Fixpoint bridge_no_alarm (cfg : gconfig) (ge : genv) (e : env) (le : temp_env) (m : mem)
    (a : expr) : Prop :=
  match a with
  | Ecast a1 _ => bridge_no_alarm cfg ge e le m a1
  | Eunop _ a1 t =>
      bridge_no_alarm cfg ge e le m a1 /\
      (forall v1 c1,
         eval_expr ge e le m a1 v1 ->
         conc_of_val (sg_of_type (typeof a1)) v1 = Some c1 ->
         range_ok cfg t (- snd c1))
  | Ebinop op a1 a2 t =>
      bridge_no_alarm cfg ge e le m a1 /\
      bridge_no_alarm cfg ge e le m a2 /\
      (forall gop v1 v2 c1 c2,
         tr_binop op = Some gop ->
         eval_expr ge e le m a1 v1 -> eval_expr ge e le m a2 v2 ->
         conc_of_val (sg_of_type (typeof a1)) v1 = Some c1 ->
         conc_of_val (sg_of_type (typeof a2)) v2 = Some c2 ->
         range_ok cfg t (z_binop gop (snd c1) (snd c2)))
  | _ => True
  end.

Lemma range_ok_wrap : forall cfg t z,
  cfg_signed_overflow cfg = false -> cfg_unsigned_overflow cfg = false ->
  range_ok cfg t z.
Proof.
  intros cfg t z Hs Hu. unfold range_ok.
  destruct (int_class t) as [[b sg] |]; [| exact I].
  unfold cfg_overflow_alarm. destruct sg; intro H; congruence.
Qed.

Theorem bridge_no_alarm_wrap : forall cfg ge e le m a,
  cfg_signed_overflow cfg = false -> cfg_unsigned_overflow cfg = false ->
  bridge_no_alarm cfg ge e le m a.
Proof.
  intros cfg ge e le m a Hs Hu.
  induction a; cbn [bridge_no_alarm]; try exact I.
  - split; [exact IHa |]. intros. apply range_ok_wrap; assumption.
  - split; [exact IHa1 | split; [exact IHa2 |]]. intros. apply range_ok_wrap; assumption.
  - exact IHa.
Qed.

Lemma arith_result_intro : forall cfg t w sg z,
  arith_class t = Some (w, sg) -> range_ok cfg t z ->
  gt_arith_result cfg (gtyp_of_type t) (base_null, z)
    (base_null, IvalSpec.z_cast (ac_bits w) sg z).
Proof.
  intros cfg t w sg z H Hr. rewrite (arith_class_gtyp _ _ _ H).
  unfold range_ok in Hr. rewrite (arith_class_int_class _ _ _ H) in Hr.
  unfold gt_arith_result, gt_is_null. cbn [fst snd]. rewrite Z.eqb_refl.
  split; [exact Hr | reflexivity].
Qed.

Lemma binop_ideal_null : forall op gop z1 z2,
  tr_binop op = Some gop ->
  gt_binop_ideal gop (base_null, z1) (base_null, z2) (base_null, z_binop gop z1 z2).
Proof.
  intros op gop z1 z2 H.
  destruct op; try discriminate H; inversion H; subst gop;
    cbn [gt_binop_ideal z_binop fst snd]; intros; reflexivity.
Qed.

Ltac br_leaf := cbn [gexp_sem gexp_oracle gt_oracle_ok]; split; exact I.

Ltac br_inv_eval H :=
  inversion H; subst;
  try match goal with
      | L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inversion L]
      end.

(** Clight evaluation refines the relational semantics [gexp_sem] of the
    translated expression: the value Clight computes, read at the signedness
    of the type of the expression, is a value of [gexp_sem]. *)
Theorem bridge_eval_expr_gexp_sem : forall cfg sgn ge e le m rho a v c,
  cfg_ptr_bits cfg = 64 -> env_match sgn le rho ->
  eval_expr ge e le m a v ->
  bridge_no_alarm cfg ge e le m a ->
  conc_of_val (sg_of_type (typeof a)) v = Some c ->
  gexp_sem cfg rho (tr_expr sgn a) c.
Proof.
  intros cfg sgn ge e le m rho a v c Hptr Hm. revert v c.
  induction a as [i t | f t | f t | i t | id t | id t | a IH t | a IH t | op a IH t
                 | op a1 IH1 a2 IH2 t | a IH t | a IH f t | t1 t | t1 t];
    intros v c Hev Hna Hc; cbn [tr_expr typeof] in *; try br_leaf.
  - (* Econst_int *)
    br_inv_eval Hev. cbn [conc_of_val] in Hc. inversion Hc; subst c.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [apply gt_gv_of_int_gamma | exact I].
  - (* Econst_long *)
    br_inv_eval Hev. cbn [conc_of_val] in Hc. inversion Hc; subst c.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [apply gt_gv_of_int_gamma | exact I].
  - (* Etempvar *)
    destruct (Bool.eqb (sg_of_type t) (sgn id)) eqn:E; [| br_leaf].
    apply eqb_prop in E. br_inv_eval Hev.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [exact I |].
    symmetry. eapply Hm; [eassumption |]. rewrite <- E. exact Hc.
  - (* Eunop *)
    destruct op; try br_leaf.
    destruct (same_arith (typeof a) t) eqn:Esa; [| br_leaf].
    apply same_arith_inv in Esa. destruct Esa as (w & sg & Ha & Ht).
    cbn [bridge_no_alarm] in Hna. destruct Hna as [Hna1 Hrange].
    br_inv_eval Hev.
    match goal with
    | He : eval_expr _ _ _ _ a ?v1, Hs : sem_unary_operation Oneg ?v1 _ _ = Some _ |- _ =>
        rename He into Hea; rename Hs into Hsa
    end.
    destruct (bridge_sem_neg_sound _ _ _ _ _ _ Ha Hsa) as (z1 & Hc1 & Hcv).
    rewrite (arith_class_sg _ _ _ Ht) in Hc. rewrite Hcv in Hc. inversion Hc; subst c.
    rewrite <- (arith_class_sg _ _ _ Ha) in Hc1.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [exact I |].
    exists (base_null, z1), (base_null, - z1). split; [| split].
    + exact (IH _ _ Hea Hna1 Hc1).
    + intros _. reflexivity.
    + apply arith_result_intro; [exact Ht |]. exact (Hrange _ _ Hea Hc1).
  - (* Ebinop *)
    destruct (tr_binop op) as [gop |] eqn:Eop; [| br_leaf].
    destruct (same_arith (typeof a1) t && same_arith (typeof a2) t) eqn:Esa; [| br_leaf].
    apply andb_true_iff in Esa. destruct Esa as [Esa1 Esa2].
    apply same_arith_inv in Esa1. destruct Esa1 as (w & sg & Ha1 & Ht).
    apply same_arith_inv in Esa2. destruct Esa2 as (w' & sg' & Ha2 & Ht').
    rewrite Ht in Ht'. inversion Ht'; subst w' sg'.
    cbn [bridge_no_alarm] in Hna. destruct Hna as (Hna1 & Hna2 & Hrange).
    br_inv_eval Hev.
    match goal with
    | He1 : eval_expr _ _ _ _ a1 ?v1, He2 : eval_expr _ _ _ _ a2 ?v2,
      Hs : sem_binary_operation _ op ?v1 _ ?v2 _ _ = Some _ |- _ =>
        rename He1 into Hea1; rename He2 into Hea2; rename Hs into Hsa
    end.
    destruct (bridge_sem_binop_sound _ _ _ _ _ _ _ _ _ _ _ Eop Ha1 Ha2 Hsa)
      as (z1 & z2 & Hc1 & Hc2 & Hcv).
    rewrite (arith_class_sg _ _ _ Ht) in Hc. rewrite Hcv in Hc. inversion Hc; subst c.
    rewrite <- (arith_class_sg _ _ _ Ha1) in Hc1.
    rewrite <- (arith_class_sg _ _ _ Ha2) in Hc2.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [exact I |].
    exists (base_null, z1), (base_null, z2), (base_null, z_binop gop z1 z2).
    split; [| split; [| split]].
    + exact (IH1 _ _ Hea1 Hna1 Hc1).
    + exact (IH2 _ _ Hea2 Hna2 Hc2).
    + eapply binop_ideal_null. exact Eop.
    + apply arith_result_intro; [exact Ht |].
      exact (Hrange gop _ _ (base_null, z1) (base_null, z2) Eop Hea1 Hea2 Hc1 Hc2).
  - (* Ecast *)
    destruct (int_class t) as [[b2 sg2] |] eqn:E2; [| br_leaf].
    destruct (int_class (typeof a)) as [[b1 sg1] |] eqn:E1; [| br_leaf].
    cbn [bridge_no_alarm] in Hna.
    br_inv_eval Hev.
    match goal with
    | He : eval_expr _ _ _ _ a ?v1, Hs : sem_cast ?v1 _ _ _ = Some _ |- _ =>
        rename He into Hea; rename Hs into Hsa
    end.
    destruct (bridge_sem_cast_sound cfg _ _ _ _ _ _ _ _ _ Hptr E1 E2 Hsa)
      as (c1 & c' & Hc1 & Hc' & Hres).
    rewrite (int_class_sg _ _ _ E2) in Hc. rewrite Hc' in Hc. inversion Hc; subst c.
    rewrite <- (int_class_sg _ _ _ E1) in Hc1.
    cbn [gexp_sem gexp_oracle gt_oracle_ok]. split; [exact I |].
    exists c1. split.
    + exact (IH _ _ Hea Hna Hc1).
    + rewrite (int_class_gtyp _ _ _ E2). exact Hres.
Qed.

(** End to end: when the abstract state concretizes to an environment that
    matches the temporaries, the gauge [g_translate_exp] returns for a Clight
    expression contains the value Clight computes for it, and so does the
    interval [g_eval_gauge] derives from the gauge. *)
Theorem bridge_translate_exp_sound : forall cfg sgn ge e le m a v s lams g c,
  cfg_ptr_bits cfg = 64 -> wf_gstate s ->
  bridge_gamma sgn s lams le ->
  eval_expr ge e le m a v ->
  bridge_no_alarm cfg ge e le m a ->
  conc_of_val (sg_of_type (typeof a)) v = Some c ->
  g_translate_exp cfg s (tr_expr sgn a) = Some g ->
  gamma_gauge lams g c /\ gamma_gv (g_eval_gauge s g) c.
Proof.
  intros cfg sgn ge e le m a v s lams g c Hptr Hwf (rho & Hm & Hg) Hev Hna Hc Htr.
  assert (Hcfg : cfg_wf cfg) by (unfold cfg_wf; lia).
  pose proof (bridge_eval_expr_gexp_sem cfg sgn ge e le m rho a v c Hptr Hm Hev Hna Hc) as Hsem.
  pose proof (g_translate_exp_sound cfg s (mk_gcs rho lams) (tr_expr sgn a) g c
                Hcfg Hwf (tr_expr_wf sgn a) Hg Hsem Htr) as Hgg.
  cbn [gc_lams] in Hgg. split; [exact Hgg |].
  apply (g_eval_gauge_sound s g lams c Hwf).
  - exact (g_translate_exp_wf cfg s (tr_expr sgn a) g Hwf (tr_expr_wf sgn a) Htr).
  - exact (proj1 Hg).
  - exact Hgg.
Qed.

(** The wrapping configuration: both overflow alarms off, 64-bit pointers.
    Its [gexp_sem] is CompCert's semantics, without any premise. *)
Definition bridge_cfg_wrap : gconfig := mk_gconfig false false 64.

Theorem bridge_translate_exp_wrap_sound : forall sgn ge e le m a v s lams g c,
  wf_gstate s ->
  bridge_gamma sgn s lams le ->
  eval_expr ge e le m a v ->
  conc_of_val (sg_of_type (typeof a)) v = Some c ->
  g_translate_exp bridge_cfg_wrap s (tr_expr sgn a) = Some g ->
  gamma_gauge lams g c /\ gamma_gv (g_eval_gauge s g) c.
Proof.
  intros sgn ge e le m a v s lams g c Hwf Hg Hev Hc Htr.
  eapply (bridge_translate_exp_sound bridge_cfg_wrap); try eassumption; try reflexivity.
  apply bridge_no_alarm_wrap; reflexivity.
Qed.

(** Expressions whose value is always an integer or a pointer when they
    evaluate at all (no [Vundef], no float). *)
Definition expr_defined (a : expr) : bool :=
  match a with
  | Econst_int _ _ => true
  | Econst_long _ _ => true
  | Eunop op a1 t =>
      match op with
      | Oneg => same_arith (typeof a1) t
      | _ => false
      end
  | Ebinop op a1 a2 t =>
      match tr_binop op with
      | Some _ => same_arith (typeof a1) t && same_arith (typeof a2) t
      | None => false
      end
  | Ecast a1 t =>
      match int_class t, int_class (typeof a1) with
      | Some _, Some _ => true
      | _, _ => false
      end
  | _ => false
  end.

Theorem bridge_expr_defined_sound : forall ge e le m a v,
  expr_defined a = true -> eval_expr ge e le m a v ->
  exists c, conc_of_val (sg_of_type (typeof a)) v = Some c.
Proof.
  intros ge e le m a v Hd Hev.
  destruct a; cbn [expr_defined typeof] in *; try discriminate Hd.
  - br_inv_eval Hev. eexists. reflexivity.
  - br_inv_eval Hev. eexists. reflexivity.
  - destruct u; try discriminate Hd.
    apply same_arith_inv in Hd. destruct Hd as (w & sg & Ha & Ht).
    br_inv_eval Hev.
    match goal with
    | Hs : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
        destruct (bridge_sem_neg_sound _ _ _ _ _ _ Ha Hs) as (z1 & _ & Hcv)
    end.
    rewrite (arith_class_sg _ _ _ Ht). eexists. exact Hcv.
  - destruct (tr_binop b) as [gop |] eqn:Eop; [| discriminate Hd].
    apply andb_true_iff in Hd. destruct Hd as [Esa1 Esa2].
    apply same_arith_inv in Esa1. destruct Esa1 as (w & sg & Ha1 & Ht).
    apply same_arith_inv in Esa2. destruct Esa2 as (w' & sg' & Ha2 & Ht').
    rewrite Ht in Ht'. inversion Ht'; subst w' sg'.
    br_inv_eval Hev.
    match goal with
    | Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        destruct (bridge_sem_binop_sound _ _ _ _ _ _ _ _ _ _ _ Eop Ha1 Ha2 Hs)
          as (z1 & z2 & _ & _ & Hcv)
    end.
    rewrite (arith_class_sg _ _ _ Ht). eexists. exact Hcv.
  - destruct (int_class t) as [[b2 sg2] |] eqn:E2; [| discriminate Hd].
    destruct (int_class (typeof a)) as [[b1 sg1] |] eqn:E1; [| discriminate Hd].
    br_inv_eval Hev.
    match goal with
    | Hs : sem_cast _ _ _ _ = Some _ |- _ =>
        destruct (bridge_sem_cast_sound bridge_cfg_wrap _ _ _ _ _ _ _ _ _ eq_refl E1 E2 Hs)
          as (c1 & c' & _ & Hc' & _)
    end.
    rewrite (int_class_sg _ _ _ E2). eexists. exact Hc'.
Qed.

(** ========================================================================= *)
(** Section 5: statements ([ClightBigstep.exec_stmt])                         *)
(** ========================================================================= *)

(** The temporary [id] holds an integer or a pointer. *)
Definition bridge_defined (sgn : ident -> bool) (id : ident) (le : temp_env) : Prop :=
  exists v c, le ! id = Some v /\ conc_of_val (sgn id) v = Some c.

(** Assignment to a temporary: [Sset id a] is [g_assign] on the destination
    [GDVar (Z.pos id)].  The assigned value must be an integer or a pointer
    ([bridge_defined] on the final state; see [bridge_sset_wrap_sound] for a
    syntactic criterion and [bridge_sset_kill_sound] for the other values). *)
Theorem bridge_sset_sound : forall cfg sgn fe ge e le m id a t le' m' out s lams,
  cfg_ptr_bits cfg = 64 -> wf_gstate s ->
  sg_of_type (typeof a) = sgn id ->
  bridge_gamma sgn s lams le ->
  bridge_no_alarm cfg ge e le m a ->
  exec_stmt fe ge e le m (Sset id a) t le' m' out ->
  bridge_defined sgn id le' ->
  out = Out_normal /\
  bridge_gamma sgn (g_assign cfg s (GDVar (Z.pos id)) (tr_expr sgn a)) lams le'.
Proof.
  intros cfg sgn fe ge e le m id a t le' m' out s lams Hptr Hwf Hsg (rho & Hm & Hg) Hna Hex
    (v0 & c & Hget & Hc).
  inversion Hex; subst. split; [reflexivity |].
  rewrite PTree.gss in Hget. inversion Hget; subst v0.
  exists (env_set rho (Z.pos id) c). split.
  - apply env_match_set; [exact Hm |]. intros c' Hc'. congruence.
  - assert (Hcfg : cfg_wf cfg) by (unfold cfg_wf; lia).
    apply (g_assign_var_sound cfg s (mk_gcs rho lams) (Z.pos id) (tr_expr sgn a) c
             Hcfg Hwf (tr_expr_wf sgn a) Hg).
    cbn [gc_env]. eapply bridge_eval_expr_gexp_sem; try eassumption.
    rewrite Hsg. exact Hc.
Qed.

(** The same for the wrapping configuration and an expression that is
    syntactically always defined: no premise is left on the execution. *)
Theorem bridge_sset_wrap_sound : forall sgn fe ge e le m id a t le' m' out s lams,
  wf_gstate s ->
  sg_of_type (typeof a) = sgn id -> expr_defined a = true ->
  bridge_gamma sgn s lams le ->
  exec_stmt fe ge e le m (Sset id a) t le' m' out ->
  out = Out_normal /\
  bridge_gamma sgn (g_assign bridge_cfg_wrap s (GDVar (Z.pos id)) (tr_expr sgn a)) lams le'.
Proof.
  intros sgn fe ge e le m id a t le' m' out s lams Hwf Hsg Hd Hg Hex.
  eapply (bridge_sset_sound bridge_cfg_wrap); try eassumption; try reflexivity.
  - apply bridge_no_alarm_wrap; reflexivity.
  - inversion Hex; subst.
    match goal with
    | He : eval_expr _ _ _ _ a ?v |- _ =>
        destruct (bridge_expr_defined_sound _ _ _ _ _ _ Hd He) as [c Hc];
        exists v, c; split; [apply PTree.gss | rewrite <- Hsg; exact Hc]
    end.
Qed.

(** Any assignment to a temporary is soundly abstracted by forgetting the
    destination ([G.kill_base]); this covers the values the translation does
    not ([Vundef], floats) and the expressions outside the fragment. *)
Theorem bridge_sset_kill_sound : forall sgn fe ge e le m id a t le' m' out s lams,
  wf_gstate s ->
  bridge_gamma sgn s lams le ->
  exec_stmt fe ge e le m (Sset id a) t le' m' out ->
  out = Out_normal /\ bridge_gamma sgn (g_kill_base (Z.pos id) s) lams le'.
Proof.
  intros sgn fe ge e le m id a t le' m' out s lams Hwf (rho & Hm & Hg) Hex.
  inversion Hex; subst. split; [reflexivity |].
  match goal with
  | He : eval_expr _ _ _ _ a ?v |- _ =>
      destruct (conc_of_val (sgn id) v) as [c |] eqn:Ec;
      [ exists (env_set rho (Z.pos id) c)
      | exists (env_set rho (Z.pos id) (base_null, 0)) ]
  end.
  - split.
    + apply env_match_set; [exact Hm |]. intros c' Hc'. congruence.
    + exact (g_kill_base_sound (Z.pos id) s (mk_gcs rho lams) c Hwf Hg).
  - split.
    + apply env_match_set; [exact Hm |]. intros c' Hc'. congruence.
    + exact (g_kill_base_sound (Z.pos id) s (mk_gcs rho lams) (base_null, 0) Hwf Hg).
Qed.

(** *** Abstract outcomes *)

(** One abstract state per way of leaving a statement.  Nothing is claimed
    for [Out_return]. *)
Definition out_gamma (sgn : ident -> bool) (snorm scont sbrk : gstate) (lams : list Z)
    (out : outcome) (le : temp_env) : Prop :=
  match out with
  | Out_normal => bridge_gamma sgn snorm lams le
  | Out_continue => bridge_gamma sgn scont lams le
  | Out_break => bridge_gamma sgn sbrk lams le
  | Out_return _ => True
  end.

(** [bridge_stmt_sound sgn fe ge e lams st pre snorm scont sbrk]: every
    terminating execution of [st] from a state of [pre] (with the ghost
    counters [lams]) ends in a state of [snorm], [scont] or [sbrk] according
    to its outcome, with the same counters. *)
Definition bridge_stmt_sound (sgn : ident -> bool)
    (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    (ge : genv) (e : env) (lams : list Z)
    (st : statement) (pre snorm scont sbrk : gstate) : Prop :=
  forall le m t le' m' out,
    bridge_gamma sgn pre lams le ->
    exec_stmt fe ge e le m st t le' m' out ->
    out_gamma sgn snorm scont sbrk lams out le'.

Theorem bridge_stmt_skip : forall sgn fe ge e lams pre scont sbrk,
  bridge_stmt_sound sgn fe ge e lams Sskip pre pre scont sbrk.
Proof.
  intros sgn fe ge e lams pre scont sbrk le m t le' m' out Hg Hex.
  inversion Hex; subst. exact Hg.
Qed.

Theorem bridge_stmt_break : forall sgn fe ge e lams pre snorm scont,
  bridge_stmt_sound sgn fe ge e lams Sbreak pre snorm scont pre.
Proof.
  intros sgn fe ge e lams pre snorm scont le m t le' m' out Hg Hex.
  inversion Hex; subst. exact Hg.
Qed.

Theorem bridge_stmt_continue : forall sgn fe ge e lams pre snorm sbrk,
  bridge_stmt_sound sgn fe ge e lams Scontinue pre snorm pre sbrk.
Proof.
  intros sgn fe ge e lams pre snorm sbrk le m t le' m' out Hg Hex.
  inversion Hex; subst. exact Hg.
Qed.

Theorem bridge_stmt_seq : forall sgn fe ge e lams s1 s2 pre mid post scont sbrk,
  bridge_stmt_sound sgn fe ge e lams s1 pre mid scont sbrk ->
  bridge_stmt_sound sgn fe ge e lams s2 mid post scont sbrk ->
  bridge_stmt_sound sgn fe ge e lams (Ssequence s1 s2) pre post scont sbrk.
Proof.
  intros sgn fe ge e lams s1 s2 pre mid post scont sbrk H1 H2 le m t le' m' out Hg Hex.
  inversion Hex; subst.
  - match goal with
    | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ Out_normal, Hb : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
        exact (H2 _ _ _ _ _ _ (H1 _ _ _ _ _ _ Hg Ha) Hb)
    end.
  - match goal with
    | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ out, Hn : out <> Out_normal |- _ =>
        pose proof (H1 _ _ _ _ _ _ Hg Ha) as G; destruct out; cbn [out_gamma] in *;
        [exact G | exact G | contradiction Hn; reflexivity | exact I]
    end.
Qed.

(** A conditional, from the soundness of an abstract guard. *)
Theorem bridge_stmt_ifthenelse : forall sgn fe ge e lams a s1 s2 pre ptrue pfalse snorm scont sbrk,
  (forall le m v b,
     bridge_gamma sgn pre lams le ->
     eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
     bridge_gamma sgn (if b then ptrue else pfalse) lams le) ->
  bridge_stmt_sound sgn fe ge e lams s1 ptrue snorm scont sbrk ->
  bridge_stmt_sound sgn fe ge e lams s2 pfalse snorm scont sbrk ->
  bridge_stmt_sound sgn fe ge e lams (Sifthenelse a s1 s2) pre snorm scont sbrk.
Proof.
  intros sgn fe ge e lams a s1 s2 pre ptrue pfalse snorm scont sbrk Hgd H1 H2
    le m t le' m' out Hg Hex.
  inversion Hex; subst.
  match goal with
  | He : eval_expr _ _ _ _ a ?v, Hb : bool_val ?v _ _ = Some ?b,
    Hs : exec_stmt _ _ _ _ _ (if ?b then s1 else s2) _ _ _ _ |- _ =>
      pose proof (Hgd _ _ _ _ Hg He Hb) as G; destruct b;
      [exact (H1 _ _ _ _ _ _ G Hs) | exact (H2 _ _ _ _ _ _ G Hs)]
  end.
Qed.

Theorem bridge_stmt_sset : forall sgn fe ge e lams id a pre scont sbrk,
  wf_gstate pre -> sg_of_type (typeof a) = sgn id -> expr_defined a = true ->
  bridge_stmt_sound sgn fe ge e lams (Sset id a) pre
    (g_assign bridge_cfg_wrap pre (GDVar (Z.pos id)) (tr_expr sgn a)) scont sbrk.
Proof.
  intros sgn fe ge e lams id a pre scont sbrk Hwf Hsg Hd le m t le' m' out Hg Hex.
  destruct (bridge_sset_wrap_sound sgn fe ge e le m id a t le' m' out pre lams Hwf Hsg Hd Hg Hex)
    as [-> G].
  exact G.
Qed.

Theorem bridge_stmt_sset_kill : forall sgn fe ge e lams id a pre scont sbrk,
  wf_gstate pre ->
  bridge_stmt_sound sgn fe ge e lams (Sset id a) pre (g_kill_base (Z.pos id) pre) scont sbrk.
Proof.
  intros sgn fe ge e lams id a pre scont sbrk Hwf le m t le' m' out Hg Hex.
  destruct (bridge_sset_kill_sound sgn fe ge e le m id a t le' m' out pre lams Hwf Hg Hex)
    as [-> G].
  exact G.
Qed.

(** *** The guard [i < n] on two signed temporaries *)

(** What the value domain gives the gauges for the true branch of [i < n]:
    [i] is below the upper bound of [n] minus one.  [g_assume] then bounds
    the loop counter ([G.backward_loop]). *)
Definition guard_lt_true (s : gstate) (i n : ident) : gstate :=
  match g_eval_var s (Z.pos n) with
  | Some vn =>
      if Z.eqb (gv_base vn) base_null then
        match IvalSpec.max (gv_itv vn) with
        | Some hi =>
            match g_assume s (Z.pos i)
                    (gv_of_itv (IvalSpec.inject_range None (Some (hi - 1)))) with
            | Some s' => s'
            | None => s
            end
        | None => s
        end
      else s
  | None => s
  end.

Theorem bridge_guard_lt_sound : forall sgn ge e lams i n t w s le m v b,
  arith_class t = Some (w, true) -> sgn i = true -> sgn n = true ->
  wf_gstate s -> NoDup (map fst (gs_loops s)) ->
  bridge_gamma sgn s lams le ->
  eval_expr ge e le m (Ebinop Olt (Etempvar i t) (Etempvar n t) (Tint I32 Signed noattr)) v ->
  bool_val v (Tint I32 Signed noattr) m = Some b ->
  bridge_gamma sgn (if b then guard_lt_true s i n else s) lams le.
Proof.
  intros sgn ge e lams i n t w s le m v b Ht Hi Hn Hwf Hnd Hg Hev Hb.
  destruct b; [| exact Hg].
  br_inv_eval Hev. cbn [typeof] in *.
  match goal with
  | He1 : eval_expr _ _ _ _ (Etempvar i t) ?v1, He2 : eval_expr _ _ _ _ (Etempvar n t) ?v2,
    Hs : sem_binary_operation _ Olt ?v1 _ ?v2 _ _ = Some _ |- _ =>
      br_inv_eval He1; br_inv_eval He2;
      destruct (bridge_sem_lt_sound _ _ _ _ _ _ _ _ Ht Hs Hb) as (z1 & z2 & Hc1 & Hc2 & Hlt)
  end.
  assert (Hz : z1 < z2) by (apply Hlt; reflexivity).
  unfold guard_lt_true.
  destruct (g_eval_var s (Z.pos n)) as [vn |] eqn:Evn; [| exact Hg].
  destruct (Z.eqb (gv_base vn) base_null) eqn:Eb; [| exact Hg].
  destruct (IvalSpec.max (gv_itv vn)) as [hi |] eqn:Emax; [| exact Hg].
  assert (Hvn : gamma_gv vn (base_null, z2)).
  { eapply bridge_eval_var_sound; try eassumption. rewrite Hn. exact Hc2. }
  destruct Hvn as [_ Hgam]. cbn [snd] in Hgam. destruct Hgam as (_ & Hmax & _).
  rewrite Emax in Hmax. cbn [IvalSpec.bound_ge] in Hmax.
  match goal with
  | Hle : le ! i = Some ?v1 |- _ =>
      destruct (bridge_assume_sound sgn s lams le i v1 (base_null, z1)
                  (gv_of_itv (IvalSpec.inject_range None (Some (hi - 1)))) Hwf)
        as (s' & Ha & _ & Hg'); auto
  end.
  - unfold wf_gv, gv_of_itv. cbn [gv_itv]. apply IvalSpec.inject_range_wf. exact I.
  - rewrite Hi. exact Hc1.
  - split; [reflexivity |]. cbn [snd gv_of_itv gv_itv].
    apply IvalSpec.inject_range_sound. split; cbn [IvalSpec.bound_le IvalSpec.bound_ge];
      [exact I | lia].
  - rewrite Ha. exact Hg'.
Qed.

(** *** Loops *)

(** The loop-iteration theorem.  [inv] is an abstract loop invariant with the
    loop on top of its stack; [post1] abstracts the state after the body
    [s1] (normal end or [continue]), [post2] the state after the continue
    statement [s2], and [sbrk] every state a [break] leaves from.  The
    post-fixpoint condition is [g_inc post2 = Some sinc] with
    [g_is_included sinc inv = true].  Then every terminating execution of
    [Sloop s1 s2] from a state of [inv] with the counter [lam] ends, when it
    ends normally, in a state of [sbrk] whose counter is [lam] plus the
    number [n] of completed iterations.  The loop never ends with
    [Out_break] or [Out_continue].  The proof is an induction on the
    derivation ([exec_Sloop_stop1], [exec_Sloop_stop2], [exec_Sloop_loop]). *)
Theorem bridge_sloop_exit : forall sgn fe ge e lams s1 s2 inv post1 post2 sinc sbrk,
  wf_gstate inv -> wf_gstate post2 ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s1 inv post1 post1 sbrk) ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s2 post1 post2 post2 sbrk) ->
  g_inc post2 = Some sinc -> g_is_included sinc inv = true ->
  forall le m t le' m' out,
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    forall lam,
      bridge_gamma sgn inv (lam :: lams) le ->
      match out with
      | Out_normal =>
          exists n : nat, bridge_gamma sgn sbrk ((lam + Z.of_nat n) :: lams) le'
      | Out_return _ => True
      | _ => False
      end.
Proof.
  intros sgn fe ge e lams s1 s2 inv post1 post2 sinc sbrk Winv Wp2 Hb1 Hb2 Hinc Hincl
    le m t le' m' out Hex.
  remember (Sloop s1 s2) as st eqn:Est.
  induction Hex; try discriminate Est; inversion Est; subst; intros lam Hg.
  - (* exec_Sloop_stop1 *)
    match goal with
    | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ ?o, Hb : out_break_or_return ?o _ |- _ =>
        pose proof (Hb1 lam _ _ _ _ _ _ Hg Ha) as G; inversion Hb; subst; cbn [out_gamma] in G
    end.
    + exists 0%nat. rewrite Z.add_0_r. exact G.
    + exact I.
  - (* exec_Sloop_stop2 *)
    match goal with
    | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ ?o1, Hn : out_normal_or_continue ?o1,
      Hc : exec_stmt _ _ _ _ _ s2 _ _ _ ?o2, Hb : out_break_or_return ?o2 _ |- _ =>
        pose proof (Hb1 lam _ _ _ _ _ _ Hg Ha) as G1;
        assert (G1' : bridge_gamma sgn post1 (lam :: lams) le1)
          by (inversion Hn; subst; exact G1);
        pose proof (Hb2 lam _ _ _ _ _ _ G1' Hc) as G2;
        inversion Hb; subst; cbn [out_gamma] in G2
    end.
    + exists 0%nat. rewrite Z.add_0_r. exact G2.
    + exact I.
  - (* exec_Sloop_loop *)
    match goal with
    | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ ?o1, Hn : out_normal_or_continue ?o1,
      Hc : exec_stmt _ _ _ _ _ s2 _ _ _ Out_normal |- _ =>
        pose proof (Hb1 lam _ _ _ _ _ _ Hg Ha) as G1;
        assert (G1' : bridge_gamma sgn post1 (lam :: lams) le1)
          by (inversion Hn; subst; exact G1);
        pose proof (Hb2 lam _ _ _ _ _ _ G1' Hc) as G2; cbn [out_gamma] in G2
    end.
    pose proof (bridge_inc_sound sgn post2 sinc lam lams _ Wp2 Hinc G2) as G3.
    pose proof (bridge_is_included_sound sgn sinc inv _ _ (g_inc_wf _ _ Wp2 Hinc) Winv Hincl G3)
      as G4.
    pose proof (IHHex3 Hb1 Hb2 eq_refl (lam + 1) G4) as R.
    destruct out; try exact R.
    destruct R as [n Hn']. exists (S n). rewrite Nat2Z.inj_succ.
    replace (lam + Z.succ (Z.of_nat n)) with (lam + 1 + Z.of_nat n) by lia. exact Hn'.
Qed.

(** The headline: a sound abstract invariant gives a sound abstract state
    after the loop.  The exit state is in [g_leave_loop l sbrk], and a ghost
    counter [n >= 0] (the number of completed iterations) witnesses that the
    state at the [break] is in [sbrk]. *)
Theorem bridge_sloop_sound : forall sgn fe ge e lams l s1 s2 inv post1 post2 sinc sbrk sout,
  wf_gstate inv -> wf_gstate post2 -> wf_gstate sbrk ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s1 inv post1 post1 sbrk) ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s2 post1 post2 post2 sbrk) ->
  g_inc post2 = Some sinc -> g_is_included sinc inv = true ->
  g_leave_loop l sbrk = Some sout ->
  forall le m t le' m',
    bridge_gamma sgn inv (0 :: lams) le ->
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' Out_normal ->
    bridge_gamma sgn sout lams le' /\
    exists n : nat, bridge_gamma sgn sbrk (Z.of_nat n :: lams) le'.
Proof.
  intros sgn fe ge e lams l s1 s2 inv post1 post2 sinc sbrk sout Winv Wp2 Wb Hb1 Hb2 Hinc Hincl
    Hleave le m t le' m' Hg Hex.
  destruct (bridge_sloop_exit sgn fe ge e lams s1 s2 inv post1 post2 sinc sbrk Winv Wp2 Hb1 Hb2
              Hinc Hincl le m t le' m' Out_normal Hex 0 Hg) as [n Hn].
  cbn [Z.add] in Hn. split.
  - exact (bridge_leave_loop_sound sgn l sbrk sout _ lams le' Wb Hleave Hn).
  - exists n. exact Hn.
Qed.

(** The shape of the statement of the plan: [Sloop body Sskip] and a body
    transfer function [F]. *)
Theorem bridge_sloop_skip_sound : forall sgn fe ge e lams l body (F : gstate -> gstate)
    inv sinc sbrk sout,
  wf_gstate inv -> wf_gstate (F inv) -> wf_gstate sbrk ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) body inv (F inv) (F inv) sbrk) ->
  g_inc (F inv) = Some sinc -> g_is_included sinc inv = true ->
  g_leave_loop l sbrk = Some sout ->
  forall le m t le' m',
    bridge_gamma sgn inv (0 :: lams) le ->
    exec_stmt fe ge e le m (Sloop body Sskip) t le' m' Out_normal ->
    bridge_gamma sgn sout lams le' /\
    exists n : nat, bridge_gamma sgn sbrk (Z.of_nat n :: lams) le'.
Proof.
  intros sgn fe ge e lams l body F inv sinc sbrk sout Winv Wf Wb Hb Hinc Hincl Hleave.
  apply (bridge_sloop_sound sgn fe ge e lams l body Sskip inv (F inv) (F inv) sinc sbrk sout);
    try assumption.
  intros lam. apply bridge_stmt_skip.
Qed.

(** Entry of the loop.  [g_enter_loop] pushes [PreciseIteration 0], which
    [g_is_included] never finds below a [MultipleIterations] invariant, so
    the entry condition goes through a join, as in the analyzer: the entry
    state is included in any state that contains its join with something. *)
Theorem bridge_loop_entry_sound : forall sgn lams l pre sx j inv le,
  wf_gstate pre -> wf_gstate sx -> wf_gstate inv ->
  g_join (g_enter_loop l pre) sx = Some j -> g_is_included j inv = true ->
  bridge_gamma sgn pre lams le ->
  bridge_gamma sgn inv (0 :: lams) le.
Proof.
  intros sgn lams l pre sx j inv le Wp Wx Wi Hj Hincl Hg.
  pose proof (g_enter_loop_wf l pre Wp) as We.
  apply (bridge_is_included_sound sgn j inv _ _ (g_join_wf _ _ _ We Wx Hj) Wi Hincl).
  apply (bridge_join_sound_l sgn _ sx j _ _ We Wx Hj).
  apply bridge_enter_loop_sound. exact Hg.
Qed.

(** A loop as a statement: from the state before the loop to the state
    after it.  A loop never ends with [Out_break] or [Out_continue], so the
    two corresponding abstract states are arbitrary. *)
Theorem bridge_stmt_sloop : forall sgn fe ge e lams l s1 s2 pre sx j inv post1 post2 sinc sbrk
    sout scont' sbrk',
  wf_gstate pre -> wf_gstate sx -> wf_gstate inv -> wf_gstate post2 -> wf_gstate sbrk ->
  g_join (g_enter_loop l pre) sx = Some j -> g_is_included j inv = true ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s1 inv post1 post1 sbrk) ->
  (forall lam, bridge_stmt_sound sgn fe ge e (lam :: lams) s2 post1 post2 post2 sbrk) ->
  g_inc post2 = Some sinc -> g_is_included sinc inv = true ->
  g_leave_loop l sbrk = Some sout ->
  bridge_stmt_sound sgn fe ge e lams (Sloop s1 s2) pre sout scont' sbrk'.
Proof.
  intros sgn fe ge e lams l s1 s2 pre sx j inv post1 post2 sinc sbrk sout scont' sbrk'
    Wp Wx Wi Wp2 Wb Hj Hji Hb1 Hb2 Hinc Hincl Hleave le m t le' m' out Hg Hex.
  pose proof (bridge_loop_entry_sound sgn lams l pre sx j inv le Wp Wx Wi Hj Hji Hg) as Hinv.
  pose proof (bridge_sloop_exit sgn fe ge e lams s1 s2 inv post1 post2 sinc sbrk Wi Wp2 Hb1 Hb2
                Hinc Hincl le m t le' m' out Hex 0 Hinv) as R.
  destruct out; cbn [out_gamma]; try contradiction; [| exact I].
  destruct R as [n Hn].
  exact (bridge_leave_loop_sound sgn l sbrk sout _ lams le' Wb Hleave Hn).
Qed.

(** ========================================================================= *)
(** Section 6: a boolean checker of well-formedness                           *)
(** ========================================================================= *)

(** The theorems above take [wf_gstate] premises.  On the concrete states of
    an analysis they are discharged by computation. *)
Definition wf_itv_b (t : IvalSpec.itv) : bool :=
  Z.ltb 0 (IvalSpec.modu t) && Z.leb 0 (IvalSpec.rem t) &&
  Z.ltb (IvalSpec.rem t) (IvalSpec.modu t) &&
  match IvalSpec.min t with
  | Some a => Z.eqb (Z.modulo a (IvalSpec.modu t)) (IvalSpec.rem t)
  | None => true
  end &&
  match IvalSpec.max t with
  | Some b => Z.eqb (Z.modulo b (IvalSpec.modu t)) (IvalSpec.rem t)
  | None => true
  end &&
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b => Z.leb a b
  | _, _ => true
  end.

Definition wf_gb_b (b : gbounds) : bool :=
  match gb_lo b, gb_hi b with
  | Some l, Some h => Z.leb l h
  | _, _ => true
  end.

Definition wf_nb_b (b : gbounds) : bool :=
  wf_gb_b b &&
  match gb_lo b with
  | Some l => Z.leb 0 l
  | None => false
  end.

Fixpoint wf_ne_b {V : Type} (t : ptree V) : bool :=
  match t with
  | Empty => false
  | Leaf _ _ => true
  | Branch p b l r =>
      Z.leb 0 b &&
      Z.leb 0 p &&
      Z.eqb (mask_prefix p b) p &&
      wf_ne_b l &&
      wf_ne_b r &&
      Z.ltb (ne_bit l) b &&
      Z.ltb (ne_bit r) b &&
      match_prefix (ne_prefix l) p b &&
      match_prefix (ne_prefix r) p b &&
      negb (Z.testbit (ne_prefix l) b) &&
      Z.testbit (ne_prefix r) b
  end.

Definition wf_ptree_b {V : Type} (t : ptree V) : bool :=
  match t with
  | Empty => true
  | _ => wf_ne_b t
  end.

Lemma wf_ne_b_sound : forall {V : Type} (t : ptree V),
  wf_ne_b t = true -> wf_ne t.
Proof.
  intros V t. induction t as [| k v | p b l IHl r IHr]; intro H; simpl in H.
  - discriminate H.
  - constructor.
  - repeat (apply andb_true_iff in H; destruct H as [H ?]).
    constructor; try assumption.
    + apply Z.leb_le; assumption.
    + apply Z.leb_le; assumption.
    + apply Z.eqb_eq; assumption.
    + apply IHl; assumption.
    + apply IHr; assumption.
    + apply Z.ltb_lt; assumption.
    + apply Z.ltb_lt; assumption.
    + apply negb_true_iff; assumption.
Qed.

Lemma wf_ptree_b_sound : forall {V : Type} (t : ptree V),
  wf_ptree_b t = true -> wf_ptree t.
Proof.
  intros V [| k v | p b l r] H; [constructor | apply wf_some; apply wf_ne_b_sound; exact H | apply wf_some; apply wf_ne_b_sound; exact H].
Qed.

Definition wf_ii_b (ii : iter_info) : bool :=
  match ii with
  | PreciseIteration n => Z.leb 0 n
  | MultipleIterations nb coeffs =>
      wf_nb_b nb && wf_ptree_b coeffs && pt_forall wf_gb_b coeffs
  end.

Definition wf_gstate_b (s : gstate) : bool :=
  wf_ptree_b (gs_mv s) &&
  pt_forall (fun v => wf_itv_b (gv_itv v)) (gs_mv s) &&
  forallb (fun sl => wf_ii_b (snd sl)) (gs_loops s).

Lemma wf_itv_b_sound : forall t, wf_itv_b t = true -> IvalSpec.wf t.
Proof.
  intros [mn mx r md] H. unfold wf_itv_b in H.
  cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu] in H.
  repeat (apply andb_true_iff in H; destruct H as [H ?]).
  unfold IvalSpec.wf. cbn [IvalSpec.min IvalSpec.max IvalSpec.rem IvalSpec.modu].
  apply Z.ltb_lt in H.
  repeat match goal with
         | Hx : Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
         | Hx : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
         end.
  destruct mn as [a |], mx as [b |];
    repeat match goal with
           | Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx
           | Hx : Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
           end;
    repeat split; try assumption; try lia.
Qed.

Lemma wf_gb_b_sound : forall b, wf_gb_b b = true -> wf_gb b.
Proof.
  intros [[l |] [h |]] H; unfold wf_gb_b in H; unfold wf_gb; cbn [gb_lo gb_hi] in *;
    try exact I.
  apply Z.leb_le. exact H.
Qed.

Lemma wf_nb_b_sound : forall b, wf_nb_b b = true -> wf_nb b.
Proof.
  intros b H. unfold wf_nb_b in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [apply wf_gb_b_sound; exact H1 |].
  destruct (gb_lo b); [apply Z.leb_le; exact H2 | discriminate H2].
Qed.

Lemma am_wf_pt_forall : forall (A : Type) (P : A -> Prop) (f : A -> bool) (m : amap A),
  (forall a, f a = true -> P a) ->
  wf_ptree_b m = true ->
  pt_forall f m = true -> am_wf P m.
Proof.
  intros A P f m Hf Hpt Hfa.
  pose proof (wf_ptree_b_sound m Hpt) as Hwf.
  split; [exact Hwf |].
  intros b v Hfind. apply Hf.
  exact (proj1 (pt_forall_iff f m Hwf) Hfa b v Hfind).
Qed.

Lemma wf_ii_b_sound : forall ii, wf_ii_b ii = true -> wf_iter_info ii.
Proof.
  intros [n | nb coeffs] H; cbn [wf_ii_b wf_iter_info] in *.
  - apply Z.leb_le. exact H.
  - apply andb_true_iff in H. destruct H as [H12 H3].
    apply andb_true_iff in H12. destruct H12 as [H1 H2].
    split; [apply wf_nb_b_sound; exact H1 |].
    exact (am_wf_pt_forall gbounds wf_gb wf_gb_b coeffs wf_gb_b_sound H2 H3).
Qed.

Theorem bridge_wf_gstate_b_sound : forall s, wf_gstate_b s = true -> wf_gstate s.
Proof.
  intros s H. unfold wf_gstate_b in H.
  apply andb_true_iff in H. destruct H as [H12 H3].
  apply andb_true_iff in H12. destruct H12 as [H1 H2].
  split.
  - apply (am_wf_pt_forall gval wf_gv (fun v => wf_itv_b (gv_itv v)) (gs_mv s));
      [intros v Hv; apply wf_itv_b_sound; exact Hv | exact H1 | exact H2].
  - apply Forall_forall. intros sl Hin. apply wf_ii_b_sound.
    rewrite forallb_forall in H3. exact (H3 sl Hin).
Qed.

(** ========================================================================= *)
(** Section 7: concrete Clight programs, end to end                           *)
(** ========================================================================= *)

(** A normal end of a sequence is a normal end of both parts. *)
Lemma exec_seq_normal_inv : forall fe ge e le m s1 s2 t le' m',
  exec_stmt fe ge e le m (Ssequence s1 s2) t le' m' Out_normal ->
  exists t1 le1 m1 t2,
    exec_stmt fe ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt fe ge e le1 m1 s2 t2 le' m' Out_normal.
Proof.
  intros fe ge e le m s1 s2 t le' m' Hex. inversion Hex; subst.
  - do 4 eexists. split; eassumption.
  - match goal with
    | Hn : ?x <> ?x |- _ => contradiction Hn; reflexivity
    end.
Qed.

(** The abstract effect of the body
    [if (i < n) {} else break; x = ax; i = ai;]. *)
Definition counted_body_post (sgn : ident -> bool) (s : gstate) (i n x : ident)
    (ax ai : expr) : gstate :=
  g_assign bridge_cfg_wrap
    (g_assign bridge_cfg_wrap (guard_lt_true s i n) (GDVar (Z.pos x)) (tr_expr sgn ax))
    (GDVar (Z.pos i)) (tr_expr sgn ai).

(** Soundness of that body as a statement: the [break] leaves from the
    invariant itself, the normal end is [counted_body_post]. *)
Theorem bridge_counted_body_sound : forall sgn fe ge e lams i n x t w ax ai inv,
  arith_class t = Some (w, true) -> sgn i = true -> sgn n = true ->
  sg_of_type (typeof ax) = sgn x -> expr_defined ax = true ->
  sg_of_type (typeof ai) = sgn i -> expr_defined ai = true ->
  wf_gstate inv -> NoDup (map fst (gs_loops inv)) ->
  wf_gstate (guard_lt_true inv i n) ->
  wf_gstate (g_assign bridge_cfg_wrap (guard_lt_true inv i n) (GDVar (Z.pos x))
               (tr_expr sgn ax)) ->
  bridge_stmt_sound sgn fe ge e lams
    (Ssequence
       (Sifthenelse (Ebinop Olt (Etempvar i t) (Etempvar n t) (Tint I32 Signed noattr))
          Sskip Sbreak)
       (Ssequence (Sset x ax) (Sset i ai)))
    inv
    (counted_body_post sgn inv i n x ax ai)
    (counted_body_post sgn inv i n x ax ai)
    inv.
Proof.
  intros sgn fe ge e lams i n x t w ax ai inv Ht Hi Hn Hsx Hdx Hsi Hdi Hwf Hnd Hwg Hw1.
  apply (bridge_stmt_seq sgn fe ge e lams _ _ inv (guard_lt_true inv i n)).
  - apply (bridge_stmt_ifthenelse sgn fe ge e lams _ Sskip Sbreak inv
             (guard_lt_true inv i n) inv).
    + intros le m v b Hg Hev Hb. cbn [typeof] in Hb.
      exact (bridge_guard_lt_sound sgn ge e lams i n t w inv le m v b Ht Hi Hn Hwf Hnd Hg
               Hev Hb).
    + apply bridge_stmt_skip.
    + apply bridge_stmt_break.
  - apply (bridge_stmt_seq sgn fe ge e lams _ _ (guard_lt_true inv i n)
             (g_assign bridge_cfg_wrap (guard_lt_true inv i n) (GDVar (Z.pos x))
                (tr_expr sgn ax))).
    + apply bridge_stmt_sset; assumption.
    + unfold counted_body_post. apply bridge_stmt_sset; assumption.
Qed.

(** Reading the affine invariant back.  In a state with one loop, a
    temporary whose constant part is the integer [c0] and whose coefficient
    is exactly [k] has the value [c0 + k * lam], where [lam] is the ghost
    counter, and [lam] is in the bounds of the loop. *)
Theorem bridge_affine_readout : forall sgn s lam le id vv c l nb coeffs c0 k,
  bridge_gamma sgn s [lam] le ->
  le ! id = Some vv -> conc_of_val (sgn id) vv = Some c ->
  gs_loops s = [(l, MultipleIterations nb coeffs)] ->
  am_find (Z.pos id) (gs_mv s) = Some (gv_of_int c0) ->
  am_find (Z.pos id) coeffs = Some (gb_singleton k) ->
  0 <= lam /\ gamma_gb nb lam /\ c = (base_null, c0 + k * lam).
Proof.
  intros sgn s lam le id vv c l nb coeffs c0 k (rho & Hm & Hl & Hmv) Hle Hc Hloops Hfind Hk.
  cbn [gc_lams gc_env] in Hl, Hmv.
  specialize (Hmv _ _ Hfind). rewrite (Hm id vv c Hle Hc) in Hmv.
  rewrite Hloops in Hl, Hmv.
  inversion Hl as [| sl lam' q q' Hlam Hq]; subst.
  destruct Hlam as [H0 Hnb]. cbn [snd nb_of] in Hnb.
  destruct Hmv as (z0 & ds & [Hb Hct] & Hd & Hsum).
  cbn [coeffs_of map coeff_of snd g_coeffs g_ct] in Hd, Hb, Hct.
  rewrite Hk in Hd.
  destruct ds as [| d [| d' q]]; cbn [disp_ok hd tl] in Hd.
  - contradiction.
  - destruct Hd as [(_ & Hlo & Hhi) _].
    unfold gb_singleton in Hlo, Hhi. cbn [gb_lo gb_hi] in Hlo, Hhi.
    unfold gv_of_int, IvalSpec.inject_singleton, IvalSpec.gamma in Hct.
    cbn [fst snd gv_base gv_itv IvalSpec.min IvalSpec.max] in Hb, Hct.
    destruct Hct as (Hmin & Hmax & _).
    unfold IvalSpec.bound_le in Hmin. unfold IvalSpec.bound_ge in Hmax.
    cbn [sum_list fold_right] in Hsum.
    split; [exact H0 | split; [exact Hnb |]].
    destruct c as [cb cz]. cbn [fst snd] in Hb, Hsum. unfold gv_of_int in Hb.
    cbn [gv_base] in Hb. f_equal; [exact Hb | lia].
  - destruct Hd as [_ Hd]. contradiction.
Qed.

Definition ex_og (o : option gstate) : gstate :=
  match o with
  | Some s => s
  | None => g_empty
  end.

Definition ex_coeffs (s : gstate) : amap gbounds :=
  match gs_loops s with
  | (_, MultipleIterations _ c) :: _ => c
  | _ => am_empty
  end.

(** Every temporary of the examples is signed. *)
Definition ex_sgn : ident -> bool := fun _ => true.
Definition ex_i : ident := 1%positive.
Definition ex_n : ident := 2%positive.
Definition ex_x : ident := 3%positive.

(** *** Example (a): a 32-bit counted loop, [x = 7 + 3 * i]

<<
    i = 0; x = 7;
    loop { if (i < n) {} else break; x = x + 3; i = i + 1; }
>>
    with [int i, n, x] and [0 <= n <= 100] on entry.  The gauges domain finds
    [x = 7 + 3 * lam] and [i = lam] with [lam] in [0..100], which gives
    [x] in [7..307] after the loop. *)
Definition exa_t : type := Tint I32 Signed noattr.
Definition exa_loop : loop_id := 7.
Definition exa_incx : expr :=
  Ebinop Oadd (Etempvar ex_x exa_t) (Econst_int (Int.repr 3) exa_t) exa_t.
Definition exa_inci : expr :=
  Ebinop Oadd (Etempvar ex_i exa_t) (Econst_int (Int.repr 1) exa_t) exa_t.
Definition exa_body : statement :=
  Ssequence
    (Sifthenelse (Ebinop Olt (Etempvar ex_i exa_t) (Etempvar ex_n exa_t)
                    (Tint I32 Signed noattr))
       Sskip Sbreak)
    (Ssequence (Sset ex_x exa_incx) (Sset ex_i exa_inci)).
Definition exa_prog : statement :=
  Ssequence (Sset ex_i (Econst_int (Int.repr 0) exa_t))
    (Ssequence (Sset ex_x (Econst_int (Int.repr 7) exa_t))
       (Sloop exa_body Sskip)).

(** The abstract run.  [exa_pre2] is the state before the loop; the chain
    below is the iteration of the analyzer (two joins, a widening, then one
    decreasing step), computed by [vm_compute]. *)
Definition exa_F (s : gstate) : gstate :=
  counted_body_post ex_sgn s ex_i ex_n ex_x exa_incx exa_inci.
Definition exa_pre0 : gstate :=
  g_bind_arg (Z.pos ex_n)
    (Some (gv_of_itv (IvalSpec.inject_range (Some 0) (Some 100)))) g_empty.
Definition exa_pre1 : gstate :=
  g_assign bridge_cfg_wrap exa_pre0 (GDVar (Z.pos ex_i))
    (tr_expr ex_sgn (Econst_int (Int.repr 0) exa_t)).
Definition exa_pre2 : gstate :=
  g_assign bridge_cfg_wrap exa_pre1 (GDVar (Z.pos ex_x))
    (tr_expr ex_sgn (Econst_int (Int.repr 7) exa_t)).
Definition exa_e0 : gstate := Eval vm_compute in g_enter_loop exa_loop exa_pre2.
Definition exa_j1 : gstate :=
  Eval vm_compute in ex_og (g_join exa_e0 (ex_og (g_inc (exa_F exa_e0)))).
Definition exa_w : gstate :=
  Eval vm_compute in ex_og (g_widen exa_loop exa_j1 (ex_og (g_inc (exa_F exa_j1)))).
Definition exa_sx : gstate := Eval vm_compute in ex_og (g_inc (exa_F exa_w)).
Definition exa_inv : gstate := Eval vm_compute in ex_og (g_join exa_e0 exa_sx).
Definition exa_sinc : gstate := Eval vm_compute in ex_og (g_inc (exa_F exa_inv)).
Definition exa_out : gstate := Eval vm_compute in ex_og (g_leave_loop exa_loop exa_inv).
Definition exa_coeffs : amap gbounds := Eval vm_compute in ex_coeffs exa_inv.

Ltac ex_wf := apply bridge_wf_gstate_b_sound; vm_compute; reflexivity.

Lemma exa_body_sound : forall fe ge e lam,
  bridge_stmt_sound ex_sgn fe ge e [lam] exa_body exa_inv (exa_F exa_inv) (exa_F exa_inv)
    exa_inv.
Proof.
  intros fe ge e lam.
  assert (Hw : wf_gstate exa_inv) by ex_wf.
  assert (Hnd : NoDup (map fst (gs_loops exa_inv))).
  { change (NoDup [exa_loop]). constructor; [intros [] | constructor]. }
  assert (Hwg : wf_gstate (guard_lt_true exa_inv ex_i ex_n)) by ex_wf.
  assert (Hw1 : wf_gstate (g_assign bridge_cfg_wrap (guard_lt_true exa_inv ex_i ex_n)
                             (GDVar (Z.pos ex_x)) (tr_expr ex_sgn exa_incx))) by ex_wf.
  exact (bridge_counted_body_sound ex_sgn fe ge e [lam] ex_i ex_n ex_x exa_t _
           exa_incx exa_inci exa_inv eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           Hw Hnd Hwg Hw1).
Qed.

(** The interval of [x] after the loop, as the domain computes it. *)
Theorem bridge_example_a_exit_interval :
  g_eval_var exa_out (Z.pos ex_x) =
  Some (gv_of_itv (IvalSpec.inject_range (Some 7) (Some 307))).
Proof. vm_compute. reflexivity. Qed.

(** End to end.  Every terminating execution of the program from a state
    where [n] is a 32-bit integer in [0..100] ends in a state of the abstract
    exit state; and when [x] holds an integer there, it is [7 + 3 * lam] for
    a number of iterations [lam] in [0..100] (the relational invariant of the
    domain, read back at the ghost counter), hence in [7..307] (the interval
    the domain gives after the loop).  No overflow hypothesis is needed. *)
Theorem bridge_example_a_sound : forall fe ge e le m t le' m' nv,
  le ! ex_n = Some (Vint nv) -> 0 <= Int.signed nv <= 100 ->
  exec_stmt fe ge e le m exa_prog t le' m' Out_normal ->
  bridge_gamma ex_sgn exa_out [] le' /\
  forall xv, le' ! ex_x = Some (Vint xv) ->
    (exists lam, 0 <= lam <= 100 /\ Int.signed xv = 7 + 3 * lam) /\
    7 <= Int.signed xv <= 307.
Proof.
  intros fe ge e le m t le' m' nv Hn Hrange Hex.
  assert (W0 : wf_gstate exa_pre0) by ex_wf.
  assert (W1 : wf_gstate exa_pre1) by ex_wf.
  assert (W2 : wf_gstate exa_pre2) by ex_wf.
  assert (Wsx : wf_gstate exa_sx) by ex_wf.
  assert (Winv : wf_gstate exa_inv) by ex_wf.
  assert (WF : wf_gstate (exa_F exa_inv)) by ex_wf.
  assert (Wout : wf_gstate exa_out) by ex_wf.
  assert (G0 : bridge_gamma ex_sgn exa_pre0 [] le).
  { apply (bridge_bind_arg_sound ex_sgn g_empty [] le ex_n (Vint nv)
             (base_null, Int.signed nv)).
    - exact g_empty_wf.
    - unfold wf_gv, gv_of_itv. cbn [gv_itv]. apply IvalSpec.inject_range_wf. lia.
    - apply bridge_gamma_empty.
    - exact Hn.
    - reflexivity.
    - split; [reflexivity |]. cbn [snd gv_of_itv gv_itv].
      apply IvalSpec.inject_range_sound.
      unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia. }
  unfold exa_prog in Hex.
  apply exec_seq_normal_inv in Hex. destruct Hex as (t1 & le1 & m1 & t2 & H1 & H2).
  apply exec_seq_normal_inv in H2. destruct H2 as (t3 & le2 & m2 & t4 & H2 & H3).
  destruct (bridge_sset_wrap_sound ex_sgn fe ge e le m ex_i
              (Econst_int (Int.repr 0) exa_t) t1 le1 m1 Out_normal exa_pre0 []
              W0 eq_refl eq_refl G0 H1) as [_ G1].
  destruct (bridge_sset_wrap_sound ex_sgn fe ge e le1 m1 ex_x
              (Econst_int (Int.repr 7) exa_t) t3 le2 m2 Out_normal exa_pre1 []
              W1 eq_refl eq_refl G1 H2) as [_ G2].
  assert (Ejoin : g_join (g_enter_loop exa_loop exa_pre2) exa_sx = Some exa_inv)
    by (vm_compute; reflexivity).
  assert (Eincl0 : g_is_included exa_inv exa_inv = true) by (vm_compute; reflexivity).
  pose proof (bridge_loop_entry_sound ex_sgn [] exa_loop exa_pre2 exa_sx exa_inv exa_inv le2
                W2 Wsx Winv Ejoin Eincl0 G2) as Ginv.
  assert (Einc : g_inc (exa_F exa_inv) = Some exa_sinc) by (vm_compute; reflexivity).
  assert (Eincl : g_is_included exa_sinc exa_inv = true) by (vm_compute; reflexivity).
  assert (Eleave : g_leave_loop exa_loop exa_inv = Some exa_out) by (vm_compute; reflexivity).
  destruct (bridge_sloop_skip_sound ex_sgn fe ge e [] exa_loop exa_body exa_F exa_inv exa_sinc
              exa_inv exa_out Winv WF Winv (exa_body_sound fe ge e) Einc Eincl Eleave
              le2 m2 t4 le' m' Ginv H3) as [Gout [k Gk]].
  split; [exact Gout |]. intros xv Hx.
  destruct (bridge_affine_readout ex_sgn exa_inv (Z.of_nat k) le' ex_x (Vint xv)
              (base_null, Int.signed xv) exa_loop (mk_gb (Some 0) (Some 100)) exa_coeffs 7 3
              Gk Hx eq_refl eq_refl eq_refl eq_refl) as (H0 & [Hlo Hhi] & Hc).
  cbn [gb_lo gb_hi] in Hlo, Hhi.
  unfold IvalSpec.bound_le in Hlo. unfold IvalSpec.bound_ge in Hhi.
  assert (Hs := f_equal snd Hc). cbn [snd] in Hs.
  split.
  - exists (Z.of_nat k). split; [lia | exact Hs].
  - destruct (bridge_eval_var_sound ex_sgn exa_out [] le' ex_x (Vint xv)
                (base_null, Int.signed xv) _ Wout Gout bridge_example_a_exit_interval
                Hx eq_refl) as [_ Hg].
    cbn [snd gv_of_itv gv_itv] in Hg. apply IvalSpec.inject_range_sound in Hg.
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hg. exact Hg.
Qed.

(** *** Example (b): a 64-bit counter and a negative stride, [y = 1000 - 5 * i]

<<
    i = 0; y = 1000;
    loop { if (i < n) {} else break; y = y - 5; i = i + 1; }
>>
    with [long i, n, y] ([Int64]) and [0 <= n <= 5000000000] on entry: the
    counter goes past [2^32].  The domain finds the coefficient [-5]:
    [y = 1000 - 5 * lam] with [lam] in [0..5000000000], which gives [y] in
    [-24999999000..1000] after the loop. *)
Definition exb_t : type := Tlong Signed noattr.
Definition exb_loop : loop_id := 9.
Definition exb_decy : expr :=
  Ebinop Osub (Etempvar ex_x exb_t) (Econst_long (Int64.repr 5) exb_t) exb_t.
Definition exb_inci : expr :=
  Ebinop Oadd (Etempvar ex_i exb_t) (Econst_long (Int64.repr 1) exb_t) exb_t.
Definition exb_body : statement :=
  Ssequence
    (Sifthenelse (Ebinop Olt (Etempvar ex_i exb_t) (Etempvar ex_n exb_t)
                    (Tint I32 Signed noattr))
       Sskip Sbreak)
    (Ssequence (Sset ex_x exb_decy) (Sset ex_i exb_inci)).
Definition exb_prog : statement :=
  Ssequence (Sset ex_i (Econst_long (Int64.repr 0) exb_t))
    (Ssequence (Sset ex_x (Econst_long (Int64.repr 1000) exb_t))
       (Sloop exb_body Sskip)).

Definition exb_F (s : gstate) : gstate :=
  counted_body_post ex_sgn s ex_i ex_n ex_x exb_decy exb_inci.
Definition exb_pre0 : gstate :=
  g_bind_arg (Z.pos ex_n)
    (Some (gv_of_itv (IvalSpec.inject_range (Some 0) (Some 5000000000)))) g_empty.
Definition exb_pre1 : gstate :=
  g_assign bridge_cfg_wrap exb_pre0 (GDVar (Z.pos ex_i))
    (tr_expr ex_sgn (Econst_long (Int64.repr 0) exb_t)).
Definition exb_pre2 : gstate :=
  g_assign bridge_cfg_wrap exb_pre1 (GDVar (Z.pos ex_x))
    (tr_expr ex_sgn (Econst_long (Int64.repr 1000) exb_t)).
Definition exb_e0 : gstate := Eval vm_compute in g_enter_loop exb_loop exb_pre2.
Definition exb_j1 : gstate :=
  Eval vm_compute in ex_og (g_join exb_e0 (ex_og (g_inc (exb_F exb_e0)))).
Definition exb_w : gstate :=
  Eval vm_compute in ex_og (g_widen exb_loop exb_j1 (ex_og (g_inc (exb_F exb_j1)))).
Definition exb_sx : gstate := Eval vm_compute in ex_og (g_inc (exb_F exb_w)).
Definition exb_inv : gstate := Eval vm_compute in ex_og (g_join exb_e0 exb_sx).
Definition exb_sinc : gstate := Eval vm_compute in ex_og (g_inc (exb_F exb_inv)).
Definition exb_out : gstate := Eval vm_compute in ex_og (g_leave_loop exb_loop exb_inv).
Definition exb_coeffs : amap gbounds := Eval vm_compute in ex_coeffs exb_inv.

Lemma exb_body_sound : forall fe ge e lam,
  bridge_stmt_sound ex_sgn fe ge e [lam] exb_body exb_inv (exb_F exb_inv) (exb_F exb_inv)
    exb_inv.
Proof.
  intros fe ge e lam.
  assert (Hw : wf_gstate exb_inv) by ex_wf.
  assert (Hnd : NoDup (map fst (gs_loops exb_inv))).
  { change (NoDup [exb_loop]). constructor; [intros [] | constructor]. }
  assert (Hwg : wf_gstate (guard_lt_true exb_inv ex_i ex_n)) by ex_wf.
  assert (Hw1 : wf_gstate (g_assign bridge_cfg_wrap (guard_lt_true exb_inv ex_i ex_n)
                             (GDVar (Z.pos ex_x)) (tr_expr ex_sgn exb_decy))) by ex_wf.
  exact (bridge_counted_body_sound ex_sgn fe ge e [lam] ex_i ex_n ex_x exb_t _
           exb_decy exb_inci exb_inv eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           Hw Hnd Hwg Hw1).
Qed.

Theorem bridge_example_b_exit_interval :
  g_eval_var exb_out (Z.pos ex_x) =
  Some (gv_of_itv (IvalSpec.inject_range (Some (-24999999000)) (Some 1000))).
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_example_b_sound : forall fe ge e le m t le' m' nv,
  le ! ex_n = Some (Vlong nv) -> 0 <= Int64.signed nv <= 5000000000 ->
  exec_stmt fe ge e le m exb_prog t le' m' Out_normal ->
  bridge_gamma ex_sgn exb_out [] le' /\
  forall yv, le' ! ex_x = Some (Vlong yv) ->
    (exists lam, 0 <= lam <= 5000000000 /\ Int64.signed yv = 1000 + (-5) * lam) /\
    -24999999000 <= Int64.signed yv <= 1000.
Proof.
  intros fe ge e le m t le' m' nv Hn Hrange Hex.
  assert (W0 : wf_gstate exb_pre0) by ex_wf.
  assert (W1 : wf_gstate exb_pre1) by ex_wf.
  assert (W2 : wf_gstate exb_pre2) by ex_wf.
  assert (Wsx : wf_gstate exb_sx) by ex_wf.
  assert (Winv : wf_gstate exb_inv) by ex_wf.
  assert (WF : wf_gstate (exb_F exb_inv)) by ex_wf.
  assert (Wout : wf_gstate exb_out) by ex_wf.
  assert (G0 : bridge_gamma ex_sgn exb_pre0 [] le).
  { apply (bridge_bind_arg_sound ex_sgn g_empty [] le ex_n (Vlong nv)
             (base_null, Int64.signed nv)).
    - exact g_empty_wf.
    - unfold wf_gv, gv_of_itv. cbn [gv_itv]. apply IvalSpec.inject_range_wf. lia.
    - apply bridge_gamma_empty.
    - exact Hn.
    - reflexivity.
    - split; [reflexivity |]. cbn [snd gv_of_itv gv_itv].
      apply IvalSpec.inject_range_sound.
      unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia. }
  unfold exb_prog in Hex.
  apply exec_seq_normal_inv in Hex. destruct Hex as (t1 & le1 & m1 & t2 & H1 & H2).
  apply exec_seq_normal_inv in H2. destruct H2 as (t3 & le2 & m2 & t4 & H2 & H3).
  destruct (bridge_sset_wrap_sound ex_sgn fe ge e le m ex_i
              (Econst_long (Int64.repr 0) exb_t) t1 le1 m1 Out_normal exb_pre0 []
              W0 eq_refl eq_refl G0 H1) as [_ G1].
  destruct (bridge_sset_wrap_sound ex_sgn fe ge e le1 m1 ex_x
              (Econst_long (Int64.repr 1000) exb_t) t3 le2 m2 Out_normal exb_pre1 []
              W1 eq_refl eq_refl G1 H2) as [_ G2].
  assert (Ejoin : g_join (g_enter_loop exb_loop exb_pre2) exb_sx = Some exb_inv)
    by (vm_compute; reflexivity).
  assert (Eincl0 : g_is_included exb_inv exb_inv = true) by (vm_compute; reflexivity).
  pose proof (bridge_loop_entry_sound ex_sgn [] exb_loop exb_pre2 exb_sx exb_inv exb_inv le2
                W2 Wsx Winv Ejoin Eincl0 G2) as Ginv.
  assert (Einc : g_inc (exb_F exb_inv) = Some exb_sinc) by (vm_compute; reflexivity).
  assert (Eincl : g_is_included exb_sinc exb_inv = true) by (vm_compute; reflexivity).
  assert (Eleave : g_leave_loop exb_loop exb_inv = Some exb_out) by (vm_compute; reflexivity).
  destruct (bridge_sloop_skip_sound ex_sgn fe ge e [] exb_loop exb_body exb_F exb_inv exb_sinc
              exb_inv exb_out Winv WF Winv (exb_body_sound fe ge e) Einc Eincl Eleave
              le2 m2 t4 le' m' Ginv H3) as [Gout [k Gk]].
  split; [exact Gout |]. intros yv Hy.
  destruct (bridge_affine_readout ex_sgn exb_inv (Z.of_nat k) le' ex_x (Vlong yv)
              (base_null, Int64.signed yv) exb_loop (mk_gb (Some 0) (Some 5000000000))
              exb_coeffs 1000 (-5)
              Gk Hy eq_refl eq_refl eq_refl eq_refl) as (H0 & [Hlo Hhi] & Hc).
  cbn [gb_lo gb_hi] in Hlo, Hhi.
  unfold IvalSpec.bound_le in Hlo. unfold IvalSpec.bound_ge in Hhi.
  assert (Hs := f_equal snd Hc). cbn [snd] in Hs.
  split.
  - exists (Z.of_nat k). split; [lia | exact Hs].
  - destruct (bridge_eval_var_sound ex_sgn exb_out [] le' ex_x (Vlong yv)
                (base_null, Int64.signed yv) _ Wout Gout bridge_example_b_exit_interval
                Hy eq_refl) as [_ Hg].
    cbn [snd gv_of_itv gv_itv] in Hg. apply IvalSpec.inject_range_sound in Hg.
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hg. exact Hg.
Qed.
