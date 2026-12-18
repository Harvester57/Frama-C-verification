(** Values for the positive witnesses of cvalue-verified (tools/specreview/positive.py).

    The abstract values are the deterministic inputs of the stage's differential harness,
    cvalue-verified/diff/diff_probe.ml, written as the constructor terms the stage computes for them
    (the [cvp_check_*] examples at the end compute each one from the harness's own API call):
    - the bases [id1 = 1] and [id2 = 2] and the validity environment [env] of [make_base_ctx]
      (diff_probe.ml:450-455);
    - the integer ivals of [det_int_ivals] (diff_probe.ml:1116-1132) and the float ivals of
      [lattice_ivals] and [f64_vals] (diff_probe.ml:1163-1170, 1266-1268);
    - the cvals of [cval_pool] (diff_probe.ml:1462-1476), and the join of two of them that the lattice
      loop builds (diff_probe.ml:1556-1563);
    - the relations [rels] (diff_probe.ml:1359), the integer kinds [c_ik_i32] and [c_ik_u8]
      (diff_probe.ml:1704-1705), the binary operators and C types of the forward transfer functions
      (diff_probe.ml:1787, 1794, 1802-1804), the three bitwise operators (diff_probe.ml:1339-1341),
      and the base predicates passed to [filter_base] and [remove_escaping_locals]
      (diff_probe.ml:1540, 1545).
    The harness builds no value of [cval_or_uninit], [cvou_conc], [block_map], [Ptrofs.int], or of the
    callbacks [base_id -> ival -> bool], [Z -> Z], [Z -> Z -> Z] and [Values.block -> Z -> bool]: for
    those the values are the simplest the stage's own sources build, cited at each instance.

    The integers are the stage's small-set cardinal [default_small_cardinal = 8] first (it is the
    first variable of most statements, and well-formedness of a set of [n] integers needs [n <= sc]),
    then the offsets and base identifiers above. The concrete values are those the abstract values
    above contain: the integer 0, the pointer (base 1, offset 0), and +0.0, which every integer set
    holding 0 contains (CvalTypes.v, [gamma_ival]).

    Floats are given as sign, integer mantissa and exponent (the value [m * 2^e]) and put in the
    canonical form of the format by FvalPool's [finite_of]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From compcert.lib Require Integers.
From compcert.common Require Values Memory.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require TrOffset.
From CvalueVerified Require Import
  CvalTypes IvalUnified CvalSpec CvalApi IntValBitwise CvalCompCertBridge CvalOffsetmapBridge.
From SpecGrid Require Import SpecSat IvalPool FvalPool OffsetmapPool.
Import ListNotations.
Open Scope Z_scope.

(** The stage's type abbreviations, unfolded by instance resolution. *)
#[export] Typeclasses Transparent base_id base_env block_map int_set origin.

(** * Integers *)

(** [default_small_cardinal] (CvalTypes.v:163, [sc_default] of CvalApi.v:18; also the [u8] size of
    diff_probe.ml:1705), base [base_null] and offset 0 (diff_probe.ml:1462), [id1] (:450), the
    singleton -1 (:1121), [id2] (:451), the offset, factor and alignment 4 (:1463, :1605, :1735).
    Declared after IvalPool's and FvalPool's integers, at the same priority: tried before them. *)
#[export] Instance pool_cv_Z : Pool Z := {| pool := [8; 0; 1; -1; 2; 4] |}.

(** * Floats *)

Definition cvp_f32 (s : bool) (m : positive) (e : Z) : flt 24 128 :=
  List.hd (flt_pos_zero 24 128) (FvalPool.finite_of 24 128 s m e).

Definition cvp_f64 (s : bool) (m : positive) (e : Z) : flt 53 1024 :=
  List.hd (flt_pos_zero 53 1024) (FvalPool.finite_of 53 1024 s m e).

Definition cvp_one32 : flt 24 128 := cvp_f32 false 1 0.        (* 1.0 *)
Definition cvp_m1_5_64 : flt 53 1024 := cvp_f64 true 3 (-1).   (* -1.5 *)
Definition cvp_3_5_64 : flt 53 1024 := cvp_f64 false 7 (-1).   (* 3.5 *)

(** * Unified ivals (CvalTypes.ival) *)

Definition cvp_ivals : list ival :=
  [ (* api_iv_zero, diff_probe.ml:1118 *)
    ISet [0];
    (* api_iv_inject_range (Some (-10)) (Some 10), diff_probe.ml:1126: 21 values > 8 *)
    ITop (IvalSpec.mk_itv (Some (-10)) (Some 10) 0 1);
    (* api_iv_inject_set [-3; 0; 3; 6], diff_probe.ml:1123 *)
    ISet [-3; 0; 3; 6];
    (* api_iv_top, diff_probe.ml:1120 *)
    ITop (IvalSpec.mk_itv None None 0 1);
    (* api_iv_inject_float32 (FItv (1.0, 1.0, false)), diff_probe.ml:1268 *)
    IFloat32 (FItv cvp_one32 cvp_one32 false);
    (* api_iv_inject_float64 of FItv (-1.5, 3.5, false), f64_vals, diff_probe.ml:1167 *)
    IFloat64 (FItv cvp_m1_5_64 cvp_3_5_64 false) ].

#[export] Instance pool_cv_ival : Pool ival := {| pool := cvp_ivals |}.

(** * Cvals *)

(** The join first: it holds the integer 0, +0.0 and the pointer (1, 0), so that a statement on
    integers and one on pointers both find it at once. [api_cv_top] holds every concrete value
    (a statement that needs -0.0 or a value another premise excludes finds it there). *)
Definition cvp_cvals : list cval :=
  [ (* api_cv_join api_cv_singleton_zero p1_0, diff_probe.ml:1563 over cv_sub, :1556 *)
    CVMap [(0, ISet [0]); (1, ISet [0])];
    (* api_cv_singleton_zero, diff_probe.ml:1473 *)
    CVMap [(0, ISet [0])];
    (* cv_int_m5_5, diff_probe.ml:1467: 11 values > 8 *)
    CVMap [(0, ITop (IvalSpec.mk_itv (Some (-5)) (Some 5) 0 1))];
    (* api_cv_top, diff_probe.ml:1475 *)
    CVTop BSTop 0;
    (* p1_0 = api_cv_inject_ptr id1 api_iv_zero, diff_probe.ml:1462 *)
    CVMap [(1, ISet [0])];
    (* api_cv_bottom, diff_probe.ml:1473 *)
    CVMap [] ].

#[export] Instance pool_cv_cval : Pool cval := {| pool := cvp_cvals |}.

(** The maps of the cvals above that hold a pointer, then the singleton zero (for a statement on
    [CVMap m] itself). *)
#[export] Instance pool_cv_map : Pool (list (base_id * ival)) :=
  {| pool := [ [(1, ISet [0])]; [(0, ISet [0]); (1, ISet [0])]; [(0, ISet [0])] ] |}.

(** * Concrete values: those the abstract values above contain *)

#[export] Instance pool_cv_cscalar : Pool cscalar :=
  {| pool :=
       [ CSInt 0; CSFloat32 (flt_pos_zero 24 128); CSFloat64 (flt_pos_zero 53 1024);
         CSInt 1; CSInt (-1) ] |}.

(** [CCPtr 1 0] is the pointer of p1_0 (diff_probe.ml:1462); [CCGarbled (BSFin [1])] the garbled
    pointer of [cv_garbled] (diff_probe.ml:1469). *)
#[export] Instance pool_cv_conc : Pool cval_conc :=
  {| pool :=
       [ CCInt 0; CCPtr 1 0; CCFloat32 (flt_pos_zero 24 128); CCFloat64 (flt_pos_zero 53 1024);
         CCInt 1; CCGarbled (BSFin [1]) ] |}.

(** * Bases *)

(** [{id1}] (cv_garbled, diff_probe.ml:1469), all bases ([api_cv_top], :1475), [{id1, id2}]
    (:450-451). *)
Definition cvp_base_sets : list base_set := [BSFin [1]; BSTop; BSFin [1; 2]].

#[export] Instance pool_cv_base_set : Pool base_set := {| pool := cvp_base_sets |}.

(** [env] of [make_base_ctx], diff_probe.ml:452-455: the bases [id1] and [id2] are arrays of 1024
    bytes, valid from bit 0 to bit 8191. *)
#[export] Instance pool_cv_base_env : Pool base_env :=
  {| pool :=
       [ fun b : base_id =>
           if (Z.eqb b 1 || Z.eqb b 2)%bool then TrOffset.VKnown 0 8191 else TrOffset.VInvalid ] |}.

(** The predicate of [filter_base] (keeps every base but [id2], diff_probe.ml:1540), then that of
    [remove_escaping_locals] ([id2] is the local, :1545). *)
#[export] Instance pool_cv_base_pred : Pool (base_id -> bool) :=
  {| pool := [fun b => negb (Z.eqb b 2); fun b => Z.eqb b 2] |}.

(** The callback [base_is_valid_zero_offset] of [cv_contains_zero_v2] (CvalApiExt.v:143-145): the
    harness passes none. No base has a valid offset 0, then: the bases [id1] and [id2] have one
    (their validity of diff_probe.ml:452-455 starts at 0). *)
#[export] Instance pool_cv_base_ival_pred : Pool (base_id -> ival -> bool) :=
  {| pool := [fun _ _ => false; fun b _ => (Z.eqb b 1 || Z.eqb b 2)%bool] |}.

(** * Operators and kinds *)

(** [rels], diff_probe.ml:1359. *)
#[export] Instance pool_cv_crel : Pool crel := {| pool := [CLt; CLe; CGt; CGe; CEq; CNe] |}.

(** [c_ik_i32] and [c_ik_u8], diff_probe.ml:1704-1705. *)
#[export] Instance pool_cv_ikind : Pool ikind := {| pool := [mk_ikind 32 true; mk_ikind 8 false] |}.

(** Extended float precision kinds (CvalTypes.v:395-399), read by
    [iv_reinterpret_as_float_inexact_sound] and [iv_cast_int_to_float_sound_inexact]. *)
#[export] Instance pool_cv_fkind_ext : Pool fkind_ext :=
  {| pool := [FKSingle; FKDouble; FKLongDouble; FKReal] |}.

(** The operators of [api_forward_binop_int] (diff_probe.ml:1787) and [api_forward_binop_float]
    (:1794), a comparison second (for a premise [binop_to_crel op = Some r]). *)
#[export] Instance pool_cv_binop : Pool binop :=
  {| pool := [BPlusA; BLt; BMinusA; BMult; BDiv; BEq] |}.

(** The source and destination types of [api_forward_cast], diff_probe.ml:1802-1804. *)
#[export] Instance pool_cv_ctype : Pool ctype :=
  {| pool := [CTInt (mk_ikind 32 true); CTFloat Single; CTInt (mk_ikind 8 false)] |}.

(** The operators of [api_iv_bitwise_and], [_or], [_xor], diff_probe.ml:1339-1341
    (IntValBitwise.v:59). *)
#[export] Instance pool_cv_bw_op : Pool bw_op := {| pool := [BWAnd; BWOr; BWXor] |}.

(** * Functions over integers (IntSet.v:127-133); the harness passes none *)

(** [is_map Z.opp] and [is_map Z.abs] of IntValExt.v:1306, 1333. *)
#[export] Instance pool_cv_Z_Z : Pool (Z -> Z) := {| pool := [Z.opp; Z.abs] |}.

(** [is_map2 Z.add] of IntValExt.v:1204. *)
#[export] Instance pool_cv_Z_Z_Z : Pool (Z -> Z -> Z) := {| pool := [Z.add] |}.

(** * CompCert values (CvalCompCertBridge.v); the harness builds none *)

(** Block [b] is base [b]: positive and injective, so [wf_block_map] (CvalCompCertBridge.v:33)
    holds, and the CompCert block 1 is the harness's base [id1]. *)
#[export] Instance pool_cv_block_map : Pool block_map :=
  {| pool := [fun b : Values.block => Z.pos b] |}.

(** The offsets 0, 4, 8 of p1_0, p1_4, p1_0_8 (diff_probe.ml:1462-1464), and 1. *)
#[export] Instance pool_cv_ptrofs : Pool Integers.Ptrofs.int :=
  {| pool := map Integers.Ptrofs.repr [0; 4; 8; 1] |}.

(** The [valid_ptr] argument of [Val.cmpu] (CvalCompCertBridge.v:854): the validity of the empty
    memory, where no pointer is valid. *)
#[export] Instance pool_cv_valid_ptr : Pool (Values.block -> Z -> bool) :=
  {| pool := [fun (_ : Values.block) (_ : Z) => false] |}.

(** Memory for [compcert_val_cmplu_ptr_sound]: [om_pool_M1] allocates block 1 over [0, 16), so
    pointers into block 1 at offsets 0..15 are valid. *)
#[export] Instance pool_cv_cc_mem : Pool Memory.Mem.mem :=
  {| pool := [om_pool_M1] |}.

(** * Values or uninitialized (CvalOffsetmapBridge.v); the harness builds none *)

(** [cvou_zero] (CvalOffsetmapBridge.v:97), [cvou_top] (:100, uninitialized and escaping),
    [cvou_uninitialized] (:94), [cvou_bottom] (:91). *)
Definition cvp_cvous : list cval_or_uninit :=
  [cvou_zero; cvou_top; cvou_uninitialized; cvou_bottom].

#[export] Instance pool_cv_cvou : Pool cval_or_uninit := {| pool := cvp_cvous |}.

(** What the values above contain. *)
#[export] Instance pool_cv_cvou_conc : Pool cvou_conc :=
  {| pool := [CVOU_val (CCInt 0); CVOU_uninit; CVOU_esc; CVOU_val (CCPtr 1 0)] |}.

(** * Well-formedness of the values above *)

(** Computed, then taken apart into its conjunctions, disjunctions and list elements, each closed
    by computation: a comparison of two literals computes to [Lt = Lt], or to [Eq = Gt -> False]. *)
Ltac cvp_decide :=
  vm_compute;
  first
    [ exact Logic.I
    | reflexivity
    | (intro; discriminate)
    | (intros; exact Logic.I)
    | (split; cvp_decide)
    | apply Forall_nil
    | (apply Forall_cons; cvp_decide)
    | (left; cvp_decide)
    | (right; cvp_decide) ].

(** [wf_block_map] quantifies over every block: proved for [fun b => Z.pos b]. *)
Ltac cvp_block_map :=
  unfold wf_block_map; split;
  [ intro; cbv beta; first [ exact (eq_refl Datatypes.Lt) | lia ]
  | intros ? ? ?; cbv beta in *; congruence ].

#[export] Hint Extern 1 (wf_cval _ _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (wf_ival _ _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (wf_cvou _ _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (wf_base_set _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (wf_int_set _ _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (Forall _ _) => cvp_decide : specreview_sat.
#[export] Hint Extern 1 (wf_block_map _) => cvp_block_map : specreview_sat.

(** A float premise: [flt_of_Z] builds a Flocq float whose proof of being in range [vm_compute] cannot
    normalize in bounded memory (the search ran out of it on [iv_cast_int_to_float_inverse_sound_f32]).
    Such a premise is kept from computation, and is closed at the integer 0, whose float is the zero of
    the format and carries no proof. This redefinition replaces that of OffsetmapPool.v, whose cases it
    keeps. *)
Ltac sat_computable t ::=
  lazymatch t with
  | context [flt_of_Z] => fail
  | context [Memory.Mem.store] => fail
  | context [Memory.Mem.storebytes] => fail
  | context [Memory.Mem.loadbytes] => fail
  | context [Memory.Mem.mem_contents] => fail
  | context [Memory.Mem.valid_pointer] => fail
  | _ => idtac
  end.

Lemma cvp_M1_valid_ptr_0 : Memory.Mem.valid_pointer om_pool_M1 1%positive 0 = true.
Proof.
  apply Memory.Mem.valid_pointer_nonempty_perm.
  eapply Memory.Mem.perm_implies;
    [ apply (Memory.Mem.perm_alloc_2 _ _ _ _ _ om_sat_M1_alloc); lia | constructor ].
Qed.

Lemma cvp_cmplu_ptr_eq_0 :
  Values.Val.cmplu_bool (Memory.Mem.valid_pointer om_pool_M1) Integers.Ceq
    (Values.Vptr 1%positive (Integers.Ptrofs.repr 0))
    (Values.Vptr 1%positive (Integers.Ptrofs.repr 0)) = Some true.
Proof.
  unfold Values.Val.cmplu_bool; simpl.
  destruct (Values.eq_block 1%positive 1%positive); [| contradiction].
  change (Integers.Ptrofs.unsigned (Integers.Ptrofs.repr 0)) with 0.
  rewrite cvp_M1_valid_ptr_0. reflexivity.
Qed.
#[export] Hint Resolve cvp_cmplu_ptr_eq_0 : specreview_sat.

Lemma cvp_flt_of_Z_zero : forall prec emax H1 H2 m,
  flt_of_Z prec emax H1 H2 m 0 = flt_pos_zero prec emax.
Proof. reflexivity. Qed.

#[export] Hint Extern 1 (gamma_ival_f32 _ (flt_of_Z _ _ _ _ _ 0%Z)) =>
  rewrite cvp_flt_of_Z_zero; cvp_decide : specreview_sat.
#[export] Hint Extern 1 (gamma_ival_f64 _ (flt_of_Z _ _ _ _ _ 0%Z)) =>
  rewrite cvp_flt_of_Z_zero; cvp_decide : specreview_sat.

(** * Checks

    Each literal above is the value the harness's call computes, each value is well formed at the
    harness's cardinal 8, and the floats are the finite floats they name. *)

Example cvp_check_pool_Z : pool Z = [8; 0; 1; -1; 2; 4].
Proof. reflexivity. Qed.

Example cvp_check_join :
  api_cv_join api_cv_singleton_zero (api_cv_inject_ptr 1 api_iv_zero)
  = CVMap [(0, ISet [0]); (1, ISet [0])].
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_singleton_zero : api_cv_singleton_zero = CVMap [(0, ISet [0])].
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_m5_5 :
  api_cv_inject_ival (api_iv_inject_range (Some (-5)) (Some 5))
  = CVMap [(0, ITop (IvalSpec.mk_itv (Some (-5)) (Some 5) 0 1))].
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_top : api_cv_top = CVTop BSTop 0.
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_p1_0 : api_cv_inject_ptr 1 api_iv_zero = CVMap [(1, ISet [0])].
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_bottom : api_cv_bottom = CVMap [].
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_ivals :
  [api_iv_zero; api_iv_inject_range (Some (-10)) (Some 10); api_iv_inject_set [-3; 0; 3; 6];
   api_iv_top]
  = firstn 4 cvp_ivals.
Proof. vm_compute. reflexivity. Qed.

Definition cvp_is_finite {prec emax : Z} (x : flt prec emax) : bool :=
  match x with B754_finite _ _ _ _ => true | _ => false end.

Example cvp_check_floats :
  (cvp_is_finite cvp_one32 && cvp_is_finite cvp_m1_5_64 && cvp_is_finite cvp_3_5_64)%bool = true.
Proof. vm_compute. reflexivity. Qed.

Example cvp_check_wf_cvals : Forall (wf_cval 8) cvp_cvals.
Proof. cvp_decide. Qed.

Example cvp_check_wf_ivals : Forall (wf_ival 8) cvp_ivals.
Proof. cvp_decide. Qed.

Example cvp_check_wf_cvous : Forall (wf_cvou 8) cvp_cvous.
Proof. cvp_decide. Qed.

Example cvp_check_wf_base_sets : Forall wf_base_set cvp_base_sets.
Proof. cvp_decide. Qed.

Example cvp_check_wf_block_map : wf_block_map (fun b : Values.block => Z.pos b).
Proof. cvp_block_map. Qed.
