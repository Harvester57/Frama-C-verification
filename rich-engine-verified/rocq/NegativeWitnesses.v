(** * NegativeWitnesses: design traps of a pointer-aware interprocedural engine.

    Each theorem is a machine-checked counterexample, stated on upstream
    CompCert 3.18 definitions, to a shortcut that an analyzer of this kind
    could take.  They document why [RichEngine_core] is designed the way
    it is; none of them is a defect report against Frama-C (the
    differential campaign of [../diff] found no divergence that is a
    Frama-C 34.0~beta defect, see [../diff/diff_report.json]).

    - [trap_psub_distinct_blocks]: subtracting pointers of two blocks has
      no value, so [psub_pp] only answers for one common base.
    - [trap_ptr_eq_dangling]: comparing pointers of two blocks is only
      defined when both are valid, so [ptr_cmp] never answers "different
      blocks, hence unequal" for bases that may be dead.
    - [trap_ptr_lt_distinct_blocks]: ordering pointers of two blocks is
      never defined.
    - [trap_switch_fallthrough]: the statement selected by a [switch]
      contains the following cases, so [rt_ls] threads a fall-through
      state.
    - [trap_undef_temp]: a temporary that was never set holds [Vundef],
      which belongs to no interval, hence the definedness flag of [rvs].
    - [trap_freed_frame_load]: a load from a freed frame fails, so
      [rm_free] removes the frame bases and marks pointers to them.
    - [trap_signed_wrap]: [x + 1 > x] fails on machine integers, so the
      octagon is only updated by assignments whose value is known not to
      wrap. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

Import ListNotations.
Local Open Scope Z_scope.

Definition w_int : type := Tint I32 Signed noattr.
Definition w_pint : type := Tpointer w_int noattr.
Definition w_ce : composite_env := PTree.empty composite.

Theorem trap_psub_distinct_blocks : forall m o1 o2,
  sem_binary_operation w_ce Osub (Vptr 1%positive o1) w_pint (Vptr 2%positive o2) w_pint m
  = None.
Proof. intros m o1 o2. reflexivity. Qed.

Theorem trap_ptr_eq_dangling : forall o1 o2,
  Val.cmplu_bool (fun _ _ => false) Ceq (Vptr 1%positive o1) (Vptr 2%positive o2) = None.
Proof.
  intros o1 o2. unfold Val.cmplu_bool. change Archi.ptr64 with true. cbn [negb andb].
  destruct (eq_block 1%positive 2%positive) as [E | E]; [discriminate E | reflexivity].
Qed.

Theorem trap_ptr_lt_distinct_blocks : forall valid o1 o2,
  Val.cmplu_bool valid Clt (Vptr 1%positive o1) (Vptr 2%positive o2) = None.
Proof.
  intros valid o1 o2. unfold Val.cmplu_bool. change Archi.ptr64 with true. cbn [negb].
  destruct (eq_block 1%positive 2%positive) as [E | E]; [discriminate E|].
  destruct (valid 1%positive (Ptrofs.unsigned o1) && valid 2%positive (Ptrofs.unsigned o2));
    reflexivity.
Qed.

Definition w_cases (s1 s2 : statement) : labeled_statements :=
  LScons (Some 1) s1 (LScons (Some 2) s2 LSnil).

Theorem trap_switch_fallthrough : forall s1 s2,
  seq_of_labeled_statement (select_switch 1 (w_cases s1 s2)) =
  Ssequence s1 (Ssequence s2 Sskip).
Proof. intros s1 s2. reflexivity. Qed.

Theorem trap_undef_temp : forall id,
  (create_undef_temps [(id, w_int)]) ! id = Some Vundef /\
  ~ (exists i, Vundef = Vint i).
Proof.
  intros id. split.
  - cbn [create_undef_temps]. apply PTree.gss.
  - intros [i H]. discriminate H.
Qed.

Theorem trap_freed_frame_load : forall m b m',
  Mem.free m b 0 4 = Some m' -> Mem.load Mint32 m' b 0 = None.
Proof.
  intros m b m' F. destruct (Mem.load Mint32 m' b 0) as [v|] eqn:L; [|reflexivity].
  exfalso. apply Mem.load_valid_access in L. destruct L as [P _].
  assert (R : 0 <= 0 < 0 + size_chunk Mint32) by (cbn; lia).
  specialize (P 0 R).
  exact (Mem.perm_free_2 _ _ _ _ _ F 0 Cur Readable ltac:(lia) P).
Qed.

Theorem trap_signed_wrap :
  Int.signed (Int.add (Int.repr Int.max_signed) Int.one) = Int.min_signed.
Proof. reflexivity. Qed.
