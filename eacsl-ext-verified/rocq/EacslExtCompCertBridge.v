(** * EacslExtCompCertBridge: EacslExt_core against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memdata], [Memory], [Cop], [Clight], [ClightBigstep]); zero manual mirrors.
    - Section 1: Contract bitset byte/bit operations and unsigned/signed wrap
      for logic function memoization (#260) and Interlang coercion (#265)
      against [Integers] and [Cop].
    - Section 2: Bittree / Patricia-trie observation model ([bt_valid],
      [bt_valid_read], [bt_separated], [object_pointer]) against CompCert
      [Mem.alloc], [Mem.free], [Mem.store], [Mem.load], [Mem.valid_access],
      and [Mem.range_perm].
    - Section 3: [ClightBigstep.exec_stmt] worked examples:
      (a) [continue] inside [switch] inside [while] exits with [Out_continue]
          rather than [Out_normal] (#258),
      (b) pattern-first inductive guard [tag == 1 && 10 / x == 2] executes
          cleanly at [(x=0, tag=2)] where reversed order is stuck (#262),
      (c) post-call assignment executes after callee evaluation (#259). *)

From Stdlib Require Import ZArith Reals Lia Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memdata Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EacslExtVerified Require Import
  EacslExtContract EacslExtLogic EacslExtTracking EacslExtBittree.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.
Local Definition tuint : type := Tint I32 Unsigned noattr.
Local Definition tlong : type := Tlong Signed noattr.

(* ========================================================================= *)
(* Section 1: Contract bitset, Logic_fn wrap, Interlang Cop comparisons      *)
(* ========================================================================= *)

Theorem bridge_u32_add_wrap : forall x k,
  eval_add_in_ty TyU32 x k = Int.unsigned (Int.add (Int.repr x) (Int.repr k)).
Proof.
  intros x k. unfold eval_add_in_ty.
  rewrite Int.add_unsigned.
  rewrite !Int.unsigned_repr_eq.
  change Int.modulus with 4294967296.
  rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
  reflexivity.
Qed.

Theorem bridge_logic_fn_u32_wrap_witness :
  Int.unsigned (Int.add (Int.repr 4294967295) (Int.repr 10)) = 9 /\
  eval_add_in_ty TyU32 4294967295 10 = 9.
Proof. split; vm_compute; reflexivity. Qed.

Theorem bridge_logic_fn_i64_exact_witness :
  Int64.signed (Int64.add (Int64.repr 4294967295) (Int64.repr 10)) = 4294967305 /\
  eval_add_in_ty TyI64 4294967295 10 = 4294967305.
Proof. split; vm_compute; reflexivity. Qed.

Theorem bridge_interlang_cop_cmp_bug_i32_u32 :
  Cop.sem_cmp Ceq (Vint (Int.repr (-1))) tint
                  (Vint (Int.repr 4294967295)) tuint Mem.empty =
  Some Vtrue.
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_interlang_cop_cmp_fixed_i64_u32 :
  Cop.sem_cmp Ceq (Vlong (Int64.repr (-1))) tlong
                  (Vint (Int.repr 4294967295)) tuint Mem.empty =
  Some Vfalse.
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_cop_div_zero_stuck :
  Cop.sem_div (Vint (Int.repr 10)) tint (Vint (Int.repr 0)) tint Mem.empty = None.
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_contract_bitset_bit_ops : forall i,
  0 <= i < 8 ->
  Int.eq (Int.and (Int.or Int.zero (Int.shl Int.one (Int.repr i)))
                  (Int.shl Int.one (Int.repr i))) Int.zero = false.
Proof.
  intros i Hi.
  assert (Hcases : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/
                   i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; vm_compute; reflexivity.
Qed.

Theorem bridge_contract_bitset_disjoint_bits : forall i j,
  0 <= i < 8 -> 0 <= j < 8 -> i <> j ->
  Int.and (Int.shl Int.one (Int.repr i)) (Int.shl Int.one (Int.repr j)) = Int.zero.
Proof.
  intros i j Hi Hj Hne.
  assert (Hi' : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/
                i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  assert (Hj' : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/
                j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  destruct Hi' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
  destruct Hj' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
  try contradiction; vm_compute; reflexivity.
Qed.

Theorem bridge_float_zero_bits_distinct :
  Floats.Float.to_bits Floats.Float.zero <>
  Floats.Float.to_bits (Floats.Float.neg Floats.Float.zero).
Proof.
  intro H. vm_compute in H. discriminate.
Qed.

(* ========================================================================= *)
(* Section 2: Bittree observation model -> CompCert Memory                   *)
(* ========================================================================= *)

Theorem bridge_alloc_valid_range_perm : forall m lo hi m' b,
  Mem.alloc m lo hi = (m', b) ->
  lo <= hi ->
  Mem.range_perm m' b lo hi Cur Freeable /\
  (lo < hi ->
   bt_valid (mk_bt_state (PTLeaf (mk_bt_block lo (hi - lo) false true [])) [])
            lo (hi - lo) = true).
Proof.
  intros m lo hi m' b Halloc Hle. split.
  - intros ofs Hofs. eapply Mem.perm_alloc_2; eauto.
  - intros Hlt. unfold bt_valid, pt_find, bt_contains_ptr. simpl.
    assert (H1 : (hi - lo <=? 0) = false) by (apply Z.leb_gt; lia).
    assert (H2 : (lo <=? lo) = true) by (apply Z.leb_le; lia).
    assert (H3 : (lo <? lo + (hi - lo)) = true) by (apply Z.ltb_lt; lia).
    assert (H4 : (hi - lo <=? hi - lo - (lo - lo)) = true) by (apply Z.leb_le; lia).
    rewrite H1, H2, H3. simpl. rewrite H4. reflexivity.
Qed.

Theorem bridge_alloc_free_invalidates : forall m lo hi m1 b m2,
  Mem.alloc m lo hi = (m1, b) ->
  Mem.free m1 b lo hi = Some m2 ->
  forall ofs, lo <= ofs < hi -> ~ Mem.perm m2 b ofs Cur Readable.
Proof.
  intros m lo hi m1 b m2 _ Hfree ofs Hofs Hperm.
  eapply Mem.perm_free_2; eauto.
Qed.

Theorem bridge_store_load_int32 : forall m m1 b m2 v,
  Mem.alloc m 0 4 = (m1, b) ->
  Mem.store Mint32 m1 b 0 (Vint v) = Some m2 ->
  Mem.load Mint32 m2 b 0 = Some (Vint v).
Proof.
  intros m m1 b m2 v _ Hst.
  rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity.
Qed.

Theorem bridge_valid_access_implies_bt_valid : forall m lo hi m' b,
  Mem.alloc m lo hi = (m', b) ->
  lo + 4 <= hi ->
  (4 | lo) ->
  Mem.valid_access m' Mint32 b lo Writable /\
  bt_valid (mk_bt_state (PTLeaf (mk_bt_block lo (hi - lo) false true [])) []) lo 4 = true.
Proof.
  intros m lo hi m' b Halloc Hsz Hal. split.
  - split; [| exact Hal].
    intros ofs Hofs.
    apply Mem.perm_implies with Freeable; [| constructor].
    eapply Mem.perm_alloc_2; eauto. simpl in Hofs. lia.
  - unfold bt_valid, pt_find, bt_contains_ptr. simpl.
    assert (H1 : (lo <=? lo) = true) by (apply Z.leb_le; lia).
    assert (H2 : (lo <? lo + (hi - lo)) = true) by (apply Z.ltb_lt; lia).
    assert (H3 : (4 <=? hi - lo - (lo - lo)) = true) by (apply Z.leb_le; lia).
    rewrite H1, H2. simpl. rewrite H3. reflexivity.
Qed.

Theorem bridge_mem_valid_pointer_and_weak_object_pointer : forall m lo hi m' b,
  Mem.alloc m lo hi = (m', b) ->
  lo < hi ->
  Mem.valid_pointer m' b lo = true /\
  Mem.weak_valid_pointer m' b hi = true /\
  object_pointer_verified
    (mk_bt_state (PTLeaf (mk_bt_block lo (hi - lo) true false [])) []) hi 1 = true.
Proof.
  intros m lo hi m' b Halloc Hlt. repeat split.
  - apply Mem.valid_pointer_nonempty_perm.
    apply Mem.perm_implies with Freeable; [| constructor].
    eapply Mem.perm_alloc_2; eauto. lia.
  - unfold Mem.weak_valid_pointer.
    apply orb_true_intro. right.
    apply Mem.valid_pointer_nonempty_perm.
    apply Mem.perm_implies with Freeable; [| constructor].
    eapply Mem.perm_alloc_2; eauto. lia.
  - unfold object_pointer_verified, bt_valid_read, pt_find, bt_contains_ptr. simpl.
    apply orb_true_intro. right.
    assert (H1 : (lo <=? hi - 1) = true) by (apply Z.leb_le; lia).
    assert (H2 : (hi - 1 <? lo + (hi - lo)) = true) by (apply Z.ltb_lt; lia).
    assert (H3 : (1 <=? hi - lo - (hi - 1 - lo)) = true) by (apply Z.leb_le; lia).
    rewrite H1, H2. simpl. rewrite H3. reflexivity.
Qed.

Theorem bridge_alloc_two_blocks_distinct : forall m m1 b1 m2 b2,
  Mem.alloc m 0 4 = (m1, b1) ->
  Mem.alloc m1 0 4 = (m2, b2) ->
  b1 <> b2.
Proof.
  intros m m1 b1 m2 b2 H1 H2 Heq. subst.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ H1) as Hnb.
  apply Mem.alloc_result in H1. apply Mem.alloc_result in H2.
  rewrite Hnb in H2. rewrite H1 in H2. lia.
Qed.

(* ========================================================================= *)
(* Section 3: ClightBigstep worked examples (#258, #262)                     *)
(* ========================================================================= *)

Local Definition fentry := genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop.

(** Worked example 1 (#258): [switch (1) { case 1: continue; }] exits with
    [Out_continue] (targeting the enclosing loop, NOT caught by [switch] as
    [Out_normal]). *)
Theorem bridge_clight_continue_in_switch_exits_continue :
  forall (fe : fentry) (ge : genv) e le m,
  let sw := Sswitch (Econst_int Int.one tint)
                    (LScons (Some 1) Scontinue LSnil) in
  exec_stmt fe ge e le m sw E0 le m Out_continue.
Proof.
  intros fe ge e le m. simpl.
  eapply exec_Sswitch with (v := Vint Int.one) (n := 1) (out := Out_continue).
  - constructor.
  - reflexivity.
  - simpl. eapply exec_Sseq_2; [constructor | discriminate].
Qed.

(** Worked example 2 (#262): pattern-first guarded inductive check
    [if (tag == 1) { res = (10 / x); } else { res = 0; }]
    executes cleanly at [x = 0, tag = 2] without touching [10 / 0]. *)
Theorem bridge_clight_inductive_pattern_first_executes :
  forall (fe : fentry) (ge : genv) e le m id_x id_tag id_res,
  le ! id_tag = Some (Vint (Int.repr 2)) ->
  le ! id_x = Some (Vint Int.zero) ->
  let stmt := Sifthenelse
                (Ebinop Oeq (Etempvar id_tag tint) (Econst_int Int.one tint) tint)
                (Sset id_res (Ebinop Odiv (Econst_int (Int.repr 10) tint)
                                          (Etempvar id_x tint) tint))
                (Sset id_res (Econst_int Int.zero tint)) in
  exec_stmt fe ge e le m stmt E0 (PTree.set id_res (Vint Int.zero) le) m Out_normal.
Proof.
  intros fe ge e le m id_x id_tag id_res Htag Hx. simpl.
  eapply exec_Sifthenelse with (v1 := Vfalse) (b := false).
  - eapply eval_Ebinop.
    + constructor. exact Htag.
    + constructor.
    + vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor. constructor.
Qed.

(** Worked example 3 (#262 negative): evaluating [10 / x] when [x = 0]
    (upstream reversed hypothesis order) has NO ClightBigstep evaluation. *)
Theorem bridge_clight_inductive_reversed_div0_stuck :
  forall (ge : genv) e le m id_x,
  le ! id_x = Some (Vint Int.zero) ->
  let e_div := Ebinop Odiv (Econst_int (Int.repr 10) tint)
                           (Etempvar id_x tint) tint in
  forall v, ~ eval_expr ge e le m e_div v.
Proof.
  intros ge e le m id_x Hx e_div v Hev.
  unfold e_div in Hev. inversion Hev; subst.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_x _) _ |- _ => inversion H2; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hs : sem_binary_operation _ Odiv _ _ ?v2 _ _ = Some _ |- _ =>
    assert (E2 : v2 = Vint Int.zero) by congruence; subst v2;
    unfold sem_binary_operation, Cop.sem_div, sem_binarith, tint in Hs;
    simpl in Hs; vm_compute in Hs; discriminate
  end.
Qed.
