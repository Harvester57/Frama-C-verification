(** * CertifiedEvaMemSound: Direct CompCert 3.18 `Memory.Mem` load/store
      validity, scalarized field-slot preservation, and branch-refinement
      soundness proofs for `CertifiedEvaChecker`. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Events Memory Memdata.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaBinopSound CertifiedEvaExprSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Interval branch refinement for <, <=, >, >=, ==, !=                    *)
(* ========================================================================= *)

Definition refine_lt_true (v : abs_val) (bound : Z) : abs_val :=
  match v with
  | AVInt lo hi =>
      let hi' := Z.min hi (bound - 1) in
      if Z.leb lo hi' then AVInt lo hi' else AVBot
  | AVUInt lo hi =>
      let hi' := Z.min hi (bound - 1) in
      if Z.leb lo hi' then AVUInt lo hi' else AVBot
  | AVI64 lo hi =>
      let hi' := Z.min hi (bound - 1) in
      if Z.leb lo hi' then AVI64 lo hi' else AVBot
  | AVU64 lo hi =>
      let hi' := Z.min hi (bound - 1) in
      if Z.leb lo hi' then AVU64 lo hi' else AVBot
  | _ => v
  end.

Definition refine_lt_false (v : abs_val) (bound : Z) : abs_val :=
  match v with
  | AVInt lo hi =>
      let lo' := Z.max lo bound in
      if Z.leb lo' hi then AVInt lo' hi else AVBot
  | AVUInt lo hi =>
      let lo' := Z.max lo bound in
      if Z.leb lo' hi then AVUInt lo' hi else AVBot
  | AVI64 lo hi =>
      let lo' := Z.max lo bound in
      if Z.leb lo' hi then AVI64 lo' hi else AVBot
  | AVU64 lo hi =>
      let lo' := Z.max lo bound in
      if Z.leb lo' hi then AVU64 lo' hi else AVBot
  | _ => v
  end.

Definition negate_cmp_op (op : bbinop) : bbinop :=
  match op with
  | BEq => BNe
  | BNe => BEq
  | BLt => BGe
  | BLe => BGt
  | BGt => BLe
  | BGe => BLt
  | _ => op
  end.

Definition flip_cmp_op (op : bbinop) : bbinop :=
  match op with
  | BEq => BEq
  | BNe => BNe
  | BLt => BGt
  | BLe => BGe
  | BGt => BLt
  | BGe => BLe
  | _ => op
  end.

Definition refine_itv_cmp (op : bbinop) (l1 h1 l2 h2 : Z) : option (Z * Z) :=
  match op with
  | BLt =>
      let h1' := Z.min h1 (h2 - 1) in
      if Z.leb l1 h1' then Some (l1, h1') else None
  | BLe =>
      let h1' := Z.min h1 h2 in
      if Z.leb l1 h1' then Some (l1, h1') else None
  | BGt =>
      let l1' := Z.max l1 (l2 + 1) in
      if Z.leb l1' h1 then Some (l1', h1) else None
  | BGe =>
      let l1' := Z.max l1 l2 in
      if Z.leb l1' h1 then Some (l1', h1) else None
  | BEq =>
      let l1' := Z.max l1 l2 in
      let h1' := Z.min h1 h2 in
      if Z.leb l1' h1' then Some (l1', h1') else None
  | BNe =>
      if Z.eqb l2 h2 then
        if Z.eqb l1 l2 && Z.eqb h1 l2 then None
        else if Z.eqb l1 l2 then Some (l1 + 1, h1)
        else if Z.eqb h1 l2 then Some (l1, h1 - 1)
        else Some (l1, h1)
      else Some (l1, h1)
  | _ => Some (l1, h1)
  end.

Definition refine_av_cmp (op : bbinop) (v1 v2 : abs_val) : abs_val :=
  match v1, v2 with
  | AVBot, _ | _, AVBot => AVBot
  | AVInt l1 h1, AVInt l2 h2 =>
      match refine_itv_cmp op l1 h1 l2 h2 with
      | Some (l', h') => AVInt l' h'
      | None => AVBot
      end
  | AVUInt l1 h1, AVUInt l2 h2 =>
      match refine_itv_cmp op l1 h1 l2 h2 with
      | Some (l', h') => AVUInt l' h'
      | None => AVBot
      end
  | AVI64 l1 h1, AVI64 l2 h2 =>
      match refine_itv_cmp op l1 h1 l2 h2 with
      | Some (l', h') => AVI64 l' h'
      | None => AVBot
      end
  | AVU64 l1 h1, AVU64 l2 h2 =>
      match refine_itv_cmp op l1 h1 l2 h2 with
      | Some (l', h') => AVU64 l' h'
      | None => AVBot
      end
  | _, _ => v1
  end.

Definition refine_env_cmp (ae : abs_env) (op : bbinop) (lhs rhs : clight_expr) : abs_env :=
  let v1 := abs_eval_expr ae lhs in
  let v2 := abs_eval_expr ae rhs in
  let ae1 :=
    match lhs with
    | KETemp tid _ =>
        if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp op v1 v2) else ae
    | _ => ae
    end in
  match rhs with
  | KETemp tid _ =>
      if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp (flip_cmp_op op) v2 v1) else ae1
  | _ => ae1
  end.

(* ========================================================================= *)
(* 2. Pointer alignment, scalarized memory slots, and CompCert Mem validity  *)
(* ========================================================================= *)

Record mem_slot_inv : Type := mk_mem_slot {
  ms_base : Z;
  ms_off : Z;
  ms_ty : btype;
  ms_av : abs_val;
}.

Record callee_summary : Type := mk_callee_summary {
  cs_id : Z;
  cs_arg_reqs : list abs_val;
  cs_ret_av : option abs_val;
  cs_preserves_slots : bool;
}.

Definition is_supported_mem_btype (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false => true
  | _ => false
  end.

Definition av_of_loaded_btype (t : btype) : abs_val :=
  match t with
  | BTint BIBool _ false => AVUInt 0 1
  | BTint BI8 BSigned false => AVInt i8_min i8_max
  | BTint BI8 BUnsigned false => AVUInt 0 u8_max
  | BTint BI16 BSigned false => AVInt i16_min i16_max
  | BTint BI16 BUnsigned false => AVUInt 0 u16_max
  | BTint BI32 BSigned false => AVInt i32_min i32_max
  | BTint BI32 BUnsigned false => AVUInt 0 u32_max
  | BTlong BSigned false => AVI64 i64_min i64_max
  | BTlong BUnsigned false => AVU64 0 u64_max
  | _ => AVTop
  end.

Definition abs_ptr_aligned_ok (av : abs_val) (elem_size elem_align : Z) : bool :=
  match av with
  | AVBot => true
  | AVPtr _ ol oh sz =>
      Z.ltb 0 elem_size && Z.ltb 0 elem_align &&
      Z.leb 0 ol && Z.leb ol oh && Z.leb (oh + elem_size) sz &&
      (Z.eqb elem_align 1 || (Z.eqb ol oh && Z.eqb (Z.modulo ol elem_align) 0))
  | AVPtrBound ol oh rem al =>
      Z.ltb 0 elem_size && Z.ltb 0 elem_align &&
      Z.leb 0 ol && Z.leb ol oh && Z.leb elem_size rem &&
      Z.ltb 0 al && Z.eqb (Z.modulo al elem_align) 0
  | _ => false
  end.

Definition abs_ptr_expr_aligned_ok (ae : abs_env) (ptr : clight_expr)
  (elem_size elem_align : Z) : bool :=
  if abs_ptr_aligned_ok (abs_eval_expr ae ptr) elem_size elem_align then true
  else
    match ptr with
    | KEBinop op base _ (BTpointer et false) =>
        (match op with BAdd | BSub => true | _ => false end) &&
        Z.ltb 0 elem_size && Z.ltb 0 elem_align &&
        Z.eqb (Z.modulo (btype_elem_size et) elem_align) 0 &&
        abs_ptr_deref_safe (abs_eval_expr ae ptr) elem_size &&
        match abs_eval_expr ae base with
        | AVBot => true
        | AVPtr _ ol0 oh0 _ =>
            Z.eqb ol0 oh0 && Z.eqb (Z.modulo ol0 elem_align) 0
        | AVPtrBound _ _ _ al0 =>
            Z.ltb 0 al0 && Z.eqb (Z.modulo al0 elem_align) 0
        | _ => false
        end
    | _ => false
    end.

Fixpoint lookup_mem_slot (slots : list mem_slot_inv) (bid off : Z) (ty : btype)
  : option abs_val :=
  match slots with
  | nil => None
  | s :: tl =>
      if Z.eqb (ms_base s) bid && Z.eqb (ms_off s) off && btype_eqb (ms_ty s) ty then
        Some (ms_av s)
      else lookup_mem_slot tl bid off ty
  end.

Definition abs_load_result_av (slots : list mem_slot_inv) (ptr_av : abs_val)
  (elem_ty : btype) : abs_val :=
  match ptr_av with
  | AVBot => AVBot
  | AVPtr bid ol oh _ =>
      if Z.eqb ol oh then
        match lookup_mem_slot slots bid ol elem_ty with
        | Some sav => sav
        | None => av_of_loaded_btype elem_ty
        end
      else av_of_loaded_btype elem_ty
  | _ => av_of_loaded_btype elem_ty
  end.

Definition slot_preserved_by_store (ptr_av rhs_av : abs_val) (elem_ty : btype)
  (s : mem_slot_inv) : bool :=
  let esz := btype_elem_size elem_ty in
  let ssz := btype_elem_size (ms_ty s) in
  match ptr_av with
  | AVBot => true
  | AVPtr bid ol oh _ =>
      if negb (Z.eqb bid (ms_base s)) then true
      else if Z.leb (oh + esz) (ms_off s) || Z.leb (ms_off s + ssz) ol then true
      else
        Z.eqb ol oh && Z.eqb ol (ms_off s) &&
        btype_eqb elem_ty (ms_ty s) &&
        av_le rhs_av (ms_av s) &&
        av_le rhs_av (av_of_loaded_btype elem_ty)
  | _ => false
  end.

Definition slots_preserved_by_store (slots : list mem_slot_inv)
  (ptr_av rhs_av : abs_val) (elem_ty : btype) : bool :=
  forallb (slot_preserved_by_store ptr_av rhs_av elem_ty) slots.

Fixpoint lookup_callee_summary (callees : list callee_summary) (cid : Z)
  : option callee_summary :=
  match callees with
  | nil => None
  | c :: tl => if Z.eqb (cs_id c) cid then Some c else lookup_callee_summary tl cid
  end.


(* ========================================================================= *)
(* 4. Direct CompCert 3.18 Memory.Mem load/store & refinement proofs         *)
(* ========================================================================= *)

Definition mem_bounds_ok (bs : block -> Z) (m : mem) : Prop :=
  (forall b, bs b <= u64_max) /\
  (forall b ofs, 0 <= ofs < bs b -> Mem.perm m b ofs Cur Writable).

Definition mb_injective (mb : Z -> block * Z) : Prop :=
  forall id1 id2, fst (mb id1) = fst (mb id2) -> id1 = id2.

Definition mem_slots_ok (mb : Z -> block * Z) (bs : block -> Z)
  (slots : list mem_slot_inv) (m : mem) : Prop :=
  forall s, In s slots ->
    exists v,
      Mem.load (chunk_of_btype (ms_ty s)) m (fst (mb (ms_base s))) (ms_off s) = Some v /\
      gamma_val mb bs (ms_av s) v.

Lemma chunk_size_align_eq : forall ty,
  is_supported_mem_btype ty = true ->
  size_chunk (chunk_of_btype ty) = btype_elem_size ty /\
  align_chunk (chunk_of_btype ty) = btype_elem_align ty /\
  0 < btype_elem_size ty /\ 0 < btype_elem_align ty.
Proof.
  intros ty Hs.
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in *; try discriminate;
    destruct vol; try discriminate;
    [ destruct sz, sg | destruct sg ];
    unfold btype_elem_align, btype_elem_size, chunk_of_btype; simpl;
    try (change Archi.align_int64 with 8); lia.
Qed.

Lemma val_load_result_exact : forall ty mb bs av v,
  is_supported_mem_btype ty = true ->
  av_le av (av_of_loaded_btype ty) = true ->
  gamma_val mb bs av v ->
  Val.load_result (chunk_of_btype ty) v = v.
Proof.
  intros ty mb bs av v Hsup Hle Hg.
  pose proof (av_le_sound mb bs av (av_of_loaded_btype ty) v Hle Hg) as Hgl.
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in *; try discriminate;
    destruct vol; try discriminate;
    [ destruct sz, sg | destruct sg ]; simpl in *;
    destruct Hgl as [n [-> Hn]]; simpl;
    unfold i8_min, i8_max, u8_max, i16_min, i16_max, u16_max in *;
    try reflexivity.
  - (* BI8 BSigned *)
    f_equal. rewrite <- (Int.repr_signed (Int.sign_ext 8 n)).
    rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia).
    apply Int.repr_signed.
  - (* BI8 BUnsigned *)
    f_equal. rewrite <- (Int.repr_unsigned (Int.zero_ext 8 n)).
    rewrite int_zero_ext_small by (change Int.zwordsize with 32; change (2 ^ 8) with 256; lia).
    apply Int.repr_unsigned.
  - (* BI16 BSigned *)
    f_equal. rewrite <- (Int.repr_signed (Int.sign_ext 16 n)).
    rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia).
    apply Int.repr_signed.
  - (* BI16 BUnsigned *)
    f_equal. rewrite <- (Int.repr_unsigned (Int.zero_ext 16 n)).
    rewrite int_zero_ext_small by (change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia).
    apply Int.repr_unsigned.
  - (* BIBool BSigned *)
    unfold Val.norm_bool.
    destruct (Int.eq n Int.zero) eqn:Ez.
    + pose proof (Int.eq_spec n Int.zero) as Hs; rewrite Ez in Hs; subst; reflexivity.
    + destruct (Int.eq n Int.one) eqn:Eo.
      * pose proof (Int.eq_spec n Int.one) as Hs; rewrite Eo in Hs; subst; reflexivity.
      * assert (Hu : Int.unsigned n = 0 \/ Int.unsigned n = 1) by lia.
        destruct Hu as [Hu|Hu];
          [ assert (n = Int.zero) by (rewrite <- (Int.repr_unsigned n), Hu; reflexivity); subst;
            rewrite Int.eq_true in Ez; discriminate
          | assert (n = Int.one) by (rewrite <- (Int.repr_unsigned n), Hu; reflexivity); subst;
            rewrite Int.eq_true in Eo; discriminate ].
  - (* BIBool BUnsigned *)
    unfold Val.norm_bool.
    destruct (Int.eq n Int.zero) eqn:Ez.
    + pose proof (Int.eq_spec n Int.zero) as Hs; rewrite Ez in Hs; subst; reflexivity.
    + destruct (Int.eq n Int.one) eqn:Eo.
      * pose proof (Int.eq_spec n Int.one) as Hs; rewrite Eo in Hs; subst; reflexivity.
      * assert (Hu : Int.unsigned n = 0 \/ Int.unsigned n = 1) by lia.
        destruct Hu as [Hu|Hu];
          [ assert (n = Int.zero) by (rewrite <- (Int.repr_unsigned n), Hu; reflexivity); subst;
            rewrite Int.eq_true in Ez; discriminate
          | assert (n = Int.one) by (rewrite <- (Int.repr_unsigned n), Hu; reflexivity); subst;
            rewrite Int.eq_true in Eo; discriminate ].
Qed.

Definition val_is_nonptr_defined (v : val) : Prop :=
  match v with
  | Vundef | Vptr _ _ => False
  | _ => True
  end.

Lemma mem_load_typed_bounds : forall ty m b ofs v mb bs,
  is_supported_mem_btype ty = true ->
  Mem.load (chunk_of_btype ty) m b ofs = Some v ->
  val_is_nonptr_defined v ->
  gamma_val mb bs (av_of_loaded_btype ty) v.
Proof.
  intros ty m b ofs v mb bs Hsup Hload Hnu.
  pose proof (Mem.load_type m (chunk_of_btype ty) b ofs v Hload) as Hty.
  pose proof (Mem.load_cast m (chunk_of_btype ty) b ofs v Hload) as Hcst.
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in *; try discriminate;
    destruct vol; try discriminate;
    [ destruct sz, sg | destruct sg ];
    destruct v; simpl in *; try contradiction; try discriminate;
    unfold i8_min, i8_max, u8_max, i16_min, i16_max, u16_max,
           i32_min, i32_max, u32_max, i64_min, i64_max, u64_max in *;
    eexists; split; try reflexivity.
  - (* BI8 BSigned *)
    injection Hcst as Heq. rewrite Heq.
    pose proof (Int.sign_ext_range 8 i ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
    rewrite two_p_equiv in H1, H2 by lia. change (2 ^ (8 - 1)) with 128 in H1, H2. lia.
  - (* BI8 BUnsigned *)
    injection Hcst as Heq. rewrite Heq.
    pose proof (int_zero_ext_range 8 i ltac:(change Int.zwordsize with 32; lia)) as Hr.
    change (2 ^ 8) with 256 in Hr. lia.
  - (* BI16 BSigned *)
    injection Hcst as Heq. rewrite Heq.
    pose proof (Int.sign_ext_range 16 i ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
    rewrite two_p_equiv in H1, H2 by lia. change (2 ^ (16 - 1)) with 32768 in H1, H2. lia.
  - (* BI16 BUnsigned *)
    injection Hcst as Heq. rewrite Heq.
    pose proof (int_zero_ext_range 16 i ltac:(change Int.zwordsize with 32; lia)) as Hr.
    change (2 ^ 16) with 65536 in Hr. lia.
  - (* BI32 BSigned *)
    pose proof (Int.signed_range i).
    change Int.min_signed with (-2147483648) in H.
    change Int.max_signed with 2147483647 in H. lia.
  - (* BI32 BUnsigned *)
    pose proof (Int.unsigned_range i).
    change Int.modulus with 4294967296 in H. lia.
  - (* BIBool BSigned *)
    unfold Val.norm_bool, Val.is_bool in Hcst.
    destruct (Val.eq (Vint i) Vtrue) as [Heq|Hne]; [inversion Heq; subst; change (Int.unsigned Int.one) with 1; lia |].
    destruct (Val.eq (Vint i) Vfalse) as [Heq|Hne2]; [inversion Heq; subst; change (Int.unsigned Int.zero) with 0; lia | discriminate].
  - (* BIBool BUnsigned *)
    unfold Val.norm_bool, Val.is_bool in Hcst.
    destruct (Val.eq (Vint i) Vtrue) as [Heq|Hne]; [inversion Heq; subst; change (Int.unsigned Int.one) with 1; lia |].
    destruct (Val.eq (Vint i) Vfalse) as [Heq|Hne2]; [inversion Heq; subst; change (Int.unsigned Int.zero) with 0; lia | discriminate].
  - (* BTlong BSigned *)
    pose proof (Int64.signed_range i).
    change Int64.min_signed with (-9223372036854775808) in H.
    change Int64.max_signed with 9223372036854775807 in H. lia.
  - (* BTlong BUnsigned *)
    pose proof (Int64.unsigned_range i).
    change Int64.modulus with 18446744073709551616 in H. lia.
Qed.

Lemma abs_ptr_aligned_valid_access : forall mb bs m av ty v,
  mem_bounds_ok bs m ->
  is_supported_mem_btype ty = true ->
  abs_ptr_aligned_ok av (btype_elem_size ty) (btype_elem_align ty) = true ->
  gamma_val mb bs av v ->
  exists b ofs,
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Readable.
Proof.
  intros mb bs m av ty v [Hbsmax Hperm] Hsup Hal Hg.
  pose proof (chunk_size_align_eq ty Hsup) as [Hsz [Halg [Hszp Halgp]]].
  destruct av as [| | | | |bid ol oh sz|ol oh rem al|]; simpl in *; try contradiction; try discriminate.
  - (* AVPtr *)
    repeat rewrite andb_true_iff in Hal.
    destruct Hal as [[[[[_ _] Hz] Hoh] Hhi] Hali].
    apply Z.leb_le in Hz; apply Z.leb_le in Hoh; apply Z.leb_le in Hhi.
    destruct Hg as [ofs [-> [Hszb [Hbs Hro]]]].
    exists (fst (mb bid)), ofs.
    assert (Hdiv : (align_chunk (chunk_of_btype ty) | Ptrofs.unsigned ofs)).
    { rewrite Halg. apply orb_true_iff in Hali; destruct Hali as [H1|H2].
      - apply Z.eqb_eq in H1; rewrite H1; apply Z.divide_1_l.
      - apply andb_true_iff in H2; destruct H2 as [Heq Hmod].
        apply Z.eqb_eq in Heq; apply Z.eqb_eq in Hmod.
        replace (Ptrofs.unsigned ofs) with ol by lia.
        apply Z.mod_divide; [lia | exact Hmod]. }
    assert (Hrpw : Mem.range_perm m (fst (mb bid)) (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Writable).
    { unfold Mem.range_perm. intros o Ho. apply Hperm. rewrite Hbs, Hsz in *. lia. }
    assert (Hrpr : Mem.range_perm m (fst (mb bid)) (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Readable).
    { unfold Mem.range_perm. intros o Ho. eapply Mem.perm_implies; [apply Hrpw; exact Ho | constructor]. }
    split; [reflexivity | split; split; assumption].
  - (* AVPtrBound *)
    repeat rewrite andb_true_iff in Hal.
    destruct Hal as [[[[[[_ _] Hz] Hoh] Hrem] Halp] Hmod].
    apply Z.leb_le in Hz; apply Z.leb_le in Hoh; apply Z.leb_le in Hrem;
    apply Z.ltb_lt in Halp; apply Z.eqb_eq in Hmod.
    destruct Hg as [b [ofs [-> [H0 [Hro [Hremb [Halb Hdivb]]]]]]].
    exists b, ofs.
    assert (Hdiv : (align_chunk (chunk_of_btype ty) | Ptrofs.unsigned ofs)).
    { rewrite Halg. eapply Z.divide_trans; [| exact Hdivb].
      apply Z.mod_divide; [lia | exact Hmod]. }
    assert (Hrpw : Mem.range_perm m b (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Writable).
    { unfold Mem.range_perm. intros o Ho. apply Hperm. rewrite Hsz in *. lia. }
    assert (Hrpr : Mem.range_perm m b (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Readable).
    { unfold Mem.range_perm. intros o Ho. eapply Mem.perm_implies; [apply Hrpw; exact Ho | constructor]. }
    split; [reflexivity | split; split; assumption].
Qed.

Lemma abs_ptr_expr_aligned_valid_access : forall ge e le m mb bs ae ptr ty v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  is_supported_mem_btype ty = true ->
  abs_expr_ub_free ae ptr = true ->
  abs_ptr_expr_aligned_ok ae ptr (btype_elem_size ty) (btype_elem_align ty) = true ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs,
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Readable.
Proof.
  intros ge e le m mb bs ae ptr ty v Hmok Hge Hsup Hub Hal Hev.
  destruct Hmok as [Hbsmax Hperm].
  pose proof (abs_eval_expr_sound ge e le m mb bs ae ptr v Hbsmax Hge Hub Hev) as Hgv.
  unfold abs_ptr_expr_aligned_ok in Hal.
  destruct (abs_ptr_aligned_ok (abs_eval_expr ae ptr) (btype_elem_size ty) (btype_elem_align ty)) eqn:Ea.
  - eapply abs_ptr_aligned_valid_access; eauto. split; assumption.
  - destruct ptr; try discriminate.
    destruct ty0 as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    repeat rewrite andb_true_iff in Hal.
    destruct Hal as [[[[[Hop Hszp] Halgp] Hmod] Hdsafe] Hbase].
    apply Z.ltb_lt in Hszp; apply Z.ltb_lt in Halgp; apply Z.eqb_eq in Hmod.
    pose proof (chunk_size_align_eq ty Hsup) as [Hsz_eq [Halg_eq _]].
    (* Extract concrete pointer & alignment from base +/- idx * esz *)
    inversion Hev; subst;
      try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr1) ?vp,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr2) ?vi,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        rename Hev1 into Hev_b; rename Hev2 into Hev_i; rename Hsem into Hsem_p
    end.
    rewrite !to_clight_expr_typeof in Hsem_p.
    cbn [abs_expr_ub_free] in Hub.
    repeat rewrite andb_true_iff in Hub.
    destruct Hub as [[[[Ht1 Ht2] Hub1] Hub2] Hpa].
    apply btype_eqb_eq in Ht1. rewrite Ht1 in Hsem_p.
    pose proof (abs_eval_expr_sound ge e le m mb bs ae ptr1 _ Hbsmax Hge Hub1 Hev_b) as Hgb.
    pose proof (abs_eval_expr_sound ge e le m mb bs ae ptr2 _ Hbsmax Hge Hub2 Hev_i) as Hgi.
    pose proof (abs_expr_ub_free_matches_btype ae ptr2 Hub2) as Hmi.
    assert (Hesz : 0 < btype_elem_size et).
    { unfold abs_ptr_arith_ub_free in Hpa.
      destruct (Z.ltb 0 (btype_elem_size et)) eqn:Ee; [apply Z.ltb_lt; exact Ee | discriminate]. }
    pose proof (ctype_sizeof_elem_eq ge et Hesz) as Heszeq.
    (* First get valid range from Hdsafe + Hgv *)
    assert (Hrange : exists b ofs,
      v = Vptr b ofs /\ 0 <= Ptrofs.unsigned ofs /\
      Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty) <= bs b).
    { destruct (abs_eval_expr ae (KEBinop op ptr1 ptr2 (BTpointer et false))) as [| | | | |bid ol oh sz|ol oh rem al|];
        simpl in *; try contradiction; try discriminate.
      - repeat rewrite andb_true_iff in Hdsafe; destruct Hdsafe as [[[H1 H2] H3] H4].
        apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H4.
        destruct Hgv as [ofs [-> [_ [Hbs Hro]]]]. exists (fst (mb bid)), ofs. rewrite Hbs, Hsz_eq.
        split; [reflexivity | split; lia].
      - repeat rewrite andb_true_iff in Hdsafe; destruct Hdsafe as [[[[[_ H2] H3] H4] _] _].
        apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H4.
        destruct Hgv as [b [ofs [-> [_ [Hro [Hrem _]]]]]]. exists b, ofs. rewrite Hsz_eq.
        split; [reflexivity | split; lia]. }
    destruct Hrange as [b [ofs [Hv_eq [Hofs0 Hofshi]]]].
    exists b, ofs.
    assert (Hrpw : Mem.range_perm m b (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Writable).
    { unfold Mem.range_perm. intros o Ho. apply Hperm. lia. }
    assert (Hrpr : Mem.range_perm m b (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Readable).
    { unfold Mem.range_perm. intros o Ho. eapply Mem.perm_implies; [apply Hrpw; exact Ho | constructor]. }
    (* Prove alignment (btype_elem_align ty | Ptrofs.unsigned ofs) *)
    assert (Hdiv_ofs : (align_chunk (chunk_of_btype ty) | Ptrofs.unsigned ofs)).
    { rewrite Halg_eq.
      assert (Hbase_div : exists b0 ofs0,
        (btype_elem_align ty | Ptrofs.unsigned ofs0) /\
        match abs_eval_expr ae ptr1 with
        | AVPtr bid _ _ _ => b0 = fst (mb bid)
        | _ => True
        end /\
        (match op with
         | BAdd => exists idx, Ptrofs.unsigned ofs = Ptrofs.unsigned ofs0 + idx * btype_elem_size et
         | BSub => exists idx, Ptrofs.unsigned ofs = Ptrofs.unsigned ofs0 - idx * btype_elem_size et
         | _ => False
         end)).
      { assert (Hity : clight_typeof ptr2 = BTint BI32 BSigned false \/
                       clight_typeof ptr2 = BTint BI32 BUnsigned false \/
                       clight_typeof ptr2 = BTlong BSigned false \/
                       clight_typeof ptr2 = BTlong BUnsigned false).
        { repeat rewrite orb_true_iff in Ht2.
          destruct Ht2 as [[[E|E]|E]|E]; apply btype_eqb_eq in E; auto. }
        unfold abs_ptr_arith_ub_free in Hpa.
        rewrite (proj2 (Z.ltb_lt 0 _) Hesz) in Hpa; simpl in Hpa.
        destruct (abs_eval_expr ae ptr1) as [| | | | |bid ol0 oh0 sz0|ol0 oh0 rem0 al0|];
          simpl in Hbase, Hgb, Hpa; try contradiction; try discriminate;
          destruct (abs_eval_expr ae ptr2) as [|l2 h2|l2 h2|l2 h2|l2 h2| | |];
          simpl in Hgi, Hpa; try contradiction; try discriminate;
          destruct Hity as [Ety | [Ety | [Ety | Ety]]]; rewrite Ety in Hsem_p, Hmi;
          simpl in Hmi; try contradiction;
          destruct op; try discriminate;
          repeat rewrite andb_true_iff in Hpa;
          repeat match goal with H : _ /\ _ |- _ => destruct H end;
          repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
          repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end;
          destruct Hgi as [n [-> Hrn]];
          pose proof (mul_pos_bounds l2 _ h2 (btype_elem_size et) Hrn Hesz) as Hmul;
          lazymatch type of Hgb with
          | exists _ : ptrofs, _ =>
              apply andb_true_iff in Hbase; destruct Hbase as [Hbase_eq Hbase_mod];
              apply Z.eqb_eq in Hbase_eq; apply Z.eqb_eq in Hbase_mod;
              destruct Hgb as [ofs0 [-> [_ [Hbs0 Hro0]]]];
              cbn [to_ctype to_intsize to_signedness to_attr] in Hsem_p;
              cbv [Cop.sem_binary_operation to_clight_binop Cop.sem_add Cop.sem_sub
                   Cop.classify_add Cop.classify_sub Ctypes.typeconv Ctypes.remove_attributes
                   Ctypes.change_attributes Cop.sem_add_ptr_int Cop.sem_add_ptr_long Cop.ptrofs_of_int] in Hsem_p;
              change Archi.ptr64 with true in Hsem_p; cbv beta iota in Hsem_p;
              rewrite Heszeq, Hv_eq in Hsem_p; injection Hsem_p as <- <-;
              specialize (Hbsmax (fst (mb bid)));
              exists (fst (mb bid)), ofs0; repeat split;
              [ replace (Ptrofs.unsigned ofs0) with ol0 by lia; apply Z.mod_divide; [lia | exact Hbase_mod]
              | eexists;
                first [ rewrite ptrofs_add_signed_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_signed_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_unsigned_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_unsigned_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_i64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_i64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_u64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_u64_exact by (unfold u64_max in *; lia) ]; reflexivity ]
          | exists _ : block, _ =>
              apply andb_true_iff in Hbase; destruct Hbase as [Hal0p Hbase_mod];
              apply Z.ltb_lt in Hal0p; apply Z.eqb_eq in Hbase_mod;
              destruct Hgb as [b0 [ofs0 [-> [Hz0 [Hro0 [Hrem0 [Halb0 Hdiv0]]]]]]];
              cbn [to_ctype to_intsize to_signedness to_attr] in Hsem_p;
              cbv [Cop.sem_binary_operation to_clight_binop Cop.sem_add Cop.sem_sub
                   Cop.classify_add Cop.classify_sub Ctypes.typeconv Ctypes.remove_attributes
                   Ctypes.change_attributes Cop.sem_add_ptr_int Cop.sem_add_ptr_long Cop.ptrofs_of_int] in Hsem_p;
              change Archi.ptr64 with true in Hsem_p; cbv beta iota in Hsem_p;
              rewrite Heszeq, Hv_eq in Hsem_p; injection Hsem_p as <- <-;
              exists b0, ofs0; repeat split;
              [ eapply Z.divide_trans; [apply Z.mod_divide; [lia | exact Hbase_mod] | exact Hdiv0]
              | eexists;
                first [ rewrite ptrofs_add_signed_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_signed_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_unsigned_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_unsigned_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_i64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_i64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_add_u64_exact by (unfold u64_max in *; lia)
                      | rewrite ptrofs_sub_u64_exact by (unfold u64_max in *; lia) ]; reflexivity ]
          end. }
      destruct Hbase_div as [b0 [ofs0 [Hdiv0 [_ Hstep]]]].
      destruct op; try contradiction; destruct Hstep as [idx Heq]; rewrite Heq.
      - exact (proj1 (z_div_add_mul (btype_elem_align ty) (Ptrofs.unsigned ofs0) idx (btype_elem_size et) Halgp Hdiv0 Hmod)).
      - exact (proj2 (z_div_add_mul (btype_elem_align ty) (Ptrofs.unsigned ofs0) idx (btype_elem_size et) Halgp Hdiv0 Hmod)). }
    split; [exact Hv_eq | split; split; assumption].
Qed.

Theorem abs_load_valid_access : forall ge e le m mb bs ae ptr ty v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  is_supported_mem_btype ty = true ->
  abs_expr_ub_free ae ptr = true ->
  abs_ptr_expr_aligned_ok ae ptr (btype_elem_size ty) (btype_elem_align ty) = true ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs v_loaded,
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Readable /\
    Mem.load (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) = Some v_loaded.
Proof.
  intros ge e le m mb bs ae ptr ty v Hmok Hge Hsup Hub Hal Hev.
  destruct (abs_ptr_expr_aligned_valid_access ge e le m mb bs ae ptr ty v Hmok Hge Hsup Hub Hal Hev)
    as [b [ofs [Hv [_ Hvr]]]].
  destruct (Mem.valid_access_load m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Hvr) as [vl Hld].
  exists b, ofs, vl; split; [exact Hv | split; [exact Hvr | exact Hld]].
Qed.

Theorem abs_store_valid_access : forall ge e le m mb bs ae ptr ty v v_wr,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  is_supported_mem_btype ty = true ->
  abs_expr_ub_free ae ptr = true ->
  abs_ptr_expr_aligned_ok ae ptr (btype_elem_size ty) (btype_elem_align ty) = true ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs m',
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.store (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' /\
    mem_bounds_ok bs m'.
Proof.
  intros ge e le m mb bs ae ptr ty v v_wr Hmok Hge Hsup Hub Hal Hev.
  destruct (abs_ptr_expr_aligned_valid_access ge e le m mb bs ae ptr ty v Hmok Hge Hsup Hub Hal Hev)
    as [b [ofs [Hv [Hvw _]]]].
  destruct (Mem.valid_access_store m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) v_wr Hvw) as [m' Hst].
  exists b, ofs, m'; split; [exact Hv | split; [exact Hvw | split; [exact Hst | split]]].
  - destruct Hmok as [Hbm _]; exact Hbm.
  - intros b' o' Ho'. eapply Mem.perm_store_1; [exact Hst | destruct Hmok as [_ Hp]; apply Hp; exact Ho'].
Qed.

Lemma lookup_mem_slot_in : forall slots bid off ty sav,
  lookup_mem_slot slots bid off ty = Some sav ->
  In (mk_mem_slot bid off ty sav) slots.
Proof.
  induction slots as [|[b0 o0 t0 a0] tl IH]; intros bid off ty sav Hl; simpl in *; [discriminate|].
  destruct (Z.eqb b0 bid && Z.eqb o0 off && btype_eqb t0 ty) eqn:E.
  - injection Hl as <-. repeat rewrite andb_true_iff in E. destruct E as [[E1 E2] E3].
    apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply btype_eqb_eq in E3; subst. left; reflexivity.
  - right; apply IH; exact Hl.
Qed.

Theorem abs_store_preserves_slots : forall mb bs slots m m' ptr_av rhs_av ty b ofs v_wr,
  mb_injective mb ->
  is_supported_mem_btype ty = true ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  mem_slots_ok mb bs slots m ->
  gamma_val mb bs ptr_av (Vptr b ofs) ->
  gamma_val mb bs rhs_av v_wr ->
  slots_preserved_by_store slots ptr_av rhs_av ty = true ->
  Mem.store (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
  mem_slots_ok mb bs slots m'.
Proof.
  intros mb bs slots m m' ptr_av rhs_av ty b ofs v_wr Hinj Hsup Hssup Hms Hgp Hgr Hpres Hst s Hin.
  unfold slots_preserved_by_store in Hpres.
  rewrite forallb_forall in Hpres. specialize (Hpres s Hin).
  unfold slot_preserved_by_store in Hpres.
  destruct ptr_av as [| | | | |bid ol oh sz| |]; simpl in *; try contradiction; try discriminate.
  destruct Hgp as [ofs0 [Heqp [_ [_ Hro]]]]. injection Heqp as -> ->.
  destruct (negb (Z.eqb bid (ms_base s))) eqn:Ebid.
  - (* Disjoint base block -> Mem.load_store_other *)
    apply negb_true_iff, Z.eqb_neq in Ebid.
    destruct (Hms s Hin) as [v0 [Hld0 Hg0]].
    exists v0. split; [|exact Hg0].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hld0 |].
    left. intro Heqb. apply Ebid. apply Hinj. symmetry; exact Heqb.
  - apply negb_false_iff, Z.eqb_eq in Ebid.
    destruct (Z.leb (oh + btype_elem_size ty) (ms_off s) || Z.leb (ms_off s + btype_elem_size (ms_ty s)) ol) eqn:Edisj.
    + (* Disjoint offset range -> Mem.load_store_other *)
      destruct (Hms s Hin) as [v0 [Hld0 Hg0]].
      exists v0. split; [|exact Hg0].
      pose proof (chunk_size_align_eq ty Hsup) as [Hsz1 _].
      pose proof (chunk_size_align_eq (ms_ty s) (Hssup s Hin)) as [Hsz2 _].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hld0 |].
      apply orb_true_iff in Edisj; destruct Edisj as [E1|E2]; apply Z.leb_le in E1 || apply Z.leb_le in E2;
        [right; right; rewrite Hsz1; lia | right; left; rewrite Hsz2; lia].
    + (* Exact matching slot -> Mem.load_store_same *)
      repeat rewrite andb_true_iff in Hpres.
      destruct Hpres as [[[[Hoo Hof] Htyeq] Hle1] Hle2].
      apply Z.eqb_eq in Hoo; apply Z.eqb_eq in Hof; apply btype_eqb_eq in Htyeq.
      rewrite <- Ebid, <- Htyeq.
      replace (ms_off s) with (Ptrofs.unsigned ofs0) by lia.
      exists v_wr. split.
      * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). f_equal.
        eapply val_load_result_exact; eauto.
      * eapply av_le_sound; eauto.
Qed.

(* ========================================================================= *)
(* 5. Refinement soundness for CIBranchCmp & CIBranchBool                    *)
(* ========================================================================= *)

Lemma refine_itv_cmp_sound : forall op x y l1 h1 l2 h2,
  l1 <= x <= h1 -> l2 <= y <= h2 ->
  (match op with
   | BEq => x = y | BNe => x <> y | BLt => x < y | BLe => x <= y | BGt => x > y | BGe => x >= y
   | _ => True
   end) ->
  exists l' h', refine_itv_cmp op l1 h1 l2 h2 = Some (l', h') /\ l' <= x <= h'.
Proof.
  intros op x y l1 h1 l2 h2 Hx Hy Hcmp.
  destruct op; simpl; try (exists l1, h1; split; [reflexivity | exact Hx]).
  - destruct (Z.leb (Z.max l1 l2) (Z.min h1 h2)) eqn:E;
      [apply Z.leb_le in E; eexists _, _; split; [reflexivity | lia] | apply Z.leb_gt in E; lia].
  - destruct (Z.eqb l2 h2) eqn:Ee.
    + apply Z.eqb_eq in Ee.
      destruct (Z.eqb l1 l2 && Z.eqb h1 l2) eqn:E1.
      * apply andb_true_iff in E1; destruct E1 as [Ea Eb]; apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; lia.
      * destruct (Z.eqb l1 l2) eqn:El; [apply Z.eqb_eq in El; eexists _, _; split; [reflexivity | lia] |].
        destruct (Z.eqb h1 l2) eqn:Eh; [apply Z.eqb_eq in Eh; eexists _, _; split; [reflexivity | lia] |].
        eexists _, _; split; [reflexivity | lia].
    + eexists _, _; split; [reflexivity | lia].
  - destruct (Z.leb l1 (Z.min h1 (h2 - 1))) eqn:E;
      [apply Z.leb_le in E; eexists _, _; split; [reflexivity | lia] | apply Z.leb_gt in E; lia].
  - destruct (Z.leb (Z.max l1 (l2 + 1)) h1) eqn:E;
      [apply Z.leb_le in E; eexists _, _; split; [reflexivity | lia] | apply Z.leb_gt in E; lia].
  - destruct (Z.leb l1 (Z.min h1 h2)) eqn:E;
      [apply Z.leb_le in E; eexists _, _; split; [reflexivity | lia] | apply Z.leb_gt in E; lia].
  - destruct (Z.leb (Z.max l1 l2) h1) eqn:E;
      [apply Z.leb_le in E; eexists _, _; split; [reflexivity | lia] | apply Z.leb_gt in E; lia].
Qed.

Lemma gamma_env_refine_existing : forall mb bs ae le id av v,
  id > 0 ->
  gamma_env mb bs ae le ->
  Maps.PTree.get (pos_of_z id) le = Some v ->
  gamma_val mb bs av v ->
  gamma_env mb bs (ae_set ae id av) le.
Proof.
  intros mb bs ae le id av v Hpos Hg Hpt Hv k Hk Hnt.
  unfold ae_set in *; simpl in *.
  destruct (Z.eqb id k) eqn:E.
  - apply Z.eqb_eq in E; subst. exists v; split; assumption.
  - apply Hg; assumption.
Qed.

Lemma cmp_holds_val_i32s : forall op n1 n2,
  is_cmp_binop op = true ->
  forall b : bool,
  (match op with
   | BEq => Int.eq n1 n2
   | BNe => negb (Int.eq n1 n2)
   | BLt => Int.lt n1 n2
   | BGt => Int.lt n2 n1
   | BLe => negb (Int.lt n2 n1)
   | BGe => negb (Int.lt n1 n2)
   | _ => false
   end) = b ->
  let op' := if b then op else negate_cmp_op op in
  match op' with
  | BEq => Int.signed n1 = Int.signed n2
  | BNe => Int.signed n1 <> Int.signed n2
  | BLt => Int.signed n1 < Int.signed n2
  | BLe => Int.signed n1 <= Int.signed n2
  | BGt => Int.signed n1 > Int.signed n2
  | BGe => Int.signed n1 >= Int.signed n2
  | _ => True
  end.
Proof.
  intros op n1 n2 Hcmp b Hb. destruct op; try discriminate; destruct b; simpl in *;
    try (pose proof (Int.eq_spec n1 n2) as Hs);
    repeat match goal with
    | H : negb ?x = true |- _ => apply negb_true_iff in H
    | H : negb ?x = false |- _ => apply negb_false_iff in H
    end;
    try (rewrite Hb in Hs; try (subst; lia); intro Heq; apply Hs; rewrite <- (Int.repr_signed n1), <- (Int.repr_signed n2), Heq; reflexivity);
    unfold Int.lt in *;
    repeat match goal with H : (if zlt _ _ then true else false) = _ |- _ => destruct (zlt _ _); try discriminate; lia end.
Qed.

Lemma cmp_holds_val_u32 : forall op n1 n2,
  is_cmp_binop op = true ->
  forall b : bool,
  (match op with
   | BEq => Int.eq n1 n2
   | BNe => negb (Int.eq n1 n2)
   | BLt => Int.ltu n1 n2
   | BGt => Int.ltu n2 n1
   | BLe => negb (Int.ltu n2 n1)
   | BGe => negb (Int.ltu n1 n2)
   | _ => false
   end) = b ->
  let op' := if b then op else negate_cmp_op op in
  match op' with
  | BEq => Int.unsigned n1 = Int.unsigned n2
  | BNe => Int.unsigned n1 <> Int.unsigned n2
  | BLt => Int.unsigned n1 < Int.unsigned n2
  | BLe => Int.unsigned n1 <= Int.unsigned n2
  | BGt => Int.unsigned n1 > Int.unsigned n2
  | BGe => Int.unsigned n1 >= Int.unsigned n2
  | _ => True
  end.
Proof.
  intros op n1 n2 Hcmp b Hb. destruct op; try discriminate; destruct b; simpl in *;
    try (pose proof (Int.eq_spec n1 n2) as Hs);
    repeat match goal with
    | H : negb ?x = true |- _ => apply negb_true_iff in H
    | H : negb ?x = false |- _ => apply negb_false_iff in H
    end;
    try (rewrite Hb in Hs; try (subst; lia); intro Heq; apply Hs; rewrite <- (Int.repr_unsigned n1), <- (Int.repr_unsigned n2), Heq; reflexivity);
    unfold Int.ltu in *;
    repeat match goal with H : (if zlt _ _ then true else false) = _ |- _ => destruct (zlt _ _); try discriminate; lia end.
Qed.

Lemma cmp_holds_val_i64s : forall op n1 n2,
  is_cmp_binop op = true ->
  forall b : bool,
  (match op with
   | BEq => Int64.eq n1 n2
   | BNe => negb (Int64.eq n1 n2)
   | BLt => Int64.lt n1 n2
   | BGt => Int64.lt n2 n1
   | BLe => negb (Int64.lt n2 n1)
   | BGe => negb (Int64.lt n1 n2)
   | _ => false
   end) = b ->
  let op' := if b then op else negate_cmp_op op in
  match op' with
  | BEq => Int64.signed n1 = Int64.signed n2
  | BNe => Int64.signed n1 <> Int64.signed n2
  | BLt => Int64.signed n1 < Int64.signed n2
  | BLe => Int64.signed n1 <= Int64.signed n2
  | BGt => Int64.signed n1 > Int64.signed n2
  | BGe => Int64.signed n1 >= Int64.signed n2
  | _ => True
  end.
Proof.
  intros op n1 n2 Hcmp b Hb. destruct op; try discriminate; destruct b; simpl in *;
    try (pose proof (Int64.eq_spec n1 n2) as Hs);
    repeat match goal with
    | H : negb ?x = true |- _ => apply negb_true_iff in H
    | H : negb ?x = false |- _ => apply negb_false_iff in H
    end;
    try (rewrite Hb in Hs; try (subst; lia); intro Heq; apply Hs; rewrite <- (Int64.repr_signed n1), <- (Int64.repr_signed n2), Heq; reflexivity);
    unfold Int64.lt in *;
    repeat match goal with H : (if zlt _ _ then true else false) = _ |- _ => destruct (zlt _ _); try discriminate; lia end.
Qed.

Lemma cmp_holds_val_u64 : forall op n1 n2,
  is_cmp_binop op = true ->
  forall b : bool,
  (match op with
   | BEq => Int64.eq n1 n2
   | BNe => negb (Int64.eq n1 n2)
   | BLt => Int64.ltu n1 n2
   | BGt => Int64.ltu n2 n1
   | BLe => negb (Int64.ltu n2 n1)
   | BGe => negb (Int64.ltu n1 n2)
   | _ => false
   end) = b ->
  let op' := if b then op else negate_cmp_op op in
  match op' with
  | BEq => Int64.unsigned n1 = Int64.unsigned n2
  | BNe => Int64.unsigned n1 <> Int64.unsigned n2
  | BLt => Int64.unsigned n1 < Int64.unsigned n2
  | BLe => Int64.unsigned n1 <= Int64.unsigned n2
  | BGt => Int64.unsigned n1 > Int64.unsigned n2
  | BGe => Int64.unsigned n1 >= Int64.unsigned n2
  | _ => True
  end.
Proof.
  intros op n1 n2 Hcmp b Hb. destruct op; try discriminate; destruct b; simpl in *;
    try (pose proof (Int64.eq_spec n1 n2) as Hs);
    repeat match goal with
    | H : negb ?x = true |- _ => apply negb_true_iff in H
    | H : negb ?x = false |- _ => apply negb_false_iff in H
    end;
    try (rewrite Hb in Hs; try (subst; lia); intro Heq; apply Hs; rewrite <- (Int64.repr_unsigned n1), <- (Int64.repr_unsigned n2), Heq; reflexivity);
    unfold Int64.ltu in *;
    repeat match goal with H : (if zlt _ _ then true else false) = _ |- _ => destruct (zlt _ _); try discriminate; lia end.
Qed.

Lemma flip_cmp_sound : forall op x y,
  (match op with BEq => x = y | BNe => x <> y | BLt => x < y | BLe => x <= y | BGt => x > y | BGe => x >= y | _ => True end) ->
  (match flip_cmp_op op with BEq => y = x | BNe => y <> x | BLt => y < x | BLe => y <= x | BGt => y > x | BGe => y >= x | _ => True end).
Proof. intros op x y H; destruct op; simpl in *; try exact I; lia. Qed.

Lemma refine_av_cmp_sound_val : forall mb bs op av1 av2 v1 v2 b,
  is_cmp_binop op = true ->
  gamma_val mb bs av1 v1 ->
  gamma_val mb bs av2 v2 ->
  (match av1, av2, v1, v2 with
   | AVInt _ _, AVInt _ _, Vint n1, Vint n2 =>
       (match op with BEq => Int.eq n1 n2 | BNe => negb (Int.eq n1 n2)
        | BLt => Int.lt n1 n2 | BGt => Int.lt n2 n1 | BLe => negb (Int.lt n2 n1) | BGe => negb (Int.lt n1 n2) | _ => false end) = b
   | AVUInt _ _, AVUInt _ _, Vint n1, Vint n2 =>
       (match op with BEq => Int.eq n1 n2 | BNe => negb (Int.eq n1 n2)
        | BLt => Int.ltu n1 n2 | BGt => Int.ltu n2 n1 | BLe => negb (Int.ltu n2 n1) | BGe => negb (Int.ltu n1 n2) | _ => false end) = b
   | AVI64 _ _, AVI64 _ _, Vlong n1, Vlong n2 =>
       (match op with BEq => Int64.eq n1 n2 | BNe => negb (Int64.eq n1 n2)
        | BLt => Int64.lt n1 n2 | BGt => Int64.lt n2 n1 | BLe => negb (Int64.lt n2 n1) | BGe => negb (Int64.lt n1 n2) | _ => false end) = b
   | AVU64 _ _, AVU64 _ _, Vlong n1, Vlong n2 =>
       (match op with BEq => Int64.eq n1 n2 | BNe => negb (Int64.eq n1 n2)
        | BLt => Int64.ltu n1 n2 | BGt => Int64.ltu n2 n1 | BLe => negb (Int64.ltu n2 n1) | BGe => negb (Int64.ltu n1 n2) | _ => false end) = b
   | _, _, _, _ => True
   end) ->
  let op' := if b then op else negate_cmp_op op in
  gamma_val mb bs (refine_av_cmp op' av1 av2) v1 /\
  gamma_val mb bs (refine_av_cmp (flip_cmp_op op') av2 av1) v2.
Proof.
  intros mb bs op av1 av2 v1 v2 b Hcmp Hg1 Hg2 Hres.
  destruct av1 as [|l1 h1|l1 h1|l1 h1|l1 h1| | |];
    destruct av2 as [|l2 h2|l2 h2|l2 h2|l2 h2| | |];
    simpl in *; try contradiction; try (split; assumption);
    destruct Hg1 as [n1 [-> Hn1]]; destruct Hg2 as [n2 [-> Hn2]];
    [ pose proof (cmp_holds_val_i32s op n1 n2 Hcmp b Hres) as Hc
    | pose proof (cmp_holds_val_u32 op n1 n2 Hcmp b Hres) as Hc
    | pose proof (cmp_holds_val_i64s op n1 n2 Hcmp b Hres) as Hc
    | pose proof (cmp_holds_val_u64 op n1 n2 Hcmp b Hres) as Hc ];
    set (op' := if b then op else negate_cmp_op op) in *;
    (split;
     [ destruct (refine_itv_cmp_sound op' _ _ l1 h1 l2 h2 Hn1 Hn2 Hc) as [l' [h' [Hr Hb']]];
       rewrite Hr; exists n1; split; [reflexivity | exact Hb']
     | pose proof (flip_cmp_sound op' _ _ Hc) as Hc';
       destruct (refine_itv_cmp_sound (flip_cmp_op op') _ _ l2 h2 l1 h1 Hn2 Hn1 Hc') as [l' [h' [Hr Hb']]];
       rewrite Hr; exists n2; split; [reflexivity | exact Hb'] ]).
Qed.

