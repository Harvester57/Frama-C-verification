(** * TaintCompCertBridge: [Taint_core] against upstream CompCert 3.18 [ClightBigstep].

    Direct formal bridge linking [TaintVerified.{TaintTypes,TaintState,TaintDomain}]
    to upstream [coq-compcert.3.18] ([compcert.common.{Values,Memory,Globalenvs,Events}],
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}]), with zero manual
    CompCert mirrors.

    Contents:
    1. Byte-level memory correspondence ([mem_byte_view], [mem_same_perm],
       [clight_taint_state], [clight_taint_rel]) anchoring
       [TaintTypes.gamma_single_rel] directly to CompCert [Mem.mem] and Clight
       [temp_env], plus [Cop] operation invariance under [mem_same_perm].
    2. Expression, lvalue, and expression-list non-interference
       ([expr_untainted], [lval_untainted], [bridge_eval_expr_noninterference],
       [bridge_eval_exprlist_noninterference]) plus a link to
       [TaintDomain.ts_eval_deps_sound].
    3. Single-execution confinement ([clight_stmt_confined]) for divergent
       control-flow paths (tainted [Sifthenelse], tainted [Sloop], tainted
       indirect [Scall] / [eval_funcall]).
    4. Two-execution Clight big-step non-interference theorems over
       [ClightBigstep.exec_stmt] and [ClightBigstep.eval_funcall] covering
       [Sskip], [Sset], [Sassign] (strong and weak updates via
       [TaintDomain.ts_assign_aux]), [Ssequence], [Sifthenelse] (untainted
       lockstep vs tainted divergent branches via [TaintDomain.ts_assume]),
       [Sloop] (lockstep invariant preservation and confined tainted loops),
       and [Scall] / [eval_funcall] (untainted callee and tainted indirect
       callee via [TaintDomain.ts_start_call] and [TaintDomain.ts_finalize_call]).
    5. Concrete end-to-end worked Clight non-interference examples. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.x86_64 Require Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From HptmapVerified Require Import HptTree HptTreeOps HptSet.
From TaintVerified Require Import TaintTypes TaintState TaintDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert memory/environment correspondence                     *)
(** ========================================================================= *)

(** Byte-level view of a CompCert [Mem.mem] indexed by [(base_id, bit_offset)].
    Positive bases [b > 0] map to CompCert block [Z.to_pos b] and byte offset
    [p / 8]; non-positive bases (e.g. [NULL = 0]) have no block and map to
    [Undef]. *)
Definition mem_byte_view (m : Mem.mem) (b : base_id) (p : Z) : memval :=
  if 0 <? b then ZMap.get (p / 8) (PMap.get (Z.to_pos b) (Mem.mem_contents m))
  else Undef.

(** Permission equivalence between two CompCert memories.  Because
    [Cop.sem_unary_operation], [Cop.sem_binary_operation], [Cop.sem_cast],
    and [Cop.bool_val] inspect memory solely through [Mem.valid_pointer] and
    [Mem.weak_valid_pointer], [mem_same_perm] guarantees identical [Cop]
    semantics on equal values, and is automatically preserved by [Mem.store],
    [Mem.storebytes], and [Clight.assign_loc]. *)
Definition mem_same_perm (m1 m2 : Mem.mem) : Prop :=
  forall blk ofs k p, Mem.perm m1 blk ofs k p <-> Mem.perm m2 blk ofs k p.

Lemma mem_same_perm_refl : forall m, mem_same_perm m m.
Proof. intros m blk ofs k p. tauto. Qed.

Lemma mem_same_perm_sym : forall m1 m2, mem_same_perm m1 m2 -> mem_same_perm m2 m1.
Proof. intros m1 m2 H blk ofs k p. symmetry. apply H. Qed.

Lemma mem_same_perm_trans : forall m1 m2 m3,
  mem_same_perm m1 m2 -> mem_same_perm m2 m3 -> mem_same_perm m1 m3.
Proof. intros m1 m2 m3 H12 H23 blk ofs k p. rewrite (H12 blk ofs k p). apply H23. Qed.

Lemma mem_valid_pointer_same_perm : forall m1 m2 b ofs,
  mem_same_perm m1 m2 ->
  Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs.
Proof.
  intros m1 m2 b ofs Hp. unfold Mem.valid_pointer.
  destruct (Mem.perm_dec m1 b ofs Cur Nonempty) as [H1 | H1];
  destruct (Mem.perm_dec m2 b ofs Cur Nonempty) as [H2 | H2]; try reflexivity.
  - exfalso. apply H2. apply Hp. exact H1.
  - exfalso. apply H1. apply Hp. exact H2.
Qed.

Lemma mem_weak_valid_pointer_same_perm : forall m1 m2 b ofs,
  mem_same_perm m1 m2 ->
  Mem.weak_valid_pointer m1 b ofs = Mem.weak_valid_pointer m2 b ofs.
Proof.
  intros m1 m2 b ofs Hp. unfold Mem.weak_valid_pointer.
  rewrite !(mem_valid_pointer_same_perm m1 m2 _ _ Hp). reflexivity.
Qed.

Lemma cop_bool_val_same_perm : forall v ty m1 m2,
  mem_same_perm m1 m2 ->
  Cop.bool_val v ty m1 = Cop.bool_val v ty m2.
Proof.
  intros v ty m1 m2 Hp. unfold Cop.bool_val.
  destruct (Cop.classify_bool ty); destruct v; try reflexivity.
  rewrite (mem_weak_valid_pointer_same_perm m1 m2 _ _ Hp). reflexivity.
Qed.

Lemma cop_sem_unary_same_perm : forall op v ty m1 m2,
  mem_same_perm m1 m2 ->
  Cop.sem_unary_operation op v ty m1 = Cop.sem_unary_operation op v ty m2.
Proof.
  intros op v ty m1 m2 Hp. destruct op; simpl; try reflexivity.
  unfold Cop.sem_notbool. rewrite (cop_bool_val_same_perm v ty m1 m2 Hp). reflexivity.
Qed.

Lemma cop_sem_cast_same_perm : forall v t1 t2 m1 m2,
  mem_same_perm m1 m2 ->
  Cop.sem_cast v t1 t2 m1 = Cop.sem_cast v t1 t2 m2.
Proof.
  intros v t1 t2 m1 m2 Hp. unfold Cop.sem_cast.
  destruct (Cop.classify_cast t1 t2); try reflexivity;
    destruct v; try reflexivity;
    rewrite ?(mem_weak_valid_pointer_same_perm m1 m2 _ _ Hp),
            ?(cop_bool_val_same_perm _ _ m1 m2 Hp);
    reflexivity.
Qed.

Lemma cop_cmp_ptr_same_perm : forall m1 m2 c v1 v2,
  mem_same_perm m1 m2 ->
  Cop.cmp_ptr m1 c v1 v2 = Cop.cmp_ptr m2 c v1 v2.
Proof.
  intros m1 m2 c v1 v2 Hp. unfold Cop.cmp_ptr.
  destruct Archi.ptr64.
  - unfold Val.cmplu_bool. destruct v1, v2; try reflexivity;
      repeat rewrite (mem_valid_pointer_same_perm m1 m2 _ _ Hp);
      repeat rewrite (mem_weak_valid_pointer_same_perm m1 m2 _ _ Hp);
      reflexivity.
  - unfold Val.cmpu_bool. destruct v1, v2; try reflexivity;
      repeat rewrite (mem_valid_pointer_same_perm m1 m2 _ _ Hp);
      repeat rewrite (mem_weak_valid_pointer_same_perm m1 m2 _ _ Hp);
      reflexivity.
Qed.

Lemma cop_sem_cmp_same_perm : forall c v1 t1 v2 t2 m1 m2,
  mem_same_perm m1 m2 ->
  Cop.sem_cmp c v1 t1 v2 t2 m1 = Cop.sem_cmp c v1 t1 v2 t2 m2.
Proof.
  intros c v1 t1 v2 t2 m1 m2 Hp. unfold Cop.sem_cmp.
  destruct (Cop.classify_cmp t1 t2);
    try (apply cop_cmp_ptr_same_perm; exact Hp);
    try (destruct v1, v2; try reflexivity;
         try (destruct Archi.ptr64; try reflexivity);
         apply cop_cmp_ptr_same_perm; exact Hp).
  unfold Cop.sem_binarith.
  rewrite ?(cop_sem_cast_same_perm _ _ _ m1 m2 Hp).
  reflexivity.
Qed.

Lemma cop_sem_binary_same_perm : forall cenv op v1 t1 v2 t2 m1 m2,
  mem_same_perm m1 m2 ->
  Cop.sem_binary_operation cenv op v1 t1 v2 t2 m1 =
  Cop.sem_binary_operation cenv op v1 t1 v2 t2 m2.
Proof.
  intros cenv op v1 t1 v2 t2 m1 m2 Hp.
  destruct op; simpl;
    try (apply cop_sem_cmp_same_perm; exact Hp);
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
           Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
           Cop.sem_binarith, Cop.sem_shift;
    repeat match goal with
    | |- context [Cop.classify_add ?a ?b] => destruct (Cop.classify_add a b)
    | |- context [Cop.classify_sub ?a ?b] => destruct (Cop.classify_sub a b)
    | |- context [Cop.classify_shift ?a ?b] => destruct (Cop.classify_shift a b)
    end;
    try reflexivity;
    rewrite ?(cop_sem_cast_same_perm _ _ _ m1 m2 Hp);
    reflexivity.
Qed.

Lemma mem_same_perm_store : forall chunk m1 m2 blk ofs v m1',
  mem_same_perm m1 m2 ->
  Mem.store chunk m1 blk ofs v = Some m1' ->
  mem_same_perm m1' m2.
Proof.
  intros chunk m1 m2 blk ofs v m1' Hp Hst blk' ofs' k p.
  rewrite <- (Hp blk' ofs' k p). split; intro H.
  - eapply Mem.perm_store_2; eassumption.
  - eapply Mem.perm_store_1; eassumption.
Qed.

Lemma mem_same_perm_storebytes : forall m1 m2 blk ofs bytes m1',
  mem_same_perm m1 m2 ->
  Mem.storebytes m1 blk ofs bytes = Some m1' ->
  mem_same_perm m1' m2.
Proof.
  intros m1 m2 blk ofs bytes m1' Hp Hst blk' ofs' k p.
  rewrite <- (Hp blk' ofs' k p). split; intro H.
  - eapply Mem.perm_storebytes_2; eassumption.
  - eapply Mem.perm_storebytes_1; eassumption.
Qed.

Lemma mem_storev_inv : forall chunk m loc ofs v m',
  Mem.storev chunk m (Vptr loc ofs) v = Some m' ->
  Mem.store chunk m loc (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  intros chunk m loc ofs v m' H. unfold Mem.storev in H.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus); [exact H | discriminate].
Qed.

Lemma mem_loadv_inv : forall chunk m loc ofs v,
  Mem.loadv chunk m (Vptr loc ofs) = Some v ->
  Mem.load chunk m loc (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros chunk m loc ofs v H. unfold Mem.loadv in H.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus); [exact H | discriminate].
Qed.

Lemma mem_same_perm_assign_loc : forall cenv ty m1 m2 loc ofs bf v m1',
  mem_same_perm m1 m2 ->
  assign_loc cenv ty m1 loc ofs bf v m1' ->
  mem_same_perm m1' m2.
Proof.
  intros cenv ty m1 m2 loc ofs bf v m1' Hp Hass.
  inversion Hass; subst.
  - apply mem_storev_inv in H0. eapply mem_same_perm_store; [exact Hp | exact H0].
  - eapply mem_same_perm_storebytes; [exact Hp | exact H4].
  - inversion H; subst.
    match goal with
    | Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        apply mem_storev_inv in Hst; eapply mem_same_perm_store; [exact Hp | exact Hst]
    end.
Qed.

(** Clight taint state pairing a [TaintTypes.single_taint_state] for memory
    bytes with a temporary-variable taint map [ct_temp : ident -> taint_kind]. *)
Record clight_taint_state : Type := mk_clight_taint {
  ct_mem : single_taint_state;
  ct_temp : ident -> taint_kind
}.

Definition wf_clight_taint (cts : clight_taint_state) : Prop :=
  wf_single (ct_mem cts).

Definition ct_join (c1 c2 : clight_taint_state) : clight_taint_state :=
  mk_clight_taint
    (ts_join (ct_mem c1) (ct_mem c2))
    (fun id => taint_join (ct_temp c1 id) (ct_temp c2 id)).

Definition ct_set_temp (id : ident) (tk : taint_kind)
  (cts : clight_taint_state) : clight_taint_state :=
  mk_clight_taint (ct_mem cts)
    (fun id' => if Pos.eqb id id' then tk else ct_temp cts id').

Definition ct_set_opttemp (optid : option ident) (tk : taint_kind)
  (cts : clight_taint_state) : clight_taint_state :=
  match optid with
  | None => cts
  | Some id => ct_set_temp id tk cts
  end.

Definition ct_le (c1 c2 : clight_taint_state) : Prop :=
  ts_is_included (ct_mem c1) (ct_mem c2) = true /\
  forall id, taint_le (ct_temp c1 id) (ct_temp c2 id).

(** Two-execution non-interference relation between Clight states
    [(le1, m1)] and [(le2, m2)] under abstract state [cts] and control-
    divergence flag [cd]:
    1. Memory bytes satisfy [TaintTypes.gamma_single_rel] via [mem_byte_view];
    2. Every temporary marked [Untainted] in [ct_temp cts] agrees in [le1]
       and [le2];
    3. Both memories share the same CompCert permission structure. *)
Definition clight_taint_rel (env : model_env) (cts : clight_taint_state)
  (le1 : temp_env) (m1 : Mem.mem) (le2 : temp_env) (m2 : Mem.mem)
  (cd : bool) : Prop :=
  gamma_single_rel env (ct_mem cts) (mem_byte_view m1) (mem_byte_view m2) cd /\
  (forall id, ct_temp cts id = Untainted -> le1 ! id = le2 ! id) /\
  mem_same_perm m1 m2.

Theorem clight_taint_rel_untainted_byte_agree : forall env cts le1 m1 le2 m2 cd blk q,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  in_range env (Z.pos blk) (8 * q) ->
  ts_bit_taint (ct_mem cts) (Z.pos blk) (8 * q) = Untainted ->
  ZMap.get q (PMap.get blk (Mem.mem_contents m1)) =
  ZMap.get q (PMap.get blk (Mem.mem_contents m2)).
Proof.
  intros env cts le1 m1 le2 m2 cd blk q (Hg & _ & _) Hr Hunt.
  pose proof (gamma_single_rel_untainted_agree memval env (ct_mem cts)
                (mem_byte_view m1) (mem_byte_view m2) cd (Z.pos blk) (8 * q)
                Hg ltac:(lia) Hr Hunt) as Hbyte.
  unfold mem_byte_view in Hbyte.
  assert (Hpos : (0 <? Z.pos blk) = true) by (apply Z.ltb_lt; lia).
  rewrite Hpos in Hbyte.
  rewrite Pos2Z.id in Hbyte.
  replace (8 * q / 8) with q in Hbyte by (rewrite Z.mul_comm, Z.div_mul; lia).
  exact Hbyte.
Qed.

Theorem clight_taint_rel_untainted_temp_agree : forall env cts le1 m1 le2 m2 cd id,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  ct_temp cts id = Untainted ->
  le1 ! id = le2 ! id.
Proof.
  intros env cts le1 m1 le2 m2 cd id (_ & Ht & _) Hunt.
  apply Ht. exact Hunt.
Qed.

Lemma ct_join_wf : forall c1 c2,
  wf_clight_taint c1 -> wf_clight_taint c2 -> wf_clight_taint (ct_join c1 c2).
Proof.
  intros c1 c2 H1 H2. unfold wf_clight_taint, ct_join; simpl.
  apply ts_join_wf; assumption.
Qed.

Lemma taint_join_untainted_l : forall t1 t2,
  taint_join t1 t2 = Untainted -> t1 = Untainted.
Proof. intros [] [] H; simpl in H; try reflexivity; discriminate. Qed.

Lemma taint_join_untainted_r : forall t1 t2,
  taint_join t1 t2 = Untainted -> t2 = Untainted.
Proof. intros [] [] H; simpl in H; try reflexivity; discriminate. Qed.

Theorem clight_taint_rel_join_l : forall env c1 c2 le1 m1 le2 m2 cd,
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  clight_taint_rel env c1 le1 m1 le2 m2 cd ->
  clight_taint_rel env (ct_join c1 c2) le1 m1 le2 m2 cd.
Proof.
  intros env c1 c2 le1 m1 le2 m2 cd Hw1 Hw2 (Hg & Ht & Hp).
  split; [apply ts_join_sound_l; assumption | split; [| exact Hp]].
  intros id Hunt. apply Ht. eapply taint_join_untainted_l. exact Hunt.
Qed.

Theorem clight_taint_rel_join_r : forall env c1 c2 le1 m1 le2 m2 cd,
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  clight_taint_rel env c2 le1 m1 le2 m2 cd ->
  clight_taint_rel env (ct_join c1 c2) le1 m1 le2 m2 cd.
Proof.
  intros env c1 c2 le1 m1 le2 m2 cd Hw1 Hw2 (Hg & Ht & Hp).
  split; [apply ts_join_sound_r; assumption | split; [| exact Hp]].
  intros id Hunt. apply Ht. eapply taint_join_untainted_r. exact Hunt.
Qed.

Theorem clight_taint_rel_weaken : forall env c1 c2 le1 m1 le2 m2 cd,
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  ct_le c1 c2 ->
  clight_taint_rel env c1 le1 m1 le2 m2 cd ->
  clight_taint_rel env c2 le1 m1 le2 m2 cd.
Proof.
  intros env c1 c2 le1 m1 le2 m2 cd Hw1 Hw2 [Hinc Htle] (Hg & Ht & Hp).
  split; [exact (ts_is_included_sound _ _ _ _ _ _ _ Hw1 Hw2 Hinc Hg) | split; [| exact Hp]].
  intros id Hunt. apply Ht.
  specialize (Htle id). rewrite Hunt in Htle.
  unfold taint_le, taint_rank in Htle.
  destruct (ct_temp c1 id); simpl in Htle; try reflexivity; lia.
Qed.

(** ========================================================================= *)
(** Section 2: Expression, lvalue, and memory-load non-interference           *)
(** ========================================================================= *)

Lemma mem_getN_ext : forall n ofs c1 c2,
  (forall q, ofs <= q < ofs + Z.of_nat n -> ZMap.get q c1 = ZMap.get q c2) ->
  Mem.getN n ofs c1 = Mem.getN n ofs c2.
Proof.
  induction n as [| n IH]; intros ofs c1 c2 H; simpl; [reflexivity |].
  f_equal.
  - apply H. lia.
  - apply IH. intros q Hq. apply H. lia.
Qed.

Lemma mem_load_untainted_agree : forall env cts le1 m1 le2 m2 cd chunk blk ofs v1 v2,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  (forall q, ofs <= q < ofs + size_chunk chunk ->
     in_range env (Z.pos blk) (8 * q) /\
     ts_bit_taint (ct_mem cts) (Z.pos blk) (8 * q) = Untainted) ->
  Mem.load chunk m1 blk ofs = Some v1 ->
  Mem.load chunk m2 blk ofs = Some v2 ->
  v1 = v2.
Proof.
  intros env cts le1 m1 le2 m2 cd chunk blk ofs v1 v2 Hrel Hunt Hld1 Hld2.
  apply Mem.load_result in Hld1. apply Mem.load_result in Hld2.
  subst v1 v2. f_equal. apply mem_getN_ext. intros q Hq.
  rewrite size_chunk_conv in Hunt.
  destruct (Hunt q Hq) as [Hr Htu].
  eapply clight_taint_rel_untainted_byte_agree; eassumption.
Qed.

(** Syntactic/semantic untaintedness of a Clight expression/lvalue in
    abstract state [cts]: every temporary and memory byte read during
    evaluation is marked [Untainted]. *)
Inductive expr_untainted (env : model_env) (ge : genv) (e : Clight.env)
    (le : temp_env) (m : Mem.mem) (cts : clight_taint_state) : expr -> Prop :=
| eu_const_int : forall i ty, expr_untainted env ge e le m cts (Econst_int i ty)
| eu_const_float : forall f ty, expr_untainted env ge e le m cts (Econst_float f ty)
| eu_const_single : forall f ty, expr_untainted env ge e le m cts (Econst_single f ty)
| eu_const_long : forall i ty, expr_untainted env ge e le m cts (Econst_long i ty)
| eu_tempvar : forall id ty,
    ct_temp cts id = Untainted ->
    expr_untainted env ge e le m cts (Etempvar id ty)
| eu_addrof : forall a ty,
    lval_untainted env ge e le m cts a ->
    expr_untainted env ge e le m cts (Eaddrof a ty)
| eu_unop : forall op a ty,
    expr_untainted env ge e le m cts a ->
    expr_untainted env ge e le m cts (Eunop op a ty)
| eu_binop : forall op a1 a2 ty,
    expr_untainted env ge e le m cts a1 ->
    expr_untainted env ge e le m cts a2 ->
    expr_untainted env ge e le m cts (Ebinop op a1 a2 ty)
| eu_cast : forall a ty,
    expr_untainted env ge e le m cts a ->
    expr_untainted env ge e le m cts (Ecast a ty)
| eu_sizeof : forall ty1 ty, expr_untainted env ge e le m cts (Esizeof ty1 ty)
| eu_alignof : forall ty1 ty, expr_untainted env ge e le m cts (Ealignof ty1 ty)
| eu_lvalue_by_value : forall a chunk,
    access_mode (typeof a) = By_value chunk ->
    lval_untainted env ge e le m cts a ->
    (forall blk ofs bf,
       eval_lvalue ge e le m a blk ofs bf ->
       bf = Full /\
       forall q, Ptrofs.unsigned ofs <= q < Ptrofs.unsigned ofs + size_chunk chunk ->
         in_range env (Z.pos blk) (8 * q) /\
         ts_bit_taint (ct_mem cts) (Z.pos blk) (8 * q) = Untainted) ->
    expr_untainted env ge e le m cts a
| eu_lvalue_by_ref : forall a,
    (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
    lval_untainted env ge e le m cts a ->
    (forall blk ofs bf, eval_lvalue ge e le m a blk ofs bf -> bf = Full) ->
    expr_untainted env ge e le m cts a
with lval_untainted (env : model_env) (ge : genv) (e : Clight.env)
    (le : temp_env) (m : Mem.mem) (cts : clight_taint_state) : expr -> Prop :=
| lu_var : forall id ty, lval_untainted env ge e le m cts (Evar id ty)
| lu_deref : forall a ty,
    expr_untainted env ge e le m cts a ->
    lval_untainted env ge e le m cts (Ederef a ty)
| lu_field : forall a f ty,
    expr_untainted env ge e le m cts a ->
    lval_untainted env ge e le m cts (Efield a f ty).

Lemma eval_expr_lvalue_noninterference : forall env ge e le1 m1 le2 m2 cts cd,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  (forall a v1, eval_expr ge e le1 m1 a v1 ->
     expr_untainted env ge e le1 m1 cts a ->
     forall v2, eval_expr ge e le2 m2 a v2 -> v1 = v2) /\
  (forall a b1 ofs1 bf1, eval_lvalue ge e le1 m1 a b1 ofs1 bf1 ->
     lval_untainted env ge e le1 m1 cts a ->
     forall b2 ofs2 bf2, eval_lvalue ge e le2 m2 a b2 ofs2 bf2 ->
       b1 = b2 /\ ofs1 = ofs2 /\ bf1 = bf2).
Proof.
  intros env ge e le1 m1 le2 m2 cts cd Hrel.
  destruct Hrel as (Hg & Htemp & Hperm).
  assert (Hrel_full : clight_taint_rel env cts le1 m1 le2 m2 cd) by (split; [exact Hg | split; assumption]).
  apply eval_expr_lvalue_ind.
  - intros i ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros f ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros f ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros i ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros id ty v Hle Hu v2 Hv2.
    inversion Hv2 as [ | | | | ? ? ? Hle2 | | | | | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
    inversion Hu as [ | | | | ? ? Hut | | | | | | | ? ? _ Hlu _ | ? _ Hlu _ ]; subst;
      try (inversion Hlu; fail).
    pose proof (Htemp id Hut) as Heq. congruence.
  - intros a ty loc ofs Hlv IH Hu v2 Hv2.
    inversion Hv2 as [ | | | | | ? ? loc2 ofs2 Hlv2 | | | | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
    inversion Hu as [ | | | | | ? ? Hlu | | | | | | ? ? _ Hlu _ | ? _ Hlu _ ]; subst;
      try (inversion Hlu; fail).
    destruct (IH Hlu _ _ _ Hlv2) as [Hb [Hofs _]]. subst. reflexivity.
  - intros op a ty v1 v Hev IH Hop Hu v2 Hv2.
    inversion Hv2 as [ | | | | | | ? ? ? v1' ? Hev2 Hop2 | | | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
    inversion Hu as [ | | | | | | ? ? ? Hua | | | | | ? ? _ Hlu _ | ? _ Hlu _ ]; subst;
      try (inversion Hlu; fail).
    specialize (IH Hua _ Hev2). subst v1'.
    rewrite (cop_sem_unary_same_perm op v1 (typeof a) m1 m2 Hperm) in Hop.
    congruence.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop Hu v2' Hv2'.
    inversion Hv2' as [ | | | | | | | ? ? ? ? v1' v2'' ? Hev1' Hev2' Hop2 | | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
    inversion Hu as [ | | | | | | | ? ? ? ? Hua1 Hua2 | | | | ? ? _ Hlu _ | ? _ Hlu _ ]; subst;
      try (inversion Hlu; fail).
    specialize (IH1 Hua1 _ Hev1'). specialize (IH2 Hua2 _ Hev2'). subst v1' v2''.
    rewrite (cop_sem_binary_same_perm (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m1 m2 Hperm) in Hop.
    congruence.
  - intros a ty v1 v Hev IH Hc Hu v2 Hv2.
    inversion Hv2 as [ | | | | | | | | ? ? v1' ? Hev2 Hc2 | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
    inversion Hu as [ | | | | | | | | ? ? Hua | | | ? ? _ Hlu _ | ? _ Hlu _ ]; subst;
      try (inversion Hlu; fail).
    specialize (IH Hua _ Hev2). subst v1'.
    rewrite (cop_sem_cast_same_perm v1 (typeof a) ty m1 m2 Hperm) in Hc.
    congruence.
  - intros ty1 ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros ty1 ty _ v2 Hv2. inversion Hv2; subst; [reflexivity | inversion H].
  - intros a loc ofs bf v Hlv IH Hderef Hu v2 Hv2.
    inversion Hv2 as [ | | | | | | | | | | | a' loc2 ofs2 bf2 v2' Hlv2 Hderef2 ]; subst;
      try (inversion Hlv; fail).
    inversion Hu as [ | | | | | | | | | | | a' chunk Hmode Hlu Hbytes | a' Hmode Hlu Hfull ]; subst;
      try (inversion Hlv; fail).
    + destruct (IH Hlu _ _ _ Hlv2) as [Hb [Hofs Hbf]]. subst loc2 ofs2 bf2.
      destruct (Hbytes _ _ _ Hlv) as [Hbf Hq]. subst bf.
      inversion Hderef as [chunk0 ? Hm0 Hld1 | | | ]; subst; try congruence.
      inversion Hderef2 as [chunk1 ? Hm1 Hld2 | | | ]; subst; try congruence.
      assert (chunk0 = chunk) by congruence. subst chunk0.
      assert (chunk1 = chunk) by congruence. subst chunk1.
      apply mem_loadv_inv in Hld1. apply mem_loadv_inv in Hld2.
      eapply mem_load_untainted_agree; [exact Hrel_full | exact Hq | exact Hld1 | exact Hld2].
    + destruct (IH Hlu _ _ _ Hlv2) as [Hb [Hofs Hbf]]. subst loc2 ofs2 bf2.
      pose proof (Hfull _ _ _ Hlv) as Hbf. subst bf.
      destruct Hmode as [Hm | Hm];
        inversion Hderef; subst; try congruence;
        inversion Hderef2; subst; try congruence; reflexivity.
  - intros id l ty He _ b2 ofs2 bf2 Hlv2.
    inversion Hlv2; subst; try congruence.
    repeat split; congruence.
  - intros id l ty He Hg' _ b2 ofs2 bf2 Hlv2.
    inversion Hlv2; subst; try congruence.
    repeat split; congruence.
  - intros a ty l ofs Hev IH Hu b2 ofs2 bf2 Hlv2.
    inversion Hlv2 as [ | | ? ? ? ? Hev2 | | ]; subst.
    inversion Hu as [ | ? ? Hua | ]; subst.
    specialize (IH Hua _ Hev2). inversion IH; subst.
    repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hu b2 ofs2 bf2 Hlv2.
    inversion Hlv2 as [ | | | ? ? ? ? ? id2 co2 att2 delta2 bf2' Hev2 Hty2 Hco2 Hfo2 | ]; subst; try congruence.
    inversion Hu as [ | | ? ? ? Hua ]; subst.
    specialize (IH Hua _ Hev2). inversion IH; subst.
    assert (id2 = id) by congruence. subst id2.
    assert (co2 = co) by congruence. subst co2.
    rewrite Hfo in Hfo2. inversion Hfo2; subst. repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hu b2 ofs2 bf2 Hlv2.
    inversion Hlv2 as [ | | | | ? ? ? ? ? id2 co2 att2 delta2 bf2' Hev2 Hty2 Hco2 Hfo2 ]; subst; try congruence.
    inversion Hu as [ | | ? ? ? Hua ]; subst.
    specialize (IH Hua _ Hev2). inversion IH; subst.
    assert (id2 = id) by congruence. subst id2.
    assert (co2 = co) by congruence. subst co2.
    rewrite Hfo in Hfo2. inversion Hfo2; subst. repeat split.
Qed.

Theorem bridge_eval_expr_noninterference : forall env ge e le1 m1 le2 m2 cts cd a v1 v2,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  expr_untainted env ge e le1 m1 cts a ->
  eval_expr ge e le1 m1 a v1 ->
  eval_expr ge e le2 m2 a v2 ->
  v1 = v2.
Proof.
  intros env ge e le1 m1 le2 m2 cts cd a v1 v2 Hrel Hu H1 H2.
  exact (proj1 (eval_expr_lvalue_noninterference env ge e le1 m1 le2 m2 cts cd Hrel) a v1 H1 Hu v2 H2).
Qed.

Theorem bridge_eval_lvalue_noninterference : forall env ge e le1 m1 le2 m2 cts cd a b1 ofs1 bf1 b2 ofs2 bf2,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  lval_untainted env ge e le1 m1 cts a ->
  eval_lvalue ge e le1 m1 a b1 ofs1 bf1 ->
  eval_lvalue ge e le2 m2 a b2 ofs2 bf2 ->
  b1 = b2 /\ ofs1 = ofs2 /\ bf1 = bf2.
Proof.
  intros env ge e le1 m1 le2 m2 cts cd a b1 ofs1 bf1 b2 ofs2 bf2 Hrel Hu H1 H2.
  exact (proj2 (eval_expr_lvalue_noninterference env ge e le1 m1 le2 m2 cts cd Hrel)
           a b1 ofs1 bf1 H1 Hu b2 ofs2 bf2 H2).
Qed.

Theorem bridge_eval_exprlist_noninterference : forall env ge e le1 m1 le2 m2 cts cd al tyargs vargs1 vargs2,
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  Forall (expr_untainted env ge e le1 m1 cts) al ->
  eval_exprlist ge e le1 m1 al tyargs vargs1 ->
  eval_exprlist ge e le2 m2 al tyargs vargs2 ->
  vargs1 = vargs2.
Proof.
  intros env ge e le1 m1 le2 m2 cts cd al tyargs vargs1 vargs2 Hrel Hall H1.
  revert vargs2.
  induction H1; intros vargs2 H2; inversion H2; subst; [reflexivity |].
  inversion Hall; subst.
  pose proof (bridge_eval_expr_noninterference env ge e le1 m1 le2 m2 cts cd a v1 v0 Hrel H5 H H7) as Hv.
  subst v0.
  destruct Hrel as (_ & _ & Hperm).
  rewrite (cop_sem_cast_same_perm v1 (typeof a) ty m1 m2 Hperm) in H0.
  assert (v2 = v3) by congruence. subst v3.
  f_equal. apply IHeval_exprlist; assumption.
Qed.

(** Link between [TaintDomain.ts_eval_deps] and [clight_taint_rel]: if an
    expression's dependencies [d] evaluate to clean ([et_data = false] and
    [et_ctrl = false]), then every valid CompCert memory byte covered by
    [deps_data d] or [deps_indirect d] agrees between [m1] and [m2]. *)
Theorem bridge_ts_eval_deps_byte_agree : forall env cts le1 m1 le2 m2 cd d blk q,
  wf_clight_taint cts -> wf_deps d ->
  clight_taint_rel env cts le1 m1 le2 m2 cd ->
  et_data (ts_eval_deps (ct_mem cts) d) = false ->
  et_ctrl (ts_eval_deps (ct_mem cts) d) = false ->
  in_range env (Z.pos blk) (8 * q) ->
  (gamma_tzone (deps_data d) (Z.pos blk) (8 * q) \/
   gamma_tzone (deps_indirect d) (Z.pos blk) (8 * q)) ->
  ZMap.get q (PMap.get blk (Mem.mem_contents m1)) =
  ZMap.get q (PMap.get blk (Mem.mem_contents m2)).
Proof.
  intros env cts le1 m1 le2 m2 cd d blk q Hwf Hwd (Hg & _ & _) Hnd Hnc Hr Hz.
  pose proof (ts_eval_deps_sound memval env (ct_mem cts) d
                (mem_byte_view m1) (mem_byte_view m2) cd Hwf Hwd Hg Hnd Hnc
                (Z.pos blk) (8 * q) ltac:(lia) Hr Hz) as Hbyte.
  unfold mem_byte_view in Hbyte.
  assert (Hpos : (0 <? Z.pos blk) = true) by (apply Z.ltb_lt; lia).
  rewrite Hpos, Pos2Z.id in Hbyte.
  replace (8 * q / 8) with q in Hbyte by (rewrite Z.mul_comm, Z.div_mul; lia).
  exact Hbyte.
Qed.

(** ========================================================================= *)
(** Section 3: Single-execution confinement for tainted control scopes        *)
(** ========================================================================= *)

(** Single-execution confinement: [m'] agrees with [m] on every valid byte
    marked [Untainted] in [cts], [le'] agrees with [le] on every temporary
    marked [Untainted] in [cts], and [mem_same_perm m m'] holds. *)
Definition clight_state_confined (env : model_env) (cts : clight_taint_state)
  (le : temp_env) (m : Mem.mem) (le' : temp_env) (m' : Mem.mem) : Prop :=
  (forall b p, 0 <= b -> in_range env b p ->
     ~ gamma_tzone (ts_data (ct_mem cts)) b p ->
     ~ gamma_tzone (ts_control (ct_mem cts)) b p ->
     mem_byte_view m' b p = mem_byte_view m b p) /\
  (forall id, ct_temp cts id = Untainted -> le' ! id = le ! id) /\
  mem_same_perm m' m.

Definition clight_stmt_confined
  (fe : genv -> function -> list val -> Mem.mem -> env -> temp_env -> Mem.mem -> Prop)
  (env : model_env) (ge : genv) (e : Clight.env) (s : statement)
  (post : clight_taint_state) : Prop :=
  forall le m t le' m' out,
    exec_stmt fe ge e le m s t le' m' out ->
    clight_state_confined env post le m le' m'.

Lemma clight_state_confined_refl : forall env cts le m,
  clight_state_confined env cts le m le m.
Proof.
  intros env cts le m. split; [intros; reflexivity | split; [intros; reflexivity | apply mem_same_perm_refl]].
Qed.

Lemma clight_state_confined_trans : forall env cts le1 m1 le2 m2 le3 m3,
  clight_state_confined env cts le1 m1 le2 m2 ->
  clight_state_confined env cts le2 m2 le3 m3 ->
  clight_state_confined env cts le1 m1 le3 m3.
Proof.
  intros env cts le1 m1 le2 m2 le3 m3 (Hm1 & Ht1 & Hp1) (Hm2 & Ht2 & Hp2).
  split; [| split].
  - intros b p Hb Hr Hnd Hnc. rewrite (Hm2 b p Hb Hr Hnd Hnc). apply Hm1; assumption.
  - intros id Hu. rewrite (Ht2 id Hu). apply Ht1. exact Hu.
  - eapply mem_same_perm_trans; eassumption.
Qed.

Lemma clight_state_confined_weaken : forall env c1 c2 le m le' m',
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  ct_le c1 c2 ->
  clight_state_confined env c1 le m le' m' ->
  clight_state_confined env c2 le m le' m'.
Proof.
  intros env c1 c2 le m le' m' Hw1 Hw2 [Hinc Htle] (Hm & Ht & Hp).
  destruct Hw1 as (Hd1 & Hc1 & _), Hw2 as (Hd2 & Hc2 & _).
  unfold ts_is_included in Hinc.
  apply andb_true_iff in Hinc as [Hinc _].
  apply andb_true_iff in Hinc as [Hdi Hci].
  split; [| split; [| exact Hp]].
  - intros b p Hb Hr Hnd Hnc. apply Hm; try assumption.
    + intros H. apply Hnd. exact (tz_is_included_sound _ _ Hd1 Hd2 Hdi b p H).
    + intros H. apply Hnc. exact (tz_is_included_sound _ _ Hc1 Hc2 Hci b p H).
  - intros id Hu. apply Ht.
    specialize (Htle id). rewrite Hu in Htle.
    unfold taint_le, taint_rank in Htle.
    destruct (ct_temp c1 id); simpl in Htle; try reflexivity; lia.
Qed.

Lemma clight_state_confined_join_l : forall env c1 c2 le m le' m',
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  clight_state_confined env c1 le m le' m' ->
  clight_state_confined env (ct_join c1 c2) le m le' m'.
Proof.
  intros env c1 c2 le m le' m' (Hd1 & Hc1 & _) (Hd2 & Hc2 & _) (Hm & Ht & Hp).
  split; [| split; [| exact Hp]].
  - intros b p Hb Hr Hnd Hnc. apply Hm; try assumption.
    + intros H. apply Hnd. apply tz_join_sound; [exact Hd1 | exact Hd2 | left; exact H].
    + intros H. apply Hnc. apply tz_join_sound; [exact Hc1 | exact Hc2 | left; exact H].
  - intros id Hu. apply Ht. eapply taint_join_untainted_l. exact Hu.
Qed.

Lemma clight_state_confined_join_r : forall env c1 c2 le m le' m',
  wf_clight_taint c1 -> wf_clight_taint c2 ->
  clight_state_confined env c2 le m le' m' ->
  clight_state_confined env (ct_join c1 c2) le m le' m'.
Proof.
  intros env c1 c2 le m le' m' (Hd1 & Hc1 & _) (Hd2 & Hc2 & _) (Hm & Ht & Hp).
  split; [| split; [| exact Hp]].
  - intros b p Hb Hr Hnd Hnc. apply Hm; try assumption.
    + intros H. apply Hnd. apply tz_join_sound; [exact Hd1 | exact Hd2 | right; exact H].
    + intros H. apply Hnc. apply tz_join_sound; [exact Hc1 | exact Hc2 | right; exact H].
  - intros id Hu. apply Ht. eapply taint_join_untainted_r. exact Hu.
Qed.

(** Key two-execution confinement theorem: if [(le1, m1)] and [(le2, m2)]
    satisfy [clight_taint_rel env pre ... cd], [pre <= post], and BOTH
    single-execution transitions [(le1, m1) -> (le1', m1')] and
    [(le2, m2) -> (le2', m2')] are confined to [post], then [(le1', m1')]
    and [(le2', m2')] satisfy [clight_taint_rel env post ... cd'] (whenever
    [cd' = true -> ts_is_in_tainted_scope (ct_mem post) = true]). *)
Theorem clight_confined_pair_sound : forall env pre post le1 m1 le1' m1' le2 m2 le2' m2' cd cd',
  wf_clight_taint pre -> wf_clight_taint post ->
  ct_le pre post ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  clight_state_confined env post le1 m1 le1' m1' ->
  clight_state_confined env post le2 m2 le2' m2' ->
  (cd' = true -> ts_is_in_tainted_scope (ct_mem post) = true) ->
  clight_taint_rel env post le1' m1' le2' m2' cd'.
Proof.
  intros env pre post le1 m1 le1' m1' le2 m2 le2' m2' cd cd'
         Hwp Hwq Hle Hrel (Hm1 & Ht1 & Hp1) (Hm2 & Ht2 & Hp2) Hcd'.
  pose proof (clight_taint_rel_weaken env pre post le1 m1 le2 m2 cd Hwp Hwq Hle Hrel)
    as ([Hmem _] & Htemp & Hperm).
  split; [split | split].
  - intros b p Hb Hr Hnd Hnc.
    rewrite (Hm1 b p Hb Hr Hnd Hnc), (Hm2 b p Hb Hr Hnd Hnc).
    apply Hmem; assumption.
  - exact Hcd'.
  - intros id Hu. rewrite (Ht1 id Hu), (Ht2 id Hu). apply Htemp. exact Hu.
  - eapply mem_same_perm_trans; [exact Hp1 |].
    eapply mem_same_perm_trans; [exact Hperm |].
    apply mem_same_perm_sym. exact Hp2.
Qed.

(** Confined [Sloop]: if both loop body [s1] and increment [s2] are confined
    to [inv], then the entire loop [Sloop s1 s2] is confined to [inv] for any
    number of iterations (even if two executions iterate different numbers of
    times). *)
Theorem bridge_confined_sloop : forall fe env ge e s1 s2 inv,
  clight_stmt_confined fe env ge e s1 inv ->
  clight_stmt_confined fe env ge e s2 inv ->
  clight_stmt_confined fe env ge e (Sloop s1 s2) inv.
Proof.
  intros fe env ge e s1 s2 inv Hs1 Hs2 le m t le' m' out Hex.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex; try discriminate.
  - inversion Hstmt; subst s0 s3. exact (Hs1 _ _ _ _ _ _ Hex).
  - inversion Hstmt; subst s0 s3.
    eapply clight_state_confined_trans; [exact (Hs1 _ _ _ _ _ _ Hex1) | exact (Hs2 _ _ _ _ _ _ Hex2)].
  - inversion Hstmt; subst s0 s3.
    eapply clight_state_confined_trans; [exact (Hs1 _ _ _ _ _ _ Hex1) |].
    eapply clight_state_confined_trans; [exact (Hs2 _ _ _ _ _ _ Hex2) |].
    exact (IHHex3 Hs1 Hs2 eq_refl).
Qed.

(** ========================================================================= *)
(** Section 4: Two-execution non-interference over [ClightBigstep.exec_stmt]  *)
(** ========================================================================= *)

(** Helper lemmas connecting [Mem.store] to [mem_byte_view]. *)
Lemma mem_setN_outside : forall bytes ofs c q,
  (q < ofs \/ ofs + Z.of_nat (length bytes) <= q) ->
  ZMap.get q (Mem.setN bytes ofs c) = ZMap.get q c.
Proof.
  induction bytes as [| v r IH]; intros ofs c q Hq; simpl in *; [reflexivity |].
  rewrite IH by lia.
  rewrite ZMap.gso by lia. reflexivity.
Qed.

Lemma mem_store_byte_view_outside : forall chunk m blk ofs v m' b p,
  Mem.store chunk m blk ofs v = Some m' ->
  (b <> Z.pos blk \/ p / 8 < ofs \/ ofs + size_chunk chunk <= p / 8) ->
  mem_byte_view m' b p = mem_byte_view m b p.
Proof.
  intros chunk m blk ofs v m' b p Hst Hout.
  unfold mem_byte_view.
  destruct (0 <? b) eqn:Eb; [| reflexivity].
  apply Z.ltb_lt in Eb.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst).
  destruct (Pos.eq_dec (Z.to_pos b) blk) as [Heq | Hneq].
  - subst blk. rewrite Z2Pos.id in Hout by lia.
    destruct Hout as [Hne | Hrange]; [contradiction |].
    rewrite PMap.gss. apply mem_setN_outside.
    rewrite encode_val_length, <- size_chunk_conv. exact Hrange.
  - rewrite PMap.gso by exact Hneq. reflexivity.
Qed.

Lemma mem_store_byte_view_same : forall chunk m1 m2 blk ofs v m1' m2' b p,
  Mem.store chunk m1 blk ofs v = Some m1' ->
  Mem.store chunk m2 blk ofs v = Some m2' ->
  b = Z.pos blk ->
  ofs <= p / 8 < ofs + size_chunk chunk ->
  mem_byte_view m1' b p = mem_byte_view m2' b p.
Proof.
  intros chunk m1 m2 blk ofs v m1' m2' b p Hst1 Hst2 Hb Hrange.
  subst b. unfold mem_byte_view.
  assert (Hpos : (0 <? Z.pos blk) = true) by (apply Z.ltb_lt; lia).
  rewrite Hpos, Pos2Z.id.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst1),
          (Mem.store_mem_contents _ _ _ _ _ _ Hst2),
          !PMap.gss.
  set (bytes := encode_val chunk v).
  assert (Hlen : ofs <= p / 8 < ofs + Z.of_nat (length bytes)).
  { subst bytes. rewrite encode_val_length, <- size_chunk_conv. exact Hrange. }
  clear Hst1 Hst2 Hrange Hpos.
  clearbody bytes.
  revert ofs Hlen.
  generalize (PMap.get blk (Mem.mem_contents m1)) (PMap.get blk (Mem.mem_contents m2)).
  induction bytes as [| x r IH]; intros c1 c2 o Ho; [simpl in Ho; lia |].
  simpl Mem.setN. simpl length in Ho.
  destruct (Z.eq_dec (p / 8) o) as [Heq | Hne].
  - subst o. rewrite !mem_setN_outside by lia. rewrite !ZMap.gss. reflexivity.
  - apply IH. lia.
Qed.

(** Two-execution non-interference specification for a Clight statement [s]:
    for any two terminating executions from states satisfying
    [clight_taint_rel env pre ... cd]:
    - their outcomes agree when [cd = false] (lockstep);
    - their post-states satisfy [clight_taint_rel] for the matching outcome
      ([post_norm], [post_cont], [post_brk], or [post_ret]). *)
Definition clight_out_ni (env : model_env)
  (post_norm post_cont post_brk post_ret : clight_taint_state)
  (le1 : temp_env) (m1 : Mem.mem) (out1 : outcome)
  (le2 : temp_env) (m2 : Mem.mem) (out2 : outcome) (cd : bool) : Prop :=
  (cd = false -> out1 = out2) /\
  match out1, out2 with
  | Out_normal, Out_normal => clight_taint_rel env post_norm le1 m1 le2 m2 cd
  | Out_continue, Out_continue => clight_taint_rel env post_cont le1 m1 le2 m2 cd
  | Out_break, Out_break => clight_taint_rel env post_brk le1 m1 le2 m2 cd
  | Out_return _, Out_return _ => clight_taint_rel env post_ret le1 m1 le2 m2 cd
  | _, _ => cd = true
  end.

Definition clight_stmt_ni
  (fe : genv -> function -> list val -> Mem.mem -> env -> temp_env -> Mem.mem -> Prop)
  (env : model_env) (ge : genv) (e : Clight.env) (s : statement)
  (pre post_norm post_cont post_brk post_ret : clight_taint_state) : Prop :=
  forall le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
    clight_taint_rel env pre le1 m1 le2 m2 cd ->
    exec_stmt fe ge e le1 m1 s t1 le1' m1' out1 ->
    exec_stmt fe ge e le2 m2 s t2 le2' m2' out2 ->
    clight_out_ni env post_norm post_cont post_brk post_ret le1' m1' out1 le2' m2' out2 cd.

(** *** 4.1 [Sskip] non-interference *)
Theorem bridge_ni_sskip : forall fe env ge e pre scont sbrk sret,
  clight_stmt_ni fe env ge e Sskip pre pre scont sbrk sret.
Proof.
  intros fe env ge e pre scont sbrk sret
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd Hrel Hex1 Hex2.
  inversion Hex1; subst. inversion Hex2; subst.
  split; [intros _; reflexivity | exact Hrel].
Qed.

(** *** 4.2 [Sset] non-interference *)
Theorem bridge_ni_sset : forall fe env ge e id rhs pre tk scont sbrk sret,
  (tk = Untainted ->
   forall le1 m1 le2 m2 cd,
     clight_taint_rel env pre le1 m1 le2 m2 cd ->
     expr_untainted env ge e le1 m1 pre rhs) ->
  clight_stmt_ni fe env ge e (Sset id rhs) pre (ct_set_temp id tk pre) scont sbrk sret.
Proof.
  intros fe env ge e id rhs pre tk scont sbrk sret Hclean
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd Hrel Hex1 Hex2.
  inversion Hex1; subst. inversion Hex2; subst.
  split; [intros _; reflexivity |].
  pose proof Hrel as (Hg & Htemp & Hperm).
  split; [exact Hg | split; [| exact Hperm]].
  intros id' Hunt. simpl in Hunt.
  destruct (Pos.eqb_spec id id') as [Heq | Hne].
  - subst id'. rewrite !PTree.gss.
    pose proof (Hclean Hunt _ _ _ _ _ Hrel) as Hu.
    f_equal. eapply bridge_eval_expr_noninterference; eassumption.
  - rewrite !PTree.gso by (intro Hc; apply Hne; symmetry; exact Hc).
    apply Htemp. exact Hunt.
Qed.

(** *** 4.3 [Sassign] non-interference (strong and weak updates via [ts_assign_aux]) *)

(** Strong [Sassign] non-interference: when [lv_is_singleton lv_info = true],
    every byte written by [Mem.store] lies inside [lv_data lv_info] (with
    [tzone_memb = true]), and when [cd = false] and all bits of [lv_indirect],
    [deps_data], [deps_indirect] agree, both executions write the same value
    to the same [(loc, ofs)].  Directly invokes [TaintDomain.ts_assign_aux_strong_sound],
    so a clean strong write can untaint [lv_data lv_info]! *)
Theorem bridge_ni_sassign_strong : forall fe env ge e lv rhs lvi ed pre
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint pre -> wf_lval_info lvi -> wf_deps ed ->
  lv_is_singleton lvi = true ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  exec_stmt fe ge e le1 m1 (Sassign lv rhs) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sassign lv rhs) t2 le2' m2' out2 ->
  (forall loc1 ofs1 bf1 v2_1 v1 chunk,
     eval_lvalue ge e le1 m1 lv loc1 ofs1 bf1 ->
     eval_expr ge e le1 m1 rhs v2_1 ->
     Cop.sem_cast v2_1 (typeof rhs) (typeof lv) m1 = Some v1 ->
     access_mode (typeof lv) = By_value chunk ->
     bf1 = Full /\
     forall b p, 0 <= b -> in_range env b p ->
       (b = Z.pos loc1 /\ Ptrofs.unsigned ofs1 <= p / 8 < Ptrofs.unsigned ofs1 + size_chunk chunk ->
        tzone_memb (lv_data lvi) b p = true) /\
       (tzone_memb (lv_data lvi) b p = true ->
        b = Z.pos loc1 /\ Ptrofs.unsigned ofs1 <= p / 8 < Ptrofs.unsigned ofs1 + size_chunk chunk)) ->
  (forall loc2 ofs2 bf2 v2_2 v2 chunk,
     eval_lvalue ge e le2 m2 lv loc2 ofs2 bf2 ->
     eval_expr ge e le2 m2 rhs v2_2 ->
     Cop.sem_cast v2_2 (typeof rhs) (typeof lv) m2 = Some v2 ->
     access_mode (typeof lv) = By_value chunk ->
     bf2 = Full /\
     forall b p, 0 <= b -> in_range env b p ->
       (b = Z.pos loc2 /\ Ptrofs.unsigned ofs2 <= p / 8 < Ptrofs.unsigned ofs2 + size_chunk chunk ->
        tzone_memb (lv_data lvi) b p = true)) ->
  (cd = false ->
   (forall b' p', 0 <= b' -> in_range env b' p' ->
      (gamma_tzone (lv_indirect lvi) b' p' \/
       gamma_tzone (deps_data ed) b' p' \/
       gamma_tzone (deps_indirect ed) b' p') ->
      mem_byte_view m1 b' p' = mem_byte_view m2 b' p') ->
   lval_untainted env ge e le1 m1 pre lv /\
   expr_untainted env ge e le1 m1 pre rhs) ->
  (exists chunk, access_mode (typeof lv) = By_value chunk) ->
  out1 = Out_normal /\ out2 = Out_normal /\
  clight_taint_rel env (mk_clight_taint (ts_assign_aux lvi ed (ct_mem pre)) (ct_temp pre))
    le1' m1' le2' m2' cd.
Proof.
  intros fe env ge e lv rhs lvi ed pre
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hwf Hlvi Hed Hsing Hrel Hex1 Hex2 Hcov1 Hcov2 Hdeps [chunk Hmode].
  inversion Hex1 as [ | ? ? ? ? ? loc1 ofs1 bf1 v2_1 v1 ? Hlv1 Hrhs1 Hcast1 Hass1 | | | | | | | | | | | | | | ]; subst.
  inversion Hex2 as [ | ? ? ? ? ? loc2 ofs2 bf2 v2_2 v2 ? Hlv2 Hrhs2 Hcast2 Hass2 | | | | | | | | | | | | | | ]; subst.
  destruct (Hcov1 loc1 ofs1 bf1 v2_1 v1 chunk Hlv1 Hrhs1 Hcast1 Hmode) as [Hbf1 Hzone1]. subst bf1.
  destruct (Hcov2 loc2 ofs2 bf2 v2_2 v2 chunk Hlv2 Hrhs2 Hcast2 Hmode) as [Hbf2 Hzone2]. subst bf2.
  inversion Hass1 as [? chunk1 ? Hm1 Hst1 | | ]; subst; try congruence.
  inversion Hass2 as [? chunk2 ? Hm2 Hst2 | | ]; subst; try congruence.
  assert (chunk1 = chunk) by congruence. subst chunk1.
  assert (chunk2 = chunk) by congruence. subst chunk2.
  apply mem_storev_inv in Hst1. apply mem_storev_inv in Hst2.
  pose proof Hrel as (Hg & Htemp & Hperm).
  split; [reflexivity | split; [reflexivity |]].
  split; [| split; [exact Htemp |]].
  - eapply ts_assign_aux_strong_sound; [exact Hwf | exact Hlvi | exact Hed | exact Hsing | exact Hg |].
    intros b p Hb Hr.
    destruct (tzone_memb (lv_data lvi) b p) eqn:Ezm.
    + intros Hcd0 Hagree.
      destruct (Hdeps Hcd0 Hagree) as [Hlu Hru].
      destruct (bridge_eval_lvalue_noninterference env ge e _ m1 _ m2 pre cd lv
                  loc1 ofs1 Full loc2 ofs2 Full Hrel Hlu Hlv1 Hlv2) as [Hloc [Hofs _]].
      subst loc2 ofs2.
      pose proof (bridge_eval_expr_noninterference env ge e _ m1 _ m2 pre cd rhs
                    v2_1 v2_2 Hrel Hru Hrhs1 Hrhs2) as Hv2.
      subst v2_2.
      rewrite (cop_sem_cast_same_perm v2_1 (typeof rhs) (typeof lv) m1 m2 Hperm) in Hcast1.
      assert (v1 = v2) by congruence. subst v2.
      destruct (proj2 (Hzone1 b p Hb Hr) Ezm) as [Hbl Hrng].
      eapply mem_store_byte_view_same; eassumption.
    + split.
      * eapply mem_store_byte_view_outside; [exact Hst1 |].
        destruct (Z.eq_dec b (Z.pos loc1)) as [Heqb | Hneb]; [| left; exact Hneb].
        destruct (Z_lt_ge_dec (p / 8) (Ptrofs.unsigned ofs1)) as [Hlt | Hge]; [right; left; exact Hlt |].
        destruct (Z_le_gt_dec (Ptrofs.unsigned ofs1 + size_chunk chunk) (p / 8)) as [Hge2 | Hlt2];
          [right; right; exact Hge2 |].
        exfalso.
        assert (Hzm : tzone_memb (lv_data lvi) b p = true)
          by (apply (proj1 (Hzone1 b p Hb Hr)); split; [exact Heqb | lia]).
        congruence.
      * eapply mem_store_byte_view_outside; [exact Hst2 |].
        destruct (Z.eq_dec b (Z.pos loc2)) as [Heqb | Hneb]; [| left; exact Hneb].
        destruct (Z_lt_ge_dec (p / 8) (Ptrofs.unsigned ofs2)) as [Hlt | Hge]; [right; left; exact Hlt |].
        destruct (Z_le_gt_dec (Ptrofs.unsigned ofs2 + size_chunk chunk) (p / 8)) as [Hge2 | Hlt2];
          [right; right; exact Hge2 |].
        exfalso.
        assert (Hzm : tzone_memb (lv_data lvi) b p = true)
          by (apply (Hzone2 b p Hb Hr); split; [exact Heqb | lia]).
        congruence.
  - eapply mem_same_perm_store; [| exact Hst1].
    apply mem_same_perm_sym.
    eapply mem_same_perm_store; [apply mem_same_perm_sym; exact Hperm | exact Hst2].
Qed.

(** Weak [Sassign] non-interference (imprecise locations, tainted pointer
    [*p = e], tainted array index [a[i] = e], weak bases):
    every byte written by either execution lies inside [lv_data lvi].
    Directly invokes [TaintDomain.ts_assign_aux_weak_sound]: a weak write
    may taint [lv_data lvi], and NEVER untaints existing taint. *)
Theorem bridge_ni_sassign_weak : forall fe env ge e lv rhs lvi ed pre
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint pre -> wf_lval_info lvi -> wf_deps ed ->
  lv_is_singleton lvi = false ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  exec_stmt fe ge e le1 m1 (Sassign lv rhs) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sassign lv rhs) t2 le2' m2' out2 ->
  (forall loc1 ofs1 bf1 v2_1 v1 chunk,
     eval_lvalue ge e le1 m1 lv loc1 ofs1 bf1 ->
     eval_expr ge e le1 m1 rhs v2_1 ->
     Cop.sem_cast v2_1 (typeof rhs) (typeof lv) m1 = Some v1 ->
     access_mode (typeof lv) = By_value chunk ->
     bf1 = Full /\
     forall b p, 0 <= b -> in_range env b p ->
       b = Z.pos loc1 ->
       Ptrofs.unsigned ofs1 <= p / 8 < Ptrofs.unsigned ofs1 + size_chunk chunk ->
       gamma_tzone (lv_data lvi) b p) ->
  (forall loc2 ofs2 bf2 v2_2 v2 chunk,
     eval_lvalue ge e le2 m2 lv loc2 ofs2 bf2 ->
     eval_expr ge e le2 m2 rhs v2_2 ->
     Cop.sem_cast v2_2 (typeof rhs) (typeof lv) m2 = Some v2 ->
     access_mode (typeof lv) = By_value chunk ->
     bf2 = Full /\
     forall b p, 0 <= b -> in_range env b p ->
       b = Z.pos loc2 ->
       Ptrofs.unsigned ofs2 <= p / 8 < Ptrofs.unsigned ofs2 + size_chunk chunk ->
       gamma_tzone (lv_data lvi) b p) ->
  (cd = false ->
   (forall b' p', 0 <= b' -> in_range env b' p' ->
      (gamma_tzone (lv_indirect lvi) b' p' \/
       gamma_tzone (deps_data ed) b' p' \/
       gamma_tzone (deps_indirect ed) b' p') ->
      mem_byte_view m1 b' p' = mem_byte_view m2 b' p') ->
   lval_untainted env ge e le1 m1 pre lv /\
   expr_untainted env ge e le1 m1 pre rhs) ->
  (exists chunk, access_mode (typeof lv) = By_value chunk) ->
  out1 = Out_normal /\ out2 = Out_normal /\
  clight_taint_rel env (mk_clight_taint (ts_assign_aux lvi ed (ct_mem pre)) (ct_temp pre))
    le1' m1' le2' m2' cd.
Proof.
  intros fe env ge e lv rhs lvi ed pre
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hwf Hlvi Hed Hweak Hrel Hex1 Hex2 Hcov1 Hcov2 Hdeps [chunk Hmode].
  inversion Hex1 as [ | ? ? ? ? ? loc1 ofs1 bf1 v2_1 v1 ? Hlv1 Hrhs1 Hcast1 Hass1 | | | | | | | | | | | | | | ]; subst.
  inversion Hex2 as [ | ? ? ? ? ? loc2 ofs2 bf2 v2_2 v2 ? Hlv2 Hrhs2 Hcast2 Hass2 | | | | | | | | | | | | | | ]; subst.
  destruct (Hcov1 loc1 ofs1 bf1 v2_1 v1 chunk Hlv1 Hrhs1 Hcast1 Hmode) as [Hbf1 Hzone1]. subst bf1.
  destruct (Hcov2 loc2 ofs2 bf2 v2_2 v2 chunk Hlv2 Hrhs2 Hcast2 Hmode) as [Hbf2 Hzone2]. subst bf2.
  inversion Hass1 as [? chunk1 ? Hm1 Hst1 | | ]; subst; try congruence.
  inversion Hass2 as [? chunk2 ? Hm2 Hst2 | | ]; subst; try congruence.
  assert (chunk1 = chunk) by congruence. subst chunk1.
  assert (chunk2 = chunk) by congruence. subst chunk2.
  apply mem_storev_inv in Hst1. apply mem_storev_inv in Hst2.
  pose proof Hrel as (Hg & Htemp & Hperm).
  split; [reflexivity | split; [reflexivity |]].
  split; [| split; [exact Htemp |]].
  - eapply ts_assign_aux_weak_sound; [exact Hwf | exact Hlvi | exact Hed | exact Hweak | exact Hg |].
    intros b p Hb Hr.
    destruct (Z.eqb b (Z.pos loc1) &&
              (Ptrofs.unsigned ofs1 <=? p / 8) &&
              (p / 8 <? Ptrofs.unsigned ofs1 + size_chunk chunk)) eqn:Ew1.
    + apply andb_true_iff in Ew1 as [Ew1a Hhi1].
      apply andb_true_iff in Ew1a as [Heq1 Hlo1].
      apply Z.eqb_eq in Heq1. apply Z.leb_le in Hlo1. apply Z.ltb_lt in Hhi1.
      right. split; [apply Hzone1; try assumption; lia |].
      intros Hcd0 Hagree.
      destruct (Hdeps Hcd0 Hagree) as [Hlu Hru].
      destruct (bridge_eval_lvalue_noninterference env ge e _ m1 _ m2 pre cd lv
                  loc1 ofs1 Full loc2 ofs2 Full Hrel Hlu Hlv1 Hlv2) as [Hloc [Hofs _]].
      subst loc2 ofs2.
      pose proof (bridge_eval_expr_noninterference env ge e _ m1 _ m2 pre cd rhs
                    v2_1 v2_2 Hrel Hru Hrhs1 Hrhs2) as Hv2.
      subst v2_2.
      rewrite (cop_sem_cast_same_perm v2_1 (typeof rhs) (typeof lv) m1 m2 Hperm) in Hcast1.
      assert (v1 = v2) by congruence. subst v2.
      eapply mem_store_byte_view_same; [exact Hst1 | exact Hst2 | exact Heq1 | lia].
    + destruct (Z.eqb b (Z.pos loc2) &&
                (Ptrofs.unsigned ofs2 <=? p / 8) &&
                (p / 8 <? Ptrofs.unsigned ofs2 + size_chunk chunk)) eqn:Ew2.
      * apply andb_true_iff in Ew2 as [Ew2a Hhi2].
        apply andb_true_iff in Ew2a as [Heq2 Hlo2].
        apply Z.eqb_eq in Heq2. apply Z.leb_le in Hlo2. apply Z.ltb_lt in Hhi2.
        right. split; [apply Hzone2; try assumption; lia |].
        intros Hcd0 Hagree.
        destruct (Hdeps Hcd0 Hagree) as [Hlu Hru].
        destruct (bridge_eval_lvalue_noninterference env ge e _ m1 _ m2 pre cd lv
                    loc1 ofs1 Full loc2 ofs2 Full Hrel Hlu Hlv1 Hlv2) as [Hloc [Hofs _]].
        subst loc2 ofs2.
        rewrite Heq2, Z.eqb_refl in Ew1.
        apply Z.leb_le in Hlo2. apply Z.ltb_lt in Hhi2.
        rewrite Hlo2, Hhi2 in Ew1. discriminate.
      * left. split.
        -- eapply mem_store_byte_view_outside; [exact Hst1 |].
           apply andb_false_iff in Ew1 as [Ew1a | Hhi1].
           ++ apply andb_false_iff in Ew1a as [Hne1 | Hlo1].
              ** left. apply Z.eqb_neq. exact Hne1.
              ** right; left. apply Z.leb_gt. exact Hlo1.
           ++ right; right. apply Z.ltb_ge. exact Hhi1.
        -- eapply mem_store_byte_view_outside; [exact Hst2 |].
           apply andb_false_iff in Ew2 as [Ew2a | Hhi2].
           ++ apply andb_false_iff in Ew2a as [Hne2 | Hlo2].
              ** left. apply Z.eqb_neq. exact Hne2.
              ** right; left. apply Z.leb_gt. exact Hlo2.
           ++ right; right. apply Z.ltb_ge. exact Hhi2.
  - eapply mem_same_perm_store; [| exact Hst1].
    apply mem_same_perm_sym.
    eapply mem_same_perm_store; [apply mem_same_perm_sym; exact Hperm | exact Hst2].
Qed.

(** *** 4.4 [Ssequence] non-interference *)
Theorem bridge_ni_ssequence : forall fe env ge e s1 s2 pre mid post_norm post_cont post_brk post_ret,
  clight_stmt_ni fe env ge e s1 pre mid post_cont post_brk post_ret ->
  clight_stmt_ni fe env ge e s2 mid post_norm post_cont post_brk post_ret ->
  forall le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2,
    clight_taint_rel env pre le1 m1 le2 m2 false ->
    exec_stmt fe ge e le1 m1 (Ssequence s1 s2) t1 le1' m1' out1 ->
    exec_stmt fe ge e le2 m2 (Ssequence s1 s2) t2 le2' m2' out2 ->
    clight_out_ni env post_norm post_cont post_brk post_ret le1' m1' out1 le2' m2' out2 false.
Proof.
  intros fe env ge e s1 s2 pre mid post_norm post_cont post_brk post_ret Hs1 Hs2
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 Hrel Hex1 Hex2.
  inversion Hex1 as [ | | | | | ? ? ? ? ? t1a le1a m1a t1b le1b m1b out1b Hs1_1 Hs2_1
                      | ? ? ? ? ? t1a le1a m1a out1a Hs1_1 Hne1 | | | | | | | | | ]; subst;
  inversion Hex2 as [ | | | | | ? ? ? ? ? t2a le2a m2a t2b le2b m2b out2b Hs1_2 Hs2_2
                      | ? ? ? ? ? t2a le2a m2a out2a Hs1_2 Hne2 | | | | | | | | | ]; subst.
  - destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hs1_1 Hs1_2) as [_ Hmid].
    exact (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hmid Hs2_1 Hs2_2).
  - destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hs1_1 Hs1_2) as [Hout _].
    exfalso. apply Hne2. symmetry. exact (Hout eq_refl).
  - destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hs1_1 Hs1_2) as [Hout _].
    exfalso. apply Hne1. exact (Hout eq_refl).
  - destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hs1_1 Hs1_2) as [Hout Hst].
    split; [exact Hout | destruct out1, out2; try contradiction; exact Hst].
Qed.

(** *** 4.5 [Sifthenelse] non-interference: untainted vs tainted condition *)

(** Untainted condition: both executions evaluate [cond] to the exact same
    boolean [b1 = b2], take the same branch, and preserve non-interference
    into the joined post-state. *)
Theorem bridge_ni_sifthenelse_untainted : forall fe env ge e cond s1 s2 pre
    post1 post2 scont1 scont2 sbrk1 sbrk2 sret1 sret2
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint post1 -> wf_clight_taint post2 ->
  wf_clight_taint scont1 -> wf_clight_taint scont2 ->
  wf_clight_taint sbrk1 -> wf_clight_taint sbrk2 ->
  wf_clight_taint sret1 -> wf_clight_taint sret2 ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  expr_untainted env ge e le1 m1 pre cond ->
  clight_stmt_ni fe env ge e s1 pre post1 scont1 sbrk1 sret1 ->
  clight_stmt_ni fe env ge e s2 pre post2 scont2 sbrk2 sret2 ->
  exec_stmt fe ge e le1 m1 (Sifthenelse cond s1 s2) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sifthenelse cond s1 s2) t2 le2' m2' out2 ->
  clight_out_ni env (ct_join post1 post2) (ct_join scont1 scont2)
    (ct_join sbrk1 sbrk2) (ct_join sret1 sret2)
    le1' m1' out1 le2' m2' out2 cd.
Proof.
  intros fe env ge e cond s1 s2 pre post1 post2 scont1 scont2 sbrk1 sbrk2 sret1 sret2
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hp1 Hp2 Hc1 Hc2 Hb1 Hb2 Hr1 Hr2 Hrel Hu Hs1 Hs2 Hex1 Hex2.
  inversion Hex1 as [ | | | | | | | ? ? ? ? ? ? v1 b1 ? ? ? ? Hevc1 Hbool1 Hbr1 | | | | | | | | ]; subst.
  inversion Hex2 as [ | | | | | | | ? ? ? ? ? ? v2 b2 ? ? ? ? Hevc2 Hbool2 Hbr2 | | | | | | | | ]; subst.
  pose proof (bridge_eval_expr_noninterference env ge e le1 m1 le2 m2 pre cd cond v1 v2 Hrel Hu Hevc1 Hevc2) as Hv.
  subst v2.
  destruct Hrel as (Hg & Htemp & Hperm).
  assert (Hrel_full : clight_taint_rel env pre le1 m1 le2 m2 cd) by (split; [exact Hg | split; assumption]).
  rewrite (cop_bool_val_same_perm v1 (typeof cond) m1 m2 Hperm) in Hbool1.
  assert (Hb : b1 = b2) by congruence. subst b2.
  destruct b1.
  - destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel_full Hbr1 Hbr2) as [Hout Hst].
    split; [exact Hout |].
    destruct out1, out2; try exact Hst;
      apply clight_taint_rel_join_l; assumption.
  - destruct (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel_full Hbr1 Hbr2) as [Hout Hst].
    split; [exact Hout |].
    destruct out1, out2; try exact Hst;
      apply clight_taint_rel_join_r; assumption.
Qed.

(** Tainted condition: even when [cond] evaluates to DIFFERENT booleans
    ([b1 <> b2]) so execution 1 takes [s1] and execution 2 takes [s2],
    [TaintDomain.ts_assume] activates the tainted control scope, both
    branches are confined to [post1] / [post2], and joining them into
    [ct_join post1 post2] preserves non-interference on every [Untainted]
    location! *)
Theorem bridge_ni_sifthenelse_tainted : forall fe env ge e postdom cur_stmt cond_z cond s1 s2
    pre post1 post2 le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint pre -> wf_tzone cond_z ->
  wf_clight_taint post1 -> wf_clight_taint post2 ->
  let pre_ass := mk_clight_taint (ts_assume postdom cur_stmt cond_z (ct_mem pre)) (ct_temp pre) in
  ct_le pre_ass post1 ->
  ct_le pre_ass post2 ->
  ts_is_in_tainted_scope (ct_mem pre_ass) = true ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  clight_stmt_confined fe env ge e s1 post1 ->
  clight_stmt_confined fe env ge e s2 post2 ->
  exec_stmt fe ge e le1 m1 (Sifthenelse cond s1 s2) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sifthenelse cond s1 s2) t2 le2' m2' out2 ->
  clight_taint_rel env (ct_join post1 post2) le1' m1' le2' m2' true.
Proof.
  intros fe env ge e postdom cur_stmt cond_z cond s1 s2 pre post1 post2
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hwpre Hwcz Hwp1 Hwp2 pre_ass Hle1 Hle2 Hscope Hrel Hc1 Hc2 Hex1 Hex2.
  inversion Hex1 as [ | | | | | | | ? ? ? ? ? ? v1 b1 ? ? ? ? Hevc1 Hbool1 Hbr1 | | | | | | | | ]; subst.
  inversion Hex2 as [ | | | | | | | ? ? ? ? ? ? v2 b2 ? ? ? ? Hevc2 Hbool2 Hbr2 | | | | | | | | ]; subst.
  assert (Hwass : wf_clight_taint pre_ass).
  { unfold wf_clight_taint, pre_ass; simpl. apply ts_assume_wf. exact Hwpre. }
  assert (Hwj : wf_clight_taint (ct_join post1 post2)) by (apply ct_join_wf; assumption).
  assert (Hrel_ass : clight_taint_rel env pre_ass le1 m1 le2 m2 true).
  { destruct Hrel as ([Hmem _] & Htemp & Hperm).
    split; [split | split; [exact Htemp | exact Hperm]].
    - intros b p Hb Hr Hnd Hnc. apply Hmem; try assumption;
        unfold pre_ass, ts_assume, ts_filter_assumes in *; simpl in *;
        destruct (ts_intersects (mk_single_taint (ts_data (ct_mem pre)) (ts_control (ct_mem pre))
                    (ss_filter (fun s => negb (postdom cur_stmt s)) (ts_assumes (ct_mem pre)))
                    (ts_tainted_call (ct_mem pre))) cond_z &&
                  negb (ts_tainted_call (ct_mem pre))); exact Hnd || exact Hnc.
    - intros _. exact Hscope. }
  assert (Hrel_j : clight_taint_rel env (ct_join post1 post2) le1 m1 le2 m2 true).
  { apply clight_taint_rel_join_l; [exact Hwp1 | exact Hwp2 |].
    eapply clight_taint_rel_weaken; [exact Hwass | exact Hwp1 | exact Hle1 | exact Hrel_ass]. }
  assert (Hconf1 : clight_state_confined env (ct_join post1 post2) le1 m1 le1' m1').
  { destruct b1.
    - eapply clight_state_confined_join_l; [exact Hwp1 | exact Hwp2 | exact (Hc1 _ _ _ _ _ _ Hbr1)].
    - eapply clight_state_confined_join_r; [exact Hwp1 | exact Hwp2 | exact (Hc2 _ _ _ _ _ _ Hbr1)]. }
  assert (Hconf2 : clight_state_confined env (ct_join post1 post2) le2 m2 le2' m2').
  { destruct b2.
    - eapply clight_state_confined_join_l; [exact Hwp1 | exact Hwp2 | exact (Hc1 _ _ _ _ _ _ Hbr2)].
    - eapply clight_state_confined_join_r; [exact Hwp1 | exact Hwp2 | exact (Hc2 _ _ _ _ _ _ Hbr2)]. }
  destruct Hrel_j as ([Hmem Hcdj] & Htemp & Hperm).
  destruct Hconf1 as (Hm1 & Ht1 & Hp1), Hconf2 as (Hm2 & Ht2 & Hp2).
  split.
  - split; [| exact Hcdj].
    intros b p Hb Hr Hnd Hnc.
    rewrite (Hm1 b p Hb Hr Hnd Hnc), (Hm2 b p Hb Hr Hnd Hnc).
    apply Hmem; assumption.
  - split.
    + intros id Hu. rewrite (Ht1 id Hu), (Ht2 id Hu). apply Htemp. exact Hu.
    + eapply mem_same_perm_trans; [exact Hp1 |].
      eapply mem_same_perm_trans; [exact Hperm |].
      apply mem_same_perm_sym. exact Hp2.
Qed.

(** *** 4.6 [Sloop] non-interference: lockstep invariant & confined tainted loop *)

Lemma bridge_sloop_lockstep_ind : forall fe env ge e s1 s2 inv mid sbrk sret,
  clight_stmt_ni fe env ge e s1 inv mid mid sbrk sret ->
  clight_stmt_ni fe env ge e s2 mid inv inv sbrk sret ->
  forall le1 m1 t1 le1' m1' out1,
    exec_stmt fe ge e le1 m1 (Sloop s1 s2) t1 le1' m1' out1 ->
    forall le2 m2 t2 le2' m2' out2,
      exec_stmt fe ge e le2 m2 (Sloop s1 s2) t2 le2' m2' out2 ->
      clight_taint_rel env inv le1 m1 le2 m2 false ->
      clight_out_ni env sbrk inv inv sret le1' m1' out1 le2' m2' out2 false.
Proof.
  intros fe env ge e s1 s2 inv mid sbrk sret Hs1 Hs2 le1 m1 t1 le1' m1' out1 Hex1.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex1; intros leB mB tB leB' mB' outB Hex2 Hrel; try discriminate.
  - (* exec_Sloop_stop1 *)
    inversion Hstmt; subst s0 s3.
    inversion Hex2 as [ | | | | | | | | | | | |
                        ? ? ? ? ? ? ? ? outB' ? H2_1 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? outB2 ? H2_1 Hcont2 H2_2 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? ? ? ? ? H2_1 Hcont2 H2_2 H2_3 | ]; subst.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1 H2_1) as [Hout Hst].
      pose proof (Hout eq_refl) as Heq. subst outB'.
      inversion H; subst; inversion Hstop2; subst;
        (split; [intros _; reflexivity | exact Hst]).
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1 H2_1) as [Hout _].
      pose proof (Hout eq_refl) as Heq. subst outB1.
      inversion H; subst; inversion Hcont2.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1 H2_1) as [Hout _].
      pose proof (Hout eq_refl) as Heq. subst outB1.
      inversion H; subst; inversion Hcont2.
  - (* exec_Sloop_stop2 *)
    inversion Hstmt; subst s0 s3.
    inversion Hex2 as [ | | | | | | | | | | | |
                        ? ? ? ? ? ? ? ? outB' ? H2_1 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? outB2 ? H2_1 Hcont2 H2_2 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? ? ? ? ? H2_1 Hcont2 H2_2 H2_3 | ]; subst.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout _].
      pose proof (Hout eq_refl) as Heq. subst outB'.
      inversion H; subst; inversion Hstop2.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout1 Hmid].
      pose proof (Hout1 eq_refl) as Heq1. subst outB1.
      assert (Hmid' : clight_taint_rel env mid _ _ _ _ false) by (inversion H; subst; exact Hmid).
      destruct (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hmid' Hex1_2 H2_2) as [Hout2 Hst2].
      pose proof (Hout2 eq_refl) as Heq2. subst outB2.
      inversion H0; subst; inversion Hstop2; subst;
        (split; [intros _; reflexivity | exact Hst2]).
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout1 Hmid].
      pose proof (Hout1 eq_refl) as Heq1. subst outB1.
      assert (Hmid' : clight_taint_rel env mid _ _ _ _ false) by (inversion H; subst; exact Hmid).
      destruct (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hmid' Hex1_2 H2_2) as [Hout2 _].
      pose proof (Hout2 eq_refl) as Heq2. subst out2.
      inversion H0.
  - (* exec_Sloop_loop *)
    inversion Hstmt; subst s0 s3.
    inversion Hex2 as [ | | | | | | | | | | | |
                        ? ? ? ? ? ? ? ? outB' ? H2_1 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? outB2 ? H2_1 Hcont2 H2_2 Hstop2
                      | ? ? ? ? ? ? ? ? outB1 ? ? ? ? ? ? ? H2_1 Hcont2 H2_2 H2_3 | ]; subst.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout _].
      pose proof (Hout eq_refl) as Heq. subst outB'.
      inversion H; subst; inversion Hstop2.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout1 Hmid].
      pose proof (Hout1 eq_refl) as Heq1. subst outB1.
      assert (Hmid' : clight_taint_rel env mid _ _ _ _ false) by (inversion H; subst; exact Hmid).
      destruct (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hmid' Hex1_2 H2_2) as [Hout2 _].
      pose proof (Hout2 eq_refl) as Heq2. subst outB2.
      inversion Hstop2.
    + destruct (Hs1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel Hex1_1 H2_1) as [Hout1 Hmid].
      pose proof (Hout1 eq_refl) as Heq1. subst outB1.
      assert (Hmid' : clight_taint_rel env mid _ _ _ _ false) by (inversion H; subst; exact Hmid).
      destruct (Hs2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hmid' Hex1_2 H2_2) as [_ Hinv'].
      exact (IHHex1_3 Hs1 Hs2 eq_refl _ _ _ _ _ _ H2_3 Hinv').
Qed.

Theorem bridge_ni_sloop_lockstep : forall fe env ge e s1 s2 inv mid sbrk sret
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2,
  clight_stmt_ni fe env ge e s1 inv mid mid sbrk sret ->
  clight_stmt_ni fe env ge e s2 mid inv inv sbrk sret ->
  clight_taint_rel env inv le1 m1 le2 m2 false ->
  exec_stmt fe ge e le1 m1 (Sloop s1 s2) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sloop s1 s2) t2 le2' m2' out2 ->
  clight_out_ni env sbrk inv inv sret le1' m1' out1 le2' m2' out2 false.
Proof.
  intros fe env ge e s1 s2 inv mid sbrk sret
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 Hs1 Hs2 Hrel Hex1 Hex2.
  eapply bridge_sloop_lockstep_ind; eassumption.
Qed.

(** Confined tainted [Sloop] non-interference: even if execution 1 and
    execution 2 run different numbers of iterations (e.g. a tainted break
    condition), if [s1] and [s2] are confined to loop invariant [inv], then
    every [Untainted] location in [inv] agrees in both post-states! *)
Theorem bridge_ni_sloop_confined : forall fe env ge e s1 s2 pre inv
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint pre -> wf_clight_taint inv ->
  ct_le pre inv ->
  ts_is_in_tainted_scope (ct_mem inv) = true ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  clight_stmt_confined fe env ge e s1 inv ->
  clight_stmt_confined fe env ge e s2 inv ->
  exec_stmt fe ge e le1 m1 (Sloop s1 s2) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Sloop s1 s2) t2 le2' m2' out2 ->
  clight_taint_rel env inv le1' m1' le2' m2' true.
Proof.
  intros fe env ge e s1 s2 pre inv
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hwpre Hwinv Hle Hscope Hrel Hc1 Hc2 Hex1 Hex2.
  pose proof (bridge_confined_sloop fe env ge e s1 s2 inv Hc1 Hc2) as Hcloop.
  eapply clight_confined_pair_sound;
    [exact Hwpre | exact Hwinv | exact Hle | exact Hrel
    | exact (Hcloop _ _ _ _ _ _ Hex1)
    | exact (Hcloop _ _ _ _ _ _ Hex2)
    | intros _; exact Hscope].
Qed.

(** *** 4.7 [Scall] and [eval_funcall] non-interference *)

(** Helper: [Mem.free_list] preserves memory contents identically (only
    permissions change). *)
Lemma mem_free_list_contents : forall l m m',
  Mem.free_list m l = Some m' ->
  Mem.mem_contents m' = Mem.mem_contents m.
Proof.
  induction l as [| [[blk lo] hi] r IH]; intros m m' Hfl; simpl in Hfl.
  - inversion Hfl; subst. reflexivity.
  - destruct (Mem.free m blk lo hi) as [m1 |] eqn:Hf; [| discriminate].
    rewrite (IH m1 m' Hfl).
    rewrite (Mem.free_result _ _ _ _ _ Hf). reflexivity.
Qed.

Lemma mem_free_list_byte_view : forall l m m' b p,
  Mem.free_list m l = Some m' ->
  mem_byte_view m' b p = mem_byte_view m b p.
Proof.
  intros l m m' b p Hfl. unfold mem_byte_view.
  rewrite (mem_free_list_contents l m m' Hfl). reflexivity.
Qed.

(** Internal function call non-interference over [ClightBigstep.eval_funcall]:
    bridges [TaintDomain.ts_start_call] and [TaintDomain.ts_finalize_call]
    with [eval_funcall_internal] ([function_entry], [exec_stmt (fn_body f)],
    [outcome_result_value], and [Mem.free_list]). *)
Theorem bridge_ni_eval_funcall_internal : forall fe env ge f pre post_body res_tk
    m1 vargs1 t1 m1' vres1 m2 vargs2 t2 m2' vres2 cd_body,
  eval_funcall fe ge m1 (Internal f) vargs1 t1 m1' vres1 ->
  eval_funcall fe ge m2 (Internal f) vargs2 t2 m2' vres2 ->
  (forall e1 le1 m1_e e2 le2 m2_e,
     fe ge f vargs1 m1 e1 le1 m1_e ->
     fe ge f vargs2 m2 e2 le2 m2_e ->
     e1 = e2 /\
     clight_taint_rel env pre le1 m1_e le2 m2_e cd_body) ->
  (forall e le1 m1_e le1_b m1_b out1 le2 m2_e le2_b m2_b out2 t1' t2',
     clight_taint_rel env pre le1 m1_e le2 m2_e cd_body ->
     exec_stmt fe ge e le1 m1_e (fn_body f) t1' le1_b m1_b out1 ->
     exec_stmt fe ge e le2 m2_e (fn_body f) t2' le2_b m2_b out2 ->
     clight_taint_rel env post_body le1_b m1_b le2_b m2_b false /\
     (res_tk = Untainted ->
      forall vr1 vr2,
        outcome_result_value out1 (fn_return f) vr1 m1_b ->
        outcome_result_value out2 (fn_return f) vr2 m2_b ->
        vr1 = vr2)) ->
  (forall e m1_b m1_f m2_b m2_f,
     mem_same_perm m1_b m2_b ->
     Mem.free_list m1_b (blocks_of_env ge e) = Some m1_f ->
     Mem.free_list m2_b (blocks_of_env ge e) = Some m2_f ->
     mem_same_perm m1_f m2_f) ->
  gamma_single_rel env (ct_mem post_body) (mem_byte_view m1') (mem_byte_view m2') false /\
  mem_same_perm m1' m2' /\
  (res_tk = Untainted -> vres1 = vres2).
Proof.
  intros fe env ge f pre post_body res_tk
         m1 vargs1 t1 m1' vres1 m2 vargs2 t2 m2' vres2 cd_body
         Hfc1 Hfc2 Hentry Hbody Hfree.
  inversion Hfc1 as [? ? ? ? e1 le1_1 le1_2 m1_1 m1_2 out1 ? ? Hfe1 Hex1 Hres1 Hfl1 | ]; subst.
  inversion Hfc2 as [? ? ? ? e2 le2_1 le2_2 m2_1 m2_2 out2 ? ? Hfe2 Hex2 Hres2 Hfl2 | ]; subst.
  destruct (Hentry e1 le1_1 m1_1 e2 le2_1 m2_1 Hfe1 Hfe2) as [He Hpre].
  subst e2.
  destruct (Hbody e1 le1_1 m1_1 le1_2 m1_2 out1 le2_1 m2_1 le2_2 m2_2 out2 t1 t2 Hpre Hex1 Hex2)
    as [([Hmem _] & _ & Hperm) Hrv].
  split.
  - split; [| discriminate].
    intros b p Hb Hr Hnd Hnc.
    rewrite (mem_free_list_byte_view _ _ _ b p Hfl1),
            (mem_free_list_byte_view _ _ _ b p Hfl2).
    apply Hmem; assumption.
  - split.
    + exact (Hfree e1 m1_2 m1' m2_2 m2' Hperm Hfl1 Hfl2).
    + intros Hunt. exact (Hrv Hunt vres1 vres2 Hres1 Hres2).
Qed.

(** [Scall] non-interference with untainted callee expression:
    both executions resolve the same function [f1 = f2], invoke
    [eval_funcall], restore caller control scope via
    [TaintDomain.ts_finalize_call], and update [optid] via [set_opttemp]. *)
Theorem bridge_ni_scall_untainted_callee : forall fe env ge e optid fn al
    pre post_call res_tk le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  expr_untainted env ge e le1 m1 pre fn ->
  exec_stmt fe ge e le1 m1 (Scall optid fn al) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Scall optid fn al) t2 le2' m2' out2 ->
  (forall f vargs1 vargs2 m1f m2f vr1 vr2 t1' t2',
     eval_funcall fe ge m1 f vargs1 t1' m1f vr1 ->
     eval_funcall fe ge m2 f vargs2 t2' m2f vr2 ->
     gamma_single_rel env post_call (mem_byte_view m1f) (mem_byte_view m2f) false /\
     mem_same_perm m1f m2f /\
     (res_tk = Untainted -> vr1 = vr2)) ->
  out1 = Out_normal /\ out2 = Out_normal /\
  clight_taint_rel env
    (ct_set_opttemp optid res_tk
       (mk_clight_taint (ts_finalize_call (ct_mem pre) post_call) (ct_temp pre)))
    le1' m1' le2' m2' cd.
Proof.
  intros fe env ge e optid fn al pre post_call res_tk
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hrel Hufn Hex1 Hex2 Hfc_ni.
  inversion Hex1 as [ | | | ? ? ? ? ? ? tyargs1 tyres1 cc1 vf1 vargs1 f1 ? ? vr1
                        Hcf1 Hevf1 Heva1 Hfind1 Hty1 Hfc1 | | | | | | | | | | | | ]; subst.
  inversion Hex2 as [ | | | ? ? ? ? ? ? tyargs2 tyres2 cc2 vf2 vargs2 f2 ? ? vr2
                        Hcf2 Hevf2 Heva2 Hfind2 Hty2 Hfc2 | | | | | | | | | | | | ]; subst.
  pose proof (bridge_eval_expr_noninterference env ge e le1 m1 le2 m2 pre cd fn vf1 vf2 Hrel Hufn Hevf1 Hevf2) as Hvf.
  subst vf2.
  assert (Hf : f1 = f2) by congruence. subst f2.
  destruct (Hfc_ni f1 vargs1 vargs2 m1' m2' vr1 vr2 t1 t2 Hfc1 Hfc2) as (Hpost & Hperm & Hvr).
  destruct Hrel as ([_ Hcd] & Htemp & _).
  split; [reflexivity | split; [reflexivity |]].
  split; [| split].
  - destruct optid; simpl; apply ts_finalize_call_sound; [exact Hpost | exact Hcd | exact Hpost | exact Hcd].
  - destruct optid as [id |]; simpl.
    + intros id' Hunt. destruct (Pos.eqb_spec id id') as [Heq | Hne].
      * subst id'. rewrite !PTree.gss. f_equal. apply Hvr. exact Hunt.
      * rewrite !PTree.gso by (intro Hc; apply Hne; symmetry; exact Hc).
        apply Htemp. exact Hunt.
    + exact Htemp.
  - exact Hperm.
Qed.

(** [Scall] non-interference with a tainted indirect callee function pointer
    (directly formalizing the fix for GitHub #44: [fp = secret ? f1 : f2; fp();]):
    even when execution 1 calls [f1] and execution 2 calls [f2] with [f1 <> f2],
    [TaintDomain.ts_start_call] sets [ts_tainted_call = true], confining both
    callees to [post_call], and restoring the caller scope via
    [TaintDomain.ts_finalize_call] preserves non-interference on every
    [Untainted] location (while marking [optid] as [Indirect]). *)
Theorem bridge_ni_scall_tainted_callee : forall fe env ge e optid fn al
    postdom call_stmt callee_z args pre post_call
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd,
  wf_clight_taint pre -> wf_tzone callee_z -> wf_single post_call ->
  ts_is_included (ts_start_call postdom call_stmt callee_z args (ct_mem pre)) post_call = true ->
  ts_is_included (ct_mem pre) post_call = true ->
  clight_taint_rel env pre le1 m1 le2 m2 cd ->
  exec_stmt fe ge e le1 m1 (Scall optid fn al) t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 (Scall optid fn al) t2 le2' m2' out2 ->
  (forall f m vargs t' mf vr,
     eval_funcall fe ge m f vargs t' mf vr ->
     (forall b p, 0 <= b -> in_range env b p ->
        ~ gamma_tzone (ts_data post_call) b p ->
        ~ gamma_tzone (ts_control post_call) b p ->
        mem_byte_view mf b p = mem_byte_view m b p) /\
     mem_same_perm mf m) ->
  out1 = Out_normal /\ out2 = Out_normal /\
  clight_taint_rel env
    (ct_set_opttemp optid Indirect
       (mk_clight_taint (ts_finalize_call (ct_mem pre) post_call) (ct_temp pre)))
    le1' m1' le2' m2' cd.
Proof.
  intros fe env ge e optid fn al postdom call_stmt callee_z args pre post_call
         le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 cd
         Hwpre Hwcz Hwpost _ Hinc Hrel Hex1 Hex2 Hfc_conf.
  inversion Hex1 as [ | | | ? ? ? ? ? ? tyargs1 tyres1 cc1 vf1 vargs1 f1 ? ? vr1
                        Hcf1 Hevf1 Heva1 Hfind1 Hty1 Hfc1 | | | | | | | | | | | | ]; subst.
  inversion Hex2 as [ | | | ? ? ? ? ? ? tyargs2 tyres2 cc2 vf2 vargs2 f2 ? ? vr2
                        Hcf2 Hevf2 Heva2 Hfind2 Hty2 Hfc2 | | | | | | | | | | | | ]; subst.
  destruct (Hfc_conf f1 m1 vargs1 t1 m1' vr1 Hfc1) as [Hm1 Hp1].
  destruct (Hfc_conf f2 m2 vargs2 t2 m2' vr2 Hfc2) as [Hm2 Hp2].
  destruct Hrel as (Hg & Htemp & Hperm).
  pose proof (ts_is_included_sound memval env (ct_mem pre) post_call
                (mem_byte_view m1) (mem_byte_view m2) cd Hwpre Hwpost Hinc Hg) as [Hmem_p _].
  destruct Hg as [_ Hcd].
  split; [reflexivity | split; [reflexivity |]].
  split; [| split].
  - destruct optid; simpl; apply ts_finalize_call_sound;
      try exact Hcd;
      (split; [| discriminate]; intros b p Hb Hr Hnd Hnc;
       rewrite (Hm1 b p Hb Hr Hnd Hnc), (Hm2 b p Hb Hr Hnd Hnc);
       apply Hmem_p; assumption).
  - destruct optid as [id |]; simpl.
    + intros id' Hunt. destruct (Pos.eqb_spec id id') as [Heq | Hne]; [discriminate |].
      rewrite !PTree.gso by (intro Hc; apply Hne; symmetry; exact Hc).
      apply Htemp. exact Hunt.
    + exact Htemp.
  - eapply mem_same_perm_trans; [exact Hp1 |].
    eapply mem_same_perm_trans; [exact Hperm |].
    apply mem_same_perm_sym. exact Hp2.
Qed.

(** ========================================================================= *)
(** Section 5: Concrete end-to-end worked Clight non-interference examples    *)
(** ========================================================================= *)

(** *** Example 1: Direct data flow + untouched clean variable

<<
    // secret (temp 1, Direct) differs between run 1 and run 2;
    // clean  (temp 2, Untainted) agrees between run 1 and run 2.
    y = secret;   // temp 3 -> Direct
    z = clean;    // temp 4 -> Untainted
>>
    End-to-end over [ClightBigstep.exec_stmt]: [z] agrees in both runs! *)

Definition ex1_ty : type := Tint I32 Signed noattr.
Definition ex1_secret : ident := 1%positive.
Definition ex1_clean : ident := 2%positive.
Definition ex1_y : ident := 3%positive.
Definition ex1_z : ident := 4%positive.

Definition ex1_prog : statement :=
  Ssequence
    (Sset ex1_y (Etempvar ex1_secret ex1_ty))
    (Sset ex1_z (Etempvar ex1_clean ex1_ty)).

Definition ex1_pre_temp (id : ident) : taint_kind :=
  if Pos.eqb id ex1_secret then Direct else Untainted.

Definition ex1_pre : clight_taint_state :=
  mk_clight_taint ts_empty ex1_pre_temp.

Definition ex1_mid : clight_taint_state :=
  ct_set_temp ex1_y Direct ex1_pre.

Definition ex1_post : clight_taint_state :=
  ct_set_temp ex1_z Untainted ex1_mid.

Theorem bridge_example1_direct_flow_ni : forall fe env ge e
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2,
  clight_taint_rel env ex1_pre le1 m1 le2 m2 false ->
  exec_stmt fe ge e le1 m1 ex1_prog t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 ex1_prog t2 le2' m2' out2 ->
  out1 = Out_normal /\ out2 = Out_normal /\
  le1' ! ex1_z = le2' ! ex1_z.
Proof.
  intros fe env ge e le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 Hrel Hex1 Hex2.
  assert (Hs1 : clight_stmt_ni fe env ge e (Sset ex1_y (Etempvar ex1_secret ex1_ty))
                  ex1_pre ex1_mid ex1_pre ex1_pre ex1_pre).
  { apply bridge_ni_sset. intros H. discriminate. }
  assert (Hs2 : clight_stmt_ni fe env ge e (Sset ex1_z (Etempvar ex1_clean ex1_ty))
                  ex1_mid ex1_post ex1_pre ex1_pre ex1_pre).
  { apply bridge_ni_sset. intros _ l1 mm1 l2 mm2 cd _. constructor. reflexivity. }
  pose proof (bridge_ni_ssequence fe env ge e
                (Sset ex1_y (Etempvar ex1_secret ex1_ty))
                (Sset ex1_z (Etempvar ex1_clean ex1_ty))
                ex1_pre ex1_mid ex1_post ex1_pre ex1_pre ex1_pre
                Hs1 Hs2
                le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2
                Hrel Hex1 Hex2) as [Hout Hni].
  inversion Hex1 as [ | | | | | ? ? ? ? ? ? ? ? ? ? ? ? H1a H1b | ? ? ? ? ? ? ? ? ? H1a Hne1 | | | | | | | | | ]; subst.
  - inversion H1b; subst.
    pose proof (Hout eq_refl) as Ho2. subst out2.
    split; [reflexivity | split; [reflexivity |]].
    eapply clight_taint_rel_untainted_temp_agree; [exact Hni | reflexivity].
  - inversion H1a; subst. exfalso. apply Hne1. reflexivity.
Qed.

(** *** Example 2: Tainted branch ([if (secret) { y = 1; } else { y = 2; }])

<<
    // secret (temp 1, Direct) differs between run 1 and run 2 -> opposite branches!
    // clean  (temp 2, Untainted) is untouched in both branches.
    if (secret) { y = 1; } else { y = 2; }
>>
    End-to-end over [ClightBigstep.exec_stmt]: even when run 1 takes the
    true branch and run 2 takes the false branch, [clean] (marked [Untainted]
    in the joined post-state) agrees in both post-states! *)

Definition ex2_prog : statement :=
  Sifthenelse
    (Etempvar ex1_secret ex1_ty)
    (Sset ex1_y (Econst_int (Int.repr 1) ex1_ty))
    (Sset ex1_y (Econst_int (Int.repr 2) ex1_ty)).

Definition ex2_pre : clight_taint_state :=
  mk_clight_taint
    (mk_single_taint tz_top tz_bottom ss_empty false)
    ex1_pre_temp.

Definition ex2_post : clight_taint_state :=
  mk_clight_taint
    (mk_single_taint tz_top tz_bottom (ps_singleton 1) false)
    (fun id => if Pos.eqb id ex1_secret then Direct
               else if Pos.eqb id ex1_y then Indirect
               else Untainted).

Theorem bridge_example2_tainted_branch_ni : forall fe env ge e
    le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2,
  clight_taint_rel env ex2_pre le1 m1 le2 m2 false ->
  exec_stmt fe ge e le1 m1 ex2_prog t1 le1' m1' out1 ->
  exec_stmt fe ge e le2 m2 ex2_prog t2 le2' m2' out2 ->
  le1' ! ex1_clean = le2' ! ex1_clean.
Proof.
  intros fe env ge e le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 Hrel Hex1 Hex2.
  assert (Hwpre : wf_clight_taint ex2_pre).
  { split; [apply tz_top_wf | split; [apply tz_bottom_wf | apply ss_empty_wf]]. }
  assert (Hwpost : wf_clight_taint ex2_post).
  { split; [apply tz_top_wf | split; [apply tz_bottom_wf | apply wf_ps_singleton]]. }
  assert (Hle : ct_le
                  (mk_clight_taint
                     (ts_assume (fun _ _ => false) 1 tz_top (ct_mem ex2_pre))
                     (ct_temp ex2_pre))
                  ex2_post).
  { split.
    - vm_compute. reflexivity.
    - intros id. unfold ex2_pre, ex1_pre_temp, ex2_post, taint_le, taint_rank; cbn [ct_temp].
      destruct (Pos.eqb id ex1_secret), (Pos.eqb id ex1_y); simpl; lia. }
  assert (Hc1 : clight_stmt_confined fe env ge e
                  (Sset ex1_y (Econst_int (Int.repr 1) ex1_ty)) ex2_post).
  { intros le m t le' m' out Hex. inversion Hex; subst.
    split; [intros; reflexivity | split; [| apply mem_same_perm_refl]].
    intros id Hu. rewrite PTree.gso; [reflexivity |].
    intro Heq. subst id. simpl in Hu. discriminate. }
  assert (Hc2 : clight_stmt_confined fe env ge e
                  (Sset ex1_y (Econst_int (Int.repr 2) ex1_ty)) ex2_post).
  { intros le m t le' m' out Hex. inversion Hex; subst.
    split; [intros; reflexivity | split; [| apply mem_same_perm_refl]].
    intros id Hu. rewrite PTree.gso; [reflexivity |].
    intro Heq. subst id. simpl in Hu. discriminate. }
  unfold ex2_prog in Hex1, Hex2.
  assert (Hsc : ts_is_in_tainted_scope
                  (ct_mem (mk_clight_taint (ts_assume (fun _ _ => false) 1 tz_top (ct_mem ex2_pre))
                             (ct_temp ex2_pre))) = true) by (vm_compute; reflexivity).
  pose proof (bridge_ni_sifthenelse_tainted fe env ge e (fun _ _ => false) 1 tz_top
                (Etempvar ex1_secret ex1_ty)
                (Sset ex1_y (Econst_int (Int.repr 1) ex1_ty))
                (Sset ex1_y (Econst_int (Int.repr 2) ex1_ty))
                ex2_pre ex2_post ex2_post
                le1 m1 t1 le1' m1' out1 le2 m2 t2 le2' m2' out2 false
                Hwpre tz_top_wf Hwpost Hwpost Hle Hle Hsc Hrel Hc1 Hc2 Hex1 Hex2) as Hpost_rel.
  eapply clight_taint_rel_untainted_temp_agree; [exact Hpost_rel | reflexivity].
Qed.

