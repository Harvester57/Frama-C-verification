(** Formal refutations of 3 confirmed live Frama-C 34.0~beta bugs in
    [src/plugins/eva/domains/octagons.ml], paired with proofs that our fixed
    [Octagons_core] transfer functions satisfy the exact same specifications.

    All 3 bugs have been independently reproduced live against Frama-C 34.0~beta:
      1. [bug_octagon_self_indirect_sub_delta] ([octagons.ml:1745-1755],
         ZERO-ALARM SOUNDNESS BUG):
         [Domain.assign_variable] runs [State.sub_delta] on [variable] BEFORE
         checking [Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect].
         Concrete witness: [a = [0, 2, 0, 0]], [z = a[a[0]] = 0], execute
         [a[a[0]] = a[a[0]] + 1] (writes [a[0] := 1], so [a = [1, 2, 0, 0]]),
         then [a[a[0]] = a[1] = 2], so [a[a[0]] - z = 2 <> 1]. Frama-C's buggy
         [sub_delta] keeps [a[a[0]] - z = 1], unsoundly excluding [2].
      2. [bug_octagon_minuspp_unscaled] ([octagons.ml:446-449],
         ZERO-ALARM SOUNDNESS BUG):
         [Rewriting.make_octagons] handles [MinusPP] ([p - q]) identically to
         [MinusA] without scaling [ival] by [sizeof(int) = 4], whereas
         [PlusPI]/[MinusPI]/[AddrOf]/[StartOf] track pointers in byte offsets
         ([p = 4*i], [q = 4*j]). Concrete witness: [i = 5, j = 4] =>
         [p = 20, q = 16], [p - q = (20 - 16) / 4 = 1], byte difference
         [p - q = 4 <> 1]. Frama-C asserts byte-offset [p - q = 1], unsoundly
         excluding [(20, 16)] and marking [i == 5] dead code.
      3. [bug_octagon_eval_ne_missing] ([octagons.ml:520-529],
         PRECISION DEFECT):
         [Rewriting.evaluate_through_octagons] matches [Lt | Gt | Le | Ge | Eq]
         and omits [Ne], returning [OUnknown] even when [x - y = -1] (so
         [x != y] is guaranteed [OTrue]).

    Every theorem in this file is purely discrete ([Closed under the global
    context]) with zero axioms and zero [Admitted]. *)

From Stdlib Require Import ZArith Lia Bool List.
From HptmapVerified Require Import HptTree HptTreeOps HptSet.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From OctagonsVerified Require Import
  OctTypes OctDiamond OctLattice OctTransfer OctApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Bug 1 - Frama-C 34.0~beta octagons.ml:1745-1755                   *)
(**   Domain.assign_variable applies State.sub_delta BEFORE checking          *)
(**   Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect            *)
(** ========================================================================= *)

(** Variable IDs for the self-indirect lvalue witness:
    - [var_lv = 0] tracks the lvalue expression [a[a[0]]]
    - [var_z  = 1] tracks the saved snapshot [z] *)
Definition var_lv : var_id := 0.
Definition var_z  : var_id := 1.

(** Concrete array memory [a : Z -> Z] for witness [a = [0, 2, 0, 0]]. *)
Definition init_arr (i : Z) : Z :=
  if Z.eqb i 1 then 2 else 0.

(** Concrete evaluation of [a[a[0]]]. *)
Definition eval_self_indirect (m : Z -> Z) : Z :=
  m (m 0).

(** Concrete execution of [a[a[0]] = a[a[0]] + delta]:
    evaluates index [idx = m 0] and RHS [m idx + delta], then writes [m[idx]]. *)
Definition step_self_indirect (m : Z -> Z) (delta : Z) : Z -> Z :=
  let idx := m 0 in
  let rhs := m idx + delta in
  fun i => if Z.eqb i idx then rhs else m i.

(** Concrete pre-state store [(var_lv |-> a[a[0]], var_z |-> zv)]. *)
Definition env_self_indirect (m : Z -> Z) (zv : Z) : var_id -> Z :=
  fun v => if Z.eqb v var_lv then eval_self_indirect m
           else if Z.eqb v var_z then zv
           else 0.

(** Faithful model of Frama-C 34.0~beta [octagons.ml:1745-1755]:
    runs [State.sub_delta] ([oct_assign_self_shift x false (-delta)]) without
    checking whether [lvalue_deps.data] intersects [lvalue_deps.indirect]. *)
Definition buggy_assign_self_indirect (self_indirect : bool) (x : var_id)
  (delta : Z) (st : oct_state) : oct_state :=
  api_oct_assign_self_shift x false (ov_singleton_int (- delta)) st.

(** Fixed model: when [self_indirect = true] (i.e. [data] intersects [indirect]),
    forgets [x] via [api_oct_assign_unknown]; otherwise soundly shifts [x]. *)
Definition fixed_assign_self_indirect (self_indirect : bool) (x : var_id)
  (delta : Z) (st : oct_state) : oct_state :=
  if self_indirect then
    api_oct_assign_unknown x st
  else
    api_oct_assign_self_shift x false (ov_singleton_int (- delta)) st.

(** Soundness specification for self-shift assignment with indirect-dependency
    flag [self_indirect]. *)
Definition assign_self_indirect_spec
  (fn : bool -> var_id -> Z -> oct_state -> oct_state) : Prop :=
  (forall m zv delta st,
     wf_oct st -> int_only_oct st ->
     gamma_oct_int st (env_self_indirect m zv) ->
     gamma_oct_int (fn true var_lv delta st)
                   (env_self_indirect (step_self_indirect m delta) zv)) /\
  (forall x delta st e,
     wf_oct st -> int_only_oct st ->
     gamma_oct_int st e ->
     gamma_oct_int (fn false x delta st)
                   (env_update_Z e x (e x + delta))).

(** Concrete witness octagon state recording [var_lv - var_z = 0]. *)
Definition witness_st_bug1 : oct_state :=
  mk_oct_state
    (pt_singleton var_lv (pt_singleton var_z (mk_diamond (ov_top VKInt) (ov_singleton_int 0))))
    pt_empty
    (pt_add var_lv (ps_singleton var_z) (pt_singleton var_z (ps_singleton var_lv)))
    pt_empty.

Lemma witness_st_bug1_wf : wf_oct witness_st_bug1.
Proof.
  unfold witness_st_bug1, wf_oct, var_lv, var_z.
  cbn [os_octs os_itvs os_rels os_deps].
  split; [apply wf_some; constructor | split; [| split; [constructor | split; [intros ? ? Hf; discriminate | split; [apply wf_pt_add, wf_some; constructor | split; [| split; [constructor | intros ? ? Hf; discriminate]]]]]]].
  - intros a r Hfa. unfold pt_find in Hfa; simpl in Hfa.
    destruct (Z.eqb_spec a 0) as [-> | ?]; [| discriminate].
    inversion Hfa; subst r.
    split; [apply wf_some; constructor | split; [discriminate |]].
    intros b d Hfb. unfold pt_find in Hfb; simpl in Hfb.
    destruct (Z.eqb_spec b 1) as [-> | ?]; [| discriminate].
    inversion Hfb; subst d.
    split; [lia | split; [split; [reflexivity | split; [apply IvalSpec.top_wf | apply IvalSpec.inject_singleton_wf]] | split; reflexivity]].
  - intros v s Hfs.
    rewrite pt_find_add in Hfs by (apply wf_some; constructor).
    destruct (Z.eqb v 0); [inversion Hfs; subst; apply wf_ps_singleton |].
    unfold pt_find in Hfs; simpl in Hfs.
    destruct (Z.eqb v 1); [inversion Hfs; subst; apply wf_ps_singleton | discriminate].
Qed.

Lemma witness_st_bug1_int_only : int_only_oct witness_st_bug1.
Proof.
  unfold witness_st_bug1, int_only_oct, var_lv, var_z.
  split.
  - intros [a b] d Hf. unfold oct_find, pt_find, pt_singleton in Hf; simpl in Hf.
    destruct (Z.eqb a 0); [simpl in Hf | discriminate].
    destruct (Z.eqb b 1); [inversion Hf; reflexivity | discriminate].
  - intros v ov Hf. discriminate.
Qed.

Lemma witness_st_bug1_gamma :
  gamma_oct_int witness_st_bug1 (env_self_indirect init_arr 0).
Proof.
  split.
  - intros [a b] d Hf.
    unfold witness_st_bug1, oct_find, pt_find, pt_singleton, var_lv, var_z in Hf; simpl in Hf.
    destruct (Z.eqb_spec a 0) as [-> | ?]; [simpl in Hf | discriminate].
    destruct (Z.eqb_spec b 1) as [-> | ?]; [| discriminate].
    inversion Hf; subst d.
    unfold gamma_diamond_int; simpl.
    split; [apply IvalSpec.top_sound |].
    apply IvalSpec.inject_singleton_sound. reflexivity.
  - intros v ov Hf. discriminate.
Qed.

(** Refutation 1: Frama-C 34.0~beta's buggy [sub_delta] on self-indirect lvalue
    [a[a[0]] = a[a[0]] + 1] with [a = [0, 2, 0, 0]], [z = 0] keeps
    [a[a[0]] - z = 1], unsoundly excluding the true post-state [2 - 0 = 2]. *)
Theorem refute_buggy_self_indirect_sub_delta :
  ~ assign_self_indirect_spec buggy_assign_self_indirect.
Proof.
  intros [Hself _].
  specialize (Hself init_arr 0 1 witness_st_bug1
                    witness_st_bug1_wf witness_st_bug1_int_only witness_st_bug1_gamma).
  destruct Hself as [Ho _].
  specialize (Ho (mk_pair var_lv var_z)
                 (mk_diamond (ov_sub (ov_top VKInt) (ov_singleton_int (-1)))
                             (ov_sub (ov_singleton_int 0) (ov_singleton_int (-1))))).
  assert (Hf : oct_find (mk_pair var_lv var_z)
                        (buggy_assign_self_indirect true var_lv 1 witness_st_bug1) =
               Some (mk_diamond (ov_sub (ov_top VKInt) (ov_singleton_int (-1)))
                                (ov_sub (ov_singleton_int 0) (ov_singleton_int (-1))))).
  { reflexivity. }
  specialize (Ho Hf).
  destruct Ho as [_ Hsub].
  vm_compute in Hsub.
  destruct Hsub as [_ [Hcontra _]].
  exact (Hcontra eq_refl).
Qed.

(** Fixed [fixed_assign_self_indirect] satisfies the full specification. *)
Theorem fixed_self_indirect_satisfies_spec :
  assign_self_indirect_spec fixed_assign_self_indirect.
Proof.
  unfold assign_self_indirect_spec, fixed_assign_self_indirect.
  split.
  - intros m zv delta st Hwf Hint Hg.
    assert (Henv : forall v,
              env_self_indirect (step_self_indirect m delta) zv v =
              env_update_Z (env_self_indirect m zv) var_lv
                           (eval_self_indirect (step_self_indirect m delta)) v).
    { intros v. unfold env_self_indirect, env_update_Z.
      destruct (Z.eqb v var_lv); reflexivity. }
    pose proof (api_oct_assign_unknown_sound_discrete var_lv st
                  (env_self_indirect m zv)
                  (eval_self_indirect (step_self_indirect m delta))
                  Hwf Hg) as Hunk.
    destruct Hunk as [Ho Hi].
    split.
    + intros p d Hf. rewrite !Henv. exact (Ho p d Hf).
    + intros v ov Hf. rewrite Henv. exact (Hi v ov Hf).
  - intros x delta st e Hwf Hint Hg.
    assert (Henv : forall v,
              env_update_Z e x (e x + delta) v =
              env_update_Z e x (e x - (- delta)) v).
    { intros v. unfold env_update_Z.
      destruct (Z.eqb v x); [lia | reflexivity]. }
    pose proof (api_oct_assign_self_shift_sound_discrete x false
                  (IvalSpec.inject_singleton (- delta)) st e (- delta)
                  Hwf Hint (IvalSpec.inject_singleton_wf (- delta)) Hg
                  (proj2 (IvalSpec.inject_singleton_sound (- delta) (- delta)) eq_refl)) as Hsh.
    destruct Hsh as [Ho Hi].
    split.
    + intros p d Hf. rewrite !Henv. exact (Ho p d Hf).
    + intros v ov Hf. rewrite Henv. exact (Hi v ov Hf).
Qed.

(** ========================================================================= *)
(** Part 2: Bug 2 - Frama-C 34.0~beta octagons.ml:446-449                     *)
(**   Rewriting.make_octagons handles MinusPP identically to MinusA without   *)
(**   scaling by sizeof(elem) (e.g. sizeof(int) = 4)                          *)
(** ========================================================================= *)

(** Variable IDs for the pointer-subtraction witness:
    - [var_p = 0] tracks byte offset of pointer [p = &a[i]] ([4 * i])
    - [var_q = 1] tracks byte offset of pointer [q = &a[j]] ([4 * j]) *)
Definition var_p : var_id := 0.
Definition var_q : var_id := 1.

(** Faithful model of Frama-C 34.0~beta [octagons.ml:446-449]:
    assumes [p - q = k] in byte offsets without multiplying [k] by [elem_size]. *)
Definition buggy_assume_minuspp (saturate : bool) (p q : var_id)
  (elem_size k : Z) (st : oct_state) : oct_result oct_state :=
  api_oct_assume_rel saturate p q OpSub REq k st.

(** Fixed model: scales element difference [k] by [elem_size] so byte-offset
    relation [p - q = k * elem_size] matches [PlusPI]/[MinusPI]/[AddrOf]. *)
Definition fixed_assume_minuspp (saturate : bool) (p q : var_id)
  (elem_size k : Z) (st : oct_state) : oct_result oct_state :=
  api_oct_assume_rel saturate p q OpSub REq (k * elem_size) st.

(** Soundness specification for [MinusPP] guard [p - q == k] on pointers
    represented in byte offsets with element size [elem_size > 0]. *)
Definition assume_minuspp_spec
  (fn : bool -> var_id -> var_id -> Z -> Z -> oct_state -> oct_result oct_state)
  : Prop :=
  forall saturate p q elem_size k st e,
    wf_oct st -> int_only_oct st ->
    gamma_oct_int st e ->
    elem_size > 0 ->
    e p - e q = k * elem_size ->
    exists st', fn saturate p q elem_size k st = OVal st' /\ gamma_oct_int st' e.

(** Concrete witness store for [i = 5, j = 4, sizeof(int) = 4]:
    [p = 20, q = 16], so C99 [p - q = (20 - 16) / 4 = 1] while byte
    difference [e p - e q = 4]. *)
Definition env_minuspp_witness : var_id -> Z :=
  fun v => if Z.eqb v var_p then 20
           else if Z.eqb v var_q then 16
           else 0.

Lemma oct_top_int_only : int_only_oct oct_top.
Proof.
  split; [intros p d Hf; discriminate | intros v ov Hf; discriminate].
Qed.

(** Refutation 2: Frama-C 34.0~beta's unscaled [MinusPP] asserts byte-offset
    [p - q = 1] on [(p = 20, q = 16)], unsoundly excluding the concrete state
    and marking [i == 5] dead code. *)
Theorem refute_buggy_minuspp_unscaled :
  ~ assume_minuspp_spec buggy_assume_minuspp.
Proof.
  intros Hspec.
  specialize (Hspec false var_p var_q 4 1 oct_top env_minuspp_witness
                    oct_top_wf oct_top_int_only
                    (oct_top_sound_discrete env_minuspp_witness)
                    ltac:(lia) ltac:(reflexivity)).
  destruct Hspec as [st' [Hres [Ho _]]].
  unfold buggy_assume_minuspp, api_oct_assume_rel in Hres.
  vm_compute in Hres.
  inversion Hres; subst st'.
  specialize (Ho (mk_pair var_p var_q)
                 (mk_diamond (OVInt IvalSpec.top) (OVInt (IvalSpec.inject_singleton 1)))).
  assert (Hf : oct_find (mk_pair var_p var_q)
                 (match oct_assume_rel false var_p var_q OpSub REq 1 oct_top with
                  | OVal s => s | OBot => oct_top end) =
               Some (mk_diamond (OVInt IvalSpec.top) (OVInt (IvalSpec.inject_singleton 1)))).
  { vm_compute. reflexivity. }
  vm_compute in Hf.
  specialize (Ho Hf).
  destruct Ho as [_ Hsub].
  unfold env_minuspp_witness, var_p, var_q, IvalSpec.inject_singleton,
         IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in Hsub.
  simpl in Hsub.
  lia.
Qed.

(** Fixed [fixed_assume_minuspp] satisfies the full [assume_minuspp_spec]. *)
Theorem fixed_minuspp_scaled_satisfies_spec :
  assume_minuspp_spec fixed_assume_minuspp.
Proof.
  unfold assume_minuspp_spec, fixed_assume_minuspp.
  intros saturate p q elem_size k st e Hwf Hint Hg _ Heq.
  apply api_oct_assume_rel_sound_discrete;
    [exact Hwf | exact Hint | exact Hg | exact Heq].
Qed.

(** Concrete witness confirmation: with [scale = 4], [fixed_assume_minuspp]
    returns [OVal st'] that soundly includes [(p = 20, q = 16)]. *)
Theorem fixed_minuspp_witness_includes_20_16 :
  exists st',
    fixed_assume_minuspp false var_p var_q 4 1 oct_top = OVal st' /\
    gamma_oct_int st' env_minuspp_witness.
Proof.
  apply fixed_minuspp_scaled_satisfies_spec;
    [exact oct_top_wf | exact oct_top_int_only
     | exact (oct_top_sound_discrete env_minuspp_witness) | lia | reflexivity].
Qed.

(** ========================================================================= *)
(** Part 3: Bug 3 - Frama-C 34.0~beta octagons.ml:520-529                     *)
(**   Rewriting.evaluate_through_octagons omits Ne and returns OUnknown even  *)
(**   when x - y = -1 guarantees x != y                                       *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [octagons.ml:520-529]:
    matches [Lt | Gt | Le | Ge | Eq] and omits [Ne], returning [OUnknown]. *)
Definition buggy_eval_cmp (op : oct_rel_op) (x y : var_id) (k : var_kind)
  (st : oct_state) : oct_truth :=
  match op with
  | RNe => OUnknown
  | _ => api_oct_eval_cmp op x y k st
  end.

(** Fixed model: [api_oct_eval_cmp] handles [RNe] directly via negation of
    [REq] on [x - y]. *)
Definition fixed_eval_cmp (op : oct_rel_op) (x y : var_id) (k : var_kind)
  (st : oct_state) : oct_truth :=
  api_oct_eval_cmp op x y k st.

(** Soundness + [RNe] precision specification for integer comparison evaluation. *)
Definition eval_cmp_ne_precise_spec
  (fn : oct_rel_op -> var_id -> var_id -> var_kind -> oct_state -> oct_truth)
  : Prop :=
  (forall op x y st e,
     wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
     (fn op x y VKInt st = OTrue -> eval_rel_op_Z op (e x) (e y)) /\
     (fn op x y VKInt st = OFalse -> ~ eval_rel_op_Z op (e x) (e y))) /\
  (forall x y c st,
     oct_eval_sub x y VKInt st = ov_singleton_int c ->
     c <> 0 ->
     fn RNe x y VKInt st = OTrue) /\
  (forall x y st,
     oct_eval_sub x y VKInt st = ov_singleton_int 0 ->
     fn RNe x y VKInt st = OFalse).

(** Concrete witness octagon state recording [x - y = -1] ([x = 0, y = 1]). *)
Definition witness_st_bug3 : oct_state :=
  mk_oct_state
    (pt_singleton 0 (pt_singleton 1 (mk_diamond (ov_top VKInt) (ov_singleton_int (-1)))))
    pt_empty
    (pt_add 0 (ps_singleton 1) (pt_singleton 1 (ps_singleton 0)))
    pt_empty.

(** Refutation 3: Frama-C 34.0~beta's [evaluate_through_octagons] returns
    [OUnknown] on [x != y] even when [x - y = -1]. *)
Theorem refute_buggy_eval_ne_missing :
  ~ eval_cmp_ne_precise_spec buggy_eval_cmp.
Proof.
  intros [_ [Hne_true _]].
  specialize (Hne_true 0 1 (-1) witness_st_bug3 eq_refl ltac:(lia)).
  unfold buggy_eval_cmp in Hne_true.
  discriminate.
Qed.

(** Fixed [api_oct_eval_cmp] satisfies both soundness and [RNe] precision. *)
Theorem fixed_eval_ne_satisfies_spec :
  eval_cmp_ne_precise_spec fixed_eval_cmp.
Proof.
  unfold eval_cmp_ne_precise_spec, fixed_eval_cmp.
  split; [| split].
  - exact api_oct_eval_cmp_sound_discrete.
  - intros x y c st Hsub Hc.
    unfold api_oct_eval_cmp, oct_eval_cmp.
    rewrite Hsub.
    unfold ov_singleton_int, comparison_range, ov_is_included, ov_narrow.
    destruct (IvalSpec.is_included (IvalSpec.inject_singleton c) (IvalSpec.inject_singleton 0)) eqn:Hinc.
    + exfalso.
      pose proof (IvalSpec.is_included_sound _ _
                    (IvalSpec.inject_singleton_wf c) (IvalSpec.inject_singleton_wf 0)
                    Hinc c (proj2 (IvalSpec.inject_singleton_sound c c) eq_refl)) as H0.
      apply IvalSpec.inject_singleton_sound in H0. contradiction.
    + destruct (IvalLattice.narrow (IvalSpec.inject_singleton c) (IvalSpec.inject_singleton 0)) as [| t'] eqn:Hn.
      * reflexivity.
      * exfalso.
        pose proof (IvalLattice.narrow_wf _ _ _
                      (IvalSpec.inject_singleton_wf c) (IvalSpec.inject_singleton_wf 0) Hn) as Hwt'.
        destruct (IvalSpec.wf_nonempty t' Hwt') as [z Hz].
        pose proof (IvalLattice.narrow_complete _ _ _
                      (IvalSpec.inject_singleton_wf c) (IvalSpec.inject_singleton_wf 0) Hn z Hz) as [Hzc Hz0].
        apply IvalSpec.inject_singleton_sound in Hzc.
        apply IvalSpec.inject_singleton_sound in Hz0.
        lia.
  - intros x y st Hsub.
    unfold api_oct_eval_cmp, oct_eval_cmp.
    rewrite Hsub.
    reflexivity.
Qed.

(** Concrete witness confirmation: on [x - y = -1], [api_oct_eval_cmp RNe]
    returns [OTrue]. *)
Theorem fixed_eval_ne_witness_minus_one :
  api_oct_eval_cmp RNe 0 1 VKInt witness_st_bug3 = OTrue.
Proof.
  apply (proj1 (proj2 fixed_eval_ne_satisfies_spec) 0 1 (-1) witness_st_bug3 eq_refl).
  lia.
Qed.
