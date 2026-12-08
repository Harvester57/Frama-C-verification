From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpLoopAnalysis: Verified Loop Analysis and Region Compilation.

    Formalizes concrete C-width modular arithmetic, loop execution count
    semantics, verified extractable transfer functions, upstream buggy
    mirrors, and closed soundness theorems for:
    - SP-24: [loop_not_cond] (exact inequality negation via [SpBase.neg_rel])
    - SP-25: [loop_store_transfer] (killing counter on Call/Asm/volatile/global)
             and [loop_no_wrap_check] (C integer width, signedness, CastE)
    - SP-26: [loop_bound_compute] (unified [delta = bound - init - offset],
             [RNe] divisibility guard, and [do-while] [+1] body execution)
    - SP-27: [region_compile_preds] (filtering predecessors by [z_mem pred tset]
             to guarantee DAG termination on CFGs with unreachable loops). *)

(** * Part 1: Concrete C-Width Modular Integer Arithmetic *)

Inductive c_int_width : Type :=
  | W8
  | W16
  | W32
  | W64.

Definition width_bits (w : c_int_width) : Z :=
  match w with
  | W8 => 8
  | W16 => 16
  | W32 => 32
  | W64 => 64
  end.

Definition int_modulus (w : c_int_width) : Z :=
  match w with
  | W8 => 256
  | W16 => 65536
  | W32 => 4294967296
  | W64 => 18446744073709551616
  end.

Definition int_half_modulus (w : c_int_width) : Z :=
  match w with
  | W8 => 128
  | W16 => 32768
  | W32 => 2147483648
  | W64 => 9223372036854775808
  end.

Definition int_min (w : c_int_width) (signed : bool) : Z :=
  if signed then -(int_half_modulus w) else 0.

Definition int_max (w : c_int_width) (signed : bool) : Z :=
  if signed then int_half_modulus w - 1 else int_modulus w - 1.

Definition wrap_int (w : c_int_width) (signed : bool) (v : Z) : Z :=
  let m := int_modulus w in
  let r := v mod m in
  if signed then
    if r <? int_half_modulus w then r else r - m
  else
    r.

Lemma int_modulus_pos : forall w, 0 < int_modulus w.
Proof. destruct w; simpl; lia. Qed.

Lemma int_modulus_double : forall w, int_modulus w = 2 * int_half_modulus w.
Proof. destruct w; simpl; lia. Qed.

Lemma int_half_modulus_pos : forall w, 0 < int_half_modulus w.
Proof. destruct w; simpl; lia. Qed.

Theorem wrap_int_in_range : forall w signed v,
  int_min w signed <= wrap_int w signed v <= int_max w signed.
Proof.
  intros w signed v.
  pose proof (int_modulus_pos w) as Hpos.
  pose proof (int_modulus_double w) as Hdbl.
  pose proof (Z.mod_pos_bound v (int_modulus w) Hpos) as Hmod.
  unfold wrap_int, int_min, int_max.
  destruct signed.
  - destruct (v mod int_modulus w <? int_half_modulus w) eqn:Hlt.
    + apply Z.ltb_lt in Hlt. lia.
    + apply Z.ltb_ge in Hlt. lia.
  - lia.
Qed.

Theorem wrap_int_id : forall w signed v,
  int_min w signed <= v <= int_max w signed ->
  wrap_int w signed v = v.
Proof.
  intros w signed v Hrng.
  pose proof (int_modulus_pos w) as Hpos.
  pose proof (int_modulus_double w) as Hdbl.
  unfold wrap_int, int_min, int_max in *.
  destruct signed.
  - destruct (Z_le_gt_dec 0 v) as [Hv0 | Hvneg].
    + assert (Hmod : v mod int_modulus w = v).
      { apply Z.mod_small. lia. }
      rewrite Hmod.
      assert (Hlt : (v <? int_half_modulus w) = true) by (apply Z.ltb_lt; lia).
      rewrite Hlt. reflexivity.
    + assert (Hmod : v mod int_modulus w = v + int_modulus w).
      { replace v with ((v + int_modulus w) + (-1) * int_modulus w) at 1 by lia.
        rewrite Z_mod_plus_full.
        apply Z.mod_small. lia. }
      rewrite Hmod.
      assert (Hge : (v + int_modulus w <? int_half_modulus w) = false)
        by (apply Z.ltb_ge; lia).
      rewrite Hge. lia.
  - apply Z.mod_small. lia.
Qed.

(** * Part 2: SP-24 -- Exact Condition Negation ([loop_not_cond]) *)

Definition loop_not_cond (r : rel_op) : rel_op :=
  neg_rel r.

Definition loop_not_cond_upstream (r : rel_op) : rel_op :=
  match r with
  | RLt => RGt
  | RLe => RGe
  | RGt => RLt
  | RGe => RLe
  | REq => RNe
  | RNe => REq
  end.

Theorem loop_not_cond_exact :
  forall r v1 v2,
    eval_rel (loop_not_cond r) v1 v2 = negb (eval_rel r v1 v2).
Proof.
  intros r v1 v2. unfold loop_not_cond. apply eval_rel_neg.
Qed.

Corollary loop_not_cond_upstream_unsound :
  eval_rel (loop_not_cond_upstream RLt) 10 10 = false /\
  negb (eval_rel RLt 10 10) = true /\
  eval_rel (loop_not_cond RLt) 10 10 = true /\
  eval_rel (loop_not_cond_upstream RLe) 10 10 = true /\
  negb (eval_rel RLe 10 10) = false /\
  eval_rel (loop_not_cond RLe) 10 10 = false.
Proof.
  simpl. repeat split; reflexivity.
Qed.

(** * Part 3: SP-25 -- Store Transfer and C-Width Wraparound Check *)

Record var_info : Type := mkVarInfo {
  vi_id : loc;
  vi_addrof : bool;
  vi_glob : bool;
  vi_volatile : bool;
}.

Inductive loop_instr : Type :=
  | LISetAffine (dst : loc) (src : loc) (delta : Z)
  | LISetUnknown (dst : loc)
  | LICall (ret : option loc) (modifies_globals : bool)
  | LIAsm (outs : zone).

Inductive abs_counter : Type :=
  | ACAffine (base : loc) (off : Z)
  | ACUnknown.

Definition loop_store_transfer
  (vi : var_info) (ins : loop_instr) (st : abs_counter) : abs_counter :=
  if vi.(vi_addrof) || vi.(vi_volatile) then
    ACUnknown
  else
    match ins with
    | LISetAffine dst src delta =>
        if Z.eqb dst vi.(vi_id) then
          match st with
          | ACAffine base off =>
              if Z.eqb src vi.(vi_id)
              then ACAffine base (off + delta)
              else ACUnknown
          | ACUnknown => ACUnknown
          end
        else st
    | LISetUnknown dst =>
        if Z.eqb dst vi.(vi_id) then ACUnknown else st
    | LICall ret mod_globs =>
        let ret_kills :=
          match ret with
          | Some r => Z.eqb r vi.(vi_id)
          | None => false
          end in
        if ret_kills || (vi.(vi_glob) && mod_globs)
        then ACUnknown
        else st
    | LIAsm outs =>
        if z_mem vi.(vi_id) outs then ACUnknown else st
    end.

Definition loop_store_transfer_upstream
  (vi : var_info) (ins : loop_instr) (st : abs_counter) : abs_counter :=
  if vi.(vi_addrof) then
    ACUnknown
  else
    match ins with
    | LISetAffine dst src delta =>
        if Z.eqb dst vi.(vi_id) then
          match st with
          | ACAffine base off =>
              if Z.eqb src vi.(vi_id)
              then ACAffine base (off + delta)
              else ACUnknown
          | ACUnknown => ACUnknown
          end
        else st
    | LISetUnknown dst =>
        if Z.eqb dst vi.(vi_id) then ACUnknown else st
    | LICall _ _ => st
    | LIAsm _ => st
    end.

(** Concrete instruction step relation capturing nondeterministic Call,
    global modification, volatile read, and Asm output effects. *)
Inductive instr_step (vi : var_info) : loop_instr -> store -> store -> Prop :=
  | ISAffineClean : forall dst src delta s v_src,
      (if vi.(vi_volatile) && Z.eqb src vi.(vi_id)
       then True
       else v_src = s src) ->
      instr_step vi (LISetAffine dst src delta) s (store_upd s dst (v_src + delta))
  | ISUnknown : forall dst s v,
      instr_step vi (LISetUnknown dst) s (store_upd s dst v)
  | ISCall : forall ret mod_globs s s',
      (forall x,
        (match ret with Some r => x <> r | None => True end) ->
        (mod_globs = true -> vi.(vi_glob) = true -> x <> vi.(vi_id)) ->
        s' x = s x) ->
      instr_step vi (LICall ret mod_globs) s s'
  | ISAsm : forall outs s s',
      (forall x, z_mem x outs = false -> s' x = s x) ->
      instr_step vi (LIAsm outs) s s'.

Definition loop_no_wrap_check
  (w : c_int_width) (signed : bool)
  (cast_ty : option (c_int_width * bool))
  (init inc n : Z) : bool :=
  let ok_main :=
    (int_min w signed <=? init) && (init <=? int_max w signed) &&
    (int_min w signed <=? init + n * inc) && (init + n * inc <=? int_max w signed) in
  let ok_cast :=
    match cast_ty with
    | None => true
    | Some (cw, cs) =>
        (int_min cw cs <=? init) && (init <=? int_max cw cs) &&
        (int_min cw cs <=? init + n * inc) && (init + n * inc <=? int_max cw cs)
    end in
  ok_main && ok_cast.

Definition loop_no_wrap_check_upstream
  (w : c_int_width) (signed : bool)
  (cast_ty : option (c_int_width * bool))
  (init inc n : Z) : bool :=
  true.

Lemma affine_interval_bounds : forall lo hi init inc n j,
  lo <= init <= hi ->
  lo <= init + n * inc <= hi ->
  0 <= j <= n ->
  lo <= init + j * inc <= hi.
Proof.
  intros lo hi init inc n j H0 Hn Hj.
  destruct (Z_le_gt_dec 0 inc) as [Hpos | Hneg].
  - assert (Hmul1 : 0 <= j * inc) by nia.
    assert (Hmul2 : j * inc <= n * inc) by nia.
    lia.
  - assert (Hmul1 : n * inc <= j * inc) by nia.
    assert (Hmul2 : j * inc <= 0) by nia.
    lia.
Qed.

Theorem loop_store_and_wrap_sound :
  (forall vi ins base off off' s s' v0,
     loop_store_transfer vi ins (ACAffine base off) = ACAffine base off' ->
     s vi.(vi_id) = v0 + off ->
     instr_step vi ins s s' ->
     s' vi.(vi_id) = v0 + off') /\
  (forall w signed cast_ty init inc n j,
     loop_no_wrap_check w signed cast_ty init inc n = true ->
     0 <= j <= n ->
     wrap_int w signed (init + j * inc) = init + j * inc /\
     match cast_ty with
     | None => True
     | Some (cw, cs) => wrap_int cw cs (init + j * inc) = init + j * inc
     end).
Proof.
  split.
  - intros vi ins base off off' s s' v0 Htr Hs Hstep.
    unfold loop_store_transfer in Htr.
    destruct (vi.(vi_addrof) || vi.(vi_volatile)) eqn:Hbad; [discriminate |].
    rewrite orb_false_iff in Hbad. destruct Hbad as [Hna Hnv].
    inversion Hstep; subst.
    + (* LISetAffine *)
      destruct (Z.eqb dst vi.(vi_id)) eqn:Hdst.
      * apply Z.eqb_eq in Hdst. subst dst.
        destruct (Z.eqb src vi.(vi_id)) eqn:Hsrc; [| discriminate].
        apply Z.eqb_eq in Hsrc. subst src.
        inversion Htr; subst.
        rewrite Hnv in H. simpl in H. subst v_src.
        rewrite store_upd_eq, Hs. lia.
      * apply Z.eqb_neq in Hdst. inversion Htr; subst.
        rewrite store_upd_neq; [exact Hs | auto].
    + (* LISetUnknown *)
      destruct (Z.eqb dst vi.(vi_id)) eqn:Hdst; [discriminate |].
      apply Z.eqb_neq in Hdst. inversion Htr; subst.
      rewrite store_upd_neq; [exact Hs | auto].
    + (* LICall *)
      destruct ((match ret with Some r => Z.eqb r vi.(vi_id) | None => false end) ||
                (vi.(vi_glob) && mod_globs)) eqn:Hkill; [discriminate |].
      rewrite orb_false_iff in Hkill. destruct Hkill as [Hret Hglob].
      inversion Htr; subst.
      rewrite H.
      * exact Hs.
      * destruct ret as [r |]; [| exact I].
        apply Z.eqb_neq in Hret. auto.
      * intros Hmg Hvg. rewrite Hvg, Hmg in Hglob. discriminate.
    + (* LIAsm *)
      destruct (z_mem vi.(vi_id) outs) eqn:Hmem; [discriminate |].
      inversion Htr; subst.
      rewrite (H vi.(vi_id) Hmem). exact Hs.
  - intros w signed cast_ty init inc n j Hchk Hj.
    unfold loop_no_wrap_check in Hchk.
    rewrite andb_true_iff in Hchk. destruct Hchk as [Hmain Hcast].
    repeat rewrite andb_true_iff in Hmain.
    destruct Hmain as [[[H1 H2] H3] H4].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    apply Z.leb_le in H3. apply Z.leb_le in H4.
    split.
    + apply wrap_int_id. eapply affine_interval_bounds; eauto; lia.
    + destruct cast_ty as [[cw cs] |]; [| exact I].
      repeat rewrite andb_true_iff in Hcast.
      destruct Hcast as [[[C1 C2] C3] C4].
      apply Z.leb_le in C1. apply Z.leb_le in C2.
      apply Z.leb_le in C3. apply Z.leb_le in C4.
      apply wrap_int_id. eapply affine_interval_bounds; eauto; lia.
Qed.

Corollary loop_store_and_wrap_upstream_unsound :
  let vi_local := mkVarInfo 1 false false false in
  let vi_glob  := mkVarInfo 2 false true false in
  let vi_vol   := mkVarInfo 3 false false true in
  loop_store_transfer_upstream vi_local (LICall (Some 1) false) (ACAffine 1 0) = ACAffine 1 0 /\
  loop_store_transfer vi_local (LICall (Some 1) false) (ACAffine 1 0) = ACUnknown /\
  loop_store_transfer_upstream vi_glob (LICall None true) (ACAffine 2 0) = ACAffine 2 0 /\
  loop_store_transfer vi_glob (LICall None true) (ACAffine 2 0) = ACUnknown /\
  loop_store_transfer_upstream vi_vol (LISetAffine 3 3 1) (ACAffine 3 0) = ACAffine 3 1 /\
  loop_store_transfer vi_vol (LISetAffine 3 3 1) (ACAffine 3 0) = ACUnknown /\
  loop_store_transfer_upstream vi_local (LIAsm [1]) (ACAffine 1 0) = ACAffine 1 0 /\
  loop_store_transfer vi_local (LIAsm [1]) (ACAffine 1 0) = ACUnknown /\
  loop_no_wrap_check_upstream W32 false None 10 (-1) 11 = true /\
  loop_no_wrap_check W32 false None 10 (-1) 11 = false /\
  loop_no_wrap_check_upstream W8 false None 0 1 300 = true /\
  loop_no_wrap_check W8 false None 0 1 300 = false.
Proof.
  simpl. repeat split; reflexivity.
Qed.

(** * Part 4: SP-26 -- Loop Execution Semantics and Verified Bound Formula *)

Record loop_spec : Type := mkLoopSpec {
  ls_width : c_int_width;
  ls_signed : bool;
  ls_cast : option (c_int_width * bool);
  ls_init : Z;
  ls_inc : Z;
  ls_offset : Z;
  ls_bound : Z;
  ls_rel : rel_op;
  ls_do_while : bool;
  ls_counter_clean : bool;
}.

Definition loop_step_val (L : loop_spec) (j : nat) : Z :=
  let raw := L.(ls_init) + Z.of_nat j * L.(ls_inc) in
  let v := wrap_int L.(ls_width) L.(ls_signed) raw in
  match L.(ls_cast) with
  | None => v
  | Some (cw, cs) => wrap_int cw cs v
  end.

Definition loop_guard_holds (L : loop_spec) (j : nat) : bool :=
  eval_rel L.(ls_rel) (loop_step_val L j + L.(ls_offset)) L.(ls_bound).

Definition loop_execs_at_least (L : loop_spec) (k : nat) : Prop :=
  if L.(ls_do_while) then
    forall j : nat, (S j < k)%nat -> loop_guard_holds L j = true
  else
    forall j : nat, (j < k)%nat -> loop_guard_holds L j = true.

Definition raw_guard_iters (rel : rel_op) (delta inc : Z) : option Z :=
  if 0 <? inc then
    match rel with
    | RLt => if delta <=? 0 then Some 0 else Some ((delta + inc - 1) / inc)
    | RLe => if delta <? 0 then Some 0 else Some (delta / inc + 1)
    | RNe =>
        if (0 <=? delta) && Z.eqb (delta mod inc) 0
        then Some (delta / inc)
        else None
    | REq => if Z.eqb delta 0 then Some 1 else Some 0
    | RGt => if 0 <=? delta then Some 0 else None
    | RGe => if 0 <? delta then Some 0 else None
    end
  else if inc <? 0 then
    let step := -inc in
    let neg_delta := -delta in
    match rel with
    | RGt => if neg_delta <=? 0 then Some 0 else Some ((neg_delta + step - 1) / step)
    | RGe => if neg_delta <? 0 then Some 0 else Some (neg_delta / step + 1)
    | RNe =>
        if (0 <=? neg_delta) && Z.eqb (neg_delta mod step) 0
        then Some (neg_delta / step)
        else None
    | REq => if Z.eqb neg_delta 0 then Some 1 else Some 0
    | RLt => if 0 <=? neg_delta then Some 0 else None
    | RLe => if 0 <? neg_delta then Some 0 else None
    end
  else
    None.

Definition loop_bound_compute (L : loop_spec) : option Z :=
  if negb L.(ls_counter_clean) then None
  else if Z.eqb L.(ls_inc) 0 then None
  else
    let delta := L.(ls_bound) - L.(ls_init) - L.(ls_offset) in
    match raw_guard_iters L.(ls_rel) delta L.(ls_inc) with
    | None => None
    | Some n =>
        if loop_no_wrap_check L.(ls_width) L.(ls_signed) L.(ls_cast)
             L.(ls_init) L.(ls_inc) n
        then Some (if L.(ls_do_while) then n + 1 else n)
        else None
    end.

(** Upstream buggy mirror combining LOOP-3, LOOP-4, LOOP-5, LOOP-6:
    - Adds [offset] instead of subtracting on descending loops ([inc < 0])
    - Bypasses [RNe] divisibility when [from_eva_ne = true]
    - Omits [+1] for [do-while]
    - Skips C integer width / signedness / cast wraparound checking. *)
Definition loop_bound_compute_upstream (L : loop_spec) (from_eva_ne : bool) : option Z :=
  if Z.eqb L.(ls_inc) 0 then None
  else
    let smaller := 0 <? L.(ls_inc) in
    let delta_bug :=
      if smaller
      then L.(ls_bound) - L.(ls_init) - L.(ls_offset)
      else L.(ls_bound) - L.(ls_init) + L.(ls_offset) in
    let rel_bug :=
      if from_eva_ne then
        match L.(ls_rel) with
        | RNe => if smaller then RLt else RGt
        | r => r
        end
      else L.(ls_rel) in
    raw_guard_iters rel_bug delta_bug L.(ls_inc).

Lemma raw_guard_iters_spec :
  forall rel init offset bound inc n,
    raw_guard_iters rel (bound - init - offset) inc = Some n ->
    0 <= n /\ eval_rel rel (init + n * inc + offset) bound = false.
Proof.
  intros rel init offset bound inc n Hraw.
  unfold raw_guard_iters in Hraw.
  set (delta := bound - init - offset) in *.
  destruct (0 <? inc) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    destruct rel; simpl.
    + (* RLt *)
      destruct (delta <=? 0) eqn:Hd.
      * apply Z.leb_le in Hd. inversion Hraw; subst.
        split; [lia | apply Z.ltb_ge; unfold delta in Hd; lia].
      * apply Z.leb_gt in Hd. inversion Hraw; subst.
        pose proof (Z.div_pos (delta + inc - 1) inc) as Hq0.
        pose proof (Z.div_mod (delta + inc - 1) inc) as Hdm.
        pose proof (Z.mod_pos_bound (delta + inc - 1) inc Hpos) as Hrm.
        assert (Hnz : inc <> 0) by lia.
        specialize (Hdm Hnz).
        assert (Hq : 0 <= (delta + inc - 1) / inc) by (apply Hq0; lia).
        split; [exact Hq | apply Z.ltb_ge; unfold delta in *; lia].
    + (* RLe *)
      destruct (delta <? 0) eqn:Hd.
      * apply Z.ltb_lt in Hd. inversion Hraw; subst.
        split; [lia | apply Z.leb_gt; unfold delta in Hd; lia].
      * apply Z.ltb_ge in Hd. inversion Hraw; subst.
        pose proof (Z.div_pos delta inc Hd Hpos) as Hq0.
        pose proof (Z.div_mod delta inc) as Hdm.
        pose proof (Z.mod_pos_bound delta inc Hpos) as Hrm.
        assert (Hnz : inc <> 0) by lia.
        specialize (Hdm Hnz).
        split; [lia | apply Z.leb_gt; unfold delta in *; nia].
    + (* RGt *)
      destruct (0 <=? delta) eqn:Hd; [| discriminate].
      apply Z.leb_le in Hd. inversion Hraw; subst.
      split; [lia | apply Z.ltb_ge; unfold delta in Hd; lia].
    + (* RGe *)
      destruct (0 <? delta) eqn:Hd; [| discriminate].
      apply Z.ltb_lt in Hd. inversion Hraw; subst.
      split; [lia | apply Z.leb_gt; unfold delta in Hd; lia].
    + (* REq *)
      destruct (Z.eqb delta 0) eqn:Hd.
      * apply Z.eqb_eq in Hd. inversion Hraw; subst.
        split; [lia | apply Z.eqb_neq; unfold delta in Hd; lia].
      * apply Z.eqb_neq in Hd. inversion Hraw; subst.
        split; [lia | apply Z.eqb_neq; unfold delta in Hd; lia].
    + (* RNe *)
      destruct ((0 <=? delta) && Z.eqb (delta mod inc) 0) eqn:Hd; [| discriminate].
      rewrite andb_true_iff in Hd. destruct Hd as [Hd0 Hmod].
      apply Z.leb_le in Hd0. apply Z.eqb_eq in Hmod.
      inversion Hraw; subst.
      pose proof (Z.div_pos delta inc Hd0 Hpos) as Hq0.
      pose proof (Z.div_mod delta inc) as Hdm.
      assert (Hnz : inc <> 0) by lia.
      specialize (Hdm Hnz).
      split; [exact Hq0 |].
      rewrite negb_false_iff, Z.eqb_eq. unfold delta in *. lia.
  - destruct (inc <? 0) eqn:Hneg; [| discriminate].
    apply Z.ltb_lt in Hneg.
    set (step := -inc) in *.
    set (neg_delta := -delta) in *.
    assert (Hstep : 0 < step) by (unfold step; lia).
    destruct rel; simpl.
    + (* RLt *)
      destruct (0 <=? neg_delta) eqn:Hd; [| discriminate].
      apply Z.leb_le in Hd. inversion Hraw; subst.
      split; [lia | apply Z.ltb_ge; unfold neg_delta, delta in Hd; lia].
    + (* RLe *)
      destruct (0 <? neg_delta) eqn:Hd; [| discriminate].
      apply Z.ltb_lt in Hd. inversion Hraw; subst.
      split; [lia | apply Z.leb_gt; unfold neg_delta, delta in Hd; lia].
    + (* RGt *)
      destruct (neg_delta <=? 0) eqn:Hd.
      * apply Z.leb_le in Hd. inversion Hraw; subst.
        split; [lia | apply Z.ltb_ge; unfold neg_delta, delta in Hd; lia].
      * apply Z.leb_gt in Hd. inversion Hraw; subst.
        pose proof (Z.div_pos (neg_delta + step - 1) step) as Hq0.
        pose proof (Z.div_mod (neg_delta + step - 1) step) as Hdm.
        pose proof (Z.mod_pos_bound (neg_delta + step - 1) step Hstep) as Hrm.
        assert (Hnz : step <> 0) by lia.
        specialize (Hdm Hnz).
        assert (Hq : 0 <= (neg_delta + step - 1) / step) by (apply Hq0; lia).
        split; [exact Hq | apply Z.ltb_ge; unfold neg_delta, delta, step in *; nia].
    + (* RGe *)
      destruct (neg_delta <? 0) eqn:Hd.
      * apply Z.ltb_lt in Hd. inversion Hraw; subst.
        split; [lia | apply Z.leb_gt; unfold neg_delta, delta in Hd; lia].
      * apply Z.ltb_ge in Hd. inversion Hraw; subst.
        pose proof (Z.div_pos neg_delta step Hd Hstep) as Hq0.
        pose proof (Z.div_mod neg_delta step) as Hdm.
        pose proof (Z.mod_pos_bound neg_delta step Hstep) as Hrm.
        assert (Hnz : step <> 0) by lia.
        specialize (Hdm Hnz).
        split; [lia | apply Z.leb_gt; unfold neg_delta, delta, step in *; nia].
    + (* REq *)
      destruct (Z.eqb neg_delta 0) eqn:Hd.
      * apply Z.eqb_eq in Hd. inversion Hraw; subst.
        split; [lia | apply Z.eqb_neq; unfold neg_delta, delta in Hd; lia].
      * apply Z.eqb_neq in Hd. inversion Hraw; subst.
        split; [lia | apply Z.eqb_neq; unfold neg_delta, delta in Hd; lia].
    + (* RNe *)
      destruct ((0 <=? neg_delta) && Z.eqb (neg_delta mod step) 0) eqn:Hd; [| discriminate].
      rewrite andb_true_iff in Hd. destruct Hd as [Hd0 Hmod].
      apply Z.leb_le in Hd0. apply Z.eqb_eq in Hmod.
      inversion Hraw; subst.
      pose proof (Z.div_pos neg_delta step Hd0 Hstep) as Hq0.
      pose proof (Z.div_mod neg_delta step) as Hdm.
      assert (Hnz : step <> 0) by lia.
      specialize (Hdm Hnz).
      split; [exact Hq0 |].
      rewrite negb_false_iff, Z.eqb_eq. unfold neg_delta, delta, step in *. nia.
Qed.

Theorem verified_loop_bound_sound :
  forall L N k,
    loop_bound_compute L = Some N ->
    loop_execs_at_least L k ->
    Z.of_nat k <= N.
Proof.
  intros L N k Hcomp Hexec.
  unfold loop_bound_compute in Hcomp.
  destruct (negb L.(ls_counter_clean)); [discriminate |].
  destruct (Z.eqb L.(ls_inc) 0); [discriminate |].
  destruct (raw_guard_iters L.(ls_rel) (L.(ls_bound) - L.(ls_init) - L.(ls_offset)) L.(ls_inc))
    as [n |] eqn:Hraw; [| discriminate].
  destruct (loop_no_wrap_check L.(ls_width) L.(ls_signed) L.(ls_cast) L.(ls_init) L.(ls_inc) n)
    eqn:Hnw; [| discriminate].
  inversion Hcomp; subst N.
  pose proof (raw_guard_iters_spec L.(ls_rel) L.(ls_init) L.(ls_offset) L.(ls_bound) L.(ls_inc) n Hraw)
    as [Hn0 Hfalse].
  set (n_nat := Z.to_nat n).
  assert (Hn_eq : Z.of_nat n_nat = n) by (unfold n_nat; lia).
  assert (Hstep_n : loop_step_val L n_nat = L.(ls_init) + n * L.(ls_inc)).
  { unfold loop_step_val. rewrite Hn_eq.
    destruct (proj2 loop_store_and_wrap_sound
                L.(ls_width) L.(ls_signed) L.(ls_cast)
                L.(ls_init) L.(ls_inc) n n Hnw) as [Hw1 Hw2]; [lia |].
    rewrite Hw1. destruct L.(ls_cast) as [[cw cs] |]; [exact Hw2 | reflexivity]. }
  assert (Hguard_false : loop_guard_holds L n_nat = false).
  { unfold loop_guard_holds. rewrite Hstep_n. exact Hfalse. }
  unfold loop_execs_at_least in Hexec.
  destruct L.(ls_do_while).
  - destruct (Z_le_gt_dec (Z.of_nat k) (n + 1)) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    assert (Hlt : (S n_nat < k)%nat) by lia.
    specialize (Hexec n_nat Hlt). congruence.
  - destruct (Z_le_gt_dec (Z.of_nat k) n) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    assert (Hlt : (n_nat < k)%nat) by lia.
    specialize (Hexec n_nat Hlt). congruence.
Qed.

Corollary verified_loop_bound_diverges_none :
  forall L,
    (forall k, loop_execs_at_least L k) ->
    loop_bound_compute L = None.
Proof.
  intros L Hdiv.
  destruct (loop_bound_compute L) as [N |] eqn:Hb; [| reflexivity].
  exfalso.
  pose proof (verified_loop_bound_sound L N (Z.to_nat (Z.max 0 N) + 1)%nat Hb (Hdiv _)) as Hle.
  lia.
Qed.

Corollary loop_bound_upstream_unsound :
  (* LOOP-4: descending loop i = 10; i + 5 > 0; i-- takes 15 iters, upstream gives 5 *)
  let L_desc := mkLoopSpec W32 true None 10 (-1) 5 0 RGt false true in
  (* LOOP-5: i = 1; i != 10; i += 2 diverges mod 2^32, upstream -eva gives 5 *)
  let L_ne := mkLoopSpec W32 false None 1 2 0 10 RNe false true in
  (* LOOP-6: do { i++; } while (i < 1); takes 1 body exec, upstream gives 0 *)
  let L_dw := mkLoopSpec W32 true None 0 1 1 1 RLt true true in
  (* LOOP-3: unsigned int i = 10; i >= 0; i-- diverges, upstream gives 11 *)
  let L_wrap := mkLoopSpec W32 false None 10 (-1) 0 0 RGe false true in
  loop_bound_compute_upstream L_desc false = Some 5 /\
  loop_bound_compute L_desc = Some 15 /\
  loop_bound_compute_upstream L_ne true = Some 5 /\
  loop_bound_compute L_ne = None /\
  loop_bound_compute_upstream L_dw false = Some 0 /\
  loop_bound_compute L_dw = Some 1 /\
  loop_bound_compute_upstream L_wrap false = Some 11 /\
  loop_bound_compute L_wrap = None.
Proof.
  simpl. repeat split; reflexivity.
Qed.

(** * Part 5: SP-27 -- Region Compilation Predecessor Filtering and Termination *)

Definition region_compile_preds
  (g : dgraph) (tset : zone) (is_back_edge : Z -> Z -> bool) (n : Z) : zone :=
  filter (fun pred => z_mem pred tset && negb (is_back_edge pred n)) (dg_preds g n).

Definition region_compile_preds_upstream
  (g : dgraph) (tset : zone) (is_back_edge : Z -> Z -> bool) (n : Z) : zone :=
  filter (fun pred => z_mem n tset && negb (is_back_edge pred n)) (dg_preds g n).

(** Fuel-bounded recursive traversal mirroring [region_analysis.ml:do_node]. *)
Fixpoint region_compile_list_fuel
  (preds_fn : Z -> zone) (fuel : nat) (ns : zone) : option zone :=
  match fuel with
  | O =>
      match ns with
      | [] => Some []
      | _ :: _ => None
      end
  | S f =>
      (fix go (l : zone) : option zone :=
         match l with
         | [] => Some []
         | u :: tl =>
             match region_compile_list_fuel preds_fn f (preds_fn u) with
             | None => None
             | Some vis_u =>
                 match go tl with
                 | None => None
                 | Some vis_tl => Some (z_add u (z_union vis_u vis_tl))
                 end
             end
         end) ns
  end.

Definition region_compile_fuel
  (preds_fn : Z -> zone) (fuel : nat) (n : Z) : option zone :=
  region_compile_list_fuel preds_fn fuel [n].

Lemma region_compile_list_fuel_cons : forall preds_fn f u tl,
  region_compile_list_fuel preds_fn (S f) (u :: tl) =
  match region_compile_list_fuel preds_fn f (preds_fn u) with
  | None => None
  | Some vis_u =>
      match region_compile_list_fuel preds_fn (S f) tl with
      | None => None
      | Some vis_tl => Some (z_add u (z_union vis_u vis_tl))
      end
  end.
Proof. intros preds_fn f u tl. reflexivity. Qed.

(** A natural-loop region [(tset, non-back-edges)] forms a finite DAG
    witnessed by a topological rank function bounded by [max_rank]. *)
Definition region_dag_ranked
  (g : dgraph) (tset : zone) (is_back_edge : Z -> Z -> bool)
  (rank : Z -> nat) (max_rank : nat) : Prop :=
  (forall u, z_mem u tset = true -> (rank u < max_rank)%nat) /\
  (forall pred u,
     z_mem u tset = true ->
     z_mem pred tset = true ->
     In (pred, u) (dg_edges g) ->
     is_back_edge pred u = false ->
     (rank pred < rank u)%nat).

Lemma dg_preds_in_edges : forall g u v,
  In u (dg_preds g v) -> In (u, v) (dg_edges g).
Proof.
  intros [ns es] u v Hin. unfold dg_preds in Hin. simpl in *.
  induction es as [| [a b] tl IH]; simpl in Hin; [contradiction |].
  destruct (Z.eqb b v) eqn:Hbv.
  - apply Z.eqb_eq in Hbv. subst.
    apply z_mem_iff in Hin. rewrite z_mem_add, orb_true_iff in Hin.
    destruct Hin as [Hua | Htl].
    + apply Z.eqb_eq in Hua. subst. left. reflexivity.
    + right. apply IH. apply z_mem_iff. exact Htl.
  - right. apply IH. exact Hin.
Qed.

Lemma region_compile_list_terminates :
  forall g tset is_back_edge rank max_rank,
    region_dag_ranked g tset is_back_edge rank max_rank ->
    forall fuel ns,
      (forall u, In u ns -> z_mem u tset = true /\ (rank u < fuel)%nat) ->
      exists vis,
        region_compile_list_fuel (region_compile_preds g tset is_back_edge) fuel ns = Some vis /\
        z_subset vis tset = true.
Proof.
  intros g tset is_back_edge rank max_rank [Hbound Hdag] fuel.
  induction fuel as [| f IHf]; intros ns Hns.
  - destruct ns as [| u tl].
    + exists []. split; reflexivity.
    + exfalso. destruct (Hns u (or_introl eq_refl)) as [_ Hlt]. lia.
  - induction ns as [| u tl IHtl].
    + exists []. split; reflexivity.
    + destruct (Hns u (or_introl eq_refl)) as [Hu_tset Hu_rk].
      assert (Hpreds : forall p,
        In p (region_compile_preds g tset is_back_edge u) ->
        z_mem p tset = true /\ (rank p < f)%nat).
      { intros p Hp. unfold region_compile_preds in Hp.
        apply filter_In in Hp. destruct Hp as [Hpin Hcond].
        rewrite andb_true_iff, negb_true_iff in Hcond.
        destruct Hcond as [Hp_tset Hnb].
        apply dg_preds_in_edges in Hpin.
        pose proof (Hdag p u Hu_tset Hp_tset Hpin Hnb) as Hlt.
        split; [exact Hp_tset | lia]. }
      destruct (IHf (region_compile_preds g tset is_back_edge u) Hpreds)
        as [vis_u [Hvis_u Hsub_u]].
      assert (Htl_cond : forall w, In w tl -> z_mem w tset = true /\ (rank w < S f)%nat).
      { intros w Hw. apply Hns. right. exact Hw. }
      destruct (IHtl Htl_cond) as [vis_tl [Hvis_tl Hsub_tl]].
      rewrite region_compile_list_fuel_cons, Hvis_u, Hvis_tl.
      exists (z_add u (z_union vis_u vis_tl)).
      split; [reflexivity |].
      rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_add, orb_true_iff in Hx.
      destruct Hx as [Hxu | Hxun].
      * apply Z.eqb_eq in Hxu. subst. exact Hu_tset.
      * rewrite z_mem_union, orb_true_iff in Hxun.
        rewrite z_subset_spec in Hsub_u, Hsub_tl.
        destruct Hxun; [apply Hsub_u | apply Hsub_tl]; assumption.
Qed.

Theorem verified_region_terminates :
  forall g tset is_back_edge rank max_rank n fuel,
    region_dag_ranked g tset is_back_edge rank max_rank ->
    z_mem n tset = true ->
    (max_rank <= fuel)%nat ->
    exists vis,
      region_compile_fuel (region_compile_preds g tset is_back_edge) fuel n = Some vis /\
      z_mem n vis = true /\
      z_subset vis tset = true.
Proof.
  intros g tset is_back_edge rank max_rank n fuel Hdag Hn Hfuel.
  destruct Hdag as [Hbound Hord].
  assert (Hlist : forall u, In u [n] -> z_mem u tset = true /\ (rank u < fuel)%nat).
  { intros u Hu. simpl in Hu. destruct Hu as [Heq | []]. subst u.
    pose proof (Hbound n Hn) as Hlt. split; [exact Hn | lia]. }
  destruct (region_compile_list_terminates g tset is_back_edge rank max_rank
              (conj Hbound Hord) fuel [n] Hlist) as [vis [Hvis Hsub]].
  exists vis. repeat split; [exact Hvis | | exact Hsub].
  unfold region_compile_fuel in Hvis.
  destruct fuel as [| f]; [pose proof (Hbound n Hn); lia |].
  simpl in Hvis.
  destruct (region_compile_list_fuel (region_compile_preds g tset is_back_edge) f
              (region_compile_preds g tset is_back_edge n)) as [vis_u |]; [| discriminate].
  inversion Hvis; subst vis.
  rewrite z_mem_add, Z.eqb_refl. reflexivity.
Qed.

(** Upstream traversal model: inside [tset], the typo [z_mem n tset] admits
    unreachable predecessors outside [tset], where non-back-edge cycle edges
    loop forever. *)
Definition region_step_upstream
  (g : dgraph) (tset : zone) (is_back_edge : Z -> Z -> bool) (cur : Z) : zone :=
  if z_mem cur tset
  then region_compile_preds_upstream g tset is_back_edge cur
  else filter (fun pred => negb (is_back_edge pred cur)) (dg_preds g cur).

Definition region_unreach_graph : dgraph :=
  mkDGraph [0; 1; 2; 3] [(0, 1); (2, 3); (3, 2); (3, 1)].

Lemma region_unreach_upstream_loop :
  let f := region_step_upstream region_unreach_graph [0; 1] (fun _ _ => false) in
  forall fuel,
    region_compile_fuel f fuel 3 = None /\
    region_compile_fuel f fuel 2 = None.
Proof.
  intro f. induction fuel as [| k [IH3 IH2]]; [split; reflexivity |].
  unfold region_compile_fuel in *. split.
  - rewrite region_compile_list_fuel_cons.
    assert (Hp3 : f 3 = [2]) by reflexivity.
    rewrite Hp3, IH2. reflexivity.
  - rewrite region_compile_list_fuel_cons.
    assert (Hp2 : f 2 = [3]) by reflexivity.
    rewrite Hp2, IH3. reflexivity.
Qed.

Corollary region_compile_preds_upstream_diverges :
  let tset := [0; 1] in
  let no_be := fun (_ _ : Z) => false in
  (forall fuel,
     region_compile_fuel (region_step_upstream region_unreach_graph tset no_be) fuel 1 = None) /\
  region_compile_fuel (region_compile_preds region_unreach_graph tset no_be) 2 1 = Some [1; 0].
Proof.
  simpl. split; [| reflexivity].
  set (f := region_step_upstream region_unreach_graph [0; 1] (fun _ _ => false)).
  intro fuel. destruct fuel as [| k]; [reflexivity |].
  unfold region_compile_fuel. rewrite region_compile_list_fuel_cons.
  assert (Hp1 : f 1 = [0; 3]) by reflexivity.
  rewrite Hp1. destruct k as [| k']; [reflexivity |].
  rewrite region_compile_list_fuel_cons.
  destruct (region_compile_list_fuel f k' (f 0)) as [v0 |]; [| reflexivity].
  pose proof (proj1 (region_unreach_upstream_loop (S k'))) as H3.
  unfold region_compile_fuel in H3. fold f in H3. rewrite H3. reflexivity.
Qed.
