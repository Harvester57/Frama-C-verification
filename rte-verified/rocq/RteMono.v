(** * RteMono: flag monotonicity and trivial-alarm removal

    - [rte_exp_mono] / [rte_instr_mono]: turning more checks on
      ([flags_le]) only adds alarms.
    - [rte_exp_trivial_subset]: removing trivial alarms
      ([-rte-trivial-annotations] off) only removes alarms: every alarm
      emitted with trivial removal is also emitted without it. Together
      with [RteSound.rte_exp_sound], which holds for both settings, the
      removal is sound.
    - [shift_invalid_alarm_false] / [invalid_implies_false]: an alarm that
      the verified left-shift check flags as invalid never holds (it is
      the [>] of issue #196). *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import IEEE754_extra Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen RteSoundBase RteSound.

Import ListNotations.
Open Scope Z_scope.

Definition incl_gen (l1 l2 : gen) : Prop := forall a inv, In (a, inv) l1 -> In (a, inv) l2.

Lemma incl_refl : forall l, incl_gen l l.
Proof. intros l a inv H; exact H. Qed.

Lemma incl_app2 : forall l1 l2 l3 l4, incl_gen l1 l3 -> incl_gen l2 l4 -> incl_gen (l1 ++ l2) (l3 ++ l4).
Proof.
  intros l1 l2 l3 l4 H1 H2 a inv H; apply in_app_or in H as [H|H]; apply in_or_app; [left|right]; auto.
Qed.

Lemma incl_gate : forall c1 c2 l1 l2, (c1 = true -> c2 = true) -> incl_gen l1 l2 ->
  incl_gen (gate c1 l1) (gate c2 l2).
Proof.
  intros c1 c2 l1 l2 Hc H a inv Hin. destruct c1; [rewrite (Hc eq_refl); exact (H _ _ Hin)|destruct Hin].
Qed.

Section Mono.

Variables (q : quirks) (fa fb : flags).
Hypothesis Hle : flags_le fa fb.

Let Ert : f_remove_trivial fa = f_remove_trivial fb := proj1 Hle.
Let Enan : f_nan_only fa = f_nan_only fb := proj1 (proj2 Hle).
Let Esafe : f_safe_arrays fa = f_safe_arrays fb := proj1 (proj2 (proj2 Hle)).

Ltac flag_impl :=
  let H := fresh in let HL := fresh in
  intros H; pose proof Hle as HL; destruct HL as (_ & _ & _ & I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12
                             & I13 & I14 & I15 & I16 & I17);
  repeat (rewrite andb_true_iff in * || rewrite orb_true_iff in *); intuition auto.

Lemma finite_alarm_eq : forall e fk, finite_alarm fa e fk = finite_alarm fb e fk.
Proof. intros; unfold finite_alarm; rewrite Enan; reflexivity. Qed.

Lemma check_access_eq : forall lv acc def o t in_s,
  check_access q fa lv acc def o t in_s = check_access q fb lv acc def o t in_s.
Proof.
  intros lv acc def o; revert def; induction o as [|fty foff o IH|i o IH]; intros def t in_s;
    cbn [check_access]; auto.
  rewrite Esafe, Ert. destruct (unroll t) as [| | | | | |bt [n|] | | | ]; auto.
  destruct (f_safe_arrays fb || negb in_s); [destruct (valid_index q (f_remove_trivial fb) i n)|]; rewrite IH; auto.
Qed.

Lemma lval_assertion_eq : forall lv acc, lval_assertion q fa lv acc = lval_assertion q fb lv acc.
Proof. intros [[v|e] o] acc; cbn [lval_assertion]; rewrite ?check_access_eq; reflexivity. Qed.

Ltac irefl := first [apply incl_refl | rewrite ?finite_alarm_eq, ?lval_assertion_eq, ?Ert; apply incl_refl].

Lemma aligned_access_mono : forall lv, incl_gen (aligned_access fa lv) (aligned_access fb lv).
Proof.
  intros [[v|e] o]; cbn [aligned_access]; [irefl|].
  destruct (host_emits_alignment e); [irefl|]. rewrite Ert.
  apply incl_gate; [flag_impl|irefl].
Qed.

Lemma lval_node_mono : forall lv, incl_gen (lval_node q fa lv) (lval_node q fb lv).
Proof.
  intros lv; unfold lval_node; rewrite ?Ert, ?lval_assertion_eq.
  repeat apply incl_app2; try apply aligned_access_mono;
    try (apply incl_gate; [flag_impl|irefl]).
  destruct (unroll (typeof_lval lv)); try (apply incl_gate; [flag_impl|irefl]).
  apply incl_app2; (apply incl_gate; [flag_impl|irefl]).
Qed.

Lemma unop_node_mono : forall e op e1 t, incl_gen (unop_node fa e op e1 t) (unop_node fb e op e1 t).
Proof.
  intros e op e1 t; unfold unop_node; rewrite ?Ert, ?finite_alarm_eq.
  destruct op; [|irefl|irefl].
  destruct (unroll t); try irefl.
  - apply incl_gate; [flag_impl|irefl].
  - destruct (node_has_finite_alarm e1); [irefl|]. apply incl_gate; [flag_impl|irefl].
Qed.

Lemma binop_node_mono : forall e op e1 e2 t,
  incl_gen (binop_node q fa e op e1 e2 t) (binop_node q fb e op e1 e2 t).
Proof.
  intros e op e1 e2 t; unfold binop_node; rewrite ?Ert, ?finite_alarm_eq.
  destruct op; try irefl; destruct (unroll t); try irefl;
    cbv zeta beta iota; try destruct (ik_signed k); cbn [negb andb orb];
    repeat apply incl_app2; (apply incl_gate; [flag_impl|irefl]).
Qed.

Lemma cast_node_mono : forall e ty e1, incl_gen (cast_node q fa e ty e1) (cast_node q fb e ty e1).
Proof.
  intros e ty e1; unfold cast_node; rewrite ?Ert, ?finite_alarm_eq.
  destruct (intlike q ty).
  - destruct (unroll (typeof e1)); try destruct (intlike q (typeof e1));
      try irefl; (apply incl_gate; [flag_impl|irefl]).
  - destruct (unroll ty); try irefl; destruct (unroll (typeof e1)); try irefl;
      repeat apply incl_app2; (apply incl_gate; [flag_impl|irefl]).
Qed.

(** [apply incl_app2] unfolds the node definitions to find an [++], so
    the node lemmas are tried first. *)
Ltac mono_step :=
  first [ assumption | apply incl_refl | apply lval_node_mono | apply unop_node_mono
        | apply binop_node_mono | apply cast_node_mono
        | (unfold fconst_node; rewrite ?finite_alarm_eq; apply incl_gate; [flag_impl|irefl])
        | (apply incl_app2; mono_step)
        | (rewrite ?Ert; apply incl_gate; [flag_impl|irefl]) ].

(** Turning more checks on only adds alarms. *)
Theorem rte_exp_mono : forall e, incl_gen (rte_exp q fa e) (rte_exp q fb e).
Proof.
  intros e.
  induction e using exp_mut with
    (P0 := fun lv => incl_gen (rte_lchildren q fa lv) (rte_lchildren q fb lv))
    (P1 := fun h => incl_gen (rte_lhost q fa h) (rte_lhost q fb h))
    (P2 := fun o => incl_gen (rte_off q fa o) (rte_off q fb o));
    cbn [rte_exp rte_lchildren rte_lhost rte_off]; mono_step.
Qed.

Lemma rte_args_mono : forall l, incl_gen (rte_args q fa l) (rte_args q fb l).
Proof.
  induction l as [|a l IH]; cbn [rte_args]; [apply incl_refl|]. apply incl_app2; auto using rte_exp_mono.
Qed.

Lemma write_node_mono : forall lv, incl_gen (write_node q fa lv) (write_node q fb lv).
Proof.
  intros lv; unfold write_node; apply incl_app2; [apply aligned_access_mono|].
  rewrite lval_assertion_eq; apply incl_gate; [flag_impl|apply incl_refl].
Qed.

Theorem rte_instr_mono : forall i, incl_gen (rte_instr q fa i) (rte_instr q fb i).
Proof.
  assert (Hlc : forall lv, incl_gen (rte_lchildren q fa lv) (rte_lchildren q fb lv)).
  { intros [h o]; cbn [rte_lchildren]; apply incl_app2.
    - destruct h as [v|e]; cbn [rte_lhost]; [apply incl_refl|apply rte_exp_mono].
    - induction o as [|fty foff o IH|i o IH]; cbn [rte_off]; [apply incl_refl|exact IH|].
      apply incl_app2; [apply rte_exp_mono|exact IH]. }
  intros [lv e|[lv|] fn args|[lv|] args]; cbn [rte_instr];
    repeat first [ apply write_node_mono | apply rte_args_mono | apply rte_exp_mono | apply Hlc
                 | apply incl_refl | (apply incl_gate; [flag_impl|apply incl_refl]) | apply incl_app2 ].
Qed.

End Mono.

(* ========================================================================= *)
(* Trivial-alarm removal                                                      *)
(* ========================================================================= *)

(** [l1] is covered by [l2] up to the "invalid" tag: a trivially false
    alarm is tagged invalid when removal is on and untagged when it is
    off. *)
Definition sub_al (l1 l2 : gen) : Prop :=
  forall a inv, In (a, inv) l1 -> exists inv', In (a, inv') l2.

Lemma sub_refl : forall l, sub_al l l.
Proof. intros l a inv H; eauto. Qed.

Lemma sub_nil : forall l, sub_al [] l.
Proof. intros l a inv []. Qed.

Lemma sub_app2 : forall l1 l2 l3 l4, sub_al l1 l3 -> sub_al l2 l4 -> sub_al (l1 ++ l2) (l3 ++ l4).
Proof.
  intros l1 l2 l3 l4 H1 H2 a inv H; apply in_app_or in H as [H|H];
    [destruct (H1 _ _ H) as [i' Hi]|destruct (H2 _ _ H) as [i' Hi]]; exists i'; apply in_or_app; auto.
Qed.

Lemma sub_gate : forall c l1 l2, sub_al l1 l2 -> sub_al (gate c l1) (gate c l2).
Proof. intros [|] l1 l2 H; [exact H|apply sub_nil]. Qed.

Lemma sub_of_incl : forall l1 l2, incl_gen l1 l2 -> sub_al l1 l2.
Proof. intros l1 l2 H a inv Hin; exists inv; auto. Qed.

(** Closes [sub_al l1 l2] for explicit lists. *)
Ltac sub_solve :=
  let a := fresh "a" in let inv := fresh "inv" in let H := fresh "H" in
  intros a inv H; cbn [In app] in H;
  repeat match goal with Hd : _ \/ _ |- _ => destruct Hd as [Hd|Hd] end;
  try contradiction;
  match goal with Hd : (_, _) = (_, _) |- _ => injection Hd as <- <- end;
  eexists; cbn [In app]; repeat (first [left; reflexivity | right]).

Ltac triv_cases :=
  repeat match goal with |- context [match ?x with _ => _ end] =>
    let E := fresh "E" in destruct x eqn:E; cbv beta iota zeta end.

Lemma uminus_triv : forall rt e1 k, sub_al (uminus rt e1 k) (uminus false e1 k).
Proof. intros [|] e1 k; [|apply sub_refl]; unfold uminus; cbv zeta; triv_cases; sub_solve. Qed.

Lemma msa_triv : forall rt sg e op l r k, sub_al (msa rt sg e op l r k) (msa false sg e op l r k).
Proof. intros [|] sg e op l r k; [|apply sub_refl]; unfold msa; cbv zeta beta; triv_cases; sub_solve. Qed.

Lemma divmod_triv : forall rt d, sub_al (divmod rt d) (divmod false d).
Proof. intros [|] d; [|apply sub_refl]; unfold divmod; triv_cases; sub_solve. Qed.

Lemma signed_div_triv : forall rt e l r, sub_al (signed_div rt e l r) (signed_div false e l r).
Proof. intros [|] e l r; [|apply sub_refl]; unfold signed_div; cbv zeta; triv_cases; sub_solve. Qed.

Lemma shift_check_triv : forall rt e ub, sub_al (shift_check rt e ub) (shift_check false e ub).
Proof. intros [|] e ub; [|apply sub_refl]; unfold shift_check; cbv zeta; triv_cases; sub_solve. Qed.

Lemma shift_overflow_triv : forall q rt sg e op l r k,
  sub_al (shift_overflow q rt sg e op l r k) (shift_overflow q false sg e op l r k).
Proof. intros q [|] sg e op l r k; [|apply sub_refl]; unfold shift_overflow; cbv zeta; triv_cases; sub_solve. Qed.

Lemma downcast_triv : forall rt dst e, sub_al (downcast rt dst e) (downcast false dst e).
Proof. intros [|] dst e; [|apply sub_refl]; unfold downcast; cbv zeta; triv_cases; sub_solve. Qed.

Lemma f2i_triv : forall q rt ty e, sub_al (f2i q rt ty e) (f2i q false ty e).
Proof. intros q [|] ty e; [|apply sub_refl]; unfold f2i; cbv zeta beta; triv_cases; sub_solve. Qed.

Lemma pointer_value_triv : forall rt e, sub_al (pointer_value rt e) (pointer_value false e).
Proof. intros [|] e; [|apply sub_refl]; unfold pointer_value; cbn [andb]; triv_cases; sub_solve. Qed.

Lemma pointer_alignment_triv : forall rt e t, sub_al (pointer_alignment rt e t) (pointer_alignment false e t).
Proof. intros [|] e t; [|apply sub_refl]; unfold pointer_alignment; cbv zeta; cbn [negb]; triv_cases; sub_solve. Qed.

Lemma bool_value_triv : forall rt lv, sub_al (bool_value rt lv) (bool_value false lv).
Proof. intros [|] lv; [|apply sub_refl]; unfold bool_value; cbn [andb]; triv_cases; sub_solve. Qed.

Lemma valid_index_triv : forall q rt i n al1 fb1 al2 fb2,
  valid_index q rt i n = (al1, fb1) -> valid_index q false i n = (al2, fb2) ->
  fb1 = fb2 /\ sub_al al1 al2.
Proof.
  intros q rt i n al1 fb1 al2 fb2 H1 H2; unfold valid_index in H1, H2; cbv zeta in H1, H2.
  injection H2 as <- <-. destruct rt; injection H1 as <- <-; split; auto using sub_refl.
  triv_cases; sub_solve.
Qed.

Section Triv.

Variables (q : quirks) (fl : flags).

Lemma check_access_triv : forall lv acc def o t in_s,
  sub_al (check_access q fl lv acc def o t in_s) (check_access q (with_trivial fl) lv acc def o t in_s).
Proof.
  intros lv acc def o; revert def; induction o as [|fty foff o IH|i o IH]; intros def t in_s;
    cbn [check_access]; [apply sub_refl|apply IH|].
  change (f_safe_arrays (with_trivial fl)) with (f_safe_arrays fl).
  change (f_remove_trivial (with_trivial fl)) with false.
  destruct (unroll t) as [| | | | | |bt [n|] | | | ]; try apply sub_refl; [|apply IH].
  destruct (f_safe_arrays fl || negb in_s); [|apply IH].
  destruct (valid_index q (f_remove_trivial fl) i n) as [al1 fb1] eqn:V1.
  destruct (valid_index q false i n) as [al2 fb2] eqn:V2.
  destruct (valid_index_triv _ _ _ _ _ _ _ _ V1 V2) as [<- Hs].
  apply sub_app2; [exact Hs|apply IH].
Qed.

Lemma lval_assertion_triv : forall lv acc,
  sub_al (lval_assertion q fl lv acc) (lval_assertion q (with_trivial fl) lv acc).
Proof.
  intros [[v|e] o] acc; cbn [lval_assertion]; [apply check_access_triv|].
  destruct (is_fun (typeof_lval (LV (LMem e) o))); [apply sub_nil|apply check_access_triv].
Qed.

Lemma aligned_access_triv : forall lv, sub_al (aligned_access fl lv) (aligned_access (with_trivial fl) lv).
Proof.
  intros [[v|e] o]; cbn [aligned_access]; [apply sub_nil|].
  destruct (host_emits_alignment e); [apply sub_nil|]. apply sub_gate, pointer_alignment_triv.
Qed.

(** The generator lemmas come before [sub_app2], whose unification
    would otherwise unfold them. *)
Ltac triv_step :=
  first [ apply sub_nil | apply sub_refl
        | apply uminus_triv | apply msa_triv | apply divmod_triv | apply signed_div_triv
        | apply shift_check_triv | apply shift_overflow_triv | apply downcast_triv | apply f2i_triv
        | apply pointer_value_triv | apply pointer_alignment_triv | apply bool_value_triv
        | apply lval_assertion_triv | apply aligned_access_triv
        | (apply sub_gate; triv_step) | (apply sub_app2; triv_step) ].

Lemma lval_node_triv : forall lv, sub_al (lval_node q fl lv) (lval_node q (with_trivial fl) lv).
Proof. intros lv; unfold lval_node; cbv zeta; triv_cases; triv_step. Qed.

Lemma unop_node_triv : forall e op e1 t, sub_al (unop_node fl e op e1 t) (unop_node (with_trivial fl) e op e1 t).
Proof. intros e op e1 t; unfold unop_node; cbv zeta; triv_cases; triv_step. Qed.

Lemma binop_node_triv : forall e op e1 e2 t,
  sub_al (binop_node q fl e op e1 e2 t) (binop_node q (with_trivial fl) e op e1 e2 t).
Proof. intros e op e1 e2 t; unfold binop_node; cbv zeta; triv_cases; triv_step. Qed.

Lemma cast_node_triv : forall e ty e1, sub_al (cast_node q fl e ty e1) (cast_node q (with_trivial fl) e ty e1).
Proof. intros e ty e1; unfold cast_node; cbv zeta; triv_cases; triv_step. Qed.

Ltac texp_step :=
  first [ assumption | apply sub_nil | apply sub_refl
        | apply lval_node_triv | apply unop_node_triv | apply binop_node_triv | apply cast_node_triv
        | (unfold fconst_node; apply sub_refl)
        | (apply sub_gate; apply pointer_value_triv)
        | (apply sub_app2; texp_step) ].

(** Removing trivial alarms only removes alarms: every alarm emitted
    with removal on is emitted (possibly untagged) with removal off. *)
Theorem rte_exp_trivial_subset : forall e, sub_al (rte_exp q fl e) (rte_exp q (with_trivial fl) e).
Proof.
  intros e.
  induction e using exp_mut with
    (P0 := fun lv => sub_al (rte_lchildren q fl lv) (rte_lchildren q (with_trivial fl) lv))
    (P1 := fun h => sub_al (rte_lhost q fl h) (rte_lhost q (with_trivial fl) h))
    (P2 := fun o => sub_al (rte_off q fl o) (rte_off q (with_trivial fl) o));
    cbn [rte_exp rte_lchildren rte_lhost rte_off]; texp_step.
Qed.

Lemma rte_args_triv : forall l, sub_al (rte_args q fl l) (rte_args q (with_trivial fl) l).
Proof.
  induction l as [|a l IH]; cbn [rte_args]; [apply sub_nil|]. apply sub_app2; auto using rte_exp_trivial_subset.
Qed.

Theorem rte_instr_trivial_subset : forall i, sub_al (rte_instr q fl i) (rte_instr q (with_trivial fl) i).
Proof.
  assert (Hlc : forall lv, sub_al (rte_lchildren q fl lv) (rte_lchildren q (with_trivial fl) lv)).
  { intros [h o]; cbn [rte_lchildren]; apply sub_app2.
    - destruct h as [v|e]; cbn [rte_lhost]; [apply sub_nil|apply rte_exp_trivial_subset].
    - induction o as [|fty foff o IH|i o IH]; cbn [rte_off]; [apply sub_nil|exact IH|].
      apply sub_app2; [apply rte_exp_trivial_subset|exact IH]. }
  intros [lv e|[lv|] fn args|[lv|] args]; cbn [rte_instr]; unfold write_node;
    repeat first [ apply rte_args_triv | apply rte_exp_trivial_subset | apply Hlc | apply sub_nil
                 | apply sub_refl | apply aligned_access_triv
                 | (apply sub_gate; apply lval_assertion_triv) | apply sub_app2 ].
Qed.

(** Hence the removal is sound: alarms that hold without removal hold
    with it ([RteSound.rte_exp_sound] then applies to both settings). *)
Corollary all_hold_trivial : forall fl' en m e,
  all_hold q fl' en m (rte_exp q (with_trivial fl) e) -> all_hold q fl' en m (rte_exp q fl e).
Proof.
  intros fl' en m e H a inv Hin. destruct (rte_exp_trivial_subset e a inv Hin) as [i' Hi]. exact (H _ _ Hi).
Qed.

End Triv.

(* ========================================================================= *)
(* Invalid left-shift alarms are false (issue #196)                          *)
(* ========================================================================= *)

Lemma rng_max_lt_2_64 : forall sg k, rng_max sg (ik_bits k) < 2 ^ 64.
Proof.
  intros sg k; pose proof (ik_bits_le64 k); pose proof (ik_bits_ge8 k); unfold rng_max, max_signed, max_unsigned.
  destruct sg.
  - assert (2 ^ (ik_bits k - 1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia.
  - assert (2 ^ ik_bits k <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

(** With the verified strict comparison, a constant left shift that the
    trivial-alarm pass tags invalid really overflows: its alarm never
    holds. *)
Theorem shift_invalid_alarm_false : forall fl en m sg e1 e2 t k z1 z2 a,
  mem_ok m -> eval fl en m e1 = Ok (VInt z1) -> eval fl en m e2 = Ok (VInt z2) ->
  In (a, true) (shift_overflow q_verified true sg (EBinOp Shiftlt e1 e2 t) Shiftlt e1 e2 k) ->
  ~ holds q_verified fl en m a.
Proof.
  intros fl en m sg e1 e2 t k z1 z2 a Hm H1 H2 Hin Hh.
  unfold shift_overflow in Hin; cbv zeta in Hin.
  destruct (cfold e1) as [lv|] eqn:C1; destruct (cfold e2) as [rv|] eqn:C2; cbn [In] in Hin;
    try (destruct Hin as [Hin|[]]; discriminate).
  destruct ((0 <=? rv) && shl_exceeds (negb (q_shift_ge q_verified)) lv rv (rng_max sg (ik_bits k))) eqn:Ex;
    cbn [In] in Hin; [|contradiction].
  destruct Hin as [Hin|[]]; injection Hin as <-.
  apply andb_true_iff in Ex as [Er Ex]; apply Z.leb_le in Er. cbn [q_shift_ge q_verified negb] in Ex.
  destruct (cfold_sound _ _ _ _ _ _ Hm C1 H1) as [V1|[V1 _]]; [injection V1 as <-|discriminate].
  destruct (cfold_sound _ _ _ _ _ _ Hm C2 H2) as [V2|[V2 _]]; [injection V2 as <-|discriminate].
  pose proof (rng_max_lt_2_64 sg k) as Hmx. set (mx := rng_max sg (ik_bits k)) in *.
  assert (Hk : (if sg then OSigned else OUnsigned) = OSigned \/ (if sg then OSigned else OUnsigned) = OUnsigned)
    by (destruct sg; auto).
  destruct (z2 <=? shift_cap) eqn:Ec.
  - assert (Hmb : math_bin Shiftlt (TVZ z1) (TVZ z2) = Some (TVZ (z1 * 2 ^ z2)))
      by (cbn [math_bin]; rewrite (proj2 (Z.leb_le 0 z2) Er), Ec; reflexivity).
    apply (math_holds_int _ _ _ _ _ _ _ _ _ _ Upper _ _ _ H1 H2 Hmb Hk) in Hh.
    unfold shl_exceeds in Ex. destruct (z2 <? 128) eqn:E128.
    + apply Z.ltb_lt in Ex; lia.
    + apply Z.ltb_lt in Ex; apply Z.ltb_ge in E128.
      assert (2 ^ 64 <= 2 ^ z2) by (apply Z.pow_le_mono_r; lia).
      assert (2 ^ z2 <= z1 * 2 ^ z2) by (rewrite <- (Z.mul_1_l (2 ^ z2)) at 1; apply Z.mul_le_mono_nonneg_r; lia).
      lia.
  - unfold holds in Hh.
    assert (Hp : create_pred q_verified (AOverflow (if sg then OSigned else OUnsigned) (EBinOp Shiftlt e1 e2 t) mx Upper)
                 = bound_rel Upper mx (TmMath (EBinOp Shiftlt e1 e2 t))) by (destruct sg; reflexivity).
    rewrite Hp in Hh; unfold bound_rel in Hh; cbn [eval_pred eval_term obind math_op] in Hh.
    rewrite (eval_tc_int _ _ _ _ _ H1), (eval_tc_int _ _ _ _ _ H2) in Hh; cbv beta iota in Hh.
    cbn [obind math_bin] in Hh. rewrite Ec, andb_false_r in Hh. discriminate.
Qed.

(** The name cited by issue #196. *)
Definition invalid_implies_false := shift_invalid_alarm_false.
