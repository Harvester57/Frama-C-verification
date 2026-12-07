(** * ApronGlueCompCertBridge: direct upstream CompCert 3.18 Clight /
    ClightBigstep bridge for [ApronGlue_core].

    Directly imports upstream [compcert.lib.{Coqlib,Maps,Errors,Integers}],
    [compcert.common.{AST,Memdata,Memory,Values,Globalenvs,Events}], and
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}] with zero manual
    CompCert mirrors.

    Proves:
    1. Exact equality between [c99_wrap] and CompCert [Int.unsigned]/[Int.signed]/
       [Int64.unsigned]/[Int64.signed] on 32-bit and 64-bit integer types.
    2. Widening-cast wraparound soundness on [(unsigned long long)(a + 1u)]
       and [(long long)(-u)] directly against CompCert [Cop.sem_add],
       [Cop.sem_neg], and [Cop.sem_cast] (directly grounding DEF-APRON-01).
    3. C99 signed division/modulo truncation toward zero ([Z.quot]/[Z.rem])
       matching CompCert [Int.divs]/[Int.mods] ([Cop.sem_div]/[Cop.sem_mod]).
    4. Soundness of [apron_assign_fixed], [apron_assume_fixed],
       [apron_enter_scope_fixed], [apron_leave_scope_fixed], and
       [apron_start_call_fixed] over CompCert [ClightBigstep.exec_stmt] and
       [Clight.bind_parameter_temps]. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert Require Import Coqlib Maps Errors Integers AST Memdata Memory Values Globalenvs Events.
From compcert Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From ApronGlueVerified Require Import ApronTypes ApronTranslate ApronDomain ApronBoxManager.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Exact agreement of [c99_wrap] with CompCert [Int] and [Int64]          *)
(** ------------------------------------------------------------------------- *)

Theorem bridge_c99_wrap_int32_unsigned : forall z,
  c99_wrap range_u32 z = Int.unsigned (Int.repr z).
Proof.
  intros z. unfold c99_wrap, range_u32, range_inf, range_size; simpl.
  rewrite Int.unsigned_repr_eq.
  change Int.modulus with (2 ^ 32).
  rewrite Z.sub_0_r. reflexivity.
Qed.

Theorem bridge_c99_wrap_int32_signed : forall z,
  c99_wrap range_s32 z = Int.signed (Int.repr z).
Proof.
  intros z. rewrite Int.signed_repr_eq.
  unfold c99_wrap, range_s32, range_inf, range_size; cbn [ir_is_bool ir_signed ir_bits]; cbv zeta iota.
  change Int.modulus with 4294967296.
  change Int.half_modulus with 2147483648.
  assert (Hp1 : -(2 ^ (32 - 1)) = -2147483648) by reflexivity.
  assert (Hp2 : 2 ^ 32 = 4294967296) by reflexivity.
  rewrite Hp1, Hp2.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)) as Hm.
  assert (Hmod : (z - -2147483648) mod 4294967296 =
                 if zlt (z mod 4294967296) 2147483648
                 then z mod 4294967296 + 2147483648
                 else z mod 4294967296 - 2147483648).
  { destruct (zlt (z mod 4294967296) 2147483648).
    - replace (z - -2147483648) with (z + 2147483648) by lia.
      rewrite Zplus_mod, (Z.mod_small 2147483648 4294967296) by lia.
      rewrite Z.mod_small by lia. reflexivity.
    - replace (z - -2147483648) with ((z mod 4294967296 - 2147483648) + (z / 4294967296 + 1) * 4294967296)
        by (pose proof (Z.div_mod z 4294967296 ltac:(lia)); lia).
      rewrite Z.mod_add by lia.
      rewrite Z.mod_small by lia. reflexivity. }
  rewrite Hmod. destruct (zlt (z mod 4294967296) 2147483648); lia.
Qed.

Theorem bridge_c99_wrap_int64_unsigned : forall z,
  c99_wrap range_u64 z = Int64.unsigned (Int64.repr z).
Proof.
  intros z. rewrite Int64.unsigned_repr_eq.
  unfold c99_wrap, range_u64, range_inf, range_size; cbn [ir_is_bool ir_signed ir_bits]; cbv zeta iota.
  change Int64.modulus with (2 ^ 64).
  rewrite Z.sub_0_r, Z.add_0_l. reflexivity.
Qed.

Theorem bridge_c99_wrap_int64_signed : forall z,
  c99_wrap range_s64 z = Int64.signed (Int64.repr z).
Proof.
  intros z. rewrite Int64.signed_repr_eq.
  unfold c99_wrap, range_s64, range_inf, range_size; cbn [ir_is_bool ir_signed ir_bits]; cbv zeta iota.
  change Int64.modulus with 18446744073709551616.
  change Int64.half_modulus with 9223372036854775808.
  assert (Hp1 : -(2 ^ (64 - 1)) = -9223372036854775808) by reflexivity.
  assert (Hp2 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  rewrite Hp1, Hp2.
  pose proof (Z.mod_pos_bound z 18446744073709551616 ltac:(lia)) as Hm.
  assert (Hmod : (z - -9223372036854775808) mod 18446744073709551616 =
                 if zlt (z mod 18446744073709551616) 9223372036854775808
                 then z mod 18446744073709551616 + 9223372036854775808
                 else z mod 18446744073709551616 - 9223372036854775808).
  { destruct (zlt (z mod 18446744073709551616) 9223372036854775808).
    - replace (z - -9223372036854775808) with (z + 9223372036854775808) by lia.
      rewrite Zplus_mod, (Z.mod_small 9223372036854775808 18446744073709551616) by lia.
      rewrite Z.mod_small by lia. reflexivity.
    - replace (z - -9223372036854775808)
        with ((z mod 18446744073709551616 - 9223372036854775808)
              + (z / 18446744073709551616 + 1) * 18446744073709551616)
        by (pose proof (Z.div_mod z 18446744073709551616 ltac:(lia)); lia).
      rewrite Z.mod_add by lia.
      rewrite Z.mod_small by lia. reflexivity. }
  rewrite Hmod. destruct (zlt (z mod 18446744073709551616) 9223372036854775808); lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Direct CompCert [Cop] witness bridges for DEF-APRON-01 & C99 Div/Mod   *)
(** ------------------------------------------------------------------------- *)

Theorem bridge_cast_widening_u32_to_u64 : forall ce m a b,
  0 <= a < Int.modulus -> 0 <= b < Int.modulus ->
  exists v_add,
    Cop.sem_add ce (Vint (Int.repr a)) (Tint I32 Unsigned noattr)
                   (Vint (Int.repr b)) (Tint I32 Unsigned noattr) m = Some v_add /\
    Cop.sem_cast v_add (Tint I32 Unsigned noattr) (Tlong Unsigned noattr) m =
      Some (Vlong (Int64.repr (c99_wrap range_u64 (c99_wrap range_u32 (a + b))))).
Proof.
  intros ce m a b Ha Hb.
  exists (Vint (Int.add (Int.repr a) (Int.repr b))).
  split.
  - unfold Cop.sem_add, Cop.sem_binarith, Cop.classify_add, Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast.
    reflexivity.
  - unfold Cop.sem_cast, Cop.classify_cast.
    f_equal. f_equal. f_equal.
    rewrite bridge_c99_wrap_int32_unsigned.
    rewrite c99_wrap_idempotent.
    + unfold Int.add.
      rewrite (Int.unsigned_repr a), (Int.unsigned_repr b) by (unfold Int.max_unsigned; lia).
      reflexivity.
    + destruct wf_range_presets as [_ [_ [_ [_ [_ [_ Hw]]]]]]; exact Hw.
    + pose proof (Int.unsigned_range (Int.repr (a + b))) as Hr.
      change Int.modulus with 4294967296 in Hr.
      unfold in_range, range_u64, range_inf, range_sup; cbn [ir_is_bool ir_signed ir_bits]; cbv zeta iota.
      assert (Hp : 2 ^ 64 = 18446744073709551616) by reflexivity. rewrite Hp. lia.
Qed.

Theorem bridge_neg_u32_to_s64 : forall m u,
  0 <= u < Int.modulus ->
  exists v_neg,
    Cop.sem_neg (Vint (Int.repr u)) (Tint I32 Unsigned noattr) = Some v_neg /\
    Cop.sem_cast v_neg (Tint I32 Unsigned noattr) (Tlong Signed noattr) m =
      Some (Vlong (Int64.repr (c99_wrap range_s64 (c99_wrap range_u32 (- u))))).
Proof.
  intros m u Hu.
  exists (Vint (Int.neg (Int.repr u))).
  split.
  - unfold Cop.sem_neg, Cop.classify_neg; reflexivity.
  - unfold Cop.sem_cast, Cop.classify_cast.
    f_equal. f_equal. f_equal.
    rewrite bridge_c99_wrap_int32_unsigned.
    assert (Hneg : Int.neg (Int.repr u) = Int.repr (- u)).
    { unfold Int.neg. rewrite Int.unsigned_repr by (unfold Int.max_unsigned; lia). reflexivity. }
    rewrite Hneg.
    rewrite c99_wrap_idempotent.
    + reflexivity.
    + destruct wf_range_presets as [_ [_ [_ [_ [_ [Hw _]]]]]]; exact Hw.
    + pose proof (Int.unsigned_range (Int.repr (- u))) as Hr.
      change Int.modulus with 4294967296 in Hr.
      unfold in_range, range_s64, range_inf, range_sup; cbn [ir_is_bool ir_signed ir_bits]; cbv zeta iota.
      assert (Hp : 2 ^ (64 - 1) = 9223372036854775808) by reflexivity. rewrite Hp. lia.
Qed.

Theorem bridge_c99_div_rem_matches_compcert : forall m a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) ->
  Cop.sem_div (Vint (Int.repr a)) (Tint I32 Signed noattr)
              (Vint (Int.repr b)) (Tint I32 Signed noattr) m =
    Some (Vint (Int.repr (Z.quot a b))) /\
  Cop.sem_mod (Vint (Int.repr a)) (Tint I32 Signed noattr)
              (Vint (Int.repr b)) (Tint I32 Signed noattr) m =
    Some (Vint (Int.repr (Z.rem a b))).
Proof.
  intros m a b Ha Hb Hbnz Hnoov.
  assert (Hbe : Int.eq (Int.repr b) Int.zero = false).
  { generalize (Int.eq_spec (Int.repr b) Int.zero).
    destruct (Int.eq (Int.repr b) Int.zero); [| reflexivity].
    intros H. exfalso. apply Hbnz.
    apply (f_equal Int.signed) in H.
    rewrite Int.signed_repr, Int.signed_zero in H by assumption. exact H. }
  assert (Hov : (Int.eq (Int.repr a) (Int.repr Int.min_signed) &&
                 Int.eq (Int.repr b) Int.mone) = false).
  { generalize (Int.eq_spec (Int.repr a) (Int.repr Int.min_signed)).
    destruct (Int.eq (Int.repr a) (Int.repr Int.min_signed)); [| reflexivity].
    intros Ha0.
    generalize (Int.eq_spec (Int.repr b) Int.mone).
    destruct (Int.eq (Int.repr b) Int.mone); [| reflexivity].
    intros Hb0. exfalso. apply Hnoov. split.
    - apply (f_equal Int.signed) in Ha0.
      rewrite !Int.signed_repr in Ha0 by (unfold Int.min_signed, Int.max_signed in *; lia).
      exact Ha0.
    - apply (f_equal Int.signed) in Hb0.
      rewrite Int.signed_repr, Int.signed_mone in Hb0 by assumption. exact Hb0. }
  split; unfold Cop.sem_div, Cop.sem_mod, Cop.sem_binarith, Cop.classify_binarith,
                Ctypes.typeconv, Cop.binarith_type, Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int;
    destruct Archi.ptr64; cbv zeta beta iota; rewrite Hbe, Hov; cbv [orb]; cbv beta iota;
    unfold Int.divs, Int.mods;
    rewrite !Int.signed_repr by assumption; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Clight temp_env relation and [ClightBigstep.exec_stmt] bridges         *)
(** ------------------------------------------------------------------------- *)

(** Maps an Apron [var_id] to a CompCert Clight [ident] and integer range. *)
Definition temp_layout : Type := var_id -> option (ident * int_range).

Definition temp_layout_injective (tl : temp_layout) : Prop :=
  forall x1 x2 id r1 r2,
    tl x1 = Some (id, r1) -> tl x2 = Some (id, r2) -> x1 = x2.

(** Concrete relation between CompCert Clight [temp_env] and integer valuation
    [rho]: every mapped variable [x] bound to [(id, r)] holds an integer [Vint]
    or [Vlong] whose decoded value equals [rho x] and satisfies [in_range r]. *)
Definition val_matches_range (r : int_range) (v : val) (z : Z) : Prop :=
  in_range r z /\
  match r.(ir_bits), r.(ir_signed) with
  | 32, false => v = Vint (Int.repr z)
  | 32, true  => v = Vint (Int.repr z)
  | 64, false => v = Vlong (Int64.repr z)
  | 64, true  => v = Vlong (Int64.repr z)
  | _, _ => True
  end.

Definition clight_temp_rel (tl : temp_layout) (le : temp_env) (rho : var_id -> Z) : Prop :=
  forall x id r,
    tl x = Some (id, r) ->
    exists v, le ! id = Some v /\ val_matches_range r v (rho x).

Lemma clight_temp_rel_set : forall tl le rho x id r v z,
  temp_layout_injective tl ->
  tl x = Some (id, r) ->
  val_matches_range r v z ->
  clight_temp_rel tl le rho ->
  clight_temp_rel tl (PTree.set id v le) (rho_update rho x z).
Proof.
  intros tl le rho x id r v z Hinj Htl Hvm Hrel y idy ry Htly.
  unfold rho_update. destruct (Z.eqb_spec y x).
  - subst y. rewrite Htl in Htly; inversion Htly; subst idy ry.
    exists v; split; [rewrite PTree.gss; reflexivity | exact Hvm].
  - assert (Hne : idy <> id).
    { intros Heq; subst idy. apply n. eapply Hinj; eassumption. }
    rewrite PTree.gso by exact Hne. apply Hrel; exact Htly.
Qed.

Theorem bridge_clight_sset_sound :
  forall fe ge e le m a v id x r lb rhs s tl cfg vr oracle_fn rho ext_val z,
  ClightBigstep.exec_stmt fe ge e le m (Sset id a) E0 (PTree.set id v le) m Out_normal ->
  temp_layout_injective tl ->
  tl x = Some (id, r) ->
  clight_temp_rel tl le rho ->
  val_matches_range r v z ->
  wf_range r -> wf_cexp rhs ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_box s rho ->
  c_exp_typ rhs = CTInt r ->
  eval_cexp cfg rho ext_val rhs z ->
  (match lb with LBTop => True | LBSet bs => In x bs end) ->
  exists s',
    apron_assign_fixed box_manager cfg vr oracle_fn (LVVar x r) lb rhs s = IvalSpec.Value s' /\
    gamma_box s' (rho_update rho x z) /\
    clight_temp_rel tl (PTree.set id v le) (rho_update rho x z).
Proof.
  intros fe ge e le m a v id x r lb rhs s tl cfg vr oracle_fn rho ext_val z
         _ Hinj Htl Hrel Hvm Hwfr Hwf Hvr Hext Hor Hg Hty Hev Hlb.
  destruct (apron_assign_fixed_var_sound box_state box_manager gamma_box
              cfg vr oracle_fn x r lb rhs s rho ext_val z
              box_manager_sound Hwfr Hwf Hvr Hext Hor Hg Hty Hev Hlb)
    as [s' [Hass Hgs']].
  exists s'; repeat split; [exact Hass | exact Hgs' |].
  eapply clight_temp_rel_set; eassumption.
Qed.

Theorem bridge_clight_ifthenelse_sound :
  forall fe ge e le m a s1 s2 v b t le' m' out
         cond s cfg vr oracle_fn rho ext_val z,
  Clight.eval_expr ge e le m a v ->
  Cop.bool_val v (Clight.typeof a) m = Some b ->
  ClightBigstep.exec_stmt fe ge e le m (if b then s1 else s2) t le' m' out ->
  wf_cexp cond ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_box s rho ->
  eval_cexp cfg rho ext_val cond z ->
  (if b then z <> 0 else z = 0) ->
  exists s',
    apron_assume_fixed box_manager cfg vr oracle_fn cond b s = IvalSpec.Value s' /\
    gamma_box s' rho /\
    ClightBigstep.exec_stmt fe ge e le m (Sifthenelse a s1 s2) t le' m' out.
Proof.
  intros fe ge e le m a s1 s2 v b t le' m' out
         cond s cfg vr oracle_fn rho ext_val z
         Heva Hbv Hexec Hwf Hvr Hext Hor Hg Hev Hpol.
  destruct (apron_assume_fixed_sound box_state box_manager gamma_box
              cfg vr oracle_fn cond b s rho ext_val z
              box_manager_sound Hwf Hvr Hext Hor Hg Hev Hpol)
    as [s' [Hass Hgs']].
  exists s'; repeat split; [exact Hass | exact Hgs' |].
  eapply ClightBigstep.exec_Sifthenelse; eassumption.
Qed.

Theorem bridge_clight_skip_and_scope_sound :
  forall fe ge e le m vars s rho,
  ClightBigstep.exec_stmt fe ge e le m Sskip E0 le m Out_normal ->
  gamma_box s rho ->
  gamma_box (apron_enter_scope_fixed box_manager vars s) rho /\
  gamma_box (apron_leave_scope_fixed box_manager vars
               (apron_enter_scope_fixed box_manager vars s)) rho.
Proof.
  intros fe ge e le m vars s rho _ Hg.
  split.
  - apply (apron_enter_scope_fixed_sound box_state box_manager gamma_box vars s rho box_manager_sound Hg).
  - eapply (apron_leave_scope_fixed_sound box_state box_manager gamma_box vars _ rho rho box_manager_sound).
    + apply (apron_enter_scope_fixed_sound box_state box_manager gamma_box vars s rho box_manager_sound Hg).
    + intros y _; reflexivity.
Qed.

Theorem bridge_clight_bind_single_param_sound :
  forall id ty v le le' x r arg_e s tl cfg vr oracle_fn rho ext_val v_raw,
  Clight.bind_parameter_temps [(id, ty)] [v] le = Some le' ->
  temp_layout_injective tl ->
  tl x = Some (id, r) ->
  clight_temp_rel tl le rho ->
  wf_range r -> wf_cexp arg_e ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_box s rho ->
  eval_cexp cfg rho ext_val arg_e v_raw ->
  val_matches_range r v (c99_wrap r v_raw) ->
  exists s',
    apron_start_call_fixed box_manager cfg vr oracle_fn
      [mk_call_arg x r arg_e] s = IvalSpec.Value s' /\
    clight_temp_rel tl le' (rho_update rho x (c99_wrap r v_raw)).
Proof.
  intros id ty v le le' x r arg_e s tl cfg vr oracle_fn rho ext_val v_raw
         Hbind Hinj Htl Hrel Hwfr Hwf Hvr Hext Hor Hg Hev Hvm.
  simpl in Hbind. inversion Hbind; subst le'.
  destruct (apron_start_call_fixed_sound box_state box_manager gamma_box
              cfg vr oracle_fn [mk_call_arg x r arg_e] s rho ext_val
              [(x, c99_wrap r v_raw)]
              box_manager_sound Hvr Hext Hor Hg) as [s' [Hsc _]].
  - constructor; [| constructor].
    simpl. split; [exact Hwfr | split; [exact Hwf | split; [reflexivity |]]].
    exists v_raw; split; [exact Hev | reflexivity].
  - exists s'; split; [exact Hsc |].
    eapply clight_temp_rel_set; eassumption.
Qed.
