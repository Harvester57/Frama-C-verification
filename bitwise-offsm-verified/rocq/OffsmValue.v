(** * OffsmValue: Formally verified bit-level offsetmap abstract value
    ([Offsm_value] / [Eva__Offsm_value] in Frama-C 34.0~beta).

    Covers both little-endian ([le = true]) and big-endian ([le = false]),
    fixes all confirmed upstream defects in [offsm_value.ml] (negative [Rel]
    remainders in [merge_list], [read_bit] collapsing [UNINITIALIZED] to [0],
    [signed_default] synthesizing [BOTVALUE], [bnot] crashing on floats,
    [merge_list] crashing on size mismatch, and missing [strengthen_v] on
    shifts/casts), and preserves faithful [_upstream] bug models for
    [NegativeWitnesses.v] and Part E differential testing. *)

From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBitwise.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec OffsetmapLattice
  OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice IvalUnified CvalForwardBackward CvalOffsetmapBridge.
From BitwiseOffsmVerified Require Import BitwiseTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete bit-level operators on [cbit] and [cword]             *)
(** ========================================================================= *)

Definition cbit_bnot (b : cbit) : cbit :=
  match b with
  | CB_bit x => CB_bit (negb x)
  | CB_uninit => CB_uninit
  | CB_esc => CB_esc
  end.

Definition cbit_band (b1 b2 : cbit) : cbit :=
  match b1, b2 with
  | CB_bit x1, CB_bit x2 => CB_bit (x1 && x2)
  | CB_bit false, _ => CB_bit false
  | _, CB_bit false => CB_bit false
  | CB_esc, _ | _, CB_esc => CB_esc
  | _, _ => CB_uninit
  end.

Definition cbit_bor (b1 b2 : cbit) : cbit :=
  match b1, b2 with
  | CB_bit x1, CB_bit x2 => CB_bit (x1 || x2)
  | CB_bit true, _ => CB_bit true
  | _, CB_bit true => CB_bit true
  | CB_esc, _ | _, CB_esc => CB_esc
  | _, _ => CB_uninit
  end.

Definition cbit_bxor (b1 b2 : cbit) : cbit :=
  match b1, b2 with
  | CB_bit x1, CB_bit x2 => CB_bit (xorb x1 x2)
  | CB_esc, _ | _, CB_esc => CB_esc
  | _, _ => CB_uninit
  end.

Definition cword_bnot (cw : cword) : cword := fun k => cbit_bnot (cw k).
Definition cword_band (cw1 cw2 : cword) : cword := fun k => cbit_band (cw1 k) (cw2 k).
Definition cword_bor  (cw1 cw2 : cword) : cword := fun k => cbit_bor  (cw1 k) (cw2 k).
Definition cword_bxor (cw1 cw2 : cword) : cword := fun k => cbit_bxor (cw1 k) (cw2 k).

Definition cword_shift (le : bool) (w : Z) (signed : bool) (dir : shift_dir) (n : Z) (cw : cword) : cword :=
  fun k =>
    if (0 <=? k) && (k <? w) then
      match dir, le with
      | SLeft, true => if k <? n then CB_bit false else cw (k - n)
      | SLeft, false => if k <? w - n then cw (k + n) else CB_bit false
      | SRight, true =>
          if k <? w - n then cw (k + n)
          else if signed then cw (w - 1) else CB_bit false
      | SRight, false =>
          if k <? n then (if signed then cw 0 else CB_bit false)
          else cw (k - n)
      end
    else CB_bit false.

Definition cword_cast (le : bool) (old_w new_w : Z) (signed : bool) (cw : cword) : cword :=
  fun k =>
    if (0 <=? k) && (k <? new_w) then
      if new_w <=? old_w then
        if le then cw k else cw (k + (old_w - new_w))
      else
        if le then
          if k <? old_w then cw k
          else if signed then cw (old_w - 1) else CB_bit false
        else
          let pad := new_w - old_w in
          if k <? pad then (if signed then cw 0 else CB_bit false)
          else cw (k - pad)
    else CB_bit false.

(** ========================================================================= *)
(** Section 2: Basic offsetmap helpers & [ov_basic_find]                      *)
(** ========================================================================= *)

Definition ov_default (size : Z) : offsetmap :=
  om_create_isotropic size vou_zero.

Definition ov_inject (size : Z) (v : v_or_uninit) : offsetmap :=
  om_create size v size.

Definition ov_basic_copy (start size : Z) (m : offsetmap) : or_bottom offsetmap :=
  om_copy_slice start (start + size - 1) m.

Definition ov_basic_paste (start size_src : Z) (src dst : offsetmap) : or_bottom offsetmap :=
  om_paste_slice (VKnown 0 (om_size dst - 1)) true src size_src
    (IRange (Some start) (Some start) 0 1) dst.

Definition vou_reinterpret_unsigned (size : Z) (v : v_or_uninit) : v_or_uninit :=
  if size <=? 0 then mk_vou (vou_flags v) VTop
  else
    match vou_val v with
    | VBot | VZero | VTop => v
    | VInt lo hi rem modu =>
        let itv := IvalArith.cast size false (IvalSpec.mk_itv lo hi rem modu) in
        mk_vou (vou_flags v)
          (mk_v_int (IvalSpec.min itv) (IvalSpec.max itv) (IvalSpec.rem itv) (IvalSpec.modu itv))
    end.

Definition ov_basic_find (le : bool) (start size : Z) (m : offsetmap) : v_or_uninit :=
  vou_reinterpret_unsigned size (om_find_single le false start size m).

Definition ov_basic_add (le : bool) (start size : Z) (v : v_or_uninit) (m : offsetmap) : or_bottom offsetmap :=
  let v_init_only := mk_vou (mk_v_flags true false) (vou_val v) in
  om_update le true (VKnown 0 (om_size m - 1))
    (IRange (Some start) (Some start) 0 1) size v_init_only 200 m.

Theorem ov_default_wf : forall size, wf_offsetmap (ov_default size).
Proof.
  intro size. apply om_create_isotropic_wf. exact vou_zero_wf.
Qed.

Theorem ov_default_size : forall size, 0 <= size -> om_size (ov_default size) = size.
Proof.
  intros size Hsz. unfold ov_default, om_create_isotropic, om_size.
  destruct (Z.leb_spec size 0); simpl; lia.
Qed.

Theorem ov_default_sound : forall le size,
  0 < size ->
  gamma_offsetmap le (ov_default size) (fun _ => CB_bit false).
Proof.
  intros le size Hsz. apply om_create_isotropic_sound; [exact vou_zero_wf | exact Hsz |].
  intros p _. simpl. reflexivity.
Qed.

Theorem ov_inject_wf : forall size v, wf_vou v -> wf_offsetmap (ov_inject size v).
Proof.
  intros size v Hwv. apply om_create_wf. exact Hwv.
Qed.

Theorem ov_inject_size : forall size v, 0 <= size -> om_size (ov_inject size v) = size.
Proof.
  intros size v Hsz. apply om_create_size. exact Hsz.
Qed.

Theorem ov_inject_sound : forall le size v cw,
  wf_vou v -> 0 < size ->
  gamma_v le size v cw ->
  gamma_offsetmap le (ov_inject size v) (fun p => if (0 <=? p) && (p <? size) then cw p else CB_bit false).
Proof.
  intros le size v cw Hwv Hsz Hg.
  apply om_create_single_word_sound; [exact Hwv | exact Hsz |].
  eapply gamma_v_eq_on; [| exact Hg].
  intros k Hk. unfold mem_read_slice. rewrite Z.add_0_l.
  replace ((0 <=? k) && (k <? size)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Lemma vou_reinterpret_unsigned_wf : forall size v,
  wf_vou v -> wf_vou (vou_reinterpret_unsigned size v).
Proof.
  intros size [f [| | lo hi r m |]] Hwv; unfold vou_reinterpret_unsigned; simpl in *;
    destruct (size <=? 0) eqn:Hsz; try exact I; try exact Hwv.
  apply Z.leb_gt in Hsz.
  apply mk_v_int_wf.
  apply CvalOffsetmapBridge.itv_wf_to_ival_in.
  apply IvalArith.cast_wf; [lia | apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwv].
Qed.

Lemma vou_reinterpret_unsigned_sound : forall le size v cw,
  0 < size -> wf_vou v ->
  gamma_v le size v cw ->
  gamma_v le size (vou_reinterpret_unsigned size v) cw.
Proof.
  intros le size [f [| | lo hi r m |]] cw Hsz Hwv Hg; unfold vou_reinterpret_unsigned; simpl in *;
    replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz);
    try exact Hg.
  destruct Hg as [n [Hn Hbits]].
  apply mk_v_int_gamma_v.
  - apply CvalOffsetmapBridge.itv_wf_to_ival_in.
    apply IvalArith.cast_wf; [lia | apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwv].
  - exists (IvalSpec.z_cast size false n). split.
    + apply CvalOffsetmapBridge.itv_gamma_to_ival_in.
      apply IvalArith.cast_sound; [lia | apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwv |].
      apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hn.
    + intros k Hk. specialize (Hbits k Hk).
      destruct (cw k) as [b | |]; [| exact Hbits | exact Hbits].
      rewrite Hbits. unfold IvalSpec.z_cast.
      pose proof (bit_pos_range le size k Hk) as Hbp.
      rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Theorem ov_basic_find_wf : forall le start size m,
  wf_offsetmap m -> wf_vou (ov_basic_find le start size m).
Proof.
  intros le start size m Hwf.
  apply vou_reinterpret_unsigned_wf, om_find_single_wf. exact Hwf.
Qed.

Theorem ov_basic_find_sound : forall le start size m M,
  wf_offsetmap m -> 0 < size -> 0 <= start -> start + size <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le size (ov_basic_find le start size m) (mem_read_slice M start).
Proof.
  intros le start size m M Hwf Hsz Hst Hbd Hg.
  apply vou_reinterpret_unsigned_sound; [exact Hsz | apply om_find_single_wf; exact Hwf |].
  exact (om_find_single_sound le false start size m M Hwf Hsz Hst Hbd Hg).
Qed.

(** ========================================================================= *)
(** Section 3: Fixed [read_bit] and [explode]                                 *)
(** ========================================================================= *)

Definition ival_in_has_zero (iv : ival_in) : bool :=
  match iv with
  | IBot => false
  | IRange lo hi rem modu =>
      (match lo with None => true | Some a => a <=? 0 end) &&
      (match hi with None => true | Some b => 0 <=? b end) &&
      Z.eqb (0 mod modu) rem
  end.

Definition ival_in_has_nonzero (iv : ival_in) : bool :=
  match iv with
  | IBot => false
  | IRange lo hi rem modu =>
      match lo, hi with
      | Some a, Some b => negb ((a =? 0) && (b =? 0))
      | _, _ => true
      end
  end.

Definition ov_read_bit (le : bool) (m : offsetmap) (bit : Z) : bit_info :=
  let v := ov_basic_find le bit 1 m in
  if negb (v_init (vou_flags v)) || v_esc (vou_flags v) then BitZeroOne
  else
    match vou_val v with
    | VZero => BitZero
    | VInt lo hi rem modu =>
        let iv := IRange lo hi rem modu in
        match ival_in_has_zero iv, ival_in_has_nonzero iv with
        | true, true => BitZeroOne
        | true, false => BitZero
        | false, true => BitOne
        | false, false => BitZeroOne
        end
    | VBot | VTop => BitZeroOne
    end.

Lemma ival_in_has_zero_sound : forall lo hi r m,
  wf_ival_in (IRange lo hi r m) ->
  gamma_ival_in (IRange lo hi r m) 0 ->
  ival_in_has_zero (IRange lo hi r m) = true.
Proof.
  intros lo hi r m Hwf (Hlo & Hhi & Hmod).
  unfold ival_in_has_zero, bound_le, bound_ge in *.
  rewrite !andb_true_iff, Z.eqb_eq.
  repeat split.
  - destruct lo; [apply Z.leb_le; exact Hlo | reflexivity].
  - destruct hi; [apply Z.leb_le; exact Hhi | reflexivity].
  - exact Hmod.
Qed.

Lemma ival_in_has_nonzero_sound : forall lo hi r m n,
  gamma_ival_in (IRange lo hi r m) n ->
  n <> 0 ->
  ival_in_has_nonzero (IRange lo hi r m) = true.
Proof.
  intros [a|] [b|] r m n (Hlo & Hhi & _) Hnz; simpl in *; try reflexivity.
  rewrite negb_true_iff, andb_false_iff, !Z.eqb_neq. lia.
Qed.

Lemma cast1_false_bounds : forall it n,
  IvalSpec.wf it ->
  IvalSpec.gamma (IvalArith.cast 1 false it) n ->
  0 <= n <= 1.
Proof.
  intros [lo hi r md] n Hwf Hgn.
  destruct Hwf as (Hmd & _).
  unfold IvalArith.cast in Hgn.
  destruct (Z.leb_spec 1 0); [lia |].
  set (factor := Z.pow 2 1) in *.
  set (mask := Z.pow 2 (1 - 1)) in *.
  assert (Hfac : factor = 2) by (subst factor; reflexivity).
  set (gm := Z.gcd factor md) in *.
  set (gr := Z.modulo r gm) in *.
  assert (Hm_pos : 0 < gm).
  { subst gm. pose proof (Z.gcd_nonneg factor md).
    destruct (Z.eq_dec (Z.gcd factor md) 0) as [Hzg |]; [apply Z.gcd_eq_0_l in Hzg; lia | lia]. }
  pose proof (round_up_to_r_bounds 0 gr gm Hm_pos) as Hru.
  pose proof (round_down_to_r_bounds (factor - 1) gr gm Hm_pos) as Hrd.
  set (ru := round_up_to_r 0 gr gm) in *.
  set (rd := round_down_to_r (factor - 1) gr gm) in *.
  assert (Hbest :
    IvalSpec.gamma (IvalSpec.mk_itv (Some ru) (Some rd) gr gm) n ->
    0 <= n <= 1).
  { intros Hg. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in Hg.
    simpl in Hg. destruct Hg as [Hlo [Hhi _]]. lia. }
  simpl IvalSpec.min in Hgn; simpl IvalSpec.max in Hgn;
    simpl IvalSpec.modu in Hgn; simpl IvalSpec.rem in Hgn.
  change (Z.gcd factor md) with gm in Hgn.
  change (Z.modulo r gm) with gr in Hgn.
  change (round_up_to_r 0 gr gm) with ru in Hgn.
  change (round_down_to_r (factor - 1) gr gm) with rd in Hgn.
  destruct lo as [a|], hi as [b|];
    try (apply Hbest; exact Hgn).
  destruct (Z.eqb_spec (Z.div a factor) (Z.div b factor)) as [Heq | Hneq].
  - destruct (Z.eqb_spec (Z.div a factor) 0) as [Hz | Hnz].
    + destruct Hgn as [Hlo [Hhi _]]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hlo, Hhi; simpl in Hlo, Hhi.
      pose proof (Z.div_mod a factor ltac:(lia)) as Hda.
      pose proof (Z.mod_pos_bound a factor ltac:(lia)) as Hma.
      pose proof (Z.div_mod b factor ltac:(lia)) as Hdb.
      pose proof (Z.mod_pos_bound b factor ltac:(lia)) as Hmb.
      lia.
    + destruct Hgn as [Hlo [Hhi _]]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hlo, Hhi; simpl in Hlo, Hhi.
      pose proof (proj2 (IvalArith.z_cast_shift 1 false a ltac:(lia))) as Ha.
      pose proof (proj2 (IvalArith.z_cast_shift 1 false b ltac:(lia))) as Hb.
      simpl in Ha, Hb. lia.
  - apply Hbest; exact Hgn.
Qed.

Lemma vou_reinterpret_unsigned_1_bound : forall f lo hi r md n,
  wf_vou (mk_vou f (VInt lo hi r md)) ->
  gamma_vou_val (vou_reinterpret_unsigned 1 (mk_vou f (VInt lo hi r md))) (CV_int n) ->
  n = 0 \/ n = 1.
Proof.
  intros f lo hi r md n Hwf Hgv.
  unfold vou_reinterpret_unsigned in Hgv; simpl in Hgv.
  set (itv := IvalArith.cast 1 false (IvalSpec.mk_itv lo hi r md)) in *.
  assert (Hw_src : IvalSpec.wf (IvalSpec.mk_itv lo hi r md))
    by (apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwf).
  assert (Hw_itv : IvalSpec.wf itv)
    by (unfold itv; apply IvalArith.cast_wf; [lia | exact Hw_src]).
  assert (Hn01 : n = 0 \/ IvalSpec.gamma itv n).
  { destruct (mk_v_int (IvalSpec.min itv) (IvalSpec.max itv) (IvalSpec.rem itv) (IvalSpec.modu itv))
      as [| | lo' hi' r' m' |] eqn:Emk; simpl in Hgv; try contradiction.
    - left. exact Hgv.
    - right.
      destruct itv as [mn mx r0 m0] eqn:Eitv; simpl in *.
      unfold mk_v_int in Emk.
      destruct mn as [a|], mx as [b|].
      + destruct ((a =? 0) && (b =? 0)); inversion Emk; subst.
        apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hgv.
      + inversion Emk; subst.
        apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hgv.
      + inversion Emk; subst.
        apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hgv.
      + destruct (m0 =? 1); inversion Emk; subst.
        apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hgv.
    - destruct itv as [mn mx r0 m0] eqn:Eitv.
      assert (Hmn_some : mn <> None /\ mx <> None).
      { unfold itv, IvalArith.cast in Eitv.
        destruct (Z.leb_spec 1 0); [lia |].
        cbv zeta in Eitv. simpl IvalSpec.min in Eitv; simpl IvalSpec.max in Eitv.
        destruct lo, hi;
          repeat match type of Eitv with context[if ?c then _ else _] => destruct c end;
          inversion Eitv; split; discriminate. }
      simpl in Emk, Hw_itv. unfold mk_v_int in Emk.
      destruct mn as [a|], mx as [b|];
        try (exfalso; destruct Hmn_some; congruence).
      destruct ((a =? 0) && (b =? 0)); [discriminate |].
      destruct Hw_itv as (_ & _ & _ & _ & Hord). simpl in Hord.
      destruct (a >? b) eqn:Egt; [apply Z.gtb_lt in Egt; lia | discriminate]. }
  destruct Hn01 as [-> | Hgn]; [left; reflexivity |].
  pose proof (cast1_false_bounds (IvalSpec.mk_itv lo hi r md) n Hw_src Hgn) as Hbd.
  lia.
Qed.

Theorem ov_read_bit_sound : forall le m M bit,
  wf_offsetmap m ->
  0 <= bit < om_size m ->
  gamma_offsetmap le m M ->
  match ov_read_bit le m bit with
  | BitZero => M bit = CB_bit false
  | BitOne => M bit = CB_bit true
  | BitZeroOne => Logic.True
  end.
Proof.
  intros le m M bit Hwf Hbit Hg.
  unfold ov_read_bit.
  set (v := ov_basic_find le bit 1 m).
  assert (Hwv : wf_vou v) by (apply ov_basic_find_wf; exact Hwf).
  assert (Hgv : gamma_v le 1 v (mem_read_slice M bit))
    by (apply ov_basic_find_sound; [exact Hwf | lia | lia | lia | exact Hg]).
  destruct (negb (v_init (vou_flags v)) || v_esc (vou_flags v)) eqn:Efl; [exact I |].
  rewrite orb_false_iff, negb_false_iff in Efl. destruct Efl as [Hi He].
  destruct v as [fl vs] eqn:Ev; simpl in Hi, He.
  simpl vou_val.
  destruct vs as [| | lo hi r md |]; simpl in Hgv; try exact I.
  - specialize (Hgv 0 ltac:(lia)). unfold mem_read_slice in Hgv. rewrite Z.add_0_r in Hgv.
    destruct (M bit) as [b | |]; simpl in Hgv; [subst b; reflexivity | congruence | congruence].
  - destruct Hgv as [n [Hgn Hbits]].
    specialize (Hbits 0 ltac:(lia)). unfold mem_read_slice in Hbits. rewrite Z.add_0_r in Hbits.
    assert (Hn01 : n = 0 \/ n = 1).
    { unfold v, ov_basic_find in Ev.
      destruct (om_find_single le false bit 1 m) as [fl0 vs0] eqn:Eraw.
      pose proof (om_find_single_wf le false bit 1 m Hwf) as Hwraw.
      rewrite Eraw in Hwraw.
      destruct vs0 as [| | l0 h0 r0 m0 |].
      1-2: unfold vou_reinterpret_unsigned in Ev; simpl in Ev; congruence.
      2: unfold vou_reinterpret_unsigned in Ev; simpl in Ev; congruence.
      apply (vou_reinterpret_unsigned_1_bound fl0 l0 h0 r0 m0 n Hwraw).
      rewrite Ev. exact Hgn. }
    destruct (M bit) as [b | |]; simpl in Hbits; [| congruence | congruence].
    assert (Hb_eq : b = negb (Z.eqb n 0)).
    { rewrite Hbits. unfold bit_pos. destruct le; destruct Hn01 as [-> | ->]; reflexivity. }
    cbv zeta.
    destruct (ival_in_has_zero (IRange lo hi r md)) eqn:Hz,
             (ival_in_has_nonzero (IRange lo hi r md)) eqn:Hnz; try exact I.
    + pose proof (ival_in_has_nonzero_sound lo hi r md n Hgn) as Hnz_imp.
      assert (Hn0 : n = 0) by (destruct (Z.eq_dec n 0); [assumption | specialize (Hnz_imp ltac:(assumption)); congruence]).
      subst n. rewrite Hb_eq. reflexivity.
    + pose proof (ival_in_has_zero_sound lo hi r md Hwv) as Hz_imp.
      assert (Hnnz : n <> 0) by (intro H0; subst n; specialize (Hz_imp Hgn); congruence).
      destruct Hn01 as [-> | ->]; [contradiction |].
      rewrite Hb_eq. reflexivity.
Qed.

Definition explode_emit_run (orig : slice) (a b : Z) (k : bit_info) : offsetmap :=
  if b <? a then []
  else
    match k with
    | BitZero => [mk_slice a b 0 1 vou_zero]
    | BitOne =>
        let len := b - a + 1 in
        [mk_norm_slice a b 0 len (vou_singleton (Z.pow 2 len - 1))]
    | BitZeroOne => [slice_restrict orig a b]
    end.

Fixpoint explode_slice_bits (le : bool) (orig : slice) (full_m : offsetmap)
  (cur run_start : Z) (run_kind : bit_info) (fuel : nat) : offsetmap :=
  match fuel with
  | 0%nat => explode_emit_run orig run_start (sl_hi orig) run_kind
  | S fuel' =>
      if sl_hi orig <? cur then explode_emit_run orig run_start (sl_hi orig) run_kind
      else
        let bk := ov_read_bit le full_m cur in
        let same :=
          match run_kind, bk with
          | BitZero, BitZero => true
          | BitOne, BitOne => true
          | BitZeroOne, BitZeroOne => true
          | _, _ => false
          end
        in
        if same then explode_slice_bits le orig full_m (cur + 1) run_start run_kind fuel'
        else
          om_append_coalesce
            (explode_emit_run orig run_start (cur - 1) run_kind)
            (explode_slice_bits le orig full_m (cur + 1) cur bk fuel')
  end.

Definition explode_slice (le : bool) (full_m : offsetmap) (s : slice) : offsetmap :=
  let lo := sl_lo s in
  let hi := sl_hi s in
  let bk0 := ov_read_bit le full_m lo in
  explode_slice_bits le s full_m (lo + 1) lo bk0 (Z.to_nat (hi - lo + 1)).

Fixpoint explode_list (le : bool) (full_m cur_m : offsetmap) : offsetmap :=
  match cur_m with
  | [] => []
  | s :: tl => om_append_coalesce (explode_slice le full_m s) (explode_list le full_m tl)
  end.

Definition ov_explode (le : bool) (m : offsetmap) : offsetmap :=
  explode_list le m m.

Lemma testbit_pow2_minus1 : forall len k,
  0 <= k < len ->
  Z.testbit (Z.pow 2 len - 1) k = true.
Proof.
  intros len k Hk.
  replace (Z.pow 2 len - 1) with (Z.ones len) by (rewrite Z.ones_equiv; reflexivity).
  apply Z.ones_spec_low. exact Hk.
Qed.

Lemma emit_run_wf : forall orig a b k,
  wf_slice orig ->
  sl_lo orig <= a -> a <= b -> b <= sl_hi orig ->
  wf_slices_from a (explode_emit_run orig a b k) /\
  explode_emit_run orig a b k <> [] /\
  om_last_hi (explode_emit_run orig a b k) = b.
Proof.
  intros orig a b k Hws Hla Hab Hbh.
  unfold explode_emit_run.
  replace (b <? a) with false by (symmetry; apply Z.ltb_ge; exact Hab).
  destruct k.
  - split; [split; [unfold wf_slice; simpl; repeat split; try lia; try exact I; intros _; split; reflexivity | split; [reflexivity | split; exact I]] |].
    split; [discriminate | reflexivity].
  - set (len := b - a + 1).
    assert (Hws1 : wf_slice (mk_norm_slice a b 0 len (vou_singleton (Z.pow 2 len - 1))))
      by (apply mk_norm_slice_wf; [lia | apply vou_singleton_wf]).
    split; [split; [exact Hws1 | split; [apply mk_norm_slice_lo | split; exact I]] |].
    split; [discriminate | simpl; apply mk_norm_slice_hi].
  - split; [split; [apply slice_restrict_wf; [exact Hws | lia] | split; [apply slice_restrict_lo | split; exact I]] |].
    split; [discriminate | simpl; apply slice_restrict_hi].
Qed.

Definition run_invariant (M : mem) (a b : Z) (k : bit_info) : Prop :=
  forall p, a <= p <= b ->
    match k with
    | BitZero => M p = CB_bit false
    | BitOne => M p = CB_bit true
    | BitZeroOne => Logic.True
    end.

Lemma emit_run_sound : forall le orig M a b k,
  wf_slice orig ->
  sl_lo orig <= a -> a <= b -> b <= sl_hi orig ->
  run_invariant M a b k ->
  gamma_slice le orig M ->
  gamma_offsetmap le (explode_emit_run orig a b k) M.
Proof.
  intros le orig M a b k Hws Hla Hab Hbh Hk Hg.
  unfold explode_emit_run.
  replace (b <? a) with false by (symmetry; apply Z.ltb_ge; exact Hab).
  destruct k.
  - constructor; [| constructor].
    apply gamma_slice_isotropic_iff; [unfold wf_slice; simpl; repeat split; try lia; intros _; split; reflexivity | reflexivity |].
    simpl. intros p Hp. unfold gamma_bit; simpl.
    pose proof (Hk p ltac:(lia)) as HpM. simpl in HpM. rewrite HpM. reflexivity.
  - set (len := b - a + 1).
    assert (Hlen : 0 < len) by (unfold len; lia).
    constructor; [| constructor].
    unfold mk_norm_slice.
    destruct (vou_is_isotropic (vou_singleton (Z.pow 2 len - 1))) eqn:Eiso.
    + exfalso. unfold vou_singleton, vou_is_isotropic, mk_v_int in Eiso; simpl in Eiso.
      assert (Hpow2 : 2 <= Z.pow 2 len).
      { replace 2 with (Z.pow 2 1) at 1 by reflexivity. apply Z.pow_le_mono_r; lia. }
      destruct ((Z.pow 2 len - 1 =? 0) && (Z.pow 2 len - 1 =? 0)) eqn:Ez; try discriminate.
      rewrite andb_true_iff, !Z.eqb_eq in Ez. lia.
    + replace (len <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hlen).
      rewrite Z.mod_0_l by lia.
      intros w0 Hmod Hle Hlt. unfold abs_rem in Hmod; simpl in Hmod, Hle, Hlt.
      assert (Hw0 : w0 = a).
      { assert (Hdiv : (w0 - a) mod len = 0).
        { rewrite Zminus_mod. rewrite Z.add_0_r in Hmod.
          first [rewrite Hmod | rewrite <- Hmod].
          first [replace (a mod len - a mod len) with 0 by lia
                | replace (w0 mod len - w0 mod len) with 0 by lia].
          apply Z.mod_0_l; lia. }
        pose proof (Z.div_mod (w0 - a) len ltac:(lia)) as Hdm.
        rewrite Hdiv, Z.add_0_r in Hdm.
        set (q := (w0 - a) / len) in *.
        assert (Hq0 : q = 0) by (destruct (Z_le_gt_dec 1 q); [nia | destruct (Z_le_gt_dec q (-1)); nia]).
        lia. }
      subst w0. exists (fun _ => CB_bit true). split.
      * apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
        exists (Z.pow 2 len - 1). split.
        -- apply gamma_ival_in_singleton; reflexivity.
        -- intros k Hk2. rewrite testbit_pow2_minus1; [reflexivity | apply bit_pos_range; exact Hk2].
      * intros p Hpr. simpl in Hpr; unfold len in Hpr.
        pose proof (Hk p ltac:(lia)) as HpM. simpl in HpM. rewrite HpM. reflexivity.
  - constructor; [| constructor].
    apply gamma_slice_restrict; try assumption; lia.
Qed.

Lemma explode_slice_bits_wf : forall fuel le orig full_m cur rs rk,
  wf_slice orig ->
  sl_lo orig <= rs -> rs < cur -> cur <= sl_hi orig + 1 ->
  (sl_hi orig + 1 - cur <= Z.of_nat fuel)%Z ->
  wf_slices_from rs (explode_slice_bits le orig full_m cur rs rk fuel) /\
  explode_slice_bits le orig full_m cur rs rk fuel <> [] /\
  om_last_hi (explode_slice_bits le orig full_m cur rs rk fuel) = sl_hi orig.
Proof.
  induction fuel as [| fuel' IH]; intros le orig full_m cur rs rk Hws Hla Hrc Hcu Hfl; simpl.
  - assert (cur = sl_hi orig + 1) by lia. subst cur.
    apply emit_run_wf; try assumption; lia.
  - destruct (sl_hi orig <? cur) eqn:Ehi.
    + apply Z.ltb_lt in Ehi. assert (cur = sl_hi orig + 1) by lia. subst cur.
      apply emit_run_wf; try assumption; lia.
    + apply Z.ltb_ge in Ehi.
      set (bk := ov_read_bit le full_m cur).
      destruct (match rk, bk with
                | BitZero, BitZero => true
                | BitOne, BitOne => true
                | BitZeroOne, BitZeroOne => true
                | _, _ => false
                end).
      * apply (IH le orig full_m (cur + 1) rs rk); try assumption; lia.
      * destruct (emit_run_wf orig rs (cur - 1) rk Hws Hla ltac:(lia) ltac:(lia)) as (Hw1 & Hne1 & Hhi1).
        destruct (IH le orig full_m (cur + 1) cur bk Hws ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (Hw2 & Hne2 & Hhi2).
        assert (Hw2_wf : match explode_emit_run orig rs (cur - 1) rk with
                         | [] => wf_slices_from rs (explode_slice_bits le orig full_m (cur + 1) cur bk fuel')
                         | _ :: _ => wf_slices_from (om_last_hi (explode_emit_run orig rs (cur - 1) rk) + 1)
                                                    (explode_slice_bits le orig full_m (cur + 1) cur bk fuel')
                         end).
        { destruct (explode_emit_run orig rs (cur - 1) rk); [congruence |].
          rewrite Hhi1. replace (cur - 1 + 1) with cur by lia. exact Hw2. }
        destruct (om_append_coalesce_wf rs _ _ (wf_slices_from_raw _ _ Hw1) Hw2_wf) as [Hw_app Hhi_app].
        split; [exact Hw_app |].
        split.
        -- intro Hnil.
           destruct (explode_emit_run orig rs (cur - 1) rk) as [| s1 t1] eqn:Eem; [congruence |].
           simpl in Hnil. unfold cons_coalesce in Hnil.
           destruct (om_append_coalesce t1 (explode_slice_bits le orig full_m (cur + 1) cur bk fuel'));
             [discriminate |].
           destruct ((sl_hi s1 + 1 =? sl_lo s) && slices_can_coalesce s1 s); discriminate.
        -- rewrite Hhi_app by (left; exact Hne1).
           destruct (explode_slice_bits le orig full_m (cur + 1) cur bk fuel'); [congruence | exact Hhi2].
Qed.

Lemma explode_slice_bits_sound : forall fuel le orig full_m M cur rs rk,
  wf_slice orig -> wf_offsetmap full_m ->
  0 <= sl_lo orig ->
  sl_lo orig <= rs -> rs < cur -> cur <= sl_hi orig + 1 ->
  (sl_hi orig + 1 - cur <= Z.of_nat fuel)%Z ->
  sl_hi orig < om_size full_m ->
  gamma_offsetmap le full_m M ->
  gamma_slice le orig M ->
  run_invariant M rs (cur - 1) rk ->
  gamma_offsetmap le (explode_slice_bits le orig full_m cur rs rk fuel) M.
Proof.
  induction fuel as [| fuel' IH]; intros le orig full_m M cur rs rk Hws Hwf Horig0 Hla Hrc Hcu Hfl Hbd Hgm Hgs Hrun; simpl.
  - assert (cur = sl_hi orig + 1) by lia. subst cur.
    apply emit_run_sound; try assumption; try lia.
    replace (sl_hi orig) with (sl_hi orig + 1 - 1) by lia. exact Hrun.
  - destruct (sl_hi orig <? cur) eqn:Ehi.
    + apply Z.ltb_lt in Ehi. assert (cur = sl_hi orig + 1) by lia. subst cur.
      apply emit_run_sound; try assumption; try lia.
      replace (sl_hi orig) with (sl_hi orig + 1 - 1) by lia. exact Hrun.
    + apply Z.ltb_ge in Ehi.
      pose proof (ov_read_bit_sound le full_m M cur Hwf ltac:(lia) Hgm) as Hbit.
      set (bk := ov_read_bit le full_m cur) in *.
      assert (Hcur_run : run_invariant M cur cur bk).
      { intros p Hp. assert (p = cur) by lia. subst p. destruct bk; exact Hbit. }
      destruct (match rk, bk with
                | BitZero, BitZero => true
                | BitOne, BitOne => true
                | BitZeroOne, BitZeroOne => true
                | _, _ => false
                end) eqn:Em.
      * assert (Hrk_bk : rk = bk) by (destruct rk, bk; try discriminate Em; reflexivity).
        subst bk.
        assert (Hext : run_invariant M rs cur rk).
        { intros p Hp. destruct (Z.le_gt_cases p (cur - 1)); [apply Hrun; lia |].
          assert (p = cur) by lia. subst p. rewrite <- Hrk_bk in Hcur_run. apply (Hcur_run cur ltac:(lia)). }
        apply (IH le orig full_m M (cur + 1) rs rk); try assumption; try lia.
        replace (cur + 1 - 1) with cur by lia. exact Hext.
      * destruct (emit_run_wf orig rs (cur - 1) rk Hws Hla ltac:(lia) ltac:(lia)) as (Hw1 & Hne1 & Hhi1).
        destruct (explode_slice_bits_wf fuel' le orig full_m (cur + 1) cur bk Hws ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (Hw2 & Hne2 & Hhi2).
        assert (Hw2_wf : match explode_emit_run orig rs (cur - 1) rk with
                         | [] => wf_slices_from rs (explode_slice_bits le orig full_m (cur + 1) cur bk fuel')
                         | _ :: _ => wf_slices_from (om_last_hi (explode_emit_run orig rs (cur - 1) rk) + 1)
                                                    (explode_slice_bits le orig full_m (cur + 1) cur bk fuel')
                         end).
        { destruct (explode_emit_run orig rs (cur - 1) rk); [congruence |].
          rewrite Hhi1. replace (cur - 1 + 1) with cur by lia. exact Hw2. }
        rewrite (om_append_coalesce_gamma_iff le rs _ _ M (wf_slices_from_raw _ _ Hw1) Hw2_wf). split.
        -- apply emit_run_sound; try assumption; lia.
        -- apply (IH le orig full_m M (cur + 1) cur bk); try assumption; try lia.
           replace (cur + 1 - 1) with cur by lia. exact Hcur_run.
Qed.

Lemma explode_list_wf : forall le full_m start cur_m,
  raw_wf_from start cur_m ->
  wf_slices_from start (explode_list le full_m cur_m) /\
  (explode_list le full_m cur_m = [] <-> cur_m = []) /\
  (cur_m <> [] -> om_last_hi (explode_list le full_m cur_m) = om_last_hi cur_m).
Proof.
  intros le full_m start cur_m. revert start.
  induction cur_m as [| s tl IH]; intros start Hw; simpl.
  - repeat split; try exact I; try tauto; congruence.
  - destruct Hw as (Hws & Hlo & Hrt).
    unfold explode_slice.
    destruct (explode_slice_bits_wf (Z.to_nat (sl_hi s - sl_lo s + 1)) le s full_m
                (sl_lo s + 1) (sl_lo s) (ov_read_bit le full_m (sl_lo s))
                Hws ltac:(lia) ltac:(lia) ltac:(destruct Hws; lia)
                ltac:(rewrite Z2Nat.id; destruct Hws; lia))
      as (Hw1 & Hne1 & Hhi1).
    destruct (IH (sl_hi s + 1) Hrt) as (Hw2 & Hne2 & Hhi2).
    assert (Hw2_wf : match explode_slice_bits le s full_m (sl_lo s + 1) (sl_lo s)
                             (ov_read_bit le full_m (sl_lo s)) (Z.to_nat (sl_hi s - sl_lo s + 1)) with
                     | [] => wf_slices_from (sl_lo s) (explode_list le full_m tl)
                     | _ :: _ => wf_slices_from (om_last_hi (explode_slice_bits le s full_m (sl_lo s + 1)
                                                               (sl_lo s) (ov_read_bit le full_m (sl_lo s))
                                                               (Z.to_nat (sl_hi s - sl_lo s + 1))) + 1)
                                                (explode_list le full_m tl)
                     end).
    { destruct (explode_slice_bits le s full_m (sl_lo s + 1) (sl_lo s)
                  (ov_read_bit le full_m (sl_lo s)) (Z.to_nat (sl_hi s - sl_lo s + 1))); [congruence |].
      rewrite Hhi1. exact Hw2. }
    destruct (om_append_coalesce_wf (sl_lo s) _ _ (wf_slices_from_raw _ _ Hw1) Hw2_wf) as [Hw_app Hhi_app].
    split; [rewrite <- Hlo; exact Hw_app |].
    split.
    + split; [| discriminate].
      intro Hnil.
      destruct (explode_slice_bits le s full_m (sl_lo s + 1) (sl_lo s)
                  (ov_read_bit le full_m (sl_lo s)) (Z.to_nat (sl_hi s - sl_lo s + 1))) as [| a b]; [congruence |].
      simpl in Hnil. unfold cons_coalesce in Hnil.
      destruct (om_append_coalesce b (explode_list le full_m tl)); [discriminate |].
      destruct ((sl_hi a + 1 =? sl_lo s0) && slices_can_coalesce a s0); discriminate.
    + intros _. rewrite Hhi_app by (left; exact Hne1).
      destruct (explode_list le full_m tl) as [| a b] eqn:Etl.
      * assert (tl = []) by (apply Hne2; reflexivity). subst tl. simpl. exact Hhi1.
      * destruct tl as [| s2 tl']; [exfalso; assert (a :: b = []) by (apply Hne2; reflexivity); discriminate |].
        rewrite Hhi2 by discriminate. reflexivity.
Qed.

Lemma explode_list_sound : forall le full_m M start cur_m,
  wf_offsetmap full_m ->
  0 <= start ->
  raw_wf_from start cur_m ->
  (cur_m <> [] -> om_last_hi cur_m < om_size full_m) ->
  gamma_offsetmap le full_m M ->
  gamma_offsetmap le cur_m M ->
  gamma_offsetmap le (explode_list le full_m cur_m) M.
Proof.
  intros le full_m M start cur_m Hwf Hst0. revert start Hst0.
  induction cur_m as [| s tl IH]; intros start Hst0 Hw Hbd Hgm Hg; simpl; [constructor |].
  destruct Hw as (Hws & Hlo & Hrt).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  assert (Hs_bd : sl_hi s < om_size full_m).
  { pose proof (Hbd ltac:(discriminate)) as Hlast.
    destruct tl as [| s2 tl']; [simpl in Hlast; exact Hlast |].
    pose proof (raw_wf_from_nonneg_hi (sl_hi s + 1) (s2 :: tl') Hrt (ltac:(discriminate))) as Hn.
    destruct Hrt as (_ & Hlo2 & _).
    change (om_last_hi (s :: s2 :: tl')) with (om_last_hi (s2 :: tl')) in Hlast. lia. }
  pose proof (ov_read_bit_sound le full_m M (sl_lo s) Hwf ltac:(destruct Hws; lia) Hgm) as Hbit0.
  set (bk0 := ov_read_bit le full_m (sl_lo s)) in *.
  assert (Hrun0 : run_invariant M (sl_lo s) (sl_lo s) bk0).
  { intros p Hp. assert (p = sl_lo s) by lia. subst p. destruct bk0; exact Hbit0. }
  unfold explode_slice.
  destruct (explode_slice_bits_wf (Z.to_nat (sl_hi s - sl_lo s + 1)) le s full_m
              (sl_lo s + 1) (sl_lo s) bk0
              Hws ltac:(lia) ltac:(lia) ltac:(destruct Hws; lia)
              ltac:(rewrite Z2Nat.id; destruct Hws; lia))
    as (Hw1 & Hne1 & Hhi1).
  destruct (explode_list_wf le full_m (sl_hi s + 1) tl Hrt) as (Hw2 & Hne2 & Hhi2).
  assert (Hw2_wf : match explode_slice_bits le s full_m (sl_lo s + 1) (sl_lo s) bk0
                           (Z.to_nat (sl_hi s - sl_lo s + 1)) with
                   | [] => wf_slices_from (sl_lo s) (explode_list le full_m tl)
                   | _ :: _ => wf_slices_from (om_last_hi (explode_slice_bits le s full_m (sl_lo s + 1)
                                                             (sl_lo s) bk0 (Z.to_nat (sl_hi s - sl_lo s + 1))) + 1)
                                              (explode_list le full_m tl)
                   end).
  { destruct (explode_slice_bits le s full_m (sl_lo s + 1) (sl_lo s) bk0
                (Z.to_nat (sl_hi s - sl_lo s + 1))); [congruence |].
    rewrite Hhi1. exact Hw2. }
  change (ov_read_bit le full_m (sl_lo s)) with bk0.
  rewrite (om_append_coalesce_gamma_iff le (sl_lo s) _ _ M (wf_slices_from_raw _ _ Hw1) Hw2_wf). split.
  - pose proof Hws as (Hs_lohi & _).
    apply explode_slice_bits_sound; try assumption; try lia.
    replace (sl_lo s + 1 - 1) with (sl_lo s) by lia. exact Hrun0.
  - apply (IH (sl_hi s + 1)); try assumption; try (destruct Hws; lia).
    intro Hne. destruct tl; [congruence | apply Hbd; discriminate].
Qed.

Theorem ov_explode_wf : forall le m,
  wf_offsetmap m -> wf_offsetmap (ov_explode le m).
Proof.
  intros le m Hwf. unfold ov_explode.
  destruct (explode_list_wf le m 0 m (wf_slices_from_raw 0 m Hwf)) as [Hw _].
  exact Hw.
Qed.

Theorem ov_explode_size : forall le m,
  wf_offsetmap m -> om_size (ov_explode le m) = om_size m.
Proof.
  intros le m Hwf. unfold ov_explode, om_size.
  destruct (explode_list_wf le m 0 m (wf_slices_from_raw 0 m Hwf)) as (_ & Hne & Hhi).
  destruct m as [| s tl].
  - assert (explode_list le [] [] = []) by (apply Hne; reflexivity). rewrite H. reflexivity.
  - rewrite Hhi by discriminate. reflexivity.
Qed.

Theorem ov_explode_sound : forall le m M,
  wf_offsetmap m ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (ov_explode le m) M.
Proof.
  intros le m M Hwf Hg. unfold ov_explode.
  apply explode_list_sound with 0; try assumption; try lia.
  - apply wf_slices_from_raw; exact Hwf.
  - intro Hne. unfold om_size. lia.
Qed.

(** ========================================================================= *)
(** Section 4: Canonical [map2] and pointwise bitwise operations              *)
(** ========================================================================= *)

Definition ov_is_zero (s : slice) : bool :=
  vou_eqb (sl_val s) vou_zero.

Definition ov_is_all_ones (size : Z) (s : slice) : bool :=
  Z.eqb (sl_rem s) 0 &&
  Z.eqb (sl_modu s) size &&
  vou_eqb (sl_val s) (vou_singleton (Z.pow 2 size - 1)).

Definition ov_same_concr (s1 s2 : slice) : bool :=
  slice_eqb s1 s2 &&
  v_init (vou_flags (sl_val s1)) &&
  negb (v_esc (vou_flags (sl_val s1))) &&
  vou_cardinal_zero_or_one (sl_val s1).

Definition vou_to_itv (v : v_or_uninit) : itv :=
  match vou_val v with
  | VZero => IvalSpec.inject_singleton 0
  | VInt lo hi rem modu => IvalSpec.mk_itv lo hi rem modu
  | VBot => IvalSpec.mk_itv (Some 1) (Some 0) 0 1
  | VTop => IvalSpec.top
  end.

Definition itv_to_vou (t : itv) : v_or_uninit :=
  mk_vou (mk_v_flags true false)
    (mk_v_int (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t)).

Definition vou_bw_binop (op : bw_binop) (v1 v2 : v_or_uninit) : v_or_uninit :=
  if negb (v_init (vou_flags v1)) || v_esc (vou_flags v1) ||
     negb (v_init (vou_flags v2)) || v_esc (vou_flags v2)
  then vou_top
  else
    match vou_val v1, vou_val v2 with
    | VBot, _ | _, VBot => vou_bottom
    | VTop, _ | _, VTop => mk_vou (mk_v_flags true false) VTop
    | _, _ =>
        let t1 := vou_to_itv v1 in
        let t2 := vou_to_itv v2 in
        let tres :=
          match op with
          | BwBAnd => IvalBitwise.bitwise_and t1 t2
          | BwBOr  => IvalBitwise.bitwise_or t1 t2
          | BwBXor => IvalBitwise.bitwise_xor t1 t2
          | _ => IvalSpec.top
          end
        in
        itv_to_vou tres
    end.

Definition ov_lift_slice (op : bw_binop) (le : bool) (s1 s2 : slice) : slice :=
  let lo := sl_lo s1 in
  let hi := sl_hi s1 in
  let len := hi - lo + 1 in
  let v1 := om_find_single le false 0 len [slice_shift (- lo) s1] in
  let v2 := om_find_single le false 0 len [slice_shift (- lo) s2] in
  mk_norm_slice lo hi 0 len (vou_bw_binop op v1 v2).

Definition ov_aux_or (le : bool) (s1 s2 : slice) : slice :=
  let len := sl_hi s1 - sl_lo s1 + 1 in
  if ov_is_zero s1 || ov_is_all_ones len s2 || ov_same_concr s1 s2 then s2
  else if ov_is_zero s2 || ov_is_all_ones len s1 then s1
  else ov_lift_slice BwBOr le s1 s2.

Definition ov_aux_and (le : bool) (s1 s2 : slice) : slice :=
  let len := sl_hi s1 - sl_lo s1 + 1 in
  if ov_is_zero s1 || ov_is_all_ones len s2 || ov_same_concr s1 s2 then s1
  else if ov_is_zero s2 || ov_is_all_ones len s1 then s2
  else ov_lift_slice BwBAnd le s1 s2.

Definition ov_aux_xor (le : bool) (s1 s2 : slice) : slice :=
  if ov_is_zero s1 then s2
  else if ov_is_zero s2 then s1
  else if ov_same_concr s1 s2 then mk_slice (sl_lo s1) (sl_hi s1) 0 1 vou_zero
  else ov_lift_slice BwBXor le s1 s2.

Definition ov_map2 (f : slice -> slice -> slice) (m1 m2 : offsetmap) : option offsetmap :=
  if om_size m1 =? om_size m2 then Some (sweep2_map f m1 m2) else None.

Definition ov_bitwise_or (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_map2 (ov_aux_or le) (ov_explode le m1) (ov_explode le m2).

Definition ov_bitwise_and (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_map2 (ov_aux_and le) (ov_explode le m1) (ov_explode le m2).

Definition ov_bitwise_xor (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_map2 (ov_aux_xor le) (ov_explode le m1) (ov_explode le m2).

Lemma vou_to_itv_wf : forall v,
  wf_vou v ->
  vou_val v <> VBot ->
  IvalSpec.wf (vou_to_itv v).
Proof.
  intros [f [| | lo hi r m |]] Hwv Hnb; unfold vou_to_itv; simpl in *; try congruence.
  - apply IvalSpec.inject_singleton_wf.
  - apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwv.
  - apply IvalSpec.top_wf.
Qed.

Lemma itv_to_vou_wf : forall t, IvalSpec.wf t -> wf_vou (itv_to_vou t).
Proof.
  intros t Hwt. unfold itv_to_vou, wf_vou; simpl.
  apply mk_v_int_wf, CvalOffsetmapBridge.itv_wf_to_ival_in. exact Hwt.
Qed.

Lemma vou_bw_binop_wf : forall op v1 v2,
  wf_vou v1 -> wf_vou v2 -> wf_vou (vou_bw_binop op v1 v2).
Proof.
  intros op [f1 s1] [f2 s2] H1 H2. unfold vou_bw_binop; simpl.
  destruct (negb (v_init f1) || v_esc f1 || negb (v_init f2) || v_esc f2); [exact I |].
  destruct s1, s2; try exact I;
    apply itv_to_vou_wf;
    destruct op; try apply IvalSpec.top_wf;
    try (apply IvalBitwise.bitwise_and_wf; apply vou_to_itv_wf; simpl; try assumption; discriminate);
    try (apply IvalBitwise.bitwise_or_wf; apply vou_to_itv_wf; simpl; try assumption; discriminate);
    try (apply IvalBitwise.bitwise_xor_wf; apply vou_to_itv_wf; simpl; try assumption; discriminate).
Qed.

Lemma gamma_v_to_itv : forall le w f s cw,
  wf_vou (mk_vou f s) ->
  s <> VBot -> s <> VTop ->
  v_init f = true -> v_esc f = false ->
  0 < w ->
  gamma_v le w (mk_vou f s) cw ->
  exists n, IvalSpec.gamma (vou_to_itv (mk_vou f s)) n /\
    forall k, 0 <= k < w -> cw k = CB_bit (Z.testbit n (bit_pos le w k)).
Proof.
  intros le w f [| | lo hi r m |] cw Hwf Hnb Hnt Hi He Hw Hg;
    try contradiction; simpl in Hg.
  - exists 0. split; [apply IvalSpec.inject_singleton_sound; reflexivity |].
    intros k Hk. specialize (Hg k Hk). destruct (cw k); simpl in Hg; try congruence; subst; rewrite Z.bits_0; reflexivity.
  - destruct Hg as [n [Hn Hb]]. exists n. split.
    + apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hn.
    + intros k Hk. specialize (Hb k Hk). destruct (cw k); simpl in Hb; try congruence; subst; reflexivity.
Qed.

Lemma vou_bw_binop_sound : forall op le w v1 v2 cw1 cw2,
  0 < w -> wf_vou v1 -> wf_vou v2 ->
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  gamma_v le w v1 cw1 ->
  gamma_v le w v2 cw2 ->
  gamma_v le w (vou_bw_binop op v1 v2)
    (match op with
     | BwBAnd => cword_band cw1 cw2
     | BwBOr  => cword_bor cw1 cw2
     | _      => cword_bxor cw1 cw2
     end).
Proof.
  intros op le w [f1 s1] [f2 s2] cw1 cw2 Hw H1 H2 Hop Hg1 Hg2.
  unfold vou_bw_binop; simpl.
  destruct (negb (v_init f1) || v_esc f1 || negb (v_init f2) || v_esc f2) eqn:Efl;
    [apply gamma_v_bw_default |].
  rewrite !orb_false_iff, !negb_false_iff in Efl.
  destruct Efl as (((Hi1 & He1) & Hi2) & He2).
  assert (Hcw1_init : forall k, 0 <= k < w -> exists b1, cw1 k = CB_bit b1).
  { intros k Hk. destruct s1; simpl in Hg1;
      [specialize (Hg1 k Hk); destruct (cw1 k); simpl in Hg1; congruence || contradiction
      |specialize (Hg1 k Hk); destruct (cw1 k); simpl in Hg1; try congruence; eexists; reflexivity
      |destruct Hg1 as [n [Hn Hb]]; specialize (Hb k Hk); destruct (cw1 k); simpl in Hb; try congruence; eexists; reflexivity
      |specialize (Hg1 k Hk); destruct (cw1 k); simpl in Hg1; try congruence; eexists; reflexivity]. }
  assert (Hcw2_init : forall k, 0 <= k < w -> exists b2, cw2 k = CB_bit b2).
  { intros k Hk. destruct s2; simpl in Hg2;
      [specialize (Hg2 k Hk); destruct (cw2 k); simpl in Hg2; congruence || contradiction
      |specialize (Hg2 k Hk); destruct (cw2 k); simpl in Hg2; try congruence; eexists; reflexivity
      |destruct Hg2 as [n [Hn Hb]]; specialize (Hb k Hk); destruct (cw2 k); simpl in Hb; try congruence; eexists; reflexivity
      |specialize (Hg2 k Hk); destruct (cw2 k); simpl in Hg2; try congruence; eexists; reflexivity]. }
  assert (Htop_res : gamma_v le w (mk_vou (mk_v_flags true false) VTop)
                       (match op with BwBAnd => cword_band cw1 cw2 | BwBOr => cword_bor cw1 cw2 | _ => cword_bxor cw1 cw2 end)).
  { intros k Hk. destruct (Hcw1_init k Hk) as [b1 Hb1], (Hcw2_init k Hk) as [b2 Hb2].
    destruct op; unfold cword_band, cword_bor, cword_bxor, gamma_bit; rewrite Hb1, Hb2; destruct b1, b2; exact I. }
  assert (Hs1 : s1 <> VBot)
    by (destruct s1; [exfalso; specialize (Hg1 0 ltac:(lia)); destruct (cw1 0); simpl in Hg1; congruence || contradiction | discriminate | discriminate | discriminate]).
  assert (Hs2 : s2 <> VBot)
    by (destruct s2; [exfalso; specialize (Hg2 0 ltac:(lia)); destruct (cw2 0); simpl in Hg2; congruence || contradiction | discriminate | discriminate | discriminate]).
  destruct s1, s2; try congruence; try exact Htop_res.
  all: (
    pose proof (vou_to_itv_wf _ H1 ltac:(simpl; discriminate)) as Ht1;
    pose proof (vou_to_itv_wf _ H2 ltac:(simpl; discriminate)) as Ht2;
    destruct (gamma_v_to_itv le w f1 _ cw1 H1 ltac:(discriminate) ltac:(discriminate) Hi1 He1 Hw Hg1) as [n1 [Hgn1 Hbn1]];
    destruct (gamma_v_to_itv le w f2 _ cw2 H2 ltac:(discriminate) ltac:(discriminate) Hi2 He2 Hw Hg2) as [n2 [Hgn2 Hbn2]];
    destruct Hop as [-> | [-> | ->]];
    [ apply mk_v_int_gamma_v;
      [apply CvalOffsetmapBridge.itv_wf_to_ival_in, IvalBitwise.bitwise_and_wf; assumption
      | exists (Z.land n1 n2); split;
        [apply CvalOffsetmapBridge.itv_gamma_to_ival_in, IvalBitwise.bitwise_and_sound; assumption
        | intros k Hk; unfold cword_band; rewrite (Hbn1 k Hk), (Hbn2 k Hk);
          destruct (Z.testbit n1 (bit_pos le w k)) eqn:E1, (Z.testbit n2 (bit_pos le w k)) eqn:E2;
          simpl; rewrite Z.land_spec, E1, E2; reflexivity]]
    | apply mk_v_int_gamma_v;
      [apply CvalOffsetmapBridge.itv_wf_to_ival_in, IvalBitwise.bitwise_or_wf; assumption
      | exists (Z.lor n1 n2); split;
        [apply CvalOffsetmapBridge.itv_gamma_to_ival_in, IvalBitwise.bitwise_or_sound; assumption
        | intros k Hk; unfold cword_bor; rewrite (Hbn1 k Hk), (Hbn2 k Hk);
          destruct (Z.testbit n1 (bit_pos le w k)) eqn:E1, (Z.testbit n2 (bit_pos le w k)) eqn:E2;
          simpl; rewrite Z.lor_spec, E1, E2; reflexivity]]
    | apply mk_v_int_gamma_v;
      [apply CvalOffsetmapBridge.itv_wf_to_ival_in, IvalBitwise.bitwise_xor_wf; assumption
      | exists (Z.lxor n1 n2); split;
        [apply CvalOffsetmapBridge.itv_gamma_to_ival_in, IvalBitwise.bitwise_xor_sound; assumption
        | intros k Hk; unfold cword_bxor; rewrite (Hbn1 k Hk), (Hbn2 k Hk);
          destruct (Z.testbit n1 (bit_pos le w k)) eqn:E1, (Z.testbit n2 (bit_pos le w k)) eqn:E2;
          simpl; rewrite Z.lxor_spec, E1, E2; reflexivity]] ]
  ).
Qed.

Lemma ov_is_zero_sound : forall le s M,
  wf_slice s -> ov_is_zero s = true -> gamma_slice le s M ->
  forall p, sl_lo s <= p <= sl_hi s -> M p = CB_bit false.
Proof.
  intros le s M Hws Hz Hg p Hp.
  unfold ov_is_zero in Hz. apply vou_eqb_iff in Hz.
  pose proof (gamma_slice_implies_bit le s M p Hws Hg Hp) as Hb.
  rewrite Hz in Hb. destruct (M p); simpl in Hb; [subst; reflexivity | congruence | congruence].
Qed.

Lemma ov_is_all_ones_sound : forall le s M,
  wf_slice s -> ov_is_all_ones (sl_hi s - sl_lo s + 1) s = true -> gamma_slice le s M ->
  forall p, sl_lo s <= p <= sl_hi s -> M p = CB_bit true.
Proof.
  intros le s M Hws Hao Hg p Hp.
  unfold ov_is_all_ones in Hao.
  rewrite !andb_true_iff, !Z.eqb_eq, vou_eqb_iff in Hao.
  destruct Hao as [[Hr Hm] Hv].
  set (len := sl_hi s - sl_lo s + 1) in *.
  assert (Hlen : 1 <= len) by (destruct Hws; unfold len; lia).
  assert (Hpow2 : 2 <= Z.pow 2 len)
    by (replace 2 with (Z.pow 2 1) at 1 by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (Hmod : sl_lo s mod sl_modu s = abs_rem s) by (unfold abs_rem; rewrite Hr, Z.add_0_r; reflexivity).
  destruct (Hg (sl_lo s) Hmod (ltac:(destruct Hws; lia)) (ltac:(destruct Hws; rewrite Hm; unfold len; lia)))
    as [cw [Hcw Hmeq]].
  rewrite Hv in Hcw. unfold vou_singleton, mk_v_int in Hcw.
  destruct ((Z.pow 2 len - 1 =? 0) && (Z.pow 2 len - 1 =? 0)) eqn:Ez;
    [rewrite andb_true_iff, !Z.eqb_eq in Ez; lia |].
  simpl in Hcw.
  destruct Hcw as [n [Hn Hbits]].
  assert (Hn_eq : n = Z.pow 2 len - 1) by (simpl in Hn; lia).
  subst n.
  rewrite Hmeq by (rewrite Hm; unfold len; lia).
  rewrite Hm in Hbits.
  specialize (Hbits (p - sl_lo s) (ltac:(unfold len; lia))).
  destruct (cw (p - sl_lo s)) as [b | |]; simpl in Hbits; try congruence.
  rewrite Hbits, testbit_pow2_minus1; [reflexivity | apply bit_pos_range; unfold len; lia].
Qed.

Lemma ov_same_concr_sound : forall le s1 s2 M1 M2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  ov_same_concr s1 s2 = true ->
  gamma_slice le s1 M1 -> gamma_slice le s2 M2 ->
  forall p, sl_lo s1 <= p <= sl_hi s1 -> exists b, M1 p = CB_bit b /\ M2 p = CB_bit b.
Proof.
  intros le s1 s2 M1 M2 Hw1 Hw2 Hlo Hhi Hsc Hg1 Hg2 p Hp.
  unfold ov_same_concr in Hsc.
  rewrite !andb_true_iff, slice_eqb_iff, negb_true_iff in Hsc.
  destruct Hsc as (((Heq & Hi) & He) & Hcard).
  subst s2.
  assert (Hm1 : wf_offsetmap [slice_shift (- sl_lo s1) s1]).
  { unfold wf_offsetmap, wf_slices_from. split; [apply slice_shift_wf; exact Hw1 |].
    split; [unfold slice_shift; simpl; lia | split; exact I]. }
  assert (Hsz1 : om_size [slice_shift (- sl_lo s1) s1] = sl_hi s1 - sl_lo s1 + 1)
    by (unfold om_size; simpl; lia).
  assert (Hc1 : om_cardinal_zero_or_one [slice_shift (- sl_lo s1) s1] = true)
    by (simpl; rewrite andb_true_r; exact Hcard).
  assert (Hg1' : gamma_offsetmap le [slice_shift (- sl_lo s1) s1] (fun q => M1 (q + sl_lo s1))).
  { constructor; [| constructor]. apply gamma_slice_shift_iff; [exact Hw1 |].
    eapply gamma_slice_ext; [| exact Hg1]; intros q _; f_equal; lia. }
  assert (Hg2' : gamma_offsetmap le [slice_shift (- sl_lo s1) s1] (fun q => M2 (q + sl_lo s1))).
  { constructor; [| constructor]. apply gamma_slice_shift_iff; [exact Hw1 |].
    eapply gamma_slice_ext; [| exact Hg2]; intros q _; f_equal; lia. }
  pose proof (om_cardinal_zero_or_one_spec le _ _ _ Hm1 Hc1 Hg1' Hg2' (p - sl_lo s1) ltac:(rewrite Hsz1; lia)) as Heqm.
  simpl in Heqm. replace (p - sl_lo s1 + sl_lo s1) with p in Heqm by lia.
  pose proof (gamma_slice_implies_bit le s1 M1 p Hw1 Hg1 Hp) as Hb.
  destruct (M1 p) as [b | |]; simpl in Hb.
  - exists b. split; congruence.
  - destruct (sl_val s1) as [f vs]; simpl in *; congruence.
  - destruct (sl_val s1) as [f vs]; simpl in *; congruence.
Qed.

Lemma ov_lift_slice_wf : forall op le s1 s2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  wf_slice (ov_lift_slice op le s1 s2) /\
  sl_lo (ov_lift_slice op le s1 s2) = sl_lo s1 /\
  sl_hi (ov_lift_slice op le s1 s2) = sl_hi s1.
Proof.
  intros op le s1 s2 Hw1 Hw2 Hlo Hhi.
  unfold ov_lift_slice.
  assert (Hm1 : wf_offsetmap [slice_shift (- sl_lo s1) s1])
    by (split; [apply slice_shift_wf; exact Hw1 | split; [unfold slice_shift; simpl; lia | split; exact I]]).
  assert (Hm2 : wf_offsetmap [slice_shift (- sl_lo s1) s2])
    by (rewrite Hlo; split; [apply slice_shift_wf; exact Hw2 | split; [unfold slice_shift; simpl; lia | split; exact I]]).
  split; [| split; [apply mk_norm_slice_lo | apply mk_norm_slice_hi]].
  apply mk_norm_slice_wf; [destruct Hw1; lia |].
  apply vou_bw_binop_wf; apply om_find_single_wf; assumption.
Qed.

Lemma ov_lift_slice_sound : forall op le s1 s2 M1 M2,
  wf_slice s1 -> wf_slice s2 ->
  sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  gamma_slice le s1 M1 -> gamma_slice le s2 M2 ->
  gamma_slice le (ov_lift_slice op le s1 s2)
    (match op with
     | BwBAnd => cword_band M1 M2
     | BwBOr  => cword_bor M1 M2
     | _      => cword_bxor M1 M2
     end).
Proof.
  intros op le s1 s2 M1 M2 Hw1 Hw2 Hlo Hhi Hop Hg1 Hg2.
  unfold ov_lift_slice.
  set (len := sl_hi s1 - sl_lo s1 + 1).
  assert (Hlen : 0 < len) by (unfold len; destruct Hw1; lia).
  assert (Hm1 : wf_offsetmap [slice_shift (- sl_lo s1) s1])
    by (split; [apply slice_shift_wf; exact Hw1 | split; [unfold slice_shift; simpl; lia | split; exact I]]).
  assert (Hm2 : wf_offsetmap [slice_shift (- sl_lo s1) s2])
    by (rewrite Hlo; split; [apply slice_shift_wf; exact Hw2 | split; [unfold slice_shift; simpl; lia | split; exact I]]).
  assert (Hsz1 : om_size [slice_shift (- sl_lo s1) s1] = len) by (unfold om_size, len; simpl; lia).
  assert (Hsz2 : om_size [slice_shift (- sl_lo s1) s2] = len) by (unfold om_size, len; simpl; lia).
  set (v1 := om_find_single le false 0 len [slice_shift (- sl_lo s1) s1]).
  set (v2 := om_find_single le false 0 len [slice_shift (- sl_lo s1) s2]).
  assert (Hwv1 : wf_vou v1) by (apply om_find_single_wf; exact Hm1).
  assert (Hwv2 : wf_vou v2) by (apply om_find_single_wf; exact Hm2).
  assert (Hv1 : gamma_v le len v1 (mem_read_slice M1 (sl_lo s1))).
  { eapply gamma_v_eq_on.
    2: { apply (om_find_single_sound le false 0 len _ (fun q => M1 (q + sl_lo s1)) Hm1 Hlen ltac:(lia) ltac:(lia)).
         constructor; [| constructor]. apply gamma_slice_shift_iff; [exact Hw1 |].
         eapply gamma_slice_ext; [| exact Hg1]; intros q _; f_equal; lia. }
    intros k _; unfold mem_read_slice; f_equal; lia. }
  assert (Hv2 : gamma_v le len v2 (mem_read_slice M2 (sl_lo s1))).
  { eapply gamma_v_eq_on.
    2: { apply (om_find_single_sound le false 0 len _ (fun q => M2 (q + sl_lo s1)) Hm2 Hlen ltac:(lia) ltac:(rewrite Hsz2; lia)).
         constructor; [| constructor]. apply gamma_slice_shift_iff; [exact Hw2 |].
         eapply gamma_slice_ext; [| exact Hg2]; intros q _; f_equal; lia. }
    intros k _; unfold mem_read_slice; f_equal; lia. }
  pose proof (vou_bw_binop_sound op le len v1 v2 _ _ Hlen Hwv1 Hwv2 Hop Hv1 Hv2) as Hvres.
  assert (Hcw_eq : forall k,
    (match op with BwBAnd => cword_band (mem_read_slice M1 (sl_lo s1)) (mem_read_slice M2 (sl_lo s1))
                  | BwBOr  => cword_bor  (mem_read_slice M1 (sl_lo s1)) (mem_read_slice M2 (sl_lo s1))
                  | _      => cword_bxor (mem_read_slice M1 (sl_lo s1)) (mem_read_slice M2 (sl_lo s1))
     end) k =
    (match op with BwBAnd => cword_band M1 M2 | BwBOr => cword_bor M1 M2 | _ => cword_bxor M1 M2 end) (sl_lo s1 + k)).
  { intro k. destruct op; reflexivity. }
  assert (Hwrap : gamma_offsetmap le [mk_norm_slice 0 (len - 1) 0 len (vou_bw_binop op v1 v2)]
                    (fun q => (match op with BwBAnd => cword_band M1 M2 | BwBOr => cword_bor M1 M2 | _ => cword_bxor M1 M2 end) (q + sl_lo s1))).
  { assert (Hom_eq : om_create len (vou_bw_binop op v1 v2) len = [mk_norm_slice 0 (len - 1) 0 len (vou_bw_binop op v1 v2)]).
    { unfold om_create. replace (len <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hlen).
      reflexivity. }
    rewrite <- Hom_eq.
    apply om_create_single_word_sound; [apply vou_bw_binop_wf; assumption | exact Hlen |].
    eapply gamma_v_eq_on; [| exact Hvres].
    intros k Hk. unfold mem_read_slice. rewrite Z.add_0_l, Hcw_eq. f_equal; lia. }
  inversion Hwrap as [| ? ? Hgs _]; subst.
  replace (mk_norm_slice (sl_lo s1) (sl_hi s1) 0 len (vou_bw_binop op v1 v2))
    with (slice_shift (sl_lo s1) (mk_norm_slice 0 (len - 1) 0 len (vou_bw_binop op v1 v2))).
  - apply gamma_slice_shift_iff; [apply mk_norm_slice_wf; [lia | apply vou_bw_binop_wf; assumption] |].
    exact Hgs.
  - unfold mk_norm_slice, slice_shift.
    destruct (vou_is_isotropic (vou_bw_binop op v1 v2)); simpl;
      [f_equal; unfold len; lia |].
    destruct (len <=? 0); simpl; f_equal; unfold len; lia.
Qed.

Theorem ov_bitwise_wf : forall op le m1 m2 m',
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  ov_map2 (match op with BwBAnd => ov_aux_and le | BwBOr => ov_aux_or le | _ => ov_aux_xor le end) m1 m2 = Some m' ->
  wf_offsetmap m' /\ om_size m' = om_size m1.
Proof.
  intros op le m1 m2 m' Hop Hw1 Hw2 Heq.
  unfold ov_map2 in Heq.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| discriminate].
  apply Z.eqb_eq in Esz. inversion Heq; subst m'. clear Heq.
  assert (Hf : forall s1 s2, wf_slice s1 -> wf_slice s2 -> sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
               let f := match op with BwBAnd => ov_aux_and le | BwBOr => ov_aux_or le | _ => ov_aux_xor le end in
               wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1).
  { intros s1 s2 Hs1 Hs2 Hlo Hhi.
    destruct Hop as [-> | [-> | ->]].
    - unfold ov_aux_and.
      destruct (ov_is_zero s1 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2 || ov_same_concr s1 s2);
        [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1);
        [split; [assumption | split; congruence] |].
      apply ov_lift_slice_wf; assumption.
    - unfold ov_aux_or.
      destruct (ov_is_zero s1 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2 || ov_same_concr s1 s2);
        [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1);
        [split; [assumption | split; congruence] |].
      apply ov_lift_slice_wf; assumption.
    - unfold ov_aux_xor.
      destruct (ov_is_zero s1); [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2); [split; [assumption | split; congruence] |].
      destruct (ov_same_concr s1 s2).
      + split; [unfold wf_slice; simpl; repeat split; try (destruct Hs1; lia); try exact I; intros _; split; reflexivity | split; reflexivity].
      + apply ov_lift_slice_wf; assumption. }
  assert (Hne : m1 = [] <-> m2 = [])
    by (rewrite (wf_offsetmap_empty_iff_size_0 m1 Hw1), (wf_offsetmap_empty_iff_size_0 m2 Hw2), Esz; reflexivity).
  destruct (sweep2_map_wf_gen _ (length m1 + length m2) 0 m1 m2 Hf ltac:(lia)
              (wf_slices_from_raw 0 m1 Hw1) (wf_slices_from_raw 0 m2 Hw2) Hne
              (ltac:(unfold om_size in Esz; lia)))
    as (Hrw & Hempty & Hlast).
  split; [exact Hrw | unfold om_size; rewrite Hlast; reflexivity].
Qed.

Lemma sweep2_map_sound2 : forall (f : slice -> slice -> slice) le M1 M2 Mres n start m1 m2,
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1) ->
  (forall s1 s2, wf_slice s1 -> wf_slice s2 ->
     sl_lo s1 = sl_lo s2 -> sl_hi s1 = sl_hi s2 ->
     gamma_slice le s1 M1 -> gamma_slice le s2 M2 -> gamma_slice le (f s1 s2) Mres) ->
  (length m1 + length m2 <= n)%nat ->
  raw_wf_from start m1 -> raw_wf_from start m2 ->
  om_last_hi m1 = om_last_hi m2 ->
  (m1 = [] <-> m2 = []) ->
  gamma_offsetmap le m1 M1 ->
  gamma_offsetmap le m2 M2 ->
  gamma_offsetmap le (sweep2_map f m1 m2) Mres.
Proof.
  intros f le M1 M2 Mres n.
  induction n as [| n IH]; intros start m1 m2 Hfw Hfs Hlen Hw1 Hw2 Hlast Hne Hg1 Hg2.
  - destruct m1 as [| s1 tl1]; [destruct m2 as [| s2 tl2]; [simpl; constructor | exfalso; assert (s2 :: tl2 = []) by (apply Hne; reflexivity); discriminate] | simpl in Hlen; lia].
  - destruct m1 as [| s1 tl1]; destruct m2 as [| s2 tl2];
      [simpl; constructor
      |exfalso; assert (s2 :: tl2 = []) by (apply Hne; reflexivity); discriminate
      |exfalso; assert (s1 :: tl1 = []) by (apply Hne; reflexivity); discriminate
      |].
    destruct Hw1 as (Hws1 & Hlo1 & Hrt1).
    destruct Hw2 as (Hws2 & Hlo2 & Hrt2).
    pose proof Hws1 as (Hlh1 & _).
    pose proof Hws2 as (Hlh2 & _).
    inversion Hg1 as [| ? ? Hgs1 Hgtl1]; subst.
    inversion Hg2 as [| ? ? Hgs2 Hgtl2]; subst.
    rewrite sweep2_map_cons.
    destruct (sl_hi s1 <? sl_hi s2) eqn:Hlt12.
    + apply Z.ltb_lt in Hlt12.
      set (s2h := slice_restrict s2 (sl_lo s2) (sl_hi s1)).
      set (s2t := slice_restrict s2 (sl_hi s1 + 1) (sl_hi s2)).
      assert (Hws2h : wf_slice s2h) by (apply slice_restrict_wf; [exact Hws2 | destruct Hws1; lia]).
      assert (Hws2t : wf_slice s2t) by (apply slice_restrict_wf; [exact Hws2 | lia]).
      assert (Hgs2h : gamma_slice le s2h M2) by (apply gamma_slice_restrict; try assumption; destruct Hws1; lia).
      assert (Hgs2t : gamma_slice le s2t M2) by (apply gamma_slice_restrict; try assumption; lia).
      assert (Hlast_rec : om_last_hi tl1 = om_last_hi (s2t :: tl2)).
      { destruct tl1 as [| a b].
        - simpl in Hlast.
          destruct tl2 as [| c d]; [simpl in Hlast; lia |].
          pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (c :: d) Hrt2 ltac:(discriminate)) as Hn.
          change (sl_hi s1 = om_last_hi (c :: d)) in Hlast. destruct Hws2; lia.
        - destruct tl2 as [| c d]; [simpl in *; unfold s2t; rewrite slice_restrict_hi; exact Hlast | exact Hlast]. }
      assert (Hwf_rec : raw_wf_from (sl_hi s1 + 1) (s2t :: tl2))
        by (split; [exact Hws2t | split; [apply slice_restrict_lo | unfold s2t; rewrite slice_restrict_hi; exact Hrt2]]).
      assert (Hne_rec : tl1 = [] <-> s2t :: tl2 = []).
      { split; [intro Hnil; subst tl1; simpl in Hlast;
                destruct tl2 as [| c d]; [lia |
                  pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (c :: d) Hrt2 ltac:(discriminate)); lia]
               | discriminate]. }
      destruct (sweep2_map_wf_gen f n (sl_hi s1 + 1) tl1 (s2t :: tl2) Hfw ltac:(simpl in *; lia) Hrt1 Hwf_rec Hne_rec Hlast_rec)
        as (Hwrec & _).
      assert (Hwf_f : wf_slice (f s1 s2h) /\ sl_lo (f s1 s2h) = sl_lo s1 /\ sl_hi (f s1 s2h) = sl_hi s1)
        by (apply Hfw; [exact Hws1 | exact Hws2h | unfold s2h; rewrite slice_restrict_lo; lia | unfold s2h; symmetry; apply slice_restrict_hi]).
      apply cons_coalesce_gamma_iff; [exact (proj1 Hwf_f) | rewrite (proj2 (proj2 Hwf_f)); exact Hwrec |].
      split.
      * apply Hfs; [exact Hws1 | exact Hws2h | unfold s2h; rewrite slice_restrict_lo; lia | unfold s2h; symmetry; apply slice_restrict_hi | exact Hgs1 | exact Hgs2h].
      * apply (IH (sl_hi s1 + 1) tl1 (s2t :: tl2)); try assumption; try (simpl in *; lia).
        constructor; assumption.
    + destruct (sl_hi s2 <? sl_hi s1) eqn:Hlt21.
      * apply Z.ltb_lt in Hlt21.
        set (s1h := slice_restrict s1 (sl_lo s1) (sl_hi s2)).
        set (s1t := slice_restrict s1 (sl_hi s2 + 1) (sl_hi s1)).
        assert (Hws1h : wf_slice s1h) by (apply slice_restrict_wf; [exact Hws1 | destruct Hws2; lia]).
        assert (Hws1t : wf_slice s1t) by (apply slice_restrict_wf; [exact Hws1 | lia]).
        assert (Hgs1h : gamma_slice le s1h M1) by (apply gamma_slice_restrict; try assumption; destruct Hws2; lia).
        assert (Hgs1t : gamma_slice le s1t M1) by (apply gamma_slice_restrict; try assumption; lia).
        assert (Hlast_rec : om_last_hi (s1t :: tl1) = om_last_hi tl2).
        { destruct tl2 as [| c d].
          - simpl in Hlast.
            destruct tl1 as [| a b]; [simpl in Hlast; lia |].
            pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (a :: b) Hrt1 ltac:(discriminate)) as Hn.
            change (om_last_hi (a :: b) = sl_hi s2) in Hlast. destruct Hws1; lia.
          - destruct tl1 as [| a b]; [simpl in *; unfold s1t; rewrite slice_restrict_hi; exact Hlast | exact Hlast]. }
        assert (Hwf_rec : raw_wf_from (sl_hi s2 + 1) (s1t :: tl1))
          by (split; [exact Hws1t | split; [apply slice_restrict_lo | unfold s1t; rewrite slice_restrict_hi; exact Hrt1]]).
        assert (Hne_rec : s1t :: tl1 = [] <-> tl2 = []).
        { split; [discriminate | intro Hnil; subst tl2; simpl in Hlast;
                  destruct tl1 as [| a b]; [lia |
                    pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (a :: b) Hrt1 ltac:(discriminate)); lia]]. }
        destruct (sweep2_map_wf_gen f n (sl_hi s2 + 1) (s1t :: tl1) tl2 Hfw ltac:(simpl in *; lia) Hwf_rec Hrt2 Hne_rec Hlast_rec)
          as (Hwrec & _).
        assert (Hwf_f : wf_slice (f s1h s2) /\ sl_lo (f s1h s2) = sl_lo s1h /\ sl_hi (f s1h s2) = sl_hi s1h)
          by (apply Hfw; [exact Hws1h | exact Hws2 | unfold s1h; rewrite slice_restrict_lo; lia | unfold s1h; apply slice_restrict_hi]).
        apply cons_coalesce_gamma_iff;
          [exact (proj1 Hwf_f) | rewrite (proj2 (proj2 Hwf_f)); unfold s1h; rewrite slice_restrict_hi; exact Hwrec |].
        split.
        -- apply Hfs; [exact Hws1h | exact Hws2 | unfold s1h; rewrite slice_restrict_lo; lia | unfold s1h; apply slice_restrict_hi | exact Hgs1h | exact Hgs2].
        -- apply (IH (sl_hi s2 + 1) (s1t :: tl1) tl2); try assumption; try (simpl in *; lia).
           constructor; assumption.
      * assert (Heq_hi : sl_hi s1 = sl_hi s2) by lia.
        assert (Hlast_rec : om_last_hi tl1 = om_last_hi tl2).
        { destruct tl1 as [| a b], tl2 as [| c d]; try reflexivity.
          - pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (c :: d) Hrt2 ltac:(discriminate)) as Hn.
            change (sl_hi s1 = om_last_hi (c :: d)) in Hlast. lia.
          - pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (a :: b) Hrt1 ltac:(discriminate)) as Hn.
            change (om_last_hi (a :: b) = sl_hi s2) in Hlast. lia.
          - exact Hlast. }
        assert (Hne_rec : tl1 = [] <-> tl2 = []).
        { split; intro Hnil; subst; [destruct tl2; [reflexivity |] | destruct tl1; [reflexivity |]].
          - pose proof (raw_wf_from_nonneg_hi (sl_hi s2 + 1) (s :: tl2) Hrt2 ltac:(discriminate)).
            change (sl_hi s1 = om_last_hi (s :: tl2)) in Hlast. lia.
          - pose proof (raw_wf_from_nonneg_hi (sl_hi s1 + 1) (s :: tl1) Hrt1 ltac:(discriminate)).
            change (om_last_hi (s :: tl1) = sl_hi s2) in Hlast. lia. }
        destruct (sweep2_map_wf_gen f n (sl_hi s1 + 1) tl1 tl2 Hfw ltac:(simpl in *; lia) Hrt1 (ltac:(rewrite Heq_hi; exact Hrt2)) Hne_rec Hlast_rec)
          as (Hwrec & _).
        assert (Hwf_f : wf_slice (f s1 s2) /\ sl_lo (f s1 s2) = sl_lo s1 /\ sl_hi (f s1 s2) = sl_hi s1)
          by (apply Hfw; [exact Hws1 | exact Hws2 | lia | exact Heq_hi]).
        apply cons_coalesce_gamma_iff; [exact (proj1 Hwf_f) | rewrite (proj2 (proj2 Hwf_f)); exact Hwrec |].
        split.
        -- apply Hfs; [exact Hws1 | exact Hws2 | lia | exact Heq_hi | exact Hgs1 | exact Hgs2].
        -- apply (IH (sl_hi s1 + 1) tl1 tl2); try assumption; try (simpl in *; lia).
           rewrite Heq_hi; exact Hrt2.
Qed.

Theorem ov_bitwise_sound : forall op le m1 m2 m' M1 M2,
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  wf_offsetmap m1 -> wf_offsetmap m2 ->
  ov_map2 (match op with BwBAnd => ov_aux_and le | BwBOr => ov_aux_or le | _ => ov_aux_xor le end) m1 m2 = Some m' ->
  gamma_offsetmap le m1 M1 ->
  gamma_offsetmap le m2 M2 ->
  gamma_offsetmap le m'
    (match op with
     | BwBAnd => cword_band M1 M2
     | BwBOr  => cword_bor M1 M2
     | _      => cword_bxor M1 M2
     end).
Proof.
  intros op le m1 m2 m' M1 M2 Hop Hw1 Hw2 Heq Hg1 Hg2.
  unfold ov_map2 in Heq.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| discriminate].
  apply Z.eqb_eq in Esz. inversion Heq; subst m'. clear Heq.
  assert (Hlast : om_last_hi m1 = om_last_hi m2) by (unfold om_size in Esz; lia).
  assert (Hne : m1 = [] <-> m2 = [])
    by (rewrite (wf_offsetmap_empty_iff_size_0 m1 Hw1), (wf_offsetmap_empty_iff_size_0 m2 Hw2), Esz; reflexivity).
  apply sweep2_map_sound2 with (M1 := M1) (M2 := M2) (n := (length m1 + length m2)%nat) (start := 0) (m1 := m1) (m2 := m2);
    try assumption; try (apply wf_slices_from_raw; assumption); try lia.
  - intros s1 s2 Hs1 Hs2 Hlo Hhi. destruct Hop as [-> | [-> | ->]].
    + unfold ov_aux_and.
      destruct (ov_is_zero s1 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2 || ov_same_concr s1 s2);
        [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1);
        [split; [assumption | split; congruence] | apply ov_lift_slice_wf; assumption].
    + unfold ov_aux_or.
      destruct (ov_is_zero s1 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2 || ov_same_concr s1 s2);
        [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2 || ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1);
        [split; [assumption | split; congruence] | apply ov_lift_slice_wf; assumption].
    + unfold ov_aux_xor.
      destruct (ov_is_zero s1); [split; [assumption | split; congruence] |].
      destruct (ov_is_zero s2); [split; [assumption | split; congruence] |].
      destruct (ov_same_concr s1 s2);
        [split; [unfold wf_slice; simpl; repeat split; try (destruct Hs1; lia); try exact I; intros _; split; reflexivity | split; reflexivity]
        | apply ov_lift_slice_wf; assumption].
  - intros s1 s2 Hs1 Hs2 Hlo Hhi Hgs1 Hgs2. destruct Hop as [-> | [-> | ->]].
    + unfold ov_aux_and.
      destruct (ov_is_zero s1) eqn:Hz1.
      * pose proof (ov_is_zero_sound le s1 M1 Hs1 Hz1 Hgs1) as Hzp.
        eapply gamma_slice_ext; [| exact Hgs1].
        intros p Hp. simpl in Hp. unfold cword_band, cbit_band. rewrite !(Hzp p Hp).
        destruct (M2 p) as [b| |]; try destruct b; reflexivity.
      * destruct (ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2) eqn:Ho2.
        -- pose proof (ov_is_all_ones_sound le s2 M2 Hs2 (ltac:(replace (sl_hi s2 - sl_lo s2 + 1) with (sl_hi s1 - sl_lo s1 + 1) by lia; exact Ho2)) Hgs2) as Hop2.
           eapply gamma_slice_ext; [| exact Hgs1].
           intros p Hp. simpl in Hp. unfold cword_band, cbit_band. rewrite Hop2 by lia.
           destruct (M1 p) as [b| |]; [destruct b | |]; reflexivity.
        -- destruct (ov_same_concr s1 s2) eqn:Hsc.
           ++ pose proof (ov_same_concr_sound le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi Hsc Hgs1 Hgs2) as Hseq.
              eapply gamma_slice_ext; [| exact Hgs1].
              intros p Hp. simpl in Hp. destruct (Hseq p Hp) as [b [Hb1 Hb2]].
              unfold cword_band, cbit_band. rewrite Hb1, Hb2. destruct b; reflexivity.
           ++ destruct (ov_is_zero s2) eqn:Hz2.
              ** pose proof (ov_is_zero_sound le s2 M2 Hs2 Hz2 Hgs2) as Hzp.
                 eapply gamma_slice_ext; [| exact Hgs2].
                 intros p Hp. simpl in Hp. unfold cword_band, cbit_band. rewrite !Hzp by lia.
                 destruct (M1 p) as [b| |]; [destruct b | |]; reflexivity.
              ** destruct (ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1) eqn:Ho1.
                 --- pose proof (ov_is_all_ones_sound le s1 M1 Hs1 Ho1 Hgs1) as Hop1.
                     eapply gamma_slice_ext; [| exact Hgs2].
                     intros p Hp. simpl in Hp. unfold cword_band, cbit_band. rewrite Hop1 by lia.
                     destruct (M2 p) as [b| |]; [destruct b | |]; reflexivity.
                 --- cbn [orb]; cbv iota. exact (ov_lift_slice_sound BwBAnd le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi (or_introl eq_refl) Hgs1 Hgs2).
    + unfold ov_aux_or.
      destruct (ov_is_zero s1) eqn:Hz1.
      * pose proof (ov_is_zero_sound le s1 M1 Hs1 Hz1 Hgs1) as Hzp.
        eapply gamma_slice_ext; [| exact Hgs2].
        intros p Hp. simpl in Hp. unfold cword_bor, cbit_bor. rewrite Hzp by lia.
        destruct (M2 p) as [b| |]; [destruct b | |]; reflexivity.
      * destruct (ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s2) eqn:Ho2.
        -- pose proof (ov_is_all_ones_sound le s2 M2 Hs2 (ltac:(replace (sl_hi s2 - sl_lo s2 + 1) with (sl_hi s1 - sl_lo s1 + 1) by lia; exact Ho2)) Hgs2) as Hop2.
           eapply gamma_slice_ext; [| exact Hgs2].
           intros p Hp. simpl in Hp. unfold cword_bor, cbit_bor. rewrite !Hop2 by lia.
           destruct (M1 p) as [b| |]; [destruct b | |]; reflexivity.
        -- destruct (ov_same_concr s1 s2) eqn:Hsc.
           ++ pose proof (ov_same_concr_sound le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi Hsc Hgs1 Hgs2) as Hseq.
              eapply gamma_slice_ext; [| exact Hgs2].
              intros p Hp. simpl in Hp. destruct (Hseq p ltac:(lia)) as [b [Hb1 Hb2]].
              unfold cword_bor, cbit_bor. rewrite Hb1, Hb2. destruct b; reflexivity.
           ++ destruct (ov_is_zero s2) eqn:Hz2.
              ** pose proof (ov_is_zero_sound le s2 M2 Hs2 Hz2 Hgs2) as Hzp.
                 eapply gamma_slice_ext; [| exact Hgs1].
                 intros p Hp. simpl in Hp. unfold cword_bor, cbit_bor. rewrite Hzp by lia.
                 destruct (M1 p) as [b| |]; [destruct b | |]; reflexivity.
              ** destruct (ov_is_all_ones (sl_hi s1 - sl_lo s1 + 1) s1) eqn:Ho1.
                 --- pose proof (ov_is_all_ones_sound le s1 M1 Hs1 Ho1 Hgs1) as Hop1.
                     eapply gamma_slice_ext; [| exact Hgs1].
                     intros p Hp. simpl in Hp. unfold cword_bor, cbit_bor. rewrite !Hop1 by lia.
                     destruct (M2 p) as [b| |]; [destruct b | |]; reflexivity.
                 --- cbn [orb]; cbv iota. exact (ov_lift_slice_sound BwBOr le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi (or_intror (or_introl eq_refl)) Hgs1 Hgs2).
    + unfold ov_aux_xor.
      destruct (ov_is_zero s1) eqn:Hz1.
      * pose proof (ov_is_zero_sound le s1 M1 Hs1 Hz1 Hgs1) as Hzp.
        eapply gamma_slice_ext; [| exact Hgs2].
        intros p Hp. simpl in Hp. unfold cword_bxor, cbit_bxor. rewrite Hzp by lia.
        destruct (M2 p) as [b| |]; [destruct b | |]; reflexivity.
      * destruct (ov_is_zero s2) eqn:Hz2.
        -- pose proof (ov_is_zero_sound le s2 M2 Hs2 Hz2 Hgs2) as Hzp.
           eapply gamma_slice_ext; [| exact Hgs1].
           intros p Hp. simpl in Hp. unfold cword_bxor, cbit_bxor. rewrite Hzp by lia.
           destruct (M1 p) as [b| |]; [destruct b | |]; reflexivity.
        -- destruct (ov_same_concr s1 s2) eqn:Hsc.
           ++ pose proof (ov_same_concr_sound le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi Hsc Hgs1 Hgs2) as Hseq.
              apply gamma_slice_isotropic_iff; [unfold wf_slice; simpl; repeat split; try (destruct Hs1; lia); try exact I; intros _; split; reflexivity | reflexivity |].
              simpl. intros p Hp. destruct (Hseq p Hp) as [b [Hb1 Hb2]].
              unfold cword_bxor, cbit_bxor. rewrite Hb1, Hb2, xorb_nilpotent. reflexivity.
           ++ cbn [orb]; cbv iota. exact (ov_lift_slice_sound BwBXor le s1 s2 M1 M2 Hs1 Hs2 Hlo Hhi (or_intror (or_intror eq_refl)) Hgs1 Hgs2).
Qed.

(** ========================================================================= *)
(** Section 5: Fixed unary bitwise NOT ([ov_bnot])                            *)
(** ========================================================================= *)

Definition ov_vou_bnot (v : v_or_uninit) : v_or_uninit :=
  match vou_val v with
  | VBot => v
  | VZero => mk_vou (vou_flags v) (mk_v_int (Some (-1)) (Some (-1)) 0 1)
  | VInt lo hi rem modu =>
      let itv := IvalBitwise.bitwise_signed_not (IvalSpec.mk_itv lo hi rem modu) in
      mk_vou (vou_flags v)
        (mk_v_int (IvalSpec.min itv) (IvalSpec.max itv) (IvalSpec.rem itv) (IvalSpec.modu itv))
  | VTop => v
  end.

Definition ov_bnot (m : offsetmap) : offsetmap :=
  om_map_on_values ov_vou_bnot m.

Lemma ov_vou_bnot_wf : forall v, wf_vou v -> wf_vou (ov_vou_bnot v).
Proof.
  intros [f [| | lo hi r m |]] Hwv; unfold ov_vou_bnot; simpl vou_val; try exact Hwv.
  - apply mk_v_int_wf, wf_ival_in_singleton.
  - apply mk_v_int_wf, CvalOffsetmapBridge.itv_wf_to_ival_in, IvalBitwise.bitwise_signed_not_wf,
      CvalOffsetmapBridge.ival_in_wf_to_itv. exact Hwv.
Qed.

Lemma ov_vou_bnot_sound : forall le w v cw,
  0 < w -> wf_vou v ->
  gamma_v le w v cw ->
  gamma_v le w (ov_vou_bnot v) (cword_bnot cw).
Proof.
  intros le w [f [| | lo hi r m |]] cw Hw Hwv Hg; unfold ov_vou_bnot; simpl vou_val; simpl vou_flags.
  - simpl in Hg |- *. intros k Hk. specialize (Hg k Hk). unfold cword_bnot. destruct (cw k); simpl in *; exact Hg || exact I.
  - simpl in Hg. apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
    exists (-1). split; [apply gamma_ival_in_singleton; reflexivity |].
    intros k Hk. specialize (Hg k Hk). unfold cword_bnot.
    destruct (cw k) as [b | |]; simpl in *; [subst b; rewrite Z.bits_m1; [reflexivity | pose proof (bit_pos_range le w k Hk); lia] | exact Hg | exact Hg].
  - simpl in Hg. destruct Hg as [n [Hn Hb]].
    apply mk_v_int_gamma_v.
    + apply CvalOffsetmapBridge.itv_wf_to_ival_in, IvalBitwise.bitwise_signed_not_wf,
        CvalOffsetmapBridge.ival_in_wf_to_itv. exact Hwv.
    + exists (Z.lnot n). split.
      * apply CvalOffsetmapBridge.itv_gamma_to_ival_in, IvalBitwise.bitwise_signed_not_sound;
          [apply CvalOffsetmapBridge.ival_in_wf_to_itv; exact Hwv | apply CvalOffsetmapBridge.ival_in_gamma_to_itv; exact Hn].
      * intros k Hk. specialize (Hb k Hk). unfold cword_bnot.
        destruct (cw k) as [b | |]; simpl in *; [| exact Hb | exact Hb].
        rewrite Hb, Z.lnot_spec by (apply bit_pos_range; exact Hk). reflexivity.
  - simpl in Hg |- *. intros k Hk. specialize (Hg k Hk). unfold cword_bnot. destruct (cw k); simpl in *; exact Hg || exact I.
Qed.

Theorem ov_bnot_wf : forall m, wf_offsetmap m -> wf_offsetmap (ov_bnot m).
Proof.
  intros m Hwf. apply om_map_on_values_wf; [exact ov_vou_bnot_wf | exact Hwf].
Qed.

Theorem ov_bnot_size : forall m, wf_offsetmap m -> om_size (ov_bnot m) = om_size m.
Proof.
  intros m Hwf. apply om_map_on_values_size; [exact ov_vou_bnot_wf | exact Hwf].
Qed.

Theorem ov_bnot_sound : forall le m M,
  wf_offsetmap m ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (ov_bnot m) (cword_bnot M).
Proof.
  intros le m M Hw Hg.
  assert (Haux : forall start l, raw_wf_from start l -> gamma_offsetmap le l M ->
    gamma_offsetmap le (om_map_on_values ov_vou_bnot l) (cword_bnot M)).
  { intros start l. revert start.
    induction l as [| s tl IH]; intros start Hwl Hgl; simpl; [constructor |].
    destruct Hwl as (Hws & Hlo & Hrt).
    inversion Hgl as [| ? ? Hgs Hgtl]; subst.
    destruct Hws as (Hlh & Hm & Hr & Hwv & Hiso).
    set (s' := mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (ov_vou_bnot (sl_val s))).
    assert (Hws' : wf_slice s') by (apply mk_norm_slice_wf; [exact Hlh | apply ov_vou_bnot_wf; exact Hwv]).
    assert (Hhis' : sl_hi s' = sl_hi s) by apply mk_norm_slice_hi.
    destruct (om_map_on_values_wf_from ov_vou_bnot (sl_hi s + 1) tl ov_vou_bnot_wf Hrt) as (Hwrec & _).
    apply cons_coalesce_gamma_iff; [exact Hws' | rewrite Hhis'; exact Hwrec |].
    split; [| apply IH with (sl_hi s + 1); assumption].
    unfold s', mk_norm_slice.
    destruct (vou_is_isotropic (ov_vou_bnot (sl_val s))) eqn:Eif.
    - apply gamma_slice_isotropic_iff.
      + unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply ov_vou_bnot_wf; exact Hwv | intros _; split; reflexivity]]]].
      + exact Eif.
      + simpl. intros p Hp.
        set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
        assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
        assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
        assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
        assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
        destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
        pose proof (ov_vou_bnot_sound le (sl_modu s) (sl_val s) cw Hm Hwv Hcw) as Hcwf.
        unfold cword_bnot. rewrite Heq by lia.
        change (cbit_bnot (cw (p - w0))) with (cword_bnot cw (p - w0)).
        eapply gamma_v_implies_bits; [exact Hcwf | lia].
    - replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
      rewrite Z.mod_small by exact Hr.
      intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
      destruct (Hgs w0 Hwmod Hwle Hwlt) as [cw [Hcw Hp]].
      exists (cword_bnot cw). split; [apply ov_vou_bnot_sound; assumption |].
      intros p Hpr. unfold cword_bnot. rewrite Hp by exact Hpr. reflexivity. }
  apply Haux with 0; [apply wf_slices_from_raw; exact Hw | exact Hg].
Qed.

(** ========================================================================= *)
(** Section 6: Fixed [sign_bit], [signed_default], [shift], and [cast]        *)
(** ========================================================================= *)

Definition ov_sign_bit (le : bool) (size : Z) (m : offsetmap) : v_or_uninit :=
  let sb := if le then size - 1 else 0 in
  ov_basic_find le sb 1 m.

Definition ov_signed_default (le : bool) (size size_offsm : Z) (m : offsetmap) : offsetmap :=
  let sb := ov_sign_bit le size_offsm m in
  if negb (v_init (vou_flags sb)) || v_esc (vou_flags sb) || vou_is_bottom sb then
    om_create_isotropic size vou_top
  else
    om_create size (mk_vou (mk_v_flags true false) (vou_val sb)) 1.

Definition ov_shift (le : bool) (size : Z) (signed : bool) (m : offsetmap) (dir : shift_dir) (n : Z) : offsetmap :=
  if (size <=? 0) || negb (om_size m =? size) || (n <? 0) || (size <=? n) then
    om_create_isotropic size vou_top
  else if n =? 0 then
    m
  else
    let base :=
      match dir, signed with
      | SRight, true => ov_signed_default le size size m
      | _, _ => ov_default size
      end
    in
    let size_copy := size - n in
    let same_dir := match dir with SLeft => le | SRight => negb le end in
    let start_copy := if same_dir then 0 else n in
    let start_paste := if same_dir then n else 0 in
    match ov_basic_copy start_copy size_copy m with
    | Bottom => om_create_isotropic size vou_top
    | Value data =>
        match ov_basic_paste start_paste size_copy data base with
        | Bottom => om_create_isotropic size vou_top
        | Value res => res
        end
    end.

Definition ov_cast (le : bool) (old_size new_size : Z) (signed : bool) (m : offsetmap) : offsm_or_top :=
  if (old_size <=? 0) || (new_size <=? 0) || negb (om_size m =? old_size) then
    Top
  else if old_size =? new_size then
    O m
  else if new_size <? old_size then
    let start := if le then 0 else old_size - new_size in
    match ov_basic_copy start new_size m with
    | Bottom => Top
    | Value res => O res
    end
  else
    let base :=
      if signed then ov_signed_default le new_size old_size m
      else ov_default new_size
    in
    let start := if le then 0 else new_size - old_size in
    match ov_basic_paste start old_size m base with
    | Bottom => Top
    | Value res => O res
    end.

Lemma ov_signed_default_wf : forall le size size_offsm m,
  wf_offsetmap m -> wf_offsetmap (ov_signed_default le size size_offsm m).
Proof.
  intros le size size_offsm m Hwf. unfold ov_signed_default.
  destruct (negb (v_init (vou_flags (ov_sign_bit le size_offsm m))) ||
            v_esc (vou_flags (ov_sign_bit le size_offsm m)) ||
            vou_is_bottom (ov_sign_bit le size_offsm m)).
  - apply om_create_isotropic_wf. exact vou_top_wf.
  - apply om_create_wf. exact (ov_basic_find_wf le _ 1 m Hwf).
Qed.

Lemma ov_signed_default_size : forall le size size_offsm m,
  0 <= size -> om_size (ov_signed_default le size size_offsm m) = size.
Proof.
  intros le size size_offsm m Hsz. unfold ov_signed_default.
  destruct (negb _ || _ || _).
  - unfold om_create_isotropic, om_size. destruct (Z.leb_spec size 0); simpl; lia.
  - apply om_create_size; exact Hsz.
Qed.

Lemma ov_signed_default_sound : forall le size size_offsm m M,
  wf_offsetmap m -> 0 < size -> 0 < size_offsm -> om_size m = size_offsm ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (ov_signed_default le size size_offsm m)
    (fun _ => M (if le then size_offsm - 1 else 0)).
Proof.
  intros le size size_offsm m M Hwf Hsz Hso Hmsz Hg.
  unfold ov_signed_default, ov_sign_bit.
  set (sb_pos := if le then size_offsm - 1 else 0).
  assert (Hsb_range : 0 <= sb_pos < om_size m) by (unfold sb_pos; rewrite Hmsz; destruct le; lia).
  pose proof (ov_basic_find_wf le sb_pos 1 m Hwf) as Hwsb.
  pose proof (ov_basic_find_sound le sb_pos 1 m M Hwf ltac:(lia) ltac:(lia) ltac:(lia) Hg) as Hgsb.
  set (sb := ov_basic_find le sb_pos 1 m) in *.
  destruct (negb (v_init (vou_flags sb)) || v_esc (vou_flags sb) || vou_is_bottom sb) eqn:Eind.
  - apply om_create_isotropic_sound; [exact vou_top_wf | exact Hsz |].
    intros p _. apply gamma_bit_bw_default.
  - rewrite !orb_false_iff, negb_false_iff in Eind. destruct Eind as [[Hi He] Hnb].
    apply om_create_sound; [exact Hwsb | exact Hsz | lia |].
    intros w0 Hmod Hle Hlt. rewrite Z.mod_1_r in *.
    exists (mem_read_slice M sb_pos). split.
    + destruct sb as [[bi be] [| | lo hi r md |]]; simpl in Hi, He; subst bi be;
        exact Hgsb.
    + intros p Hp. unfold mem_read_slice.
      assert (p = w0) by lia. subst p. f_equal; lia.
Qed.

Theorem ov_shift_wf : forall le size signed m dir n,
  wf_offsetmap m -> 0 <= size ->
  wf_offsetmap (ov_shift le size signed m dir n) /\
  om_size (ov_shift le size signed m dir n) = size.
Proof.
  intros le size signed m dir n Hwf Hsz. unfold ov_shift.
  destruct ((size <=? 0) || negb (om_size m =? size) || (n <? 0) || (size <=? n)) eqn:Ebad.
  - split; [apply om_create_isotropic_wf; exact vou_top_wf |].
    unfold om_create_isotropic, om_size. destruct (Z.leb_spec size 0); simpl; lia.
  - rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq in Ebad.
    destruct Ebad as [[[Hs Hmsz] Hn0] Hnsz].
    apply Z.leb_gt in Hs; apply Z.ltb_ge in Hn0; apply Z.leb_gt in Hnsz.
    destruct (n =? 0) eqn:Ez; [split; assumption |].
    set (base := match dir, signed with SRight, true => ov_signed_default le size size m | _, _ => ov_default size end).
    assert (Hwb : wf_offsetmap base)
      by (unfold base; destruct dir, signed; [apply ov_default_wf | apply ov_default_wf | apply ov_signed_default_wf; exact Hwf | apply ov_default_wf]).
    assert (Hzb : om_size base = size)
      by (unfold base; destruct dir, signed; [apply ov_default_size | apply ov_default_size | apply ov_signed_default_size | apply ov_default_size]; lia).
    destruct (ov_basic_copy _ (size - n) m) as [| data] eqn:Ecopy.
    + split; [apply om_create_isotropic_wf; exact vou_top_wf |].
      unfold om_create_isotropic, om_size. destruct (Z.leb_spec size 0); simpl; lia.
    + destruct (om_copy_slice_wf _ _ _ _ Hwf Ecopy) as [Hwd Hzd].
      destruct (ov_basic_paste _ (size - n) data base) as [| res] eqn:Epst.
      * split; [apply om_create_isotropic_wf; exact vou_top_wf |].
        unfold om_create_isotropic, om_size. destruct (Z.leb_spec size 0); simpl; lia.
      * destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwd Hwb Epst) as [Hwr Hzr].
        rewrite Hzb in Hzr. split; assumption.
Qed.

Theorem ov_shift_sound : forall le size signed m dir n cw,
  wf_offsetmap m -> 0 < size -> om_size m = size ->
  0 <= n < size ->
  gamma_offsm_val le size (O m) cw ->
  gamma_offsm_val le size (O (ov_shift le size signed m dir n)) (cword_shift le size signed dir n cw).
Proof.
  intros le size signed m dir n cw Hwf Hsz Hmsz Hn Hg.
  unfold ov_shift.
  replace ((size <=? 0) || negb (om_size m =? size) || (n <? 0) || (size <=? n)) with false
    by (symmetry; rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq; repeat split;
        [apply Z.leb_gt | | apply Z.ltb_ge | apply Z.leb_gt]; lia).
  destruct (Z.eqb_spec n 0) as [-> | Hnz].
  - unfold gamma_offsm_val in *. eapply gamma_offsetmap_ext_bounds; [exact Hwf | exact Hmsz | | exact Hg].
    intros p Hp. unfold cword_shift.
    replace ((0 <=? p) && (p <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct dir, le; simpl;
      try (replace (p <? 0) with false by (symmetry; apply Z.ltb_ge; lia); f_equal; lia);
      try (replace (p <? size - 0) with true by (symmetry; apply Z.ltb_lt; lia); f_equal; lia).
  - set (M := fun k => if (0 <=? k) && (k <? size) then cw k else CB_bit false).
    assert (HgM : gamma_offsetmap le m M) by exact Hg.
    set (base := match dir, signed with SRight, true => ov_signed_default le size size m | _, _ => ov_default size end).
    assert (Hwb : wf_offsetmap base)
      by (unfold base; destruct dir, signed; [apply ov_default_wf | apply ov_default_wf | apply ov_signed_default_wf; exact Hwf | apply ov_default_wf]).
    assert (Hzb : om_size base = size)
      by (unfold base; destruct dir, signed; [apply ov_default_size | apply ov_default_size | apply ov_signed_default_size | apply ov_default_size]; lia).
    assert (Hg_base : gamma_offsetmap le base
      (fun _ => match dir, signed with SRight, true => M (if le then size - 1 else 0) | _, _ => CB_bit false end)).
    { unfold base. destruct dir, signed;
        [apply ov_default_sound; exact Hsz | apply ov_default_sound; exact Hsz
        |apply ov_signed_default_sound; assumption | apply ov_default_sound; exact Hsz]. }
    set (size_copy := size - n).
    set (same_dir := match dir with SLeft => le | SRight => negb le end).
    set (start_copy := if same_dir then 0 else n).
    set (start_paste := if same_dir then n else 0).
    assert (Hsc_pos : 0 < size_copy) by (unfold size_copy; lia).
    assert (Hcopy_bounds : 0 <= start_copy /\ start_copy + size_copy <= om_size m)
      by (unfold start_copy, size_copy, same_dir; destruct dir, le; simpl; lia).
    destruct (om_copy_slice_sound le start_copy (start_copy + size_copy - 1) m M Hwf
                (proj1 Hcopy_bounds) ltac:(unfold size_copy; lia) (ltac:(lia)) HgM)
      as [data [Ecopy Hg_data]].
    unfold ov_basic_copy. rewrite Ecopy.
    destruct (om_copy_slice_wf _ _ _ _ Hwf Ecopy) as [Hwd Hzd].
    assert (Hzd_eq : om_size data = size_copy) by (rewrite Hzd; destruct (Z.ltb_spec (start_copy + size_copy - 1) start_copy); lia).
    assert (Hpst_bounds : 0 <= start_paste /\ start_paste + size_copy <= size)
      by (unfold start_paste, size_copy, same_dir; destruct dir, le; simpl; lia).
    assert (Hva : valid_access (VKnown 0 (om_size base - 1)) start_paste size_copy).
    { unfold valid_access; simpl. rewrite Hzb.
      replace (0 <=? size - 1) with true by (symmetry; apply Z.leb_le; lia).
      repeat split; lia. }
    destruct (om_paste_slice_sound le (VKnown 0 (om_size base - 1)) true data size_copy
                (IRange (Some start_paste) (Some start_paste) 0 1) base
                (fun p => M (p + start_copy)) _ start_paste
                Hwd Hwb (wf_ival_in_singleton start_paste) ltac:(simpl; rewrite Hzb; lia)
                Hzd_eq Hg_data Hg_base
                (proj2 (gamma_ival_in_singleton start_paste start_paste) eq_refl) Hva
                (proj1 Hpst_bounds) ltac:(rewrite Hzb; exact (proj2 Hpst_bounds)))
      as [res [Epst Hg_res]].
    unfold ov_basic_paste. rewrite Epst.
    destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwd Hwb Epst) as [Hwr Hzr].
    rewrite Hzb in Hzr.
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr | exact Hzr | | exact Hg_res].
    intros k Hk. unfold mem_write_slice, mem_read_slice, cword_shift, M.
    replace ((0 <=? k) && (k <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct ((start_paste <=? k) && (k <? start_paste + size_copy)) eqn:Ein.
    + apply andb_true_iff in Ein; destruct Ein as [Hlo Hhi].
      apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
      unfold start_paste, start_copy, size_copy, same_dir in *.
      destruct dir, le; simpl in *; rewrite ?Z.sub_0_r, ?Z.add_0_r, ?Z.add_0_l.
      * replace (k <? n) with false by (symmetry; apply Z.ltb_ge; lia).
        replace ((0 <=? k - n) && (k - n <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * replace (k <? size - n) with true by (symmetry; apply Z.ltb_lt; lia).
        replace ((0 <=? k + n) && (k + n <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * replace (k <? size - n) with true by (symmetry; apply Z.ltb_lt; lia).
        replace ((0 <=? k + n) && (k + n <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * replace (k <? n) with false by (symmetry; apply Z.ltb_ge; lia).
        replace ((0 <=? k - n) && (k - n <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
    + apply andb_false_iff in Ein.
      unfold start_paste, size_copy, same_dir in *.
      destruct dir, le, signed; simpl in *;
        (destruct Ein as [H | H]; [apply Z.leb_gt in H | apply Z.ltb_ge in H]);
        try lia;
        try (replace (k <? n) with true by (symmetry; apply Z.ltb_lt; lia);
             try (replace (0 <? size) with true by (symmetry; apply Z.ltb_lt; lia));
             try (replace ((0 <=? 0) && (0 <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
             reflexivity);
        try (replace (k <? size - n) with false by (symmetry; apply Z.ltb_ge; lia);
             try (replace ((0 <=? size - 1) && (size - 1 <? size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
             reflexivity).
Qed.

Theorem ov_cast_wf : forall le old_size new_size signed m,
  wf_offsetmap m ->
  wf_offsm_val (Z.max 0 new_size) (ov_cast le old_size new_size signed m).
Proof.
  intros le old_size new_size signed m Hwf. unfold ov_cast.
  destruct ((old_size <=? 0) || (new_size <=? 0) || negb (om_size m =? old_size)) eqn:Ebad;
    [unfold wf_offsm_val; lia |].
  rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq in Ebad.
  destruct Ebad as [[Ho Hn] Hmsz].
  apply Z.leb_gt in Ho; apply Z.leb_gt in Hn.
  destruct (old_size =? new_size) eqn:Eeq.
  - apply Z.eqb_eq in Eeq. subst. split; [lia | split; [exact Hwf | lia]].
  - destruct (new_size <? old_size) eqn:Elt.
    + apply Z.ltb_lt in Elt.
      destruct (ov_basic_copy (if le then 0 else old_size - new_size) new_size m) as [| res] eqn:Ecopy;
        [unfold wf_offsm_val; lia |].
      destruct (om_copy_slice_wf _ _ _ _ Hwf Ecopy) as [Hwr Hzr].
      split; [lia | split; [exact Hwr |]].
      rewrite Hzr. destruct (Z.ltb_spec ((if le then 0 else old_size - new_size) + new_size - 1)
                                       (if le then 0 else old_size - new_size)); lia.
    + set (base := if signed then ov_signed_default le new_size old_size m else ov_default new_size).
      assert (Hwb : wf_offsetmap base)
        by (unfold base; destruct signed; [apply ov_signed_default_wf; exact Hwf | apply ov_default_wf]).
      assert (Hzb : om_size base = new_size)
        by (unfold base; destruct signed; [apply ov_signed_default_size | apply ov_default_size]; lia).
      destruct (ov_basic_paste (if le then 0 else new_size - old_size) old_size m base) as [| res] eqn:Epst;
        [unfold wf_offsm_val; lia |].
      destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwf Hwb Epst) as [Hwr Hzr].
      rewrite Hzb in Hzr. split; [lia | split; [exact Hwr | lia]].
Qed.

Theorem ov_cast_sound : forall le old_size new_size signed m cw,
  wf_offsetmap m -> 0 < old_size -> 0 < new_size -> om_size m = old_size ->
  gamma_offsm_val le old_size (O m) cw ->
  gamma_offsm_val le new_size (ov_cast le old_size new_size signed m) (cword_cast le old_size new_size signed cw).
Proof.
  intros le old_size new_size signed m cw Hwf Ho Hn Hmsz Hg.
  unfold ov_cast.
  replace ((old_size <=? 0) || (new_size <=? 0) || negb (om_size m =? old_size)) with false
    by (symmetry; rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq; repeat split; [apply Z.leb_gt | apply Z.leb_gt |]; lia).
  set (M := fun k => if (0 <=? k) && (k <? old_size) then cw k else CB_bit false).
  destruct (Z.eqb_spec old_size new_size) as [<- | Hneq].
  - unfold gamma_offsm_val in *.
    eapply gamma_offsetmap_ext_bounds; [exact Hwf | exact Hmsz | | exact Hg].
    intros p Hp. unfold cword_cast.
    replace ((0 <=? p) && (p <? old_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    replace (old_size <=? old_size) with true by (symmetry; apply Z.leb_le; lia).
    destruct le; [reflexivity | f_equal; lia].
  - destruct (Z.ltb_spec new_size old_size) as [Hlt | Hge].
    + set (start := if le then 0 else old_size - new_size).
      assert (Hbd : 0 <= start /\ start + new_size <= om_size m) by (unfold start; destruct le; lia).
      destruct (om_copy_slice_sound le start (start + new_size - 1) m M Hwf
                  (proj1 Hbd) ltac:(lia) (ltac:(lia)) Hg)
        as [res [Ecopy Hg_res]].
      unfold ov_basic_copy. rewrite Ecopy.
      destruct (om_copy_slice_wf _ _ _ _ Hwf Ecopy) as [Hwr Hzr].
      assert (Hzr_eq : om_size res = new_size) by (rewrite Hzr; destruct (Z.ltb_spec (start + new_size - 1) start); lia).
      unfold gamma_offsm_val.
      eapply gamma_offsetmap_ext_bounds; [exact Hwr | exact Hzr_eq | | exact Hg_res].
      intros p Hp. unfold cword_cast, M, start.
      replace ((0 <=? p) && (p <? new_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      replace (new_size <=? old_size) with true by (symmetry; apply Z.leb_le; lia).
      destruct le; rewrite ?Z.add_0_r;
        replace ((0 <=? _) && (_ <? old_size)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia);
        reflexivity.
    + set (base := if signed then ov_signed_default le new_size old_size m else ov_default new_size).
      assert (Hwb : wf_offsetmap base)
        by (unfold base; destruct signed; [apply ov_signed_default_wf; exact Hwf | apply ov_default_wf]).
      assert (Hzb : om_size base = new_size)
        by (unfold base; destruct signed; [apply ov_signed_default_size | apply ov_default_size]; lia).
      assert (Hg_base : gamma_offsetmap le base
        (fun _ => if signed then M (if le then old_size - 1 else 0) else CB_bit false)).
      { unfold base. destruct signed; [apply ov_signed_default_sound; assumption | apply ov_default_sound; exact Hn]. }
      set (start := if le then 0 else new_size - old_size).
      assert (Hva : valid_access (VKnown 0 (om_size base - 1)) start old_size).
      { unfold valid_access; simpl; rewrite Hzb.
        replace (0 <=? new_size - 1) with true by (symmetry; apply Z.leb_le; lia).
        unfold start; destruct le; repeat split; lia. }
      destruct (om_paste_slice_sound le (VKnown 0 (om_size base - 1)) true m old_size
                  (IRange (Some start) (Some start) 0 1) base
                  M _ start Hwf Hwb (wf_ival_in_singleton start) ltac:(simpl; rewrite Hzb; lia)
                  Hmsz Hg Hg_base
                  (proj2 (gamma_ival_in_singleton start start) eq_refl) Hva
                  ltac:(unfold start; destruct le; lia) ltac:(rewrite Hzb; unfold start; destruct le; lia))
        as [res [Epst Hg_res]].
      unfold ov_basic_paste. rewrite Epst.
      destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwf Hwb Epst) as [Hwr Hzr].
      rewrite Hzb in Hzr.
      unfold gamma_offsm_val.
      eapply gamma_offsetmap_ext_bounds; [exact Hwr | exact Hzr | | exact Hg_res].
      intros p Hp. unfold mem_write_slice, mem_read_slice, cword_cast, M, start.
      replace ((0 <=? p) && (p <? new_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      replace (new_size <=? old_size) with false by (symmetry; apply Z.leb_gt; lia).
      destruct ((if le then 0 else new_size - old_size) <=? p) eqn:Elo,
               (p <? (if le then 0 else new_size - old_size) + old_size) eqn:Ehi; simpl;
        destruct le, signed;
        try (apply Z.leb_le in Elo); try (apply Z.leb_gt in Elo);
        try (apply Z.ltb_lt in Ehi); try (apply Z.ltb_ge in Ehi);
        try lia;
        rewrite ?Z.sub_0_r, ?Z.add_0_l, ?Z.add_0_r;
        try (replace ((0 <=? p) && (p <? old_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
        try (replace ((0 <=? 0) && (0 <? old_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
        try (replace ((0 <=? old_size - 1) && (old_size - 1 <? old_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
        try (replace ((0 <=? p - (new_size - old_size)) && (p - (new_size - old_size) <? old_size)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia));
        try (replace (p <? old_size) with true by (symmetry; apply Z.ltb_lt; lia));
        try (replace (p <? old_size) with false by (symmetry; apply Z.ltb_ge; lia));
        try (replace (p <? new_size - old_size) with true by (symmetry; apply Z.ltb_lt; lia));
        try (replace (p <? new_size - old_size) with false by (symmetry; apply Z.ltb_ge; lia));
        try (replace (0 <? old_size) with true by (symmetry; apply Z.ltb_lt; lia));
        reflexivity.
Qed.

(** ========================================================================= *)
(** Section 7: Lattice operations & [Abstract_value] transfer functions       *)
(** ========================================================================= *)

Definition ov_top : offsm_or_top := Top.

Definition ov_is_included (o1 o2 : offsm_or_top) : bool :=
  match o1, o2 with
  | _, Top => true
  | Top, O _ => false
  | O m1, O m2 => om_is_included m1 m2
  end.

Definition ov_join (o1 o2 : offsm_or_top) : offsm_or_top :=
  match o1, o2 with
  | Top, _ | _, Top => Top
  | O m1, O m2 =>
      if om_size m1 =? om_size m2 then O (om_join m1 m2) else Top
  end.

Definition ov_widen (o1 o2 : offsm_or_top) : offsm_or_top :=
  match o1, o2 with
  | Top, _ | _, Top => Top
  | O m1, O m2 =>
      if om_size m1 =? om_size m2 then O (om_widen m1 m2) else Top
  end.

Definition ov_narrow (le : bool) (o1 o2 : offsm_or_top) : or_bottom offsm_or_top :=
  match o1, o2 with
  | Top, o | o, Top => Value o
  | O m1, O m2 =>
      if om_size m1 =? om_size m2 then
        match om_narrow_reinterpret le m1 m2 with
        | Bottom => Bottom
        | Value m' => Value (O m')
        end
      else Value (O m1)
  end.

Theorem ov_is_included_refl : forall w o,
  wf_offsm_val w o -> ov_is_included o o = true.
Proof.
  intros w [m |] Hw; [| reflexivity].
  simpl. apply om_is_included_refl. exact (proj1 (proj2 Hw)).
Qed.

Theorem ov_is_included_sound : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  ov_is_included o1 o2 = true ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w o2 cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hinc Hg; try exact I; try discriminate.
  exact (om_is_included_sound le m1 m2 _ (proj1 (proj2 H1)) (proj1 (proj2 H2)) Hinc Hg).
Qed.

Theorem ov_join_wf : forall w o1 o2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 -> wf_offsm_val w (ov_join o1 o2).
Proof.
  intros w [m1 |] [m2 |] H1 H2; simpl in *; try lia.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| lia].
  apply Z.eqb_eq in Esz.
  destruct H1 as (Hw0 & Hw1 & Hz1), H2 as (_ & Hw2 & Hz2).
  split; [exact Hw0 | split; [apply om_join_wf; assumption |]].
  rewrite om_join_size by assumption. exact Hz1.
Qed.

Theorem ov_join_sound_l : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w (ov_join o1 o2) cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hg; simpl in *; try exact I.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| exact I].
  apply om_join_sound_l; [exact (proj1 (proj2 H1)) | exact (proj1 (proj2 H2)) | apply Z.eqb_eq; exact Esz | exact Hg].
Qed.

Theorem ov_join_sound_r : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o2 cw ->
  gamma_offsm_val le w (ov_join o1 o2) cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hg; simpl in *; try exact I.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| exact I].
  apply om_join_sound_r; [exact (proj1 (proj2 H1)) | exact (proj1 (proj2 H2)) | apply Z.eqb_eq; exact Esz | exact Hg].
Qed.

Theorem ov_widen_wf : forall w o1 o2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 -> wf_offsm_val w (ov_widen o1 o2).
Proof.
  intros w [m1 |] [m2 |] H1 H2; simpl in *; try lia.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| lia].
  apply Z.eqb_eq in Esz.
  destruct H1 as (Hw0 & Hw1 & Hz1), H2 as (_ & Hw2 & Hz2).
  split; [exact Hw0 | split; [apply om_widen_wf; assumption |]].
  rewrite om_widen_size by assumption. exact Hz1.
Qed.

Theorem ov_widen_sound_l : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w (ov_widen o1 o2) cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hg; simpl in *; try exact I.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| exact I].
  apply om_widen_sound_l; [exact (proj1 (proj2 H1)) | exact (proj1 (proj2 H2)) | apply Z.eqb_eq; exact Esz | exact Hg].
Qed.

Theorem ov_widen_sound_r : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o2 cw ->
  gamma_offsm_val le w (ov_widen o1 o2) cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hg; simpl in *; try exact I.
  destruct (om_size m1 =? om_size m2) eqn:Esz; [| exact I].
  apply om_widen_sound_r; [exact (proj1 (proj2 H1)) | exact (proj1 (proj2 H2)) | apply Z.eqb_eq; exact Esz | exact Hg].
Qed.

Theorem ov_narrow_wf : forall le w o1 o2 r,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  ov_narrow le o1 o2 = Value r ->
  wf_offsm_val w r.
Proof.
  intros le w [m1 |] [m2 |] r H1 H2 Heq; simpl in *.
  - destruct (om_size m1 =? om_size m2) eqn:Esz.
    + apply Z.eqb_eq in Esz.
      destruct (om_narrow_reinterpret le m1 m2) as [| m'] eqn:En; [discriminate |].
      inversion Heq; subst r.
      destruct H1 as (Hw0 & Hw1 & Hz1), H2 as (_ & Hw2 & Hz2).
      split; [exact Hw0 | split; [exact (om_narrow_reinterpret_wf le m1 m2 m' Hw1 Hw2 En) |]].
      rewrite (om_narrow_reinterpret_size le m1 m2 m' Hw1 Hw2 En). exact Hz1.
    + inversion Heq; subst r. exact H1.
  - inversion Heq; subst r. exact H1.
  - inversion Heq; subst r. exact H2.
  - inversion Heq; subst r. exact H1.
Qed.

Theorem ov_narrow_sound : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w o2 cw ->
  exists r, ov_narrow le o1 o2 = Value r /\ gamma_offsm_val le w r cw.
Proof.
  intros le w [m1 |] [m2 |] cw H1 H2 Hg1 Hg2; simpl in *.
  - destruct (om_size m1 =? om_size m2) eqn:Esz.
    + destruct (om_narrow_reinterpret_sound le m1 m2 _ (proj1 (proj2 H1)) (proj1 (proj2 H2))
                  (ltac:(apply Z.eqb_eq; exact Esz)) Hg1 Hg2) as [m' [En Hgm']].
      rewrite En. exists (O m'). split; [reflexivity | exact Hgm'].
    + exists (O m1). split; [reflexivity | exact Hg1].
  - exists (O m1). split; [reflexivity | exact Hg1].
  - exists (O m2). split; [reflexivity | exact Hg2].
  - exists Top. split; [reflexivity | exact I].
Qed.

Definition ov_forward_unop (op : bw_unop) (o : offsm_or_top) : offsm_or_top :=
  match o, op with
  | O m, BwBNot => O (ov_bnot m)
  | _, _ => Top
  end.

Definition ov_forward_binop (le : bool) (op : bw_binop) (o1 o2 : offsm_or_top) : offsm_or_top :=
  match o1, o2, op with
  | O m1, O m2, BwBAnd => match ov_bitwise_and le m1 m2 with Some r => O r | None => Top end
  | O m1, O m2, BwBOr  => match ov_bitwise_or  le m1 m2 with Some r => O r | None => Top end
  | O m1, O m2, BwBXor => match ov_bitwise_xor le m1 m2 with Some r => O r | None => Top end
  | _, _, _ => Top
  end.

Definition ov_forward_cast (le : bool) (src_t dst_t : scalar_type) (o : offsm_or_top) : offsm_or_top :=
  match o, src_t, dst_t with
  | O m, (STInt old_w _ | STPtr old_w), (STInt new_w _ | STPtr new_w) =>
      let sg' := match src_t with STInt _ s => s | _ => false end in
      ov_cast le old_w new_w sg' m
  | _, _, _ => Top
  end.

Definition ov_backward_unop (_op : bw_unop) (_arg _res : offsm_or_top) : option offsm_or_top := None.
Definition ov_backward_binop (_op : bw_binop) (_l _r _res : offsm_or_top) : option offsm_or_top * option offsm_or_top := (None, None).
Definition ov_backward_cast (_src_t _dst_t : scalar_type) (_src_val _dst_val : offsm_or_top) : option offsm_or_top := None.

Theorem ov_forward_unop_wf : forall w op o,
  wf_offsm_val w o -> wf_offsm_val w (ov_forward_unop op o).
Proof.
  intros w op [m |] Hw; simpl in *; [| destruct op; simpl; lia].
  destruct op; simpl; try lia.
  destruct Hw as (H0 & Hwm & Hsz).
  split; [exact H0 | split; [apply ov_bnot_wf; exact Hwm | rewrite ov_bnot_size by exact Hwm; exact Hsz]].
Qed.

Theorem ov_forward_unop_sound : forall le w m cw,
  wf_offsm_val w (O m) ->
  gamma_offsm_val le w (O m) cw ->
  gamma_offsm_val le w (ov_forward_unop BwBNot (O m)) (cword_bnot cw).
Proof.
  intros le w m cw (H0 & Hwm & Hsz) Hg.
  unfold ov_forward_unop, gamma_offsm_val in *.
  eapply gamma_offsetmap_ext_bounds; [apply ov_bnot_wf; exact Hwm | rewrite ov_bnot_size by exact Hwm; exact Hsz | | apply ov_bnot_sound; [exact Hwm | exact Hg]].
  intros p Hp. unfold cword_bnot.
  replace ((0 <=? p) && (p <? w)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Theorem ov_forward_binop_wf : forall le w op o1 o2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  wf_offsm_val w (ov_forward_binop le op o1 o2).
Proof.
  intros le w op [m1 |] [m2 |] H1 H2; simpl in *; try (destruct op; simpl; lia).
  assert (Hm1e : wf_offsetmap (ov_explode le m1) /\ om_size (ov_explode le m1) = om_size m1)
    by (split; [apply ov_explode_wf | apply ov_explode_size]; exact (proj1 (proj2 H1))).
  assert (Hm2e : wf_offsetmap (ov_explode le m2) /\ om_size (ov_explode le m2) = om_size m2)
    by (split; [apply ov_explode_wf | apply ov_explode_size]; exact (proj1 (proj2 H2))).
  destruct op; simpl; try lia.
  - unfold ov_bitwise_and. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| simpl; lia].
    destruct (ov_bitwise_wf BwBAnd le _ _ r ltac:(left; reflexivity) (proj1 Hm1e) (proj1 Hm2e) E) as [Hwr Hzr].
    split; [exact (proj1 H1) | split; [exact Hwr | rewrite Hzr, (proj2 Hm1e); exact (proj2 (proj2 H1))]].
  - unfold ov_bitwise_or. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| simpl; lia].
    destruct (ov_bitwise_wf BwBOr le _ _ r ltac:(right; left; reflexivity) (proj1 Hm1e) (proj1 Hm2e) E) as [Hwr Hzr].
    split; [exact (proj1 H1) | split; [exact Hwr | rewrite Hzr, (proj2 Hm1e); exact (proj2 (proj2 H1))]].
  - unfold ov_bitwise_xor. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| simpl; lia].
    destruct (ov_bitwise_wf BwBXor le _ _ r ltac:(right; right; reflexivity) (proj1 Hm1e) (proj1 Hm2e) E) as [Hwr Hzr].
    split; [exact (proj1 H1) | split; [exact Hwr | rewrite Hzr, (proj2 Hm1e); exact (proj2 (proj2 H1))]].
Qed.

Theorem ov_forward_binop_sound : forall le w op o1 o2 cw1 cw2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  gamma_offsm_val le w o1 cw1 ->
  gamma_offsm_val le w o2 cw2 ->
  gamma_offsm_val le w (ov_forward_binop le op o1 o2)
    (match op with BwBAnd => cword_band cw1 cw2 | BwBOr => cword_bor cw1 cw2 | _ => cword_bxor cw1 cw2 end).
Proof.
  intros le w op [m1 |] [m2 |] cw1 cw2 H1 H2 Hop Hg1 Hg2; try (destruct op; simpl; exact I).
  destruct H1 as (H0 & Hwm1 & Hz1), H2 as (_ & Hwm2 & Hz2).
  assert (Hge1 : gamma_offsetmap le (ov_explode le m1) (fun k => if (0 <=? k) && (k <? w) then cw1 k else CB_bit false))
    by (apply ov_explode_sound; [exact Hwm1 | exact Hg1]).
  assert (Hge2 : gamma_offsetmap le (ov_explode le m2) (fun k => if (0 <=? k) && (k <? w) then cw2 k else CB_bit false))
    by (apply ov_explode_sound; [exact Hwm2 | exact Hg2]).
  assert (Hwe1 : wf_offsetmap (ov_explode le m1)) by (apply ov_explode_wf; exact Hwm1).
  assert (Hwe2 : wf_offsetmap (ov_explode le m2)) by (apply ov_explode_wf; exact Hwm2).
  destruct Hop as [-> | [-> | ->]]; simpl.
  - unfold ov_bitwise_and. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| exact I].
    destruct (ov_bitwise_wf BwBAnd le _ _ r ltac:(auto) Hwe1 Hwe2 E) as [Hwr Hzr].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr | rewrite Hzr, ov_explode_size; [exact Hz1 | exact Hwm1] | | apply (ov_bitwise_sound BwBAnd le _ _ r _ _ ltac:(auto) Hwe1 Hwe2 E Hge1 Hge2)].
    intros p Hp. unfold cword_band.
    replace ((0 <=? p) && (p <? w)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
  - unfold ov_bitwise_or. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| exact I].
    destruct (ov_bitwise_wf BwBOr le _ _ r ltac:(auto) Hwe1 Hwe2 E) as [Hwr Hzr].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr | rewrite Hzr, ov_explode_size; [exact Hz1 | exact Hwm1] | | apply (ov_bitwise_sound BwBOr le _ _ r _ _ ltac:(auto) Hwe1 Hwe2 E Hge1 Hge2)].
    intros p Hp. unfold cword_bor.
    replace ((0 <=? p) && (p <? w)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
  - unfold ov_bitwise_xor. destruct (ov_map2 _ _ _) as [r |] eqn:E; [| exact I].
    destruct (ov_bitwise_wf BwBXor le _ _ r ltac:(auto) Hwe1 Hwe2 E) as [Hwr Hzr].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr | rewrite Hzr, ov_explode_size; [exact Hz1 | exact Hwm1] | | apply (ov_bitwise_sound BwBXor le _ _ r _ _ ltac:(auto) Hwe1 Hwe2 E Hge1 Hge2)].
    intros p Hp. unfold cword_bxor.
    replace ((0 <=? p) && (p <? w)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
Qed.

(** ========================================================================= *)
(** Section 8: [CvalueVerified] reduced product & IEEE-754 bit-punning        *)
(** ========================================================================= *)

Definition scalar_bits (st : scalar_type) : Z :=
  match st with
  | STInt w _ => w
  | STPtr w => w
  | STFloat false => 32
  | STFloat true => 64
  end.

Definition ov_to_offsm (st : scalar_type) (cv : CvalTypes.cval) (o : offsm_or_top) : offsm_or_top :=
  match o with
  | O m => O m
  | Top =>
      let w := scalar_bits st in
      if w <=? 0 then Top
      else O (ov_inject w (CvalOffsetmapBridge.vou_of_cval cv))
  end.

Definition scalar_to_ctype (st : scalar_type) : CvalTypes.ctype :=
  match st with
  | STInt w sg => CvalTypes.CTInt (CvalTypes.mk_ikind w sg)
  | STPtr w => CvalTypes.CTPtr w
  | STFloat false => CvalTypes.CTFloat FvalFloat.Single
  | STFloat true => CvalTypes.CTFloat FvalFloat.Double
  end.

Definition ov_strengthen_v (le : bool) (st : scalar_type) (cv : CvalTypes.cval) (o : offsm_or_top) : CvalTypes.cval :=
  let w := scalar_bits st in
  let ty := scalar_to_ctype st in
  let cv' := CvalForwardBackward.reinterpret 200 ty cv in
  match o with
  | Top => cv'
  | O m =>
      let vo := ov_basic_find le 0 w m in
      let cv_o := CvalForwardBackward.reinterpret 200 ty (CvalOffsetmapBridge.cval_of_vou vo) in
      CvalLattice.cv_narrow cv' cv_o
  end.

Record prod_val : Type := mk_prod {
  pv_cval : CvalTypes.cval;
  pv_offsm : offsm_or_top
}.

Definition ov_reduced_unop (le : bool) (st : scalar_type) (op : bw_unop) (p : prod_val) : prod_val :=
  match op with
  | BwBNot =>
      let o1 := ov_to_offsm st (pv_cval p) (pv_offsm p) in
      let o2 := ov_forward_unop BwBNot o1 in
      let cv2 := CvalForwardBackward.forward_unop 200 CvalTypes.UBNot (scalar_to_ctype st) (pv_cval p) in
      mk_prod (ov_strengthen_v le st cv2 o2) o2
  | _ => p
  end.

Definition cval_project_int (cv : CvalTypes.cval) : option Z :=
  match cv with
  | CvalTypes.CVTop _ _ => None
  | CvalTypes.CVMap m =>
      match CvalTypes.map_lookup CvalTypes.base_null m with
      | Some (CvalTypes.ISet [sh]) => Some sh
      | Some (CvalTypes.ITop it) =>
          match IvalSpec.min it, IvalSpec.max it with
          | Some a, Some b => if Z.eqb a b then Some a else None
          | _, _ => None
          end
      | _ => None
      end
  end.

Definition ov_reduced_binop (le : bool) (st : scalar_type) (op : bw_binop) (p1 p2 : prod_val)
  (cv_res : CvalTypes.cval) : prod_val :=
  match op with
  | BwBAnd | BwBOr | BwBXor =>
      let o1 := ov_to_offsm st (pv_cval p1) (pv_offsm p1) in
      let o2 := ov_to_offsm st (pv_cval p2) (pv_offsm p2) in
      let ores := ov_forward_binop le op o1 o2 in
      mk_prod (ov_strengthen_v le st cv_res ores) ores
  | BwShiftlt | BwShiftrt =>
      let dir := match op with BwShiftlt => SLeft | _ => SRight end in
      let signed := match st with STInt _ s => s | _ => false end in
      let w := scalar_bits st in
      match cval_project_int (pv_cval p2) with
      | Some sh =>
          match ov_to_offsm st (pv_cval p1) (pv_offsm p1) with
          | Top => mk_prod cv_res Top
          | O m1 =>
              let ores := O (ov_shift le w signed m1 dir sh) in
              mk_prod (ov_strengthen_v le st cv_res ores) ores
          end
      | None => mk_prod cv_res Top
      end
  | _ => mk_prod cv_res Top
  end.

Definition ov_reduced_cast (le : bool) (src_t dst_t : scalar_type) (p : prod_val)
  (cv_res : CvalTypes.cval) : prod_val :=
  let o1 := ov_to_offsm src_t (pv_cval p) (pv_offsm p) in
  let ores := ov_forward_cast le src_t dst_t o1 in
  mk_prod (ov_strengthen_v le dst_t cv_res ores) ores.

Definition ov_float32_bits_to_offsm (bits : Z) : offsm_or_top :=
  O (ov_inject 32 (vou_singleton (IvalSpec.z_cast 32 false bits))).

Definition ov_float64_bits_to_offsm (bits : Z) : offsm_or_top :=
  O (ov_inject 64 (vou_singleton (IvalSpec.z_cast 64 false bits))).

Lemma gamma_v_endian_Z_eq : forall le w v z,
  0 < w -> 0 <= z < Z.pow 2 w ->
  gamma_v le w v (cw_of_Z_endian le w z) ->
  exists z', gamma_vou_val v (CV_int z') /\ Z.modulo z' (Z.pow 2 w) = z.
Proof.
  intros le w [fl [| | lo hi r md |]] z Hw Hz Hg.
  - exfalso. specialize (Hg 0 ltac:(lia)). unfold cw_of_Z_endian in Hg. simpl in Hg. exact Hg.
  - exists 0. split; [reflexivity |].
    symmetry. apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
    + specialize (Hg (bit_pos le w i) (bit_pos_range le w i ltac:(lia))).
      unfold cw_of_Z_endian in Hg. rewrite bit_pos_involutive in Hg by lia.
      simpl in Hg. rewrite Hg, Z.bits_0. reflexivity.
    + rewrite Z.bits_0. apply testbit_high_zero_nonneg with w; [lia | exact Hz | exact Hge].
  - destruct Hg as [n [Hn Hb]]. exists n. split; [exact Hn |].
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
    + rewrite Z.mod_pow2_bits_low by lia.
      specialize (Hb (bit_pos le w i) (bit_pos_range le w i ltac:(lia))).
      unfold cw_of_Z_endian in Hb. rewrite bit_pos_involutive in Hb by lia.
      simpl in Hb. symmetry; exact Hb.
    + rewrite Z.mod_pow2_bits_high by lia.
      symmetry. apply testbit_high_zero_nonneg with w; [lia | exact Hz | exact Hge].
  - exists z. split; [exact I | apply Z.mod_small; exact Hz].
Qed.

Theorem ov_float32_bits_to_offsm_sound : forall le b f,
  0 <= b < IvalUnified.f32_mod_bits ->
  IvalUnified.flt32_of_bits b = f ->
  wf_offsm_val 32 (ov_float32_bits_to_offsm b) /\
  gamma_offsm_int le 32 false (ov_float32_bits_to_offsm b) b /\
  CvalTypes.gamma_cval
    (CvalForwardBackward.reinterpret 200 (CvalTypes.CTFloat FvalFloat.Single)
       (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 32 (ov_inject 32 (vou_singleton (IvalSpec.z_cast 32 false b))))))
    (CvalTypes.CCFloat32 f).
Proof.
  intros le b f Hbd Hfb.
  assert (Hcast : IvalSpec.z_cast 32 false b = b) by (unfold IvalSpec.z_cast; apply Z.mod_small; exact Hbd).
  unfold ov_float32_bits_to_offsm. rewrite Hcast.
  split; [split; [lia | split; [apply ov_inject_wf, vou_singleton_wf | apply ov_inject_size; lia]] |].
  split.
  - unfold gamma_offsm_int. split; [lia |]. split; [change (Z.pow 2 32) with IvalUnified.f32_mod_bits; exact Hbd |].
    unfold gamma_offsm_val. apply ov_inject_sound; [apply vou_singleton_wf | lia |].
    apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
    exists b. split; [apply gamma_ival_in_singleton; reflexivity | intros k Hk; reflexivity].
  - assert (Hinj_g : gamma_offsetmap le (ov_inject 32 (vou_singleton b)) (cw_of_Z_endian le 32 b)).
    { eapply gamma_offsetmap_ext_bounds.
      1: apply ov_inject_wf, vou_singleton_wf.
      1: apply ov_inject_size; lia.
      2: apply (ov_inject_sound le 32 (vou_singleton b) (cw_of_Z_endian le 32 b)); [apply vou_singleton_wf | lia | apply mk_v_int_gamma_v; [apply wf_ival_in_singleton | exists b; split; [apply gamma_ival_in_singleton; reflexivity | intros k Hk; reflexivity]]].
      intros p Hp. cbv beta. replace ((0 <=? p) && (p <? 32)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity. }
    pose proof (ov_basic_find_sound le 0 32 _ (cw_of_Z_endian le 32 b)
                  (ov_inject_wf 32 _ (vou_singleton_wf b)) ltac:(lia) ltac:(lia) ltac:(rewrite ov_inject_size; lia) Hinj_g) as Hgf.
    assert (Hgf' : gamma_v le 32 (ov_basic_find le 0 32 (ov_inject 32 (vou_singleton b))) (cw_of_Z_endian le 32 b)).
    { eapply gamma_v_eq_on; [| exact Hgf]. intros k Hk. unfold mem_read_slice. rewrite Z.add_0_l. reflexivity. }
    destruct (gamma_v_endian_Z_eq le 32 _ b ltac:(lia) (ltac:(change (Z.pow 2 32) with IvalUnified.f32_mod_bits; exact Hbd)) Hgf')
      as [z' [Hz' Hmod]].
    assert (Hcval : CvalTypes.gamma_cval (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 32 (ov_inject 32 (vou_singleton b)))) (CvalTypes.CCInt z'))
      by (apply CvalOffsetmapBridge.cval_of_vou_sound_int; exact Hz').
    pose proof (CvalForwardBackward.reinterpret_sound_int_to_f32 200 _ z'
                  (CvalOffsetmapBridge.cval_of_vou_wf 200 _ ltac:(lia) (ov_basic_find_wf le 0 32 _ (ov_inject_wf 32 _ (vou_singleton_wf b))))
                  Hcval) as Hflt.
    replace (IvalSpec.z_cast 32 false z') with b in Hflt by (unfold IvalSpec.z_cast; symmetry; exact Hmod).
    rewrite Hfb in Hflt. exact Hflt.
Qed.

Theorem ov_float64_bits_to_offsm_sound : forall le b f,
  0 <= b < IvalUnified.f64_mod_bits ->
  IvalUnified.flt64_of_bits b = f ->
  wf_offsm_val 64 (ov_float64_bits_to_offsm b) /\
  gamma_offsm_int le 64 false (ov_float64_bits_to_offsm b) b /\
  CvalTypes.gamma_cval
    (CvalForwardBackward.reinterpret 200 (CvalTypes.CTFloat FvalFloat.Double)
       (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 64 (ov_inject 64 (vou_singleton (IvalSpec.z_cast 64 false b))))))
    (CvalTypes.CCFloat64 f).
Proof.
  intros le b f Hbd Hfb.
  assert (Hcast : IvalSpec.z_cast 64 false b = b) by (unfold IvalSpec.z_cast; apply Z.mod_small; exact Hbd).
  unfold ov_float64_bits_to_offsm. rewrite Hcast.
  split; [split; [lia | split; [apply ov_inject_wf, vou_singleton_wf | apply ov_inject_size; lia]] |].
  split.
  - unfold gamma_offsm_int. split; [lia |]. split; [change (Z.pow 2 64) with IvalUnified.f64_mod_bits; exact Hbd |].
    unfold gamma_offsm_val. apply ov_inject_sound; [apply vou_singleton_wf | lia |].
    apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
    exists b. split; [apply gamma_ival_in_singleton; reflexivity | intros k Hk; reflexivity].
  - assert (Hinj_g : gamma_offsetmap le (ov_inject 64 (vou_singleton b)) (cw_of_Z_endian le 64 b)).
    { eapply gamma_offsetmap_ext_bounds.
      1: apply ov_inject_wf, vou_singleton_wf.
      1: apply ov_inject_size; lia.
      2: apply (ov_inject_sound le 64 (vou_singleton b) (cw_of_Z_endian le 64 b)); [apply vou_singleton_wf | lia | apply mk_v_int_gamma_v; [apply wf_ival_in_singleton | exists b; split; [apply gamma_ival_in_singleton; reflexivity | intros k Hk; reflexivity]]].
      intros p Hp. cbv beta. replace ((0 <=? p) && (p <? 64)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity. }
    pose proof (ov_basic_find_sound le 0 64 _ (cw_of_Z_endian le 64 b)
                  (ov_inject_wf 64 _ (vou_singleton_wf b)) ltac:(lia) ltac:(lia) ltac:(rewrite ov_inject_size; lia) Hinj_g) as Hgf.
    assert (Hgf' : gamma_v le 64 (ov_basic_find le 0 64 (ov_inject 64 (vou_singleton b))) (cw_of_Z_endian le 64 b)).
    { eapply gamma_v_eq_on; [| exact Hgf]. intros k Hk. unfold mem_read_slice. rewrite Z.add_0_l. reflexivity. }
    destruct (gamma_v_endian_Z_eq le 64 _ b ltac:(lia) (ltac:(change (Z.pow 2 64) with IvalUnified.f64_mod_bits; exact Hbd)) Hgf')
      as [z' [Hz' Hmod]].
    assert (Hcval : CvalTypes.gamma_cval (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 64 (ov_inject 64 (vou_singleton b)))) (CvalTypes.CCInt z'))
      by (apply CvalOffsetmapBridge.cval_of_vou_sound_int; exact Hz').
    pose proof (CvalForwardBackward.reinterpret_sound_int_to_f64 200 _ z'
                  (CvalOffsetmapBridge.cval_of_vou_wf 200 _ ltac:(lia) (ov_basic_find_wf le 0 64 _ (ov_inject_wf 64 _ (vou_singleton_wf b))))
                  Hcval) as Hflt.
    replace (IvalSpec.z_cast 64 false z') with b in Hflt by (unfold IvalSpec.z_cast; symmetry; exact Hmod).
    rewrite Hfb in Hflt. exact Hflt.
Qed.

Lemma ov_reinterpret_sound_int : forall sc w sg cv z,
  0 < sc -> 0 < w ->
  CvalTypes.wf_cval sc cv ->
  CvalTypes.gamma_cval cv (CvalTypes.CCInt z) ->
  CvalTypes.gamma_cval
    (CvalForwardBackward.reinterpret sc (CvalTypes.CTInt (CvalTypes.mk_ikind w sg)) cv)
    (CvalTypes.CCInt (IvalSpec.z_cast w sg z)).
Proof.
  intros sc w sg cv z Hsc Hw Hwf Hgc.
  destruct cv as [bs org | [| p rest]].
  - exact Logic.I.
  - contradiction.
  - unfold CvalTypes.gamma_cval in Hgc. cbv beta iota in Hgc.
    unfold CvalForwardBackward.reinterpret. cbv beta iota.
    cbn [CvalTypes.ik_signed CvalTypes.ik_size].
    destruct (Z.leb_spec w 0); [lia |]. cbv beta iota.
    destruct (CvalTypes.map_lookup CvalTypes.base_null (p :: rest)) as [iv |] eqn:Hlk; [| contradiction].
    assert (Hiv_wf : CvalTypes.wf_ival sc iv).
    { destruct Hwf as [Hsort Hvals].
      apply CvalTypes.map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hvals.
      exact (proj1 (proj2 (Hvals (CvalTypes.base_null, iv) Hlk))). }
    assert (Hiv_g : CvalTypes.gamma_ival_int iv z) by exact Hgc.
    assert (Hres : CvalTypes.gamma_ival_int
                     (IvalUnified.iv_reinterpret_as_int sc sg w iv)
                     (IvalSpec.z_cast w sg z)).
    { destruct iv as [s | fv | fv | t].
      - cbn [IvalUnified.iv_reinterpret_as_int].
        apply IvalUnified.iv_cast_int_to_int_sound; [exact Hiv_wf | lia | exact Hiv_g].
      - exfalso. exact Hiv_g.
      - exfalso. exact Hiv_g.
      - cbn [IvalUnified.iv_reinterpret_as_int].
        apply IvalUnified.iv_cast_int_to_int_sound; [exact Hiv_wf | lia | exact Hiv_g]. }
    destruct (CvalSpec.ival_is_bottom_b (IvalUnified.iv_reinterpret_as_int sc sg w iv)) eqn:Hbot;
      cbv beta iota.
    + destruct (IvalUnified.iv_reinterpret_as_int sc sg w iv) as [[| ? ?] | ? | ? | ?];
        simpl in Hbot; try discriminate.
      exfalso. exact Hres.
    + unfold CvalTypes.gamma_cval. cbv beta iota.
      rewrite CvalSpec.cv_map_insert_lookup by exact (proj1 Hwf).
      rewrite Z.eqb_refl.
      exact Hres.
Qed.

Theorem ov_strengthen_v_sound_int : forall le w sg cv o z,
  0 < w -> wf_offsm_val w o ->
  CvalTypes.wf_cval 200 cv ->
  CvalTypes.gamma_cval cv (CvalTypes.CCInt z) ->
  gamma_offsm_int le w sg o z ->
  CvalTypes.gamma_cval (ov_strengthen_v le (STInt w sg) cv o) (CvalTypes.CCInt z).
Proof.
  intros le w sg cv [m |] z Hw Hwo Hwc Hgc (H0 & Hrng & Hgo);
    unfold ov_strengthen_v; simpl.
  - apply (CvalLattice.cv_narrow_sound 200).
    + apply CvalForwardBackward.reinterpret_wf; [lia | exact Hwc].
    + apply CvalForwardBackward.reinterpret_wf; [lia | apply CvalOffsetmapBridge.cval_of_vou_wf; [lia | apply ov_basic_find_wf; exact (proj1 (proj2 Hwo))]].
    + pose proof (ov_reinterpret_sound_int 200 w sg cv z ltac:(lia) Hw Hwc Hgc) as Hr.
      replace (IvalSpec.z_cast w sg z) with z in Hr.
      2: { unfold IvalSpec.z_cast. destruct sg; simpl in *.
           - assert (Hzr : 0 <= z + Z.pow 2 (w - 1) < Z.pow 2 w).
             { replace (Z.pow 2 w) with (2 * Z.pow 2 (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). lia. }
             rewrite Z.mod_small by exact Hzr. lia.
           - symmetry. apply Z.mod_small. lia. }
      exact Hr.
    + assert (Hbf : gamma_v le w (ov_basic_find le 0 w m) (cw_of_Z_endian le w (z mod Z.pow 2 w))).
      { eapply gamma_v_eq_on with (cw1 := mem_read_slice (fun k => if (0 <=? k) && (k <? w) then cw_of_Z_endian le w z k else CB_bit false) 0).
        - intros k Hk. unfold mem_read_slice, cw_of_Z_endian. rewrite Z.add_0_l.
          replace ((0 <=? k) && (k <? w)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          rewrite Z.mod_pow2_bits_low by (apply bit_pos_range; exact Hk). reflexivity.
        - apply ov_basic_find_sound; [exact (proj1 (proj2 Hwo)) | exact Hw | lia | rewrite (proj2 (proj2 Hwo)); lia | exact Hgo]. }
      destruct (gamma_v_endian_Z_eq le w _ (z mod Z.pow 2 w) Hw
                  (Z.mod_pos_bound z (Z.pow 2 w) (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia))) Hbf)
        as [z' [Hz' Hmod]].
      assert (Hcval' : CvalTypes.gamma_cval (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 w m)) (CvalTypes.CCInt z'))
        by (apply CvalOffsetmapBridge.cval_of_vou_sound_int; exact Hz').
      pose proof (ov_reinterpret_sound_int 200 w sg
                    (CvalOffsetmapBridge.cval_of_vou (ov_basic_find le 0 w m)) z' ltac:(lia) Hw
                    (CvalOffsetmapBridge.cval_of_vou_wf 200 _ ltac:(lia) (ov_basic_find_wf le 0 w m (proj1 (proj2 Hwo))))
                    Hcval') as Hr2.
      assert (Hcast_eq : IvalSpec.z_cast w sg z' = z).
      { unfold IvalSpec.z_cast.
        destruct sg; simpl in *.
        - rewrite <- Zplus_mod_idemp_l, Hmod, Zplus_mod_idemp_l.
          assert (Hz_range : 0 <= z + Z.pow 2 (w - 1) < Z.pow 2 w).
          { replace (Z.pow 2 w) with (2 * Z.pow 2 (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). lia. }
          rewrite Z.mod_small by exact Hz_range. lia.
        - rewrite Hmod. apply Z.mod_small; lia. }
      rewrite Hcast_eq in Hr2. exact Hr2.
  - pose proof (ov_reinterpret_sound_int 200 w sg cv z ltac:(lia) Hw Hwc Hgc) as Hr.
    replace (IvalSpec.z_cast w sg z) with z in Hr.
    2: { unfold IvalSpec.z_cast. destruct sg; simpl in *.
         - assert (Hzr : 0 <= z + Z.pow 2 (w - 1) < Z.pow 2 w).
           { replace (Z.pow 2 w) with (2 * Z.pow 2 (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). lia. }
           rewrite Z.mod_small by exact Hzr. lia.
         - symmetry. apply Z.mod_small. lia. }
    exact Hr.
Qed.

(** ========================================================================= *)
(** Section 9: Faithful [_upstream] bug models for [NegativeWitnesses.v]      *)
(** ========================================================================= *)

Definition ov_merge_split_rem_upstream (e1 b1 r2 _s2 : Z) : Z :=
  (e1 - (b1 + 1)) + r2.

Definition ov_read_bit_upstream (le : bool) (m : offsetmap) (bit : Z) : bit_info :=
  let v := ov_basic_find le bit 1 m in
  match vou_val v with
  | VBot => BitZero
  | VZero => BitZero
  | VInt lo hi rem modu =>
      let iv := IRange lo hi rem modu in
      match ival_in_has_zero iv, ival_in_has_nonzero iv with
      | true, true => BitZeroOne
      | true, false => BitZero
      | false, true => BitOne
      | false, false => BitZero
      end
  | VTop => BitZeroOne
  end.

Definition ov_signed_default_upstream (le : bool) (size size_offsm : Z) (m : offsetmap) : offsetmap :=
  let sb := ov_sign_bit le size_offsm m in
  om_create size (mk_vou (mk_v_flags true false) (vou_val sb)) 1.

Definition ov_bnot_float_upstream (is_float_slice : bool) (m : offsetmap) : option offsetmap :=
  if is_float_slice then None else Some (ov_bnot m).

Definition ov_merge_mismatch_upstream (le : bool) (op : bw_binop) (m1 m2 : offsetmap) : option offsetmap :=
  if om_size m1 =? om_size m2 then
    match op with
    | BwBAnd => ov_bitwise_and le m1 m2
    | BwBOr  => ov_bitwise_or  le m1 m2
    | BwBXor => ov_bitwise_xor le m1 m2
    | _ => None
    end
  else None.

Definition ov_reduced_shift_upstream (le : bool) (st : scalar_type) (op : bw_binop)
  (p1 p2 : prod_val) (cv_res : CvalTypes.cval) : prod_val :=
  match op with
  | BwShiftlt | BwShiftrt =>
      let dir := match op with BwShiftlt => SLeft | _ => SRight end in
      let signed := match st with STInt _ s => s | _ => false end in
      let w := scalar_bits st in
      match cval_project_int (pv_cval p2) with
      | Some sh =>
          match ov_to_offsm st (pv_cval p1) (pv_offsm p1) with
          | Top => mk_prod cv_res Top
          | O m1 => mk_prod cv_res (O (ov_shift le w signed m1 dir sh))
          end
      | None => mk_prod cv_res Top
      end
  | _ => ov_reduced_binop le st op p1 p2 cv_res
  end.
