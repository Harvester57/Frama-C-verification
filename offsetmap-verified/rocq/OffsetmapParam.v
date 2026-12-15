From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset IntIntervalsExt.
Import ListNotations.
Open Scope Z_scope.

(** Option B Parametric Verified Slice/Node Algebra for Frama-C [Offsetmap.Make(V)].

    Polymorphic in abstract value type [V : Type] over an explicit [v_ops V]
    operations record (and direct lightweight callbacks for hot-path helpers),
    designed to plug directly into Frama-C's hash-consed relative-offset trees
    and [Binary_cache] without flattening trees to O(N) lists. *)

(** ========================================================================= *)
(** 1. Parametric Value Operations & Semantic Laws                            *)
(** ========================================================================= *)

Record v_ops (V : Type) : Type := mk_v_ops {
  vop_equal                : V -> V -> bool;
  vop_is_isotropic         : V -> bool;
  vop_cardinal_zero_or_one : V -> bool;
  vop_is_included          : V -> V -> bool;
  vop_join                 : V -> V -> V;
  vop_topify               : V -> V;
  vop_anisotropic_cast     : Z -> V -> V;
  vop_extract_bits         : Z -> Z -> Z -> V -> V;
  vop_shift_bits           : Z -> Z -> V -> V;
  vop_merge_distinct_bits  : bool -> V -> V -> V;
  vop_merge_neutral        : V
}.

Arguments mk_v_ops {V}.
Arguments vop_equal {V}.
Arguments vop_is_isotropic {V}.
Arguments vop_cardinal_zero_or_one {V}.
Arguments vop_is_included {V}.
Arguments vop_join {V}.
Arguments vop_topify {V}.
Arguments vop_anisotropic_cast {V}.
Arguments vop_extract_bits {V}.
Arguments vop_shift_bits {V}.
Arguments vop_merge_distinct_bits {V}.
Arguments vop_merge_neutral {V}.

(** Endianness bit-index helpers matching [offsetmap.ml:1028-1050]. *)

Definition om_extract_bits_bounds (le : bool) (start stop modu : Z) : Z * Z :=
  if le then (start, stop)
  else (modu - 1 - stop, modu - 1 - start).

Definition om_merge_bits_offset (le : bool) (offset length total_length : Z) : Z :=
  if le then offset
  else total_length - offset - length.

Lemma om_extract_bits_bounds_range : forall le start stop modu a b,
  0 <= start -> start <= stop -> stop < modu ->
  om_extract_bits_bounds le start stop modu = (a, b) ->
  0 <= a /\ a <= b /\ b < modu /\ b - a + 1 = stop - start + 1.
Proof.
  intros [] start stop modu a b Hs Hss Hm Heq; unfold om_extract_bits_bounds in Heq;
    inversion Heq; subst; lia.
Qed.

Lemma om_merge_bits_offset_range : forall le offset length total_length,
  0 <= offset -> 0 < length -> offset + length <= total_length ->
  0 <= om_merge_bits_offset le offset length total_length /\
  om_merge_bits_offset le offset length total_length + length <= total_length.
Proof.
  intros [] offset length total_length Ho Hl Htot; unfold om_merge_bits_offset; lia.
Qed.

(** Parametric value semantics record (Prop-only, completely erased at extraction). *)

Record v_sem (V : Type) : Type := mk_v_sem {
  vs_wf           : V -> Prop;
  vs_gamma_bit    : V -> cbit -> Prop;
  vs_gamma        : bool -> Z -> V -> cword -> Prop;
  vs_gamma_out    : bool -> bool -> Z -> V -> cword -> Prop;
  vs_gamma_masked : bool -> bool -> Z -> (Z -> bool) -> V -> cword -> Prop
}.

Arguments mk_v_sem {V}.
Arguments vs_wf {V}.
Arguments vs_gamma_bit {V}.
Arguments vs_gamma {V}.
Arguments vs_gamma_out {V}.
Arguments vs_gamma_masked {V}.

Definition mask_or_range (P : Z -> bool) (a b : Z) : Z -> bool :=
  fun k => P k || ((a <=? k) && (k <=? b)).

Record v_sem_laws {V : Type} (ops : v_ops V) (sem : v_sem V) : Prop := mk_v_sem_laws {
  vsl_gamma_eq_on : forall le w v cw1 cw2,
    cword_eq_on w cw1 cw2 -> vs_gamma sem le w v cw1 -> vs_gamma sem le w v cw2;
  vsl_gamma_out_eq_on : forall cb le w v cw1 cw2,
    cword_eq_on w cw1 cw2 -> vs_gamma_out sem cb le w v cw1 -> vs_gamma_out sem cb le w v cw2;
  vsl_gamma_masked_eq_on : forall cb le w P1 P2 v cw1 cw2,
    (forall k, 0 <= k < w -> P1 k = P2 k) ->
    cword_eq_on w cw1 cw2 ->
    vs_gamma_masked sem cb le w P1 v cw1 ->
    vs_gamma_masked sem cb le w P2 v cw2;
  vsl_equal : forall v1 v2,
    vop_equal ops v1 v2 = true ->
    forall le w cw, vs_gamma sem le w v1 cw <-> vs_gamma sem le w v2 cw;
  vsl_isotropic : forall v,
    vop_is_isotropic ops v = true ->
    forall le w cw, vs_gamma sem le w v cw <-> (forall k, 0 <= k < w -> vs_gamma_bit sem v (cw k));
  vsl_gamma_implies_bits : forall le w v cw k,
    vs_gamma sem le w v cw -> 0 <= k < w -> vs_gamma_bit sem v (cw k);
  vsl_card01 : forall v le w cw1 cw2,
    vs_wf sem v -> 0 < w ->
    vop_cardinal_zero_or_one ops v = true ->
    vs_gamma sem le w v cw1 -> vs_gamma sem le w v cw2 ->
    cword_eq_on w cw1 cw2;
  vsl_incl_refl : forall v,
    vs_wf sem v -> vop_is_included ops v v = true;
  vsl_incl_trans : forall v1 v2 v3,
    vs_wf sem v1 -> vs_wf sem v2 -> vs_wf sem v3 ->
    vop_is_included ops v1 v2 = true ->
    vop_is_included ops v2 v3 = true ->
    vop_is_included ops v1 v3 = true;
  vsl_incl_sound : forall le w v1 v2 cw,
    vs_wf sem v1 -> vs_wf sem v2 -> 0 < w ->
    vop_is_included ops v1 v2 = true ->
    vs_gamma sem le w v1 cw -> vs_gamma sem le w v2 cw;
  vsl_join_wf : forall v1 v2,
    vs_wf sem v1 -> vs_wf sem v2 -> vs_wf sem (vop_join ops v1 v2);
  vsl_join_sound_l : forall le w v1 v2 cw,
    vs_wf sem v1 -> vs_wf sem v2 -> 0 < w ->
    vs_gamma sem le w v1 cw -> vs_gamma sem le w (vop_join ops v1 v2) cw;
  vsl_join_sound_r : forall le w v1 v2 cw,
    vs_wf sem v1 -> vs_wf sem v2 -> 0 < w ->
    vs_gamma sem le w v2 cw -> vs_gamma sem le w (vop_join ops v1 v2) cw;
  vsl_topify_wf : forall v,
    vs_wf sem v -> vs_wf sem (vop_topify ops v);
  vsl_topify_iso : forall v,
    vop_is_isotropic ops (vop_topify ops v) = true;
  vsl_topify_sound : forall le w v cw,
    vs_gamma sem le w v cw -> vs_gamma sem le w (vop_topify ops v) cw;
  vsl_aniso_wf : forall sz v,
    vs_wf sem v -> vs_wf sem (vop_anisotropic_cast ops sz v);
  vsl_aniso_sound : forall le sz v cw,
    vs_gamma sem le sz v cw -> vs_gamma sem le sz (vop_anisotropic_cast ops sz v) cw;
  vsl_neutral_wf : vs_wf sem (vop_merge_neutral ops);
  vsl_neutral_masked : forall cb le w,
    vs_gamma_masked sem cb le w (fun _ => false) (vop_merge_neutral ops) cword_zero;
  vsl_masked_full : forall cb le w P v cw,
    (forall k, 0 <= k < w -> P k = true) ->
    vs_gamma_masked sem cb le w P v cw ->
    vs_gamma_out sem cb le w v cw;
  vsl_stitch_iso_wf : forall cb le a len w v acc,
    vs_wf sem v -> vs_wf sem acc ->
    vop_is_isotropic ops v = true ->
    0 <= a -> 0 < len -> a + len <= w ->
    vs_wf sem (vop_merge_distinct_bits ops cb
                 (vop_shift_bits ops (om_merge_bits_offset le a len w) len v) acc);
  vsl_stitch_iso_sound : forall cb le a b w P v acc cw_acc cw_src,
    vs_wf sem v -> vs_wf sem acc ->
    vop_is_isotropic ops v = true ->
    0 <= a -> a <= b -> b < w ->
    (forall k, a <= k <= b -> P k = false) ->
    vs_gamma_masked sem cb le w P acc cw_acc ->
    (forall j, 0 <= j < b - a + 1 -> vs_gamma_bit sem v (cw_src j)) ->
    vs_gamma_masked sem cb le w (mask_or_range P a b)
      (vop_merge_distinct_bits ops cb
         (vop_shift_bits ops (om_merge_bits_offset le a (b - a + 1) w) (b - a + 1) v) acc)
      (cword_merge cw_acc (cword_place a b cw_src));
  vsl_stitch_step_wf : forall cb le a start stop modu w v acc,
    vs_wf sem v -> vs_wf sem acc ->
    0 <= start -> start <= stop -> stop < modu ->
    0 <= a -> a + (stop - start + 1) <= w ->
    let '(es, ee) := om_extract_bits_bounds le start stop modu in
    let len := stop - start + 1 in
    vs_wf sem (vop_merge_distinct_bits ops cb
                 (vop_shift_bits ops (om_merge_bits_offset le a len w) len
                    (vop_extract_bits ops es ee modu v)) acc);
  vsl_stitch_step_sound : forall cb le a start stop modu w P v acc cw_acc cw_word,
    vs_wf sem v -> vs_wf sem acc ->
    0 <= start -> start <= stop -> stop < modu ->
    0 <= a -> a + (stop - start + 1) <= w ->
    (forall k, a <= k <= a + (stop - start) -> P k = false) ->
    vs_gamma_masked sem cb le w P acc cw_acc ->
    vs_gamma sem le modu v cw_word ->
    let '(es, ee) := om_extract_bits_bounds le start stop modu in
    let len := stop - start + 1 in
    vs_gamma_masked sem cb le w (mask_or_range P a (a + stop - start))
      (vop_merge_distinct_bits ops cb
         (vop_shift_bits ops (om_merge_bits_offset le a len w) len
            (vop_extract_bits ops es ee modu v)) acc)
      (cword_merge cw_acc (cword_place a (a + stop - start) (cword_slice cw_word start)))
}.

(** Periodic span concretization for a single Offsetmap node covering
    [[lo .. hi]] with relative alignment [rel], period [modu], and value [v]. *)

Definition wf_param_span {V : Type} (sem : v_sem V) (lo hi rel modu : Z) (v : V) : Prop :=
  lo <= hi /\ 0 < modu /\ 0 <= rel < modu /\ vs_wf sem v.

Definition gamma_param_span {V : Type} (sem : v_sem V) (le : bool)
  (lo hi rel modu : Z) (v : V) (M : mem) : Prop :=
  let ar := (lo + rel) mod modu in
  forall w0,
    w0 mod modu = ar ->
    w0 + modu - 1 >= lo ->
    w0 <= hi ->
    exists cw,
      vs_gamma sem le modu v cw /\
      forall p, Z.max lo w0 <= p <= Z.min hi (w0 + modu - 1) -> M p = cw (p - w0).

Lemma gamma_param_span_ext : forall V (sem : v_sem V) le lo hi rel modu v M1 M2,
  (forall p, lo <= p <= hi -> M1 p = M2 p) ->
  gamma_param_span sem le lo hi rel modu v M1 ->
  gamma_param_span sem le lo hi rel modu v M2.
Proof.
  intros V sem le lo hi rel modu v M1 M2 Hext H w0 Hmod Hge Hle.
  destruct (H w0 Hmod Hge Hle) as [cw [Hcw Heq]].
  exists cw. split; [exact Hcw |].
  intros p Hp. rewrite <- Hext by lia. apply Heq; exact Hp.
Qed.

Lemma gamma_param_span_bit : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le lo hi rel modu v M p,
    wf_param_span sem lo hi rel modu v ->
    gamma_param_span sem le lo hi rel modu v M ->
    lo <= p <= hi ->
    vs_gamma_bit sem v (M p).
Proof.
  intros V ops sem Hlaws le lo hi rel modu v M p (Hlh & Hm & Hr & Hwv) Hgs Hp.
  set (ar := (lo + rel) mod modu).
  assert (Har : 0 <= ar < modu) by (apply Z.mod_pos_bound; exact Hm).
  set (w0 := round_down_mod p ar modu).
  assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
  assert (Hw0_gt : p - modu < w0) by (apply round_down_mod_gt; exact Hm).
  assert (Hw0_mod : w0 mod modu = ar) by (apply round_down_mod_mod; assumption).
  destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Heq]].
  rewrite Heq by lia.
  eapply (vsl_gamma_implies_bits ops sem Hlaws); [exact Hcw | lia].
Qed.

Lemma gamma_param_span_iso_iff : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le lo hi rel modu v M,
    wf_param_span sem lo hi rel modu v ->
    vop_is_isotropic ops v = true ->
    (gamma_param_span sem le lo hi rel modu v M <->
     forall p, lo <= p <= hi -> vs_gamma_bit sem v (M p)).
Proof.
  intros V ops sem Hlaws le lo hi rel modu v M Hwf Hiso.
  split.
  - intros Hgs p Hp. eapply gamma_param_span_bit; eassumption.
  - intros Hbits w0 Hmod Hge Hle.
    destruct Hwf as (Hlh & Hm & Hr & Hwv).
    set (p0 := Z.max lo w0).
    assert (Hp0 : lo <= p0 <= hi) by lia.
    set (defb := M p0).
    exists (fun k => if (lo <=? w0 + k) && (w0 + k <=? hi) then M (w0 + k) else defb).
    split.
    + apply (vsl_isotropic ops sem Hlaws v Hiso).
      intros k Hk.
      destruct ((lo <=? w0 + k) && (w0 + k <=? hi)) eqn:Hin.
      * apply andb_true_iff in Hin; destruct Hin as [H1 H2].
        apply Z.leb_le in H1; apply Z.leb_le in H2.
        apply Hbits; lia.
      * apply Hbits; exact Hp0.
    + intros p Hp.
      replace (w0 + (p - w0)) with p by lia.
      replace ((lo <=? p) && (p <=? hi)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      reflexivity.
Qed.

(** ========================================================================= *)
(** 2. Relative alignment, tree ordering, slice params & node merging         *)
(** ========================================================================= *)

(** Mirrors [offsetmap.ml:76-77] [realign ~offset ~new_offset rem modu]. *)
Definition om_realign (offset new_offset rem modu : Z) : Z :=
  if modu <=? 0 then 0
  else ((offset - new_offset) + rem) mod modu.

Theorem om_realign_bound : forall offset new_offset rem modu,
  0 < modu -> 0 <= om_realign offset new_offset rem modu < modu.
Proof.
  intros offset new_offset rem modu Hm.
  unfold om_realign.
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  apply Z.mod_pos_bound; exact Hm.
Qed.

Theorem om_realign_abs_invariant : forall offset new_offset rem modu,
  0 < modu ->
  (new_offset + om_realign offset new_offset rem modu) mod modu =
  (offset + rem) mod modu.
Proof.
  intros offset new_offset rem modu Hm.
  unfold om_realign.
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Z.add_mod by lia.
  rewrite Z.mod_mod by lia.
  rewrite <- Z.add_mod by lia.
  f_equal; lia.
Qed.

Theorem om_realign_bit_pos : forall offset new_offset rem modu p,
  0 < modu ->
  ((p - new_offset) - om_realign offset new_offset rem modu) mod modu =
  ((p - offset) - rem) mod modu.
Proof.
  intros offset new_offset rem modu p Hm.
  unfold om_realign.
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Zminus_mod.
  rewrite Z.mod_mod by lia.
  rewrite <- Zminus_mod.
  f_equal; lia.
Qed.

Theorem om_realign_trans : forall o1 o2 o3 rem modu,
  0 < modu ->
  om_realign o2 o3 (om_realign o1 o2 rem modu) modu =
  om_realign o1 o3 rem modu.
Proof.
  intros o1 o2 o3 rem modu Hm.
  unfold om_realign.
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Z.add_mod by lia.
  rewrite Z.mod_mod by lia.
  rewrite <- Z.add_mod by lia.
  f_equal; lia.
Qed.

Theorem om_realign_self : forall o rem modu,
  0 < modu -> 0 <= rem < modu ->
  om_realign o o rem modu = rem.
Proof.
  intros o rem modu Hm Hr.
  unfold om_realign.
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  replace (o - o + rem) with rem by lia.
  apply Z.mod_small; exact Hr.
Qed.

(** Mirrors [offsetmap.ml:369-376] [is_above min1 max1 min2 max2]. *)
Definition om_is_above (min1 max1 min2 max2 : Z) : bool :=
  if (min1 <=? 0) && (0 <=? max1) then true
  else if (min2 <=? 0) && (0 <=? max2) then false
  else
    let sig1 := Z.lxor (min1 - 1) max1 in
    let sig2 := Z.lxor (min2 - 1) max2 in
    sig2 <? sig1.

Theorem om_is_above_zero_l : forall min1 max1 min2 max2,
  min1 <= 0 <= max1 -> om_is_above min1 max1 min2 max2 = true.
Proof.
  intros min1 max1 min2 max2 H. unfold om_is_above.
  replace ((min1 <=? 0) && (0 <=? max1)) with true
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Theorem om_is_above_zero_r : forall min1 max1 min2 max2,
  ~ (min1 <= 0 <= max1) -> min2 <= 0 <= max2 ->
  om_is_above min1 max1 min2 max2 = false.
Proof.
  intros min1 max1 min2 max2 H1 H2. unfold om_is_above.
  replace ((min1 <=? 0) && (0 <=? max1)) with false.
  2:{ symmetry; apply andb_false_iff.
      destruct (Z_le_gt_dec min1 0); [right; apply Z.leb_gt; lia | left; apply Z.leb_gt; lia]. }
  replace ((min2 <=? 0) && (0 <=? max2)) with true
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma lxor_adjacent_neq : forall a b c,
  a < b -> b < c ->
  Z.lxor a b <> Z.lxor b c.
Proof.
  intros a b c Hab Hbc Heq.
  assert (Hac : a <> c) by lia.
  assert (Heq_ac : Z.lxor a c = 0).
  { (* Wait: if a ^ b = b ^ c then (a ^ b) ^ (b ^ c) = 0, so a ^ c = 0, so a = c! *)
    rewrite <- (Z.lxor_nilpotent (Z.lxor a b)).
    rewrite Heq at 2.
    rewrite Z.lxor_assoc.
    rewrite <- (Z.lxor_assoc b b c).
    rewrite Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
  apply Hac.
  apply Z.bits_inj. intro n.
  destruct (Z_lt_ge_dec n 0) as [Hn | Hn].
  - rewrite !Z.testbit_neg_r by exact Hn. reflexivity.
  - pose proof (f_equal (fun z => Z.testbit z n) Heq_ac) as Hbit.
    cbv beta in Hbit. rewrite Z.lxor_spec, Z.bits_0 in Hbit.
    destruct (Z.testbit a n), (Z.testbit c n); simpl in Hbit; congruence.
Qed.

Theorem om_is_above_adjacent_antisym : forall min1 max1 min2 max2,
  min1 <= max1 -> min2 <= max2 -> max1 + 1 = min2 ->
  om_is_above min1 max1 min2 max2 = negb (om_is_above min2 max2 min1 max1).
Proof.
  intros min1 max1 min2 max2 H1 H2 Hadj.
  unfold om_is_above.
  destruct ((min1 <=? 0) && (0 <=? max1)) eqn:Hz1.
  - apply andb_true_iff in Hz1; destruct Hz1 as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    replace ((min2 <=? 0) && (0 <=? max2)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    reflexivity.
  - destruct ((min2 <=? 0) && (0 <=? max2)) eqn:Hz2; [reflexivity |].
    replace (min2 - 1) with max1 by lia.
    pose proof (lxor_adjacent_neq (min1 - 1) max1 max2 (ltac:(lia)) (ltac:(lia))) as Hneq.
    destruct (Z.lxor max1 max2 <? Z.lxor (min1 - 1) max1) eqn:Hlt1;
    destruct (Z.lxor (min1 - 1) max1 <? Z.lxor max1 max2) eqn:Hlt2;
      try apply Z.ltb_lt in Hlt1; try apply Z.ltb_ge in Hlt1;
      try apply Z.ltb_lt in Hlt2; try apply Z.ltb_ge in Hlt2;
      try reflexivity; lia.
Qed.

(** Node normalization and slice parameter helpers. *)

Definition om_normalize_rem_modu {V : Type} (v_iso : V -> bool) (rem modu : Z) (v : V) : Z * Z :=
  if v_iso v then (0, 1) else (rem, modu).

Theorem om_normalize_rem_modu_spec : forall {V : Type} (v_iso : V -> bool) rem modu (v : V),
  (v_iso v = true -> om_normalize_rem_modu v_iso rem modu v = (0, 1)) /\
  (v_iso v = false -> om_normalize_rem_modu v_iso rem modu v = (rem, modu)).
Proof.
  intros V v_iso rem modu v.
  unfold om_normalize_rem_modu.
  split; intros H; rewrite H; reflexivity.
Qed.

(** Mirrors [offsetmap.ml:1546-1558] [copy_one_node] parameter calculation. *)
Definition om_copy_node_params (node_off node_max node_rem node_modu start size : Z)
  : Z * Z * Z :=
  let cmin := Z.max node_off start - start in
  let cmax := Z.min (start + size - 1) (node_off + node_max) - start in
  let crem :=
    if node_off <? start then om_realign node_off start node_rem node_modu
    else node_rem in
  (cmin, cmax, crem).

Theorem om_copy_node_params_spec : forall node_off node_max node_rem node_modu start size cmin cmax crem,
  0 <= node_max -> 0 < node_modu -> 0 <= node_rem < node_modu ->
  0 < size ->
  node_off <= start + size - 1 ->
  start <= node_off + node_max ->
  om_copy_node_params node_off node_max node_rem node_modu start size = (cmin, cmax, crem) ->
  0 <= cmin /\ cmin <= cmax /\ cmax < size /\
  0 <= crem < node_modu /\
  (start + cmin + crem) mod node_modu = (node_off + node_rem) mod node_modu.
Proof.
  intros node_off node_max node_rem node_modu start size cmin cmax crem
    Hnm Hm Hr Hsz Hov1 Hov2 Heq.
  unfold om_copy_node_params in Heq.
  inversion Heq; subst; clear Heq.
  destruct (node_off <? start) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    pose proof (om_realign_bound node_off start node_rem node_modu Hm).
    pose proof (om_realign_abs_invariant node_off start node_rem node_modu Hm).
    repeat split; try lia.
    replace (start + (Z.max node_off start - start) + om_realign node_off start node_rem node_modu)
       with (start + om_realign node_off start node_rem node_modu) by lia.
    assumption.
  - apply Z.ltb_ge in Hlt.
    repeat split; try lia.
    replace (start + (Z.max node_off start - start) + node_rem)
       with (node_off + node_rem) by lia.
    reflexivity.
Qed.

(** Mirrors [offsetmap.ml:1657-1669] (including issue #7 [new_node_size = write_max - new_offset + 1]). *)
Definition om_subspan_params (offset abs_max node_off node_max : Z) : Z * Z * Z :=
  let new_offset := Z.max offset node_off in
  let write_max := Z.min abs_max (node_off + node_max) in
  let new_node_size := write_max - new_offset + 1 in
  (new_offset, write_max, new_node_size).

Theorem om_subspan_params_spec : forall offset abs_max node_off node_max no wm nsz,
  offset <= abs_max ->
  node_off <= node_off + node_max ->
  offset <= node_off + node_max ->
  node_off <= abs_max ->
  om_subspan_params offset abs_max node_off node_max = (no, wm, nsz) ->
  no = Z.max offset node_off /\
  wm = Z.min abs_max (node_off + node_max) /\
  no <= wm /\
  nsz = wm - no + 1 /\
  0 < nsz.
Proof.
  intros offset abs_max node_off node_max no wm nsz H1 H2 H3 H4 Heq.
  unfold om_subspan_params in Heq. inversion Heq; subst; lia.
Qed.

(** Mirrors [offsetmap.ml:564-572] [are_mergeable_nodes]. *)
Definition om_are_mergeable_nodes {V : Type}
  (v_equal : V -> V -> bool) (v_card01 : V -> bool)
  (left_offset lrem lmodu : Z) (lv : V)
  (right_offset rrem rmodu : Z) (rv : V) : bool :=
  (0 <? lmodu) &&
  v_equal lv rv && Z.eqb lmodu rmodu &&
  Z.eqb (om_realign right_offset left_offset rrem rmodu) lrem &&
  (Z.eqb rrem 0 || v_card01 lv).

Theorem om_are_mergeable_nodes_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le lo mid hi lrem lmodu lv rrem rmodu rv M,
    lo <= mid -> mid <= hi ->
    wf_param_span sem lo (mid - 1) lrem lmodu lv ->
    wf_param_span sem mid hi rrem rmodu rv ->
    om_are_mergeable_nodes (vop_equal ops) (vop_cardinal_zero_or_one ops)
      lo lrem lmodu lv mid rrem rmodu rv = true ->
    (gamma_param_span sem le lo (mid - 1) lrem lmodu lv M /\
     gamma_param_span sem le mid hi rrem rmodu rv M) <->
    gamma_param_span sem le lo hi lrem lmodu lv M.
Proof.
  intros V ops sem Hlaws le lo mid hi lrem lmodu lv rrem rmodu rv M Hlm Hmh Hwfl Hwfr Hmerge.
  unfold om_are_mergeable_nodes in Hmerge.
  rewrite !andb_true_iff in Hmerge.
  destruct Hmerge as ((((Hpos & Heqv) & Hmeq) & Hreq) & Hcut).
  apply Z.eqb_eq in Hmeq; subst rmodu.
  apply Z.eqb_eq in Hreq.
  destruct Hwfl as (Hlh1 & Hm & Hrl & Hwvl).
  destruct Hwfr as (Hlh2 & _ & Hrr & Hwvr).
  assert (Har_eq : (mid + rrem) mod lmodu = (lo + lrem) mod lmodu).
  { rewrite <- Hreq. symmetry. apply om_realign_abs_invariant; exact Hm. }
  split.
  - intros [Hgl Hgr] w0 Hw0 Hge Hle.
    destruct (Z_lt_ge_dec (w0 + lmodu - 1) mid) as [Hleft_only | Hcross_r].
    + (* Entire period lies in [lo .. mid - 1] *)
      destruct (Hgl w0 Hw0 Hge (ltac:(lia))) as [cw [Hcw Heq]].
      exists cw. split; [exact Hcw |].
      intros p Hp. apply Heq; lia.
    + destruct (Z_le_gt_dec mid w0) as [Hright_only | Hstraddle].
      * (* Entire period lies in [mid .. hi] *)
        assert (Hw0_r : w0 mod lmodu = (mid + rrem) mod lmodu) by (rewrite Har_eq; exact Hw0).
        destruct (Hgr w0 Hw0_r (ltac:(lia)) Hle) as [cw [Hcw Heq]].
        exists cw. split; [apply (vsl_equal ops sem Hlaws lv rv Heqv); exact Hcw |].
        intros p Hp. apply Heq; lia.
      * (* Period straddles [mid]: w0 < mid <= w0 + lmodu - 1 *)
        apply orb_true_iff in Hcut. destruct Hcut as [Hr0 | Hc01].
        -- (* Impossible when rrem = 0, since mid mod lmodu = (mid + 0) mod lmodu = w0 mod lmodu *)
           apply Z.eqb_eq in Hr0. subst rrem.
           assert (Hdiv : (mid - w0) mod lmodu = 0).
           { rewrite Zminus_mod, Hw0, <- Har_eq, Z.add_0_r.
             replace (mid mod lmodu - mid mod lmodu) with 0 by lia.
             apply Z.mod_0_l; lia. }
           rewrite Z.mod_small in Hdiv by lia. lia.
        -- (* v is singleton: both halves give the exact same concrete word cw! *)
           assert (Hw0_r : w0 mod lmodu = (mid + rrem) mod lmodu) by (rewrite Har_eq; exact Hw0).
           destruct (Hgl w0 Hw0 Hge (ltac:(lia))) as [cw1 [Hcw1 Heq1]].
           destruct (Hgr w0 Hw0_r (ltac:(lia)) Hle) as [cw2 [Hcw2 Heq2]].
           assert (Hcw2_l : vs_gamma sem le lmodu lv cw2)
             by (apply (vsl_equal ops sem Hlaws lv rv Heqv); exact Hcw2).
           pose proof (vsl_card01 ops sem Hlaws lv le lmodu cw1 cw2 Hwvl Hm Hc01 Hcw1 Hcw2_l) as Hsame.
           exists cw1. split; [exact Hcw1 |].
           intros p Hp.
           destruct (Z_lt_ge_dec p mid) as [Hpl | Hpr].
           ++ apply Heq1; lia.
           ++ rewrite Heq2 by lia. symmetry. apply Hsame; lia.
  - intros Hgb. split.
    + intros w0 Hw0 Hge Hle.
      destruct (Hgb w0 Hw0 Hge (ltac:(lia))) as [cw [Hcw Heq]].
      exists cw. split; [exact Hcw |]. intros p Hp. apply Heq; lia.
    + intros w0 Hw0 Hge Hle.
      rewrite Har_eq in Hw0.
      destruct (Hgb w0 Hw0 (ltac:(lia)) Hle) as [cw [Hcw Heq]].
      exists cw. split; [apply (vsl_equal ops sem Hlaws lv rv Heqv); exact Hcw |].
      intros p Hp. apply Heq; lia.
Qed.

(** ========================================================================= *)
(** 3. Parametric Node Inclusion Step ([is_included_nodes_values])            *)
(** ========================================================================= *)

(** Mirrors [offsetmap.ml:757-771] [is_included_nodes_values].
    Note [r1 = (amin1 + r1rel) mod m1] and [r2 = (amin2 + r2rel) mod m2] are
    absolute remainders in [[0 .. m - 1]]. *)
Definition om_is_included_node_step {V : Type}
  (v_iso : V -> bool) (v_incl : V -> V -> bool)
  (amin1 amax1 r1 m1 : Z) (v1 : V)
  (amin2 amax2 r2 m2 : Z) (v2 : V)
  (mabs_min mabs_max : Z) : bool :=
  if v_iso v1 || v_iso v2 then
    v_incl v1 v2
  else if (m1 <=? 0) || (m2 <=? 0) then
    false
  else
    let max_test :=
      if amax1 <? amax2 then Z.eqb ((mabs_max + 1) mod m1) r1
      else true in
    let ok_min := Z.eqb amin1 amin2 || Z.eqb (mabs_min mod m1) r1 in
    let ok_max := Z.eqb amax1 amax2 || max_test in
    if Z.eqb r1 r2 && Z.eqb m1 m2 && ok_min && ok_max then
      v_incl v1 v2
    else
      false.

Theorem om_is_included_node_step_refl : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall amin amax r m v,
    0 < m -> vs_wf sem v ->
    om_is_included_node_step (vop_is_isotropic ops) (vop_is_included ops)
      amin amax r m v amin amax r m v amin amax = true.
Proof.
  intros V ops sem Hlaws amin amax r m v Hm Hwv.
  unfold om_is_included_node_step.
  destruct (vop_is_isotropic ops v || vop_is_isotropic ops v).
  - apply (vsl_incl_refl ops sem Hlaws); exact Hwv.
  - replace ((m <=? 0) || (m <=? 0)) with false
      by (symmetry; apply orb_false_iff; split; apply Z.leb_gt; lia).
    rewrite !Z.eqb_refl; simpl.
    apply (vsl_incl_refl ops sem Hlaws); exact Hwv.
Qed.

Theorem om_is_included_node_step_trans_same_span : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall amin amax r1 m1 v1 r2 m2 v2 r3 m3 v3,
    0 < m1 -> 0 < m2 -> 0 < m3 ->
    vs_wf sem v1 -> vs_wf sem v2 -> vs_wf sem v3 ->
    (vop_is_isotropic ops v2 = false \/ (r1 = r3 /\ m1 = m3) \/
     vop_is_isotropic ops v1 = true \/ vop_is_isotropic ops v3 = true) ->
    om_is_included_node_step (vop_is_isotropic ops) (vop_is_included ops)
      amin amax r1 m1 v1 amin amax r2 m2 v2 amin amax = true ->
    om_is_included_node_step (vop_is_isotropic ops) (vop_is_included ops)
      amin amax r2 m2 v2 amin amax r3 m3 v3 amin amax = true ->
    om_is_included_node_step (vop_is_isotropic ops) (vop_is_included ops)
      amin amax r1 m1 v1 amin amax r3 m3 v3 amin amax = true.
Proof.
  intros V ops sem Hlaws amin amax r1 m1 v1 r2 m2 v2 r3 m3 v3
    Hm1 Hm2 Hm3 Hw1 Hw2 Hw3 Hcompat H12 H23.
  unfold om_is_included_node_step in *.
  replace (amin =? amin) with true in * by (symmetry; apply Z.eqb_refl).
  replace (amax =? amax) with true in * by (symmetry; apply Z.eqb_refl).
  replace (m1 <=? 0) with false in * by (symmetry; apply Z.leb_gt; lia).
  replace (m2 <=? 0) with false in * by (symmetry; apply Z.leb_gt; lia).
  replace (m3 <=? 0) with false in * by (symmetry; apply Z.leb_gt; lia).
  simpl in *. rewrite !andb_true_r in *.
  assert (Hvi12 : vop_is_included ops v1 v2 = true).
  { destruct (vop_is_isotropic ops v1 || vop_is_isotropic ops v2); [exact H12 |].
    destruct ((r1 =? r2) && (m1 =? m2)); [exact H12 | discriminate]. }
  assert (Hvi23 : vop_is_included ops v2 v3 = true).
  { destruct (vop_is_isotropic ops v2 || vop_is_isotropic ops v3); [exact H23 |].
    destruct ((r2 =? r3) && (m2 =? m3)); [exact H23 | discriminate]. }
  assert (Hvi13 : vop_is_included ops v1 v3 = true)
    by exact (vsl_incl_trans ops sem Hlaws v1 v2 v3 Hw1 Hw2 Hw3 Hvi12 Hvi23).
  destruct (vop_is_isotropic ops v1) eqn:Hi1; [simpl; exact Hvi13 |].
  destruct (vop_is_isotropic ops v3) eqn:Hi3; [simpl; exact Hvi13 |].
  simpl in *.
  destruct Hcompat as [Hi2 | [[-> ->] | [Hc | Hc]]]; try discriminate.
  - rewrite Hi2 in H12, H23; simpl in H12, H23.
    destruct ((r1 =? r2) && (m1 =? m2)) eqn:E12; [| discriminate].
    destruct ((r2 =? r3) && (m2 =? m3)) eqn:E23; [| discriminate].
    apply andb_true_iff in E12; destruct E12 as [Er12 Em12]; apply Z.eqb_eq in Er12; apply Z.eqb_eq in Em12.
    apply andb_true_iff in E23; destruct E23 as [Er23 Em23]; apply Z.eqb_eq in Er23; apply Z.eqb_eq in Em23.
    subst. rewrite !Z.eqb_refl. exact Hvi13.
  - rewrite !Z.eqb_refl. exact Hvi13.
Qed.

Theorem om_is_included_node_step_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall le amin1 amax1 rel1 m1 v1 amin2 amax2 rel2 m2 v2 M,
    wf_param_span sem amin1 amax1 rel1 m1 v1 ->
    wf_param_span sem amin2 amax2 rel2 m2 v2 ->
    let mabs_min := Z.max amin1 amin2 in
    let mabs_max := Z.min amax1 amax2 in
    mabs_min <= mabs_max ->
    om_is_included_node_step (vop_is_isotropic ops) (vop_is_included ops)
      amin1 amax1 ((amin1 + rel1) mod m1) m1 v1
      amin2 amax2 ((amin2 + rel2) mod m2) m2 v2
      mabs_min mabs_max = true ->
    gamma_param_span sem le amin1 amax1 rel1 m1 v1 M ->
    gamma_param_span sem le mabs_min mabs_max (om_realign amin2 mabs_min rel2 m2) m2 v2 M.
Proof.
  intros V ops sem Hlaws le amin1 amax1 rel1 m1 v1 amin2 amax2 rel2 m2 v2 M
    Hw1 Hw2 mabs_min mabs_max Hov Hstep Hg1.
  destruct Hw1 as (Hlh1 & Hm1 & Hr1 & Hwv1).
  destruct Hw2 as (Hlh2 & Hm2 & Hr2 & Hwv2).
  unfold om_is_included_node_step in Hstep.
  destruct (vop_is_isotropic ops v1) eqn:Hi1.
  - simpl in Hstep.
    assert (Hbits1 : forall p, amin1 <= p <= amax1 -> vs_gamma_bit sem v1 (M p)).
    { intros p Hp. exact (gamma_param_span_bit V ops sem Hlaws le amin1 amax1 rel1 m1 v1 M p
                            (conj Hlh1 (conj Hm1 (conj Hr1 Hwv1))) Hg1 Hp). }
    intros w0 Hw0 Hge Hle.
    set (p0 := Z.max mabs_min w0).
    assert (Hp0 : amin1 <= p0 <= amax1) by (unfold p0, mabs_min, mabs_max in *; lia).
    set (cw := fun k => if (mabs_min <=? w0 + k) && (w0 + k <=? mabs_max) then M (w0 + k) else M p0).
    exists cw. split.
    + apply (vsl_incl_sound ops sem Hlaws le m2 v1 v2 cw Hwv1 Hwv2 Hm2 Hstep).
      apply (vsl_isotropic ops sem Hlaws v1 Hi1).
      intros k Hk. unfold cw.
      destruct ((mabs_min <=? w0 + k) && (w0 + k <=? mabs_max)) eqn:Hin.
      * apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
        apply Hbits1; unfold mabs_min, mabs_max in *; lia.
      * apply Hbits1; exact Hp0.
    + intros p Hp. unfold cw.
      replace (w0 + (p - w0)) with p by lia.
      replace ((mabs_min <=? p) && (p <=? mabs_max)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      reflexivity.
  - destruct (vop_is_isotropic ops v2) eqn:Hi2.
    + simpl in Hstep.
      apply (proj2 (gamma_param_span_iso_iff V ops sem Hlaws le mabs_min mabs_max
                      (om_realign amin2 mabs_min rel2 m2) m2 v2 M
                      (conj Hov (conj Hm2 (conj (om_realign_bound amin2 mabs_min rel2 m2 Hm2) Hwv2))) Hi2)).
      intros p Hp.
      assert (Hbp1 : vs_gamma_bit sem v1 (M p)).
      { exact (gamma_param_span_bit V ops sem Hlaws le amin1 amax1 rel1 m1 v1 M p
                 (conj Hlh1 (conj Hm1 (conj Hr1 Hwv1))) Hg1 (ltac:(unfold mabs_min, mabs_max in *; lia))). }
      (* Use single-bit inclusion via w0 = p in a 1-bit word? Use m1-bit word from Hg1! *)
      set (ar1 := (amin1 + rel1) mod m1).
      assert (Har1 : 0 <= ar1 < m1) by (apply Z.mod_pos_bound; exact Hm1).
      set (w0 := round_down_mod p ar1 m1).
      assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm1).
      assert (Hw0_gt : p - m1 < w0) by (apply round_down_mod_gt; exact Hm1).
      assert (Hw0_mod : w0 mod m1 = ar1) by (apply round_down_mod_mod; assumption).
      destruct (Hg1 w0 Hw0_mod (ltac:(unfold mabs_min, mabs_max in *; lia))
                               (ltac:(unfold mabs_min, mabs_max in *; lia))) as [cw [Hcw Heq]].
      rewrite Heq by (unfold mabs_min, mabs_max in *; lia).
      pose proof (vsl_incl_sound ops sem Hlaws le m1 v1 v2 cw Hwv1 Hwv2 Hm1 Hstep Hcw) as Hcw2.
      eapply (vsl_gamma_implies_bits ops sem Hlaws); [exact Hcw2 | lia].
    + simpl in Hstep.
      replace ((m1 <=? 0) || (m2 <=? 0)) with false in Hstep
        by (symmetry; apply orb_false_iff; split; apply Z.leb_gt; lia).
      destruct (((amin1 + rel1) mod m1 =? (amin2 + rel2) mod m2) && (m1 =? m2) &&
                ((amin1 =? amin2) || (mabs_min mod m1 =? (amin1 + rel1) mod m1)) &&
                ((amax1 =? amax2) || (if amax1 <? amax2 then (mabs_max + 1) mod m1 =? (amin1 + rel1) mod m1 else true)))
        eqn:Hcond; [| discriminate].
      rewrite !andb_true_iff in Hcond.
      destruct Hcond as (((Hr_eq & Hm_eq) & _) & _).
      apply Z.eqb_eq in Hr_eq. apply Z.eqb_eq in Hm_eq. subst m2.
      intros w0 Hw0 Hge Hle.
      rewrite om_realign_abs_invariant in Hw0 by exact Hm1.
      rewrite <- Hr_eq in Hw0.
      destruct (Hg1 w0 Hw0 (ltac:(unfold mabs_min, mabs_max in *; lia))
                           (ltac:(unfold mabs_min, mabs_max in *; lia))) as [cw [Hcw Heq]].
      exists cw. split.
      * exact (vsl_incl_sound ops sem Hlaws le m1 v1 v2 cw Hwv1 Hwv2 Hm1 Hstep Hcw).
      * intros p Hp. apply Heq. unfold mabs_min, mabs_max in *; lia.
Qed.

(** ========================================================================= *)
(** 4. Parametric Bit Extraction & Endianness Stitching ([extract_and_stitch])*)
(** ========================================================================= *)

(** Single period extraction + shift + merge step, mirroring
    [offsetmap.ml:1066-1100] [extract_single_step]. *)
Definition om_extract_and_stitch_step {V : Type} (ops : v_ops V)
  (le conflate_bottom : bool)
  (offset size abs_rem modu : Z) (v : V) (stop min_pt : Z) (acc : V) : Z * V :=
  let interval_offset := min_pt - offset in
  let start_in_v := (min_pt - abs_rem) mod modu in
  let modu_end := if Z.eqb abs_rem 0 then modu - 1 else abs_rem - 1 in
  let read_end := Z.min (round_up_mod min_pt modu_end modu) stop in
  let stop_in_v := (read_end - abs_rem) mod modu in
  let len := stop_in_v - start_in_v + 1 in
  let '(ext_start, ext_stop) := om_extract_bits_bounds le start_in_v stop_in_v modu in
  let read_bits := vop_extract_bits ops ext_start ext_stop modu v in
  let shift_off := om_merge_bits_offset le interval_offset len size in
  let shifted := vop_shift_bits ops shift_off len read_bits in
  let res := vop_merge_distinct_bits ops conflate_bottom shifted acc in
  (read_end, res).

Fixpoint om_extract_and_stitch_loop {V : Type} (fuel : nat) (ops : v_ops V)
  (le conflate_bottom : bool)
  (offset size abs_rem modu : Z) (v : V) (stop min_pt : Z) (acc : V) : V :=
  match fuel with
  | O => acc
  | S fuel' =>
      if stop <? min_pt then acc
      else
        let '(read_end, acc') :=
          om_extract_and_stitch_step ops le conflate_bottom
            offset size abs_rem modu v stop min_pt acc in
        om_extract_and_stitch_loop fuel' ops le conflate_bottom
          offset size abs_rem modu v stop (read_end + 1) acc'
  end.

(** Full node bit extraction and stitching, mirroring [offsetmap.ml:1058-1124]. *)
Definition om_extract_and_stitch {V : Type} (ops : v_ops V)
  (le conflate_bottom : bool)
  (offset size curr_off rel_rem modu : Z) (v : V) (node_max : Z) (acc : V) : V :=
  let abs_max := curr_off + node_max in
  let max_bit := offset + size - 1 in
  let start := Z.max offset curr_off in
  let stop := Z.min max_bit abs_max in
  if stop <? start then acc
  else if vop_is_isotropic ops v then
    let len := stop - start + 1 in
    let interval_offset := start - offset in
    let shift_off := om_merge_bits_offset le interval_offset len size in
    let shifted := vop_shift_bits ops shift_off len v in
    vop_merge_distinct_bits ops conflate_bottom shifted acc
  else if modu <=? 0 then
    vop_topify ops acc
  else
    let abs_rem := (curr_off + rel_rem) mod modu in
    let steps := Z.to_nat ((stop - start) / modu + 2) in
    om_extract_and_stitch_loop steps ops le conflate_bottom
      offset size abs_rem modu v stop start acc.

(** Multi-span read fold over a list of [(curr_off, node_max, rel_rem, modu, v)] nodes. *)
Fixpoint om_find_slice_fold_aux {V : Type} (ops : v_ops V)
  (le conflate_bottom : bool) (offset size : Z)
  (spans : list (Z * Z * Z * Z * V)) (acc : V) : V :=
  match spans with
  | [] => acc
  | (curr_off, node_max, rel_rem, modu, v) :: tl =>
      let acc' := om_extract_and_stitch ops le conflate_bottom
                    offset size curr_off rel_rem modu v node_max acc in
      om_find_slice_fold_aux ops le conflate_bottom offset size tl acc'
  end.

Definition om_find_slice_fold {V : Type} (ops : v_ops V)
  (le conflate_bottom : bool) (offset size : Z)
  (spans : list (Z * Z * Z * Z * V)) : V :=
  om_find_slice_fold_aux ops le conflate_bottom offset size spans (vop_merge_neutral ops).

(** Arithmetic lemmas for the modular period boundary in [om_extract_and_stitch_step]. *)

Lemma modu_end_period_arith : forall abs_rem modu min_pt stop,
  0 < modu -> 0 <= abs_rem < modu -> min_pt <= stop ->
  let modu_end := if Z.eqb abs_rem 0 then modu - 1 else abs_rem - 1 in
  let w0 := round_down_mod min_pt abs_rem modu in
  let w_end := round_up_mod min_pt modu_end modu in
  let read_end := Z.min w_end stop in
  w0 <= min_pt /\
  w_end = w0 + modu - 1 /\
  min_pt <= read_end /\
  read_end <= stop /\
  (min_pt - abs_rem) mod modu = min_pt - w0 /\
  (read_end - abs_rem) mod modu = read_end - w0 /\
  0 <= min_pt - w0 /\
  min_pt - w0 <= read_end - w0 /\
  read_end - w0 < modu /\
  (read_end < stop -> read_end + 1 = w0 + modu /\ (read_end + 1 - abs_rem) mod modu = 0).
Proof.
  intros abs_rem modu min_pt stop Hm Har Hms modu_end w0 w_end read_end.
  assert (Hme_rng : 0 <= modu_end < modu).
  { unfold modu_end. destruct (abs_rem =? 0) eqn:Ez; [apply Z.eqb_eq in Ez | apply Z.eqb_neq in Ez]; lia. }
  assert (Hme_mod : (modu_end + 1) mod modu = abs_rem).
  { unfold modu_end. destruct (abs_rem =? 0) eqn:Ez.
    - apply Z.eqb_eq in Ez; subst. replace (modu - 1 + 1) with modu by lia. apply Z.mod_same; lia.
    - apply Z.eqb_neq in Ez. replace (abs_rem - 1 + 1) with abs_rem by lia. apply Z.mod_small; lia. }
  assert (Hw0_le : w0 <= min_pt) by (apply round_down_mod_le; exact Hm).
  assert (Hw0_gt : min_pt - modu < w0) by (apply round_down_mod_gt; exact Hm).
  assert (Hw0_mod : w0 mod modu = abs_rem) by (apply round_down_mod_mod; assumption).
  assert (Hwe_eq : w_end = w0 + modu - 1).
  { assert (Hwe_ge : min_pt <= w_end) by (apply round_up_mod_ge; exact Hm).
    assert (Hwe_lt : w_end < min_pt + modu) by (apply round_up_mod_lt; exact Hm).
    assert (Hwe_m : w_end mod modu = modu_end) by (apply round_up_mod_mod; assumption).
    assert (Hw1_m : (w0 + modu - 1) mod modu = modu_end).
    { unfold modu_end. destruct (abs_rem =? 0) eqn:Ez.
      - apply Z.eqb_eq in Ez; subst.
        replace (w0 + modu - 1) with (w0 + (modu - 1)) by lia.
        rewrite Z.add_mod, Hw0_mod, Z.add_0_l, Z.mod_mod by lia.
        apply Z.mod_small; lia.
      - apply Z.eqb_neq in Ez.
        replace (w0 + modu - 1) with (w0 - 1 + 1 * modu) by lia.
        rewrite Z.mod_add by lia.
        rewrite Zminus_mod, Hw0_mod, Z.mod_1_l by lia.
        apply Z.mod_small; lia. }
    assert (Hle1 : w_end <= w0 + modu - 1) by (apply round_up_mod_least; lia || assumption).
    assert (Hdiff : (w0 + modu - 1 - w_end) mod modu = 0).
    { rewrite Zminus_mod, Hw1_m, Hwe_m. replace (modu_end - modu_end) with 0 by lia. apply Z.mod_0_l; lia. }
    destruct (Z.eq_dec w_end (w0 + modu - 1)) as [Heq | Hneq]; [exact Heq |].
    rewrite Z.mod_small in Hdiff by lia. lia. }
  assert (Hmin_mod : (min_pt - abs_rem) mod modu = min_pt - w0).
  { unfold w0, round_down_mod. lia. }
  assert (Hre_mod : (read_end - abs_rem) mod modu = read_end - w0).
  { assert (Hre_rng : 0 <= read_end - w0 < modu) by (unfold read_end; lia).
    rewrite <- (Z.mod_small (read_end - w0) modu Hre_rng).
    rewrite Zminus_mod with (a := read_end) (b := w0).
    rewrite Hw0_mod.
    rewrite <- (Z.mod_small abs_rem modu Har) at 2.
    rewrite <- Zminus_mod. reflexivity. }
  split; [exact Hw0_le | split; [exact Hwe_eq | split; [unfold read_end; rewrite Hwe_eq; lia |
  split; [unfold read_end; lia | split; [exact Hmin_mod | split; [exact Hre_mod |
  split; [lia | split; [unfold read_end; rewrite Hwe_eq; lia |
  split; [unfold read_end; rewrite Hwe_eq; lia |]]]]]]]]].
  intro Hlt. split.
  - unfold read_end in *; rewrite Hwe_eq in *; lia.
  - assert (Hre_eq : read_end + 1 = w0 + modu) by (unfold read_end in *; rewrite Hwe_eq in *; lia).
    rewrite Hre_eq.
    replace (w0 + modu - abs_rem) with ((w0 - abs_rem) + 1 * modu) by lia.
    rewrite Z.mod_add by lia.
    rewrite Zminus_mod, Hw0_mod, (Z.mod_small abs_rem modu Har).
    replace (abs_rem - abs_rem) with 0 by lia.
    apply Z.mod_0_l; lia.
Qed.

Lemma om_extract_and_stitch_step_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size curr_off node_max rel_rem modu v stop min_pt acc P cw_acc M,
    wf_param_span sem curr_off (curr_off + node_max) rel_rem modu v ->
    vs_wf sem acc ->
    0 < size ->
    offset <= curr_off + node_max ->
    curr_off <= offset + size - 1 ->
    Z.max offset curr_off <= min_pt ->
    min_pt <= stop ->
    stop <= Z.min (offset + size - 1) (curr_off + node_max) ->
    (forall k, min_pt - offset <= k <= stop - offset -> P k = false) ->
    vs_gamma_masked sem cb le size P acc cw_acc ->
    gamma_param_span sem le curr_off (curr_off + node_max) rel_rem modu v M ->
    let abs_rem := (curr_off + rel_rem) mod modu in
    let '(read_end, acc') :=
      om_extract_and_stitch_step ops le cb offset size abs_rem modu v stop min_pt acc in
    min_pt <= read_end /\ read_end <= stop /\
    vs_wf sem acc' /\
    vs_gamma_masked sem cb le size (mask_or_range P (min_pt - offset) (read_end - offset)) acc'
      (cword_merge cw_acc
         (cword_place (min_pt - offset) (read_end - offset) (mem_read_slice M min_pt))) /\
    (read_end < stop -> (read_end + 1 - abs_rem) mod modu = 0 /\ read_end - min_pt < modu /\
     read_end + 1 >= min_pt + 1).
Proof.
  intros V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v stop min_pt acc P cw_acc M
    Hwf Hwacc Hsz Hov1 Hov2 Hmin Hms Hstop Hmask Hacc Hgs abs_rem.
  destruct Hwf as (Hlh & Hm & Hr & Hwv).
  assert (Har : 0 <= abs_rem < modu) by (unfold abs_rem; apply Z.mod_pos_bound; exact Hm).
  pose proof (modu_end_period_arith abs_rem modu min_pt stop Hm Har Hms) as Harith.
  cbv zeta in Harith.
  destruct Harith as (Hw0_le & Hwe_eq & Hmin_re & Hre_stop & Hmin_m & Hre_m & H0_mw & Hmw_rw & Hrw_m & Hnext).
  set (w0 := round_down_mod min_pt abs_rem modu) in *.
  set (modu_end := if Z.eqb abs_rem 0 then modu - 1 else abs_rem - 1) in *.
  set (read_end := Z.min (round_up_mod min_pt modu_end modu) stop) in *.
  unfold om_extract_and_stitch_step. fold modu_end read_end.
  rewrite Hmin_m, Hre_m.
  set (s_v := min_pt - w0).
  set (e_v := read_end - w0).
  assert (Hlen_eq : e_v - s_v + 1 = read_end - min_pt + 1) by (unfold s_v, e_v; lia).
  assert (Hw0_mod : w0 mod modu = abs_rem) by (apply round_down_mod_mod; assumption).
  destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw_word [Hcw_word Heq_word]].
  destruct (om_extract_bits_bounds le s_v e_v modu) as [es ee] eqn:Heb.
  repeat split; try lia.
  - pose proof (vsl_stitch_step_wf ops sem Hlaws cb le (min_pt - offset) s_v e_v modu size v acc
                  Hwv Hwacc (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia))) as Hwf_step.
    cbv zeta in Hwf_step. rewrite Heb in Hwf_step. exact Hwf_step.
  - pose proof (vsl_stitch_step_sound ops sem Hlaws cb le (min_pt - offset) s_v e_v modu size P v acc
                  cw_acc cw_word Hwv Hwacc (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia))
                  (ltac:(intros k Hk; apply Hmask; lia)) Hacc Hcw_word) as Hstep.
    cbv zeta in Hstep. rewrite Heb in Hstep.
    eapply (vsl_gamma_masked_eq_on ops sem Hlaws); [| | exact Hstep].
    + intros k Hk. unfold mask_or_range.
      replace (min_pt - offset + e_v - s_v) with (read_end - offset) by (unfold s_v, e_v; lia).
      reflexivity.
    + intros k Hk.
      replace (min_pt - offset + e_v - s_v) with (read_end - offset) by (unfold s_v, e_v; lia).
      unfold cword_merge. f_equal.
      unfold cword_place.
      destruct ((min_pt - offset <=? k) && (k <=? read_end - offset)) eqn:Hin; [| reflexivity].
      apply andb_true_iff in Hin; destruct Hin as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
      unfold cword_slice, mem_read_slice.
      rewrite (Heq_word (min_pt + (k - (min_pt - offset))) (ltac:(lia))).
      f_equal; unfold s_v; lia.
Qed.

Lemma om_extract_and_stitch_loop_sound : forall fuel V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size curr_off node_max rel_rem modu v stop min_pt acc P cw_acc M,
    wf_param_span sem curr_off (curr_off + node_max) rel_rem modu v ->
    vs_wf sem acc ->
    0 < size ->
    offset <= curr_off + node_max ->
    curr_off <= offset + size - 1 ->
    Z.max offset curr_off <= min_pt ->
    stop <= Z.min (offset + size - 1) (curr_off + node_max) ->
    (min_pt <= stop ->
       let abs_rem := (curr_off + rel_rem) mod modu in
       (stop - min_pt) / modu + 1 <= Z.of_nat fuel /\
       ((min_pt - abs_rem) mod modu = 0 \/ (stop - min_pt) / modu + 2 <= Z.of_nat fuel)) ->
    (forall k, min_pt - offset <= k <= stop - offset -> P k = false) ->
    vs_gamma_masked sem cb le size P acc cw_acc ->
    gamma_param_span sem le curr_off (curr_off + node_max) rel_rem modu v M ->
    let res := om_extract_and_stitch_loop fuel ops le cb offset size ((curr_off + rel_rem) mod modu) modu v stop min_pt acc in
    vs_wf sem res /\
    (min_pt <= stop ->
       vs_gamma_masked sem cb le size (mask_or_range P (min_pt - offset) (stop - offset)) res
         (cword_merge cw_acc (cword_place (min_pt - offset) (stop - offset) (mem_read_slice M min_pt)))) /\
    (stop < min_pt -> res = acc).
Proof.
  induction fuel as [| fuel' IH]; intros V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v
    stop min_pt acc P cw_acc M Hwf Hwacc Hsz Hov1 Hov2 Hmin Hstop Hfuel Hmask Hacc Hgs; simpl.
  - cbv zeta. split; [exact Hwacc | split; [| intros _; reflexivity]].
    intro Hms. destruct (Hfuel Hms) as [Hf _].
    destruct Hwf as (_ & Hm & _).
    assert (Hdiv : 0 <= (stop - min_pt) / modu) by (apply Z.div_pos; lia).
    lia.
  - destruct (stop <? min_pt) eqn:Hdone.
    + apply Z.ltb_lt in Hdone.
      cbv zeta. split; [exact Hwacc | split; [intro; lia | intros _; reflexivity]].
    + apply Z.ltb_ge in Hdone.
      pose proof (om_extract_and_stitch_step_sound V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v
                    stop min_pt acc P cw_acc M Hwf Hwacc Hsz Hov1 Hov2 Hmin Hdone Hstop Hmask Hacc Hgs) as Hstep.
      destruct (om_extract_and_stitch_step ops le cb offset size ((curr_off + rel_rem) mod modu) modu v stop min_pt acc)
        as [read_end acc'] eqn:Estep.
      cbv zeta in Hstep. rewrite Estep in Hstep.
      destruct Hstep as (Hmin_re & Hre_stop & Hwacc' & Hacc' & Hcont).
      assert (Hwf_m : 0 < modu) by (destruct Hwf as (_ & Hm & _); exact Hm).
      assert (Hfuel_next : read_end + 1 <= stop ->
        ((stop - (read_end + 1)) / modu + 1 <= Z.of_nat fuel') /\
        (((read_end + 1 - (curr_off + rel_rem) mod modu) mod modu = 0) \/
         (stop - (read_end + 1)) / modu + 2 <= Z.of_nat fuel')).
      { intro Hlt.
        destruct (Hcont (ltac:(lia))) as (Halign' & _ & _).
        destruct (Hfuel Hdone) as [Hf1 Hf2].
        split; [| left; exact Halign'].
        destruct Hf2 as [Hal0 | Hf2].
        - (* min_pt was already aligned, so read_end + 1 = min_pt + modu! *)
          pose proof (modu_end_period_arith ((curr_off + rel_rem) mod modu) modu min_pt stop Hwf_m
                        (Z.mod_pos_bound _ _ Hwf_m) Hdone) as Ha.
          cbv zeta in Ha.
          destruct Ha as (Hw0_le & Hwe_eq & _ & _ & Hmin_m & _ & _ & _ & _ & Hnx).
          assert (Hre_eq : read_end = Z.min (round_up_mod min_pt (if (curr_off + rel_rem) mod modu =? 0 then modu - 1 else (curr_off + rel_rem) mod modu - 1) modu) stop).
          { unfold om_extract_and_stitch_step in Estep.
            destruct (om_extract_bits_bounds le _ _ _). inversion Estep; reflexivity. }
          assert (Hstep_modu : read_end + 1 = min_pt + modu).
          { rewrite Hre_eq in Hlt. destruct (Hnx (ltac:(lia))) as [Hre1 _].
            rewrite Hre_eq. lia. }
          rewrite Hstep_modu.
          replace (stop - (min_pt + modu)) with ((stop - min_pt) + (-1) * modu) by lia.
          rewrite Z.div_add by lia. lia.
        - assert (Hdiv_le : (stop - (read_end + 1)) / modu <= (stop - min_pt) / modu)
            by (apply Z.div_le_mono; lia).
          lia. }
      set (P' := mask_or_range P (min_pt - offset) (read_end - offset)).
      set (cw_acc' := cword_merge cw_acc (cword_place (min_pt - offset) (read_end - offset) (mem_read_slice M min_pt))).
      assert (Hmask' : forall k, read_end + 1 - offset <= k <= stop - offset -> P' k = false).
      { intros k Hk. unfold P', mask_or_range.
        rewrite Hmask by lia.
        replace (k <=? read_end - offset) with false by (symmetry; apply Z.leb_gt; lia).
        rewrite andb_false_r. reflexivity. }
      destruct (IH V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v stop (read_end + 1)
                  acc' P' cw_acc' M Hwf Hwacc' Hsz Hov1 Hov2 (ltac:(lia)) Hstop Hfuel_next Hmask' Hacc' Hgs)
        as (Hwres & Hres_le & Hres_gt).
      cbv zeta. split; [exact Hwres | split; [| intro; lia]].
      intros _.
      destruct (Z_le_gt_dec (read_end + 1) stop) as [Hmore | Hlast].
      * pose proof (Hres_le Hmore) as Hfinal.
        eapply (vsl_gamma_masked_eq_on ops sem Hlaws); [| | exact Hfinal].
        -- intros k Hk. unfold P', mask_or_range.
           destruct (P k); simpl; [reflexivity |].
           destruct ((min_pt - offset <=? k) && (k <=? read_end - offset)) eqn:E1;
           destruct ((read_end + 1 - offset <=? k) && (k <=? stop - offset)) eqn:E2;
           destruct ((min_pt - offset <=? k) && (k <=? stop - offset)) eqn:E3;
             try reflexivity;
             try (apply andb_true_iff in E1; destruct E1 as [E1a E1b]; apply Z.leb_le in E1a; apply Z.leb_le in E1b);
             try (apply andb_true_iff in E2; destruct E2 as [E2a E2b]; apply Z.leb_le in E2a; apply Z.leb_le in E2b);
             try (apply andb_true_iff in E3; destruct E3 as [E3a E3b]; apply Z.leb_le in E3a; apply Z.leb_le in E3b);
             try (apply andb_false_iff in E1; destruct E1 as [E1f | E1f]; apply Z.leb_gt in E1f);
             try (apply andb_false_iff in E2; destruct E2 as [E2f | E2f]; apply Z.leb_gt in E2f);
             try (apply andb_false_iff in E3; destruct E3 as [E3f | E3f]; apply Z.leb_gt in E3f);
             lia.
        -- intros k Hk. unfold cw_acc', cword_merge. rewrite cbit_merge_assoc.
           f_equal. unfold cword_place, mem_read_slice.
           destruct ((min_pt - offset <=? k) && (k <=? read_end - offset)) eqn:E1;
           destruct ((read_end + 1 - offset <=? k) && (k <=? stop - offset)) eqn:E2;
           destruct ((min_pt - offset <=? k) && (k <=? stop - offset)) eqn:E3;
             try (apply andb_true_iff in E1; destruct E1 as [E1a E1b]; apply Z.leb_le in E1a; apply Z.leb_le in E1b);
             try (apply andb_true_iff in E2; destruct E2 as [E2a E2b]; apply Z.leb_le in E2a; apply Z.leb_le in E2b);
             try (apply andb_true_iff in E3; destruct E3 as [E3a E3b]; apply Z.leb_le in E3a; apply Z.leb_le in E3b);
             try (apply andb_false_iff in E1; destruct E1 as [E1f | E1f]; apply Z.leb_gt in E1f);
             try (apply andb_false_iff in E2; destruct E2 as [E2f | E2f]; apply Z.leb_gt in E2f);
             try (apply andb_false_iff in E3; destruct E3 as [E3f | E3f]; apply Z.leb_gt in E3f);
             try lia;
             try (rewrite cbit_merge_false_r; f_equal; lia);
             try (rewrite cbit_merge_false_l; f_equal; lia);
             try reflexivity.
      * assert (Hre_eq : read_end = stop) by lia.
        rewrite (Hres_gt (ltac:(lia))).
        rewrite Hre_eq in Hacc'. exact Hacc'.
Qed.

Theorem om_extract_and_stitch_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size curr_off node_max rel_rem modu v acc P cw_acc M,
    wf_param_span sem curr_off (curr_off + node_max) rel_rem modu v ->
    vs_wf sem acc ->
    0 < size ->
    let start := Z.max offset curr_off in
    let stop := Z.min (offset + size - 1) (curr_off + node_max) in
    (forall k, start - offset <= k <= stop - offset -> P k = false) ->
    vs_gamma_masked sem cb le size P acc cw_acc ->
    gamma_param_span sem le curr_off (curr_off + node_max) rel_rem modu v M ->
    let res := om_extract_and_stitch ops le cb offset size curr_off rel_rem modu v node_max acc in
    vs_wf sem res /\
    (start <= stop ->
       vs_gamma_masked sem cb le size (mask_or_range P (start - offset) (stop - offset)) res
         (cword_merge cw_acc (cword_place (start - offset) (stop - offset) (mem_read_slice M start)))) /\
    (stop < start -> res = acc).
Proof.
  intros V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v acc P cw_acc M
    Hwf Hwacc Hsz start stop Hmask Hacc Hgs.
  cbv zeta. unfold om_extract_and_stitch. fold start stop.
  destruct (stop <? start) eqn:Hemp.
  - apply Z.ltb_lt in Hemp.
    split; [exact Hwacc | split; [intro; lia | intros _; reflexivity]].
  - apply Z.ltb_ge in Hemp.
    destruct (vop_is_isotropic ops v) eqn:Hiso.
    + destruct Hwf as (Hlh & Hm & Hr & Hwv).
      split; [| split; [| intro; lia]].
      * apply (vsl_stitch_iso_wf ops sem Hlaws cb le (start - offset) (stop - start + 1) size v acc
                 Hwv Hwacc Hiso (ltac:(unfold start; lia)) (ltac:(lia)) (ltac:(unfold start, stop; lia))).
      * intros _.
        pose proof (vsl_stitch_iso_sound ops sem Hlaws cb le (start - offset) (stop - offset) size P v acc
                      cw_acc (mem_read_slice M start) Hwv Hwacc Hiso
                      (ltac:(unfold start; lia)) (ltac:(lia)) (ltac:(unfold stop; lia))
                      Hmask Hacc) as Hst.
        replace (stop - offset - (start - offset) + 1) with (stop - start + 1) in Hst by lia.
        apply Hst.
        intros j Hj. unfold mem_read_slice.
        exact (gamma_param_span_bit V ops sem Hlaws le curr_off (curr_off + node_max) rel_rem modu v M (start + j)
                 (conj Hlh (conj Hm (conj Hr Hwv))) Hgs (ltac:(unfold start, stop in *; lia))).
    + destruct Hwf as (Hlh & Hm & Hr & Hwv).
      replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      apply (om_extract_and_stitch_loop_sound (Z.to_nat ((stop - start) / modu + 2)) V ops sem Hlaws
               cb le offset size curr_off node_max rel_rem modu v stop start acc P cw_acc M);
        try assumption; try exact (conj Hlh (conj Hm (conj Hr Hwv))); try (unfold start, stop in *; lia).
Qed.

(** Coverage predicate for a list of contiguous, disjoint spans covering [[offset .. offset + size - 1]]. *)

Fixpoint spans_wf_and_gamma {V : Type} (sem : v_sem V) (le : bool)
  (spans : list (Z * Z * Z * Z * V)) (M : mem) : Prop :=
  match spans with
  | [] => True
  | (curr_off, node_max, rel_rem, modu, v) :: tl =>
      wf_param_span sem curr_off (curr_off + node_max) rel_rem modu v /\
      gamma_param_span sem le curr_off (curr_off + node_max) rel_rem modu v M /\
      spans_wf_and_gamma sem le tl M
  end.



(** Exact non-overlapping span coverage matching [read_successive_nodes] in [offsetmap.ml:1505-1518]. *)
Fixpoint spans_partition_from {V : Type} (offset cur hi : Z)
  (spans : list (Z * Z * Z * Z * V)) : Prop :=
  match spans with
  | [] => hi < cur
  | (curr_off, node_max, _, _, _) :: tl =>
      let abs_max := curr_off + node_max in
      Z.max offset curr_off = cur /\ cur <= Z.min hi abs_max /\
      spans_partition_from offset (Z.min hi abs_max + 1) hi tl
  end.

Lemma om_find_slice_fold_aux_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size cur spans acc cw_acc M,
    0 < size ->
    offset <= cur -> cur <= offset + size ->
    vs_wf sem acc ->
    spans_wf_and_gamma sem le spans M ->
    spans_partition_from offset cur (offset + size - 1) spans ->
    vs_gamma_masked sem cb le size (fun k => k <? cur - offset) acc cw_acc ->
    (forall k, 0 <= k < cur - offset -> cw_acc k = M (offset + k)) ->
    (forall k, cur - offset <= k < size -> cw_acc k = CB_bit false) ->
    vs_wf sem (om_find_slice_fold_aux ops le cb offset size spans acc) /\
    vs_gamma_out sem cb le size
      (om_find_slice_fold_aux ops le cb offset size spans acc)
      (mem_read_slice M offset).
Proof.
  intros V ops sem Hlaws cb le offset size cur spans. revert cur.
  induction spans as [| [[[[curr_off node_max] rel_rem] modu] v] tl IH];
    intros cur acc cw_acc M Hsz Hcur1 Hcur2 Hwacc Hwg Hcov Hacc Hpre Hpost; simpl in *.
  - split; [exact Hwacc |].
    assert (Hcur_eq : cur = offset + size) by lia.
    eapply (vsl_gamma_out_eq_on ops sem Hlaws);
      [intros k Hk; unfold mem_read_slice; apply Hpre; lia |].
    eapply (vsl_masked_full ops sem Hlaws); [| exact Hacc].
    intros k Hk. apply Z.ltb_lt; lia.
  - destruct Hwg as (Hwspan & Hgspan & Hwtl).
    destruct Hcov as (Hstart_eq & Hcur_am & Hcov_tl).
    set (stop := Z.min (offset + size - 1) (curr_off + node_max)).
    assert (Hcur_le_stop : cur <= stop).
    { destruct tl as [| [[[[c2 m2] r2] mo2] v2] tl']; simpl in Hcov_tl; unfold stop in *; lia. }
    pose proof (om_extract_and_stitch_sound V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v
                  acc (fun k => k <? cur - offset) cw_acc M Hwspan Hwacc Hsz
                  (ltac:(intros k Hk; apply Z.ltb_ge; lia)) Hacc Hgspan) as Hstep.
    cbv zeta in Hstep. rewrite Hstart_eq in Hstep. fold stop in Hstep.
    destruct Hstep as (Hwacc' & Hst_le & _).
    specialize (Hst_le Hcur_le_stop).
    set (acc' := om_extract_and_stitch ops le cb offset size curr_off rel_rem modu v node_max acc) in *.
    set (cw_acc' := cword_merge cw_acc (cword_place (cur - offset) (stop - offset) (mem_read_slice M cur))).
    eapply (IH (stop + 1) acc' cw_acc' M Hsz (ltac:(unfold stop; lia)) (ltac:(unfold stop; lia))
              Hwacc' Hwtl Hcov_tl).
    + eapply (vsl_gamma_masked_eq_on ops sem Hlaws); [| apply cword_eq_on_refl | exact Hst_le].
      intros k Hk. unfold mask_or_range.
      destruct (k <? cur - offset) eqn:E1;
      destruct ((cur - offset <=? k) && (k <=? stop - offset)) eqn:E2;
      destruct (k <? stop + 1 - offset) eqn:E3;
        try reflexivity;
        try apply Z.ltb_lt in E1; try apply Z.ltb_ge in E1;
        try apply Z.ltb_lt in E3; try apply Z.ltb_ge in E3;
        try (apply andb_true_iff in E2; destruct E2 as [E2a E2b]; apply Z.leb_le in E2a; apply Z.leb_le in E2b);
        try (apply andb_false_iff in E2; destruct E2 as [E2f | E2f]; apply Z.leb_gt in E2f);
        lia.
    + intros k Hk. unfold cw_acc', cword_merge, cword_place, mem_read_slice.
      destruct (Z_lt_ge_dec k (cur - offset)) as [Hlt | Hge].
      * replace ((cur - offset <=? k) && (k <=? stop - offset)) with false
          by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
        rewrite cbit_merge_false_r. apply Hpre; lia.
      * rewrite Hpost by (unfold stop in *; lia).
        rewrite cbit_merge_false_l.
        replace ((cur - offset <=? k) && (k <=? stop - offset)) with true
          by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
        f_equal; lia.
    + intros k Hk. unfold cw_acc', cword_merge, cword_place.
      rewrite Hpost by lia.
      replace ((cur - offset <=? k) && (k <=? stop - offset)) with false
        by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
      reflexivity.
Qed.

Theorem om_find_slice_fold_sound : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size spans M,
    0 < size ->
    spans_wf_and_gamma sem le spans M ->
    spans_partition_from offset offset (offset + size - 1) spans ->
    vs_wf sem (om_find_slice_fold ops le cb offset size spans) /\
    vs_gamma_out sem cb le size
      (om_find_slice_fold ops le cb offset size spans)
      (mem_read_slice M offset).
Proof.
  intros V ops sem Hlaws cb le offset size spans M Hsz Hwg Hcov.
  unfold om_find_slice_fold.
  eapply (om_find_slice_fold_aux_sound V ops sem Hlaws cb le offset size offset spans
            (vop_merge_neutral ops) cword_zero M Hsz (ltac:(lia)) (ltac:(lia))
            (vsl_neutral_wf ops sem Hlaws) Hwg Hcov).
  - eapply (vsl_gamma_masked_eq_on ops sem Hlaws);
      [| apply cword_eq_on_refl | apply (vsl_neutral_masked ops sem Hlaws)].
    intros k Hk. symmetry. apply Z.ltb_ge; lia.
  - intros k Hk; lia.
  - intros k _; reflexivity.
Qed.

(** Standalone WF lemma for [om_extract_and_stitch] (independent of concrete memory [M]!). *)

Lemma om_extract_and_stitch_step_wf : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size abs_rem modu v stop min_pt acc,
    vs_wf sem v -> vs_wf sem acc ->
    0 < modu -> 0 <= abs_rem < modu ->
    0 < size -> offset <= min_pt -> min_pt <= stop -> stop <= offset + size - 1 ->
    let '(read_end, acc') :=
      om_extract_and_stitch_step ops le cb offset size abs_rem modu v stop min_pt acc in
    min_pt <= read_end /\ read_end <= stop /\ vs_wf sem acc'.
Proof.
  intros V ops sem Hlaws cb le offset size abs_rem modu v stop min_pt acc
    Hwv Hwacc Hm Har Hsz Hom Hms Hstop.
  pose proof (modu_end_period_arith abs_rem modu min_pt stop Hm Har Hms) as Ha.
  cbv zeta in Ha.
  destruct Ha as (Hw0_le & Hwe_eq & Hmin_re & Hre_stop & Hmin_m & Hre_m & H0_mw & Hmw_rw & Hrw_m & _).
  unfold om_extract_and_stitch_step.
  rewrite Hmin_m, Hre_m.
  set (w0 := round_down_mod min_pt abs_rem modu) in *.
  set (modu_end := if Z.eqb abs_rem 0 then modu - 1 else abs_rem - 1) in *.
  set (read_end := Z.min (round_up_mod min_pt modu_end modu) stop) in *.
  destruct (om_extract_bits_bounds le (min_pt - w0) (read_end - w0) modu) as [es ee] eqn:Heb.
  repeat split; try lia.
  pose proof (vsl_stitch_step_wf ops sem Hlaws cb le (min_pt - offset) (min_pt - w0) (read_end - w0) modu size v acc
                Hwv Hwacc (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia))) as Hwf_s.
  cbv zeta in Hwf_s. rewrite Heb in Hwf_s. exact Hwf_s.
Qed.

Lemma om_extract_and_stitch_loop_wf : forall fuel V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size abs_rem modu v stop min_pt acc,
    vs_wf sem v -> vs_wf sem acc ->
    0 < modu -> 0 <= abs_rem < modu ->
    0 < size -> offset <= min_pt -> stop <= offset + size - 1 ->
    vs_wf sem (om_extract_and_stitch_loop fuel ops le cb offset size abs_rem modu v stop min_pt acc).
Proof.
  induction fuel as [| fuel' IH]; intros V ops sem Hlaws cb le offset size abs_rem modu v stop min_pt acc
    Hwv Hwacc Hm Har Hsz Hom Hstop; simpl; [exact Hwacc |].
  destruct (stop <? min_pt) eqn:Hdone; [exact Hwacc |].
  apply Z.ltb_ge in Hdone.
  pose proof (om_extract_and_stitch_step_wf V ops sem Hlaws cb le offset size abs_rem modu v stop min_pt acc
                Hwv Hwacc Hm Har Hsz Hom Hdone Hstop) as Hs.
  destruct (om_extract_and_stitch_step ops le cb offset size abs_rem modu v stop min_pt acc) as [read_end acc'] eqn:Es.
  cbv zeta in Hs.
  destruct Hs as (H1 & H2 & Hwacc').
  apply IH; try assumption; lia.
Qed.

Lemma om_extract_and_stitch_wf : forall V (ops : v_ops V) (sem : v_sem V),
  v_sem_laws ops sem ->
  forall cb le offset size curr_off node_max rel_rem modu v acc,
    vs_wf sem v -> vs_wf sem acc -> 0 < size ->
    vs_wf sem (om_extract_and_stitch ops le cb offset size curr_off rel_rem modu v node_max acc).
Proof.
  intros V ops sem Hlaws cb le offset size curr_off node_max rel_rem modu v acc Hwv Hwacc Hsz.
  unfold om_extract_and_stitch.
  set (start := Z.max offset curr_off).
  set (stop := Z.min (offset + size - 1) (curr_off + node_max)).
  destruct (stop <? start) eqn:Hemp; [exact Hwacc |].
  apply Z.ltb_ge in Hemp.
  destruct (vop_is_isotropic ops v) eqn:Hiso.
  - apply (vsl_stitch_iso_wf ops sem Hlaws cb le (start - offset) (stop - start + 1) size v acc
             Hwv Hwacc Hiso (ltac:(unfold start; lia)) (ltac:(lia)) (ltac:(unfold start, stop; lia))).
  - destruct (modu <=? 0) eqn:Hm; [apply (vsl_topify_wf ops sem Hlaws); exact Hwacc |].
    apply Z.leb_gt in Hm.
    apply (om_extract_and_stitch_loop_wf _ V ops sem Hlaws cb le offset size
             ((curr_off + rel_rem) mod modu) modu v stop start acc);
      try assumption; try (apply Z.mod_pos_bound; exact Hm); unfold start, stop; lia.
Qed.

