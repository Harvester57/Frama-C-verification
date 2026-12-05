From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

(** Foundation types, congruence-interval inputs, and bit-level memory/word
    helpers shared across all Offsetmap_core Rocq modules. *)

Inductive or_bottom (A : Type) : Type :=
| Bottom : or_bottom A
| Value : A -> or_bottom A.

Arguments Bottom {A}.
Arguments Value {A} _.

Inductive cbit : Type :=
| CB_bit (b : bool)
| CB_uninit
| CB_esc.

Definition cbit_eqb (x y : cbit) : bool :=
  match x, y with
  | CB_bit b1, CB_bit b2 => Bool.eqb b1 b2
  | CB_uninit, CB_uninit => true
  | CB_esc, CB_esc => true
  | _, _ => false
  end.

Lemma cbit_eqb_iff : forall x y, cbit_eqb x y = true <-> x = y.
Proof.
  intros [b1| |] [b2| |]; simpl; try (split; intro H; [congruence | discriminate]).
  - rewrite Bool.eqb_true_iff. split; intro H; [subst; reflexivity | congruence].
  - split; intro H; reflexivity.
  - split; intro H; reflexivity.
Qed.

Lemma cbit_eq_dec : forall x y : cbit, {x = y} + {x <> y}.
Proof.
  decide equality. apply Bool.bool_dec.
Qed.

Definition mem : Type := Z -> cbit.
Definition cword : Type := Z -> cbit.

(** Compact congruence-interval input matching Ival_core. *)

Inductive ival_in : Type :=
| IBot
| IRange (lo hi : option Z) (rem modu : Z).

Definition bound_le (lo : option Z) (z : Z) : Prop :=
  match lo with
  | None => True
  | Some a => a <= z
  end.

Definition bound_ge (hi : option Z) (z : Z) : Prop :=
  match hi with
  | None => True
  | Some b => z <= b
  end.

Definition wf_ival_in (iv : ival_in) : Prop :=
  match iv with
  | IBot => True
  | IRange lo hi rem modu =>
      0 < modu /\
      0 <= rem < modu /\
      (match lo with Some a => a mod modu = rem | None => True end) /\
      (match hi with Some b => b mod modu = rem | None => True end) /\
      (match lo, hi with Some a, Some b => a <= b | _, _ => True end)
  end.

Definition gamma_ival_in (iv : ival_in) (z : Z) : Prop :=
  match iv with
  | IBot => False
  | IRange lo hi rem modu =>
      bound_le lo z /\ bound_ge hi z /\ z mod modu = rem
  end.

Definition ival_in_is_bottom (iv : ival_in) : bool :=
  match iv with
  | IBot => true
  | IRange _ _ _ _ => false
  end.

Definition ival_in_singleton (z : Z) : ival_in :=
  IRange (Some z) (Some z) 0 1.

Definition ival_in_project_singleton (iv : ival_in) : option Z :=
  match iv with
  | IRange (Some a) (Some b) _ _ => if Z.eqb a b then Some a else None
  | _ => None
  end.

Lemma wf_ival_in_singleton : forall z, wf_ival_in (ival_in_singleton z).
Proof.
  intro z. simpl. repeat split; try lia; rewrite Z.mod_1_r; reflexivity.
Qed.

Lemma gamma_ival_in_singleton : forall z x,
  gamma_ival_in (ival_in_singleton z) x <-> x = z.
Proof.
  intros z x. simpl. rewrite Z.mod_1_r. lia.
Qed.

Lemma ival_in_project_singleton_spec : forall iv z,
  wf_ival_in iv ->
  ival_in_project_singleton iv = Some z ->
  forall x, gamma_ival_in iv x <-> x = z.
Proof.
  intros [| [a|] [b|] rem modu] z Hwf Hproj x; simpl in *; try discriminate.
  destruct (Z.eqb a b) eqn:Hab; [|discriminate].
  apply Z.eqb_eq in Hab. inversion Hproj; subst.
  destruct Hwf as (Hm & Hr & Ha & Hb & _).
  split; intro H.
  - lia.
  - subst. repeat split; lia || exact Ha.
Qed.

(** Congruence rounding helpers. *)

Definition round_up_mod (x rem modu : Z) : Z :=
  x + (rem - x) mod modu.

Definition round_down_mod (x rem modu : Z) : Z :=
  x - (x - rem) mod modu.

Lemma round_up_mod_ge : forall x rem modu,
  0 < modu -> x <= round_up_mod x rem modu.
Proof.
  intros x rem modu Hm. unfold round_up_mod.
  pose proof (Z.mod_pos_bound (rem - x) modu Hm). lia.
Qed.

Lemma round_up_mod_lt : forall x rem modu,
  0 < modu -> round_up_mod x rem modu < x + modu.
Proof.
  intros x rem modu Hm. unfold round_up_mod.
  pose proof (Z.mod_pos_bound (rem - x) modu Hm). lia.
Qed.

Lemma round_up_mod_mod : forall x rem modu,
  0 < modu -> 0 <= rem < modu ->
  (round_up_mod x rem modu) mod modu = rem.
Proof.
  intros x rem modu Hm Hr. unfold round_up_mod.
  rewrite Z.add_mod by lia.
  rewrite Z.mod_mod by lia.
  rewrite <- Z.add_mod by lia.
  replace (x + (rem - x)) with rem by lia.
  apply Z.mod_small; exact Hr.
Qed.

Lemma round_up_mod_least : forall x rem modu z,
  0 < modu -> 0 <= rem < modu ->
  x <= z -> z mod modu = rem ->
  round_up_mod x rem modu <= z.
Proof.
  intros x rem modu z Hm Hr Hxz Hzm.
  unfold round_up_mod.
  assert (Hdiff : (rem - x) mod modu = (z - x) mod modu).
  { rewrite <- Hzm.
    rewrite Zminus_mod. rewrite Z.mod_mod by lia.
    rewrite <- Zminus_mod. reflexivity. }
  rewrite Hdiff.
  pose proof (Z.div_mod (z - x) modu (ltac:(lia))) as Hdm.
  assert (Hq : 0 <= (z - x) / modu) by (apply Z.div_pos; lia).
  nia.
Qed.

Lemma round_down_mod_le : forall x rem modu,
  0 < modu -> round_down_mod x rem modu <= x.
Proof.
  intros x rem modu Hm. unfold round_down_mod.
  pose proof (Z.mod_pos_bound (x - rem) modu Hm). lia.
Qed.

Lemma round_down_mod_gt : forall x rem modu,
  0 < modu -> x - modu < round_down_mod x rem modu.
Proof.
  intros x rem modu Hm. unfold round_down_mod.
  pose proof (Z.mod_pos_bound (x - rem) modu Hm). lia.
Qed.

Lemma round_down_mod_mod : forall x rem modu,
  0 < modu -> 0 <= rem < modu ->
  (round_down_mod x rem modu) mod modu = rem.
Proof.
  intros x rem modu Hm Hr. unfold round_down_mod.
  rewrite Zminus_mod.
  rewrite Z.mod_mod by lia.
  rewrite <- Zminus_mod.
  replace (x - (x - rem)) with rem by lia.
  apply Z.mod_small; exact Hr.
Qed.

Lemma round_down_mod_greatest : forall x rem modu z,
  0 < modu -> 0 <= rem < modu ->
  z <= x -> z mod modu = rem ->
  z <= round_down_mod x rem modu.
Proof.
  intros x rem modu z Hm Hr Hzx Hzm.
  unfold round_down_mod.
  assert (Hdiff : (x - rem) mod modu = (x - z) mod modu).
  { rewrite <- Hzm.
    rewrite Zminus_mod. rewrite Z.mod_mod by lia.
    rewrite <- Zminus_mod. reflexivity. }
  rewrite Hdiff.
  pose proof (Z.div_mod (x - z) modu (ltac:(lia))) as Hdm.
  assert (Hq : 0 <= (x - z) / modu) by (apply Z.div_pos; lia).
  nia.
Qed.

Lemma wf_ival_in_inhabited : forall lo hi rem modu,
  wf_ival_in (IRange lo hi rem modu) ->
  exists z, gamma_ival_in (IRange lo hi rem modu) z.
Proof.
  intros [a|] [b|] rem modu (Hm & Hr & Ha & Hb & Hab).
  - exists a. simpl. repeat split; lia || exact Ha.
  - exists a. simpl. repeat split; lia || exact Ha.
  - exists b. simpl. repeat split; lia || exact Hb.
  - exists rem. simpl. repeat split. apply Z.mod_small; exact Hr.
Qed.

(** Bit-level memory and word helpers.
    For little-endian (le = true), word bit k (0 <= k < w) is integer bit k (LSB-first).
    For big-endian (le = false), word bit k (0 <= k < w) is integer bit (w - 1 - k) (MSB-first). *)

Definition bit_pos (le : bool) (w k : Z) : Z :=
  if le then k else w - 1 - k.

Lemma bit_pos_range : forall le w k,
  0 <= k < w -> 0 <= bit_pos le w k < w.
Proof.
  intros [] w k Hk; unfold bit_pos; lia.
Qed.

Lemma bit_pos_involutive : forall le w k,
  bit_pos le w (bit_pos le w k) = k.
Proof.
  intros [] w k; unfold bit_pos; lia.
Qed.

Definition cword_of_Z (le : bool) (w n : Z) : cword :=
  fun k => CB_bit (Z.testbit n (bit_pos le w k)).

Definition cword_zero : cword := fun _ => CB_bit false.

Definition cword_eq_on (w : Z) (cw1 cw2 : cword) : Prop :=
  forall k, 0 <= k < w -> cw1 k = cw2 k.

Lemma cword_eq_on_refl : forall w cw, cword_eq_on w cw cw.
Proof. intros w cw k _. reflexivity. Qed.

Lemma cword_eq_on_sym : forall w cw1 cw2,
  cword_eq_on w cw1 cw2 -> cword_eq_on w cw2 cw1.
Proof. intros w cw1 cw2 H k Hk. symmetry. exact (H k Hk). Qed.

Lemma cword_eq_on_trans : forall w cw1 cw2 cw3,
  cword_eq_on w cw1 cw2 -> cword_eq_on w cw2 cw3 -> cword_eq_on w cw1 cw3.
Proof. intros w cw1 cw2 cw3 H1 H2 k Hk. etransitivity; [apply H1 | apply H2]; exact Hk. Qed.

Lemma cword_of_Z_0 : forall le w,
  cword_eq_on w (cword_of_Z le w 0) cword_zero.
Proof.
  intros le w k Hk. unfold cword_of_Z, cword_zero.
  rewrite Z.bits_0. reflexivity.
Qed.

Definition cword_all_bits (w : Z) (cw : cword) : Prop :=
  forall k, 0 <= k < w -> exists b, cw k = CB_bit b.

Definition cword_has_uninit (w : Z) (cw : cword) : Prop :=
  exists k, 0 <= k < w /\ cw k = CB_uninit.

Definition cword_has_esc (w : Z) (cw : cword) : Prop :=
  exists k, 0 <= k < w /\ cw k = CB_esc.

Definition cword_slice (cw : cword) (start : Z) : cword :=
  fun j => cw (start + j).

Definition mem_read_slice (M : mem) (offset : Z) : cword :=
  fun k => M (offset + k).

Definition mem_write_slice (M : mem) (offset w : Z) (cw : cword) : mem :=
  fun p => if (offset <=? p) && (p <? offset + w) then cw (p - offset) else M p.

Lemma mem_read_write_same : forall M offset w cw,
  cword_eq_on w (mem_read_slice (mem_write_slice M offset w cw) offset) cw.
Proof.
  intros M offset w cw k Hk.
  unfold mem_read_slice, mem_write_slice.
  replace (offset <=? offset + k) with true by (symmetry; apply Z.leb_le; lia).
  replace (offset + k <? offset + w) with true by (symmetry; apply Z.ltb_lt; lia).
  simpl. f_equal. lia.
Qed.

Lemma mem_write_outside : forall M offset w cw p,
  (p < offset \/ offset + w <= p) ->
  mem_write_slice M offset w cw p = M p.
Proof.
  intros M offset w cw p Hp.
  unfold mem_write_slice.
  destruct Hp as [Hp | Hp].
  - replace (offset <=? p) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - replace (p <? offset + w) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. reflexivity.
Qed.

Lemma mem_read_slice_slice : forall M offset start,
  forall j, cword_slice (mem_read_slice M offset) start j = mem_read_slice M (offset + start) j.
Proof.
  intros M offset start j. unfold cword_slice, mem_read_slice. f_equal. lia.
Qed.

(** Integer bit-slice extraction matching endianness le. *)

Definition extract_shift (le : bool) (start stop size : Z) : Z :=
  if le then start else size - 1 - stop.

Definition extract_int (le : bool) (start stop size n : Z) : Z :=
  (Z.shiftr n (extract_shift le start stop size)) mod (2 ^ (stop - start + 1)).

Lemma extract_int_range : forall le start stop size n,
  start <= stop ->
  0 <= extract_int le start stop size n < 2 ^ (stop - start + 1).
Proof.
  intros le start stop size n Hss.
  unfold extract_int.
  apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma testbit_mod_pow2 : forall x w k,
  0 <= w -> 0 <= k ->
  Z.testbit (x mod (2 ^ w)) k = if k <? w then Z.testbit x k else false.
Proof.
  intros x w k Hw Hk.
  destruct (k <? w) eqn:Hlt.
  - apply Z.ltb_lt in Hlt. apply Z.mod_pow2_bits_low; lia.
  - apply Z.ltb_ge in Hlt. apply Z.mod_pow2_bits_high; lia.
Qed.

Lemma extract_int_testbit : forall le start stop size n j,
  0 <= start -> start <= stop -> stop < size ->
  0 <= j < stop - start + 1 ->
  Z.testbit (extract_int le start stop size n) (bit_pos le (stop - start + 1) j) =
  Z.testbit n (bit_pos le size (start + j)).
Proof.
  intros le start stop size n j Hs Hss Hsz Hj.
  set (w := stop - start + 1).
  assert (Hbp : 0 <= bit_pos le w j < w) by (apply bit_pos_range; exact Hj).
  unfold extract_int. fold w.
  rewrite testbit_mod_pow2 by lia.
  replace (bit_pos le w j <? w) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite Z.shiftr_spec by lia.
  f_equal.
  destruct le; unfold bit_pos, extract_shift, w; lia.
Qed.

Lemma cword_slice_of_Z : forall le start stop size n,
  0 <= start -> start <= stop -> stop < size ->
  cword_eq_on (stop - start + 1)
    (cword_slice (cword_of_Z le size n) start)
    (cword_of_Z le (stop - start + 1) (extract_int le start stop size n)).
Proof.
  intros le start stop size n Hs Hss Hsz j Hj.
  unfold cword_slice, cword_of_Z.
  f_equal. symmetry.
  apply extract_int_testbit; assumption.
Qed.

(** Bit-level shifting and disjoint-bit merging. *)

Definition cbit_merge (b1 b2 : cbit) : cbit :=
  match b1, b2 with
  | CB_bit x, CB_bit y => CB_bit (orb x y)
  | CB_esc, _ | _, CB_esc => CB_esc
  | CB_uninit, _ | _, CB_uninit => CB_uninit
  end.

Lemma cbit_merge_false_l : forall b, cbit_merge (CB_bit false) b = b.
Proof. intros [b| |]; reflexivity. Qed.

Lemma cbit_merge_false_r : forall b, cbit_merge b (CB_bit false) = b.
Proof. intros [[]| |]; reflexivity. Qed.

Lemma cbit_merge_comm : forall b1 b2, cbit_merge b1 b2 = cbit_merge b2 b1.
Proof.
  intros [x| |] [y| |]; simpl; try reflexivity.
  f_equal. apply orb_comm.
Qed.

Lemma cbit_merge_assoc : forall b1 b2 b3,
  cbit_merge (cbit_merge b1 b2) b3 = cbit_merge b1 (cbit_merge b2 b3).
Proof.
  intros [x| |] [y| |] [z| |]; simpl; try reflexivity.
  f_equal. symmetry. apply orb_assoc.
Qed.

Definition cword_merge (cw1 cw2 : cword) : cword :=
  fun k => cbit_merge (cw1 k) (cw2 k).

Lemma cword_merge_zero_l : forall w cw,
  cword_eq_on w (cword_merge cword_zero cw) cw.
Proof. intros w cw k _. apply cbit_merge_false_l. Qed.

Lemma cword_merge_zero_r : forall w cw,
  cword_eq_on w (cword_merge cw cword_zero) cw.
Proof. intros w cw k _. apply cbit_merge_false_r. Qed.

Lemma cword_merge_of_Z : forall le w n1 n2,
  cword_eq_on w
    (cword_merge (cword_of_Z le w n1) (cword_of_Z le w n2))
    (cword_of_Z le w (Z.lor n1 n2)).
Proof.
  intros le w n1 n2 k Hk.
  unfold cword_merge, cword_of_Z. simpl.
  f_equal. symmetry.
  apply Z.lor_spec.
Qed.

(** Place a sub-word of width (b - a + 1) into positions [a..b], zero-padded elsewhere. *)

Definition cword_place (a b : Z) (cw : cword) : cword :=
  fun k => if (a <=? k) && (k <=? b) then cw (k - a) else CB_bit false.

Definition place_shift (le : bool) (a b w_dst : Z) : Z :=
  if le then a else w_dst - 1 - b.

Lemma shiftl_mul_pow2 : forall n sh,
  0 <= sh -> Z.shiftl n sh = n * 2 ^ sh.
Proof.
  intros n sh Hsh. apply Z.shiftl_mul_pow2; exact Hsh.
Qed.

Lemma testbit_nonneg_above : forall n w k,
  0 <= n < 2 ^ w -> 0 <= w -> w <= k ->
  Z.testbit n k = false.
Proof.
  intros n w k Hn Hw Hk.
  destruct (Z.eq_dec n 0) as [-> | Hnz].
  - apply Z.bits_0.
  - apply Z.bits_above_log2; [lia|].
    assert (Hlog : Z.log2 n < w).
    { apply Z.log2_lt_pow2; lia. }
    lia.
Qed.

Lemma cword_place_of_Z : forall le a b w_dst n,
  0 <= a -> a <= b -> b < w_dst ->
  0 <= n < 2 ^ (b - a + 1) ->
  cword_eq_on w_dst
    (cword_place a b (cword_of_Z le (b - a + 1) n))
    (cword_of_Z le w_dst (Z.shiftl n (place_shift le a b w_dst))).
Proof.
  intros le a b w_dst n Ha Hab Hb Hn k Hk.
  unfold cword_place, cword_of_Z.
  assert (Hsh : 0 <= place_shift le a b w_dst) by (destruct le; unfold place_shift; lia).
  assert (Hbp : 0 <= bit_pos le w_dst k < w_dst) by (apply bit_pos_range; exact Hk).
  rewrite Z.shiftl_spec by lia.
  destruct ((a <=? k) && (k <=? b)) eqn:Hin.
  - apply andb_true_iff in Hin. destruct Hin as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    f_equal. f_equal.
    destruct le; unfold bit_pos, place_shift; lia.
  - apply andb_false_iff in Hin.
    f_equal. symmetry.
    destruct Hin as [Hlt | Hgt].
    + apply Z.leb_gt in Hlt.
      destruct le; unfold bit_pos, place_shift.
      * apply Z.testbit_neg_r. lia.
      * apply testbit_nonneg_above with (w := b - a + 1); [exact Hn | lia | lia].
    + apply Z.leb_gt in Hgt.
      destruct le; unfold bit_pos, place_shift.
      * apply testbit_nonneg_above with (w := b - a + 1); [exact Hn | lia | lia].
      * apply Z.testbit_neg_r. lia.
Qed.

Lemma cword_place_disjoint_merge : forall a1 b1 a2 b2 cw1 cw2 k,
  (b1 < a2 \/ b2 < a1) ->
  cword_merge (cword_place a1 b1 cw1) (cword_place a2 b2 cw2) k =
  if (a1 <=? k) && (k <=? b1) then cw1 (k - a1)
  else if (a2 <=? k) && (k <=? b2) then cw2 (k - a2)
  else CB_bit false.
Proof.
  intros a1 b1 a2 b2 cw1 cw2 k Hdisj.
  unfold cword_merge, cword_place.
  destruct ((a1 <=? k) && (k <=? b1)) eqn:H1.
  - apply andb_true_iff in H1; destruct H1 as [H1a H1b].
    apply Z.leb_le in H1a; apply Z.leb_le in H1b.
    replace ((a2 <=? k) && (k <=? b2)) with false.
    + apply cbit_merge_false_r.
    + symmetry. apply andb_false_iff.
      destruct Hdisj; [left; apply Z.leb_gt; lia | right; apply Z.leb_gt; lia].
  - destruct ((a2 <=? k) && (k <=? b2)) eqn:H2.
    + apply cbit_merge_false_l.
    + reflexivity.
Qed.

(** Disjoint-bit bitwise OR equals integer addition. *)

Lemma Z_lor_add_disjoint : forall x y,
  0 <= x -> 0 <= y ->
  Z.land x y = 0 ->
  Z.lor x y = x + y.
Proof.
  intros x y Hx Hy Hland.
  pose proof (Z.add_nocarry_lxor x y Hland) as Hxor.
  rewrite Hxor.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.lor_spec, Z.lxor_spec.
  assert (Hbit : Z.testbit (Z.land x y) n = false).
  { rewrite Hland. apply Z.bits_0. }
  rewrite Z.land_spec in Hbit.
  destruct (Z.testbit x n), (Z.testbit y n); simpl in *; congruence || reflexivity.
Qed.

Lemma Z_land_shift_disjoint : forall x y w sh,
  0 <= x < 2 ^ w -> 0 <= w -> w <= sh ->
  Z.land x (Z.shiftl y sh) = 0.
Proof.
  intros x y w sh Hx Hw Hsh.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_dec n sh) as [Hlt | Hge].
  - rewrite Z.shiftl_spec_low by exact Hlt. rewrite andb_false_r. reflexivity.
  - rewrite (testbit_nonneg_above x w n Hx Hw ltac:(lia)). reflexivity.
Qed.
