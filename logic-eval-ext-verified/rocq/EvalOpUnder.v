(** * EvalOpUnder: under-approximation of a read (eval_op.ml:206-232).

    [find_offsm_under] computes the values that a read of [size] bits
    at the offsets [{min + k * modu | k >= 0} /\ [min .. max]] of an
    offsetmap surely returns; eval_terms.ml uses it as the [eunder] field
    of a set term such as [t[1 .. 9]], which [\subset] compares with
    [V.is_included].  An offsetmap binding [(start, stop) -> (v, v_size,
    v_offset)] with [v_offset = 0] stores [v] at [start], [start + v_size],
    ..., the last copy possibly cut at [stop].

    The upstream [Interval] branch adds [v] when [v_size = size] and
    [start] is congruent to [min] modulo [modu]; it checks neither that a
    read offset lies on a copy of [v] nor that the copy is entire.  The
    verified branch picks the first read offset at or after [start] and
    checks both.  Offsets and sizes are in bits, as upstream.

    The file also gives [wrap_size_t] (eval_op.ml), the conversion of an
    integer to [size_t]. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Record binding : Type := mk_binding {
  b_start : Z;
  b_stop : Z;
  b_value : Z;
  b_vsize : Z;
  b_voffset : Z
}.

Definition offsetmap : Type := list binding.

(** A read of [size] bits at [o] surely returns [v]: it falls entirely on
    a whole copy of [v] in some binding. *)
Definition reads (om : offsetmap) (size o v : Z) : Prop :=
  exists bd, In bd om /\ b_value bd = v /\ b_voffset bd = 0 /\ b_vsize bd = size /\
    b_start bd <= o /\ o + size - 1 <= b_stop bd /\ (o - b_start bd) mod size = 0.

Definition read_offset (mn mx modu o : Z) : Prop :=
  exists k, 0 <= k /\ o = mn + k * modu /\ o <= mx.

(** Specification: every value of the under-approximation is returned by
    some read of the range. *)
Definition under_spec (f : offsetmap -> Z -> Z -> Z -> Z -> list Z) : Prop :=
  forall om mn mx modu size v,
    0 < modu -> 0 < size -> In v (f om mn mx modu size) ->
    exists o, read_offset mn mx modu o /\ reads om size o v.

Definition overlaps (mn mx : Z) (bd : binding) : bool :=
  (mn <=? b_stop bd) && (b_start bd <=? mx).

(** Upstream [Tr_offset.Interval] branch of [find_offsm_under]. *)
Definition under_upstream (om : offsetmap) (mn mx modu size : Z) : list Z :=
  fold_right (fun bd acc =>
    if overlaps mn mx bd && (b_voffset bd =? 0) && (b_vsize bd =? size)
       && ((b_start bd - mn) mod modu =? 0)
    then b_value bd :: acc else acc) [] om.

(** First read offset at or after [start]. *)
Definition first_read (mn modu start : Z) : Z :=
  if start <=? mn then mn else mn + ((start - mn + modu - 1) / modu) * modu.

Definition binding_ok (mn mx modu size : Z) (bd : binding) : bool :=
  let o := first_read mn modu (b_start bd) in
  (b_voffset bd =? 0) && (b_vsize bd =? size) &&
  (o <=? mx) && (o + size - 1 <=? b_stop bd) && ((o - b_start bd) mod size =? 0).

Definition under_fixed (om : offsetmap) (mn mx modu size : Z) : list Z :=
  fold_right (fun bd acc => if binding_ok mn mx modu size bd then b_value bd :: acc else acc) [] om.

Lemma first_read_ge : forall mn modu start,
  0 < modu -> start <= first_read mn modu start /\ mn <= first_read mn modu start.
Proof.
  intros mn modu start Hm. unfold first_read.
  destruct (Z.leb_spec start mn); [lia |].
  set (a := start - mn).
  assert (Ha : 0 < a) by (unfold a; lia).
  pose proof (Z.div_mod (a + modu - 1) modu ltac:(lia)) as Hd.
  pose proof (Z.mod_pos_bound (a + modu - 1) modu Hm) as Hb.
  assert (0 <= (a + modu - 1) / modu) by (apply Z.div_pos; lia).
  nia.
Qed.

Lemma first_read_offset : forall mn mx modu start,
  0 < modu -> first_read mn modu start <= mx -> read_offset mn mx modu (first_read mn modu start).
Proof.
  intros mn mx modu start Hm Hle. unfold read_offset, first_read in *.
  destruct (Z.leb_spec start mn).
  - exists 0. split; [lia | split; [ring | exact Hle]].
  - exists ((start - mn + modu - 1) / modu). split; [apply Z.div_pos; lia | split; [reflexivity | exact Hle]].
Qed.

Theorem under_fixed_satisfies_spec : under_spec under_fixed.
Proof.
  intros om mn mx modu size v Hm Hs Hin.
  induction om as [| bd om IH]; simpl in Hin; [contradiction |].
  destruct (binding_ok mn mx modu size bd) eqn:E.
  - destruct Hin as [Hv | Hin].
    + unfold binding_ok in E.
      repeat (apply andb_true_iff in E as [E ?]).
      match goal with H : ((_ - _) mod size =? 0) = true |- _ => apply Z.eqb_eq in H end.
      exists (first_read mn modu (b_start bd)).
      split.
      * apply first_read_offset; [exact Hm | apply Z.leb_le; assumption].
      * exists bd. pose proof (first_read_ge mn modu (b_start bd) Hm).
        repeat match goal with
               | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
               | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
               end.
        split; [left; reflexivity |]. split; [exact Hv |].
        repeat split; try assumption; lia.
    + destruct (IH Hin) as [o [Ho [bd' [Hb Hr]]]].
      exists o. split; [exact Ho | exists bd'; split; [right; exact Hb | exact Hr]].
  - destruct (IH Hin) as [o [Ho [bd' [Hb Hr]]]].
    exists o. split; [exact Ho | exists bd'; split; [right; exact Hb | exact Hr]].
Qed.

(** The offsetmap of [int ia[16] = {7, 7}] after [((unsigned char * )ia)[6] = 1]
    (bits): [ia[0]] and the low half of [ia[1]] keep the copies of [7],
    bits 48-55 hold [1], bits 56-63 hold the end of a copy of [7]. *)
Definition om_partial : offsetmap :=
  [ mk_binding 0 47 7 32 0;
    mk_binding 48 55 1 8 0;
    mk_binding 56 63 7 32 24;
    mk_binding 64 511 0 32 0 ].

(** Reads of [ia[1 .. 9]]: 32-bit reads at bits 32, 64, ..., 288. *)
Lemma under_upstream_partial : In 7 (under_upstream om_partial 32 288 32 32).
Proof. vm_compute. left. reflexivity. Qed.

Lemma under_fixed_partial : ~ In 7 (under_fixed om_partial 32 288 32 32).
Proof. vm_compute. intuition discriminate. Qed.

Lemma no_read_of_7 : forall o, read_offset 32 288 32 o -> ~ reads om_partial 32 o 7.
Proof.
  intros o [k [Hk [Ho Hle]]] [bd [Hin [Hv [Hvo [Hvs [H1 [H2 H3]]]]]]].
  simpl in Hin.
  subst o. destruct Hin as [<- | [<- | [<- | [<- | []]]]]; cbn [b_start b_stop b_value b_vsize b_voffset] in *; try discriminate; lia.
Qed.

(** [wrap_size_t]: the conversion of a mathematical integer to the
    unsigned [size_t] of [bits] bits, as C99 6.3.1.3 defines it. *)
Definition wrap_size_t (bits z : Z) : Z := z mod 2 ^ bits.

Theorem wrap_size_t_range : forall bits z, 0 <= bits ->
  0 <= wrap_size_t bits z < 2 ^ bits /\ exists k, z = wrap_size_t bits z + k * 2 ^ bits.
Proof.
  intros bits z Hb. unfold wrap_size_t.
  assert (Hp : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.mod_pos_bound; exact Hp |].
  exists (z / 2 ^ bits). pose proof (Z.div_mod z (2 ^ bits) ltac:(lia)). lia.
Qed.
