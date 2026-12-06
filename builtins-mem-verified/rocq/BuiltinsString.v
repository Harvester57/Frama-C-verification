(** * BuiltinsString: verified string and memory-search builtins ([builtins_string.ml]).

    Implements and proves well-formedness and bit-level soundness against
    [BuiltinsMemTypes.concrete_scan_spec] for all Frama-C 34.0~beta Eva Cvalue
    string/wide-string builtins:
    - [builtin_strlen], [builtin_strnlen], [builtin_memchr],
      [builtin_memchr_off], [builtin_rawmemchr], [builtin_strchr],
      [builtin_wcslen], [builtin_wcschr], [builtin_wmemchr],
      [builtin_wmemchr_off].

    Fixes three confirmed live Frama-C 34.0~beta defects:
    - BMEM-03 (#51, [builtins_string.ml:66-68]): [read_exact_char] rounds UP
      to the next matching offset [>= max_from] via [round_up_mod] (and bounds
      length with [<= Z.max start_len (modu - 1)]), preventing unsound truncation;
    - BMEM-04 (#52, [builtins_string.ml:298]): [return_pointer] adds [NULL -> 0]
      via [ab_add_null_zero] ([ii_hull] join), preserving non-zero absolute
      addresses on [base_null];
    - BMEM-05 (#53, [builtins_string.ml:302-305]): [return_top] is total on
      [ABTop BSTop] garbled mixes without raising [Error_Top].

    All definitions are strictly non-dependent and extractable without
    [Obj.magic] or [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Result/accumulator types and bit-level character conversion    *)
(** ========================================================================= *)

Definition sr_empty : str_search_res :=
  mk_str_res false IBot IBot false.

Definition sr_join (a b : str_search_res) : str_search_res :=
  mk_str_res
    (sr_null a || sr_null b)
    (LocationsSpec.ii_hull (sr_offset a) (sr_offset b))
    (LocationsSpec.ii_hull (sr_length a) (sr_length b))
    (sr_alarm a || sr_alarm b).

Definition wf_str_res (r : str_search_res) : Prop :=
  wf_ival_in (sr_offset r) /\ wf_ival_in (sr_length r).

Lemma sr_empty_wf : wf_str_res sr_empty.
Proof. split; exact I. Qed.

Lemma sr_join_wf : forall a b,
  wf_str_res a -> wf_str_res b -> wf_str_res (sr_join a b).
Proof.
  intros a b [Ha1 Ha2] [Hb1 Hb2]. split; apply LocationsSpec.ii_hull_wf; assumption.
Qed.

Lemma sr_join_null_l : forall a b, sr_null a = true -> sr_null (sr_join a b) = true.
Proof. intros a b H. unfold sr_join. simpl. rewrite H. reflexivity. Qed.

Lemma sr_join_null_r : forall a b, sr_null b = true -> sr_null (sr_join a b) = true.
Proof. intros a b H. unfold sr_join. simpl. rewrite H, orb_true_r. reflexivity. Qed.

Lemma sr_join_offset_l : forall a b z,
  gamma_ival_in (sr_offset a) z -> gamma_ival_in (sr_offset (sr_join a b)) z.
Proof. intros a b z H. unfold sr_join. simpl. apply LocationsSpec.ii_hull_sound. left. exact H. Qed.

Lemma sr_join_offset_r : forall a b z,
  gamma_ival_in (sr_offset b) z -> gamma_ival_in (sr_offset (sr_join a b)) z.
Proof. intros a b z H. unfold sr_join. simpl. apply LocationsSpec.ii_hull_sound. right. exact H. Qed.

Lemma sr_join_length_l : forall a b z,
  gamma_ival_in (sr_length a) z -> gamma_ival_in (sr_length (sr_join a b)) z.
Proof. intros a b z H. unfold sr_join. simpl. apply LocationsSpec.ii_hull_sound. left. exact H. Qed.

Lemma sr_join_length_r : forall a b z,
  gamma_ival_in (sr_length b) z -> gamma_ival_in (sr_length (sr_join a b)) z.
Proof. intros a b z H. unfold sr_join. simpl. apply LocationsSpec.ii_hull_sound. right. exact H. Qed.

Record str_search_acc : Type := mk_str_acc {
  sa_read : str_search_res;
  sa_from : ival_in;
  sa_stop : bool
}.

Definition wf_str_acc (a : str_search_acc) : Prop :=
  wf_str_res (sa_read a) /\ wf_ival_in (sa_from a).

Definition pos_min_int (iv : ival_in) : Z :=
  match ii_min iv with
  | Some i => Z.max 0 i
  | None => 0
  end.

Lemma pos_min_int_nonneg : forall iv, 0 <= pos_min_int iv.
Proof. intro iv. unfold pos_min_int. destruct (ii_min iv); lia. Qed.

Lemma pos_min_int_le : forall iv z,
  0 <= z -> gamma_ival_in iv z -> pos_min_int iv <= z.
Proof.
  intros [| [a |] hi r m] z Hz Hg; unfold pos_min_int; simpl in *; try contradiction; try lia.
Qed.

Definition v_scalar_to_ival (s : v_scalar) : ival_in :=
  match s with
  | VBot => IBot
  | VZero => ii_zero
  | VInt lo hi r m => IRange lo hi r m
  | VTop => LocationsSpec.ii_top
  end.

Lemma v_scalar_to_ival_wf : forall v, wf_vou v -> wf_ival_in (v_scalar_to_ival (vou_val v)).
Proof.
  intros [f [| | lo hi r m |]] Hw; simpl in *;
    [exact I | apply ii_zero_wf | exact Hw | exact LocationsSpec.ii_top_wf].
Qed.

Lemma bits_eq_mod_pow2 : forall w x y,
  0 < w ->
  (forall j, 0 <= j < w -> Z.testbit x j = Z.testbit y j) ->
  x mod (2 ^ w) = y mod (2 ^ w).
Proof.
  intros w x y Hw Hbits.
  apply Z.bits_inj'. intros j Hj.
  destruct (Z.lt_ge_cases j w) as [Hlt | Hge].
  - rewrite !Z.mod_pow2_bits_low by lia. apply Hbits. lia.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma bits_eq_c_wrap : forall w signed x y,
  0 < w ->
  (forall j, 0 <= j < w -> Z.testbit x j = Z.testbit y j) ->
  c_wrap_int w signed x = c_wrap_int w signed y.
Proof.
  intros w signed x y Hw Hbits.
  assert (Hmod : x mod (2 ^ w) = y mod (2 ^ w)) by (apply bits_eq_mod_pow2; assumption).
  assert (Hu : c_wrap_int w false x = c_wrap_int w false y).
  { unfold c_wrap_int. destruct (Z.leb_spec w 0); [lia | exact Hmod]. }
  destruct signed; [apply c_wrap_int_mod_equiv; assumption | exact Hu].
Qed.

Lemma c_wrap_int_0 : forall w signed, 0 < w -> c_wrap_int w signed 0 = 0.
Proof.
  intros w signed Hw. apply c_wrap_int_id; [exact Hw |].
  destruct signed.
  - assert (0 < 2 ^ (w - 1)) by (apply Z.pow_pos_nonneg; lia). lia.
  - assert (0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

(** Key bridge: reading a concrete character [vc] from a memory covered by
    abstract value [v] yields an [ival_in] containing [vc] after casting. *)
Lemma gamma_v_char_to_ival : forall le M o w signed v vc,
  wf_vou v ->
  mem_char_at le M o w signed vc ->
  gamma_v le w v (mem_read_slice M o) ->
  ival_in_is_bottom (v_scalar_to_ival (vou_val v)) = false /\
  gamma_ival_in (ii_cast_int w signed (v_scalar_to_ival (vou_val v))) vc.
Proof.
  intros le M o w signed v vc Hwv (Hw & Hwrap & Hceq) Hgv.
  pose proof (gamma_v_eq_on le w v _ _ Hceq Hgv) as Hgcw.
  destruct v as [f [| | lo hi r m |]]; simpl in *.
  - exfalso. specialize (Hgcw 0 ltac:(lia)). unfold cword_of_Z in Hgcw. exact Hgcw.
  - split; [reflexivity |].
    assert (Hbits : forall j, 0 <= j < w -> Z.testbit vc j = Z.testbit 0 j).
    { intros j Hj.
      pose proof (bit_pos_range le w j Hj) as Hk.
      specialize (Hgcw (bit_pos le w j) Hk).
      unfold cword_of_Z in Hgcw. rewrite bit_pos_involutive in Hgcw.
      rewrite Z.bits_0. exact Hgcw. }
    assert (Hvc0 : vc = 0).
    { rewrite <- Hwrap. rewrite (bits_eq_c_wrap w signed vc 0 Hw Hbits).
      apply c_wrap_int_0; exact Hw. }
    rewrite Hvc0, <- (c_wrap_int_0 w signed Hw).
    apply ii_cast_int_sound; [exact Hw | apply ii_zero_wf | apply ii_zero_gamma; reflexivity].
  - split; [reflexivity |].
    destruct Hgcw as [n [Hgn Hk]].
    assert (Hbits : forall j, 0 <= j < w -> Z.testbit vc j = Z.testbit n j).
    { intros j Hj.
      pose proof (bit_pos_range le w j Hj) as Hkr.
      specialize (Hk (bit_pos le w j) Hkr).
      unfold cword_of_Z in Hk. rewrite bit_pos_involutive in Hk. exact Hk. }
    rewrite <- Hwrap. rewrite (bits_eq_c_wrap w signed vc n Hw Hbits).
    apply ii_cast_int_sound; [exact Hw | exact Hwv | exact Hgn].
  - split; [reflexivity |].
    rewrite <- Hwrap.
    apply ii_cast_int_sound; [exact Hw | exact LocationsSpec.ii_top_wf | apply LocationsSpec.ii_top_gamma].
Qed.

(** ========================================================================= *)
(** Section 2: [str_break], fixed [read_exact_char], [check_limit],           *)
(**            [read_one_char], [read_char]                                   *)
(** ========================================================================= *)

Definition str_break (offset from : ival_in) (read : str_search_res) : str_search_acc :=
  match ii_max offset with
  | Some max_off =>
      let from' := ii_backward_gt from max_off in
      mk_str_acc read from' (ival_in_is_bottom from')
  | None =>
      mk_str_acc read IBot true
  end.

Lemma str_break_wf : forall offset from read,
  wf_str_res read -> wf_str_acc (str_break offset from read).
Proof.
  intros offset from read Hr. unfold str_break.
  destruct (ii_max offset) as [mx |]; split; try exact Hr;
    [apply ii_backward_gt_wf | exact I].
Qed.

(** Corrected [read_exact_char]:
    1. Rounds UP to the first offset in [offset] that is [>= Z.max max_from min_off]
       via [round_up_mod] (fixing BMEM-03 #51, [builtins_string.ml:66-68]).
    2. Caps non-singleton length by [<= Z.max (a - min_from) (modu - 1)]
       (fixing the off-by-one [Rlt] when [start_length >= modu]). *)
Definition read_exact_char (offset from : ival_in) : ival_in * ival_in :=
  match offset with
  | IBot => (IBot, IBot)
  | IRange lo_off _ rem modu =>
      let offset' :=
        if modu <=? 0 then IBot
        else
          match ii_max from with
          | Some max_from =>
              let target := Z.max max_from (pos_min_int offset) in
              let first_ge := round_up_mod target (rem mod modu) modu in
              ii_backward_le offset first_ge
          | None => offset
          end in
      let len0 := ii_sub offset' from in
      match ival_in_project_singleton offset' with
      | Some _ => (offset', len0)
      | None =>
          match lo_off, ii_min from with
          | Some a, Some min_from =>
              let start_len := a - min_from in
              let max_len := Z.max start_len (modu - 1) in
              (offset', ii_backward_le len0 max_len)
          | _, _ => (offset', len0)
          end
      end
  end.

Lemma read_exact_char_wf : forall offset from,
  wf_ival_in offset -> wf_ival_in from ->
  wf_ival_in (fst (read_exact_char offset from)) /\
  wf_ival_in (snd (read_exact_char offset from)).
Proof.
  intros [| lo hi r m] from Hwo Hwf; [simpl; auto |].
  unfold read_exact_char.
  destruct (m <=? 0) eqn:Em.
  - apply Z.leb_le in Em. destruct Hwo as [Hm _]. lia.
  - set (offset' := match ii_max from with
                    | Some max_from =>
                        ii_backward_le (IRange lo hi r m)
                          (round_up_mod (Z.max max_from (pos_min_int (IRange lo hi r m))) (r mod m) m)
                    | None => IRange lo hi r m
                    end).
    assert (Hwo' : wf_ival_in offset').
    { unfold offset'. destruct (ii_max from); [apply ii_backward_le_wf | exact Hwo]. }
    destruct (ival_in_project_singleton offset'); simpl.
    + split; [exact Hwo' | apply ii_sub_wf].
    + destruct lo, (ii_min from); simpl; split; try exact Hwo';
        first [apply ii_backward_le_wf | apply ii_sub_wf].
Qed.

(** Soundness of fixed [read_exact_char] (BMEM-03 #51 fix):
    if [o_stop] is the FIRST element of [offset] with [o_start <= o_stop],
    then both [o_stop] and [o_stop - o_start] are preserved. *)
Theorem read_exact_char_periodic_sound : forall offset from o_start o_stop,
  wf_ival_in offset -> wf_ival_in from ->
  0 <= o_start -> o_start <= o_stop ->
  gamma_ival_in from o_start ->
  gamma_ival_in offset o_stop ->
  (forall o', gamma_ival_in offset o' -> o_start <= o' -> o_stop <= o') ->
  gamma_ival_in (fst (read_exact_char offset from)) o_stop /\
  gamma_ival_in (snd (read_exact_char offset from)) (o_stop - o_start).
Proof.
  intros [| lo hi r m] from o_start o_stop Hwo Hwf Hs0 Hle Hgs Hgst Hmin;
    [contradiction |].
  pose proof Hwo as Hwo'.
  destruct Hwo as (Hm & Hr & Hclo & Hchi & Hord).
  rename Hwo' into Hwo.
  unfold read_exact_char.
  replace (m <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
  rewrite Z.mod_small by exact Hr.
  set (offset' := match ii_max from with
                  | Some max_from =>
                      ii_backward_le (IRange lo hi r m)
                        (round_up_mod (Z.max max_from (pos_min_int (IRange lo hi r m))) r m)
                  | None => IRange lo hi r m
                  end).
  assert (Hwo' : wf_ival_in offset').
  { unfold offset'. destruct (ii_max from); [apply ii_backward_le_wf | exact Hwo]. }
  assert (Hgo' : gamma_ival_in offset' o_stop).
  { unfold offset'. destruct (ii_max from) as [max_from |] eqn:Emx; [| exact Hgst].
    pose proof (ii_max_sound from max_from o_start Emx Hgs) as Hsmx.
    set (target := Z.max max_from (pos_min_int (IRange lo hi r m))).
    set (fg := round_up_mod target r m).
    assert (Hfg_ge : target <= fg) by (apply round_up_mod_ge; exact Hm).
    assert (Hfg_mod : fg mod m = r) by (apply round_up_mod_mod; assumption).
    assert (Hst_le : o_stop <= fg).
    { destruct hi as [b |].
      - destruct (Z_le_gt_dec fg b) as [Hfgb | Hfgb].
        + apply Hmin; [| unfold target in *; lia].
          simpl. repeat split; [| exact Hfgb | exact Hfg_mod].
          destruct lo as [a |]; simpl; [| exact I].
          unfold pos_min_int in target. simpl in target. unfold target in Hfg_ge. lia.
        + destruct Hgst as (_ & Hhb & _). simpl in Hhb. lia.
      - apply Hmin; [| unfold target in *; lia].
        simpl. split; [| split; [exact I | exact Hfg_mod]].
        destruct lo as [a |]; simpl; [| exact I].
        unfold pos_min_int in target. simpl in target. unfold target in Hfg_ge. lia. }
    apply ii_backward_le_sound; [exact Hwo | exact Hgst | exact Hst_le]. }
  assert (Hlen0 : gamma_ival_in (ii_sub offset' from) (o_stop - o_start))
    by (apply ii_sub_sound; assumption).
  destruct (ival_in_project_singleton offset'); simpl; [auto |].
  destruct lo as [a |], (ii_min from) as [min_from |] eqn:Emn; simpl; try auto.
  split; [exact Hgo' |].
  apply ii_backward_le_sound; [apply ii_sub_wf | exact Hlen0 |].
  pose proof (ii_min_sound from min_from o_start Emn Hgs) as Hsmn.
  destruct (Z_le_gt_dec o_start a) as [Hsa | Hsa].
  - assert (Hga : gamma_ival_in (IRange (Some a) hi r m) a).
    { simpl. repeat split; [lia | | exact Hclo].
      destruct hi as [b |]; simpl in *; exact Hord. }
    pose proof (Hmin a Hga Hsa) as Hst_a. lia.
  - set (o1 := round_up_mod o_start r m).
    assert (Ho1_ge : o_start <= o1) by (apply round_up_mod_ge; exact Hm).
    assert (Ho1_lt : o1 < o_start + m) by (apply round_up_mod_lt; exact Hm).
    assert (Ho1_mod : o1 mod m = r) by (apply round_up_mod_mod; assumption).
    destruct Hgst as (_ & Hst_hi & Hst_mod).
    assert (Ho1_le_st : o1 <= o_stop) by (apply round_up_mod_least; assumption).
    assert (Hgo1 : gamma_ival_in (IRange (Some a) hi r m) o1).
    { simpl. split; [lia | split; [| exact Ho1_mod]].
      destruct hi as [b |]; simpl in *; lia || exact I. }
    pose proof (Hmin o1 Hgo1 Ho1_ge) as Hst_le_o1. lia.
Qed.

Definition check_limit (kind : str_search_kind) (offset from : ival_in)
  (r : str_search_res) : str_search_res :=
  match sk_limit kind with
  | None => r
  | Some lim =>
      let off1 := ii_add_singleton (sk_char_bits kind) offset in
      let len1 := ii_sub off1 from in
      let lim_reached :=
        match ii_max len1 with
        | Some mx => ii_backward_le lim mx
        | None => lim
        end in
      if ival_in_is_bottom lim_reached then r
      else
        mk_str_res true (sr_offset r)
          (LocationsSpec.ii_hull (sr_length r) lim_reached) (sr_alarm r)
  end.

Lemma check_limit_wf : forall kind offset from r,
  wf_ival_in (match sk_limit kind with Some l => l | None => IBot end) ->
  wf_str_res r ->
  wf_str_res (check_limit kind offset from r).
Proof.
  intros kind offset from r Hwl [Ho Hl]. unfold check_limit.
  destruct (sk_limit kind) as [lim |]; [| split; assumption].
  set (lim_reached := match ii_max (ii_sub (ii_add_singleton (sk_char_bits kind) offset) from) with
                      | Some mx => ii_backward_le lim mx
                      | None => lim
                      end).
  assert (Hwlr : wf_ival_in lim_reached).
  { unfold lim_reached. destruct (ii_max _); [apply ii_backward_le_wf | exact Hwl]. }
  destruct (ival_in_is_bottom lim_reached); split; try assumption.
  apply LocationsSpec.ii_hull_wf; assumption.
Qed.

Lemma check_limit_mono : forall kind offset from r,
  (sr_null r = true -> sr_null (check_limit kind offset from r) = true) /\
  (forall z, gamma_ival_in (sr_offset r) z -> gamma_ival_in (sr_offset (check_limit kind offset from r)) z) /\
  (forall z, gamma_ival_in (sr_length r) z -> gamma_ival_in (sr_length (check_limit kind offset from r)) z).
Proof.
  intros kind offset from r. unfold check_limit.
  destruct (sk_limit kind) as [lim |]; [| repeat split; auto].
  destruct (ival_in_is_bottom _); repeat split; auto.
  intros z Hz. simpl. apply LocationsSpec.ii_hull_sound. left. exact Hz.
Qed.

Lemma check_limit_hit : forall kind offset from r lim o_pos o_start lim_bits,
  sk_limit kind = Some lim ->
  wf_ival_in offset -> wf_ival_in from -> wf_ival_in lim ->
  gamma_ival_in offset o_pos ->
  gamma_ival_in from o_start ->
  gamma_ival_in lim lim_bits ->
  lim_bits = o_pos + sk_char_bits kind - o_start ->
  sr_null (check_limit kind offset from r) = true /\
  gamma_ival_in (sr_length (check_limit kind offset from r)) lim_bits.
Proof.
  intros kind offset from r lim o_pos o_start lim_bits Hlim Hwo Hwf Hwl Hgo Hgs Hgl Heq.
  unfold check_limit. rewrite Hlim.
  set (off1 := ii_add_singleton (sk_char_bits kind) offset).
  set (len1 := ii_sub off1 from).
  assert (Hgo1 : gamma_ival_in off1 (sk_char_bits kind + o_pos))
    by (apply ii_add_singleton_sound; assumption).
  assert (Hglen : gamma_ival_in len1 lim_bits).
  { replace lim_bits with (sk_char_bits kind + o_pos - o_start) by lia.
    apply ii_sub_sound; [apply ii_add_singleton_wf | exact Hwf | exact Hgo1 | exact Hgs]. }
  set (lim_reached := match ii_max len1 with Some mx => ii_backward_le lim mx | None => lim end).
  assert (Hglr : gamma_ival_in lim_reached lim_bits).
  { unfold lim_reached. destruct (ii_max len1) as [mx |] eqn:Emx; [| exact Hgl].
    apply ii_backward_le_sound; [exact Hwl | exact Hgl | exact (ii_max_sound _ _ _ Emx Hglen)]. }
  destruct lim_reached as [| lo hi rm md]; [contradiction |].
  simpl. split; [reflexivity |].
  apply LocationsSpec.ii_hull_sound. right. exact Hglr.
Qed.

Definition read_one_char (kind : str_search_kind) (offset from : ival_in)
  (cval : v_or_uninit) : str_search_acc :=
  let alarm := negb (v_init (vou_flags cval)) || v_esc (vou_flags cval) in
  let raw_iv := v_scalar_to_ival (vou_val cval) in
  if ival_in_is_bottom raw_iv then
    str_break offset from (mk_str_res false IBot IBot alarm)
  else
    let iv := ii_cast_int (sk_char_bits kind) (sk_signed kind) raw_iv in
    let null := sk_stop_at_0 kind && ii_contains_zero iv in
    let '(read, found) :=
      if negb (ii_intersects iv (sk_search kind)) then
        (mk_str_res null IBot IBot alarm, false)
      else
        let exact :=
          ii_eqb iv (sk_search kind) &&
          match ival_in_project_singleton iv with Some _ => true | None => false end in
        let '(off', len') :=
          if exact then read_exact_char offset from
          else (offset, ii_sub offset from) in
        (mk_str_res null off' len' alarm, exact) in
    if found || (sk_stop_at_0 kind && LocationsSpec.ii_is_zero iv) then
      str_break offset from read
    else
      mk_str_acc (check_limit kind offset from read) from false.

Definition read_char (kind : str_search_kind) (offset : ival_in)
  (cval : v_or_uninit) (acc : str_search_acc) : str_search_acc :=
  let na := read_one_char kind offset (sa_from acc) cval in
  mk_str_acc (sr_join (sa_read acc) (sa_read na)) (sa_from na) (sa_stop na).

Definition wf_str_kind (k : str_search_kind) : Prop :=
  0 < sk_char_bits k /\
  wf_ival_in (sk_search k) /\
  match sk_limit k with Some l => wf_ival_in l | None => True end.

Lemma read_one_char_wf : forall kind offset from cval,
  wf_str_kind kind -> wf_ival_in offset -> wf_ival_in from -> wf_vou cval ->
  wf_str_acc (read_one_char kind offset from cval).
Proof.
  intros kind offset from cval (Hw & Hws & Hwl) Hwo Hwf Hwc.
  unfold read_one_char.
  destruct (ival_in_is_bottom (v_scalar_to_ival (vou_val cval))).
  - apply str_break_wf. split; exact I.
  - set (iv := ii_cast_int (sk_char_bits kind) (sk_signed kind) (v_scalar_to_ival (vou_val cval))).
    assert (Hread_wf :
      let '(read, _) :=
        if negb (ii_intersects iv (sk_search kind)) then
          (mk_str_res (sk_stop_at_0 kind && ii_contains_zero iv) IBot IBot
             (negb (v_init (vou_flags cval)) || v_esc (vou_flags cval)), false)
        else
          let exact :=
            ii_eqb iv (sk_search kind) &&
            match ival_in_project_singleton iv with Some _ => true | None => false end in
          let '(off', len') :=
            if exact then read_exact_char offset from
            else (offset, ii_sub offset from) in
          (mk_str_res (sk_stop_at_0 kind && ii_contains_zero iv) off' len'
             (negb (v_init (vou_flags cval)) || v_esc (vou_flags cval)), exact) in
      wf_str_res read).
    { destruct (negb (ii_intersects iv (sk_search kind))); [split; exact I |].
      destruct (ii_eqb iv (sk_search kind) && match ival_in_project_singleton iv with Some _ => true | None => false end).
      - pose proof (read_exact_char_wf offset from Hwo Hwf) as [H1 H2].
        destruct (read_exact_char offset from); split; assumption.
      - split; [exact Hwo | apply ii_sub_wf]. }
    set (rf := if negb (ii_intersects iv (sk_search kind)) then _ else _) in *.
    destruct rf as [read found].
    destruct (found || (sk_stop_at_0 kind && LocationsSpec.ii_is_zero iv)).
    + apply str_break_wf; exact Hread_wf.
    + split; [| exact Hwf]. apply check_limit_wf; [destruct (sk_limit kind); [exact Hwl | exact I] | exact Hread_wf].
Qed.

Lemma read_char_wf : forall kind offset cval acc,
  wf_str_kind kind -> wf_ival_in offset -> wf_vou cval -> wf_str_acc acc ->
  wf_str_acc (read_char kind offset cval acc).
Proof.
  intros kind offset cval acc Hk Hwo Hwc [Har Haf].
  unfold read_char.
  pose proof (read_one_char_wf kind offset (sa_from acc) cval Hk Hwo Haf Hwc) as [Hnr Hnf].
  split; [apply sr_join_wf; assumption | exact Hnf].
Qed.

(** Key behavioral lemmas for [read_one_char]:
    (1) Non-stopping char in [cval] prevents [break].
    (2) If [max(offset) < o_start], [str_break] keeps [o_start] in [sa_from] and [sa_stop = false].
    (3) At [o_stop], [read_one_char] records [Found], [NotFound]-NUL, or [NotFound]-limit. *)
Lemma read_one_char_nonstop : forall le M o kind offset from cval vc target,
  wf_str_kind kind -> wf_ival_in offset -> wf_ival_in from -> wf_vou cval ->
  gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
  mem_char_at le M o (sk_char_bits kind) (sk_signed kind) vc ->
  gamma_v le (sk_char_bits kind) cval (mem_read_slice M o) ->
  vc <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target ->
  (sk_stop_at_0 kind = true -> vc <> 0) ->
  let na := read_one_char kind offset from cval in
  sa_from na = from /\ sa_stop na = false.
Proof.
  intros le M o kind offset from cval vc target (Hw & Hws & _) Hwo Hwf Hwc Hgt Hmc Hgv Hnet Hne0.
  destruct (gamma_v_char_to_ival le M o _ _ cval vc Hwc Hmc Hgv) as [Hnb Hgiv].
  unfold read_one_char. rewrite Hnb.
  set (iv := ii_cast_int (sk_char_bits kind) (sk_signed kind) (v_scalar_to_ival (vou_val cval))) in *.
  assert (Hwiv : wf_ival_in iv) by (apply ii_cast_int_wf, v_scalar_to_ival_wf; exact Hwc).
  assert (Hnot_z : sk_stop_at_0 kind && LocationsSpec.ii_is_zero iv = false).
  { destruct (sk_stop_at_0 kind) eqn:Es0; [| reflexivity].
    cbn [andb]. destruct (LocationsSpec.ii_is_zero iv) eqn:Ez; [| reflexivity].
    exfalso. apply (Hne0 eq_refl). exact (LocationsSpec.ii_is_zero_spec iv vc Ez Hgiv). }
  destruct (negb (ii_intersects iv (sk_search kind))).
  - rewrite Hnot_z. simpl. auto.
  - assert (Hnot_ex : ii_eqb iv (sk_search kind) &&
      match ival_in_project_singleton iv with Some _ => true | None => false end = false).
    { destruct (ii_eqb iv (sk_search kind)) eqn:Eeq; [| reflexivity].
      apply ii_eqb_spec in Eeq.
      destruct (ival_in_project_singleton iv) as [s |] eqn:Es; [| reflexivity].
      exfalso.
      pose proof (proj1 (ival_in_project_singleton_spec iv s Hwiv Es vc) Hgiv) as E1.
      rewrite <- Eeq in Hgt.
      pose proof (proj1 (ival_in_project_singleton_spec iv s Hwiv Es _) Hgt) as E2.
      congruence. }
    rewrite Hnot_ex, Hnot_z. simpl. auto.
Qed.

Lemma read_one_char_before_start : forall kind offset from cval o_start mx,
  wf_ival_in from -> gamma_ival_in from o_start ->
  ii_max offset = Some mx -> mx < o_start ->
  let na := read_one_char kind offset from cval in
  gamma_ival_in (sa_from na) o_start /\ sa_stop na = false.
Proof.
  intros kind offset from cval o_start mx Hwf Hgs Emx Hlt.
  assert (Hbrk : forall r, gamma_ival_in (sa_from (str_break offset from r)) o_start /\
                           sa_stop (str_break offset from r) = false).
  { intro r. unfold str_break. rewrite Emx. simpl.
    pose proof (ii_backward_gt_sound from mx o_start Hwf Hgs Hlt) as Hg'.
    split; [exact Hg' | destruct (ii_backward_gt from mx); [contradiction | reflexivity]]. }
  unfold read_one_char.
  destruct (ival_in_is_bottom _); [apply Hbrk |].
  set (rf := if negb _ then _ else _). destruct rf as [read found].
  destruct (found || _); [apply Hbrk | simpl; auto].
Qed.

(** Concrete scan satisfaction at the stopping step. *)
Definition sr_covers_outcome (w : Z) (o_start : Z) (out : concrete_scan_outcome)
  (r : str_search_res) : Prop :=
  match out with
  | CSO_Found k =>
      gamma_ival_in (sr_offset r) (o_start + k * w) /\
      gamma_ival_in (sr_length r) (k * w)
  | CSO_NotFound k =>
      sr_null r = true /\
      (0 < k -> gamma_ival_in (sr_length r) (k * w) \/ True)
  end.

(** Tighter outcome predicate distinguishing limit-stopped vs NUL-stopped. *)
Definition sr_covers_scan (w : Z) (o_start : Z) (stop_at_0 : bool)
  (limit_chars : option Z) (out : concrete_scan_outcome) (r : str_search_res) : Prop :=
  match out with
  | CSO_Found k =>
      gamma_ival_in (sr_offset r) (o_start + k * w) /\
      gamma_ival_in (sr_length r) (k * w)
  | CSO_NotFound k =>
      sr_null r = true /\
      (limit_chars = Some k -> 0 < k -> gamma_ival_in (sr_length r) (k * w))
  end.

Lemma sr_covers_scan_join_l : forall w o_start s0 lim out a b,
  sr_covers_scan w o_start s0 lim out a ->
  sr_covers_scan w o_start s0 lim out (sr_join a b).
Proof.
  intros w o_start s0 lim [k | k] a b H; simpl in *.
  - destruct H as [H1 H2]. split; [apply sr_join_offset_l | apply sr_join_length_l]; assumption.
  - destruct H as [H1 H2]. split; [apply sr_join_null_l; exact H1 |].
    intros E1 E2. apply sr_join_length_l. apply H2; assumption.
Qed.

Lemma sr_covers_scan_join_r : forall w o_start s0 lim out a b,
  sr_covers_scan w o_start s0 lim out b ->
  sr_covers_scan w o_start s0 lim out (sr_join a b).
Proof.
  intros w o_start s0 lim [k | k] a b H; simpl in *.
  - destruct H as [H1 H2]. split; [apply sr_join_offset_r | apply sr_join_length_r]; assumption.
  - destruct H as [H1 H2]. split; [apply sr_join_null_r; exact H1 |].
    intros E1 E2. apply sr_join_length_r. apply H2; assumption.
Qed.

(** Soundness of [read_one_char] at the stopping offset [o_stop]. *)
Lemma read_one_char_found : forall le M val kind offset from cval o_start target limit_chars k,
  wf_str_kind kind -> wf_ival_in offset -> wf_ival_in from -> wf_vou cval ->
  0 <= o_start ->
  gamma_ival_in from o_start ->
  gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
  concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
    (sk_stop_at_0 kind) target limit_chars (CSO_Found k) ->
  gamma_ival_in offset (o_start + k * sk_char_bits kind) ->
  (forall o', gamma_ival_in offset o' -> o' mod sk_char_bits kind = o_start mod sk_char_bits kind) ->
  (forall o', gamma_ival_in offset o' -> valid_access val o' (sk_char_bits kind) ->
     gamma_v le (sk_char_bits kind) cval (mem_read_slice M o')) ->
  sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars (CSO_Found k)
    (sa_read (read_one_char kind offset from cval)).
Proof.
  intros le M val kind offset from cval o_start target limit_chars k
    Hk Hwo Hwf Hwc Hs0 Hgs Hgt Hspec Hgo Hrem Hallv.
  destruct Hk as (Hw & Hws & Hwl).
  destruct Hspec as (_ & Hk0 & Hklim & Hvak & Hmck & Hprev).
  set (w := sk_char_bits kind) in *.
  set (tw := c_wrap_int w (sk_signed kind) target) in *.
  pose proof (Hallv (o_start + k * w) Hgo Hvak) as Hgvk.
  destruct (gamma_v_char_to_ival le M (o_start + k * w) w (sk_signed kind) cval tw Hwc Hmck Hgvk)
    as [Hnb Hgiv].
  unfold read_one_char. fold w. rewrite Hnb.
  set (iv := ii_cast_int w (sk_signed kind) (v_scalar_to_ival (vou_val cval))) in *.
  assert (Hwiv : wf_ival_in iv) by (apply ii_cast_int_wf, v_scalar_to_ival_wf; exact Hwc).
  assert (Hint : ii_intersects iv (sk_search kind) = true)
    by (eapply ii_intersects_sound; eassumption).
  rewrite Hint. cbn [negb].
  set (exact := ii_eqb iv (sk_search kind) &&
                match ival_in_project_singleton iv with Some _ => true | None => false end).
  assert (Hpair :
    let '(off', len') := if exact then read_exact_char offset from else (offset, ii_sub offset from) in
    gamma_ival_in off' (o_start + k * w) /\ gamma_ival_in len' (k * w)).
  { destruct exact eqn:Eex.
    - apply andb_true_iff in Eex. destruct Eex as [Eeq Esing].
      apply ii_eqb_spec in Eeq.
      destruct (ival_in_project_singleton iv) as [sv |] eqn:Esv; [| discriminate].
      pose proof (proj1 (ival_in_project_singleton_spec iv sv Hwiv Esv tw) Hgiv) as Esv_tw.
      subst sv.
      assert (Hfirst : forall o', gamma_ival_in offset o' -> o_start <= o' -> o_start + k * w <= o').
      { intros o' Hgo' Ho'ge.
        destruct (Z_le_gt_dec (o_start + k * w) o') as [Hle | Hlt]; [exact Hle |].
        exfalso.
        pose proof (Hrem o' Hgo') as Ho'rem.
        assert (Hdif : (o' - o_start) mod w = 0).
        { rewrite Zminus_mod, Ho'rem, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
        set (j := (o' - o_start) / w).
        assert (Hj : 0 <= j < k).
        { unfold j. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
        assert (Ho'eq : o' = o_start + j * w).
        { unfold j. pose proof (Z.div_mod (o' - o_start) w ltac:(lia)) as Hdm.
          rewrite Hdif in Hdm. lia. }
        destruct (Hprev j Hj) as [Hvaj [vj [Hmcj [Hnej _]]]].
        rewrite <- Ho'eq in Hvaj, Hmcj.
        pose proof (Hallv o' Hgo' Hvaj) as Hgvj.
        destruct (gamma_v_char_to_ival le M o' w (sk_signed kind) cval vj Hwc Hmcj Hgvj) as [_ Hgivj].
        fold w in Hgivj. fold iv in Hgivj.
        pose proof (proj1 (ival_in_project_singleton_spec iv tw Hwiv Esv vj) Hgivj) as Evj.
        exact (Hnej Evj). }
      pose proof (read_exact_char_periodic_sound offset from o_start (o_start + k * w)
                    Hwo Hwf Hs0 ltac:(nia) Hgs Hgo Hfirst) as [H1 H2].
      destruct (read_exact_char offset from) as [off' len'].
      simpl in H1, H2. replace (o_start + k * w - o_start) with (k * w) in H2 by lia. auto.
    - split; [exact Hgo |].
      replace (k * w) with (o_start + k * w - o_start) by lia.
      apply ii_sub_sound; assumption. }
  destruct (if exact then read_exact_char offset from else (offset, ii_sub offset from)) as [off' len'].
  destruct Hpair as [H1 H2].
  destruct (exact || (sk_stop_at_0 kind && LocationsSpec.ii_is_zero iv)).
  - unfold str_break. destruct (ii_max offset); simpl; auto.
  - simpl. pose proof (check_limit_mono kind offset from
                         (mk_str_res (sk_stop_at_0 kind && ii_contains_zero iv) off' len'
                            (negb (v_init (vou_flags cval)) || v_esc (vou_flags cval)))) as (_ & Ho_m & Hl_m).
    split; [apply Ho_m; exact H1 | apply Hl_m; exact H2].
Qed.

Lemma read_one_char_notfound_nul : forall le M val kind offset from cval o_start target limit_chars k,
  wf_str_kind kind -> wf_ival_in offset -> wf_ival_in from -> wf_vou cval ->
  sk_stop_at_0 kind = true ->
  concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
    true target limit_chars (CSO_NotFound k) ->
  valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) ->
  mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 ->
  gamma_v le (sk_char_bits kind) cval (mem_read_slice M (o_start + k * sk_char_bits kind)) ->
  sr_null (sa_read (read_one_char kind offset from cval)) = true.
Proof.
  intros le M val kind offset from cval o_start target limit_chars k
    (Hw & _ & _) Hwo Hwf Hwc Hs0 Hspec Hvak Hmc0 Hgvk.
  destruct (gamma_v_char_to_ival le M (o_start + k * sk_char_bits kind) _ _ cval 0 Hwc Hmc0 Hgvk)
    as [Hnb Hgiv].
  unfold read_one_char. rewrite Hnb, Hs0.
  set (iv := ii_cast_int (sk_char_bits kind) (sk_signed kind) (v_scalar_to_ival (vou_val cval))) in *.
  assert (Hwiv : wf_ival_in iv) by (apply ii_cast_int_wf, v_scalar_to_ival_wf; exact Hwc).
  assert (Hz : ii_contains_zero iv = true) by (apply ii_contains_zero_spec; assumption).
  rewrite Hz. cbn [andb].
  set (rf := if negb (ii_intersects iv (sk_search kind)) then _ else _).
  assert (Hrn : sr_null (fst rf) = true).
  { unfold rf. destruct (negb (ii_intersects iv (sk_search kind))); [reflexivity |].
    cbv zeta. match goal with |- context [let '(off', len') := ?p in _] => destruct p end. reflexivity. }
  destruct rf as [read found]. simpl in Hrn.
  destruct (found || LocationsSpec.ii_is_zero iv).
  - unfold str_break. destruct (ii_max offset); simpl; exact Hrn.
  - simpl. exact (proj1 (check_limit_mono kind offset from read) Hrn).
Qed.

Lemma read_one_char_notfound_lim : forall le M val kind offset from cval o_start target lim k,
  wf_str_kind kind -> wf_ival_in offset -> wf_ival_in from -> wf_vou cval ->
  sk_limit kind = Some lim ->
  0 < k ->
  gamma_ival_in from o_start ->
  gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
  gamma_ival_in lim (k * sk_char_bits kind) ->
  concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
    (sk_stop_at_0 kind) target (Some k) (CSO_NotFound k) ->
  gamma_ival_in offset (o_start + (k - 1) * sk_char_bits kind) ->
  gamma_v le (sk_char_bits kind) cval (mem_read_slice M (o_start + (k - 1) * sk_char_bits kind)) ->
  sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) (Some k) (CSO_NotFound k)
    (sa_read (read_one_char kind offset from cval)).
Proof.
  intros le M val kind offset from cval o_start target lim k
    Hk Hwo Hwf Hwc Hlim Hkpos Hgs Hgt Hglim Hspec Hgo Hgvk.
  pose proof Hk as (Hw & Hws & Hwl). rewrite Hlim in Hwl.
  destruct Hspec as (_ & _ & Hprev & _).
  destruct (Hprev (k - 1) ltac:(lia)) as (Hvak & vj & Hmcj & Hnet & Hne0).
  destruct (gamma_v_char_to_ival le M (o_start + (k - 1) * sk_char_bits kind) _ _ cval vj Hwc Hmcj Hgvk)
    as [Hnb Hgiv].
  unfold read_one_char. rewrite Hnb.
  set (iv := ii_cast_int (sk_char_bits kind) (sk_signed kind) (v_scalar_to_ival (vou_val cval))) in *.
  assert (Hwiv : wf_ival_in iv) by (apply ii_cast_int_wf, v_scalar_to_ival_wf; exact Hwc).
  assert (Hnot_z : sk_stop_at_0 kind && LocationsSpec.ii_is_zero iv = false).
  { destruct (sk_stop_at_0 kind) eqn:Es0; [| reflexivity].
    cbn [andb]. destruct (LocationsSpec.ii_is_zero iv) eqn:Ez; [| reflexivity].
    exfalso. apply (Hne0 eq_refl). exact (LocationsSpec.ii_is_zero_spec iv vj Ez Hgiv). }
  assert (Hnot_ex : ii_eqb iv (sk_search kind) &&
    match ival_in_project_singleton iv with Some _ => true | None => false end = false).
  { destruct (ii_eqb iv (sk_search kind)) eqn:Eeq; [| reflexivity].
    apply ii_eqb_spec in Eeq.
    destruct (ival_in_project_singleton iv) as [s |] eqn:Es; [| reflexivity].
    exfalso.
    pose proof (proj1 (ival_in_project_singleton_spec iv s Hwiv Es vj) Hgiv) as E1.
    rewrite <- Eeq in Hgt.
    pose proof (proj1 (ival_in_project_singleton_spec iv s Hwiv Es _) Hgt) as E2.
    congruence. }
  assert (Hhit : forall read,
    sr_null (check_limit kind offset from read) = true /\
    gamma_ival_in (sr_length (check_limit kind offset from read)) (k * sk_char_bits kind)).
  { intro read.
    eapply check_limit_hit; [exact Hlim | exact Hwo | exact Hwf | exact Hwl | exact Hgo | exact Hgs | exact Hglim | lia]. }
  destruct (negb (ii_intersects iv (sk_search kind))).
  - rewrite Hnot_z. simpl. split; [apply Hhit | intros _ _; apply Hhit].
  - rewrite Hnot_ex, Hnot_z. simpl. split; [apply Hhit | intros _ _; apply Hhit].
Qed.

(** ========================================================================= *)
(** Section 3: Offsetmap scanner ([search_offsm], [search_base],              *)
(**            [search_by_base])                                              *)
(** ========================================================================= *)

Fixpoint search_phases (fuel : nat) (le : bool) (kind : str_search_kind)
  (om : offsetmap) (val : base_validity) (cur_min max_b modu : Z)
  (init_acc res_acc : str_search_acc) : str_search_acc :=
  match fuel with
  | O => res_acc
  | S f =>
      if max_b <? cur_min then res_acc
      else
        let off := ii_mk_range (Some cur_min) (Some max_b) (cur_min mod modu) modu in
        let cval := om_find le false val off (sk_char_bits kind) om in
        let t := read_char kind off cval init_acc in
        let res' :=
          mk_str_acc
            (sr_join (sa_read res_acc) (sa_read t))
            (LocationsSpec.ii_narrow (sa_from res_acc) (sa_from t))
            (sa_stop res_acc || sa_stop t) in
        search_phases f le kind om val (cur_min + sk_char_bits kind) max_b modu init_acc res'
  end.

Definition search_range_once (le : bool) (kind : str_search_kind)
  (om : offsetmap) (val : base_validity) (r_lo r_hi v_size : Z)
  (acc : str_search_acc) : str_search_acc :=
  let w := sk_char_bits kind in
  let modu := Z.lcm v_size w in
  let n_phases := modu / w in
  if (0 <? modu) && (0 <? n_phases) && (n_phases <=? 64) then
    search_phases (Z.to_nat n_phases) le kind om val r_lo r_hi modu acc acc
  else
    let off := ii_mk_range (Some r_lo) (Some r_hi) (r_lo mod w) w in
    let cval := om_find le false val off w om in
    read_char kind off cval acc.

Definition search_offsetmap_range (le : bool) (kind : str_search_kind)
  (om : offsetmap) (val : base_validity) (r_lo r_hi v_size : Z)
  (acc : str_search_acc) : str_search_acc :=
  let w := sk_char_bits kind in
  let modu := Z.lcm v_size w in
  match ii_max (sa_from acc) with
  | Some max_from =>
      let sure_max := Z.max r_lo max_from + modu - 1 in
      if (0 <? modu) && (sure_max <? r_hi) then
        let acc1 := search_range_once le kind om val r_lo sure_max v_size acc in
        if sa_stop acc1 then acc1
        else
          let next_lo := round_up_mod (sure_max + 1) (r_lo mod w) w in
          if r_hi <? next_lo then acc1
          else search_range_once le kind om val next_lo r_hi v_size acc1
      else search_range_once le kind om val r_lo r_hi v_size acc
  | None => search_range_once le kind om val r_lo r_hi v_size acc
  end.

Fixpoint fold_offsm_slices (le : bool) (kind : str_search_kind)
  (full_om : offsetmap) (val : base_validity) (start max_b rem : Z)
  (slices : offsetmap) (acc : str_search_acc) : str_search_acc :=
  match slices with
  | [] => acc
  | s :: tl =>
      if sa_stop acc then acc
      else
        let w := sk_char_bits kind in
        let s_lo := Z.max start (sl_lo s) in
        let s_hi := Z.min max_b (sl_hi s) in
        if s_hi <? s_lo then
          fold_offsm_slices le kind full_om val start max_b rem tl acc
        else
          let min_o := round_up_mod s_lo rem w in
          if s_hi <? min_o then
            fold_offsm_slices le kind full_om val start max_b rem tl acc
          else
            let acc' :=
              if Z.eqb ((sl_hi s + 1) mod w) rem &&
                 (vou_is_isotropic (sl_val s) ||
                  (Z.eqb (sl_modu s) w && Z.eqb (abs_rem s) rem)) then
                let off := ii_mk_range (Some min_o) (Some s_hi) rem w in
                read_char kind off (sl_val s) acc
              else
                search_offsetmap_range le kind full_om val min_o s_hi (sl_modu s) acc in
            fold_offsm_slices le kind full_om val start max_b rem tl acc'
  end.

Definition search_offsm (le : bool) (kind : str_search_kind)
  (val : base_validity) (offset : ival_in) (rem : Z) (om : offsetmap) : str_search_res :=
  let w := sk_char_bits kind in
  let start := pos_min_int offset in
  let base_max :=
    match validity_bounds val with
    | Some (_, mx) => mx
    | None => -1
    end in
  let limit_max :=
    match sk_limit kind with
    | Some lim => ii_max lim
    | None => None
    end in
  let max_b :=
    match ii_max offset, limit_max with
    | Some ms, Some ml => Z.min base_max (ms + ml - 1)
    | _, _ => base_max
    end in
  let acc0 := mk_str_acc sr_empty offset false in
  let acc1 := fold_offsm_slices le kind om val start max_b rem om acc0 in
  if negb (sa_stop acc1) && (base_max <? max_b + w) then
    mk_str_res (sr_null (sa_read acc1)) (sr_offset (sa_read acc1))
      (sr_length (sa_read acc1)) true
  else sa_read acc1.

Fixpoint search_all_rems (fuel : nat) (le : bool) (kind : str_search_kind)
  (val : base_validity) (offset : ival_in) (om : offsetmap) (cur_rem : Z)
  (acc : str_search_res) : str_search_res :=
  match fuel with
  | O => acc
  | S f =>
      let r := search_offsm le kind val offset cur_rem om in
      search_all_rems f le kind val offset om (cur_rem + 1) (sr_join acc r)
  end.

Definition search_base (env : model_env) (le : bool) (kind : str_search_kind)
  (offset : ival_in) (b : base_id) (st : model) : str_search_res :=
  match LmapModel.m_find_base_or_default env b st with
  | LmapModel.BLBottom | LmapModel.BLUnbound => mk_str_res false IBot IBot true
  | LmapModel.BLTop => mk_str_res true LocationsSpec.ii_top ii_nonneg true
  | LmapModel.BLValue om =>
      let val := env_validity env b in
      let w := sk_char_bits kind in
      match offset with
      | IBot => sr_empty
      | IRange _ _ r_off m_off =>
          if Z.eqb (m_off mod w) 0 then
            search_offsm le kind val offset (r_off mod w) om
          else if w <=? 64 then
            search_all_rems (Z.to_nat w) le kind val offset om 0 sr_empty
          else
            mk_str_res true LocationsSpec.ii_top ii_nonneg true
      end
  end.

Definition search_by_base (env : model_env) (le : bool) (kind : str_search_kind)
  (m : list (base_id * ival_in)) (st : model) : list (base_id * str_search_res) :=
  am_map (fun b off => search_base env le kind off b st) m.

(** Well-formedness of the offsetmap scanner. *)
Lemma search_phases_wf : forall fuel le kind om val cur_min max_b modu init_acc res_acc,
  wf_str_kind kind -> wf_offsetmap om -> wf_str_acc init_acc -> wf_str_acc res_acc ->
  wf_str_acc (search_phases fuel le kind om val cur_min max_b modu init_acc res_acc).
Proof.
  induction fuel as [| f IH]; intros le kind om val cur_min max_b modu init_acc res_acc
    Hk Hwom Hwi Hwr; simpl; [exact Hwr |].
  destruct (max_b <? cur_min); [exact Hwr |].
  pose proof (read_char_wf kind (ii_mk_range (Some cur_min) (Some max_b) (cur_min mod modu) modu)
                (om_find le false val (ii_mk_range (Some cur_min) (Some max_b) (cur_min mod modu) modu)
                   (sk_char_bits kind) om) init_acc Hk (ii_mk_range_wf _ _ _ _)
                (om_find_wf _ _ _ _ _ _ Hwom) Hwi) as [Htr Htf].
  destruct Hwr as [Hrr Hrf].
  apply IH; [exact Hk | exact Hwom | exact Hwi |].
  split; [apply sr_join_wf; assumption | apply LocationsSpec.ii_narrow_wf; assumption].
Qed.

Lemma search_range_once_wf : forall le kind om val r_lo r_hi v_size acc,
  wf_str_kind kind -> wf_offsetmap om -> wf_str_acc acc ->
  wf_str_acc (search_range_once le kind om val r_lo r_hi v_size acc).
Proof.
  intros le kind om val r_lo r_hi v_size acc Hk Hwom Hwa.
  unfold search_range_once.
  destruct ((0 <? Z.lcm v_size (sk_char_bits kind)) &&
            (0 <? Z.lcm v_size (sk_char_bits kind) / sk_char_bits kind) &&
            (Z.lcm v_size (sk_char_bits kind) / sk_char_bits kind <=? 64)).
  - apply search_phases_wf; assumption.
  - apply read_char_wf; [exact Hk | apply ii_mk_range_wf | apply om_find_wf; exact Hwom | exact Hwa].
Qed.

Lemma search_offsetmap_range_wf : forall le kind om val r_lo r_hi v_size acc,
  wf_str_kind kind -> wf_offsetmap om -> wf_str_acc acc ->
  wf_str_acc (search_offsetmap_range le kind om val r_lo r_hi v_size acc).
Proof.
  intros le kind om val r_lo r_hi v_size acc Hk Hwom Hwa.
  unfold search_offsetmap_range.
  destruct (ii_max (sa_from acc)) as [mx |]; [| apply search_range_once_wf; assumption].
  destruct ((0 <? Z.lcm v_size (sk_char_bits kind)) && (Z.max r_lo mx + Z.lcm v_size (sk_char_bits kind) - 1 <? r_hi));
    [| apply search_range_once_wf; assumption].
  set (acc1 := search_range_once le kind om val r_lo (Z.max r_lo mx + Z.lcm v_size (sk_char_bits kind) - 1) v_size acc).
  assert (Hwa1 : wf_str_acc acc1) by (apply search_range_once_wf; assumption).
  destruct (sa_stop acc1); [exact Hwa1 |].
  destruct (r_hi <? _); [exact Hwa1 | apply search_range_once_wf; assumption].
Qed.

Lemma fold_offsm_slices_wf : forall le kind full_om val start max_b rem slices acc,
  wf_str_kind kind -> wf_offsetmap full_om -> Forall wf_slice slices -> wf_str_acc acc ->
  wf_str_acc (fold_offsm_slices le kind full_om val start max_b rem slices acc).
Proof.
  intros le kind full_om val start max_b rem slices.
  induction slices as [| s tl IH]; intros acc Hk Hwom Hfs Hwa; simpl; [exact Hwa |].
  inversion Hfs as [| ? ? Hws Hftl]; subst.
  destruct (sa_stop acc); [exact Hwa |].
  destruct (Z.min max_b (sl_hi s) <? Z.max start (sl_lo s)); [apply IH; assumption |].
  destruct (Z.min max_b (sl_hi s) <? round_up_mod (Z.max start (sl_lo s)) rem (sk_char_bits kind));
    [apply IH; assumption |].
  apply IH; [exact Hk | exact Hwom | exact Hftl |].
  destruct (((sl_hi s + 1) mod sk_char_bits kind =? rem) &&
            (vou_is_isotropic (sl_val s) || ((sl_modu s =? sk_char_bits kind) && (abs_rem s =? rem)))).
  - destruct Hws as (_ & _ & _ & Hwv & _).
    apply read_char_wf; [exact Hk | apply ii_mk_range_wf | exact Hwv | exact Hwa].
  - apply search_offsetmap_range_wf; assumption.
Qed.

Lemma wf_offsetmap_Forall : forall om, wf_offsetmap om -> Forall wf_slice om.
Proof.
  intros om Hwf. unfold wf_offsetmap in Hwf.
  revert Hwf. generalize 0.
  induction om as [| s tl IH]; intros start Hwf; simpl in *; constructor.
  - destruct Hwf as [Hws _]. exact Hws.
  - destruct Hwf as (_ & _ & _ & Htl). apply (IH (sl_hi s + 1) Htl).
Qed.

Lemma search_offsm_wf : forall le kind val offset rem om,
  wf_str_kind kind -> wf_ival_in offset -> wf_offsetmap om ->
  wf_str_res (search_offsm le kind val offset rem om).
Proof.
  intros le kind val offset rem om Hk Hwo Hwom.
  unfold search_offsm.
  pose proof (fold_offsm_slices_wf le kind om val (pos_min_int offset)
                (match ii_max offset, match sk_limit kind with Some lim => ii_max lim | None => None end with
                 | Some ms, Some ml => Z.min (match validity_bounds val with Some (_, mx) => mx | None => -1 end) (ms + ml - 1)
                 | _, _ => match validity_bounds val with Some (_, mx) => mx | None => -1 end
                 end)
                rem om (mk_str_acc sr_empty offset false) Hk Hwom (wf_offsetmap_Forall om Hwom)
                (conj sr_empty_wf Hwo)) as [Hr _].
  destruct (negb _ && _); exact Hr.
Qed.

Lemma search_all_rems_wf : forall fuel le kind val offset om cur acc,
  wf_str_kind kind -> wf_ival_in offset -> wf_offsetmap om -> wf_str_res acc ->
  wf_str_res (search_all_rems fuel le kind val offset om cur acc).
Proof.
  induction fuel as [| f IH]; intros le kind val offset om cur acc Hk Hwo Hwom Hwa; simpl; [exact Hwa |].
  apply IH; [exact Hk | exact Hwo | exact Hwom |].
  apply sr_join_wf; [exact Hwa | apply search_offsm_wf; assumption].
Qed.

Lemma search_base_wf : forall env le kind offset b st,
  wf_str_kind kind -> wf_model env st -> wf_ival_in offset ->
  wf_str_res (search_base env le kind offset b st).
Proof.
  intros env le kind offset b st Hk Hst Hwo.
  unfold search_base.
  destruct (LmapModel.m_find_base_or_default env b st) as [| | om |] eqn:Ef.
  - split; exact I.
  - split; [exact LocationsSpec.ii_top_wf | exact ii_nonneg_wf].
  - destruct (LmapModel.m_find_base_or_default_wf env b st om Hst Ef) as [Hwom _].
    destruct offset as [| lo hi r m]; [exact sr_empty_wf |].
    destruct (m mod sk_char_bits kind =? 0).
    + apply search_offsm_wf; assumption.
    + destruct (sk_char_bits kind <=? 64).
      * apply search_all_rems_wf; [exact Hk | exact Hwo | exact Hwom | exact sr_empty_wf].
      * split; [exact LocationsSpec.ii_top_wf | exact ii_nonneg_wf].
  - split; exact I.
Qed.

(** ========================================================================= *)
(** Section 4: Scanner soundness against [concrete_scan_spec]                 *)
(** ========================================================================= *)

(** Concrete stopping bit offset of a non-trivial scan. *)
Definition scan_stop_offset (o_start w : Z) (out : concrete_scan_outcome) : Z :=
  match out with
  | CSO_Found k => o_start + k * w
  | CSO_NotFound k => o_start + k * w
  end.

(** Effective last read offset (for limit-stop with [k > 0], it is [o_start + (k - 1) * w]). *)
Definition scan_hit_offset (o_start w : Z) (stop_at_0 : bool)
  (limit_chars : option Z) (out : concrete_scan_outcome) : Z :=
  match out with
  | CSO_Found k => o_start + k * w
  | CSO_NotFound k =>
      match limit_chars with
      | Some lim => if Z.eqb lim k then o_start + (k - 1) * w else o_start + k * w
      | None => o_start + k * w
      end
  end.

(** Core invariant maintained across disjoint, increasing bit ranges [[r_lo .. r_hi]]:
    - If [o_hit > r_hi], the scan has NOT stopped yet, so [sa_stop = false] and
      [o_start] remains in [sa_from].
    - If [o_hit <= r_hi], [sa_read] already covers [out]! *)
Definition acc_inv (w o_start o_hit : Z) (stop_at_0 : bool)
  (limit_chars : option Z) (out : concrete_scan_outcome)
  (cursor : Z) (acc : str_search_acc) : Prop :=
  (cursor <= o_hit -> sa_stop acc = false /\ gamma_ival_in (sa_from acc) o_start) /\
  (o_hit < cursor -> sr_covers_scan w o_start stop_at_0 limit_chars out (sa_read acc)).

(** Helper: for any non-empty offset interval [off] whose elements all satisfy
    [o mod w = o_start mod w] and [o <= r_hi], if [r_hi < o_hit] then
    [read_char] preserves [sa_stop = false] and [gamma_ival_in sa_from o_start]. *)
Lemma read_char_preserves_before_hit :
  forall le M val kind off cval acc o_start target limit_chars out o_hit r_hi,
    wf_str_kind kind -> wf_ival_in off -> wf_vou cval -> wf_str_acc acc ->
    0 <= o_start ->
    gamma_ival_in (sa_from acc) o_start ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (forall j, 0 <= j -> o_start + j * sk_char_bits kind < o_hit ->
       valid_access val (o_start + j * sk_char_bits kind) (sk_char_bits kind) /\
       exists vj, mem_char_at le M (o_start + j * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) vj /\
                  vj <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) ->
    (exists mx, ii_max off = Some mx /\ gamma_ival_in off mx /\ mx <= r_hi /\
                mx mod sk_char_bits kind = o_start mod sk_char_bits kind) ->
    (forall o', gamma_ival_in off o' -> valid_access val o' (sk_char_bits kind) ->
       gamma_v le (sk_char_bits kind) cval (mem_read_slice M o')) ->
    r_hi < o_hit ->
    let acc' := read_char kind off cval acc in
    sa_stop acc' = false /\ gamma_ival_in (sa_from acc') o_start.
Proof.
  intros le M val kind off cval acc o_start target limit_chars out o_hit r_hi
    Hk Hwoff Hwc [Har Haf] Hs0 Hgs Hgt Hspec Hbef [mx (Emx & Hgmx & Hmxhi & Hmxrem)] Hallv Hlt.
  unfold read_char. simpl.
  destruct (Z.lt_ge_cases mx o_start) as [Hmx_lt | Hmx_ge].
  - pose proof (read_one_char_before_start kind off (sa_from acc) cval o_start mx Haf Hgs Emx Hmx_lt)
      as [H1 H2]. auto.
  - set (w := sk_char_bits kind) in *.
    assert (Hw : 0 < w) by (destruct Hk; assumption).
    assert (Hdif : (mx - o_start) mod w = 0).
    { rewrite Zminus_mod, Hmxrem, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
    set (j := (mx - o_start) / w).
    assert (Hj0 : 0 <= j) by (unfold j; apply Z.div_pos; lia).
    assert (Hmx_eq : mx = o_start + j * w).
    { unfold j. pose proof (Z.div_mod (mx - o_start) w ltac:(lia)) as Hdm.
      rewrite Hdif in Hdm. lia. }
    destruct (Hbef j Hj0 ltac:(lia)) as (Hvam & vj & Hmcj & Hnet & Hne0).
    rewrite <- Hmx_eq in Hvam, Hmcj.
    pose proof (Hallv mx Hgmx Hvam) as Hgvm.
    pose proof (read_one_char_nonstop le M mx kind off (sa_from acc) cval vj target
                  Hk Hwoff Haf Hwc Hgt Hmcj Hgvm Hnet Hne0) as [H1 H2].
    rewrite H1, H2. auto.
Qed.

(** Helper: if [o_hit] is in [off], then [read_one_char] records [out]. *)
Lemma read_one_char_at_hit :
  forall le M val kind off from cval o_start target limit_chars out o_hit,
    wf_str_kind kind -> wf_ival_in off -> wf_ival_in from -> wf_vou cval ->
    0 <= o_start ->
    gamma_ival_in from o_start ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (match out with
     | CSO_Found k => o_hit = o_start + k * sk_char_bits kind
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * sk_char_bits kind) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * sk_char_bits kind /\
          valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) /\
          mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end) ->
    gamma_ival_in off o_hit ->
    (forall o', gamma_ival_in off o' -> o' mod sk_char_bits kind = o_start mod sk_char_bits kind) ->
    (forall o', gamma_ival_in off o' -> valid_access val o' (sk_char_bits kind) ->
       gamma_v le (sk_char_bits kind) cval (mem_read_slice M o')) ->
    sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out
      (sa_read (read_one_char kind off from cval)).
Proof.
  intros le M val kind off from cval o_start target limit_chars out o_hit
    Hk Hwo Hwf Hwc Hs0 Hgs Hgt Hlim_g Hspec Hhit Hgo Hrem Hallv.
  destruct out as [k | k].
  - subst o_hit.
    eapply read_one_char_found; eassumption.
  - destruct Hhit as [(Hkpos & -> & ->) | (Hs0_t & -> & Hvak & Hmc0 & Hnotlim)].
    + destruct (sk_limit kind) as [lim_iv |] eqn:Elim; [| contradiction].
      assert (Hvak1 : valid_access val (o_start + (k - 1) * sk_char_bits kind) (sk_char_bits kind)).
      { destruct Hspec as (_ & _ & Hprev & _). exact (proj1 (Hprev (k - 1) ltac:(lia))). }
      eapply read_one_char_notfound_lim; try eassumption.
      apply Hallv; assumption.
    + simpl. split; [| intros E; exfalso; exact (Hnotlim E)].
      rewrite Hs0_t in Hspec.
      eapply read_one_char_notfound_nul; try eassumption.
      apply Hallv; assumption.
Qed.

(** Soundness of a single [search_phases] pass over [[r_lo .. r_hi]]. *)
Lemma search_phases_sound :
  forall fuel le M val kind om r_lo r_hi modu cur_min init_acc res_acc
         o_start target limit_chars out o_hit,
    wf_str_kind kind -> wf_offsetmap om -> wf_validity val ->
    size_from_validity val = Value (om_size om) ->
    gamma_offsetmap le om M ->
    wf_str_acc init_acc -> wf_str_acc res_acc ->
    0 <= o_start -> 0 < modu ->
    modu mod sk_char_bits kind = 0 ->
    r_lo mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    cur_min mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    r_lo <= cur_min ->
    gamma_ival_in (sa_from init_acc) o_start ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (forall j, 0 <= j -> o_start + j * sk_char_bits kind < o_hit ->
       valid_access val (o_start + j * sk_char_bits kind) (sk_char_bits kind) /\
       exists vj, mem_char_at le M (o_start + j * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) vj /\
                  vj <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) ->
    (match out with
     | CSO_Found k => o_hit = o_start + k * sk_char_bits kind
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * sk_char_bits kind) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * sk_char_bits kind /\
          valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) /\
          mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end) ->
    (r_hi < o_hit -> sa_stop res_acc = false /\ gamma_ival_in (sa_from res_acc) o_start) ->
    ((exists i, (i < fuel)%nat /\ o_hit <= r_hi /\ cur_min + Z.of_nat i * sk_char_bits kind <= o_hit /\
                (o_hit - (cur_min + Z.of_nat i * sk_char_bits kind)) mod modu = 0) \/
     sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out (sa_read res_acc) \/
     r_hi < o_hit) ->
    let acc' := search_phases fuel le kind om val cur_min r_hi modu init_acc res_acc in
    (r_hi < o_hit -> sa_stop acc' = false /\ gamma_ival_in (sa_from acc') o_start) /\
    (o_hit <= r_hi ->
       (exists i, (i < fuel)%nat /\ cur_min + Z.of_nat i * sk_char_bits kind <= o_hit /\
                  (o_hit - (cur_min + Z.of_nat i * sk_char_bits kind)) mod modu = 0) \/
       sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out (sa_read res_acc) ->
       sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out (sa_read acc')).
Proof.
  induction fuel as [| f IH];
    intros le M val kind om r_lo r_hi modu cur_min init_acc res_acc
      o_start target limit_chars out o_hit
      Hk Hwom Hwv Hszv Hgom Hwi Hwr Hs0 Hmodu Hmw Hrlrem Hcmrem Hrc
      Hgs Hgt Hlim_g Hspec Hbef Hhit Hres_ok Hdisj; simpl.
  - split; [exact Hres_ok |].
    intros Hle [[i [Hi _]] | Hcov]; [lia | exact Hcov].
  - destruct (Z.ltb_spec r_hi cur_min) as [Hgt_m | Hle].
    + split; [exact Hres_ok |].
      intros Hhit_le [[i [Hi [Hcle _]]] | Hcov]; [| exact Hcov].
      assert (Hw : 0 < sk_char_bits kind) by (destruct Hk; assumption). nia.
    + set (w := sk_char_bits kind) in *.
      assert (Hw : 0 < w) by (destruct Hk; assumption).
      set (off := ii_mk_range (Some cur_min) (Some r_hi) (cur_min mod modu) modu).
      set (cval := om_find le false val off w om).
      set (t := read_char kind off cval init_acc).
      set (res' := mk_str_acc (sr_join (sa_read res_acc) (sa_read t))
                     (LocationsSpec.ii_narrow (sa_from res_acc) (sa_from t))
                     (sa_stop res_acc || sa_stop t)).
      assert (Hwoff : wf_ival_in off) by (apply ii_mk_range_wf).
      assert (Hwc : wf_vou cval) by (apply om_find_wf; exact Hwom).
      assert (Hwt : wf_str_acc t) by (apply read_char_wf; assumption).
      assert (Hwr' : wf_str_acc res').
      { destruct Hwr as [Hrr Hrf]; destruct Hwt as [Htr Htf].
        split; [apply sr_join_wf; assumption | apply LocationsSpec.ii_narrow_wf; assumption]. }
      assert (Hoff_rem : forall o', gamma_ival_in off o' -> o' mod w = o_start mod w).
      { intros o' Hgo'. apply ii_mk_range_iff in Hgo'; [| exact Hmodu].
        destruct Hgo' as (_ & _ & Hmo).
        rewrite Z.mod_mod in Hmo by lia.
        assert (Hdif : (o' - cur_min) mod modu = 0)
          by (rewrite Zminus_mod, Hmo, Z.sub_diag, Z.mod_0_l by lia; reflexivity).
        pose proof (Z.div_mod (o' - cur_min) modu ltac:(lia)) as Hd1.
        rewrite Hdif, Z.add_0_r in Hd1.
        pose proof (Z.div_mod modu w ltac:(lia)) as Hd2.
        rewrite Hmw, Z.add_0_r in Hd2.
        replace o' with (cur_min + ((o' - cur_min) / modu * (modu / w)) * w) by nia.
        rewrite Z.mod_add by lia. exact Hcmrem. }
      assert (Hallv : forall o', gamma_ival_in off o' -> valid_access val o' w ->
        gamma_v le w cval (mem_read_slice M o')).
      { intros o' Hgo' Hva'.
        destruct (LmapModel.valid_access_bounds _ _ _ _ Hwv Hszv Hva') as (_ & Ho1 & Ho2).
        exact (om_find_sound le false val off w om M o' Hwom Hwoff Hwv Hgom Hgo' Hva' Ho1 Ho2). }
      assert (Hoff_mx : exists mx, ii_max off = Some mx /\ gamma_ival_in off mx /\
                                   mx <= r_hi /\ mx mod w = o_start mod w).
      { unfold off, ii_mk_range.
        replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hmodu).
        rewrite Z.mod_mod by lia.
        set (r0 := cur_min mod modu).
        assert (Hr0 : 0 <= r0 < modu) by (apply Z.mod_pos_bound; exact Hmodu).
        assert (Hru : round_up_mod cur_min r0 modu = cur_min).
        { apply Z.le_antisymm.
          - apply round_up_mod_least; [exact Hmodu | exact Hr0 | lia | reflexivity].
          - apply round_up_mod_ge; exact Hmodu. }
        assert (Hrd_ge : cur_min <= round_down_mod r_hi r0 modu)
          by (apply round_down_mod_greatest; [exact Hmodu | exact Hr0 | exact Hle | reflexivity]).
        assert (Hrd_le : round_down_mod r_hi r0 modu <= r_hi)
          by (apply round_down_mod_le; exact Hmodu).
        assert (Hrd_m : (round_down_mod r_hi r0 modu) mod modu = r0)
          by (apply round_down_mod_mod; assumption).
        rewrite Hru.
        replace (round_down_mod r_hi r0 modu <? cur_min) with false
          by (symmetry; apply Z.ltb_ge; exact Hrd_ge).
        exists (round_down_mod r_hi r0 modu).
        split; [reflexivity |].
        split.
        - simpl. repeat split; [exact Hrd_ge | lia | exact Hrd_m].
        - split; [exact Hrd_le |].
          apply Hoff_rem. apply ii_mk_range_sound; [exact Hmodu | simpl; exact Hrd_ge | simpl; exact Hrd_le |].
          rewrite Z.mod_mod by lia. exact Hrd_m. }
      assert (Hres'_ok : r_hi < o_hit -> sa_stop res' = false /\ gamma_ival_in (sa_from res') o_start).
      { intro Hlt. destruct (Hres_ok Hlt) as [Hst_r Hfr_r].
        pose proof (read_char_preserves_before_hit le M val kind off cval init_acc o_start target
                      limit_chars out o_hit r_hi Hk Hwoff Hwc Hwi Hs0 Hgs Hgt Hspec Hbef
                      Hoff_mx Hallv Hlt) as [Hst_t Hfr_t].
        fold t in Hst_t, Hfr_t.
        unfold res'. cbn [sa_stop sa_from]. rewrite Hst_r, Hst_t. split; [reflexivity |].
        apply LocationsSpec.ii_narrow_sound; [exact (proj2 Hwr) | exact (proj2 Hwt) | exact Hfr_r | exact Hfr_t]. }
      assert (Hhit_cur : o_hit <= r_hi -> cur_min <= o_hit -> (o_hit - cur_min) mod modu = 0 ->
        sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out (sa_read res')).
      { intros Hh1 Hh2 Hh3.
        assert (Hgoh : gamma_ival_in off o_hit).
        { apply ii_mk_range_sound; [exact Hmodu | simpl; exact Hh2 | simpl; exact Hh1 |].
          rewrite Z.mod_mod by lia.
          pose proof (Z.div_mod (o_hit - cur_min) modu ltac:(lia)) as Hdm.
          rewrite Hh3, Z.add_0_r in Hdm.
          replace o_hit with (cur_min + ((o_hit - cur_min) / modu) * modu) by lia.
          rewrite Z.mod_add by lia. reflexivity. }
        unfold res', t, read_char. simpl.
        apply sr_covers_scan_join_r, sr_covers_scan_join_r.
        eapply read_one_char_at_hit; [exact Hk | exact Hwoff | exact (proj2 Hwi) | exact Hwc
          | exact Hs0 | exact Hgs | exact Hgt | exact Hlim_g | exact Hspec | exact Hhit
          | exact Hgoh | exact Hoff_rem | exact Hallv]. }
      assert (Hstep_disj :
        (exists i, (i < f)%nat /\ o_hit <= r_hi /\ (cur_min + w) + Z.of_nat i * w <= o_hit /\
                   (o_hit - ((cur_min + w) + Z.of_nat i * w)) mod modu = 0) \/
        sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out (sa_read res') \/
        r_hi < o_hit).
      { destruct Hdisj as [[i [Hi [H1 [H2 H3]]]] | [Hcov | Hlt]].
        - destruct i as [| i'].
          + right; left. apply Hhit_cur; [exact H1 | lia | replace (o_hit - cur_min) with (o_hit - (cur_min + Z.of_nat 0 * w)) by lia; exact H3].
          + left. exists i'. rewrite Nat2Z.inj_succ in H2, H3.
            repeat split; [lia | exact H1 | lia | replace (o_hit - (cur_min + w + Z.of_nat i' * w)) with (o_hit - (cur_min + Z.succ (Z.of_nat i') * w)) by lia; exact H3].
        - right; left. unfold res'. simpl. apply sr_covers_scan_join_l. exact Hcov.
        - right; right. exact Hlt. }
      assert (Hcm'_rem : (cur_min + w) mod w = o_start mod w).
      { replace (cur_min + w) with (cur_min + 1 * w) by lia. rewrite Z.mod_add by lia. exact Hcmrem. }
      pose proof (IH le M val kind om r_lo r_hi modu (cur_min + w) init_acc res'
                    o_start target limit_chars out o_hit
                    Hk Hwom Hwv Hszv Hgom Hwi Hwr' Hs0 Hmodu Hmw Hrlrem Hcm'_rem ltac:(lia)
                    Hgs Hgt Hlim_g Hspec Hbef Hhit Hres'_ok Hstep_disj) as [Hrec1 Hrec2].
      split; [exact Hrec1 |].
      intros Hhit_le Hany.
      apply Hrec2; [exact Hhit_le |].
      destruct Hany as [[i [Hi [H1 H2]]] | Hcov].
      * destruct i as [| i'].
        -- right. apply Hhit_cur; [exact Hhit_le | lia | replace (o_hit - cur_min) with (o_hit - (cur_min + Z.of_nat 0 * w)) by lia; exact H2].
        -- left. exists i'. fold w in H1, H2 |- *. rewrite Nat2Z.inj_succ in H1, H2.
           split; [lia | split; [lia | replace (o_hit - (cur_min + w + Z.of_nat i' * w)) with (o_hit - (cur_min + Z.succ (Z.of_nat i') * w)) by lia; exact H2]].
      * right. unfold res'. simpl. apply sr_covers_scan_join_l. exact Hcov.
Qed.

(** Soundness of [search_range_once] preserving [acc_inv]. *)
Lemma search_range_once_sound :
  forall le M val kind om r_lo r_hi v_size acc o_start target limit_chars out o_hit,
    wf_str_kind kind -> wf_offsetmap om -> wf_validity val ->
    size_from_validity val = Value (om_size om) ->
    gamma_offsetmap le om M ->
    wf_str_acc acc ->
    0 <= o_start -> 0 < v_size -> r_lo <= r_hi ->
    r_lo mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    o_hit mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (forall j, 0 <= j -> o_start + j * sk_char_bits kind < o_hit ->
       valid_access val (o_start + j * sk_char_bits kind) (sk_char_bits kind) /\
       exists vj, mem_char_at le M (o_start + j * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) vj /\
                  vj <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) ->
    (match out with
     | CSO_Found k => o_hit = o_start + k * sk_char_bits kind
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * sk_char_bits kind) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * sk_char_bits kind /\
          valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) /\
          mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end) ->
    acc_inv (sk_char_bits kind) o_start o_hit (sk_stop_at_0 kind) limit_chars out r_lo acc ->
    acc_inv (sk_char_bits kind) o_start o_hit (sk_stop_at_0 kind) limit_chars out (r_hi + 1)
      (search_range_once le kind om val r_lo r_hi v_size acc).
Proof.
  intros le M val kind om r_lo r_hi v_size acc o_start target limit_chars out o_hit
    Hk Hwom Hwv Hszv Hgom Hwa Hs0 Hvs Hlohi Hrlrem Hhitrem Hgt Hlim_g Hspec Hbef Hhit [Hinv1 Hinv2].
  set (w := sk_char_bits kind) in *.
  assert (Hw : 0 < w) by (destruct Hk; assumption).
  assert (Hmono_read :
    sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out (sa_read acc) ->
    sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out
      (sa_read (search_range_once le kind om val r_lo r_hi v_size acc))).
  { intro Hc. unfold search_range_once. fold w.
    destruct ((0 <? Z.lcm v_size w) && (0 <? Z.lcm v_size w / w) && (Z.lcm v_size w / w <=? 64)).
    - assert (Hsp_mono : forall n cur init res,
        sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out (sa_read res) ->
        sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out
          (sa_read (search_phases n le kind om val cur r_hi (Z.lcm v_size w) init res))).
      { induction n as [| n' IH]; intros cur init res Hr; simpl; [exact Hr |].
        destruct (r_hi <? cur); [exact Hr |].
        apply IH. simpl. apply sr_covers_scan_join_l. exact Hr. }
      apply Hsp_mono; exact Hc.
    - unfold read_char. simpl. apply sr_covers_scan_join_l. exact Hc. }
  destruct (Z.lt_ge_cases o_hit r_lo) as [Halready | Hnotyet].
  - split; [lia | intros _; apply Hmono_read; apply Hinv2; exact Halready].
  - destruct (Hinv1 Hnotyet) as [Hstop0 Hfrom0].
    unfold search_range_once. fold w.
    set (modu := Z.lcm v_size w).
    assert (Hmw : modu mod w = 0).
    { unfold modu. apply Z.mod_divide; [lia | apply Z.divide_lcm_r]. }
    destruct ((0 <? modu) && (0 <? modu / w) && (modu / w <=? 64)) eqn:Esmall.
    + apply andb_true_iff in Esmall; destruct Esmall as [E1 _].
      apply andb_true_iff in E1; destruct E1 as [Emod Enp].
      apply Z.ltb_lt in Emod; apply Z.ltb_lt in Enp.
      assert (Hexists_phase : o_hit <= r_hi ->
        exists i, (i < Z.to_nat (modu / w))%nat /\
          r_lo + Z.of_nat i * w <= o_hit /\
          (o_hit - (r_lo + Z.of_nat i * w)) mod modu = 0).
      { intro Hle.
        assert (Hdif_w : (o_hit - r_lo) mod w = 0).
        { rewrite Zminus_mod, Hhitrem, Hrlrem, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
        set (rem_m := (o_hit - r_lo) mod modu).
        assert (Hrm_bd : 0 <= rem_m < modu) by (apply Z.mod_pos_bound; exact Emod).
        assert (Hrm_w : rem_m mod w = 0).
        { unfold rem_m. pose proof (Z.div_mod (o_hit - r_lo) modu ltac:(lia)) as Hdm1.
          pose proof (Z.div_mod modu w ltac:(lia)) as Hdm2. rewrite Hmw, Z.add_0_r in Hdm2.
          pose proof (Z.div_mod (o_hit - r_lo) w ltac:(lia)) as Hdm3. rewrite Hdif_w, Z.add_0_r in Hdm3.
          replace ((o_hit - r_lo) mod modu) with (((o_hit - r_lo) / w - (modu / w) * ((o_hit - r_lo) / modu)) * w) by nia.
          apply Z.mod_mul; lia. }
        set (i := rem_m / w).
        assert (Hi_nn : 0 <= i) by (unfold i; apply Z.div_pos; lia).
        assert (Hi_lt : i < modu / w).
        { unfold i. pose proof (Z.div_mod modu w ltac:(lia)) as Hdm2. rewrite Hmw, Z.add_0_r in Hdm2.
          apply Z.div_lt_upper_bound; nia. }
        assert (Hi_eq : i * w = rem_m).
        { unfold i. pose proof (Z.div_mod rem_m w ltac:(lia)) as Hdm. rewrite Hrm_w in Hdm. lia. }
        exists (Z.to_nat i). rewrite Z2Nat.id by exact Hi_nn.
        split; [apply Z2Nat.inj_lt; lia |].
        split.
        - assert (Hrm_le : rem_m <= o_hit - r_lo).
          { unfold rem_m. pose proof (Z.div_mod (o_hit - r_lo) modu ltac:(lia)) as Hdm.
            assert (0 <= (o_hit - r_lo) / modu) by (apply Z.div_pos; lia). nia. }
          lia.
        - rewrite Hi_eq. unfold rem_m.
          pose proof (Z.div_mod (o_hit - r_lo) modu ltac:(lia)) as Hdm.
          replace (o_hit - (r_lo + (o_hit - r_lo) mod modu)) with (((o_hit - r_lo) / modu) * modu) by lia.
          apply Z.mod_mul; lia. }
      pose proof (search_phases_sound (Z.to_nat (modu / w)) le M val kind om r_lo r_hi modu r_lo acc acc
                    o_start target limit_chars out o_hit
                    Hk Hwom Hwv Hszv Hgom Hwa Hwa Hs0 Emod Hmw Hrlrem Hrlrem ltac:(lia)
                    Hfrom0 Hgt Hlim_g Hspec Hbef Hhit
                    (fun _ => conj Hstop0 Hfrom0)
                    (match Z_le_gt_dec o_hit r_hi with
                     | left Hle => or_introl (let '(ex_intro _ i Hi) := Hexists_phase Hle in
                                              ex_intro _ i (conj (proj1 Hi) (conj Hle (proj2 Hi))))
                     | right Hgt0 => or_intror (or_intror (Z.gt_lt _ _ Hgt0))
                     end)) as [Hsp1 Hsp2].
      split; [intro Hge; apply Hsp1; lia | intro Hlt; apply Hsp2; [lia | left; apply Hexists_phase; lia]].
    + set (off := ii_mk_range (Some r_lo) (Some r_hi) (r_lo mod w) w).
      set (cval := om_find le false val off w om).
      assert (Hwoff : wf_ival_in off) by (apply ii_mk_range_wf).
      assert (Hwc : wf_vou cval) by (apply om_find_wf; exact Hwom).
      assert (Hoff_rem : forall o', gamma_ival_in off o' -> o' mod w = o_start mod w).
      { intros o' Hgo'. apply ii_mk_range_iff in Hgo'; [| exact Hw].
        destruct Hgo' as (_ & _ & Hmo). rewrite Z.mod_mod in Hmo by lia.
        rewrite Hmo. exact Hrlrem. }
      assert (Hallv : forall o', gamma_ival_in off o' -> valid_access val o' w ->
        gamma_v le w cval (mem_read_slice M o')).
      { intros o' Hgo' Hva'.
        destruct (LmapModel.valid_access_bounds _ _ _ _ Hwv Hszv Hva') as (_ & Ho1 & Ho2).
        exact (om_find_sound le false val off w om M o' Hwom Hwoff Hwv Hgom Hgo' Hva' Ho1 Ho2). }
      split.
      * intro Hge.
        assert (Hoff_mx : exists mx, ii_max off = Some mx /\ gamma_ival_in off mx /\
                                     mx <= r_hi /\ mx mod w = o_start mod w).
        { unfold off, ii_mk_range.
          replace (w <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hw).
          rewrite Z.mod_mod by lia.
          set (r0 := r_lo mod w). assert (Hr0 : 0 <= r0 < w) by (apply Z.mod_pos_bound; exact Hw).
          assert (Hru : round_up_mod r_lo r0 w = r_lo)
            by (apply Z.le_antisymm; [apply round_up_mod_least; lia || reflexivity | apply round_up_mod_ge; exact Hw]).
          assert (Hrd_ge : r_lo <= round_down_mod r_hi r0 w)
            by (apply round_down_mod_greatest; lia || reflexivity).
          assert (Hrd_le : round_down_mod r_hi r0 w <= r_hi) by (apply round_down_mod_le; exact Hw).
          assert (Hrd_m : (round_down_mod r_hi r0 w) mod w = r0) by (apply round_down_mod_mod; assumption).
          rewrite Hru. replace (round_down_mod r_hi r0 w <? r_lo) with false by (symmetry; apply Z.ltb_ge; exact Hrd_ge).
          exists (round_down_mod r_hi r0 w).
          split; [reflexivity | split; [simpl; repeat split; lia || exact Hrd_m | split; [exact Hrd_le | rewrite Hrd_m; exact Hrlrem]]]. }
        eapply read_char_preserves_before_hit; [exact Hk | exact Hwoff | exact Hwc | exact Hwa
          | exact Hs0 | exact Hfrom0 | exact Hgt | exact Hspec | exact Hbef | exact Hoff_mx | exact Hallv | lia].
      * intro Hlt. unfold read_char. simpl. apply sr_covers_scan_join_r.
        assert (Hgoh : gamma_ival_in off o_hit).
        { apply ii_mk_range_sound; [exact Hw | simpl; exact Hnotyet | simpl; lia |].
          rewrite Z.mod_mod by lia. rewrite Hhitrem, Hrlrem. reflexivity. }
        eapply read_one_char_at_hit; [exact Hk | exact Hwoff | exact (proj2 Hwa) | exact Hwc
          | exact Hs0 | exact Hfrom0 | exact Hgt | exact Hlim_g | exact Hspec | exact Hhit
          | exact Hgoh | exact Hoff_rem | exact Hallv].
Qed.

Lemma search_offsetmap_range_sound :
  forall le M val kind om r_lo r_hi v_size acc o_start target limit_chars out o_hit,
    wf_str_kind kind -> wf_offsetmap om -> wf_validity val ->
    size_from_validity val = Value (om_size om) ->
    gamma_offsetmap le om M ->
    wf_str_acc acc ->
    0 <= o_start -> 0 < v_size -> r_lo <= r_hi ->
    r_lo mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    o_hit mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (forall j, 0 <= j -> o_start + j * sk_char_bits kind < o_hit ->
       valid_access val (o_start + j * sk_char_bits kind) (sk_char_bits kind) /\
       exists vj, mem_char_at le M (o_start + j * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) vj /\
                  vj <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) ->
    (match out with
     | CSO_Found k => o_hit = o_start + k * sk_char_bits kind
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * sk_char_bits kind) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * sk_char_bits kind /\
          valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) /\
          mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end) ->
    acc_inv (sk_char_bits kind) o_start o_hit (sk_stop_at_0 kind) limit_chars out r_lo acc ->
    acc_inv (sk_char_bits kind) o_start o_hit (sk_stop_at_0 kind) limit_chars out (r_hi + 1)
      (search_offsetmap_range le kind om val r_lo r_hi v_size acc).
Proof.
  intros le M val kind om r_lo r_hi v_size acc o_start target limit_chars out o_hit
    Hk Hwom Hwv Hszv Hgom Hwa Hs0 Hvs Hlohi Hrlrem Hhitrem Hgt Hlim_g Hspec Hbef Hhit Hinv.
  set (w := sk_char_bits kind) in *.
  assert (Hw : 0 < w) by (destruct Hk; assumption).
  unfold search_offsetmap_range. fold w.
  destruct (ii_max (sa_from acc)) as [mx |];
    [| eapply search_range_once_sound; eassumption].
  set (modu := Z.lcm v_size w).
  set (sure_max := Z.max r_lo mx + modu - 1).
  destruct ((0 <? modu) && (sure_max <? r_hi)) eqn:Espl;
    [| eapply search_range_once_sound; eassumption].
  apply andb_true_iff in Espl; destruct Espl as [Hmp Hsm].
  apply Z.ltb_lt in Hmp; apply Z.ltb_lt in Hsm.
  set (acc1 := search_range_once le kind om val r_lo sure_max v_size acc).
  assert (Hwa1 : wf_str_acc acc1) by (apply search_range_once_wf; assumption).
  assert (Hinv1 : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out (sure_max + 1) acc1)
    by (eapply search_range_once_sound; try eassumption; unfold sure_max; lia).
  destruct (sa_stop acc1) eqn:Est1.
  - split.
    + intro Hge. exfalso. destruct Hinv1 as [H1 _].
      destruct (H1 ltac:(lia)) as [Hs _]. rewrite Est1 in Hs. discriminate.
    + intro Hlt. destruct Hinv1 as [H1 H2].
      destruct (Z.lt_ge_cases o_hit (sure_max + 1)) as [Hlt1 | Hge1]; [apply H2; exact Hlt1 |].
      exfalso. destruct (H1 Hge1) as [Hs _]. rewrite Est1 in Hs. discriminate.
  - set (next_lo := round_up_mod (sure_max + 1) (r_lo mod w) w).
    assert (Hr_bd : 0 <= r_lo mod w < w) by (apply Z.mod_pos_bound; exact Hw).
    assert (Hnl_ge : sure_max + 1 <= next_lo) by (apply round_up_mod_ge; exact Hw).
    assert (Hnl_mod : next_lo mod w = o_start mod w).
    { unfold next_lo. rewrite round_up_mod_mod by assumption. exact Hrlrem. }
    assert (Hinv1_nl : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out next_lo acc1).
    { destruct Hinv1 as [H1 H2]. split.
      - intro Hge. apply H1. lia.
      - intro Hlt. apply H2.
        destruct (Z.lt_ge_cases o_hit (sure_max + 1)) as [Hok | Hbad]; [exact Hok |].
        exfalso. pose proof (round_up_mod_least (sure_max + 1) (r_lo mod w) w o_hit Hw Hr_bd Hbad
                               (eq_trans Hhitrem (eq_sym Hrlrem))) as Hle.
        unfold next_lo in Hlt. lia. }
    destruct (Z.ltb_spec r_hi next_lo) as [Hempty | Hnonempty].
    + split; [intro Hge; exact (proj1 Hinv1 ltac:(lia)) | intro Hlt; exact (proj2 Hinv1_nl ltac:(lia))].
    + eapply search_range_once_sound; try eassumption.
Qed.

(** Soundness of [fold_offsm_slices] across all slices of [om]. *)
Lemma fold_offsm_slices_sound :
  forall le M val kind full_om start max_b slices acc o_start target limit_chars out o_hit cursor,
    wf_str_kind kind -> wf_offsetmap full_om -> wf_validity val ->
    size_from_validity val = Value (om_size full_om) ->
    gamma_offsetmap le full_om M ->
    wf_slices_from cursor slices ->
    Forall (fun s => gamma_slice le s M) slices ->
    wf_str_acc acc ->
    0 <= o_start -> start <= o_hit -> o_hit <= max_b ->
    o_hit mod sk_char_bits kind = o_start mod sk_char_bits kind ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (forall j, 0 <= j -> o_start + j * sk_char_bits kind < o_hit ->
       valid_access val (o_start + j * sk_char_bits kind) (sk_char_bits kind) /\
       exists vj, mem_char_at le M (o_start + j * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) vj /\
                  vj <> c_wrap_int (sk_char_bits kind) (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) ->
    (match out with
     | CSO_Found k => o_hit = o_start + k * sk_char_bits kind
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * sk_char_bits kind) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * sk_char_bits kind /\
          valid_access val (o_start + k * sk_char_bits kind) (sk_char_bits kind) /\
          mem_char_at le M (o_start + k * sk_char_bits kind) (sk_char_bits kind) (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end) ->
    (slices = [] -> o_hit < cursor) ->
    (slices <> [] -> o_hit <= om_last_hi slices) ->
    acc_inv (sk_char_bits kind) o_start o_hit (sk_stop_at_0 kind) limit_chars out cursor acc ->
    sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out
      (sa_read (fold_offsm_slices le kind full_om val start max_b (o_start mod sk_char_bits kind) slices acc)).
Proof.
  intros le M val kind full_om start max_b slices.
  induction slices as [| s tl IH];
    intros acc o_start target limit_chars out o_hit cursor
      Hk Hwom Hwv Hszv Hgom Hwsf Hgs Hwa Hs0 Hst_h Hh_mx Hhitrem
      Hgt Hlim_g Hspec Hbef Hhit Hnil Hnend Hinv; simpl.
  - exact (proj2 Hinv (Hnil eq_refl)).
  - destruct Hwsf as (Hws & Hlo & _ & Hwtl).
    pose proof (proj1 Hws) as Hlh_s.
    inversion Hgs as [| ? ? Hgslice Hgtl]. subst.
    set (w := sk_char_bits kind) in *.
    assert (Hw : 0 < w) by (destruct Hk; assumption).
    assert (Hr_bd : 0 <= o_start mod w < w) by (apply Z.mod_pos_bound; exact Hw).
    destruct (sa_stop acc) eqn:Estop.
    + destruct Hinv as [H1 H2].
      destruct (Z.lt_ge_cases o_hit (sl_lo s)) as [Hlt | Hge]; [exact (H2 Hlt) |].
      exfalso. destruct (H1 Hge) as [Hs _]. rewrite Estop in Hs. discriminate.
    + assert (Htl_nil : tl = [] -> o_hit < sl_hi s + 1).
      { intro Etl. subst tl. specialize (Hnend ltac:(discriminate)). simpl in Hnend. lia. }
      assert (Htl_nend : tl <> [] -> o_hit <= om_last_hi tl).
      { intro Hne. specialize (Hnend ltac:(discriminate)).
        destruct tl as [| s2 tl']; [contradiction | exact Hnend]. }
      set (s_lo := Z.max start (sl_lo s)).
      set (s_hi := Z.min max_b (sl_hi s)).
      destruct (Z.ltb_spec s_hi s_lo) as [Hskip1 | Hnskip1].
      * assert (Hinv' : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out (sl_hi s + 1) acc).
        { destruct Hinv as [H1 H2]. split; [intro Hge; apply H1; lia | intro Hlt; apply H2; unfold s_lo, s_hi in Hskip1; lia]. }
        eapply IH; [exact Hk | exact Hwom | exact Hwv | exact Hszv | exact Hgom
          | exact Hwtl | exact Hgtl | exact Hwa | exact Hs0 | exact Hst_h | exact Hh_mx
          | exact Hhitrem | exact Hgt | exact Hlim_g | exact Hspec | exact Hbef | exact Hhit
          | exact Htl_nil | exact Htl_nend | exact Hinv'].
      * set (min_o := round_up_mod s_lo (o_start mod w) w).
        assert (Hmo_ge : s_lo <= min_o) by (apply round_up_mod_ge; exact Hw).
        assert (Hmo_mod : min_o mod w = o_start mod w) by (apply round_up_mod_mod; assumption).
        destruct (Z.ltb_spec s_hi min_o) as [Hskip2 | Hnskip2].
        -- assert (Hinv' : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out (sl_hi s + 1) acc).
           { destruct Hinv as [H1 H2]. split; [intro Hge; apply H1; lia | intro Hlt; apply H2].
             destruct (Z.lt_ge_cases o_hit (sl_lo s)) as [Hok | Hbad]; [exact Hok |].
             exfalso.
             assert (Ho_ge : s_lo <= o_hit) by (unfold s_lo; lia).
             pose proof (round_up_mod_least s_lo (o_start mod w) w o_hit Hw Hr_bd Ho_ge Hhitrem).
             unfold s_hi, min_o in *. lia. }
           eapply IH; [exact Hk | exact Hwom | exact Hwv | exact Hszv | exact Hgom
             | exact Hwtl | exact Hgtl | exact Hwa | exact Hs0 | exact Hst_h | exact Hh_mx
             | exact Hhitrem | exact Hgt | exact Hlim_g | exact Hspec | exact Hbef | exact Hhit
             | exact Htl_nil | exact Htl_nend | exact Hinv'].
        -- assert (Hinv_mo : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out min_o acc).
           { destruct Hinv as [H1 H2]. split; [intro Hge; apply H1; unfold s_lo in *; lia | intro Hlt; apply H2].
             destruct (Z.lt_ge_cases o_hit (sl_lo s)) as [Hok | Hbad]; [exact Hok |].
             exfalso.
             assert (Ho_ge : s_lo <= o_hit) by (unfold s_lo; lia).
             pose proof (round_up_mod_least s_lo (o_start mod w) w o_hit Hw Hr_bd Ho_ge Hhitrem).
             unfold min_o in *. lia. }
           assert (Hstep :
             let acc' :=
               if ((sl_hi s + 1) mod w =? o_start mod w) &&
                  (vou_is_isotropic (sl_val s) || ((sl_modu s =? w) && (abs_rem s =? o_start mod w))) then
                 read_char kind (ii_mk_range (Some min_o) (Some s_hi) (o_start mod w) w) (sl_val s) acc
               else
                 search_offsetmap_range le kind full_om val min_o s_hi (sl_modu s) acc in
             wf_str_acc acc' /\
             acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out (s_hi + 1) acc').
           { destruct (((sl_hi s + 1) mod w =? o_start mod w) &&
                       (vou_is_isotropic (sl_val s) || ((sl_modu s =? w) && (abs_rem s =? o_start mod w)))) eqn:Efast.
             - apply andb_true_iff in Efast; destruct Efast as [Ehi_al Eiso_or].
               apply Z.eqb_eq in Ehi_al.
               pose proof Hws as (_ & Hms & _ & Hwvs & _).
               set (off := ii_mk_range (Some min_o) (Some s_hi) (o_start mod w) w).
               assert (Hwoff : wf_ival_in off) by (apply ii_mk_range_wf).
               split; [apply read_char_wf; assumption |].
               assert (Hoff_rem : forall o', gamma_ival_in off o' -> o' mod w = o_start mod w).
               { intros o' Hgo'. apply ii_mk_range_iff in Hgo'; [| exact Hw].
                 destruct Hgo' as (_ & _ & Hmo). rewrite Z.mod_mod in Hmo by lia. exact Hmo. }
               assert (Hallv : forall o', gamma_ival_in off o' -> valid_access val o' w ->
                 gamma_v le w (sl_val s) (mem_read_slice M o')).
               { intros o' Hgo' _. apply ii_mk_range_iff in Hgo'; [| exact Hw].
                 destruct Hgo' as (Ho1 & Ho2 & Hmo). simpl in Ho1, Ho2.
                 rewrite Z.mod_mod in Hmo by lia.
                 assert (Ho_in_hi : o' + w - 1 <= sl_hi s).
                 { destruct (Z_le_gt_dec (o' + w) (sl_hi s + 1)) as [Hle | Hgt']; [lia |].
                   assert (Hdif : (sl_hi s + 1 - o') mod w = 0)
                     by (rewrite Zminus_mod, Ehi_al, Hmo, Z.sub_diag, Z.mod_0_l by lia; reflexivity).
                   pose proof (Z.div_mod (sl_hi s + 1 - o') w ltac:(lia)) as Hdm.
                   rewrite Hdif, Z.add_0_r in Hdm.
                   assert (1 <= (sl_hi s + 1 - o') / w) by nia. unfold s_hi in Ho2; nia. }
                 apply orb_true_iff in Eiso_or. destruct Eiso_or as [Hiso | Hal].
                 - rewrite gamma_v_isotropic_iff by exact Hiso.
                   intros k Hk'. unfold mem_read_slice.
                   eapply gamma_slice_implies_bit; [exact Hws | exact Hgslice | unfold s_lo in *; lia].
                 - apply andb_true_iff in Hal; destruct Hal as [Hm_eq Hr_eq].
                   apply Z.eqb_eq in Hm_eq; apply Z.eqb_eq in Hr_eq.
                   destruct (Hgslice o' (eq_trans (f_equal (Z.modulo o') Hm_eq) (eq_trans Hmo (eq_sym Hr_eq)))
                               ltac:(unfold s_hi in *; lia) ltac:(unfold s_lo in *; lia)) as [cw [Hcw Hp]].
                   rewrite Hm_eq in Hcw.
                   eapply gamma_v_eq_on; [| exact Hcw].
                   intros k Hk'. unfold mem_read_slice. symmetry.
                   replace k with ((o' + k) - o') at 2 by lia.
                   apply Hp. unfold s_lo in *; lia. }
               destruct (Z.lt_ge_cases o_hit min_o) as [Hdone | Hnotdone].
               + split; [lia | intros _; unfold read_char; simpl; apply sr_covers_scan_join_l; exact (proj2 Hinv_mo Hdone)].
               + destruct (proj1 Hinv_mo Hnotdone) as [_ Hfr0].
                 split.
                 * intro Hge.
                   assert (Hoff_mx : exists mx, ii_max off = Some mx /\ gamma_ival_in off mx /\
                                                mx <= s_hi /\ mx mod w = o_start mod w).
                   { unfold off, ii_mk_range.
                     replace (w <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hw).
                     rewrite Z.mod_mod by lia.
                     assert (Hru : round_up_mod min_o (o_start mod w) w = min_o)
                       by (apply Z.le_antisymm; [apply round_up_mod_least; lia || exact Hmo_mod | apply round_up_mod_ge; exact Hw]).
                     assert (Hrd_ge : min_o <= round_down_mod s_hi (o_start mod w) w)
                       by (apply round_down_mod_greatest; assumption).
                     assert (Hrd_le : round_down_mod s_hi (o_start mod w) w <= s_hi)
                       by (apply round_down_mod_le; exact Hw).
                     assert (Hrd_m : (round_down_mod s_hi (o_start mod w) w) mod w = o_start mod w)
                       by (apply round_down_mod_mod; assumption).
                     rewrite Hru.
                     replace (round_down_mod s_hi (o_start mod w) w <? min_o) with false
                       by (symmetry; apply Z.ltb_ge; exact Hrd_ge).
                     exists (round_down_mod s_hi (o_start mod w) w).
                     split; [reflexivity | split; [simpl; repeat split; lia || exact Hrd_m | split; [exact Hrd_le | exact Hrd_m]]]. }
                   eapply read_char_preserves_before_hit; [exact Hk | exact Hwoff | exact Hwvs | exact Hwa
                     | exact Hs0 | exact Hfr0 | exact Hgt | exact Hspec | exact Hbef | exact Hoff_mx | exact Hallv | lia].
                 * intro Hlt. unfold read_char. simpl. apply sr_covers_scan_join_r.
                   assert (Hgoh : gamma_ival_in off o_hit).
                   { apply ii_mk_range_sound; [exact Hw | simpl; exact Hnotdone | simpl; lia |].
                     rewrite Z.mod_mod by lia. exact Hhitrem. }
                   eapply read_one_char_at_hit; [exact Hk | exact Hwoff | exact (proj2 Hwa) | exact Hwvs
                     | exact Hs0 | exact Hfr0 | exact Hgt | exact Hlim_g | exact Hspec | exact Hhit
                     | exact Hgoh | exact Hoff_rem | exact Hallv].
             - pose proof Hws as (_ & Hms & _).
               split; [apply search_offsetmap_range_wf; assumption |].
               eapply search_offsetmap_range_sound; try eassumption. }
           set (acc' :=
             if ((sl_hi s + 1) mod w =? o_start mod w) &&
                (vou_is_isotropic (sl_val s) || ((sl_modu s =? w) && (abs_rem s =? o_start mod w))) then
               read_char kind (ii_mk_range (Some min_o) (Some s_hi) (o_start mod w) w) (sl_val s) acc
             else
               search_offsetmap_range le kind full_om val min_o s_hi (sl_modu s) acc) in *.
           destruct Hstep as [Hwa' [Hinv'1 Hinv'2]].
           assert (Hinv_next : acc_inv w o_start o_hit (sk_stop_at_0 kind) limit_chars out (sl_hi s + 1) acc').
           { split; [intro Hge; apply Hinv'1; unfold s_hi; lia | intro Hlt; apply Hinv'2; unfold s_hi; lia]. }
           eapply IH; [exact Hk | exact Hwom | exact Hwv | exact Hszv | exact Hgom
             | exact Hwtl | exact Hgtl | exact Hwa' | exact Hs0 | exact Hst_h | exact Hh_mx
             | exact Hhitrem | exact Hgt | exact Hlim_g | exact Hspec | exact Hbef | exact Hhit
             | exact Htl_nil | exact Htl_nend | exact Hinv_next].
Qed.

(** End-to-end soundness of [search_offsm] against [concrete_scan_spec]. *)
Theorem search_offsm_sound :
  forall le M val kind offset om o_start target limit_chars out,
    wf_str_kind kind -> wf_ival_in offset -> wf_offsetmap om -> wf_validity val ->
    size_from_validity val = Value (om_size om) ->
    gamma_offsetmap le om M ->
    0 <= o_start ->
    gamma_ival_in offset o_start ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le M val o_start (sk_char_bits kind) (sk_signed kind)
      (sk_stop_at_0 kind) target limit_chars out ->
    (match out with CSO_NotFound 0 => limit_chars <> Some 0 | _ => True end) ->
    sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out
      (search_offsm le kind val offset (o_start mod sk_char_bits kind) om).
Proof.
  intros le M val kind offset om o_start target limit_chars out
    Hk Hwo Hwom Hwv Hszv Hgom Hs0 Hgs Hgt Hlim_g Hspec Hnlim0.
  set (w := sk_char_bits kind) in *.
  assert (Hw : 0 < w) by (destruct Hk; assumption).
  set (base_max := match validity_bounds val with Some (_, mx) => mx | None => -1 end).
  set (limit_max := match sk_limit kind with Some lim => ii_max lim | None => None end).
  set (max_b := match ii_max offset, limit_max with
                | Some ms, Some ml => Z.min base_max (ms + ml - 1)
                | _, _ => base_max
                end).
  assert (Hva_le_bm : forall o', valid_access val o' w -> 0 <= o' /\ o' + w - 1 <= base_max /\ o' <= om_size om - 1).
  { intros o' Hva'.
    destruct (LmapModel.valid_access_bounds _ _ _ _ Hwv Hszv Hva') as (_ & Ho1 & Ho2).
    destruct Hva' as [_ Hvb]. unfold base_max.
    destruct (validity_bounds val) as [[vmin vmax] |]; [| contradiction]. lia. }
  assert (Hexist_hit : exists o_hit,
    pos_min_int offset <= o_hit /\ o_hit <= max_b /\ o_hit <= om_size om - 1 /\
    o_hit mod w = o_start mod w /\
    (forall j, 0 <= j -> o_start + j * w < o_hit ->
       valid_access val (o_start + j * w) w /\
       exists vj, mem_char_at le M (o_start + j * w) w (sk_signed kind) vj /\
                  vj <> c_wrap_int w (sk_signed kind) target /\
                  (sk_stop_at_0 kind = true -> vj <> 0)) /\
    (match out with
     | CSO_Found k => o_hit = o_start + k * w
     | CSO_NotFound k =>
         (0 < k /\ limit_chars = Some k /\ o_hit = o_start + (k - 1) * w) \/
         (sk_stop_at_0 kind = true /\ o_hit = o_start + k * w /\
          valid_access val (o_start + k * w) w /\
          mem_char_at le M (o_start + k * w) w (sk_signed kind) 0 /\
          (limit_chars = Some k -> False))
     end)).
  { pose proof (pos_min_int_le offset o_start Hs0 Hgs) as Hpm.
    destruct out as [k | k].
    - destruct Hspec as (_ & Hk0 & Hklim & Hvak & Hmck & Hprev).
      exists (o_start + k * w).
      destruct (Hva_le_bm _ Hvak) as (Ho1 & Ho2 & Ho3).
      split; [nia | split; [| split; [exact Ho3 | split; [rewrite Z.mod_add by lia; reflexivity | split; [| reflexivity]]]]].
      + unfold max_b. destruct (ii_max offset) as [ms |] eqn:Ems;
          destruct limit_max as [ml |] eqn:Eml; try lia.
        destruct limit_chars as [lim |]; destruct (sk_limit kind) as [lim_iv |] eqn:Elim;
          try contradiction; try discriminate.
        unfold limit_max in Eml. rewrite ?Elim in Eml.
        pose proof (ii_max_sound _ _ _ Ems Hgs).
        pose proof (ii_max_sound _ _ _ Eml Hlim_g). nia.
      + intros j Hj0 Hjlt. apply Hprev. nia.
    - destruct Hspec as (_ & Hk0 & Hprev & [Hlim_eq | (Hs0_t & Hklim & Hvak & Hmc0 & Hnet0)]).
      + assert (Hkpos : 0 < k).
        { destruct (Z.eq_dec k 0) as [-> | Hne]; [exfalso; exact (Hnlim0 Hlim_eq) | lia]. }
        exists (o_start + (k - 1) * w).
        destruct (Hprev (k - 1) ltac:(lia)) as (Hvak1 & _).
        destruct (Hva_le_bm _ Hvak1) as (Ho1 & Ho2 & Ho3).
        split; [nia | split; [| split; [exact Ho3 | split; [rewrite Z.mod_add by lia; reflexivity | split; [| left; auto]]]]].
        * unfold max_b. destruct (ii_max offset) as [ms |] eqn:Ems;
            destruct limit_max as [ml |] eqn:Eml; try lia.
          rewrite Hlim_eq in Hlim_g.
          destruct (sk_limit kind) as [lim_iv |] eqn:Elim; [| contradiction].
          unfold limit_max in Eml. rewrite ?Elim in Eml.
          pose proof (ii_max_sound _ _ _ Ems Hgs).
          pose proof (ii_max_sound _ _ _ Eml Hlim_g). nia.
        * intros j Hj0 Hjlt. apply Hprev. nia.
      + exists (o_start + k * w).
        destruct (Hva_le_bm _ Hvak) as (Ho1 & Ho2 & Ho3).
        split; [nia | split; [| split; [exact Ho3 | split; [rewrite Z.mod_add by lia; reflexivity | split; [| right; split; [exact Hs0_t | split; [reflexivity | split; [exact Hvak | split; [exact Hmc0 | intro E; subst; lia]]]]]]]]].
        * unfold max_b. destruct (ii_max offset) as [ms |] eqn:Ems;
            destruct limit_max as [ml |] eqn:Eml; try lia.
          destruct limit_chars as [lim |]; destruct (sk_limit kind) as [lim_iv |] eqn:Elim;
            try contradiction; try discriminate.
          unfold limit_max in Eml. rewrite ?Elim in Eml.
          pose proof (ii_max_sound _ _ _ Ems Hgs).
          pose proof (ii_max_sound _ _ _ Eml Hlim_g). nia.
        * intros j Hj0 Hjlt. apply Hprev. nia. }
  destruct Hexist_hit as (o_hit & Hpm_h & Hh_mx & Hh_sz & Hhitrem & Hbef & Hhit).
  unfold search_offsm. fold w base_max limit_max max_b.
  assert (Hcov : sr_covers_scan w o_start (sk_stop_at_0 kind) limit_chars out
    (sa_read (fold_offsm_slices le kind om val (pos_min_int offset) max_b (o_start mod w) om
                (mk_str_acc sr_empty offset false)))).
  { eapply fold_offsm_slices_sound with (cursor := 0);
      [exact Hk | exact Hwom | exact Hwv | exact Hszv | exact Hgom
      | exact Hwom | exact Hgom | split; [exact sr_empty_wf | exact Hwo]
      | exact Hs0 | exact Hpm_h | exact Hh_mx | exact Hhitrem
      | exact Hgt | exact Hlim_g | exact Hspec | exact Hbef | exact Hhit | | |].
    - intro Eom. subst om. unfold om_size in Hh_sz. simpl in Hh_sz.
      pose proof (pos_min_int_nonneg offset). lia.
    - intro Hne. unfold om_size in Hh_sz. destruct om; [contradiction | lia].
    - split; [intros _; simpl; auto | intro Hlt; pose proof (pos_min_int_nonneg offset); lia]. }
  destruct (negb _ && _); exact Hcov.
Qed.

Lemma search_all_rems_mono : forall fuel le kind val offset om cur acc w o_start s0 lim out,
  sr_covers_scan w o_start s0 lim out acc ->
  sr_covers_scan w o_start s0 lim out (search_all_rems fuel le kind val offset om cur acc).
Proof.
  induction fuel as [| f IH]; intros le kind val offset om cur acc w o_start s0 lim out Hc; simpl; [exact Hc |].
  apply IH. apply sr_covers_scan_join_l. exact Hc.
Qed.

Lemma search_all_rems_hits : forall fuel le kind val offset om cur acc w o_start s0 lim out r_t,
  cur <= r_t < cur + Z.of_nat fuel ->
  sr_covers_scan w o_start s0 lim out (search_offsm le kind val offset r_t om) ->
  sr_covers_scan w o_start s0 lim out (search_all_rems fuel le kind val offset om cur acc).
Proof.
  induction fuel as [| f IH]; intros le kind val offset om cur acc w o_start s0 lim out r_t Hr Hc; [lia |].
  simpl. destruct (Z.eq_dec cur r_t) as [-> | Hne].
  - apply search_all_rems_mono. apply sr_covers_scan_join_r. exact Hc.
  - apply (IH _ _ _ _ _ (cur + 1) _ w o_start s0 lim out r_t);
      [rewrite Nat2Z.inj_succ in Hr; lia | exact Hc].
Qed.

Theorem search_base_sound :
  forall env le st cs kind offset b o_start target limit_chars out,
    wf_env env -> wf_model env st -> wf_str_kind kind -> wf_ival_in offset ->
    gamma_model env le st cs ->
    0 <= b -> cs_live cs b = true -> 0 <= o_start ->
    gamma_ival_in offset o_start ->
    gamma_ival_in (sk_search kind) (c_wrap_int (sk_char_bits kind) (sk_signed kind) target) ->
    (match limit_chars, sk_limit kind with
     | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * sk_char_bits kind)
     | None, None => True
     | _, _ => False
     end) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b) o_start (sk_char_bits kind)
      (sk_signed kind) (sk_stop_at_0 kind) target limit_chars out ->
    (match out with CSO_NotFound 0 => limit_chars <> Some 0 | _ => True end) ->
    sr_covers_scan (sk_char_bits kind) o_start (sk_stop_at_0 kind) limit_chars out
      (search_base env le kind offset b st).
Proof.
  intros env le st cs kind offset b o_start target limit_chars out
    He Hst Hk Hwo Hg Hb Hl Hs0 Hgs Hgt Hlim_g Hspec Hnlim0.
  assert (Hva_ex : exists o', valid_access (env_validity env b) o' (sk_char_bits kind)).
  { destruct out as [k | k].
    - destruct Hspec as (_ & _ & _ & Hva & _). eexists; exact Hva.
    - destruct Hspec as (_ & Hk0 & Hprev & [Hle | (_ & _ & Hva & _)]).
      + assert (0 < k) by (destruct (Z.eq_dec k 0) as [-> |]; [exfalso; exact (Hnlim0 Hle) | lia]).
        destruct (Hprev 0 ltac:(lia)) as [Hva _]. eexists; exact Hva.
      + eexists; exact Hva. }
  destruct Hva_ex as [o_v Hva_v].
  pose proof (LmapModel.valid_access_not_invalid _ _ _ Hva_v) as Hninv.
  pose proof (LmapModel.m_find_base_or_default_sound env le b st cs Hg Hb Hl Hninv) as Hfb.
  unfold search_base.
  destruct (LmapModel.m_find_base_or_default env b st) as [| | om |] eqn:Ef.
  - contradiction.
  - destruct out as [k | k]; simpl.
    + split; [apply LocationsSpec.ii_top_gamma |].
      destruct Hspec as [Hw [Hk0 _]]. apply ii_nonneg_gamma. nia.
    + split; [reflexivity | intros _ Hkpos; destruct Hspec as [Hw _]; apply ii_nonneg_gamma; nia].
  - destruct (LmapModel.m_find_base_or_default_wf env b st om Hst Ef) as [Hwom Hszv].
    rename Hfb into Hgom.
    destruct offset as [| lo hi r m]; [contradiction |].
    set (w := sk_char_bits kind) in *.
    assert (Hw : 0 < w) by (destruct Hk; assumption).
    destruct (Z.eqb_spec (m mod w) 0) as [Hmw | Hnmw].
    + assert (Hrem_eq : r mod w = o_start mod w).
      { destruct Hgs as (_ & _ & Hos_m).
        destruct Hwo as (Hm & Hr & _).
        pose proof (Z.div_mod o_start m ltac:(lia)) as Hd1. rewrite Hos_m in Hd1.
        pose proof (Z.div_mod m w ltac:(lia)) as Hd2. rewrite Hmw, Z.add_0_r in Hd2.
        replace o_start with (r + (o_start / m * (m / w)) * w) by nia.
        rewrite Z.mod_add by lia. reflexivity. }
      rewrite Hrem_eq.
      eapply search_offsm_sound; [exact Hk | exact Hwo | exact Hwom
        | exact (LmapModel.wf_env_validity env b He Hb) | exact Hszv | exact Hgom
        | exact Hs0 | exact Hgs | exact Hgt | exact Hlim_g | exact Hspec | exact Hnlim0].
    + destruct (Z.leb_spec w 64) as [Hw64 | Hwbig].
      * apply search_all_rems_hits with (r_t := o_start mod w).
        -- rewrite Z2Nat.id by lia. pose proof (Z.mod_pos_bound o_start w Hw). lia.
        -- eapply search_offsm_sound; [exact Hk | exact Hwo | exact Hwom
             | exact (LmapModel.wf_env_validity env b He Hb) | exact Hszv | exact Hgom
             | exact Hs0 | exact Hgs | exact Hgt | exact Hlim_g | exact Hspec | exact Hnlim0].
      * destruct out as [k | k]; simpl.
        -- split; [apply LocationsSpec.ii_top_gamma |].
           destruct Hspec as [_ [Hk0 _]]. apply ii_nonneg_gamma. nia.
        -- split; [reflexivity | intros _ Hkpos; apply ii_nonneg_gamma; nia].
  - contradiction.
Qed.

(** ========================================================================= *)
(** Section 5: Return builders ([return_length], [return_pointer],            *)
(**            [return_top]) and [do_search]                                  *)
(** ========================================================================= *)

Definition return_length (kind : str_search_kind) (zero : bool)
  (bm : list (base_id * str_search_res)) : addr_bytes :=
  let pos0 := if zero then ii_zero else IBot in
  let pos1 := fold_left (fun acc kv => LocationsSpec.ii_hull acc (sr_length (snd kv))) bm pos0 in
  let pos2 :=
    match sk_limit kind with
    | None => pos1
    | Some lim =>
        match ii_max lim with
        | Some mx => ii_backward_le pos1 mx
        | None => pos1
        end
    end in
  let pos3 := ii_scale_div_pos (sk_char_bits kind) pos2 in
  ab_inject_ival (ii_backward_ge pos3 0).

(** [return_pointer]: joins [NULL -> 0] via [ab_add_null_zero] rather than
    overwriting [base_null], fixing BMEM-04 (#52, [builtins_string.ml:298]). *)
Definition return_pointer (zero : bool)
  (bm : list (base_id * str_search_res)) : addr_bytes :=
  let loc_bits :=
    fold_left (fun acc kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) acc)
      bm LocationsSpec.ab_bottom in
  let cval := LocationsSpec.ab_to_bytes loc_bits in
  if zero || existsb (fun kv => sr_null (snd kv)) bm
  then ab_add_null_zero cval
  else cval.

(** Total [return_top]: handles [ABTop BSTop] without crashing, fixing
    BMEM-05 (#53, [builtins_string.ml:302-305]). *)
Definition return_top (length : bool) (str : addr_bytes) : addr_bytes :=
  if length then ab_top_int
  else
    match str with
    | ABTop CvalTypes.BSTop org => ABTop CvalTypes.BSTop org
    | ABTop (CvalTypes.BSFin l) org => ab_add_null_zero (ABTop (CvalTypes.BSFin l) org)
    | ABMap m => ab_add_null_zero (ABMap (am_map (fun _ _ => LocationsSpec.ii_top) m))
    end.

Lemma return_length_wf : forall kind zero bm,
  wf_addr (return_length kind zero bm).
Proof.
  intros kind zero bm. unfold return_length.
  apply ab_inject_ival_wf, ii_backward_ge_wf.
Qed.

Lemma fold_ab_add_wf : forall (bm : list (base_id * str_search_res)) acc,
  wf_addr acc ->
  Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm ->
  wf_addr (fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a) bm acc).
Proof.
  induction bm as [| [b r] tl IH]; intros acc Hacc Hf; simpl; [exact Hacc |].
  inversion Hf as [| ? ? [Hb [Hro _]] Htl]; subst.
  apply IH; [apply LocationsSpec.ab_add_wf; assumption | exact Htl].
Qed.

Lemma fold_ab_add_keep : forall (bm : list (base_id * str_search_res)) acc b o,
  wf_addr acc ->
  Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm ->
  gamma_addr acc b o ->
  gamma_addr (fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a) bm acc) b o.
Proof.
  induction bm as [| [b1 r1] tl IH]; intros acc b o Hacc Hf Hg; simpl; [exact Hg |].
  inversion Hf as [| ? ? [Hb1 [Hro1 _]] Htl]; subst.
  apply IH; [apply LocationsSpec.ab_add_wf; assumption | exact Htl | apply LocationsSpec.ab_add_keep; assumption].
Qed.

Lemma fold_ab_add_in : forall (bm : list (base_id * str_search_res)) acc b r o,
  wf_addr acc ->
  Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm ->
  In (b, r) bm ->
  gamma_ival_in (sr_offset r) o ->
  gamma_addr (fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a) bm acc) b o.
Proof.
  induction bm as [| [b1 r1] tl IH]; intros acc b r o Hacc Hf Hin Hg; [contradiction |].
  inversion Hf as [| ? ? [Hb1 [Hro1 _]] Htl]; subst.
  simpl in *. destruct Hin as [E | Hin].
  - inversion E; subst b1 r1.
    apply fold_ab_add_keep; [apply LocationsSpec.ab_add_wf; assumption | exact Htl |].
    apply LocationsSpec.ab_add_new; assumption.
  - apply (IH _ b r o); [apply LocationsSpec.ab_add_wf; assumption | exact Htl | exact Hin | exact Hg].
Qed.

Lemma return_pointer_wf : forall zero bm,
  Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm ->
  wf_addr (return_pointer zero bm).
Proof.
  intros zero bm Hf. unfold return_pointer.
  assert (Hw1 : wf_addr (LocationsSpec.ab_to_bytes
                           (fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a)
                              bm LocationsSpec.ab_bottom))).
  { apply LocationsSpec.ab_to_bytes_wf, fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hf]. }
  destruct (zero || _); [apply ab_add_null_zero_wf; exact Hw1 | exact Hw1].
Qed.

(** Explicit theorem for BMEM-04 (#52): [return_pointer] with [null = true]
    preserves non-zero offsets on [base_null] (e.g., absolute addresses [0x100])
    alongside [NULL -> 0]. *)
Theorem return_pointer_preserves_abs_null : forall zero bm r o,
  Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm ->
  In (base_null, r) bm ->
  gamma_ival_in (sr_offset r) o ->
  (zero = true \/ sr_null r = true) ->
  gamma_addr (return_pointer zero bm) base_null (o / 8) /\
  gamma_addr (return_pointer zero bm) base_null 0.
Proof.
  intros zero bm r o Hf Hin Hgo Hnull.
  unfold return_pointer.
  set (lb := fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a)
               bm LocationsSpec.ab_bottom).
  assert (Hwlb : wf_addr lb) by (apply fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hf]).
  assert (Hglb : gamma_addr lb base_null o) by (eapply fold_ab_add_in; [exact LocationsSpec.ab_bottom_wf | exact Hf | exact Hin | exact Hgo]).
  assert (Hgb : gamma_addr (LocationsSpec.ab_to_bytes lb) base_null (o / 8))
    by (apply LocationsSpec.ab_to_bytes_sound; assumption).
  assert (Hflag : zero || existsb (fun kv : base_id * str_search_res => sr_null (snd kv)) bm = true).
  { apply orb_true_iff. destruct Hnull as [-> | Hn]; [left; reflexivity | right].
    apply existsb_exists. exists (base_null, r). split; [exact Hin | exact Hn]. }
  rewrite Hflag. split.
  - apply ab_add_null_zero_keep; [apply LocationsSpec.ab_to_bytes_wf; exact Hwlb | exact Hgb].
  - apply ab_add_null_zero_null; apply LocationsSpec.ab_to_bytes_wf; exact Hwlb.
Qed.

Theorem return_top_wf : forall length str,
  wf_addr str -> wf_addr (return_top length str).
Proof.
  intros length [bs org | m] Hw; unfold return_top;
    destruct length; try (apply ab_inject_ival_wf; exact LocationsSpec.ii_top_wf).
  - destruct bs as [| l]; [exact Hw | apply ab_add_null_zero_wf; exact Hw].
  - apply ab_add_null_zero_wf. destruct Hw as [Hs Hf].
    split; [apply am_map_sorted; exact Hs |].
    apply Forall_forall. intros [b iv] Hin.
    pose proof (am_map_sorted _ _ (fun _ (_ : ival_in) => LocationsSpec.ii_top) m Hs) as Hsm.
    apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
    rewrite am_find_map in Hin by exact Hs.
    destruct (am_find b m) as [iv0 |] eqn:E; [| discriminate].
    inversion Hin; subst iv.
    apply (proj1 (am_find_In _ _ _ _ Hs)) in E.
    rewrite Forall_forall in Hf. destruct (Hf _ E) as (Hb0 & _).
    split; [exact Hb0 | split; [exact LocationsSpec.ii_top_wf | discriminate]].
Qed.

Theorem return_top_sound_length : forall str k,
  gamma_addr (return_top true str) base_null k.
Proof.
  intros str k. unfold return_top.
  apply ab_inject_ival_iff. split; [reflexivity | apply LocationsSpec.ii_top_gamma].
Qed.

Theorem return_top_sound_null : forall str,
  wf_addr str -> gamma_addr (return_top false str) base_null 0.
Proof.
  intros [[| l] org | m] Hw; unfold return_top.
  - unfold base_null, CvalTypes.base_null; simpl; lia.
  - apply ab_add_null_zero_null; exact Hw.
  - apply ab_add_null_zero_null.
    pose proof (return_top_wf false (ABMap m) Hw) as _.
    destruct Hw as [Hs Hf]. split; [apply am_map_sorted; exact Hs |].
    apply Forall_forall. intros [b iv] Hin.
    pose proof (am_map_sorted _ _ (fun _ (_ : ival_in) => LocationsSpec.ii_top) m Hs) as Hsm.
    apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
    rewrite am_find_map in Hin by exact Hs.
    destruct (am_find b m) as [iv0 |] eqn:E; [| discriminate].
    inversion Hin; subst iv.
    apply (proj1 (am_find_In _ _ _ _ Hs)) in E.
    rewrite Forall_forall in Hf. destruct (Hf _ E) as (Hb0 & _).
    split; [exact Hb0 | split; [exact LocationsSpec.ii_top_wf | discriminate]].
Qed.

Theorem return_top_sound_ptr : forall str b o o',
  wf_addr str -> gamma_addr str b o ->
  gamma_addr (return_top false str) b o'.
Proof.
  intros [[| l] org | m] b o o' Hw Hg; unfold return_top.
  - exact Hg.
  - apply ab_add_null_zero_keep; [exact Hw | exact Hg].
  - destruct Hw as [Hs Hf].
    assert (Hwm : wf_addr (ABMap (am_map (fun _ (_ : ival_in) => LocationsSpec.ii_top) m))).
    { split; [apply am_map_sorted; exact Hs |].
      apply Forall_forall. intros [b1 iv1] Hin.
      pose proof (am_map_sorted _ _ (fun _ (_ : ival_in) => LocationsSpec.ii_top) m Hs) as Hsm.
      apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
      rewrite am_find_map in Hin by exact Hs.
      destruct (am_find b1 m) as [iv0 |] eqn:E; [| discriminate].
      inversion Hin; subst iv1.
      apply (proj1 (am_find_In _ _ _ _ Hs)) in E.
      rewrite Forall_forall in Hf. destruct (Hf _ E) as (Hb0 & _).
      split; [exact Hb0 | split; [exact LocationsSpec.ii_top_wf | discriminate]]. }
    apply ab_add_null_zero_keep; [exact Hwm |].
    destruct Hg as [iv [Ef _]].
    exists LocationsSpec.ii_top. split; [rewrite am_find_map by exact Hs; rewrite Ef; reflexivity | apply LocationsSpec.ii_top_gamma].
Qed.

(** Validity reduction matching [builtins_string.ml:323-336]. *)
Definition reduce_by_validity (env : model_env) (size : Z) (cval : addr_bytes)
  : addr_bits * bool :=
  let addr_bits := LocationsSpec.ab_of_bytes cval in
  let loc := LocationsSpec.loc_make addr_bits (SValue size) in
  if LocationsSpec.loc_is_valid env AKRead loc then
    (addr_bits, true)
  else
    (loc_addr (LocationsSpec.loc_valid_part env AKRead true loc), false).

Lemma reduce_by_validity_wf : forall env size cval,
  0 <= size -> wf_addr cval -> wf_addr (fst (reduce_by_validity env size cval)).
Proof.
  intros env size cval Hsz Hw. unfold reduce_by_validity.
  pose proof (LocationsSpec.ab_of_bytes_wf _ Hw) as Hwb.
  destruct (LocationsSpec.loc_is_valid env AKRead _); simpl; [exact Hwb |].
  exact (proj1 (LocationsSpec.loc_valid_part_wf env AKRead true
                  (LocationsSpec.loc_make (LocationsSpec.ab_of_bytes cval) (SValue size)) (conj Hwb Hsz))).
Qed.

Lemma reduce_by_validity_sound : forall env size cval b ob,
  0 < size -> wf_addr cval ->
  gamma_addr cval b ob ->
  valid_access (env_validity env b) (8 * ob) size ->
  gamma_addr (fst (reduce_by_validity env size cval)) b (8 * ob).
Proof.
  intros env size cval b ob Hsz Hw Hg Hva.
  unfold reduce_by_validity.
  pose proof (LocationsSpec.ab_of_bytes_wf _ Hw) as Hwb.
  pose proof (proj1 (LocationsSpec.ab_of_bytes_iff cval b ob Hw) Hg) as Hgb.
  destruct (LocationsSpec.loc_is_valid env AKRead _); simpl; [exact Hgb |].
  assert (Hsz0 : 0 <= size) by lia.
  apply (LocationsSpec.loc_valid_part_sound env AKRead true
           (LocationsSpec.loc_make (LocationsSpec.ab_of_bytes cval) (SValue size)) b (8 * ob)
           (conj Hwb Hsz0) Hgb).
  - cbn [LocationsSpec.proj_size loc_size].
    apply LocationsSpec.valid_access_possibly_valid; [exact Hva | left; reflexivity].
  - intro E; discriminate.
Qed.

Definition searched_char (w : Z) (signed : bool) (cval : addr_bytes) : option ival_in :=
  match ab_project_ival cval with
  | Some iv => Some (ii_cast_int w signed iv)
  | None => None
  end.

Definition search_char (env : model_env) (le length : bool) (kind : str_search_kind)
  (st : model) (orig_str : addr_bytes) (str_bits : addr_bits) (valid : bool)
  : str_builtin_res :=
  match str_bits with
  | ABTop _ _ => mk_str_builtin_res (return_top length orig_str) true
  | ABMap m =>
      let lim_is_zero :=
        match sk_limit kind with
        | Some lim => LocationsSpec.ii_is_zero lim
        | None => false
        end in
      let bm :=
        if lim_is_zero then []
        else search_by_base env le kind m st in
      let zero :=
        match sk_limit kind with
        | Some lim => ii_contains_zero lim
        | None => false
        end in
      let res_val :=
        if length then return_length kind zero bm
        else return_pointer zero bm in
      let alarm := existsb (fun kv => sr_alarm (snd kv)) bm || negb valid in
      mk_str_builtin_res res_val alarm
  end.

Definition do_search (env : model_env) (le : bool)
  (init_search : ival_in) (stop_at_0 : bool) (w : Z) (signed length : bool)
  (st : model) (str : addr_bytes) (opt_chr opt_lim : option addr_bytes)
  : str_builtin_res :=
  if w <=? 0 then
    mk_str_builtin_res (return_top length str) true
  else
    let '(str_bits, valid) := reduce_by_validity env w str in
    let opt_s :=
      match opt_chr with
      | Some chr_v => searched_char w signed chr_v
      | None => Some init_search
      end in
    let opt_l :=
      match opt_lim with
      | None => Some None
      | Some lim_v =>
          match ab_project_ival lim_v with
          | Some iv => Some (Some (ii_backward_ge (ii_scale w iv) 0))
          | None => None
          end
      end in
    match opt_s, opt_l with
    | Some s_iv, Some l_opt =>
        let stop0 := if LocationsSpec.ii_is_zero s_iv then false else stop_at_0 in
        let kind := mk_str_kind s_iv stop0 w signed l_opt in
        search_char env le length kind st str str_bits valid
    | _, _ =>
        mk_str_builtin_res (return_top length str) true
    end.

(** General WF theorem for [do_search]. *)
Theorem do_search_wf : forall env le init_s stop0 w signed length st str opt_chr opt_lim,
  wf_model env st -> wf_addr str ->
  wf_ival_in init_s ->
  (match opt_chr with Some c => wf_addr c | None => True end) ->
  (match opt_lim with Some l => wf_addr l | None => True end) ->
  wf_addr (sbr_val (do_search env le init_s stop0 w signed length st str opt_chr opt_lim)).
Proof.
  intros env le init_s stop0 w signed length st str opt_chr opt_lim Hst Hstr His Hchr Hlim.
  unfold do_search.
  destruct (Z.leb_spec w 0) as [Hw0 | Hwpos]; [apply return_top_wf; exact Hstr |].
  pose proof (reduce_by_validity_wf env w str ltac:(lia) Hstr) as Hwred.
  destruct (reduce_by_validity env w str) as [str_bits valid]. simpl in Hwred.
  cbv zeta iota.
  assert (Hbody : forall s_iv l_opt,
    wf_ival_in s_iv ->
    (match l_opt with Some l => wf_ival_in l | None => True end) ->
    wf_addr (sbr_val (search_char env le length
      (mk_str_kind s_iv (if LocationsSpec.ii_is_zero s_iv then false else stop0) w signed l_opt)
      st str str_bits valid))).
  { intros s_iv l_opt Hws_iv Hwl_opt.
    unfold search_char.
    destruct str_bits as [bs org | m]; [apply return_top_wf; exact Hstr |].
    simpl. destruct length; [apply return_length_wf |].
    apply return_pointer_wf.
    destruct (match l_opt with Some lim => LocationsSpec.ii_is_zero lim | None => false end); [constructor |].
    destruct Hwred as [Hs Hf].
    apply Forall_forall. intros [b r] Hin.
    pose proof (am_map_sorted _ _ (fun b0 off => search_base env le
                  (mk_str_kind s_iv (if LocationsSpec.ii_is_zero s_iv then false else stop0) w signed l_opt) off b0 st) m Hs) as Hsm.
    apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
    unfold search_by_base in Hin. rewrite am_find_map in Hin by exact Hs.
    destruct (am_find b m) as [iv |] eqn:Ef; [| discriminate].
    inversion Hin; subst r.
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Ef.
    rewrite Forall_forall in Hf. destruct (Hf _ Ef) as (Hb0 & Hwiv & _).
    split; [exact Hb0 |].
    apply search_base_wf; [split; [exact Hwpos | split; [exact Hws_iv | exact Hwl_opt]] | exact Hst | exact Hwiv]. }
  destruct opt_chr as [cv |]; [unfold searched_char; destruct (ab_project_ival cv) as [ivc |] eqn:Ec |];
    try (apply return_top_wf; exact Hstr);
    (destruct opt_lim as [lv |]; [destruct (ab_project_ival lv) as [ivl |] eqn:El |];
      try (apply return_top_wf; exact Hstr);
      apply Hbody; first [apply ii_cast_int_wf; exact (ab_project_ival_wf cv ivc Hchr Ec) | exact His | apply ii_backward_ge_wf | exact I]).
Qed.

(** General soundness of [return_length] and [return_pointer]. *)
Lemma fold_sr_length_mono : forall (bm : list (base_id * str_search_res)) acc z,
  gamma_ival_in acc z ->
  gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm acc) z.
Proof.
  induction bm as [| [b r] tl IH]; intros acc z Hg; simpl; [exact Hg |].
  apply IH. apply LocationsSpec.ii_hull_sound. left. exact Hg.
Qed.

Lemma fold_sr_length_in : forall (bm : list (base_id * str_search_res)) acc b r z,
  In (b, r) bm -> gamma_ival_in (sr_length r) z ->
  gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm acc) z.
Proof.
  induction bm as [| [b1 r1] tl IH]; intros acc b r z Hin Hg; [contradiction |].
  simpl in *. destruct Hin as [E | Hin].
  - inversion E; subst b1 r1. apply fold_sr_length_mono.
    apply LocationsSpec.ii_hull_sound. right. exact Hg.
  - apply (IH _ b r z Hin Hg).
Qed.

Lemma fold_sr_length_wf : forall (bm : list (base_id * str_search_res)) acc,
  wf_ival_in acc ->
  Forall (fun kv => wf_str_res (snd kv)) bm ->
  wf_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm acc).
Proof.
  induction bm as [| [b r] tl IH]; intros acc Hacc Hf; simpl; [exact Hacc |].
  inversion Hf as [| ? ? [_ Hrl] Htl]; subst.
  apply IH; [apply LocationsSpec.ii_hull_wf; assumption | exact Htl].
Qed.

(** Master soundness theorem for [do_search] against [concrete_scan_spec]. *)
Theorem do_search_sound :
  forall env le init_s stop0 w signed length st cs str opt_chr opt_lim
         b ob target limit_chars out,
    wf_env env -> wf_model env st -> wf_addr str -> wf_ival_in init_s ->
    0 < w ->
    (match opt_chr with Some c => wf_addr c /\ gamma_addr c base_null target | None => gamma_ival_in init_s (c_wrap_int w signed target) end) ->
    (match opt_lim, limit_chars with
     | Some l, Some lim => wf_addr l /\ gamma_addr l base_null lim /\ 0 <= lim
     | None, None => True
     | _, _ => False
     end) ->
    gamma_model env le st cs ->
    gamma_addr str b ob ->
    0 <= ob ->
    cs_live cs b = true ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) w signed stop0
      target limit_chars out ->
    let res := sbr_val (do_search env le init_s stop0 w signed length st str opt_chr opt_lim) in
    if length then
      match out with
      | CSO_Found k => gamma_addr res base_null k
      | CSO_NotFound k => limit_chars = Some k -> gamma_addr res base_null k
      end
    else
      match out with
      | CSO_Found k => gamma_addr res b ((8 * ob + k * w) / 8)
      | CSO_NotFound _ => gamma_addr res base_null 0
      end.
Proof.
  intros env le init_s stop0 w signed length st cs str opt_chr opt_lim
    b ob target limit_chars out He Hst Hstr His Hw Hchr Hlim Hg Hgs Hob Hl Hspec.
  assert (Htop_ok :
    if length then
      match out with
      | CSO_Found k => gamma_addr (return_top length str) base_null k
      | CSO_NotFound k => limit_chars = Some k -> gamma_addr (return_top length str) base_null k
      end
    else
      match out with
      | CSO_Found k => gamma_addr (return_top length str) b ((8 * ob + k * w) / 8)
      | CSO_NotFound _ => gamma_addr (return_top length str) base_null 0
      end).
  { destruct length.
    - destruct out as [k | k]; [apply return_top_sound_length | intros _; apply return_top_sound_length].
    - destruct out as [k | k]; [eapply return_top_sound_ptr; eassumption | apply return_top_sound_null; exact Hstr]. }
  unfold do_search.
  replace (w <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hw).
  pose proof (reduce_by_validity_wf env w str ltac:(lia) Hstr) as Hwred.
  destruct (reduce_by_validity env w str) as [str_bits valid] eqn:Ered. simpl in Hwred.
  cbv zeta iota.
  assert (Hbody : forall s_iv l_opt,
    wf_ival_in s_iv ->
    gamma_ival_in s_iv (c_wrap_int w signed target) ->
    (match limit_chars, l_opt with
     | Some lim, Some lim_iv => wf_ival_in lim_iv /\ gamma_ival_in lim_iv (lim * w)
     | None, None => True
     | _, _ => False
     end) ->
    let res := sbr_val (search_char env le length
      (mk_str_kind s_iv (if LocationsSpec.ii_is_zero s_iv then false else stop0) w signed l_opt)
      st str str_bits valid) in
    if length then
      match out with
      | CSO_Found k => gamma_addr res base_null k
      | CSO_NotFound k => limit_chars = Some k -> gamma_addr res base_null k
      end
    else
      match out with
      | CSO_Found k => gamma_addr res b ((8 * ob + k * w) / 8)
      | CSO_NotFound _ => gamma_addr res base_null 0
      end).
  2: {
    destruct opt_chr as [cv |]; [destruct Hchr as [Hwcv Hgcv]; unfold searched_char; destruct (ab_project_ival cv) as [ivc |] eqn:Ec |];
      try exact Htop_ok;
      (destruct opt_lim as [lv |]; destruct limit_chars as [lim |]; try contradiction;
        [destruct Hlim as (Hwlv & Hglv & Hlim0); destruct (ab_project_ival lv) as [ivl |] eqn:El; try exact Htop_ok |]);
      apply Hbody;
        try (apply ii_cast_int_wf; exact (ab_project_ival_wf _ _ Hwcv Ec));
        try (apply ii_cast_int_sound; [exact Hw | exact (ab_project_ival_wf _ _ Hwcv Ec) | exact (ab_project_ival_sound _ _ _ Ec Hgcv)]);
        try exact His; try exact Hchr; try exact I;
        (split; [apply ii_backward_ge_wf |
                 apply ii_backward_ge_sound; [apply ii_scale_wf; exact (ab_project_ival_wf _ _ Hwlv El)
                   | replace (lim * w) with (w * lim) by lia; apply ii_scale_sound;
                     [exact (ab_project_ival_wf _ _ Hwlv El) | exact (ab_project_ival_sound _ _ _ El Hglv)]
                   | nia]]). }
  intros s_iv l_opt Hws_iv Hgs_iv Hlim_ok.
  unfold search_char.
  destruct str_bits as [bs org | m]; [exact Htop_ok |].
  set (stop0' := if LocationsSpec.ii_is_zero s_iv then false else stop0).
  set (kind := mk_str_kind s_iv stop0' w signed l_opt).
  assert (Hwk : wf_str_kind kind).
  { split; [exact Hw | split; [exact Hws_iv |]].
    destruct limit_chars, l_opt; try contradiction; [exact (proj1 Hlim_ok) | exact I]. }
  assert (Hspec' : concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) w signed stop0'
                     target limit_chars out).
  { unfold stop0'. destruct (LocationsSpec.ii_is_zero s_iv) eqn:Eisz; [| exact Hspec].
    pose proof (LocationsSpec.ii_is_zero_spec s_iv _ Eisz Hgs_iv) as Htw0.
    destruct out as [k | k]; destruct Hspec as (_ & Hrest).
    - destruct Hrest as (Hk0 & Hkl & Hva & Hmc & Hprev).
      split; [exact Hw | split; [exact Hk0 | split; [exact Hkl | split; [exact Hva | split; [exact Hmc |]]]]].
      intros j Hj. destruct (Hprev j Hj) as (Hvaj & vj & Hmcj & Hnet & _).
      split; [exact Hvaj | exists vj; split; [exact Hmcj | split; [exact Hnet | discriminate]]].
    - destruct Hrest as (Hk0 & Hprev & [Hle | (_ & _ & _ & _ & Hnet0)]).
      + split; [exact Hw | split; [exact Hk0 | split; [| left; exact Hle]]].
        intros j Hj. destruct (Hprev j Hj) as (Hvaj & vj & Hmcj & Hnet & _).
        split; [exact Hvaj | exists vj; split; [exact Hmcj | split; [exact Hnet | discriminate]]].
      + congruence. }
  set (lim_is_zero := match l_opt with Some lim => LocationsSpec.ii_is_zero lim | None => false end).
  set (bm := if lim_is_zero then [] else search_by_base env le kind m st).
  set (zero := match l_opt with Some lim => ii_contains_zero lim | None => false end).
  cbv zeta. cbn [sbr_val].
  change (match sk_limit kind with Some lim => LocationsSpec.ii_is_zero lim | None => false end) with lim_is_zero.
  change (if lim_is_zero then [] else search_by_base env le kind m st) with bm.
  change (match sk_limit kind with Some lim => ii_contains_zero lim | None => false end) with zero.
  assert (Hwbm : Forall (fun kv => 0 <= fst kv /\ wf_str_res (snd kv)) bm).
  { unfold bm. destruct lim_is_zero; [constructor |].
    destruct Hwred as [Hs Hf]. apply Forall_forall. intros [b1 r1] Hin.
    pose proof (am_map_sorted _ _ (fun b0 off => search_base env le kind off b0 st) m Hs) as Hsm.
    apply (proj2 (am_find_In _ _ _ _ Hsm)) in Hin.
    unfold search_by_base in Hin. rewrite am_find_map in Hin by exact Hs.
    destruct (am_find b1 m) as [iv |] eqn:Ef; [| discriminate].
    inversion Hin; subst r1.
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Ef.
    rewrite Forall_forall in Hf. destruct (Hf _ Ef) as (Hb0 & Hwiv & _).
    split; [exact Hb0 | apply search_base_wf; assumption]. }
  assert (Hbm_len_wf : Forall (fun kv => wf_str_res (snd kv)) bm)
    by (eapply Forall_impl; [| exact Hwbm]; intros kv [_ H]; exact H).
  (* Handle CSO_NotFound 0 with limit = Some 0 first (does not require valid read at 8*ob!). *)
  assert (Hcase_lim0 : out = CSO_NotFound 0 -> limit_chars = Some 0 ->
    if length then gamma_addr (return_length kind zero bm) base_null 0
    else gamma_addr (return_pointer zero bm) base_null 0).
  { intros -> Hlc0. subst limit_chars.
    destruct l_opt as [lim_iv |]; [| contradiction].
    destruct Hlim_ok as [Hwlim Hglim].
    replace (0 * w) with 0 in Hglim by lia.
    assert (Hz : zero = true).
    { unfold zero. apply ii_contains_zero_spec; assumption. }
    destruct length.
    - unfold return_length. rewrite Hz.
      apply ab_inject_ival_iff. split; [reflexivity |].
      apply ii_backward_ge_sound; [apply ii_scale_div_pos_wf | | lia].
      replace 0 with (0 / w) by (rewrite Z.div_0_l by lia; reflexivity).
      apply ii_scale_div_pos_sound; [exact Hw |].
      assert (Hpos1 : gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm ii_zero) 0)
        by (apply fold_sr_length_mono, ii_zero_gamma; reflexivity).
      assert (Hpos1_wf : wf_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm ii_zero))
        by (apply fold_sr_length_wf; [exact ii_zero_wf | exact Hbm_len_wf]).
      simpl. destruct (ii_max lim_iv) as [mx |] eqn:Emx; [| exact Hpos1].
      apply ii_backward_le_sound; [exact Hpos1_wf | exact Hpos1 | exact (ii_max_sound _ _ _ Emx Hglim)].
    - unfold return_pointer. rewrite Hz. cbn [orb].
      apply ab_add_null_zero_null.
      apply LocationsSpec.ab_to_bytes_wf, fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hwbm]. }
  assert (Hlim_nz_of :
    (match out with CSO_NotFound 0 => limit_chars <> Some 0 | _ => True end) ->
    lim_is_zero = false).
  { intro Hn0. unfold lim_is_zero.
    destruct l_opt as [lim_iv |]; [| reflexivity].
    destruct limit_chars as [lim0 |]; [| contradiction].
    destruct (LocationsSpec.ii_is_zero lim_iv) eqn:Ez; [| reflexivity].
    pose proof (LocationsSpec.ii_is_zero_spec lim_iv (lim0 * w) Ez (proj2 Hlim_ok)) as Hlw0.
    assert (Hlimz : lim0 = 0) by nia. subst lim0.
    destruct out as [k | k]; destruct Hspec' as (_ & Hrest).
    - destruct Hrest as (Hk0 & Hkl & _). lia.
    - destruct Hrest as (Hk0 & _ & [Hle | (_ & Hkl & _)]).
      + inversion Hle; subst k. exfalso; apply Hn0; reflexivity.
      + lia. }
  assert (Hlim_ok_gamma :
    match limit_chars, sk_limit kind with
    | Some lim, Some lim_iv => gamma_ival_in lim_iv (lim * w)
    | None, None => True
    | _, _ => False
    end).
  { cbn [sk_limit]. destruct limit_chars, l_opt; [exact (proj2 Hlim_ok) | contradiction | contradiction | exact I]. }
  destruct out as [k | k] eqn:Eout;
    [| destruct (Z.eq_dec k 0) as [-> | Hk_nz];
       [destruct limit_chars as [lim |] eqn:Elc;
        [destruct (Z.eq_dec lim 0) as [-> | Hlim_nz];
         [destruct length; [intros _; exact (Hcase_lim0 eq_refl eq_refl) | exact (Hcase_lim0 eq_refl eq_refl)] |] |] |]];
    (* Now in every remaining case, read at 8*ob IS valid and lim_is_zero = false! *)
    assert (Hnlim0 : match out with CSO_NotFound 0 => limit_chars <> Some 0 | _ => True end)
      by (subst out; first [exact I | intro E; inversion E; congruence
          | destruct k; [exfalso; apply Hk_nz; reflexivity | exact I | exact I]]);
    assert (Hva0 : valid_access (env_validity env b) (8 * ob) w).
  { subst out. destruct Hspec' as (_ & Hk0 & Hkl & Hva & _).
    destruct (Z.eq_dec k 0) as [-> | Hnz]; [replace (8 * ob + 0 * w) with (8 * ob) in Hva by lia; exact Hva |].
    destruct Hspec as (_ & _ & _ & _ & _ & Hprev). destruct (Hprev 0 ltac:(lia)) as [Hv0 _].
    replace (8 * ob + 0 * w) with (8 * ob) in Hv0 by lia. exact Hv0. }
  2: { subst out. destruct Hspec' as (_ & _ & _ & [Hle | (_ & _ & Hva & _)]);
       [inversion Hle; congruence | replace (8 * ob + 0 * w) with (8 * ob) in Hva by lia; exact Hva]. }
  3: { subst out. destruct Hspec' as (_ & _ & _ & [Hle | (_ & _ & Hva & _)]);
       [discriminate | replace (8 * ob + 0 * w) with (8 * ob) in Hva by lia; exact Hva]. }
  4: { subst out. destruct Hspec' as (_ & Hk0 & Hprev & _).
       destruct (Hprev 0 ltac:(lia)) as [Hv0 _].
       replace (8 * ob + 0 * w) with (8 * ob) in Hv0 by lia. exact Hv0. }
  all:
    rewrite Eout in Hnlim0; try rewrite Elc in Hnlim0;
    pose proof (Hlim_nz_of Hnlim0) as Hlim_nz_flag;
    assert (Hg_red : gamma_addr (ABMap m) b (8 * ob)) by (
      pose proof (reduce_by_validity_sound env w str b ob Hw Hstr Hgs Hva0) as Hr;
      rewrite Ered in Hr; exact Hr);
    destruct (LocationsSpec.gamma_abmap_in m b (8 * ob) Hwred Hg_red) as (iv & Efind & Hin_m & Hgiv & Hb0 & Hwiv & _);
    assert (Hin_bm : In (b, search_base env le kind iv b st) bm) by (
      unfold bm; rewrite Hlim_nz_flag; unfold search_by_base;
      apply (am_find_In _ b _ _ (am_map_sorted _ _ _ m (proj1 Hwred)));
      rewrite am_find_map by exact (proj1 Hwred); rewrite Efind; reflexivity);
    (match type of Hspec' with
     | concrete_scan_spec _ _ _ _ _ _ _ _ ?lc ?o =>
         pose proof (search_base_sound env le st cs kind iv b (8 * ob) target lc o
           He Hst Hwk Hwiv Hg Hb0 Hl ltac:(lia) Hgiv Hgs_iv Hlim_ok_gamma Hspec' Hnlim0) as Hsb
     end).
  - (* CSO_Found k *)
    subst out. cbn [sr_covers_scan] in Hsb. destruct Hsb as [Hso Hsl].
    destruct length.
    + unfold return_length. apply ab_inject_ival_iff. split; [reflexivity |].
      destruct Hspec' as (_ & Hk0 & Hkl & _).
      apply ii_backward_ge_sound; [apply ii_scale_div_pos_wf | | exact Hk0].
      replace k with ((k * w) / w) by (rewrite Z.div_mul by lia; reflexivity).
      apply ii_scale_div_pos_sound; [exact Hw |].
      set (pos0 := if zero then ii_zero else IBot).
      assert (Hpos0_wf : wf_ival_in pos0) by (unfold pos0; destruct zero; [exact ii_zero_wf | exact I]).
      assert (Hpos1 : gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm pos0) (k * w))
        by (eapply fold_sr_length_in; eassumption).
      assert (Hpos1_wf : wf_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm pos0))
        by (apply fold_sr_length_wf; assumption).
      change (sk_limit kind) with l_opt. destruct l_opt as [lim_iv |]; [| exact Hpos1].
      destruct limit_chars as [lim0 |]; [| contradiction].
      destruct (ii_max lim_iv) as [mx |] eqn:Emx; [| exact Hpos1].
      pose proof (ii_max_sound _ _ _ Emx (proj2 Hlim_ok)) as Hlmx.
      apply ii_backward_le_sound; [exact Hpos1_wf | exact Hpos1 | nia].
    + unfold return_pointer.
      set (lb := fold_left (fun a kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) a) bm LocationsSpec.ab_bottom).
      assert (Hwlb : wf_addr lb) by (apply fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hwbm]).
      assert (Hglb : gamma_addr lb b (8 * ob + k * w))
        by (eapply fold_ab_add_in; [exact LocationsSpec.ab_bottom_wf | exact Hwbm | exact Hin_bm | exact Hso]).
      assert (Hgb : gamma_addr (LocationsSpec.ab_to_bytes lb) b ((8 * ob + k * w) / 8))
        by (apply LocationsSpec.ab_to_bytes_sound; assumption).
      destruct (zero || existsb (fun kv => sr_null (snd kv)) bm);
        [apply ab_add_null_zero_keep; [apply LocationsSpec.ab_to_bytes_wf; exact Hwlb | exact Hgb] | exact Hgb].
  - (* CSO_NotFound 0, limit = Some lim (lim <> 0) *)
    subst out. cbn [sr_covers_scan] in Hsb. destruct Hsb as [Hsn _].
    destruct length; [intro E; inversion E; congruence |].
    unfold return_pointer.
    assert (Hex : existsb (fun kv => sr_null (snd kv)) bm = true)
      by (apply existsb_exists; eexists; split; [exact Hin_bm | exact Hsn]).
    rewrite Hex, orb_true_r. apply ab_add_null_zero_null.
    apply LocationsSpec.ab_to_bytes_wf, fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hwbm].
  - (* CSO_NotFound 0, limit = None *)
    subst out. cbn [sr_covers_scan] in Hsb. destruct Hsb as [Hsn _].
    destruct length; [intro E; discriminate |].
    unfold return_pointer.
    assert (Hex : existsb (fun kv => sr_null (snd kv)) bm = true)
      by (apply existsb_exists; eexists; split; [exact Hin_bm | exact Hsn]).
    rewrite Hex, orb_true_r. apply ab_add_null_zero_null.
    apply LocationsSpec.ab_to_bytes_wf, fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hwbm].
  - (* CSO_NotFound k (k > 0) *)
    subst out. cbn [sr_covers_scan] in Hsb. destruct Hsb as [Hsn Hsl].
    destruct length.
    + intro Elc_k.
      destruct Hspec' as (_ & Hk0 & _).
      specialize (Hsl Elc_k ltac:(lia)).
      unfold return_length. apply ab_inject_ival_iff. split; [reflexivity |].
      apply ii_backward_ge_sound; [apply ii_scale_div_pos_wf | | lia].
      replace k with ((k * w) / w) by (rewrite Z.div_mul by lia; reflexivity).
      apply ii_scale_div_pos_sound; [exact Hw |].
      set (pos0 := if zero then ii_zero else IBot).
      assert (Hpos0_wf : wf_ival_in pos0) by (unfold pos0; destruct zero; [exact ii_zero_wf | exact I]).
      assert (Hpos1 : gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm pos0) (k * w))
        by (eapply fold_sr_length_in; eassumption).
      assert (Hpos1_wf : wf_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (sr_length (snd kv))) bm pos0))
        by (apply fold_sr_length_wf; assumption).
      change (sk_limit kind) with l_opt. destruct l_opt as [lim_iv |]; [| exact Hpos1].
      rewrite Elc_k in Hlim_ok.
      destruct (ii_max lim_iv) as [mx |] eqn:Emx; [| exact Hpos1].
      pose proof (ii_max_sound _ _ _ Emx (proj2 Hlim_ok)) as Hlmx.
      apply ii_backward_le_sound; [exact Hpos1_wf | exact Hpos1 | exact Hlmx].
    + unfold return_pointer.
      assert (Hex : existsb (fun kv => sr_null (snd kv)) bm = true)
        by (apply existsb_exists; eexists; split; [exact Hin_bm | exact Hsn]).
      rewrite Hex, orb_true_r. apply ab_add_null_zero_null.
      apply LocationsSpec.ab_to_bytes_wf, fold_ab_add_wf; [exact LocationsSpec.ab_bottom_wf | exact Hwbm].
Qed.

(** ========================================================================= *)
(** Section 6: All 8 (+2) string builtins, WF, and soundness theorems         *)
(** ========================================================================= *)

Definition builtin_strlen (env : model_env) (le char_signed : bool)
  (st : model) (str : addr_bytes) : str_builtin_res :=
  do_search env le ii_zero false 8 char_signed true st str None None.

Definition builtin_strnlen (env : model_env) (le char_signed : bool)
  (st : model) (str lim : addr_bytes) : str_builtin_res :=
  do_search env le ii_zero false 8 char_signed true st str None (Some lim).

Definition builtin_memchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr lim : addr_bytes) : str_builtin_res :=
  do_search env le IBot false 8 char_signed false st str (Some chr) (Some lim).

Definition builtin_memchr_off (env : model_env) (le char_signed : bool)
  (st : model) (str chr lim : addr_bytes) : str_builtin_res :=
  do_search env le IBot false 8 char_signed true st str (Some chr) (Some lim).

Definition builtin_rawmemchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr : addr_bytes) : str_builtin_res :=
  do_search env le IBot false 8 char_signed false st str (Some chr) None.

Definition builtin_strchr (env : model_env) (le char_signed : bool)
  (st : model) (str chr : addr_bytes) : str_builtin_res :=
  do_search env le IBot true 8 char_signed false st str (Some chr) None.

Definition builtin_wcslen (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str : addr_bytes)
  : str_builtin_res :=
  do_search env le ii_zero false wchar_bits wchar_signed true st str None None.

Definition builtin_wcschr (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr : addr_bytes)
  : str_builtin_res :=
  do_search env le IBot true wchar_bits wchar_signed false st str (Some chr) None.

Definition builtin_wmemchr (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr lim : addr_bytes)
  : str_builtin_res :=
  do_search env le IBot false wchar_bits wchar_signed false st str (Some chr) (Some lim).

Definition builtin_wmemchr_off (env : model_env) (le : bool)
  (wchar_bits : Z) (wchar_signed : bool) (st : model) (str chr lim : addr_bytes)
  : str_builtin_res :=
  do_search env le IBot false wchar_bits wchar_signed true st str (Some chr) (Some lim).

(** Well-formedness theorems for all 10 builtins. *)
Theorem builtin_strlen_wf : forall env le cs st str,
  wf_model env st -> wf_addr str -> wf_addr (sbr_val (builtin_strlen env le cs st str)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact ii_zero_wf | exact I | exact I]. Qed.

Theorem builtin_strnlen_wf : forall env le cs st str lim,
  wf_model env st -> wf_addr str -> wf_addr lim -> wf_addr (sbr_val (builtin_strnlen env le cs st str lim)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact ii_zero_wf | exact I | assumption]. Qed.

Theorem builtin_memchr_wf : forall env le cs st str chr lim,
  wf_model env st -> wf_addr str -> wf_addr chr -> wf_addr lim ->
  wf_addr (sbr_val (builtin_memchr env le cs st str chr lim)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | assumption]. Qed.

Theorem builtin_memchr_off_wf : forall env le cs st str chr lim,
  wf_model env st -> wf_addr str -> wf_addr chr -> wf_addr lim ->
  wf_addr (sbr_val (builtin_memchr_off env le cs st str chr lim)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | assumption]. Qed.

Theorem builtin_rawmemchr_wf : forall env le cs st str chr,
  wf_model env st -> wf_addr str -> wf_addr chr ->
  wf_addr (sbr_val (builtin_rawmemchr env le cs st str chr)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | exact I]. Qed.

Theorem builtin_strchr_wf : forall env le cs st str chr,
  wf_model env st -> wf_addr str -> wf_addr chr ->
  wf_addr (sbr_val (builtin_strchr env le cs st str chr)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | exact I]. Qed.

Theorem builtin_wcslen_wf : forall env le wb ws st str,
  wf_model env st -> wf_addr str -> wf_addr (sbr_val (builtin_wcslen env le wb ws st str)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact ii_zero_wf | exact I | exact I]. Qed.

Theorem builtin_wcschr_wf : forall env le wb ws st str chr,
  wf_model env st -> wf_addr str -> wf_addr chr ->
  wf_addr (sbr_val (builtin_wcschr env le wb ws st str chr)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | exact I]. Qed.

Theorem builtin_wmemchr_wf : forall env le wb ws st str chr lim,
  wf_model env st -> wf_addr str -> wf_addr chr -> wf_addr lim ->
  wf_addr (sbr_val (builtin_wmemchr env le wb ws st str chr lim)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | assumption]. Qed.

Theorem builtin_wmemchr_off_wf : forall env le wb ws st str chr lim,
  wf_model env st -> wf_addr str -> wf_addr chr -> wf_addr lim ->
  wf_addr (sbr_val (builtin_wmemchr_off env le wb ws st str chr lim)).
Proof. intros. apply do_search_wf; [assumption | assumption | exact I | assumption | assumption]. Qed.

(** End-to-end soundness theorems for all 10 builtins. *)
Theorem builtin_strlen_sound : forall env le char_signed st cs str b ob k,
  wf_env env -> wf_model env st -> wf_addr str ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed false 0 None (CSO_Found k) ->
  gamma_addr (sbr_val (builtin_strlen env le char_signed st str)) base_null k.
Proof.
  intros env le char_signed st cs str b ob k He Hst Hstr Hg Hgs Hob Hl Hspec.
  exact (do_search_sound env le ii_zero false 8 char_signed true st cs str None None
           b ob 0 None (CSO_Found k) He Hst Hstr ii_zero_wf ltac:(lia)
           (ltac:(rewrite c_wrap_int_0 by lia; apply ii_zero_gamma; reflexivity))
           I Hg Hgs Hob Hl Hspec).
Qed.

Theorem builtin_strnlen_sound : forall env le char_signed st cs str lim_v b ob lim out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr lim_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr lim_v base_null lim -> 0 <= lim ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed false 0 (Some lim) out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_strnlen env le char_signed st str lim_v)) base_null k
  | CSO_NotFound k => lim = k -> gamma_addr (sbr_val (builtin_strnlen env le char_signed st str lim_v)) base_null k
  end.
Proof.
  intros env le char_signed st cs str lim_v b ob lim out He Hst Hstr Hlim Hg Hgs Hob Hl Hglim Hlim0 Hspec.
  pose proof (do_search_sound env le ii_zero false 8 char_signed true st cs str None (Some lim_v)
                b ob 0 (Some lim) out He Hst Hstr ii_zero_wf ltac:(lia)
                (ltac:(rewrite c_wrap_int_0 by lia; apply ii_zero_gamma; reflexivity))
                (conj Hlim (conj Hglim Hlim0)) Hg Hgs Hob Hl Hspec) as H.
  destruct out as [k | k]; [exact H | intro E; apply H; f_equal; exact E].
Qed.

Theorem builtin_memchr_sound : forall env le char_signed st cs str chr_v lim_v b ob c lim out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr lim_v base_null lim -> 0 <= lim ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed false c (Some lim) out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_memchr env le char_signed st str chr_v lim_v)) b (ob + k)
  | CSO_NotFound _ => gamma_addr (sbr_val (builtin_memchr env le char_signed st str chr_v lim_v)) base_null 0
  end.
Proof.
  intros env le char_signed st cs str chr_v lim_v b ob c lim out
    He Hst Hstr Hchr Hlim Hg Hgs Hob Hl Hgc Hglim Hlim0 Hspec.
  pose proof (do_search_sound env le IBot false 8 char_signed false st cs str (Some chr_v) (Some lim_v)
                b ob c (Some lim) out He Hst Hstr I ltac:(lia)
                (conj Hchr Hgc) (conj Hlim (conj Hglim Hlim0)) Hg Hgs Hob Hl Hspec) as H.
  destruct out as [k | k]; [| exact H].
  replace (ob + k) with ((8 * ob + k * 8) / 8)
    by (replace (8 * ob + k * 8) with ((ob + k) * 8) by lia; rewrite Z.div_mul by lia; reflexivity).
  exact H.
Qed.

Theorem builtin_memchr_off_sound : forall env le char_signed st cs str chr_v lim_v b ob c lim out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr lim_v base_null lim -> 0 <= lim ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed false c (Some lim) out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_memchr_off env le char_signed st str chr_v lim_v)) base_null k
  | CSO_NotFound k => lim = k -> gamma_addr (sbr_val (builtin_memchr_off env le char_signed st str chr_v lim_v)) base_null k
  end.
Proof.
  intros env le char_signed st cs str chr_v lim_v b ob c lim out
    He Hst Hstr Hchr Hlim Hg Hgs Hob Hl Hgc Hglim Hlim0 Hspec.
  pose proof (do_search_sound env le IBot false 8 char_signed true st cs str (Some chr_v) (Some lim_v)
                b ob c (Some lim) out He Hst Hstr I ltac:(lia)
                (conj Hchr Hgc) (conj Hlim (conj Hglim Hlim0)) Hg Hgs Hob Hl Hspec) as H.
  destruct out as [k | k]; [exact H | intro E; apply H; f_equal; exact E].
Qed.

Theorem builtin_rawmemchr_sound : forall env le char_signed st cs str chr_v b ob c k,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed false c None (CSO_Found k) ->
  gamma_addr (sbr_val (builtin_rawmemchr env le char_signed st str chr_v)) b (ob + k).
Proof.
  intros env le char_signed st cs str chr_v b ob c k He Hst Hstr Hchr Hg Hgs Hob Hl Hgc Hspec.
  pose proof (do_search_sound env le IBot false 8 char_signed false st cs str (Some chr_v) None
                b ob c None (CSO_Found k) He Hst Hstr I ltac:(lia)
                (conj Hchr Hgc) I Hg Hgs Hob Hl Hspec) as H.
  replace (ob + k) with ((8 * ob + k * 8) / 8)
    by (replace (8 * ob + k * 8) with ((ob + k) * 8) by lia; rewrite Z.div_mul by lia; reflexivity).
  exact H.
Qed.

Theorem builtin_strchr_sound : forall env le char_signed st cs str chr_v b ob c out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed true c None out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_strchr env le char_signed st str chr_v)) b (ob + k)
  | CSO_NotFound _ => gamma_addr (sbr_val (builtin_strchr env le char_signed st str chr_v)) base_null 0
  end.
Proof.
  intros env le char_signed st cs str chr_v b ob c out He Hst Hstr Hchr Hg Hgs Hob Hl Hgc Hspec.
  pose proof (do_search_sound env le IBot true 8 char_signed false st cs str (Some chr_v) None
                b ob c None out He Hst Hstr I ltac:(lia)
                (conj Hchr Hgc) I Hg Hgs Hob Hl Hspec) as H.
  destruct out as [k | k]; [| exact H].
  replace (ob + k) with ((8 * ob + k * 8) / 8)
    by (replace (8 * ob + k * 8) with ((ob + k) * 8) by lia; rewrite Z.div_mul by lia; reflexivity).
  exact H.
Qed.

Theorem builtin_wcslen_sound : forall env le wchar_bits wchar_signed st cs str b ob k,
  wf_env env -> wf_model env st -> wf_addr str ->
  0 < wchar_bits ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) wchar_bits wchar_signed false 0 None (CSO_Found k) ->
  gamma_addr (sbr_val (builtin_wcslen env le wchar_bits wchar_signed st str)) base_null k.
Proof.
  intros env le wb ws st cs str b ob k He Hst Hstr Hw Hg Hgs Hob Hl Hspec.
  exact (do_search_sound env le ii_zero false wb ws true st cs str None None
           b ob 0 None (CSO_Found k) He Hst Hstr ii_zero_wf Hw
           (ltac:(rewrite c_wrap_int_0 by lia; apply ii_zero_gamma; reflexivity))
           I Hg Hgs Hob Hl Hspec).
Qed.

Theorem builtin_wcschr_sound : forall env le wchar_bits wchar_signed st cs str chr_v b ob c out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
  0 < wchar_bits ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) wchar_bits wchar_signed true c None out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_wcschr env le wchar_bits wchar_signed st str chr_v)) b ((8 * ob + k * wchar_bits) / 8)
  | CSO_NotFound _ => gamma_addr (sbr_val (builtin_wcschr env le wchar_bits wchar_signed st str chr_v)) base_null 0
  end.
Proof.
  intros env le wb ws st cs str chr_v b ob c out He Hst Hstr Hchr Hw Hg Hgs Hob Hl Hgc Hspec.
  exact (do_search_sound env le IBot true wb ws false st cs str (Some chr_v) None
           b ob c None out He Hst Hstr I Hw (conj Hchr Hgc) I Hg Hgs Hob Hl Hspec).
Qed.

Theorem builtin_wmemchr_sound : forall env le wchar_bits wchar_signed st cs str chr_v lim_v b ob c lim out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
  0 < wchar_bits ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr lim_v base_null lim -> 0 <= lim ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) wchar_bits wchar_signed false c (Some lim) out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_wmemchr env le wchar_bits wchar_signed st str chr_v lim_v)) b ((8 * ob + k * wchar_bits) / 8)
  | CSO_NotFound _ => gamma_addr (sbr_val (builtin_wmemchr env le wchar_bits wchar_signed st str chr_v lim_v)) base_null 0
  end.
Proof.
  intros env le wb ws st cs str chr_v lim_v b ob c lim out He Hst Hstr Hchr Hlim Hw Hg Hgs Hob Hl Hgc Hglim Hlim0 Hspec.
  exact (do_search_sound env le IBot false wb ws false st cs str (Some chr_v) (Some lim_v)
           b ob c (Some lim) out He Hst Hstr I Hw (conj Hchr Hgc) (conj Hlim (conj Hglim Hlim0))
           Hg Hgs Hob Hl Hspec).
Qed.

Theorem builtin_wmemchr_off_sound : forall env le wchar_bits wchar_signed st cs str chr_v lim_v b ob c lim out,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
  0 < wchar_bits ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr lim_v base_null lim -> 0 <= lim ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) wchar_bits wchar_signed false c (Some lim) out ->
  match out with
  | CSO_Found k => gamma_addr (sbr_val (builtin_wmemchr_off env le wchar_bits wchar_signed st str chr_v lim_v)) base_null k
  | CSO_NotFound k => lim = k -> gamma_addr (sbr_val (builtin_wmemchr_off env le wchar_bits wchar_signed st str chr_v lim_v)) base_null k
  end.
Proof.
  intros env le wb ws st cs str chr_v lim_v b ob c lim out He Hst Hstr Hchr Hlim Hw Hg Hgs Hob Hl Hgc Hglim Hlim0 Hspec.
  pose proof (do_search_sound env le IBot false wb ws true st cs str (Some chr_v) (Some lim_v)
                b ob c (Some lim) out He Hst Hstr I Hw (conj Hchr Hgc) (conj Hlim (conj Hglim Hlim0))
                Hg Hgs Hob Hl Hspec) as H.
  destruct out as [k | k]; [exact H | intro E; apply H; f_equal; exact E].
Qed.

(** Highlight corollaries: [strchr(s, 0)], [limit = 0], and char truncation equivalence. *)
Theorem builtin_strchr_nul_sound : forall env le char_signed st cs str b ob k,
  wf_env env -> wf_model env st -> wf_addr str ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  concrete_scan_spec le (cs_mem cs b) (env_validity env b) (8 * ob) 8 char_signed true 0 None (CSO_Found k) ->
  gamma_addr (sbr_val (builtin_strchr env le char_signed st str ab_singleton_zero)) b (ob + k).
Proof.
  intros env le char_signed st cs str b ob k He Hst Hstr Hg Hgs Hob Hl Hspec.
  apply (builtin_strchr_sound env le char_signed st cs str ab_singleton_zero b ob 0 (CSO_Found k));
    try assumption;
    [apply ab_inject_ival_wf; exact ii_zero_wf
    | apply ab_inject_ival_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]].
Qed.

Theorem builtin_strnlen_limit_zero_sound : forall env le char_signed st cs str b ob,
  wf_env env -> wf_model env st -> wf_addr str ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr (sbr_val (builtin_strnlen env le char_signed st str ab_singleton_zero)) base_null 0.
Proof.
  intros env le char_signed st cs str b ob He Hst Hstr Hg Hgs Hob Hl.
  apply (builtin_strnlen_sound env le char_signed st cs str ab_singleton_zero b ob 0 (CSO_NotFound 0));
    try assumption; try lia;
    [apply ab_inject_ival_wf; exact ii_zero_wf
    | apply ab_inject_ival_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]
    | split; [lia | split; [lia | split; [intros j0 Hj0; lia | left; reflexivity]]]].
Qed.

Theorem builtin_memchr_limit_zero_sound : forall env le char_signed st cs str chr_v b ob c,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr (sbr_val (builtin_memchr env le char_signed st str chr_v ab_singleton_zero)) base_null 0.
Proof.
  intros env le char_signed st cs str chr_v b ob c He Hst Hstr Hchr Hg Hgs Hob Hl Hgc.
  apply (builtin_memchr_sound env le char_signed st cs str chr_v ab_singleton_zero b ob c 0 (CSO_NotFound 0));
    try assumption; try lia;
    [apply ab_inject_ival_wf; exact ii_zero_wf
    | apply ab_inject_ival_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]
    | split; [lia | split; [lia | split; [intros j0 Hj0; lia | left; reflexivity]]]].
Qed.

Theorem builtin_wmemchr_limit_zero_sound : forall env le wb ws st cs str chr_v b ob c,
  wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
  0 < wb ->
  gamma_model env le st cs ->
  gamma_addr str b ob -> 0 <= ob -> cs_live cs b = true ->
  gamma_addr chr_v base_null c ->
  gamma_addr (sbr_val (builtin_wmemchr env le wb ws st str chr_v ab_singleton_zero)) base_null 0.
Proof.
  intros env le wb ws st cs str chr_v b ob c He Hst Hstr Hchr Hw Hg Hgs Hob Hl Hgc.
  apply (builtin_wmemchr_sound env le wb ws st cs str chr_v ab_singleton_zero b ob c 0 (CSO_NotFound 0));
    try assumption; try lia;
    [apply ab_inject_ival_wf; exact ii_zero_wf
    | apply ab_inject_ival_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]
    | split; [exact Hw | split; [lia | split; [intros j0 Hj0; lia | left; reflexivity]]]].
Qed.

Theorem builtin_char_trunc_equiv : forall x y,
  (c_wrap_int 8 true x = c_wrap_int 8 true y <->
   c_wrap_int 8 false x = c_wrap_int 8 false y) /\
  c_wrap_int 8 false (x + 256) = c_wrap_int 8 false x /\
  c_wrap_int 8 false (x - 256) = c_wrap_int 8 false x.
Proof.
  intros x y. split; [apply c_wrap_int_mod_equiv; lia |].
  unfold c_wrap_int. change (8 <=? 0) with false. change (2 ^ 8) with 256.
  split.
  - replace (x + 256) with (x + 1 * 256) by lia. apply Z.mod_add; lia.
  - replace (x - 256) with (x + (-1) * 256) by lia. apply Z.mod_add; lia.
Qed.
