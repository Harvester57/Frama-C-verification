(** * EvaGapPointerMem: Pointer/Garbled-Mix Memory, Absolute Addresses,
      Base Empty-Struct Validity, Int_set, and BitwiseOperator (Area 1a).

    Closes the scalar-only boundary of [Model_core]/[Offsetmap_core] by
    formalizing full [Cvalue.V]-carrying memory cells (base pointers, garbled
    mixes with origins, uninitialized and escaping flags), address-space
    conversion ([Bits.convert_absolute_addresses] / [remove_absolute_addresses]),
    pointer alignment, [Base.final_empty_struct] validity handling, bounded
    [Int_set] periodic/interval conversions, and bit-by-bit [BitwiseOperator]
    soundness from Frama-C 35.0~~dev.

    All types are non-dependent and pure ASCII for clean OCaml extraction
    with zero [Obj.magic] and zero [assert false]. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalLattice.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Full Cvalue.V-carrying Memory Cells and Pointer-Aware Memory   *)
(** ========================================================================= *)

Inductive pmem_conc_val : Type :=
| PVUninit
| PVEscaping
| PVInit (v : CvalTypes.cval_conc).

Record pmem_cell : Type := mk_pmem_cell {
  pc_v : CvalTypes.cval;
  pc_init : bool;
  pc_esc : bool
}.

Definition wf_pmem_cell (sc : Z) (c : pmem_cell) : Prop :=
  CvalTypes.wf_cval sc (pc_v c).

Definition gamma_pmem_cell (c : pmem_cell) (v : pmem_conc_val) : Prop :=
  match v with
  | PVUninit => pc_init c = false
  | PVEscaping => pc_esc c = true
  | PVInit cv => CvalTypes.gamma_cval (pc_v c) cv
  end.

Definition pmem_cell_bot : pmem_cell :=
  mk_pmem_cell (CvalTypes.CVMap []) true false.

Definition pmem_cell_top (org : CvalTypes.origin) : pmem_cell :=
  mk_pmem_cell (CvalTypes.CVTop CvalTypes.BSTop org) false true.

Definition pmem_cell_of_cval (cv : CvalTypes.cval) : pmem_cell :=
  mk_pmem_cell cv true false.

Definition pmem_cell_join (sc : Z) (c1 c2 : pmem_cell) : pmem_cell :=
  mk_pmem_cell
    (CvalLattice.cv_join sc (pc_v c1) (pc_v c2))
    (andb (pc_init c1) (pc_init c2))
    (orb (pc_esc c1) (pc_esc c2)).

Definition pmem_cell_narrow (c1 c2 : pmem_cell) : pmem_cell :=
  mk_pmem_cell
    (CvalLattice.cv_narrow (pc_v c1) (pc_v c2))
    (orb (pc_init c1) (pc_init c2))
    (andb (pc_esc c1) (pc_esc c2)).

Definition pmem_cell_is_included (c1 c2 : pmem_cell) : bool :=
  CvalLattice.cv_is_included (pc_v c1) (pc_v c2) &&
  (negb (pc_init c2) || pc_init c1) &&
  (negb (pc_esc c1) || pc_esc c2).

Theorem pmem_cell_bot_wf : forall sc,
  0 <= sc -> wf_pmem_cell sc pmem_cell_bot.
Proof.
  intros sc _. unfold wf_pmem_cell, pmem_cell_bot. simpl.
  split; [exact I | constructor].
Qed.

Theorem pmem_cell_bot_sound : forall v,
  ~ gamma_pmem_cell pmem_cell_bot v.
Proof.
  intros [| | cv]; simpl; try discriminate.
  destruct cv; simpl; tauto.
Qed.

Theorem pmem_cell_top_wf : forall sc org,
  wf_pmem_cell sc (pmem_cell_top org).
Proof.
  intros sc org. unfold wf_pmem_cell, pmem_cell_top. simpl. exact I.
Qed.

Theorem pmem_cell_top_sound : forall org v,
  (forall b ofs, v = PVInit (CvalTypes.CCPtr b ofs) -> 0 < b) ->
  (forall bs, v = PVInit (CvalTypes.CCGarbled bs) -> CvalTypes.wf_base_set bs) ->
  gamma_pmem_cell (pmem_cell_top org) v.
Proof.
  intros org [| | cv] Hptr Hgb; simpl; try reflexivity.
  destruct cv; simpl; auto.
  - split; [apply (Hptr b ofs eq_refl) | apply (Hptr b ofs eq_refl)].
  - specialize (Hgb bs eq_refl).
    intros b Hb. destruct bs as [| l]; simpl in *; [exact Hb |].
    destruct Hgb as [_ Hpos].
    rewrite Forall_forall in Hpos. apply Hpos. exact Hb.
Qed.

Theorem pmem_cell_join_wf : forall sc c1 c2,
  1 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  wf_pmem_cell sc (pmem_cell_join sc c1 c2).
Proof.
  intros sc c1 c2 Hsc H1 H2. unfold wf_pmem_cell, pmem_cell_join in *. simpl.
  apply CvalLattice.cv_join_wf; assumption.
Qed.

Theorem pmem_cell_join_sound : forall sc c1 c2 v,
  1 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  (gamma_pmem_cell c1 v \/ gamma_pmem_cell c2 v) ->
  gamma_pmem_cell (pmem_cell_join sc c1 c2) v.
Proof.
  intros sc c1 c2 [| | cv] Hsc H1 H2 [Hg | Hg]; unfold pmem_cell_join; simpl in *.
  - rewrite Hg. reflexivity.
  - rewrite Hg, andb_false_r. reflexivity.
  - rewrite Hg. reflexivity.
  - rewrite Hg, orb_true_r. reflexivity.
  - apply (CvalLattice.cv_join_sound sc (pc_v c1) (pc_v c2)); auto.
  - apply (CvalLattice.cv_join_sound sc (pc_v c1) (pc_v c2)); auto.
Qed.

Theorem pmem_cell_narrow_wf : forall sc c1 c2,
  0 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  wf_pmem_cell sc (pmem_cell_narrow c1 c2).
Proof.
  intros sc c1 c2 Hsc H1 H2. unfold wf_pmem_cell, pmem_cell_narrow in *. simpl.
  apply CvalLattice.cv_narrow_wf; assumption.
Qed.

Theorem pmem_cell_narrow_sound : forall sc c1 c2 v,
  0 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  gamma_pmem_cell c1 v -> gamma_pmem_cell c2 v ->
  gamma_pmem_cell (pmem_cell_narrow c1 c2) v.
Proof.
  intros sc c1 c2 [| | cv] Hsc H1 H2 Hg1 Hg2; unfold pmem_cell_narrow; simpl in *.
  - rewrite Hg1, Hg2. reflexivity.
  - rewrite Hg1, Hg2. reflexivity.
  - apply (CvalLattice.cv_narrow_sound sc (pc_v c1) (pc_v c2)); auto.
Qed.

Theorem pmem_cell_is_included_sound : forall sc c1 c2 v,
  0 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  pmem_cell_is_included c1 c2 = true ->
  gamma_pmem_cell c1 v -> gamma_pmem_cell c2 v.
Proof.
  intros sc c1 c2 [| | cv] Hsc H1 H2 Hinc Hg;
    unfold pmem_cell_is_included in Hinc;
    repeat rewrite andb_true_iff in Hinc;
    destruct Hinc as [[Hcv Hinit] Hesc]; simpl in *.
  - rewrite Hg in Hinit. destruct (pc_init c2); simpl in *; [discriminate | reflexivity].
  - rewrite Hg in Hesc. destruct (pc_esc c2); simpl in *; [reflexivity | discriminate].
  - apply (CvalLattice.cv_is_included_sound sc (pc_v c1) (pc_v c2) H1 H2 Hcv cv Hg).
Qed.

(** Full Cvalue.V-carrying memory: maps (base_id, offset) intervals to pmem_cell. *)
Record pmem_binding : Type := mk_pmem_binding {
  pb_lo : Z;
  pb_hi : Z;
  pb_cell : pmem_cell
}.

Definition pmem_base_map : Type := list pmem_binding.

Inductive pmem_state : Type :=
| PMBot
| PMTop
| PMMap (m : list (CvalTypes.base_id * pmem_base_map)).

Definition conc_pmem : Type := CvalTypes.base_id -> Z -> pmem_conc_val.

Definition pmem_binding_covers (ofs : Z) (b : pmem_binding) : bool :=
  (pb_lo b <=? ofs) && (ofs <=? pb_hi b).

Fixpoint pmem_base_read_cell (sc : Z) (ofs : Z) (bm : pmem_base_map) : pmem_cell :=
  match bm with
  | [] => pmem_cell_bot
  | bd :: rest =>
      let rest_c := pmem_base_read_cell sc ofs rest in
      if pmem_binding_covers ofs bd
      then pmem_cell_join sc (pb_cell bd) rest_c
      else rest_c
  end.

Definition pmem_read (sc : Z) (b : CvalTypes.base_id) (ofs : Z) (st : pmem_state)
  : pmem_cell :=
  match st with
  | PMBot => pmem_cell_bot
  | PMTop => pmem_cell_top 0
  | PMMap m =>
      match am_find b m with
      | None => pmem_cell_bot
      | Some bm => pmem_base_read_cell sc ofs bm
      end
  end.

Definition pmem_base_write (lo hi : Z) (c : pmem_cell) (bm : pmem_base_map)
  : pmem_base_map :=
  mk_pmem_binding lo hi c ::
    filter (fun bd => (pb_hi bd <? lo) || (hi <? pb_lo bd)) bm.

Definition pmem_write (b : CvalTypes.base_id) (lo hi : Z) (c : pmem_cell)
  (st : pmem_state) : pmem_state :=
  match st with
  | PMBot => PMBot
  | PMTop => PMTop
  | PMMap m =>
      let cur := match am_find b m with Some bm => bm | None => [] end in
      PMMap (am_add b (pmem_base_write lo hi c cur) m)
  end.

Definition pmem_join_base (sc : Z) (bm1 bm2 : pmem_base_map) : pmem_base_map :=
  bm1 ++ bm2.

Fixpoint pmem_join_maps (sc : Z)
  (m1 : list (CvalTypes.base_id * pmem_base_map))
  (m2 : list (CvalTypes.base_id * pmem_base_map))
  : list (CvalTypes.base_id * pmem_base_map) :=
  match m1 with
  | [] => m2
  | (b, bm1) :: rest =>
      let m' := pmem_join_maps sc rest m2 in
      match am_find b m' with
      | None => am_add b bm1 m'
      | Some bm2 => am_add b (pmem_join_base sc bm1 bm2) m'
      end
  end.

Definition pmem_join (sc : Z) (s1 s2 : pmem_state) : pmem_state :=
  match s1, s2 with
  | PMBot, s | s, PMBot => s
  | PMTop, _ | _, PMTop => PMTop
  | PMMap m1, PMMap m2 => PMMap (pmem_join_maps sc m1 m2)
  end.

Definition wf_pmem_base (sc : Z) (bm : pmem_base_map) : Prop :=
  Forall (fun bd => pb_lo bd <= pb_hi bd /\ wf_pmem_cell sc (pb_cell bd)) bm.

Definition wf_pmem (sc : Z) (st : pmem_state) : Prop :=
  match st with
  | PMBot | PMTop => Logic.True
  | PMMap m =>
      sorted_keys m /\
      Forall (fun kv => 0 <= fst kv /\ wf_pmem_base sc (snd kv)) m
  end.

Definition gamma_pmem (sc : Z) (st : pmem_state) (cm : conc_pmem) : Prop :=
  match st with
  | PMBot => Logic.False
  | PMTop => Logic.True
  | PMMap m =>
      forall b ofs,
        match am_find b m with
        | None => Logic.True
        | Some bm =>
            exists bd, In bd bm /\ pmem_binding_covers ofs bd = true ->
            gamma_pmem_cell (pmem_base_read_cell sc ofs bm) (cm b ofs)
        end
  end.

(** Cleaner direct concretization for every mapped base and covered offset. *)
Definition gamma_pmem_exact (sc : Z) (st : pmem_state) (cm : conc_pmem) : Prop :=
  match st with
  | PMBot => Logic.False
  | PMTop => Logic.True
  | PMMap m =>
      forall b ofs,
        (exists bm bd, am_find b m = Some bm /\ In bd bm /\
          pmem_binding_covers ofs bd = true) ->
        gamma_pmem_cell (pmem_read sc b ofs st) (cm b ofs)
  end.

Lemma pmem_base_read_cell_wf : forall sc ofs bm,
  1 <= sc -> wf_pmem_base sc bm -> wf_pmem_cell sc (pmem_base_read_cell sc ofs bm).
Proof.
  intros sc ofs bm Hsc Hwf. induction bm as [| bd rest IH]; simpl.
  - apply pmem_cell_bot_wf. lia.
  - inversion Hwf as [| ? ? [Hle Hc] Hrest]; subst.
    destruct (pmem_binding_covers ofs bd).
    + apply pmem_cell_join_wf; [exact Hsc | exact Hc | apply IH; exact Hrest].
    + apply IH. exact Hrest.
Qed.

Lemma pmem_base_read_cell_in : forall sc ofs bm bd v,
  1 <= sc -> wf_pmem_base sc bm ->
  In bd bm -> pmem_binding_covers ofs bd = true ->
  gamma_pmem_cell (pb_cell bd) v ->
  gamma_pmem_cell (pmem_base_read_cell sc ofs bm) v.
Proof.
  intros sc ofs bm bd v Hsc Hwf Hin Hcov Hg.
  induction bm as [| bd' rest IH]; simpl in *.
  - contradiction.
  - inversion Hwf as [| ? ? [Hle Hc] Hrest]; subst.
    destruct Hin as [Heq | Hin'].
    + subst bd'. rewrite Hcov.
      apply pmem_cell_join_sound; [exact Hsc | exact Hc |
        apply pmem_base_read_cell_wf; assumption | left; exact Hg].
    + destruct (pmem_binding_covers ofs bd').
      * apply pmem_cell_join_sound; [exact Hsc | exact Hc |
          apply pmem_base_read_cell_wf; assumption | right; apply IH; assumption].
      * apply IH; assumption.
Qed.

(** Monotonicity of [pmem_base_read_cell] via cell coverage. *)
Lemma pmem_base_read_cell_mem_sound : forall sc ofs bm v,
  1 <= sc -> wf_pmem_base sc bm ->
  (exists bd, In bd bm /\ pmem_binding_covers ofs bd = true /\
              gamma_pmem_cell (pb_cell bd) v) ->
  gamma_pmem_cell (pmem_base_read_cell sc ofs bm) v.
Proof.
  intros sc ofs bm v Hsc Hwf [bd [Hin [Hcov Hg]]].
  eapply pmem_base_read_cell_in; eauto.
Qed.

Theorem pmem_join_base_wf : forall sc bm1 bm2,
  wf_pmem_base sc bm1 -> wf_pmem_base sc bm2 ->
  wf_pmem_base sc (pmem_join_base sc bm1 bm2).
Proof.
  intros sc bm1 bm2 H1 H2. unfold wf_pmem_base, pmem_join_base.
  apply Forall_app. split; assumption.
Qed.

Theorem pmem_join_base_read_sound : forall sc ofs bm1 bm2 bd v,
  1 <= sc -> wf_pmem_base sc bm1 -> wf_pmem_base sc bm2 ->
  (In bd bm1 \/ In bd bm2) ->
  pmem_binding_covers ofs bd = true ->
  gamma_pmem_cell (pb_cell bd) v ->
  gamma_pmem_cell (pmem_base_read_cell sc ofs (pmem_join_base sc bm1 bm2)) v.
Proof.
  intros sc ofs bm1 bm2 bd v Hsc H1 H2 Hor Hcov Hg.
  eapply pmem_base_read_cell_in.
  - exact Hsc.
  - apply pmem_join_base_wf; assumption.
  - unfold pmem_join_base. apply in_or_app. exact Hor.
  - exact Hcov.
  - exact Hg.
Qed.

(** Concrete memory update on interval [lo, hi] of base [b]. *)
Definition conc_pmem_write (b : CvalTypes.base_id) (lo hi : Z)
  (v : pmem_conc_val) (cm : conc_pmem) : conc_pmem :=
  fun b' ofs =>
    if (b' =? b) && (lo <=? ofs) && (ofs <=? hi) then v else cm b' ofs.

Theorem pmem_write_read_inside_sound : forall sc b lo hi c st v,
  1 <= sc ->
  lo <= hi ->
  wf_pmem sc st ->
  wf_pmem_cell sc c ->
  gamma_pmem_cell c v ->
  forall ofs, lo <= ofs <= hi ->
  st <> PMBot ->
  (st = PMTop -> (forall b0 o0, v = PVInit (CvalTypes.CCPtr b0 o0) -> 0 < b0) /\
                 (forall bs, v = PVInit (CvalTypes.CCGarbled bs) -> CvalTypes.wf_base_set bs)) ->
  gamma_pmem_cell (pmem_read sc b ofs (pmem_write b lo hi c st)) v.
Proof.
  intros sc b lo hi c st v Hsc Hlohi Hwf Hc Hg ofs Hofs Hnb Htop.
  destruct st as [| | m].
  - contradiction.
  - simpl. destruct (Htop eq_refl) as [Hp Hgb].
    apply pmem_cell_top_sound; assumption.
  - simpl. destruct Hwf as [Hsort Hfor].
    rewrite am_find_add by exact Hsort.
    rewrite Z.eqb_refl.
    unfold pmem_base_write.
    assert (Hbm_wf : wf_pmem_base sc
      (mk_pmem_binding lo hi c ::
       filter (fun bd => (pb_hi bd <? lo) || (hi <? pb_lo bd))
         (match am_find b m with Some bm => bm | None => [] end))).
    { constructor; [split; assumption |].
      destruct (am_find b m) as [bm |] eqn:Hf.
      - apply Forall_forall. intros bd Hin. apply filter_In in Hin. destruct Hin as [Hin _].
        assert (Hin_m : In (b, bm) m) by (apply am_find_In; assumption).
        rewrite Forall_forall in Hfor. specialize (Hfor (b, bm) Hin_m). simpl in Hfor.
        destruct Hfor as [_ Hbm]. unfold wf_pmem_base in Hbm. rewrite Forall_forall in Hbm. apply Hbm. exact Hin.
      - constructor. }
    eapply pmem_base_read_cell_in; [exact Hsc | exact Hbm_wf | left; reflexivity | | exact Hg].
    unfold pmem_binding_covers. simpl.
    rewrite andb_true_iff, Z.leb_le, Z.leb_le. exact Hofs.
Qed.

Theorem pmem_write_wf : forall sc b lo hi c st,
  0 <= b -> lo <= hi ->
  wf_pmem sc st -> wf_pmem_cell sc c ->
  wf_pmem sc (pmem_write b lo hi c st).
Proof.
  intros sc b lo hi c [| | m] Hb Hlohi Hwf Hc; simpl in *; try exact I.
  destruct Hwf as [Hsort Hfor]. split.
  - apply am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k bm] Hin.
    assert (Hsort' : sorted_keys (am_add b (pmem_base_write lo hi c
      (match am_find b m with Some bm0 => bm0 | None => [] end)) m))
      by (apply am_add_sorted; exact Hsort).
    apply am_find_In in Hin; [| exact Hsort'].
    rewrite am_find_add in Hin by exact Hsort.
    destruct (Z.eqb_spec b k) as [Hk | Hne].
    + subst k. inversion Hin; subst bm. split; [exact Hb |].
      unfold pmem_base_write. constructor; [split; assumption |].
      destruct (am_find b m) as [bm0 |] eqn:Hf.
      * apply Forall_forall. intros bd Hbd. apply filter_In in Hbd. destruct Hbd as [Hbd _].
        assert (Hin0 : In (b, bm0) m) by (apply am_find_In; assumption).
        rewrite Forall_forall in Hfor. destruct (Hfor (b, bm0) Hin0) as [_ Hwf0].
        unfold wf_pmem_base in Hwf0. rewrite Forall_forall in Hwf0. apply Hwf0. exact Hbd.
      * constructor.
    + apply am_find_In in Hin; [| exact Hsort].
      rewrite Forall_forall in Hfor. apply Hfor. exact Hin.
Qed.

(** ========================================================================= *)
(** Section 2: Garbled Mix Lattice and Pointer Alignment                      *)
(** ========================================================================= *)

Record garbled_mix : Type := mk_garbled_mix {
  gm_bases : CvalTypes.base_set;
  gm_origin : CvalTypes.origin
}.

Definition wf_gm (g : garbled_mix) : Prop :=
  CvalTypes.wf_base_set (gm_bases g).

Definition gamma_gm (g : garbled_mix) (c : CvalTypes.cval_conc) : Prop :=
  CvalTypes.gamma_cval (CvalTypes.CVTop (gm_bases g) (gm_origin g)) c.

Definition gm_to_cval (g : garbled_mix) : CvalTypes.cval :=
  CvalTypes.CVTop (gm_bases g) (gm_origin g).

Definition gm_join (g1 g2 : garbled_mix) : garbled_mix :=
  let bs :=
    match gm_bases g1, gm_bases g2 with
    | CvalTypes.BSTop, _ | _, CvalTypes.BSTop => CvalTypes.BSTop
    | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => CvalTypes.BSFin (IntSet.is_union l1 l2)
    end in
  let org := Z.min (gm_origin g1) (gm_origin g2) in
  mk_garbled_mix bs org.

Definition gm_narrow (g1 g2 : garbled_mix) : garbled_mix :=
  let bs :=
    match gm_bases g1, gm_bases g2 with
    | CvalTypes.BSTop, bs2 => bs2
    | bs1, CvalTypes.BSTop => bs1
    | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => CvalTypes.BSFin (IntSet.is_inter l1 l2)
    end in
  let org := Z.max (gm_origin g1) (gm_origin g2) in
  mk_garbled_mix bs org.

Definition gm_is_included (g1 g2 : garbled_mix) : bool :=
  match gm_bases g1, gm_bases g2 with
  | _, CvalTypes.BSTop => true
  | CvalTypes.BSTop, CvalTypes.BSFin _ => false
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => IntSet.is_subset l1 l2
  end.

Theorem gm_join_wf : forall g1 g2,
  wf_gm g1 -> wf_gm g2 -> wf_gm (gm_join g1 g2).
Proof.
  intros [bs1 o1] [bs2 o2] H1 H2. unfold wf_gm, gm_join in *. simpl in *.
  destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; try exact I.
  destruct H1 as [Hs1 Hp1], H2 as [Hs2 Hp2]. split.
  - apply IntSet.is_union_sorted; assumption.
  - apply Forall_forall. intros b Hin.
    apply IntSet.is_union_sound in Hin.
    destruct Hin as [Hin | Hin];
      [rewrite Forall_forall in Hp1; apply Hp1 | rewrite Forall_forall in Hp2; apply Hp2];
      exact Hin.
Qed.

Theorem gm_join_sound : forall g1 g2 c,
  wf_gm g1 -> wf_gm g2 ->
  (gamma_gm g1 c \/ gamma_gm g2 c) ->
  gamma_gm (gm_join g1 g2) c.
Proof.
  intros [bs1 o1] [bs2 o2] c H1 H2 [Hg | Hg];
    unfold wf_gm, gamma_gm, gm_join in *; simpl in *.
  - destruct c; simpl in *; auto.
    + destruct Hg as [Hb Hmem]. split; [exact Hb |].
      destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
      apply IntSet.is_union_sound. left. exact Hmem.
    + intros b Hb. specialize (Hg b Hb).
      destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
      * destruct H1 as [_ Hp1]. rewrite Forall_forall in Hp1. apply Hp1. exact Hg.
      * apply IntSet.is_union_sound. left. exact Hg.
  - destruct c; simpl in *; auto.
    + destruct Hg as [Hb Hmem]. split; [exact Hb |].
      destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
      apply IntSet.is_union_sound. right. exact Hmem.
    + intros b Hb. specialize (Hg b Hb).
      destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
      * destruct H2 as [_ Hp2]. rewrite Forall_forall in Hp2. apply Hp2. exact Hg.
      * apply IntSet.is_union_sound. right. exact Hg.
Qed.

Theorem gm_narrow_wf : forall g1 g2,
  wf_gm g1 -> wf_gm g2 -> wf_gm (gm_narrow g1 g2).
Proof.
  intros [bs1 o1] [bs2 o2] H1 H2. unfold wf_gm, gm_narrow in *. simpl in *.
  destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
  destruct H1 as [Hs1 Hp1], H2 as [Hs2 Hp2]. split.
  - apply IntSet.is_inter_sorted; assumption.
  - apply Forall_forall. intros b Hin.
    apply IntSet.is_inter_sound in Hin; [| assumption | assumption].
    destruct Hin as [Hin _]. rewrite Forall_forall in Hp1. apply Hp1. exact Hin.
Qed.

Theorem gm_narrow_sound : forall g1 g2 c,
  wf_gm g1 -> wf_gm g2 ->
  gamma_gm g1 c -> gamma_gm g2 c ->
  gamma_gm (gm_narrow g1 g2) c.
Proof.
  intros [bs1 o1] [bs2 o2] c H1 H2 Hg1 Hg2.
  unfold wf_gm, gamma_gm, gm_narrow in *; simpl in *.
  destruct c; simpl in *; auto.
  - destruct Hg1 as [Hb Hm1], Hg2 as [_ Hm2]. split; [exact Hb |].
    destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
    destruct H1 as [Hs1 _], H2 as [Hs2 _].
    apply IntSet.is_inter_sound; auto.
  - intros b Hb. specialize (Hg1 b Hb). specialize (Hg2 b Hb).
    destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; auto.
    destruct H1 as [Hs1 _], H2 as [Hs2 _].
    apply IntSet.is_inter_sound; auto.
Qed.

Theorem gm_is_included_sound : forall g1 g2 c,
  wf_gm g1 -> wf_gm g2 ->
  gm_is_included g1 g2 = true ->
  gamma_gm g1 c -> gamma_gm g2 c.
Proof.
  intros [bs1 o1] [bs2 o2] c H1 H2 Hinc Hg.
  unfold wf_gm, gamma_gm, gm_is_included in *; simpl in *.
  destruct bs1 as [| l1], bs2 as [| l2]; simpl in *; try discriminate; auto.
  - destruct c; simpl in *; auto.
    + destruct Hg as [Hb Hmem]. split; [exact Hb | exact Hb].
    + intros b Hb. specialize (Hg b Hb).
      destruct H1 as [_ Hp1]. rewrite Forall_forall in Hp1. apply Hp1. exact Hg.
  - destruct H1 as [Hs1 _], H2 as [Hs2 _].
    rewrite IntSet.is_subset_iff in Hinc by assumption.
    destruct c; simpl in *; auto.
    + destruct Hg as [Hb Hm]. split; [exact Hb | apply Hinc; exact Hm].
    + intros b Hb. apply Hinc. apply Hg. exact Hb.
Qed.

(** Pointer alignment check and reduction on Cvalue.V. *)
Definition ival_is_aligned (align : Z) (iv : CvalTypes.ival) : bool :=
  if align <=? 0 then false
  else if align =? 1 then true
  else
    match iv with
    | CvalTypes.ISet s => forallb (fun z => (z mod align) =? 0) s
    | CvalTypes.ITop itv =>
        ((IvalSpec.rem itv mod align) =? 0) &&
        ((IvalSpec.modu itv mod align) =? 0)
    | CvalTypes.IFloat32 _ | CvalTypes.IFloat64 _ => false
    end.

Definition ptr_is_aligned (align : Z) (cv : CvalTypes.cval) : bool :=
  match cv with
  | CvalTypes.CVTop _ _ => align =? 1
  | CvalTypes.CVMap m => forallb (fun kv => ival_is_aligned align (snd kv)) m
  end.

Lemma ival_is_aligned_sound : forall sc align iv z,
  CvalTypes.wf_ival sc iv ->
  ival_is_aligned align iv = true ->
  CvalTypes.gamma_ival_int iv z ->
  0 < align /\ z mod align = 0.
Proof.
  intros sc align iv z Hwf Hal Hg.
  unfold ival_is_aligned in Hal.
  destruct (align <=? 0) eqn:Hle0; [discriminate |].
  rewrite Z.leb_gt in Hle0.
  destruct (align =? 1) eqn:Heq1.
  - rewrite Z.eqb_eq in Heq1. subst align. split; [lia | apply Z.mod_1_r].
  - split; [exact Hle0 |].
    destruct iv; simpl in *; try discriminate.
    + rewrite forallb_forall in Hal. specialize (Hal z Hg).
      apply Z.eqb_eq. exact Hal.
    + rewrite andb_true_iff, Z.eqb_eq, Z.eqb_eq in Hal.
      destruct Hal as [Hr Hm].
      destruct Hwf as [Hmpos _].
      destruct Hg as [_ [_ Hmod]].
      (* z mod itv_mod = itv_rem, and align | itv_mod, align | itv_rem *)
      assert (Hz : z = IvalSpec.modu iv * (z / IvalSpec.modu iv) + z mod IvalSpec.modu iv)
        by (apply Z.div_mod; lia).
      rewrite Hmod in Hz.
      rewrite Hz.
      rewrite Z.add_mod by lia.
      rewrite Z.mul_mod by lia.
      rewrite Hm, Z.mul_0_l, Z.mod_0_l by lia.
      rewrite Z.add_0_l, Z.mod_mod by lia.
      exact Hr.
Qed.

Theorem ptr_is_aligned_sound : forall sc align cv b ofs,
  CvalTypes.wf_cval sc cv ->
  ptr_is_aligned align cv = true ->
  CvalTypes.gamma_cval cv (CvalTypes.CCPtr b ofs) ->
  0 < align /\ ofs mod align = 0.
Proof.
  intros sc align cv b ofs Hwf Hal Hg.
  destruct cv as [bs org | m]; simpl in *.
  - rewrite Z.eqb_eq in Hal. subst align. split; [lia | apply Z.mod_1_r].
  - destruct Hwf as [Hsort Hfor]. destruct Hg as [Hb Hlu].
    destruct (CvalTypes.map_lookup b m) as [iv |] eqn:Hfind; [| contradiction].
    assert (Hin : In (b, iv) m) by (apply CvalTypes.map_lookup_In; assumption).
    rewrite forallb_forall in Hal. specialize (Hal (b, iv) Hin). simpl in Hal.
    rewrite Forall_forall in Hfor. destruct (Hfor (b, iv) Hin) as [_ [Hwf_iv _]].
    eapply ival_is_aligned_sound; eauto.
Qed.

Definition ival_assume_aligned (sc align : Z) (iv : CvalTypes.ival) : CvalTypes.ival :=
  if align <=? 1 then iv
  else
    match iv with
    | CvalTypes.ISet s => CvalTypes.ISet (filter (fun z => (z mod align) =? 0) s)
    | CvalTypes.ITop itv =>
        let align_iv := CvalTypes.ITop (IvalSpec.mk_itv None None 0 align) in
        CvalLattice.iv_narrow iv align_iv
    | CvalTypes.IFloat32 _ | CvalTypes.IFloat64 _ => iv
    end.

Theorem ival_assume_aligned_sound : forall sc align iv z,
  0 <= sc ->
  CvalTypes.wf_ival sc iv ->
  CvalTypes.gamma_ival_int iv z ->
  (1 < align -> z mod align = 0) ->
  CvalTypes.gamma_ival_int (ival_assume_aligned sc align iv) z.
Proof.
  intros sc align iv z Hsc Hwf Hg Hal.
  unfold ival_assume_aligned.
  destruct (align <=? 1) eqn:Hle; [exact Hg |].
  rewrite Z.leb_gt in Hle. specialize (Hal Hle).
  destruct iv; try exact Hg.
  - simpl in *. apply filter_In. split; [exact Hg | apply Z.eqb_eq; exact Hal].
  - assert (Hwf_al : CvalTypes.wf_ival sc (CvalTypes.ITop (IvalSpec.mk_itv None None 0 align))).
    { unfold CvalTypes.wf_ival, IvalSpec.wf; simpl. repeat split; lia. }
    assert (Hg_al : CvalTypes.gamma_ival
                      (CvalTypes.ITop (IvalSpec.mk_itv None None 0 align))
                      (CvalTypes.CSInt z)).
    { unfold CvalTypes.gamma_ival, IvalSpec.gamma; simpl.
      repeat split; exact Hal. }
    apply (CvalLattice.iv_narrow_sound sc
             (CvalTypes.ITop iv)
             (CvalTypes.ITop (IvalSpec.mk_itv None None 0 align))
             Hwf Hwf_al (CvalTypes.CSInt z) Hg Hg_al).
Qed.

(** ========================================================================= *)
(** Section 3: Bits.convert_absolute_addresses & remove_absolute_addresses    *)
(** ========================================================================= *)

Record abs_range : Type := mk_abs_range {
  ar_base : CvalTypes.base_id;
  ar_start : Z;
  ar_size : Z
}.

Definition wf_abs_range (r : abs_range) : Prop :=
  0 < ar_base r /\ 0 <= ar_start r /\ 0 < ar_size r.

Definition abs_range_contains (r : abs_range) (addr : Z) : Prop :=
  ar_start r <= addr <= ar_start r + ar_size r.

(** Concrete address-space interpretation of a Cvalue.V location:
    either a raw absolute address under NULL or (ar_start r + ofs) under
    an absolute base r with valid offset 0 <= ofs <= ar_size r. *)
Definition gamma_addr_space (abs : list abs_range) (loc : CvalTypes.cval)
  (addr : Z) : Prop :=
  CvalTypes.gamma_cval loc (CvalTypes.CCInt addr) \/
  exists r ofs,
    In r abs /\
    0 <= ofs <= ar_size r /\
    addr = ar_start r + ofs /\
    CvalTypes.gamma_cval loc (CvalTypes.CCPtr (ar_base r) ofs).

(** Helper: inject singleton binding into a CVMap or join into CVTop. *)
Definition cval_add_base_ival (sc : Z) (b : CvalTypes.base_id)
  (iv : CvalTypes.ival) (loc : CvalTypes.cval) : CvalTypes.cval :=
  if IvalUnified.iv_is_bottom iv then loc
  else CvalLattice.cv_join sc loc (CvalTypes.CVMap [(b, iv)]).

Definition cval_find_base (b : CvalTypes.base_id) (loc : CvalTypes.cval)
  : CvalTypes.ival :=
  match loc with
  | CvalTypes.CVTop _ _ => IvalUnified.iv_top
  | CvalTypes.CVMap m =>
      match CvalTypes.map_lookup b m with
      | Some iv => iv
      | None => IvalUnified.iv_bottom
      end
  end.

Definition ival_shift_const (sc : Z) (delta : Z) (iv : CvalTypes.ival)
  : CvalTypes.ival :=
  match iv with
  | CvalTypes.ISet s => CvalTypes.ISet (map (fun z => z + delta) s)
  | CvalTypes.ITop itv =>
      let mn' := match IvalSpec.min itv with Some a => Some (a + delta) | None => None end in
      let mx' := match IvalSpec.max itv with Some b => Some (b + delta) | None => None end in
      let m := IvalSpec.modu itv in
      let r' := (IvalSpec.rem itv + delta) mod m in
      CvalTypes.ITop (IvalSpec.mk_itv mn' mx' r' m)
  | CvalTypes.IFloat32 _ | CvalTypes.IFloat64 _ => IvalUnified.iv_top
  end.

Lemma ival_shift_const_wf : forall sc delta iv,
  0 <= sc -> CvalTypes.wf_ival sc iv -> CvalTypes.wf_ival sc (ival_shift_const sc delta iv).
Proof.
  intros sc delta iv Hsc Hwf. destruct iv; simpl in *.
  - destruct Hwf as [Hs Hl]. split.
    + induction s as [| x xs IH]; simpl in *; [exact I |].
      destruct xs as [| y ys]; simpl in *; [exact I |].
      destruct Hs as [Hxy Hrest]. split; [lia | apply IH; [exact Hrest | simpl in *; lia]].
    + rewrite length_map. exact Hl.
  - unfold IvalUnified.iv_top, IvalSpec.wf, IvalSpec.top; simpl; repeat split; lia.
  - unfold IvalUnified.iv_top, IvalSpec.wf, IvalSpec.top; simpl; repeat split; lia.
  - unfold IvalSpec.wf in *; simpl in *.
    destruct Hwf as [Hm [Hr [Hmn [Hmx Hle]]]].
    assert (Hrm : 0 <= (IvalSpec.rem iv + delta) mod IvalSpec.modu iv < IvalSpec.modu iv)
      by (apply Z.mod_pos_bound; lia).
    repeat split; try lia.
    + destruct (IvalSpec.min iv) as [a |]; [| exact I].
      rewrite Z.add_mod by lia. rewrite Hmn.
      rewrite Z.add_mod_idemp_r by lia. reflexivity.
    + destruct (IvalSpec.max iv) as [b |]; [| exact I].
      rewrite Z.add_mod by lia. rewrite Hmx.
      rewrite Z.add_mod_idemp_r by lia. reflexivity.
    + destruct (IvalSpec.min iv) as [a |], (IvalSpec.max iv) as [b |];
        simpl in *; try exact I; lia.
Qed.

Lemma ival_shift_const_sound : forall sc delta iv z,
  CvalTypes.wf_ival sc iv ->
  CvalTypes.gamma_ival_int iv z ->
  CvalTypes.gamma_ival_int (ival_shift_const sc delta iv) (z + delta).
Proof.
  intros sc delta iv z Hwf Hg. destruct iv; simpl in *; try contradiction.
  - apply in_map_iff. exists z. split; [reflexivity | exact Hg].
  - unfold IvalSpec.wf in Hwf. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in *.
    destruct Hwf as [Hm _]. destruct Hg as [Hmn [Hmx Hmod]].
    repeat split.
    + destruct (IvalSpec.min iv) as [a |]; simpl in *; [lia | exact I].
    + destruct (IvalSpec.max iv) as [b |]; simpl in *; [lia | exact I].
    + simpl. rewrite Z.add_mod by lia. rewrite Hmod.
      rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

(** [bits_convert_absolute_addresses]: for each absolute range [r], shifts
    [NULL] offsets by [- ar_start r], narrows against [0 .. ar_size r], and
    joins the valid offsets onto [ar_base r]. Keeping [NULL] preserves every
    concrete address (and matches upstream's sound retention when partial). *)
Definition bits_convert_one (sc : Z) (iv_null : CvalTypes.ival)
  (acc : CvalTypes.cval) (r : abs_range) : CvalTypes.cval :=
  let shifted := ival_shift_const sc (- ar_start r) iv_null in
  let valid_rng := CvalTypes.ITop (IvalSpec.mk_itv (Some 0) (Some (ar_size r)) 0 1) in
  let valid_ofs := CvalLattice.iv_narrow valid_rng shifted in
  cval_add_base_ival sc (ar_base r) valid_ofs acc.

Definition bits_convert_absolute_addresses (sc : Z) (abs : list abs_range)
  (loc : CvalTypes.cval) : CvalTypes.cval :=
  let iv_null := cval_find_base CvalTypes.base_null loc in
  if IvalUnified.iv_is_bottom iv_null then loc
  else fold_left (bits_convert_one sc iv_null) abs loc.

(** [bits_remove_absolute_addresses]: folds each absolute base back into
    [NULL] by shifting its offsets by [+ ar_start r]. *)
Definition bits_remove_one (sc : Z) (acc : CvalTypes.cval) (r : abs_range)
  : CvalTypes.cval :=
  let iv_r := cval_find_base (ar_base r) acc in
  if IvalUnified.iv_is_bottom iv_r then acc
  else
    let shifted := ival_shift_const sc (ar_start r) iv_r in
    cval_add_base_ival sc CvalTypes.base_null shifted acc.

Definition bits_remove_absolute_addresses (sc : Z) (abs : list abs_range)
  (loc : CvalTypes.cval) : CvalTypes.cval :=
  fold_left (bits_remove_one sc) abs loc.

Lemma cval_add_base_ival_wf : forall sc b iv loc,
  1 <= sc -> 0 <= b ->
  CvalTypes.wf_ival sc iv ->
  (0 < b -> CvalTypes.ival_is_int_only iv) ->
  CvalTypes.wf_cval sc loc ->
  CvalTypes.wf_cval sc (cval_add_base_ival sc b iv loc).
Proof.
  intros sc b iv loc Hsc Hb Hiv Hint Hloc.
  unfold cval_add_base_ival.
  destruct (IvalUnified.iv_is_bottom iv) eqn:Hbot; [exact Hloc |].
  apply CvalLattice.cv_join_wf; [exact Hloc |].
  simpl. split; [exact I |].
  constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry; simpl.
  repeat split; try assumption.
  destruct iv as [s | | |]; simpl in *; auto.
  destruct s; [discriminate | exact I].
Qed.

Lemma cval_add_base_ival_preserves : forall sc b iv loc c,
  1 <= sc -> 0 <= b ->
  CvalTypes.wf_ival sc iv ->
  (0 < b -> CvalTypes.ival_is_int_only iv) ->
  CvalTypes.wf_cval sc loc ->
  CvalTypes.gamma_cval loc c ->
  CvalTypes.gamma_cval (cval_add_base_ival sc b iv loc) c.
Proof.
  intros sc b iv loc c Hsc Hb Hiv Hint Hloc Hg.
  unfold cval_add_base_ival.
  destruct (IvalUnified.iv_is_bottom iv) eqn:Hbot; [exact Hg |].
  apply (CvalLattice.cv_join_sound sc); auto.
  simpl. split; [exact I |].
  constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry; simpl.
  repeat split; try assumption.
  destruct iv as [s | | |]; simpl in *; auto.
  destruct s; [discriminate | exact I].
Qed.

Lemma cval_add_base_ival_adds_int : forall sc iv loc z,
  1 <= sc ->
  CvalTypes.wf_ival sc iv ->
  CvalTypes.wf_cval sc loc ->
  CvalTypes.gamma_ival_int iv z ->
  CvalTypes.gamma_cval (cval_add_base_ival sc CvalTypes.base_null iv loc)
    (CvalTypes.CCInt z).
Proof.
  intros sc iv loc z Hsc Hiv Hloc Hg.
  unfold cval_add_base_ival.
  destruct (IvalUnified.iv_is_bottom iv) eqn:Hbot.
  - destruct iv as [s | | |]; simpl in *; try discriminate; try contradiction.
    destruct s; [contradiction | discriminate].
  - apply (CvalLattice.cv_join_sound sc); [exact Hloc | | right].
    + simpl. split; [exact I |]. constructor; [| constructor].
      unfold CvalTypes.wf_cval_entry, CvalTypes.base_null; simpl. repeat split; try lia; try exact Hiv.
      destruct iv as [s | | |]; simpl in *; auto.
      destruct s; [discriminate | exact I].
    + simpl. exact Hg.
Qed.

Lemma cval_find_base_wf : forall sc b loc,
  0 <= sc -> CvalTypes.wf_cval sc loc ->
  CvalTypes.wf_ival sc (cval_find_base b loc).
Proof.
  intros sc b [bs org | m] Hsc Hwf; simpl.
  - unfold IvalUnified.iv_top, IvalSpec.wf, IvalSpec.top; simpl; repeat split; lia.
  - destruct Hwf as [Hsort Hfor].
    destruct (CvalTypes.map_lookup b m) as [iv |] eqn:Hf.
    + assert (Hin : In (b, iv) m) by (apply CvalTypes.map_lookup_In; assumption).
      rewrite Forall_forall in Hfor. destruct (Hfor (b, iv) Hin) as [_ [Hwf_iv _]].
      exact Hwf_iv.
    + apply IvalUnified.iv_bottom_wf. exact Hsc.
Qed.

Lemma ival_shift_const_int_only : forall sc delta iv,
  CvalTypes.ival_is_int_only (ival_shift_const sc delta iv).
Proof.
  intros sc delta [s | f32 | f64 | itv]; simpl; exact I.
Qed.

Lemma ival_narrow_int_only : forall v1 v2,
  CvalTypes.ival_is_int_only v1 ->
  CvalTypes.ival_is_int_only v2 ->
  CvalTypes.ival_is_int_only (CvalLattice.iv_narrow v1 v2).
Proof.
  intros [s1 | f1 | f1 | t1] [s2 | f2 | f2 | t2] H1 H2; simpl in *; try contradiction.
  - destruct s1, s2; simpl; exact I.
  - destruct s1; simpl; exact I.
  - destruct s2; simpl; exact I.
  - destruct (IvalLattice.narrow t1 t2); simpl; exact I.
Qed.

Lemma wf_valid_rng : forall sc sz,
  0 < sz ->
  CvalTypes.wf_ival sc (CvalTypes.ITop (IvalSpec.mk_itv (Some 0) (Some sz) 0 1)).
Proof.
  intros sc sz Hsz. unfold CvalTypes.wf_ival, IvalSpec.wf; simpl.
  repeat split; try lia; apply Z.mod_1_r.
Qed.

Theorem bits_convert_absolute_addresses_wf : forall sc abs loc,
  1 <= sc ->
  Forall wf_abs_range abs ->
  CvalTypes.wf_cval sc loc ->
  CvalTypes.wf_cval sc (bits_convert_absolute_addresses sc abs loc).
Proof.
  intros sc abs loc Hsc Habs Hloc.
  unfold bits_convert_absolute_addresses.
  destruct (IvalUnified.iv_is_bottom (cval_find_base CvalTypes.base_null loc));
    [exact Hloc |].
  assert (Hiv : CvalTypes.wf_ival sc (cval_find_base CvalTypes.base_null loc))
    by (apply cval_find_base_wf; [lia | exact Hloc]).
  set (iv0 := cval_find_base CvalTypes.base_null loc) in *.
  clearbody iv0.
  revert loc Hloc.
  induction abs as [| r rs IH]; intros loc Hloc; simpl; [exact Hloc |].
  inversion Habs as [| ? ? [Hb [Hs Hsz]] Hrest]; subst.
  apply IH; [exact Hrest |].
  unfold bits_convert_one.
  apply cval_add_base_ival_wf; [exact Hsc | lia | | | exact Hloc].
  - exact (proj1 (CvalLattice.iv_narrow_wf sc _ _ ltac:(lia)
      (wf_valid_rng sc (ar_size r) Hsz)
      (ival_shift_const_wf sc (- ar_start r) iv0 ltac:(lia) Hiv))).
  - intros _. apply ival_narrow_int_only; [simpl; exact I | apply ival_shift_const_int_only].
Qed.

Theorem bits_convert_absolute_addresses_sound : forall sc abs loc addr,
  1 <= sc ->
  Forall wf_abs_range abs ->
  CvalTypes.wf_cval sc loc ->
  gamma_addr_space abs loc addr ->
  gamma_addr_space abs (bits_convert_absolute_addresses sc abs loc) addr.
Proof.
  intros sc abs loc addr Hsc Habs Hloc Haddr.
  unfold bits_convert_absolute_addresses.
  destruct (IvalUnified.iv_is_bottom (cval_find_base CvalTypes.base_null loc));
    [exact Haddr |].
  assert (Hiv : CvalTypes.wf_ival sc (cval_find_base CvalTypes.base_null loc))
    by (apply cval_find_base_wf; [lia | exact Hloc]).
  assert (Hmono : forall rs st c,
    Forall wf_abs_range rs ->
    CvalTypes.wf_cval sc st ->
    CvalTypes.gamma_cval st c ->
    CvalTypes.gamma_cval
      (fold_left (bits_convert_one sc (cval_find_base CvalTypes.base_null loc)) rs st) c).
  { induction rs as [| r rs' IH]; intros st c Hrs Hst Hgc; simpl; [exact Hgc |].
    inversion Hrs as [| ? ? [Hb [Hs Hsz]] Hrest]; subst.
    apply IH; [exact Hrest | |].
    - unfold bits_convert_one.
      apply cval_add_base_ival_wf; [exact Hsc | lia | | | exact Hst].
      + exact (proj1 (CvalLattice.iv_narrow_wf sc _ _ ltac:(lia)
          (wf_valid_rng sc (ar_size r) Hsz)
          (ival_shift_const_wf sc (- ar_start r) _ ltac:(lia) Hiv))).
      + intros _. apply ival_narrow_int_only; [simpl; exact I | apply ival_shift_const_int_only].
    - unfold bits_convert_one.
      apply cval_add_base_ival_preserves; [exact Hsc | lia | | | exact Hst | exact Hgc].
      + exact (proj1 (CvalLattice.iv_narrow_wf sc _ _ ltac:(lia)
          (wf_valid_rng sc (ar_size r) Hsz)
          (ival_shift_const_wf sc (- ar_start r) _ ltac:(lia) Hiv))).
      + intros _. apply ival_narrow_int_only; [simpl; exact I | apply ival_shift_const_int_only]. }
  destruct Haddr as [Hint | [r [ofs [Hin [Hofs [Heq Hptr]]]]]].
  - left. apply Hmono; assumption.
  - right. exists r, ofs.
    split; [exact Hin | split; [exact Hofs | split; [exact Heq | apply Hmono; assumption]]].
Qed.

Theorem bits_remove_absolute_addresses_wf : forall sc abs loc,
  1 <= sc ->
  Forall wf_abs_range abs ->
  CvalTypes.wf_cval sc loc ->
  CvalTypes.wf_cval sc (bits_remove_absolute_addresses sc abs loc).
Proof.
  intros sc abs loc Hsc Habs Hloc.
  unfold bits_remove_absolute_addresses.
  revert loc Hloc.
  induction abs as [| r rs IH]; intros loc Hloc; simpl; [exact Hloc |].
  inversion Habs as [| ? ? [Hb [Hs Hsz]] Hrest]; subst.
  apply IH; [exact Hrest |].
  unfold bits_remove_one.
  destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r) loc)); [exact Hloc |].
  apply cval_add_base_ival_wf; [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hloc].
  apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hloc]].
Qed.

Theorem bits_remove_absolute_addresses_sound : forall sc abs loc addr,
  1 <= sc ->
  Forall wf_abs_range abs ->
  CvalTypes.wf_cval sc loc ->
  gamma_addr_space abs loc addr ->
  CvalTypes.gamma_cval (bits_remove_absolute_addresses sc abs loc)
    (CvalTypes.CCInt addr).
Proof.
  intros sc abs loc addr Hsc Habs Hloc Haddr.
  unfold bits_remove_absolute_addresses.
  assert (Hmono : forall rs st c,
    Forall wf_abs_range rs ->
    CvalTypes.wf_cval sc st ->
    CvalTypes.gamma_cval st c ->
    CvalTypes.gamma_cval (fold_left (bits_remove_one sc) rs st) c).
  { induction rs as [| r rs' IH]; intros st c Hrs Hst Hgc; simpl; [exact Hgc |].
    inversion Hrs as [| ? ? Hr Hrest]; subst.
    apply IH; [exact Hrest | |].
    - unfold bits_remove_one.
      destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r) st)); [exact Hst |].
      apply cval_add_base_ival_wf; [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hst].
      apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hst]].
    - unfold bits_remove_one.
      destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r) st)); [exact Hgc |].
      apply cval_add_base_ival_preserves;
        [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hst | exact Hgc].
      apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hst]]. }
  destruct Haddr as [Hint | [r [ofs [Hin [Hofs [Heq Hptr]]]]]].
  - apply Hmono; assumption.
  - (* Induct on abs until we hit r. *)
    revert loc Hloc Hptr.
    induction abs as [| r0 rs IH]; intros loc Hloc Hptr; simpl in *; [contradiction |].
    inversion Habs as [| ? ? Hr0 Hrest]; subst.
    destruct Hin as [Heqr | Hin'].
    + subst r0.
      assert (Hwf1 : CvalTypes.wf_cval sc (bits_remove_one sc loc r)).
      { unfold bits_remove_one.
        destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r) loc)); [exact Hloc |].
        apply cval_add_base_ival_wf; [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hloc].
        apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hloc]]. }
      apply Hmono; [exact Hrest | exact Hwf1 |].
      unfold bits_remove_one.
      assert (Hg_r : CvalTypes.gamma_ival_int (cval_find_base (ar_base r) loc) ofs).
      { destruct loc as [bs org | m]; simpl in *.
        - unfold CvalTypes.gamma_ival_int, IvalUnified.iv_top, IvalSpec.gamma, IvalSpec.top.
          simpl. repeat split; apply Z.mod_1_r.
        - destruct Hptr as [_ Hlu].
          destruct (CvalTypes.map_lookup (ar_base r) m); [exact Hlu | contradiction]. }
      destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r) loc)) eqn:Hbot.
      * exfalso. destruct (cval_find_base (ar_base r) loc) as [s | | |]; simpl in *;
          try discriminate; try contradiction.
        destruct s; [contradiction | discriminate].
      * replace (ar_start r + ofs) with (ofs + ar_start r) by lia.
        apply cval_add_base_ival_adds_int; [exact Hsc | | exact Hloc |].
        -- apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hloc]].
        -- apply ival_shift_const_sound with (sc := sc);
             [apply cval_find_base_wf; [lia | exact Hloc] | exact Hg_r].
    + apply IH; [exact Hrest | exact Hin' | |].
      * unfold bits_remove_one.
        destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r0) loc)); [exact Hloc |].
        apply cval_add_base_ival_wf; [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hloc].
        apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hloc]].
      * unfold bits_remove_one.
        destruct (IvalUnified.iv_is_bottom (cval_find_base (ar_base r0) loc)); [exact Hptr |].
        apply cval_add_base_ival_preserves;
          [exact Hsc | unfold CvalTypes.base_null; lia | | intros _; apply ival_shift_const_int_only | exact Hloc | exact Hptr].
        apply ival_shift_const_wf; [lia | apply cval_find_base_wf; [lia | exact Hloc]].
Qed.

(** ========================================================================= *)
(** Section 4: Base.final_empty_struct Validity and Offset Handling           *)
(** ========================================================================= *)

Inductive ctype_shape : Type :=
| TScalar (bits : Z)
| TArrayShape (elem : ctype_shape) (count : Z)
| TStructShape (fields : ctype_fields)
| TUnionShape (fields : ctype_fields)
with ctype_fields : Type :=
| CTFNil
| CTFCons (hd : ctype_shape) (tl : ctype_fields).

Fixpoint ctype_shape_bits (t : ctype_shape) : Z :=
  match t with
  | TScalar b => Z.max 0 b
  | TArrayShape elem n => Z.max 0 n * ctype_shape_bits elem
  | TStructShape fs => ctype_fields_sum fs
  | TUnionShape fs => ctype_fields_max fs
  end
with ctype_fields_sum (fs : ctype_fields) : Z :=
  match fs with
  | CTFNil => 0
  | CTFCons f rest => ctype_shape_bits f + ctype_fields_sum rest
  end
with ctype_fields_max (fs : ctype_fields) : Z :=
  match fs with
  | CTFNil => 0
  | CTFCons f rest => Z.max (ctype_shape_bits f) (ctype_fields_max rest)
  end.

(** Exact recursive check whether a C type ends with a zero-sized struct.
    Fixes EG-2 (#431): recurses into trailing struct fields and returns
    [false] for non-empty unions whose members all start at offset 0. *)
Fixpoint final_empty_struct_exact (t : ctype_shape) : bool :=
  match t with
  | TScalar _ => false
  | TArrayShape elem _ => final_empty_struct_exact elem
  | TStructShape fs => final_empty_struct_last fs
  | TUnionShape fs => ctype_fields_max fs =? 0
  end
with final_empty_struct_last (fs : ctype_fields) : bool :=
  match fs with
  | CTFNil => true
  | CTFCons f CTFNil =>
      (ctype_shape_bits f =? 0) || final_empty_struct_exact f
  | CTFCons _ rest => final_empty_struct_last rest
  end.

Inductive base_validity_ext : Type :=
| VEmpty
| VInvalid
| VKnown (min_b max_b : Z)
| VUnknown (min_b max_b : Z)
| VVariable (min_alloc max_alloc : Z).

Inductive access_kind : Type :=
| ARead (sz : Z)
| AWrite (sz : Z)
| AObjectPtr
| AAnyPtr.

Definition is_empty_access (a : access_kind) : bool :=
  match a with
  | ARead sz | AWrite sz => sz =? 0
  | AObjectPtr | AAnyPtr => true
  end.

Definition last_valid_offset_ext (ends_empty : bool) (max_b : Z) (a : access_kind) : Z :=
  match a with
  | ARead sz | AWrite sz =>
      if sz =? 0 then
        if ends_empty then max_b + 1 else max_b
      else max_b - (sz - 1)
  | AObjectPtr | AAnyPtr => max_b + 1
  end.

Definition valid_offset_bool (ends_empty : bool) (val : base_validity_ext)
  (a : access_kind) (ofs : Z) : bool :=
  match val with
  | VEmpty => is_empty_access a && (ofs =? 0)
  | VInvalid =>
      match a with AAnyPtr => ofs =? 0 | _ => false end
  | VKnown mn mx | VUnknown mn mx =>
      (mn <=? ofs) && (ofs <=? last_valid_offset_ext ends_empty mx a)
  | VVariable _ max_a =>
      (0 <=? ofs) && (ofs <=? last_valid_offset_ext ends_empty max_a a)
  end.

Theorem last_valid_offset_positive_access : forall ends_empty mx sz ofs,
  0 < sz ->
  ofs <= last_valid_offset_ext ends_empty mx (ARead sz) <->
  ofs + sz - 1 <= mx.
Proof.
  intros ends_empty mx sz ofs Hsz.
  unfold last_valid_offset_ext.
  destruct (Z.eqb_spec sz 0); [lia | lia].
Qed.

Theorem last_valid_offset_empty_struct_extra_bit : forall mx,
  last_valid_offset_ext true mx (ARead 0) = mx + 1 /\
  last_valid_offset_ext false mx (ARead 0) = mx.
Proof.
  intros mx. unfold last_valid_offset_ext. simpl. split; reflexivity.
Qed.

Theorem valid_offset_empty_base_spec : forall ends_empty a ofs,
  valid_offset_bool ends_empty VEmpty a ofs = true <->
  (is_empty_access a = true /\ ofs = 0).
Proof.
  intros ends_empty a ofs. unfold valid_offset_bool.
  rewrite andb_true_iff, Z.eqb_eq. tauto.
Qed.

Theorem valid_offset_object_ptr_one_past_end : forall ends_empty mn mx,
  mn <= mx + 1 ->
  valid_offset_bool ends_empty (VKnown mn mx) AObjectPtr (mx + 1) = true.
Proof.
  intros ends_empty mn mx Hle.
  unfold valid_offset_bool, last_valid_offset_ext.
  rewrite andb_true_iff, Z.leb_le, Z.leb_le. lia.
Qed.

(** ========================================================================= *)
(** Section 5: Bounded Int_set Periodic Injection & Interval Fusion           *)
(** ========================================================================= *)

Fixpoint int_set_periodic_aux (cur period : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' => cur :: int_set_periodic_aux (cur + period) period n'
  end.

Definition int_set_inject_periodic (sc from period count : Z) : CvalTypes.int_set :=
  if (count <=? 0) || (sc <? count) || (period <=? 0) then []
  else int_set_periodic_aux from period (Z.to_nat count).

Lemma int_set_periodic_aux_sorted : forall cur period n,
  0 < period ->
  CvalTypes.sorted_strict (int_set_periodic_aux cur period n).
Proof.
  intros cur period n Hper. revert cur.
  induction n as [| n' IH]; intros cur; simpl; [exact I |].
  destruct n' as [| n'']; simpl in *; [exact I |].
  split; [lia | apply IH].
Qed.

Lemma int_set_periodic_aux_len : forall cur period n,
  length (int_set_periodic_aux cur period n) = n.
Proof.
  intros cur period n. revert cur.
  induction n as [| n' IH]; intros cur; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma int_set_periodic_aux_In : forall cur period n z,
  0 < period ->
  In z (int_set_periodic_aux cur period n) <->
  exists k, 0 <= k < Z.of_nat n /\ z = cur + k * period.
Proof.
  intros cur period n z Hper. revert cur.
  induction n as [| n' IH]; intros cur; simpl.
  - split; [contradiction | intros [k [Hk _]]; lia].
  - rewrite IH. split.
    + intros [Heq | [k [Hk Heq]]].
      * exists 0. split; lia.
      * exists (k + 1). split; lia.
    + intros [k [Hk Heq]].
      destruct (Z.eq_dec k 0) as [Hk0 | Hkn0].
      * left. lia.
      * right. exists (k - 1). split; lia.
Qed.

Theorem int_set_inject_periodic_wf : forall sc from period count,
  0 <= sc ->
  CvalTypes.wf_int_set sc (int_set_inject_periodic sc from period count).
Proof.
  intros sc from period count Hsc.
  unfold int_set_inject_periodic.
  destruct (count <=? 0) eqn:Hc0; simpl; [apply IntSet.is_empty_wf; exact Hsc |].
  destruct (sc <? count) eqn:Hsc'; simpl; [apply IntSet.is_empty_wf; exact Hsc |].
  destruct (period <=? 0) eqn:Hp0; simpl; [apply IntSet.is_empty_wf; exact Hsc |].
  rewrite Z.leb_gt in Hc0, Hp0. rewrite Z.ltb_ge in Hsc'.
  unfold CvalTypes.wf_int_set. split.
  - apply int_set_periodic_aux_sorted. exact Hp0.
  - rewrite int_set_periodic_aux_len, Z2Nat.id by lia. exact Hsc'.
Qed.

Theorem int_set_inject_periodic_sound : forall sc from period count z,
  0 < count <= sc -> 0 < period ->
  CvalTypes.gamma_int_set (int_set_inject_periodic sc from period count) z <->
  exists k, 0 <= k < count /\ z = from + k * period.
Proof.
  intros sc from period count z [Hc0 Hcsc] Hp.
  unfold CvalTypes.gamma_int_set, int_set_inject_periodic.
  replace (count <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  replace (sc <? count) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (period <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  simpl. rewrite int_set_periodic_aux_In by exact Hp.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

(** Fuse contiguous runs of an [int_set] into closed intervals [(lo, hi)]. *)
Fixpoint fuse_runs_aux (lo hi : Z) (rest : list Z) : list (Z * Z) :=
  match rest with
  | [] => [(lo, hi)]
  | x :: xs =>
      if x =? hi + 1 then fuse_runs_aux lo x xs
      else (lo, hi) :: fuse_runs_aux x x xs
  end.

Definition int_set_fuse_intervals (s : CvalTypes.int_set) : list (Z * Z) :=
  match s with
  | [] => []
  | x :: xs => fuse_runs_aux x x xs
  end.

Definition gamma_fused_intervals (itvs : list (Z * Z)) (z : Z) : Prop :=
  Exists (fun p => fst p <= z <= snd p) itvs.

Lemma fuse_runs_aux_sound : forall lo hi rest z,
  lo <= hi ->
  (lo <= z <= hi \/ In z rest) ->
  gamma_fused_intervals (fuse_runs_aux lo hi rest) z.
Proof.
  intros lo hi rest z. revert lo hi.
  induction rest as [| x xs IH]; intros lo hi Hle Hor; simpl in *.
  - constructor. simpl. destruct Hor; [assumption | contradiction].
  - destruct (x =? hi + 1) eqn:Hadj.
    + rewrite Z.eqb_eq in Hadj.
      apply IH; [lia |].
      destruct Hor as [Hlh | [Heq | Hin]]; [left; lia | left; lia | right; exact Hin].
    + destruct Hor as [Hlh | [Heq | Hin]].
      * left. simpl. exact Hlh.
      * right. apply IH; [lia | left; lia].
      * right. apply IH; [lia | right; exact Hin].
Qed.

Theorem int_set_fuse_intervals_sound : forall s z,
  CvalTypes.gamma_int_set s z ->
  gamma_fused_intervals (int_set_fuse_intervals s) z.
Proof.
  intros [| x xs] z Hin; simpl in *; [contradiction |].
  apply fuse_runs_aux_sound; [lia |].
  destruct Hin as [Heq | Hin']; [left; lia | right; exact Hin'].
Qed.

(** ========================================================================= *)
(** Section 6: Bit-by-Bit BitwiseOperator Soundness (int_val.ml)              *)
(** ========================================================================= *)

Inductive bit_val : Type :=
| BOff
| BOn
| BBoth.

Definition gamma_bit (b : bit_val) (v : bool) : Prop :=
  match b with
  | BOff => v = false
  | BOn => v = true
  | BBoth => Logic.True
  end.

Inductive bit_op : Type :=
| BwOr
| BwAnd
| BwXor.

Definition bit_op_concrete_bool (op : bit_op) (b1 b2 : bool) : bool :=
  match op with
  | BwOr => orb b1 b2
  | BwAnd => andb b1 b2
  | BwXor => xorb b1 b2
  end.

Definition bit_op_concrete_z (op : bit_op) (z1 z2 : Z) : Z :=
  match op with
  | BwOr => Z.lor z1 z2
  | BwAnd => Z.land z1 z2
  | BwXor => Z.lxor z1 z2
  end.

Definition bit_op_forward (op : bit_op) (b1 b2 : bit_val) : bit_val :=
  match op with
  | BwOr =>
      match b1, b2 with
      | BOn, _ | _, BOn => BOn
      | BOff, BOff => BOff
      | _, _ => BBoth
      end
  | BwAnd =>
      match b1, b2 with
      | BOff, _ | _, BOff => BOff
      | BOn, BOn => BOn
      | _, _ => BBoth
      end
  | BwXor =>
      match b1, b2 with
      | BOff, BOff | BOn, BOn => BOff
      | BOff, BOn | BOn, BOff => BOn
      | _, _ => BBoth
      end
  end.

(** Backward bit operator: given the other operand [other] and required result
    bit [res], constrains this operand's bit. *)
Definition bit_op_backward (op : bit_op) (other : bit_val) (res : bool) : bit_val :=
  match op, res with
  | BwOr, false => BOff
  | BwOr, true => match other with BOff => BOn | _ => BBoth end
  | BwAnd, true => BOn
  | BwAnd, false => match other with BOn => BOff | _ => BBoth end
  | BwXor, false => other
  | BwXor, true =>
      match other with
      | BOff => BOn
      | BOn => BOff
      | BBoth => BBoth
      end
  end.

Theorem bit_op_forward_sound : forall op b1 b2 v1 v2,
  gamma_bit b1 v1 -> gamma_bit b2 v2 ->
  gamma_bit (bit_op_forward op b1 b2) (bit_op_concrete_bool op v1 v2).
Proof.
  intros [] [] [] [] []; simpl; intros H1 H2; subst; try reflexivity; try exact I; discriminate.
Qed.

Theorem bit_op_backward_sound : forall op other v1 v2 res,
  gamma_bit other v2 ->
  bit_op_concrete_bool op v1 v2 = res ->
  gamma_bit (bit_op_backward op other res) v1.
Proof.
  intros [] [] [] [] []; simpl; intros H1 H2; subst;
    try reflexivity; try exact I; discriminate.
Qed.

Lemma bit_op_testbit : forall op z1 z2 i,
  0 <= i ->
  Z.testbit (bit_op_concrete_z op z1 z2) i =
  bit_op_concrete_bool op (Z.testbit z1 i) (Z.testbit z2 i).
Proof.
  intros [] z1 z2 i Hi; simpl.
  - apply Z.lor_spec.
  - apply Z.land_spec.
  - apply Z.lxor_spec.
Qed.

(** Bit mask: list of low-order bit_vals (LSB first) + repeating sign bit. *)
Record bit_mask : Type := mk_bit_mask {
  bm_low : list bit_val;
  bm_sign : bit_val
}.

Definition bm_get (bm : bit_mask) (i : Z) : bit_val :=
  if i <? 0 then BOff
  else nth (Z.to_nat i) (bm_low bm) (bm_sign bm).

Definition gamma_bit_mask (bm : bit_mask) (z : Z) : Prop :=
  forall i, 0 <= i -> gamma_bit (bm_get bm i) (Z.testbit z i).

Fixpoint bm_low_of_z_aux (z : Z) (idx : Z) (n : nat) : list bit_val :=
  match n with
  | O => []
  | S n' =>
      (if Z.testbit z idx then BOn else BOff) :: bm_low_of_z_aux z (idx + 1) n'
  end.

Definition bm_of_z (width : nat) (z : Z) : bit_mask :=
  mk_bit_mask (bm_low_of_z_aux z 0 width)
    (if z <? 0 then BOn else BOff).

Fixpoint bm_zip_low (op : bit_op) (s1 s2 : bit_val) (l1 l2 : list bit_val)
  : list bit_val :=
  match l1 with
  | [] => map (bit_op_forward op s1) l2
  | b1 :: r1 =>
      match l2 with
      | [] => map (fun b => bit_op_forward op b s2) (b1 :: r1)
      | b2 :: r2 => bit_op_forward op b1 b2 :: bm_zip_low op s1 s2 r1 r2
      end
  end.

Definition bm_forward (op : bit_op) (m1 m2 : bit_mask) : bit_mask :=
  mk_bit_mask
    (bm_zip_low op (bm_sign m1) (bm_sign m2) (bm_low m1) (bm_low m2))
    (bit_op_forward op (bm_sign m1) (bm_sign m2)).

Lemma bm_zip_low_nth : forall op s1 s2 l1 l2 k,
  nth k (bm_zip_low op s1 s2 l1 l2) (bit_op_forward op s1 s2) =
  bit_op_forward op (nth k l1 s1) (nth k l2 s2).
Proof.
  intros op s1 s2 l1.
  induction l1 as [| b1 r1 IH]; intros l2 k; simpl.
  - rewrite map_nth. destruct k; reflexivity.
  - destruct l2 as [| b2 r2]; simpl.
    + destruct k as [| k']; [reflexivity |].
      rewrite (map_nth (fun b => bit_op_forward op b s2) r1 s1 k'). reflexivity.
    + destruct k as [| k']; [reflexivity | apply IH].
Qed.

Theorem bm_forward_sound : forall op m1 m2 z1 z2,
  gamma_bit_mask m1 z1 ->
  gamma_bit_mask m2 z2 ->
  gamma_bit_mask (bm_forward op m1 m2) (bit_op_concrete_z op z1 z2).
Proof.
  intros op m1 m2 z1 z2 H1 H2 i Hi.
  unfold bm_get, bm_forward; simpl.
  replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hi).
  rewrite bm_zip_low_nth.
  rewrite bit_op_testbit by exact Hi.
  apply bit_op_forward_sound.
  - specialize (H1 i Hi). unfold bm_get in H1.
    replace (i <? 0) with false in H1 by (symmetry; apply Z.ltb_ge; exact Hi).
    exact H1.
  - specialize (H2 i Hi). unfold bm_get in H2.
    replace (i <? 0) with false in H2 by (symmetry; apply Z.ltb_ge; exact Hi).
    exact H2.
Qed.

(** Reconstruct exact modulo-2^k prefix from a bit_mask's definite low bits. *)
Fixpoint bm_const_prefix_aux (l : list bit_val) : Z * Z :=
  match l with
  | [] => (0, 1)
  | BOff :: rest =>
      let '(r, m) := bm_const_prefix_aux rest in (2 * r, 2 * m)
  | BOn :: rest =>
      let '(r, m) := bm_const_prefix_aux rest in (2 * r + 1, 2 * m)
  | BBoth :: _ => (0, 1)
  end.

Definition bm_to_rem_modu (bm : bit_mask) : Z * Z :=
  bm_const_prefix_aux (bm_low bm).

Lemma bm_const_prefix_aux_sound : forall l s z,
  (forall k, gamma_bit (nth k l s) (Z.testbit z (Z.of_nat k))) ->
  let '(r, m) := bm_const_prefix_aux l in
  0 < m /\ 0 <= r < m /\ z mod m = r.
Proof.
  induction l as [| b rest IH]; intros s z Hbits.
  - simpl. repeat split; try lia. apply Z.mod_1_r.
  - destruct b; unfold bm_const_prefix_aux; fold bm_const_prefix_aux.
    + assert (Hrest : forall k, gamma_bit (nth k rest s) (Z.testbit (Z.div2 z) (Z.of_nat k))).
      { intros k. rewrite Z.div2_div, Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (Hbits (S k)). }
      generalize (IH s (Z.div2 z) Hrest); clear IH.
      destruct (bm_const_prefix_aux rest) as [r m].
      intros [Hm [[Hr0 Hrm] Hmod]].
      assert (Hb0 : Z.testbit z 0 = false) by (exact (Hbits 0%nat)).
      assert (Hz : z = 2 * Z.div2 z).
      { rewrite Z.bit0_odd in Hb0.
        pose proof (Z.div_mod z 2 ltac:(lia)) as Hdm.
        rewrite Z.div2_div.
        assert (Hodd : Z.odd z = false) by exact Hb0.
        assert (Hz2 : z mod 2 = 0 \/ z mod 2 = 1) by (pose proof (Z.mod_pos_bound z 2 ltac:(lia)); lia).
        destruct Hz2 as [H0 | H1]; [lia |].
        exfalso.
        assert (Z.odd z = true).
        { rewrite Z.odd_spec. exists (z / 2). lia. }
        congruence. }
      split; [lia | split; [split; lia |]].
      rewrite Hz.
      assert (Hdm2 : Z.div2 z = m * (Z.div2 z / m) + r)
        by (pose proof (Z.div_mod (Z.div2 z) m ltac:(lia)); lia).
      rewrite Hdm2.
      replace (2 * (m * (Z.div2 z / m) + r))
        with (2 * r + (Z.div2 z / m) * (2 * m)) by lia.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. lia.
    + assert (Hrest : forall k, gamma_bit (nth k rest s) (Z.testbit (Z.div2 z) (Z.of_nat k))).
      { intros k. rewrite Z.div2_div, Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (Hbits (S k)). }
      generalize (IH s (Z.div2 z) Hrest); clear IH.
      destruct (bm_const_prefix_aux rest) as [r m].
      intros [Hm [[Hr0 Hrm] Hmod]].
      assert (Hb0 : Z.testbit z 0 = true) by (exact (Hbits 0%nat)).
      assert (Hz : z = 2 * Z.div2 z + 1).
      { rewrite Z.bit0_odd in Hb0.
        pose proof (Z.div_mod z 2 ltac:(lia)) as Hdm.
        rewrite Z.div2_div.
        assert (Hz2 : z mod 2 = 0 \/ z mod 2 = 1) by (pose proof (Z.mod_pos_bound z 2 ltac:(lia)); lia).
        destruct Hz2 as [H0 | H1]; [| lia].
        exfalso.
        assert (Z.odd z = false).
        { apply Bool.not_true_iff_false. rewrite Z.odd_spec. intros [q Hq]. lia. }
        congruence. }
      split; [lia | split; [split; lia |]].
      rewrite Hz.
      assert (Hdm2 : Z.div2 z = m * (Z.div2 z / m) + r).
      { pose proof (Z.div_mod (Z.div2 z) m ltac:(lia)). lia. }
      rewrite Hdm2.
      replace (2 * (m * (Z.div2 z / m) + r) + 1)
        with ((2 * r + 1) + (Z.div2 z / m) * (2 * m)) by lia.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. lia.
    + repeat split; try lia. apply Z.mod_1_r.
Qed.

Theorem bm_to_rem_modu_sound : forall bm z,
  gamma_bit_mask bm z ->
  let '(r, m) := bm_to_rem_modu bm in
  0 < m /\ 0 <= r < m /\ z mod m = r.
Proof.
  intros bm z Hbm. unfold bm_to_rem_modu.
  apply bm_const_prefix_aux_sound with (s := bm_sign bm).
  intros k. specialize (Hbm (Z.of_nat k) ltac:(lia)).
  unfold bm_get in Hbm.
  replace (Z.of_nat k <? 0) with false in Hbm by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id in Hbm. exact Hbm.
Qed.

(** Unsigned lower and upper bounds reconstructed from a non-negative bit_mask. *)
Fixpoint bm_min_unsigned (l : list bit_val) : Z :=
  match l with
  | [] => 0
  | BOn :: rest => 2 * bm_min_unsigned rest + 1
  | _ :: rest => 2 * bm_min_unsigned rest
  end.

Fixpoint bm_max_unsigned (l : list bit_val) : Z :=
  match l with
  | [] => 0
  | BOff :: rest => 2 * bm_max_unsigned rest
  | _ :: rest => 2 * bm_max_unsigned rest + 1
  end.

Lemma bm_unsigned_bounds_aux : forall l z,
  0 <= z ->
  (forall k, gamma_bit (nth k l BOff) (Z.testbit z (Z.of_nat k))) ->
  bm_min_unsigned l <= z <= bm_max_unsigned l.
Proof.
  induction l as [| b rest IH]; intros z Hz Hbits.
  - simpl. assert (Hz0 : z = 0).
    { apply Z.bits_inj'. intros i Hi.
      rewrite Z.bits_0.
      specialize (Hbits (Z.to_nat i)).
      rewrite nth_overflow in Hbits by (simpl; lia).
      rewrite Z2Nat.id in Hbits by exact Hi.
      exact Hbits. }
    lia.
  - assert (Hdiv_nonneg : 0 <= Z.div2 z) by (rewrite Z.div2_div; apply Z.div_pos; lia).
    assert (Hrest : forall k, gamma_bit (nth k rest BOff) (Z.testbit (Z.div2 z) (Z.of_nat k))).
    { intros k. rewrite Z.div2_div, Z.div2_bits by lia.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
      exact (Hbits (S k)). }
    specialize (IH (Z.div2 z) Hdiv_nonneg Hrest).
    assert (Hdm : z = 2 * Z.div2 z + (if Z.testbit z 0 then 1 else 0)).
    { rewrite Z.div2_div, Z.bit0_odd.
      pose proof (Z.div_mod z 2 ltac:(lia)) as Hq.
      pose proof (Z.mod_pos_bound z 2 ltac:(lia)) as Hr.
      destruct (Z.odd z) eqn:Hodd.
      - rewrite Z.odd_spec in Hodd. destruct Hodd as [q Hq2]. lia.
      - assert (z mod 2 = 0 \/ z mod 2 = 1) by lia.
        destruct H as [H0 | H1]; [lia |].
        exfalso. assert (Z.odd z = true) by (rewrite Z.odd_spec; exists (z / 2); lia).
        congruence. }
    specialize (Hbits 0%nat). simpl in Hbits.
    destruct b; unfold bm_min_unsigned, bm_max_unsigned;
      fold bm_min_unsigned bm_max_unsigned.
    + rewrite Hbits in Hdm. lia.
    + rewrite Hbits in Hdm. lia.
    + destruct (Z.testbit z 0); lia.
Qed.

Theorem bm_unsigned_bounds_sound : forall bm z,
  bm_sign bm = BOff ->
  0 <= z ->
  gamma_bit_mask bm z ->
  bm_min_unsigned (bm_low bm) <= z <= bm_max_unsigned (bm_low bm).
Proof.
  intros bm z Hsign Hz Hbm.
  apply bm_unsigned_bounds_aux; [exact Hz |].
  intros k. specialize (Hbm (Z.of_nat k) ltac:(lia)).
  unfold bm_get in Hbm.
  replace (Z.of_nat k <? 0) with false in Hbm by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, Hsign in Hbm. exact Hbm.
Qed.

(** ========================================================================= *)
(** Section 6b: EG-1 (#430), EG-2 (#431), EG-3 (#432), EG-4 (#433) Models     *)
(** ========================================================================= *)

(** EG-1 (#430, base.ml:160-171): [Base.alignof] on [Absolute { start }]. *)
Definition buggy_base_alignof_abs (start_bits : Z) : Z :=
  if start_bits <=? 0 then 1 else start_bits.

Definition fixed_base_alignof_abs (start_bits : Z) : Z :=
  if (start_bits <=? 0) || negb ((start_bits mod 8) =? 0) then 1
  else
    let byte_start := start_bits / 8 in
    if byte_start <=? 0 then 1 else byte_start.

Theorem fixed_base_alignof_abs_sound : forall start_bits,
  0 < start_bits -> start_bits mod 8 = 0 ->
  let al := fixed_base_alignof_abs start_bits in
  0 < al /\ (start_bits / 8) mod al = 0 /\ al = start_bits / 8.
Proof.
  intros start_bits Hpos Hmod8.
  unfold fixed_base_alignof_abs.
  replace (start_bits <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hpos).
  rewrite Hmod8, Z.eqb_refl; simpl.
  assert (Hbpos : 0 < start_bits / 8).
  { pose proof (Z.div_mod start_bits 8 ltac:(lia)). lia. }
  replace (start_bits / 8 <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hbpos).
  split; [exact Hbpos | split; [apply Z.mod_same; lia | reflexivity]].
Qed.

(** EG-2 (#431, base.ml:303-322): buggy [final_empty_struct] omits recursion
    on trailing struct fields and treats unions identically to structs. *)
Fixpoint buggy_final_empty_struct_last (fs : ctype_fields) : bool :=
  match fs with
  | CTFNil => true
  | CTFCons f CTFNil => ctype_shape_bits f =? 0
  | CTFCons _ rest => buggy_final_empty_struct_last rest
  end.

Fixpoint buggy_final_empty_struct (t : ctype_shape) : bool :=
  match t with
  | TScalar _ => false
  | TArrayShape elem _ => buggy_final_empty_struct elem
  | TStructShape fs | TUnionShape fs => buggy_final_empty_struct_last fs
  end.

Theorem fixed_final_empty_struct_union_nonempty_false : forall fs,
  0 < ctype_fields_max fs ->
  final_empty_struct_exact (TUnionShape fs) = false.
Proof.
  intros fs Hpos. simpl. apply Z.eqb_neq. lia.
Qed.

Theorem fixed_final_empty_struct_nested_struct_true : forall f1 f2,
  final_empty_struct_exact f2 = true ->
  final_empty_struct_exact (TStructShape (CTFCons f1 (CTFCons f2 CTFNil))) = true.
Proof.
  intros f1 f2 H2. simpl. rewrite H2, orb_true_r. reflexivity.
Qed.

(** EG-3 (#432, addresses.ml:377-401): adjacent absolute range boundary. *)
Definition buggy_convert_abs_targets (abs : list abs_range) (addr : Z)
  : list (CvalTypes.base_id * Z) :=
  flat_map (fun r =>
    let ofs := addr - ar_start r in
    if (0 <=? ofs) && (ofs <=? ar_size r) then [(ar_base r, ofs)] else []) abs.

Definition fixed_convert_abs_targets (abs : list abs_range) (addr : Z)
  : list (CvalTypes.base_id * Z) :=
  let interior :=
    flat_map (fun r =>
      let ofs := addr - ar_start r in
      if (0 <=? ofs) && (ofs <? ar_size r) then [(ar_base r, ofs)] else []) abs in
  match interior with
  | _ :: _ => interior
  | [] =>
      flat_map (fun r =>
        let ofs := addr - ar_start r in
        if ofs =? ar_size r then [(ar_base r, ofs)] else []) abs
  end.

Theorem fixed_convert_abs_targets_strict_interior_sound : forall abs addr b ofs,
  In (b, ofs) (fixed_convert_abs_targets abs addr) ->
  (exists r, In r abs /\ ar_start r <= addr < ar_start r + ar_size r) ->
  exists r, In r abs /\ ar_base r = b /\ ofs = addr - ar_start r /\ 0 <= ofs < ar_size r.
Proof.
  intros abs addr b ofs Hin [r0 [Hr0 Hrng0]].
  unfold fixed_convert_abs_targets in Hin.
  set (interior := flat_map (fun r =>
    let o := addr - ar_start r in
    if (0 <=? o) && (o <? ar_size r) then [(ar_base r, o)] else []) abs) in *.
  assert (Hnonempty : interior <> []).
  { intros Hemp.
    assert (Hin0 : In (ar_base r0, addr - ar_start r0) interior).
    { unfold interior. apply in_flat_map. exists r0. split; [exact Hr0 |].
      replace (0 <=? addr - ar_start r0) with true by (symmetry; apply Z.leb_le; lia).
      replace (addr - ar_start r0 <? ar_size r0) with true by (symmetry; apply Z.ltb_lt; lia).
      left; reflexivity. }
    rewrite Hemp in Hin0. contradiction. }
  destruct interior as [| x xs] eqn:Hint; [contradiction |].
  assert (Hin_i : In (b, ofs) (x :: xs)) by exact Hin.
  rewrite <- Hint in Hin_i. unfold interior in Hin_i.
  apply in_flat_map in Hin_i. destruct Hin_i as [r [Hr Hcond]].
  destruct ((0 <=? addr - ar_start r) && (addr - ar_start r <? ar_size r)) eqn:Hc;
    [| contradiction].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hc.
  destruct Hcond as [Heq | []]. inversion Heq; subst.
  exists r. repeat split; try assumption; lia.
Qed.

(** EG-4 (#433, int_set.ml:594-615,647-655): [complement_under] and [scale]. *)
Definition buggy_int_set_complement_under (mn mx : Z) (s : CvalTypes.int_set)
  : option (Z * Z) :=
  match s with
  | [] => if mn <=? mx then Some (mn, mx) else None
  | x :: _ =>
      if mn <? x then Some (mn, x - 1)
      else if x <? mx then Some (x + 1, mx)
      else None
  end.

Definition fixed_int_set_complement_under (mn mx : Z) (s : CvalTypes.int_set)
  : option (Z * Z) :=
  if mx <? mn then None
  else
    let clamped := filter (fun x => (mn <=? x) && (x <=? mx)) s in
    match clamped with
    | [] => Some (mn, mx)
    | x :: _ =>
        if mn <? x then Some (mn, x - 1)
        else None
    end.

Theorem fixed_int_set_complement_under_sound : forall mn mx s lo hi z,
  CvalTypes.sorted_strict s ->
  fixed_int_set_complement_under mn mx s = Some (lo, hi) ->
  lo <= z <= hi ->
  mn <= z <= mx /\ ~ In z s.
Proof.
  intros mn mx s lo hi z Hsort Hres Hz.
  unfold fixed_int_set_complement_under in Hres.
  destruct (mx <? mn) eqn:Hlt; [discriminate |].
  rewrite Z.ltb_ge in Hlt.
  destruct (filter (fun x => (mn <=? x) && (x <=? mx)) s) as [| x xs] eqn:Hfil.
  - inversion Hres; subst lo hi. split; [exact Hz |].
    intros Hin.
    assert (Hinf : In z (filter (fun y => (mn <=? y) && (y <=? mx)) s)).
    { apply filter_In. split; [exact Hin |].
      rewrite andb_true_iff, Z.leb_le, Z.leb_le. exact Hz. }
    rewrite Hfil in Hinf. contradiction.
  - destruct (mn <? x) eqn:Hmnx; [| discriminate].
    rewrite Z.ltb_lt in Hmnx. inversion Hres; subst lo hi.
    assert (Hinx : In x (filter (fun y => (mn <=? y) && (y <=? mx)) s))
      by (rewrite Hfil; left; reflexivity).
    apply filter_In in Hinx. destruct Hinx as [_ Hxrng].
    rewrite andb_true_iff, Z.leb_le, Z.leb_le in Hxrng.
    split; [lia |].
    intros Hin.
    assert (Hinz : In z (filter (fun y => (mn <=? y) && (y <=? mx)) s)).
    { apply filter_In. split; [exact Hin |].
      rewrite andb_true_iff, Z.leb_le, Z.leb_le. lia. }
    assert (Hfs : CvalTypes.sorted_strict (x :: xs)).
    { rewrite <- Hfil. apply IntSet.sorted_strict_filter. exact Hsort. }
    rewrite Hfil in Hinz. destruct Hinz as [Heq | Hinxs]; [lia |].
    pose proof (CvalTypes.sorted_strict_hd_lt x xs z Hfs Hinxs). lia.
Qed.

Definition buggy_int_set_scale (f : Z) (s : CvalTypes.int_set) : CvalTypes.int_set :=
  if 0 <=? f then map (fun x => f * x) s
  else rev (map (fun x => f * x) s).

Definition fixed_int_set_scale (f : Z) (s : CvalTypes.int_set) : CvalTypes.int_set :=
  match s with
  | [] => []
  | _ :: _ =>
      if f =? 0 then [0]
      else if 0 <? f then map (fun x => f * x) s
      else rev (map (fun x => f * x) s)
  end.

Lemma sorted_strict_rev_lt : forall l,
  (forall a b l1 l2, l = l1 ++ a :: b :: l2 -> b < a) ->
  CvalTypes.sorted_strict (rev l).
Proof.
  induction l as [| x xs IH]; intros Hdec; simpl; [exact I |].
  assert (Hxs : CvalTypes.sorted_strict (rev xs)).
  { apply IH. intros a b l1 l2 Heq. apply (Hdec a b (x :: l1) l2).
    simpl. f_equal. exact Heq. }
  assert (Hall : forall y, In y (rev xs) -> y < x).
  { intros y Hy. apply in_rev in Hy.
    clear IH Hxs. revert x Hdec. induction xs as [| z zs IHz]; intros x Hdec; simpl in *; [contradiction |].
    destruct Hy as [<- | Hy'].
    - apply (Hdec x z [] zs). reflexivity.
    - assert (Hzx : z < x) by (apply (Hdec x z [] zs); reflexivity).
      assert (Hyz : y < z).
      { apply (IHz Hy' z). intros a b l1 l2 Heq.
        apply (Hdec a b (x :: l1) l2). simpl. f_equal. exact Heq. }
      lia. }
  clear IH Hdec. induction (rev xs) as [| a r IHr]; simpl in *; [exact I |].
  apply IntSet.sorted_strict_cons_iff in Hxs. destruct Hxs as [Hr Hlt].
  apply IntSet.sorted_strict_cons_iff. split.
  - apply IHr; [exact Hr | intros y Hy; apply Hall; right; exact Hy].
  - intros z Hz. apply in_app_iff in Hz. destruct Hz as [Hz | [<- | []]].
    + apply Hlt. exact Hz.
    + apply Hall. left; reflexivity.
Qed.

Theorem fixed_int_set_scale_sorted : forall f s,
  CvalTypes.sorted_strict s ->
  CvalTypes.sorted_strict (fixed_int_set_scale f s).
Proof.
  intros f [| x0 xs0] Hsort; [simpl; exact I |].
  unfold fixed_int_set_scale.
  destruct (Z.eqb_spec f 0) as [-> | Hne]; [simpl; exact I |].
  destruct (Z.ltb_spec 0 f) as [Hpos | Hnonpos].
  - clear Hne. revert x0 Hsort. induction xs0 as [| y ys IH]; intros x0 Hsort; simpl in *; [exact I |].
    destruct Hsort as [Hlt Hrest]. split; [nia | apply IH; exact Hrest].
  - apply sorted_strict_rev_lt.
    assert (Hneg : f < 0) by lia.
    set (l := x0 :: xs0) in *. clearbody l. clear Hne Hnonpos.
    intros a b l1 l2 Heq.
    assert (Hmap_app : forall (g : Z -> Z) m m1 m2 u v,
      map g m = m1 ++ u :: v :: m2 ->
      exists p1 p2 u0 v0, m = p1 ++ u0 :: v0 :: p2 /\ g u0 = u /\ g v0 = v).
    { clear. intros g m. induction m as [| h t IH]; intros [| m1h m1t] m2 u v H; simpl in *; try discriminate.
      - destruct t as [| h2 t2]; simpl in *; try discriminate.
        inversion H; subst. exists [], t2, h, h2. auto.
      - inversion H; subst. destruct (IH m1t m2 u v ltac:(assumption)) as [p1 [p2 [u0 [v0 [Hm [Hu Hv]]]]]].
        exists (h :: p1), p2, u0, v0. simpl. rewrite Hm. auto. }
    destruct (Hmap_app (fun x => f * x) l l1 l2 a b Heq) as [p1 [p2 [u0 [v0 [Hl [<- <-]]]]]].
    assert (Huv : u0 < v0).
    { clear Heq Hmap_app Hneg. revert l Hsort Hl. induction p1 as [| ph pt IHp]; intros l Hsort Hl; simpl in *.
      - subst l. simpl in Hsort. exact (proj1 Hsort).
      - subst l. apply (IHp (pt ++ u0 :: v0 :: p2)); [eapply CvalTypes.sorted_strict_tail; eauto | reflexivity]. }
    nia.
Qed.

Theorem fixed_int_set_scale_sound : forall f s z,
  In z (fixed_int_set_scale f s) <-> exists x, In x s /\ z = f * x.
Proof.
  intros f [| x0 xs0] z; [simpl; split; [contradiction | intros [x [[] _]]] |].
  unfold fixed_int_set_scale.
  destruct (Z.eqb_spec f 0) as [-> | Hne].
  - simpl. split.
    + intros [<- | []]. exists x0. split; [left; reflexivity | lia].
    + intros [x [_ ->]]. left; lia.
  - destruct (0 <? f).
    + rewrite in_map_iff. split; intros [x [H1 H2]]; exists x; split; auto.
    + rewrite <- in_rev, in_map_iff. split; intros [x [H1 H2]]; exists x; split; auto.
Qed.

(** ========================================================================= *)
(** Section 7: Clean API Exports for EvaGapApi.v                              *)
(** ========================================================================= *)

Definition api_base_alignof_abs (start_bits : Z) : Z :=
  fixed_base_alignof_abs start_bits.

Definition api_convert_abs_targets (abs : list abs_range) (addr : Z)
  : list (CvalTypes.base_id * Z) :=
  fixed_convert_abs_targets abs addr.

Definition api_int_set_complement_under (mn mx : Z) (s : CvalTypes.int_set)
  : option (Z * Z) :=
  fixed_int_set_complement_under mn mx s.

Definition api_int_set_scale (f : Z) (s : CvalTypes.int_set) : CvalTypes.int_set :=
  fixed_int_set_scale f s.

Definition api_pmem_cell_join (sc : Z) (c1 c2 : pmem_cell) : pmem_cell :=
  pmem_cell_join sc c1 c2.

Definition api_pmem_cell_narrow (c1 c2 : pmem_cell) : pmem_cell :=
  pmem_cell_narrow c1 c2.

Definition api_pmem_cell_is_included (c1 c2 : pmem_cell) : bool :=
  pmem_cell_is_included c1 c2.

Definition api_pmem_read (sc : Z) (b : CvalTypes.base_id) (ofs : Z)
  (st : pmem_state) : pmem_cell :=
  pmem_read sc b ofs st.

Definition api_pmem_write (b : CvalTypes.base_id) (lo hi : Z)
  (c : pmem_cell) (st : pmem_state) : pmem_state :=
  pmem_write b lo hi c st.

Definition api_gm_join (g1 g2 : garbled_mix) : garbled_mix :=
  gm_join g1 g2.

Definition api_gm_narrow (g1 g2 : garbled_mix) : garbled_mix :=
  gm_narrow g1 g2.

Definition api_gm_is_included (g1 g2 : garbled_mix) : bool :=
  gm_is_included g1 g2.

Definition api_ptr_is_aligned (align : Z) (cv : CvalTypes.cval) : bool :=
  ptr_is_aligned align cv.

Definition api_ival_assume_aligned (sc align : Z) (iv : CvalTypes.ival)
  : CvalTypes.ival :=
  ival_assume_aligned sc align iv.

Definition api_bits_convert_absolute (sc : Z) (abs : list abs_range)
  (loc : CvalTypes.cval) : CvalTypes.cval :=
  bits_convert_absolute_addresses sc abs loc.

Definition api_bits_remove_absolute (sc : Z) (abs : list abs_range)
  (loc : CvalTypes.cval) : CvalTypes.cval :=
  bits_remove_absolute_addresses sc abs loc.

Definition api_final_empty_struct (t : ctype_shape) : bool :=
  final_empty_struct_exact t.

Definition api_valid_offset (ends_empty : bool) (val : base_validity_ext)
  (a : access_kind) (ofs : Z) : bool :=
  valid_offset_bool ends_empty val a ofs.

Definition api_int_set_periodic (sc from period count : Z) : CvalTypes.int_set :=
  int_set_inject_periodic sc from period count.

Definition api_int_set_fuse (s : CvalTypes.int_set) : list (Z * Z) :=
  int_set_fuse_intervals s.

Definition api_bm_forward (op : bit_op) (m1 m2 : bit_mask) : bit_mask :=
  bm_forward op m1 m2.

Definition api_bm_to_rem_modu (bm : bit_mask) : Z * Z :=
  bm_to_rem_modu bm.
