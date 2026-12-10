(** * WgMemFrontier: WP Memory Frontiers (Caveat, Dynamic malloc/free, Region Layout)

    Formalization of Area 4 memory-model frontiers of Frama-C 35.0~~dev:
    - Section 1: [Caveat] memory hypotheses beyond [Typed+ref]
      ([plugins/wp/src/MemoryContext.ml]): variable partitioning into
      globals, context, nullable, to_heap, and by_addr zones, plus separation
      and validity preservation theorems.
    - Section 2: Dynamic [malloc]/[free] deallocation liveness
      ([plugins/wp/src/MemTyped.ml] allocation table + region classes,
      ACSL [\fresh], [\allocable], [\freeable], [\dangling], double-free and
      non-heap free rejection).
    - Section 3: Full [Region] [Compound] range / gcd-sized cell / access-flag
      layout ([plugins/region/src/{ranges,memory,access,domain,store}.ml]):
      sorted non-overlapping range maps, [Ranges.merge] coverage, [Z.gcd] cell
      sizing divisibility, strict sub-range invariant, and access-flag join
      semilattice.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Caveat memory hypotheses (MemoryContext.ml)                    *)
(* ========================================================================= *)

Inductive mc_validity : Type :=
  | MCValid
  | MCNullable.

Inductive mc_param : Type :=
  | MCNotUsed
  | MCByAddr
  | MCByValue
  | MCByShift
  | MCByRef
  | MCInContext : mc_validity -> mc_param
  | MCInArray : mc_validity -> mc_param.

Inductive mc_zone : Type :=
  | ZVar : nat -> Z -> mc_zone   (* &x of byte size sz *)
  | ZPtr : nat -> Z -> mc_zone   (* p  pointing to byte size sz *)
  | ZArr : nat -> mc_zone.       (* p+(..) unbounded array slice *)

Record mc_var_info : Type := mkmcvar {
  mv_id : nat;
  mv_size : Z;
  mv_ghost : bool;
  mv_fun : bool;
  mv_glob : bool;
  mv_static : bool;
  mv_addrof : bool;
  mv_formal : bool;
  mv_ptr : bool;
  mv_arr : bool;
}.

Record mc_partition : Type := mkmcpart {
  mc_globals : list mc_zone;
  mc_to_heap : list mc_zone;
  mc_context : list mc_zone;
  mc_nullable : list mc_zone;
  mc_by_addr : list mc_zone;
}.

Definition mc_empty : mc_partition :=
  mkmcpart [] [] [] [] [].

(** Faithful model of [MemoryContext.set] ([MemoryContext.ml:62-91]). *)
Definition mc_set (x : mc_var_info) (p : mc_param) (w : mc_partition) : mc_partition :=
  match p with
  | MCNotUsed => w
  | MCByAddr =>
      mkmcpart (mc_globals w) (mc_to_heap w) (mc_context w) (mc_nullable w)
        (ZVar (mv_id x) (mv_size x) :: mc_by_addr w)
  | MCByRef =>
      if mv_fun x then w
      else mkmcpart (mc_globals w) (mc_to_heap w)
             (ZPtr (mv_id x) (mv_size x) :: mc_context w) (mc_nullable w) (mc_by_addr w)
  | MCInContext MCValid =>
      if mv_fun x then w
      else mkmcpart (mc_globals w) (mc_to_heap w)
             (ZPtr (mv_id x) (mv_size x) :: mc_context w) (mc_nullable w) (mc_by_addr w)
  | MCInContext MCNullable =>
      if mv_fun x then w
      else mkmcpart (mc_globals w) (mc_to_heap w) (mc_context w)
             (ZPtr (mv_id x) (mv_size x) :: mc_nullable w) (mc_by_addr w)
  | MCInArray MCValid =>
      if mv_fun x then w
      else mkmcpart (mc_globals w) (mc_to_heap w)
             (ZArr (mv_id x) :: mc_context w) (mc_nullable w) (mc_by_addr w)
  | MCInArray MCNullable =>
      if mv_fun x then w
      else mkmcpart (mc_globals w) (mc_to_heap w) (mc_context w)
             (ZArr (mv_id x) :: mc_nullable w) (mc_by_addr w)
  | MCByValue | MCByShift =>
      if mv_ghost x || mv_fun x then w
      else if mv_glob x && (negb (mv_static x) || mv_addrof x) then
        let z := if mv_arr x then ZArr (mv_id x) else ZVar (mv_id x) (mv_size x) in
        mkmcpart (z :: mc_globals w) (mc_to_heap w) (mc_context w) (mc_nullable w) (mc_by_addr w)
      else if mv_formal x && mv_ptr x then
        let z := match p with MCByShift => ZArr (mv_id x) | _ => ZPtr (mv_id x) (mv_size x) end in
        mkmcpart (mc_globals w) (z :: mc_to_heap w) (mc_context w) (mc_nullable w) (mc_by_addr w)
      else w
  end.

Definition zone_vid (z : mc_zone) : nat :=
  match z with ZVar v _ | ZPtr v _ | ZArr v => v end.

(** Concrete interpretation of a zone in a memory state [(base_of, off_of, alloc)]:
    [base_of vid = 0] denotes [NULL]. *)
Definition zone_in_loc (base_of off_of : nat -> Z) (z : mc_zone) (b off : Z) : Prop :=
  let bz := base_of (zone_vid z) in
  let oz := off_of (zone_vid z) in
  bz <> 0 /\ b = bz /\
  match z with
  | ZVar _ sz | ZPtr _ sz => oz <= off < oz + sz
  | ZArr _ => True
  end.

Definition zone_sep (base_of off_of : nat -> Z) (z1 z2 : mc_zone) : Prop :=
  forall b off, ~ (zone_in_loc base_of off_of z1 b off /\ zone_in_loc base_of off_of z2 b off).

Definition zone_valid (base_of off_of alloc : nat -> Z) (alloc_b : Z -> Z) (z : mc_zone) : Prop :=
  let bz := base_of (zone_vid z) in
  let oz := off_of (zone_vid z) in
  bz <> 0 /\
  match z with
  | ZVar _ sz | ZPtr _ sz => 0 <= oz /\ 0 < sz /\ oz + sz <= alloc_b bz
  | ZArr _ => 0 < alloc_b bz
  end.

Definition zone_valid_or_null (base_of off_of : nat -> Z) (alloc_b : Z -> Z) (z : mc_zone) : Prop :=
  base_of (zone_vid z) = 0 \/ zone_valid base_of off_of base_of alloc_b z.

(** [MemoryContext.clauses_of_partition] ([MemoryContext.ml:255-358]):
    Separation and validity hypotheses generated for a [Caveat] partition. *)
Definition caveat_hyps_hold
    (base_of off_of : nat -> Z) (alloc_b : Z -> Z) (pt : mc_partition) : Prop :=
  let core := mc_globals pt ++ mc_context pt in
  (* 1. All context zones are valid *)
  (forall z, In z (mc_context pt) -> zone_valid base_of off_of base_of alloc_b z) /\
  (* 2. All nullable zones are valid or NULL *)
  (forall z, In z (mc_nullable pt) -> zone_valid_or_null base_of off_of alloc_b z) /\
  (* 3. Globals and context zones are pairwise separated (for distinct list entries) *)
  (forall z1 z2, In z1 (mc_globals pt) -> In z2 (mc_context pt) ->
     zone_sep base_of off_of z1 z2) /\
  (* 4. Non-null nullable zones are separated from globals and context *)
  (forall zn zc, In zn (mc_nullable pt) -> In zc core ->
     base_of (zone_vid zn) <> 0 -> zone_sep base_of off_of zn zc) /\
  (* 5. Heap pointer zones are separated from globals and context *)
  (forall zh zc, In zh (mc_to_heap pt) -> In zc core ->
     zone_sep base_of off_of zh zc).

Theorem caveat_context_sep_globals : forall base_of off_of alloc_b pt zg zc b off,
  caveat_hyps_hold base_of off_of alloc_b pt ->
  In zg (mc_globals pt) ->
  In zc (mc_context pt) ->
  zone_in_loc base_of off_of zc b off ->
  ~ zone_in_loc base_of off_of zg b off.
Proof.
  intros base_of off_of alloc_b pt zg zc b off (_ & _ & Hgc & _ & _) Hg Hc Hinc Hing.
  exact (Hgc zg zc Hg Hc b off (conj Hing Hinc)).
Qed.

Theorem caveat_nullable_sep_core : forall base_of off_of alloc_b pt zn zc b off,
  caveat_hyps_hold base_of off_of alloc_b pt ->
  In zn (mc_nullable pt) ->
  In zc (mc_globals pt ++ mc_context pt) ->
  zone_in_loc base_of off_of zn b off ->
  ~ zone_in_loc base_of off_of zc b off.
Proof.
  intros base_of off_of alloc_b pt zn zc b off (_ & _ & _ & Hnc & _) Hn Hc Hinn Hinc.
  destruct Hinn as [Hnz [Hb Hoff]].
  exact (Hnc zn zc Hn Hc Hnz b off (conj (conj Hnz (conj Hb Hoff)) Hinc)).
Qed.

Theorem caveat_heap_sep_core : forall base_of off_of alloc_b pt zh zc b off,
  caveat_hyps_hold base_of off_of alloc_b pt ->
  In zh (mc_to_heap pt) ->
  In zc (mc_globals pt ++ mc_context pt) ->
  zone_in_loc base_of off_of zh b off ->
  ~ zone_in_loc base_of off_of zc b off.
Proof.
  intros base_of off_of alloc_b pt zh zc b off (_ & _ & _ & _ & Hhc) Hh Hc Hinh Hinc.
  exact (Hhc zh zc Hh Hc b off (conj Hinh Hinc)).
Qed.

(** Computable separation checker on concrete intervals [(base, off, len)]. *)
Definition interval_sep_b (a b : Z * Z * Z) : bool :=
  let '(ba, oa, la) := a in
  let '(bb, ob, lb) := b in
  negb (Z.eqb ba bb) || Z.leb (oa + la) ob || Z.leb (ob + lb) oa.

Fixpoint check_pairwise_sep_b (xs : list (Z * Z * Z)) : bool :=
  match xs with
  | [] => true
  | x :: rest => forallb (interval_sep_b x) rest && check_pairwise_sep_b rest
  end.

Lemma interval_sep_b_spec : forall ba oa la bb ob lb,
  interval_sep_b (ba, oa, la) (bb, ob, lb) = true ->
  forall b off,
    ~ ((b = ba /\ oa <= off < oa + la) /\ (b = bb /\ ob <= off < ob + lb)).
Proof.
  intros ba oa la bb ob lb H b off [[-> Ha] [Hb Hbb]].
  unfold interval_sep_b in H.
  apply orb_true_iff in H. destruct H as [H12 | H3].
  - apply orb_true_iff in H12. destruct H12 as [H1 | H2].
    + apply negb_true_iff in H1. apply Z.eqb_neq in H1. lia.
    + apply Z.leb_le in H2. lia.
  - apply Z.leb_le in H3. lia.
Qed.

Theorem check_pairwise_sep_sound : forall xs a b,
  check_pairwise_sep_b xs = true ->
  forall i j, (i < j)%nat ->
  nth_error xs i = Some a ->
  nth_error xs j = Some b ->
  interval_sep_b a b = true.
Proof.
  induction xs as [|x rest IH]; intros a b Hchk i j Hij Hi Hj; simpl in *.
  - destruct i; discriminate.
  - apply andb_true_iff in Hchk. destruct Hchk as [Hall Hrest].
    destruct i as [|i'], j as [|j']; try lia.
    + simpl in Hi, Hj. injection Hi as <-.
      rewrite forallb_forall in Hall. apply Hall.
      exact (nth_error_In rest j' Hj).
    + simpl in Hi, Hj. apply (IH a b Hrest i' j' ltac:(lia) Hi Hj).
Qed.

(** #422 ([MemoryContext.ml:284-290]): [main_separation] when [nullable] is
    non-empty.
    - Upstream drops the unguarded [separated(globals, context)] clause when
      [nullable <> []], emitting only [n != NULL -> separated(n, globals, context)].
      When [n = NULL], the guarded clause is vacuously true, so aliasing between
      [globals] and [context] is never rejected!
    - Fixed ALWAYS checks unguarded pairwise separation of [globals ++ context]
      in addition to the guarded nullable separation clauses. *)
Definition caveat_main_sep_fixed
    (core : list (Z * Z * Z)) (nullables : list (Z * Z * Z)) : bool :=
  check_pairwise_sep_b core &&
  forallb (fun '(bn, on, ln) =>
    if Z.eqb bn 0 then true
    else forallb (interval_sep_b (bn, on, ln)) core) nullables &&
  check_pairwise_sep_b (filter (fun '(bn, _, _) => negb (Z.eqb bn 0)) nullables).

Definition caveat_main_sep_upstream
    (core : list (Z * Z * Z)) (nullables : list (Z * Z * Z)) : bool :=
  match nullables with
  | [] => check_pairwise_sep_b core
  | _ =>
      forallb (fun '(bn, on, ln) =>
        if Z.eqb bn 0 then true
        else check_pairwise_sep_b ((bn, on, ln) :: core)) nullables &&
      check_pairwise_sep_b (filter (fun '(bn, _, _) => negb (Z.eqb bn 0)) nullables)
  end.

Theorem caveat_main_sep_fixed_sound : forall core nullables a b i j,
  caveat_main_sep_fixed core nullables = true ->
  (i < j)%nat ->
  nth_error core i = Some a ->
  nth_error core j = Some b ->
  interval_sep_b a b = true.
Proof.
  intros core nullables a b i j H Hij Hi Hj.
  unfold caveat_main_sep_fixed in H.
  apply andb_true_iff in H; destruct H as [H12 _].
  apply andb_true_iff in H12; destruct H12 as [Hcore _].
  exact (check_pairwise_sep_sound core a b Hcore i j Hij Hi Hj).
Qed.

(* ========================================================================= *)
(* Section 2: Dynamic malloc / free liveness (MemTyped.ml)                   *)
(* ========================================================================= *)

(** Allocation table [dh_alloc : Z -> Z] ([MemTyped.ml:72-95]):
    - [0]: free / unallocated;
    - [> 0]: allocated read-write of size [s];
    - [< 0]: allocated read-only of size [-s].
    Region classes [dh_region : Z -> Z]:
    - [< 0]: string literals;
    - [= 0]: globals;
    - [= 1]: formals;
    - [= 2]: locals;
    - [> 2]: dynamically allocated heap bases ([malloc]). *)
Record dheap : Type := mkdheap {
  dh_alloc : Z -> Z;
  dh_region : Z -> Z;
  dh_mem : Z -> Z -> Z;
  dh_next : Z;
}.

Definition dh_wf (h : dheap) : Prop :=
  dh_next h > 2 /\
  dh_alloc h 0 = 0 /\
  (forall b, b >= dh_next h -> dh_alloc h b = 0) /\
  (forall b, dh_alloc h b <> 0 -> b <> 0 /\ b < dh_next h).

Definition is_valid_rw (h : dheap) (b off len : Z) : Prop :=
  b <> 0 /\ 0 <= off /\ 0 <= len /\ off + len <= dh_alloc h b.

Definition is_allocable (h : dheap) (b : Z) : Prop :=
  b > 0 /\ dh_region h b > 2 /\ dh_alloc h b = 0.

Definition is_freeable (h : dheap) (b : Z) : Prop :=
  b > 0 /\ dh_region h b > 2 /\ dh_alloc h b > 0.

Definition is_fresh (h1 h2 : dheap) (b len : Z) : Prop :=
  b > 0 /\ 0 <= len /\ dh_alloc h1 b = 0 /\ dh_alloc h2 b >= len.

Definition is_dangling (h : dheap) (b : Z) : Prop :=
  b > 0 /\ dh_alloc h b = 0.

Definition is_freeable_b (h : dheap) (b : Z) : bool :=
  Z.ltb 0 b && Z.ltb 2 (dh_region h b) && Z.ltb 0 (dh_alloc h b).

Definition is_valid_rw_b (h : dheap) (b off len : Z) : bool :=
  negb (Z.eqb b 0) && Z.leb 0 off && Z.leb 0 len && Z.leb (off + len) (dh_alloc h b).

Definition dh_malloc (h : dheap) (sz : Z) : option (dheap * Z) :=
  if Z.ltb 0 sz then
    let b := dh_next h in
    let alloc' := fun x => if Z.eqb x b then sz else dh_alloc h x in
    let reg' := fun x => if Z.eqb x b then b else dh_region h x in
    Some (mkdheap alloc' reg' (dh_mem h) (b + 1), b)
  else None.

Definition dh_free (h : dheap) (b : Z) : option dheap :=
  if is_freeable_b h b then
    let alloc' := fun x => if Z.eqb x b then 0 else dh_alloc h x in
    Some (mkdheap alloc' (dh_region h) (dh_mem h) (dh_next h))
  else None.

Definition dh_store (h : dheap) (b off v : Z) : option dheap :=
  if is_valid_rw_b h b off 1 then
    let mem' := fun x o => if Z.eqb x b && Z.eqb o off then v else dh_mem h x o in
    Some (mkdheap (dh_alloc h) (dh_region h) mem' (dh_next h))
  else None.

Lemma is_freeable_b_spec : forall h b,
  is_freeable_b h b = true <-> is_freeable h b.
Proof.
  intros h b. unfold is_freeable_b, is_freeable.
  rewrite !andb_true_iff, !Z.ltb_lt. lia.
Qed.

Lemma is_valid_rw_b_spec : forall h b off len,
  is_valid_rw_b h b off len = true <-> is_valid_rw h b off len.
Proof.
  intros h b off len. unfold is_valid_rw_b, is_valid_rw.
  rewrite !andb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le. tauto.
Qed.

Theorem dh_malloc_wf : forall h sz h' b,
  dh_wf h -> dh_malloc h sz = Some (h', b) -> dh_wf h'.
Proof.
  intros h sz h' b (Hn & H0 & Hge & Hnz) Hm.
  unfold dh_malloc in Hm. destruct (Z.ltb 0 sz) eqn:Esz; try discriminate.
  apply Z.ltb_lt in Esz. injection Hm as <- <-.
  unfold dh_wf; cbn [dh_alloc dh_region dh_mem dh_next].
  split; [lia|]. split.
  - assert (Hf : Z.eqb 0 (dh_next h) = false) by (apply Z.eqb_neq; lia).
    rewrite Hf. exact H0.
  - split.
    + intros x Hx. assert (Hf : Z.eqb x (dh_next h) = false) by (apply Z.eqb_neq; lia).
      rewrite Hf. apply Hge. lia.
    + intros x Hx. destruct (Z.eq_dec x (dh_next h)) as [-> | Hneq]; [lia|].
      assert (Hf : Z.eqb x (dh_next h) = false) by (apply Z.eqb_neq; exact Hneq).
      rewrite Hf in Hx. specialize (Hnz x Hx). lia.
Qed.

Theorem dh_malloc_fresh_valid_freeable : forall h sz h' b,
  dh_wf h -> dh_malloc h sz = Some (h', b) ->
  is_fresh h h' b sz /\
  is_valid_rw h' b 0 sz /\
  is_freeable h' b /\
  (forall b0 off len, is_valid_rw h b0 off len -> len > 0 -> b <> b0).
Proof.
  intros h sz h' b (Hn & H0 & Hge & Hnz) Hm.
  unfold dh_malloc in Hm. destruct (Z.ltb 0 sz) eqn:Esz; try discriminate.
  apply Z.ltb_lt in Esz. injection Hm as <- <-.
  unfold is_fresh, is_valid_rw, is_freeable; simpl. rewrite !Z.eqb_refl.
  repeat split; try lia.
  - apply Hge. lia.
  - intros b0 off len (_ & Hoff & _ & Hal) Hlen.
    assert (Hne : dh_alloc h b0 <> 0) by lia.
    specialize (Hnz b0 Hne). lia.
Qed.

Theorem dh_free_wf_and_liveness : forall h b h',
  dh_wf h -> dh_free h b = Some h' ->
  dh_wf h' /\
  is_dangling h' b /\
  is_allocable h' b /\
  ~ is_freeable h' b /\
  (forall off len, len > 0 -> ~ is_valid_rw h' b off len) /\
  (forall b0, b0 <> b -> dh_alloc h' b0 = dh_alloc h b0 /\ forall o, dh_mem h' b0 o = dh_mem h b0 o).
Proof.
  intros h b h' (Hn & H0 & Hge & Hnz) Hf.
  unfold dh_free in Hf. destruct (is_freeable_b h b) eqn:Efr; try discriminate.
  apply is_freeable_b_spec in Efr. destruct Efr as (Hbpos & Hreg & Hapos).
  injection Hf as <-.
  split.
  - unfold dh_wf; cbn [dh_alloc dh_region dh_mem dh_next].
    split; [exact Hn|]. split.
    + destruct (Z.eqb 0 b); [reflexivity | exact H0].
    + split.
      * intros x Hx. destruct (Z.eqb x b); [reflexivity | apply Hge; exact Hx].
      * intros x Hx. destruct (Z.eqb x b); [lia | exact (Hnz x Hx)].
  - split; [unfold is_dangling; cbn [dh_alloc]; rewrite Z.eqb_refl; auto|].
    split; [unfold is_allocable; cbn [dh_alloc dh_region]; rewrite Z.eqb_refl; auto|].
    split; [intros (_ & _ & Hc); cbn [dh_alloc] in Hc; rewrite Z.eqb_refl in Hc; lia|].
    split.
    + intros off len Hlen (_ & Hoff & _ & Hal). cbn [dh_alloc] in Hal. rewrite Z.eqb_refl in Hal. lia.
    + intros b0 Hne. cbn [dh_alloc dh_mem].
      assert (Ef : Z.eqb b0 b = false) by (apply Z.eqb_neq; exact Hne).
      rewrite Ef. split; reflexivity.
Qed.

Theorem dh_double_free_rejected : forall h b h',
  dh_free h b = Some h' -> dh_free h' b = None.
Proof.
  intros h b h' Hf. unfold dh_free in Hf.
  destruct (is_freeable_b h b) eqn:Efr; try discriminate.
  injection Hf as <-. unfold dh_free, is_freeable_b; simpl.
  rewrite Z.eqb_refl. rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

Theorem dh_stack_global_not_freeable : forall h b,
  dh_region h b <= 2 -> dh_free h b = None.
Proof.
  intros h b Hreg. unfold dh_free, is_freeable_b.
  assert (Ef : Z.ltb 2 (dh_region h b) = false) by (apply Z.ltb_ge; lia).
  rewrite Ef, andb_false_r. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: Region Compound range / gcd cell / access-flag layout          *)
(* ========================================================================= *)

Record rrange : Type := mkrrange {
  r_off : Z;
  r_len : Z;
  r_node : nat;
}.

Definition r_end (r : rrange) : Z := r_off r + r_len r.

Fixpoint ranges_wf_from (lo : Z) (rs : list rrange) : Prop :=
  match rs with
  | [] => True
  | r :: rest => lo <= r_off r /\ 0 < r_len r /\ ranges_wf_from (r_end r) rest
  end.

Definition ranges_wf (rs : list rrange) : Prop := ranges_wf_from 0 rs.

Definition in_range (r : rrange) (k : Z) : Prop :=
  r_off r <= k < r_end r.

Definition in_ranges (rs : list rrange) (k : Z) : Prop :=
  exists r, In r rs /\ in_range r k.

(** Fuel-bounded model of [Ranges.merge] ([plugins/region/src/ranges.ml:46-61]).
    Merges two sorted non-overlapping range lists into a sorted non-overlapping
    list covering the union of all bit offsets. *)
Fixpoint ranges_merge_fuel (merge_id : nat -> nat -> nat) (fuel : nat)
    (ra rb : list rrange) : list rrange :=
  match fuel with
  | O => ra ++ rb
  | S fuel' =>
      match ra, rb with
      | [], rs | rs, [] => rs
      | a :: wa, b :: wb =>
          let a' := r_end a in
          let b' := r_end b in
          if Z.leb a' (r_off b) then a :: ranges_merge_fuel merge_id fuel' wa rb
          else if Z.leb b' (r_off a) then b :: ranges_merge_fuel merge_id fuel' ra wb
          else
            let off := Z.min (r_off a) (r_off b) in
            let len := Z.max a' b' - off in
            let nd := merge_id (r_node a) (r_node b) in
            let r := mkrrange off len nd in
            if Z.ltb a' b' then ranges_merge_fuel merge_id fuel' wa (r :: wb)
            else if Z.ltb b' a' then ranges_merge_fuel merge_id fuel' (r :: wa) wb
            else r :: ranges_merge_fuel merge_id fuel' wa wb
      end
  end.

Definition ranges_merge (merge_id : nat -> nat -> nat) (ra rb : list rrange) : list rrange :=
  ranges_merge_fuel merge_id (length ra + length rb + 1)%nat ra rb.

Lemma ranges_merge_fuel_covers : forall mid fuel ra rb k,
  (in_ranges ra k \/ in_ranges rb k) ->
  in_ranges (ranges_merge_fuel mid fuel ra rb) k.
Proof.
  intros mid fuel. induction fuel as [|f IH]; intros ra rb k H.
  - simpl. destruct H as [[r [Hin Hk]] | [r [Hin Hk]]];
      exists r; split; try exact Hk; apply in_or_app; auto.
  - destruct ra as [|a wa], rb as [|b wb]; simpl.
    + destruct H as [[? [[] _]] | [? [[] _]]].
    + destruct H as [[? [[] _]] | H]; exact H.
    + destruct H as [H | [? [[] _]]]; exact H.
    + destruct (Z.leb (r_end a) (r_off b)) eqn:Eab.
      * destruct H as [[r [[<- | Hin] Hk]] | [r [Hin Hk]]].
        -- exists a. split; [left; reflexivity | exact Hk].
        -- destruct (IH wa (b :: wb) k (or_introl (ex_intro _ r (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
           exists r0. split; [right; exact Hr0 | exact Hk0].
        -- destruct (IH wa (b :: wb) k (or_intror (ex_intro _ r (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
           exists r0. split; [right; exact Hr0 | exact Hk0].
      * destruct (Z.leb (r_end b) (r_off a)) eqn:Eba.
        -- destruct H as [[r [Hin Hk]] | [r [[<- | Hin] Hk]]].
           ++ destruct (IH (a :: wa) wb k (or_introl (ex_intro _ r (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
              exists r0. split; [right; exact Hr0 | exact Hk0].
           ++ exists b. split; [left; reflexivity | exact Hk].
           ++ destruct (IH (a :: wa) wb k (or_intror (ex_intro _ r (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
              exists r0. split; [right; exact Hr0 | exact Hk0].
        -- set (r := mkrrange (Z.min (r_off a) (r_off b))
                              (Z.max (r_end a) (r_end b) - Z.min (r_off a) (r_off b))
                              (mid (r_node a) (r_node b))).
           assert (Hcov_a : in_range a k -> in_range r k).
           { unfold in_range, r, r_end; simpl. lia. }
           assert (Hcov_b : in_range b k -> in_range r k).
           { unfold in_range, r, r_end; simpl. lia. }
           destruct (Z.ltb (r_end a) (r_end b)) eqn:Elt1.
           ++ apply IH. destruct H as [[x [[<- | Hin] Hk]] | [x [[<- | Hin] Hk]]].
              ** right. exists r. split; [left; reflexivity | apply Hcov_a; exact Hk].
              ** left. exists x. split; assumption.
              ** right. exists r. split; [left; reflexivity | apply Hcov_b; exact Hk].
              ** right. exists x. split; [right; exact Hin | exact Hk].
           ++ destruct (Z.ltb (r_end b) (r_end a)) eqn:Elt2.
              ** apply IH. destruct H as [[x [[<- | Hin] Hk]] | [x [[<- | Hin] Hk]]].
                 --- left. exists r. split; [left; reflexivity | apply Hcov_a; exact Hk].
                 --- left. exists x. split; [right; exact Hin | exact Hk].
                 --- left. exists r. split; [left; reflexivity | apply Hcov_b; exact Hk].
                 --- right. exists x. split; assumption.
              ** destruct H as [[x [[<- | Hin] Hk]] | [x [[<- | Hin] Hk]]].
                 --- exists r. split; [left; reflexivity | apply Hcov_a; exact Hk].
                 --- destruct (IH wa wb k (or_introl (ex_intro _ x (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
                     exists r0. split; [right; exact Hr0 | exact Hk0].
                 --- exists r. split; [left; reflexivity | apply Hcov_b; exact Hk].
                 --- destruct (IH wa wb k (or_intror (ex_intro _ x (conj Hin Hk)))) as [r0 [Hr0 Hk0]].
                     exists r0. split; [right; exact Hr0 | exact Hk0].
Qed.

Theorem ranges_merge_covers : forall mid ra rb k,
  (in_ranges ra k \/ in_ranges rb k) ->
  in_ranges (ranges_merge mid ra rb) k.
Proof.
  intros mid ra rb k H. unfold ranges_merge. apply ranges_merge_fuel_covers. exact H.
Qed.

(** Region layout ([plugins/region/src/memory.ml:29-33]):
    [RCompound sz rs] must only contain strict sub-ranges of [0..sz). *)
Inductive rlayout : Type :=
  | RBlob : Z -> rlayout
  | RCell : Z -> option nat -> rlayout
  | RCompound : Z -> list rrange -> rlayout.

Definition rlayout_size (l : rlayout) : Z :=
  match l with RBlob s | RCell s _ | RCompound s _ => s end.

Definition rlayout_is_cell (l : rlayout) : bool :=
  match l with RCell _ _ => true | _ => false end.

Definition rlayout_ptr (l : rlayout) : option nat :=
  match l with RCell _ p => p | _ => None end.

Definition strict_subrange (sz : Z) (r : rrange) : Prop :=
  0 <= r_off r /\ 0 < r_len r /\ r_end r <= sz /\ ~ (r_off r = 0 /\ r_len r = sz).

Definition rlayout_wf (l : rlayout) : Prop :=
  match l with
  | RBlob s | RCell s _ => 0 <= s
  | RCompound s rs =>
      0 < s /\ ranges_wf rs /\ (forall r, In r rs -> strict_subrange s r)
  end.

Definition merge_opt_node (mid : nat -> nat -> nat) (pa pb : option nat) : option nat :=
  match pa, pb with
  | None, p | p, None => p
  | Some a, Some b => Some (mid a b)
  end.

(** Faithful model of [Memory.merge_layout] ([plugins/region/src/memory.ml:402-422]). *)
Definition rmerge_layout (mid : nat -> nat -> nat) (a b : rlayout) : rlayout :=
  match a, b with
  | RBlob sa, RBlob sb => RBlob (Z.gcd sa sb)
  | RBlob s, RCell sv pv | RCell sv pv, RBlob s => RCell (Z.gcd s sv) pv
  | RCell sa pa, RCell sb pb => RCell (Z.gcd sa sb) (merge_opt_node mid pa pb)
  | RCompound sa wa, RCompound sb wb =>
      if Z.eqb sa sb then
        match ranges_merge mid wa wb with
        | [r] =>
            if Z.eqb (r_off r) 0 && Z.eqb (r_len r) sa then RBlob sa
            else RCompound sa [r]
        | rs => RCompound sa rs
        end
      else RBlob (Z.gcd sa sb)
  | RCompound sr wr, RBlob sx | RBlob sx, RCompound sr wr =>
      if Z.eqb (Z.gcd sr sx) sr then RCompound sr wr
      else RBlob (Z.gcd sr sx)
  | RCompound sr _, RCell sv pv | RCell sv pv, RCompound sr _ =>
      RCell (Z.gcd sr sv) pv
  end.

Theorem rmerge_layout_gcd_divides : forall mid a b,
  (rlayout_size (rmerge_layout mid a b) | rlayout_size a) /\
  (rlayout_size (rmerge_layout mid a b) | rlayout_size b).
Proof.
  intros mid [sa | sa pa | sa wa] [sb | sb pb | sb wb]; simpl;
    try (split; [apply Z.gcd_divide_l | apply Z.gcd_divide_r]);
    try (split; [apply Z.gcd_divide_r | apply Z.gcd_divide_l]).
  - destruct (Z.eqb (Z.gcd sb sa) sb) eqn:Eg; simpl.
    + apply Z.eqb_eq in Eg. split; [rewrite <- Eg; apply Z.gcd_divide_r | apply Z.divide_refl].
    + split; [apply Z.gcd_divide_r | apply Z.gcd_divide_l].
  - destruct (Z.eqb (Z.gcd sa sb) sa) eqn:Eg; simpl.
    + apply Z.eqb_eq in Eg. split; [apply Z.divide_refl | rewrite <- Eg; apply Z.gcd_divide_r].
    + split; [apply Z.gcd_divide_l | apply Z.gcd_divide_r].
  - destruct (Z.eqb sa sb) eqn:Eeq.
    + apply Z.eqb_eq in Eeq. subst sb.
      destruct (ranges_merge mid wa wb) as [|r [|r2 rest]]; simpl;
        try (split; apply Z.divide_refl).
      destruct (Z.eqb (r_off r) 0 && Z.eqb (r_len r) sa); simpl; split; apply Z.divide_refl.
    + simpl. split; [apply Z.gcd_divide_l | apply Z.gcd_divide_r].
Qed.

Theorem rmerge_layout_nonneg : forall mid a b,
  0 <= rlayout_size a -> 0 <= rlayout_size b ->
  0 <= rlayout_size (rmerge_layout mid a b).
Proof.
  intros mid [sa | sa pa | sa wa] [sb | sb pb | sb wb] Ha Hb; simpl in *;
    try apply Z.gcd_nonneg.
  - destruct (Z.eqb (Z.gcd sb sa) sb); simpl; [exact Hb | apply Z.gcd_nonneg].
  - destruct (Z.eqb (Z.gcd sa sb) sa); simpl; [exact Ha | apply Z.gcd_nonneg].
  - destruct (Z.eqb sa sb); [|simpl; apply Z.gcd_nonneg].
    destruct (ranges_merge mid wa wb) as [|r [|r2 rest]]; simpl; try exact Ha.
    destruct (Z.eqb (r_off r) 0 && Z.eqb (r_len r) sa); simpl; exact Ha.
Qed.

(** Verified [add_field_range] constructor enforcing strict sub-range invariant
    (unlike upstream [memory.ml:500-516] which omits the full-struct check). *)
Definition radd_field_range_fixed (struct_sz off len : Z) (nd : nat) : option rlayout :=
  if Z.ltb 0 struct_sz && Z.leb 0 off && Z.ltb 0 len && Z.leb (off + len) struct_sz then
    if Z.eqb off 0 && Z.eqb len struct_sz then Some (RBlob struct_sz)
    else Some (RCompound struct_sz [mkrrange off len nd])
  else None.

Definition radd_field_range_upstream (struct_sz off len : Z) (nd : nat) : option rlayout :=
  if Z.ltb 0 struct_sz && Z.leb 0 off && Z.ltb 0 len && Z.leb (off + len) struct_sz then
    Some (RCompound struct_sz [mkrrange off len nd])
  else None.

Theorem radd_field_range_fixed_wf : forall sz off len nd l,
  radd_field_range_fixed sz off len nd = Some l -> rlayout_wf l.
Proof.
  intros sz off len nd l H. unfold radd_field_range_fixed in H.
  destruct (Z.ltb 0 sz && Z.leb 0 off && Z.ltb 0 len && Z.leb (off + len) sz) eqn:Eok; try discriminate.
  apply andb_true_iff in Eok; destruct Eok as [E123 Hle].
  apply andb_true_iff in E123; destruct E123 as [E12 Hlen].
  apply andb_true_iff in E12; destruct E12 as [Hsz Hoff].
  apply Z.ltb_lt in Hsz; apply Z.leb_le in Hoff; apply Z.ltb_lt in Hlen; apply Z.leb_le in Hle.
  destruct (Z.eqb off 0 && Z.eqb len sz) eqn:Efull; injection H as <-; simpl; [lia|].
  split; [exact Hsz|]. split; [unfold ranges_wf; simpl; auto|].
  intros rg [<- | []]. unfold strict_subrange, r_end; simpl.
  repeat split; try assumption.
  intros [Ho Hl]. subst off len. rewrite !Z.eqb_refl in Efull. discriminate.
Qed.

(** Access-flag lattice ([plugins/region/src/memory.ml:42-50], [attr.ml]). *)
Record rflags : Type := mkrflags {
  rf_read : bool;
  rf_write : bool;
  rf_shift : bool;
  rf_init : bool;
  rf_nullable : bool;
}.

Definition rflags_empty : rflags := mkrflags false false false false false.

Definition rflags_join (a b : rflags) : rflags :=
  mkrflags
    (rf_read a || rf_read b)
    (rf_write a || rf_write b)
    (rf_shift a || rf_shift b)
    (rf_init a || rf_init b)
    (rf_nullable a || rf_nullable b).

Definition rflags_le (a b : rflags) : Prop :=
  (rf_read a = true -> rf_read b = true) /\
  (rf_write a = true -> rf_write b = true) /\
  (rf_shift a = true -> rf_shift b = true) /\
  (rf_init a = true -> rf_init b = true) /\
  (rf_nullable a = true -> rf_nullable b = true).

Theorem rflags_join_ub : forall a b,
  rflags_le a (rflags_join a b) /\ rflags_le b (rflags_join a b).
Proof.
  intros [r1 w1 s1 i1 n1] [r2 w2 s2 i2 n2].
  unfold rflags_le, rflags_join; simpl.
  repeat split; intro H; rewrite H; try reflexivity; rewrite orb_true_r; reflexivity.
Qed.

Theorem rflags_join_lub : forall a b c,
  rflags_le a c -> rflags_le b c -> rflags_le (rflags_join a b) c.
Proof.
  intros [r1 w1 s1 i1 n1] [r2 w2 s2 i2 n2] [r3 w3 s3 i3 n3]
         (Ha1 & Ha2 & Ha3 & Ha4 & Ha5) (Hb1 & Hb2 & Hb3 & Hb4 & Hb5).
  unfold rflags_le, rflags_join in *; simpl in *.
  repeat split; intro H; apply orb_true_iff in H; destruct H; auto.
Qed.
