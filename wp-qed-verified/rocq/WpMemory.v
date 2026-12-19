(** * Verified WP Memory Models: [Typed], [Typed+ref], and [Typed+cast]

    Formalizes Frama-C 34.0~beta WP memory-model simplifier rules and
    soundness invariants across [MemAddr], [Typed] ([MemTyped], [MemMemory],
    [MemLoader], [Cstring]), [Typed+ref] ([MemVar], [RefUsage]), and
    [Typed+cast] ([MemTyped.Unsafe] vs. byte-aware memory).
    Zero custom axioms, zero admitted proofs; Track B (Rocq 9.2.0). *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. MemAddr: Address & Range Algebra                                       *)
(* ========================================================================= *)

Record wp_addr : Type := mk_addr { a_base : Z; a_offset : Z }.
Definition addr_null : wp_addr := mk_addr 0 0.
Definition addr_shift (p : wp_addr) (k : Z) : wp_addr := mk_addr (a_base p) (a_offset p + k).
Definition addr_eqb (p q : wp_addr) : bool :=
  Z.eqb (a_base p) (a_base q) && Z.eqb (a_offset p) (a_offset q).
Definition r_eq_shift (p q : wp_addr) : bool :=
  if Z.eqb (a_base p) (a_base q) then Z.eqb (a_offset p - a_offset q) 0 else false.

Theorem addr_shift_0 : forall p, addr_shift p 0 = p.
Proof. intros [b o]. unfold addr_shift. simpl. f_equal. lia. Qed.

Theorem addr_shift_add : forall p k1 k2,
  addr_shift (addr_shift p k1) k2 = addr_shift p (k1 + k2).
Proof. intros [b o] k1 k2. unfold addr_shift. simpl. f_equal. lia. Qed.

Theorem addr_eqb_spec : forall p q, addr_eqb p q = true <-> p = q.
Proof.
  intros [b1 o1] [b2 o2]. unfold addr_eqb. simpl.
  rewrite andb_true_iff, !Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Theorem addr_eqb_false_iff : forall p q, addr_eqb p q = false <-> p <> q.
Proof. intros p q. rewrite <- not_true_iff_false, addr_eqb_spec. tauto. Qed.

Theorem addr_eqb_refl : forall p, addr_eqb p p = true.
Proof. intro p. apply addr_eqb_spec. reflexivity. Qed.

Theorem r_eq_shift_sound_complete : forall p q, r_eq_shift p q = true <-> p = q.
Proof.
  intros [b1 o1] [b2 o2]. unfold r_eq_shift. simpl.
  destruct (Z.eqb b1 b2) eqn:Hb.
  - apply Z.eqb_eq in Hb. subst. rewrite Z.eqb_eq.
    split; [intro H; f_equal; lia | intro H; inversion H; lia].
  - apply Z.eqb_neq in Hb. split; [discriminate | intro H; inversion H; contradiction].
Qed.

Theorem r_eq_shift_same_base : forall p k1 k2,
  r_eq_shift (addr_shift p k1) (addr_shift p k2) = Z.eqb k1 k2.
Proof.
  intros [b o] k1 k2. unfold r_eq_shift, addr_shift. simpl. rewrite Z.eqb_refl.
  destruct (Z.eqb (o + k1 - (o + k2)) 0) eqn:H1, (Z.eqb k1 k2) eqn:H2;
    try reflexivity;
    try (apply Z.eqb_eq in H1; apply Z.eqb_neq in H2; lia);
    try (apply Z.eqb_neq in H1; apply Z.eqb_eq in H2; lia).
Qed.

(** Allocation table: base -> cell length; [alloc 0 = 0]; negative bases = [const]. *)
Definition alloc_table : Type := Z -> Z.
Definition alloc_wf (alloc : alloc_table) : Prop := alloc 0 = 0 /\ forall b, 0 <= alloc b.
Definition addr_in_range (r p : wp_addr) (n : Z) : Prop :=
  a_base r = a_base p /\ a_offset p <= a_offset r < a_offset p + n.

Definition valid_rd (alloc : alloc_table) (p : wp_addr) (n : Z) : bool :=
  Z.leb n 0 || (negb (Z.eqb (a_base p) 0) && Z.leb 0 (a_offset p) &&
                Z.leb (a_offset p + n) (alloc (a_base p))).

Definition valid_rw (alloc : alloc_table) (p : wp_addr) (n : Z) : bool :=
  Z.leb n 0 || (Z.ltb 0 (a_base p) && Z.leb 0 (a_offset p) &&
                Z.leb (a_offset p + n) (alloc (a_base p))).

(** Fixed [valid_obj]: checks full range length [n]. *)
Definition valid_obj (alloc : alloc_table) (p : wp_addr) (n : Z) : bool :=
  Z.leb n 0 || (negb (Z.eqb (a_base p) 0) && Z.leb 0 (a_offset p) &&
                Z.leb (a_offset p + n) (alloc (a_base p))).

(** Faithful model of upstream [MemTyped.ml:1061-1084]: ignores [n]. *)
Definition valid_obj_upstream (alloc : alloc_table) (p : wp_addr) (_n : Z) : bool :=
  Z.leb 0 (a_offset p) && Z.leb (a_offset p) (alloc (a_base p)).

Definition r_invalid (alloc : alloc_table) (p : wp_addr) (n : Z) : bool :=
  Z.leb n 0 || Z.eqb (a_base p) 0 || Z.leb (alloc (a_base p)) 0 ||
  Z.leb (alloc (a_base p)) (a_offset p) || Z.leb (a_offset p + n) 0.

Definition r_separated (p : wp_addr) (a : Z) (q : wp_addr) (b : Z) : bool :=
  Z.leb a 0 || Z.leb b 0 || negb (Z.eqb (a_base p) (a_base q)) ||
  Z.leb (a_offset p + a) (a_offset q) || Z.leb (a_offset q + b) (a_offset p).

Definition r_included (p : wp_addr) (a : Z) (q : wp_addr) (b : Z) : bool :=
  Z.leb a 0 || (Z.eqb (a_base p) (a_base q) && Z.leb (a_offset q) (a_offset p) &&
                Z.leb (a_offset p + a) (a_offset q + b)).

Theorem valid_rd_spec : forall alloc p n,
  valid_rd alloc p n = true <->
  (n <= 0 \/ (a_base p <> 0 /\ 0 <= a_offset p /\ a_offset p + n <= alloc (a_base p))).
Proof.
  intros alloc p n. unfold valid_rd.
  rewrite orb_true_iff, !andb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le. tauto.
Qed.

Theorem valid_rw_spec : forall alloc p n,
  valid_rw alloc p n = true <->
  (n <= 0 \/ (0 < a_base p /\ 0 <= a_offset p /\ a_offset p + n <= alloc (a_base p))).
Proof.
  intros alloc p n. unfold valid_rw.
  rewrite orb_true_iff, !andb_true_iff, Z.ltb_lt, !Z.leb_le. tauto.
Qed.

Theorem valid_obj_spec : forall alloc p n,
  valid_obj alloc p n = true <->
  (n <= 0 \/ (a_base p <> 0 /\ 0 <= a_offset p /\ a_offset p + n <= alloc (a_base p))).
Proof.
  intros alloc p n. unfold valid_obj.
  rewrite orb_true_iff, !andb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le. tauto.
Qed.

Theorem valid_rw_implies_rd : forall alloc p n,
  valid_rw alloc p n = true -> valid_rd alloc p n = true.
Proof. intros alloc p n H. rewrite valid_rw_spec in H. rewrite valid_rd_spec. lia. Qed.

Theorem valid_rw_const_false : forall alloc p n,
  a_base p < 0 -> 0 < n -> valid_rw alloc p n = false.
Proof. intros alloc p n Hb Hn. apply not_true_is_false. rewrite valid_rw_spec. lia. Qed.

Theorem valid_obj_sound_cells : forall alloc p n,
  valid_obj alloc p n = true ->
  forall r, addr_in_range r p n -> a_base r <> 0 /\ 0 <= a_offset r < alloc (a_base r).
Proof. intros alloc p n Hval r [Hbase Hoff]. rewrite valid_obj_spec in Hval. rewrite Hbase. lia. Qed.

Theorem valid_rd_not_invalid : forall alloc p n,
  0 < n -> valid_rd alloc p n = true -> r_invalid alloc p n = false.
Proof.
  intros alloc p n Hn Hrd. rewrite valid_rd_spec in Hrd.
  apply not_true_is_false. unfold r_invalid. rewrite !orb_true_iff, Z.eqb_eq, !Z.leb_le. lia.
Qed.

Theorem r_invalid_spec : forall alloc p n,
  r_invalid alloc p n = true <->
  (forall r, addr_in_range r p n ->
     a_base r = 0 \/ a_offset r < 0 \/ alloc (a_base r) <= a_offset r).
Proof.
  intros alloc p n. unfold r_invalid. rewrite !orb_true_iff, Z.eqb_eq, !Z.leb_le.
  split; [intros Hinv r [Hbase Hoff]; rewrite Hbase; lia | intro Hall].
  destruct (Z_le_gt_dec n 0) as [Hn | Hn]; [left; left; left; left; lia |].
  destruct (Z.eq_dec (a_base p) 0) as [Hb | Hb]; [left; left; left; right; exact Hb |].
  destruct (Z_le_gt_dec (alloc (a_base p)) 0) as [Hsz | Hsz]; [left; left; right; exact Hsz |].
  destruct (Z_le_gt_dec (alloc (a_base p)) (a_offset p)) as [Hhi | Hhi]; [left; right; exact Hhi |].
  destruct (Z_le_gt_dec (a_offset p + n) 0) as [Hlo | Hlo]; [right; exact Hlo |].
  set (x := Z.max 0 (a_offset p)).
  assert (Hx : addr_in_range (mk_addr (a_base p) x) p n) by (unfold addr_in_range, x; simpl; lia).
  specialize (Hall _ Hx). simpl in Hall. unfold x in Hall. lia.
Qed.

Theorem r_separated_sym : forall p a q b, r_separated p a q b = r_separated q b p a.
Proof.
  intros p a q b. unfold r_separated. apply eq_true_iff_eq.
  rewrite !orb_true_iff, !negb_true_iff, !Z.eqb_neq, !Z.leb_le. lia.
Qed.

Theorem r_separated_spec : forall p a q b,
  r_separated p a q b = true <-> (forall r, addr_in_range r p a -> ~ addr_in_range r q b).
Proof.
  intros p a q b. unfold r_separated.
  rewrite !orb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le.
  split; [intros Hsep r [Hb1 Ho1] [Hb2 Ho2]; lia | intro Hdisj].
  destruct (Z_le_gt_dec a 0) as [Ha | Ha]; [left; left; left; left; exact Ha |].
  destruct (Z_le_gt_dec b 0) as [Hb | Hb]; [left; left; left; right; exact Hb |].
  destruct (Z.eq_dec (a_base p) (a_base q)) as [Hbase | Hbase]; [| left; left; right; exact Hbase].
  destruct (Z_le_gt_dec (a_offset p + a) (a_offset q)) as [H1 | H1]; [left; right; exact H1 |].
  destruct (Z_le_gt_dec (a_offset q + b) (a_offset p)) as [H2 | H2]; [right; exact H2 |].
  exfalso. set (x := Z.max (a_offset p) (a_offset q)).
  apply (Hdisj (mk_addr (a_base p) x)); unfold addr_in_range, x; simpl; lia.
Qed.

Theorem r_included_spec : forall p a q b,
  r_included p a q b = true <-> (forall r, addr_in_range r p a -> addr_in_range r q b).
Proof.
  intros p a q b. unfold r_included.
  rewrite orb_true_iff, !andb_true_iff, Z.eqb_eq, !Z.leb_le.
  split; [intros Hinc r [Hb Ho]; unfold addr_in_range; lia | intro Hsub].
  destruct (Z_le_gt_dec a 0) as [Ha | Ha]; [left; exact Ha | right].
  assert (Hlo : addr_in_range (mk_addr (a_base p) (a_offset p)) p a) by (unfold addr_in_range; simpl; lia).
  assert (Hhi : addr_in_range (mk_addr (a_base p) (a_offset p + a - 1)) p a) by (unfold addr_in_range; simpl; lia).
  apply Hsub in Hlo. apply Hsub in Hhi. unfold addr_in_range in Hlo, Hhi. simpl in Hlo, Hhi. lia.
Qed.

Theorem r_included_refl : forall p a, r_included p a p a = true.
Proof. intros p a. rewrite r_included_spec. auto. Qed.

Theorem r_included_trans : forall p a q b r c,
  r_included p a q b = true -> r_included q b r c = true -> r_included p a r c = true.
Proof. intros p a q b r c H1 H2. rewrite r_included_spec in H1, H2 |- *. auto. Qed.

Theorem r_included_valid_rd : forall alloc p a q b,
  r_included p a q b = true -> valid_rd alloc q b = true -> valid_rd alloc p a = true.
Proof.
  intros alloc p a q b Hinc Hval. unfold r_included in Hinc.
  rewrite orb_true_iff, !andb_true_iff, Z.eqb_eq, !Z.leb_le in Hinc.
  rewrite valid_rd_spec in Hval |- *.
  destruct Hinc as [Ha | [[Hb Hlo] Hhi]]; [left; exact Ha | rewrite Hb; lia].
Qed.

Theorem r_included_valid_rw : forall alloc p a q b,
  r_included p a q b = true -> valid_rw alloc q b = true -> valid_rw alloc p a = true.
Proof.
  intros alloc p a q b Hinc Hval. unfold r_included in Hinc.
  rewrite orb_true_iff, !andb_true_iff, Z.eqb_eq, !Z.leb_le in Hinc.
  rewrite valid_rw_spec in Hval |- *.
  destruct Hinc as [Ha | [[Hb Hlo] Hhi]]; [left; exact Ha | rewrite Hb; lia].
Qed.

Theorem r_included_separated : forall p a q b r c,
  r_included p a q b = true -> r_separated q b r c = true -> r_separated p a r c = true.
Proof.
  intros p a q b r c Hinc Hsep.
  rewrite r_included_spec in Hinc. rewrite r_separated_spec in Hsep |- *. auto.
Qed.

Theorem valid_obj_upstream_unsound :
  exists alloc p n, alloc_wf alloc /\ valid_obj_upstream alloc p n = true /\ valid_obj alloc p n = false.
Proof.
  exists (fun b => if Z.eqb b 1 then 4 else 0), (mk_addr 1 0), 8.
  unfold alloc_wf. split; [split; [reflexivity | intro b; destruct (Z.eqb b 1); lia]
                         | split; reflexivity].
Qed.

(** Symbolic closed integer ranges [(base, lo, hi)] with optional bounds. *)
Definition range_bound : Type := option Z.
Definition addr_range : Type := (Z * range_bound * range_bound)%type.

Definition in_addr_range (r : wp_addr) (rg : addr_range) : Prop :=
  let '(b, lo, hi) := rg in
  a_base r = b /\
  (match lo with None => True | Some l => l <= a_offset r end) /\
  (match hi with None => True | Some h => a_offset r <= h end).

Definition rseg_elem_in (r p : wp_addr) (elem_sz : Z) (lo hi : range_bound) : Prop :=
  0 < elem_sz /\ a_base r = a_base p /\
  (match lo with None => True | Some l => a_offset p + l * elem_sz <= a_offset r end) /\
  (match hi with None => True | Some h => a_offset r < a_offset p + (h + 1) * elem_sz end).

(** Fixed [memaddr_range_of_rseg]: preserves [a_offset p] and half-open [- 1]. *)
Definition memaddr_range_of_rseg (p : wp_addr) (elem_sz : Z) (lo hi : range_bound) : addr_range :=
  if Z.leb elem_sz 0 then (a_base p, Some 1, Some 0)
  else
    let lo' := match lo with None => None | Some l => Some (a_offset p + l * elem_sz) end in
    let hi' := match hi with None => None | Some h => Some (a_offset p + (h + 1) * elem_sz - 1) end in
    (a_base p, lo', hi').

(** Faithful model of upstream [MemAddr.ml:385-397]. *)
Definition memaddr_range_upstream (p : wp_addr) (elem_sz : Z) (lo hi : range_bound) : addr_range :=
  match lo, hi with
  | Some l, Some h => (a_base p, Some (a_offset p + l * elem_sz), Some (a_offset p + (h + 1) * elem_sz))
  | Some l, None => (a_base p, Some (l * elem_sz), None)
  | None, Some h => (a_base p, None, Some ((h + 1) * elem_sz))
  | None, None => (a_base p, None, None)
  end.

Theorem memaddr_range_of_rseg_sound : forall p elem_sz lo hi r,
  in_addr_range r (memaddr_range_of_rseg p elem_sz lo hi) <-> rseg_elem_in r p elem_sz lo hi.
Proof.
  intros p elem_sz lo hi r. unfold memaddr_range_of_rseg, in_addr_range, rseg_elem_in.
  destruct (Z.leb elem_sz 0) eqn:Hsz; [apply Z.leb_le in Hsz; lia |].
  apply Z.leb_gt in Hsz. destruct lo as [l |], hi as [h |]; lia.
Qed.

Theorem memaddr_range_upstream_unsound_semi_inf :
  let p := mk_addr 1 10 in let r := mk_addr 1 5 in
  in_addr_range r (memaddr_range_upstream p 1 (Some 0) None) /\
  ~ in_addr_range r (memaddr_range_of_rseg p 1 (Some 0) None).
Proof. simpl. unfold in_addr_range. simpl. lia. Qed.

Theorem memaddr_range_upstream_unsound_closed :
  let p := mk_addr 1 0 in let r := mk_addr 1 1 in
  in_addr_range r (memaddr_range_upstream p 1 (Some 0) (Some 0)) /\
  ~ in_addr_range r (memaddr_range_of_rseg p 1 (Some 0) (Some 0)).
Proof. simpl. unfold in_addr_range. simpl. lia. Qed.

Definition range_is_empty (rg : addr_range) : bool :=
  let '(_, lo, hi) := rg in
  match lo, hi with Some l, Some h => Z.ltb h l | _, _ => false end.

(** Fixed [range_included]: handles empty ranges ([lo > hi]) and [None] vs. [Some]. *)
Definition range_included (r1 r2 : addr_range) : bool :=
  if range_is_empty r1 then true
  else
    let '(b1, lo1, hi1) := r1 in let '(b2, lo2, hi2) := r2 in
    Z.eqb b1 b2 &&
    (match lo2, lo1 with None, _ => true | Some _, None => false | Some l2, Some l1 => Z.leb l2 l1 end) &&
    (match hi1, hi2 with _, None => true | None, Some _ => false | Some h1, Some h2 => Z.leb h1 h2 end).

(** Faithful model of upstream [MemVar.ml:1302-1356] + [Vset.ordered]. *)
Definition memvar_included_delta_upstream (r1 r2 : addr_range) : bool :=
  let '(b1, lo1, hi1) := r1 in let '(b2, lo2, hi2) := r2 in
  Z.eqb b1 b2 &&
  (match lo2, lo1 with Some l2, Some l1 => Z.leb l2 l1 | _, _ => true end) &&
  (match hi1, hi2 with Some h1, Some h2 => Z.leb h1 h2 | _, _ => true end).

Theorem range_included_sound_complete : forall r1 r2,
  range_included r1 r2 = true <-> (forall p, in_addr_range p r1 -> in_addr_range p r2).
Proof.
  intros [[b1 lo1] hi1] [[b2 lo2] hi2].
  unfold range_included, range_is_empty, in_addr_range. split.
  - intro H. destruct lo1 as [l1 |], hi1 as [h1 |].
    + destruct (Z.ltb h1 l1) eqn:Hemp; [apply Z.ltb_lt in Hemp; intros p [_ [Hlo Hhi]]; lia |].
      rewrite !andb_true_iff, Z.eqb_eq in H. destruct H as [[Hb Hlo] Hhi].
      intros p [Hp [Hl Hh]]. subst.
      split; [reflexivity | split;
        [destruct lo2; [apply Z.leb_le in Hlo; lia | exact I]
        |destruct hi2; [apply Z.leb_le in Hhi; lia | exact I]]].
    + rewrite !andb_true_iff, Z.eqb_eq in H. destruct H as [[Hb Hlo] Hhi].
      intros p [Hp [Hl _]]. subst. destruct hi2; [discriminate |].
      split; [reflexivity | split; [destruct lo2; [apply Z.leb_le in Hlo; lia | exact I] | exact I]].
    + rewrite !andb_true_iff, Z.eqb_eq in H. destruct H as [[Hb Hlo] Hhi].
      intros p [Hp [_ Hh]]. subst. destruct lo2; [discriminate |].
      split; [reflexivity | split; [exact I | destruct hi2; [apply Z.leb_le in Hhi; lia | exact I]]].
    + rewrite !andb_true_iff, Z.eqb_eq in H. destruct H as [[Hb Hlo] Hhi].
      intros p [Hp _]. subst. destruct lo2; [discriminate |]. destruct hi2; [discriminate |]. auto.
  - intro Hsub. destruct lo1 as [l1 |], hi1 as [h1 |].
    + destruct (Z.ltb h1 l1) eqn:Hemp; [reflexivity |]. apply Z.ltb_ge in Hemp.
      assert (Hlo : in_addr_range (mk_addr b1 l1) (b1, Some l1, Some h1)) by (simpl; lia).
      assert (Hhi : in_addr_range (mk_addr b1 h1) (b1, Some l1, Some h1)) by (simpl; lia).
      apply Hsub in Hlo. apply Hsub in Hhi. simpl in Hlo, Hhi.
      destruct Hlo as [Hb [Hl _]]. destruct Hhi as [_ [_ Hh]].
      rewrite !andb_true_iff, Z.eqb_eq.
      split; [split; [exact Hb | destruct lo2; [apply Z.leb_le; lia | reflexivity]]
             |destruct hi2; [apply Z.leb_le; lia | reflexivity]].
    + assert (Hlo : in_addr_range (mk_addr b1 l1) (b1, Some l1, None)) by (simpl; lia).
      apply Hsub in Hlo. simpl in Hlo. destruct Hlo as [Hb [Hl _]].
      destruct hi2 as [h2 |].
      * specialize (Hsub (mk_addr b1 (Z.max l1 (h2 + 1)))). simpl in Hsub.
        assert (Hin : b1 = b1 /\ l1 <= Z.max l1 (h2 + 1) /\ True) by lia. apply Hsub in Hin. lia.
      * rewrite !andb_true_iff, Z.eqb_eq.
        split; [split; [exact Hb | destruct lo2; [apply Z.leb_le; lia | reflexivity]] | reflexivity].
    + assert (Hhi : in_addr_range (mk_addr b1 h1) (b1, None, Some h1)) by (simpl; lia).
      apply Hsub in Hhi. simpl in Hhi. destruct Hhi as [Hb [_ Hh]].
      destruct lo2 as [l2 |].
      * specialize (Hsub (mk_addr b1 (Z.min h1 (l2 - 1)))). simpl in Hsub.
        assert (Hin : b1 = b1 /\ True /\ Z.min h1 (l2 - 1) <= h1) by lia. apply Hsub in Hin. lia.
      * rewrite !andb_true_iff, Z.eqb_eq.
        split; [split; [exact Hb | reflexivity] | destruct hi2; [apply Z.leb_le; lia | reflexivity]].
    + assert (H0 : in_addr_range (mk_addr b1 0) (b1, None, None)) by (simpl; auto).
      apply Hsub in H0. simpl in H0. destruct H0 as [Hb _].
      destruct lo2 as [l2 |].
      * specialize (Hsub (mk_addr b1 (l2 - 1))). simpl in Hsub.
        assert (Hin : b1 = b1 /\ True /\ True) by auto. apply Hsub in Hin. lia.
      * destruct hi2 as [h2 |]; [| rewrite !andb_true_iff, Z.eqb_eq; auto].
        specialize (Hsub (mk_addr b1 (h2 + 1))). simpl in Hsub.
        assert (Hin : b1 = b1 /\ True /\ True) by auto. apply Hsub in Hin. lia.
Qed.

Theorem memvar_included_delta_upstream_unsound_none :
  memvar_included_delta_upstream (1, None, Some 5) (1, Some 0, Some 5) = true /\
  range_included (1, None, Some 5) (1, Some 0, Some 5) = false.
Proof. split; reflexivity. Qed.

Theorem memvar_included_delta_upstream_incomplete_empty :
  memvar_included_delta_upstream (1, Some 5, Some 2) (2, Some 0, Some 1) = false /\
  range_included (1, Some 5, Some 2) (2, Some 0, Some 1) = true.
Proof. split; reflexivity. Qed.

(** Pointer-width-truncated integer/address conversions ([MemAddr.ml:293-300]). *)
Definition ptr_modulus (ptr_bits : Z) : Z :=
  if Z.leb ptr_bits 0 then 1 else Z.pow 2 ptr_bits.

Lemma ptr_modulus_pos : forall ptr_bits, 0 < ptr_modulus ptr_bits.
Proof.
  intro ptr_bits. unfold ptr_modulus.
  destruct (Z.leb ptr_bits 0) eqn:H; [lia | apply Z.leb_gt in H; apply Z.pow_pos_nonneg; lia].
Qed.

Definition addr_of_int_trunc (ptr_bits : Z) (v : Z) : wp_addr :=
  mk_addr 0 (Z.modulo v (ptr_modulus ptr_bits)).
Definition int_of_addr_trunc (ptr_bits : Z) (p : wp_addr) : Z :=
  Z.modulo (a_offset p) (ptr_modulus ptr_bits).
Definition int_of_addr_upstream (v : Z) : Z := v.

Theorem int_of_addr_trunc_bounds : forall ptr_bits p,
  0 <= int_of_addr_trunc ptr_bits p < ptr_modulus ptr_bits.
Proof. intros ptr_bits p. apply Z.mod_pos_bound, ptr_modulus_pos. Qed.

Theorem int_of_addr_of_int_trunc : forall ptr_bits v,
  int_of_addr_trunc ptr_bits (addr_of_int_trunc ptr_bits v) = Z.modulo v (ptr_modulus ptr_bits).
Proof.
  intros ptr_bits v. unfold int_of_addr_trunc, addr_of_int_trunc. simpl.
  apply Z.mod_mod. pose proof (ptr_modulus_pos ptr_bits). lia.
Qed.

Theorem int_of_addr_trunc_in_range : forall ptr_bits v,
  0 < ptr_bits -> 0 <= v < Z.pow 2 ptr_bits ->
  int_of_addr_trunc ptr_bits (addr_of_int_trunc ptr_bits v) = v.
Proof.
  intros ptr_bits v Hbits Hv. rewrite int_of_addr_of_int_trunc. unfold ptr_modulus.
  destruct (Z.leb ptr_bits 0) eqn:H; [apply Z.leb_le in H; lia | apply Z.mod_small; exact Hv].
Qed.

Theorem int_of_addr_upstream_unsound : forall ptr_bits,
  0 < ptr_bits ->
  exists v, int_of_addr_upstream v <> int_of_addr_trunc ptr_bits (addr_of_int_trunc ptr_bits v).
Proof.
  intros ptr_bits Hbits. exists (Z.pow 2 ptr_bits).
  rewrite int_of_addr_of_int_trunc. unfold int_of_addr_upstream, ptr_modulus.
  destruct (Z.leb ptr_bits 0) eqn:H; [apply Z.leb_le in H; lia |].
  pose proof (Z.pow_pos_nonneg 2 ptr_bits ltac:(lia) ltac:(lia)) as Hpos.
  rewrite Z.mod_same by lia. lia.
Qed.

(* ========================================================================= *)
(* 2. Typed Model (MemTyped, MemMemory, MemLoader, Cstring)                  *)
(* ========================================================================= *)

Inductive chunk_kind : Type :=
| CM_Bool | CM_U8 | CM_S8 | CM_U16 | CM_S16 | CM_U32 | CM_S32
| CM_U64 | CM_S64 | CM_U128 | CM_S128 | CM_F32 | CM_F64 | CM_Ptr | CM_Alloc | CM_Init.

Definition chunk_eqb (c1 c2 : chunk_kind) : bool :=
  match c1, c2 with
  | CM_Bool, CM_Bool | CM_U8, CM_U8 | CM_S8, CM_S8 | CM_U16, CM_U16
  | CM_S16, CM_S16 | CM_U32, CM_U32 | CM_S32, CM_S32 | CM_U64, CM_U64
  | CM_S64, CM_S64 | CM_U128, CM_U128 | CM_S128, CM_S128 | CM_F32, CM_F32
  | CM_F64, CM_F64 | CM_Ptr, CM_Ptr | CM_Alloc, CM_Alloc | CM_Init, CM_Init => true
  | _, _ => false
  end.

Theorem chunk_eqb_spec : forall c1 c2, chunk_eqb c1 c2 = true <-> c1 = c2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; discriminate. Qed.

Theorem chunk_eqb_refl : forall c, chunk_eqb c c = true.
Proof. intro c. apply chunk_eqb_spec. reflexivity. Qed.

(** Fixed [chunk_rank]: injective bijection into [0..15]. *)
Definition chunk_rank (c : chunk_kind) : Z :=
  match c with
  | CM_Bool => 0 | CM_U8 => 1 | CM_S8 => 2 | CM_U16 => 3
  | CM_S16 => 4 | CM_U32 => 5 | CM_S32 => 6 | CM_U64 => 7
  | CM_S64 => 8 | CM_U128 => 9 | CM_S128 => 10 | CM_F32 => 11
  | CM_F64 => 12 | CM_Ptr => 13 | CM_Alloc => 14 | CM_Init => 15
  end.

(** Faithful model of upstream [MemTyped.ml:120-150]: collides [U128]/[F32] and [S128]/[F64]. *)
Definition chunk_rank_upstream (c : chunk_kind) : Z :=
  match c with
  | CM_Bool => 0 | CM_U8 => 1 | CM_S8 => 2 | CM_U16 => 3
  | CM_S16 => 4 | CM_U32 => 5 | CM_S32 => 6 | CM_U64 => 7
  | CM_S64 => 8 | CM_U128 => 9 | CM_S128 => 10 | CM_F32 => 9
  | CM_F64 => 10 | CM_Ptr => 11 | CM_Alloc => 12 | CM_Init => 13
  end.

Theorem chunk_rank_injective : forall c1 c2, chunk_rank c1 = chunk_rank c2 -> c1 = c2.
Proof. intros [] [] H; simpl in H; try reflexivity; discriminate. Qed.

Theorem chunk_rank_bounds : forall c, 0 <= chunk_rank c <= 15.
Proof. intros []; simpl; lia. Qed.

Theorem chunk_rank_upstream_collision :
  chunk_rank_upstream CM_U128 = chunk_rank_upstream CM_F32 /\ CM_U128 <> CM_F32 /\
  chunk_rank_upstream CM_S128 = chunk_rank_upstream CM_F64 /\ CM_S128 <> CM_F64.
Proof. repeat split; try reflexivity; discriminate. Qed.

(** Functional typed heap operations ([MemMemory]). *)
Definition typed_mem : Type := wp_addr -> Z.
Definition tm_write (m : typed_mem) (p : wp_addr) (v : Z) : typed_mem :=
  fun q => if addr_eqb p q then v else m q.

Definition tm_memcpy (m_dst m_src : typed_mem) (dst src : wp_addr) (n : Z) : typed_mem :=
  fun q =>
    if Z.eqb (a_base q) (a_base dst) && Z.leb (a_offset dst) (a_offset q) &&
       Z.ltb (a_offset q) (a_offset dst + n)
    then m_src (addr_shift src (a_offset q - a_offset dst))
    else m_dst q.

Definition tm_havoc (m_undef m : typed_mem) (p : wp_addr) (n : Z) : typed_mem :=
  fun q =>
    if Z.eqb (a_base q) (a_base p) && Z.leb (a_offset p) (a_offset q) &&
       Z.ltb (a_offset q) (a_offset p + n)
    then m_undef q else m q.

Definition tm_eqmem (m1 m2 : typed_mem) (p : wp_addr) (n : Z) : Prop :=
  forall q, addr_in_range q p n -> m1 q = m2 q.

Theorem tm_read_write_same : forall m p v, tm_write m p v p = v.
Proof. intros m p v. unfold tm_write. rewrite addr_eqb_refl. reflexivity. Qed.

Theorem tm_read_write_other : forall m p q v, p <> q -> tm_write m p v q = m q.
Proof.
  intros m p q v Hneq. unfold tm_write.
  destruct (addr_eqb p q) eqn:Heq; [apply addr_eqb_spec in Heq; contradiction | reflexivity].
Qed.

Theorem r_get_memcpy_sep : forall m_dst m_src dst src n q,
  r_separated q 1 dst n = true -> tm_memcpy m_dst m_src dst src n q = m_dst q.
Proof.
  intros m_dst m_src dst src n q Hsep. rewrite r_separated_spec in Hsep. unfold tm_memcpy.
  destruct (Z.eqb (a_base q) (a_base dst) && Z.leb (a_offset dst) (a_offset q) &&
            Z.ltb (a_offset q) (a_offset dst + n)) eqn:Hin; [| reflexivity].
  exfalso. rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hin.
  apply (Hsep q); unfold addr_in_range; lia.
Qed.

Theorem r_get_memcpy_in : forall m_dst m_src dst src n q,
  addr_in_range q dst n ->
  tm_memcpy m_dst m_src dst src n q = m_src (addr_shift src (a_offset q - a_offset dst)).
Proof.
  intros m_dst m_src dst src n q [Hb Ho]. unfold tm_memcpy.
  replace (Z.eqb (a_base q) (a_base dst) && Z.leb (a_offset dst) (a_offset q) &&
           Z.ltb (a_offset q) (a_offset dst + n)) with true; [reflexivity |].
  symmetry. rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt. lia.
Qed.

Theorem r_eqmem_0 : forall m1 m2 p n, n <= 0 -> tm_eqmem m1 m2 p n.
Proof. intros m1 m2 p n Hn q [_ Ho]. lia. Qed.

Theorem r_eqmem_1 : forall m1 m2 p, tm_eqmem m1 m2 p 1 <-> m1 p = m2 p.
Proof.
  intros m1 m2 [b o]. unfold tm_eqmem, addr_in_range. simpl.
  split; [intro H; apply H; simpl; lia |].
  intros Heq [bq oq] [Hb Ho]. simpl in *.
  replace bq with b by lia. replace oq with o by lia. exact Heq.
Qed.

Theorem tm_eqmem_refl : forall m p n, tm_eqmem m m p n.
Proof. intros m p n q _. reflexivity. Qed.

Theorem tm_eqmem_sym : forall m1 m2 p n, tm_eqmem m1 m2 p n -> tm_eqmem m2 m1 p n.
Proof. intros m1 m2 p n H q Hq. symmetry. apply H, Hq. Qed.

Theorem tm_eqmem_trans : forall m1 m2 m3 p n,
  tm_eqmem m1 m2 p n -> tm_eqmem m2 m3 p n -> tm_eqmem m1 m3 p n.
Proof. intros m1 m2 m3 p n H12 H23 q Hq. etransitivity; [apply H12 | apply H23]; exact Hq. Qed.

Theorem tm_eqmem_included : forall m1 m2 p a q b,
  r_included q b p a = true -> tm_eqmem m1 m2 p a -> tm_eqmem m1 m2 q b.
Proof. intros m1 m2 p a q b Hinc Heq r Hr. rewrite r_included_spec in Hinc. apply Heq, Hinc, Hr. Qed.

Theorem tm_eqmem_write_sep : forall m p n q v,
  r_separated q 1 p n = true -> tm_eqmem (tm_write m q v) m p n.
Proof.
  intros m p n q v Hsep r Hr. rewrite r_separated_spec in Hsep.
  apply tm_read_write_other. intro Heq. subst.
  apply (Hsep r); [unfold addr_in_range; lia | exact Hr].
Qed.

Theorem tm_havoc_sep : forall m_undef m p n q,
  r_separated q 1 p n = true -> tm_havoc m_undef m p n q = m q.
Proof.
  intros m_undef m p n q Hsep. rewrite r_separated_spec in Hsep. unfold tm_havoc.
  destruct (Z.eqb (a_base q) (a_base p) && Z.leb (a_offset p) (a_offset q) &&
            Z.ltb (a_offset q) (a_offset p + n)) eqn:Hin; [| reflexivity].
  exfalso. rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hin.
  apply (Hsep q); unfold addr_in_range; lia.
Qed.

Theorem tm_havoc_eqmem_sep : forall m_undef m p a q b,
  r_separated q b p a = true -> tm_eqmem (tm_havoc m_undef m p a) m q b.
Proof.
  intros m_undef m p a q b Hsep r Hr. apply tm_havoc_sep.
  rewrite r_separated_spec in Hsep |- *.
  intros x [Hb Ho]. assert (Hx : x = r) by (destruct x, r; simpl in *; f_equal; lia).
  subst. apply Hsep, Hr.
Qed.

Theorem tm_memcpy_eqmem_sep : forall m_dst m_src dst src n q b,
  r_separated q b dst n = true -> tm_eqmem (tm_memcpy m_dst m_src dst src n) m_dst q b.
Proof.
  intros m_dst m_src dst src n q b Hsep r Hr. apply r_get_memcpy_sep.
  rewrite r_separated_spec in Hsep |- *.
  intros x [Hb Ho]. assert (Hx : x = r) by (destruct x, r; simpl in *; f_equal; lia).
  subst. apply Hsep, Hr.
Qed.

(** [MemLoader] 2D array loader ([qed/term.ml:2066-2071], [MemLoader.ml:303-311]). *)
Definition memloader_2d_get (m : typed_mem) (base_p : wp_addr) (rows cols k1 k2 : Z) : option Z :=
  if Z.leb 0 k1 && Z.ltb k1 rows && Z.leb 0 k2 && Z.ltb k2 cols
  then Some (m (addr_shift base_p (k1 * cols + k2))) else None.

Definition memloader_2d_get_rev_upstream (m : typed_mem) (base_p : wp_addr) (rows cols k1 k2 : Z) : option Z :=
  if Z.leb 0 k1 && Z.ltb k1 rows && Z.leb 0 k2 && Z.ltb k2 cols
  then Some (m (addr_shift base_p (k2 * cols + k1))) else None.

Definition memloader_oob_get_upstream (m : typed_mem) (base_p : wp_addr) (_rows cols k1 k2 : Z) : Z :=
  m (addr_shift base_p (k1 * cols + k2)).

Lemma memloader_2d_offset_bounds : forall rows cols k1 k2,
  0 <= k1 < rows -> 0 <= k2 < cols -> 0 <= k1 * cols + k2 < rows * cols.
Proof. intros rows cols k1 k2 Hk1 Hk2. nia. Qed.

Theorem memloader_2d_get_in_bounds : forall m base_p rows cols k1 k2,
  0 <= k1 < rows -> 0 <= k2 < cols ->
  memloader_2d_get m base_p rows cols k1 k2 = Some (m (addr_shift base_p (k1 * cols + k2))).
Proof.
  intros m base_p rows cols k1 k2 Hk1 Hk2. unfold memloader_2d_get.
  replace (Z.leb 0 k1 && Z.ltb k1 rows && Z.leb 0 k2 && Z.ltb k2 cols) with true; [reflexivity |].
  symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Theorem memloader_2d_get_oob : forall m base_p rows cols k1 k2,
  (k1 < 0 \/ rows <= k1 \/ k2 < 0 \/ cols <= k2) ->
  memloader_2d_get m base_p rows cols k1 k2 = None.
Proof.
  intros m base_p rows cols k1 k2 Hoob. unfold memloader_2d_get.
  destruct (Z.leb 0 k1 && Z.ltb k1 rows && Z.leb 0 k2 && Z.ltb k2 cols) eqn:Hb; [| reflexivity].
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hb. lia.
Qed.

Theorem memloader_2d_get_framed : forall m1 m2 base_p rows cols k1 k2,
  tm_eqmem m1 m2 base_p (rows * cols) ->
  memloader_2d_get m1 base_p rows cols k1 k2 = memloader_2d_get m2 base_p rows cols k1 k2.
Proof.
  intros m1 m2 base_p rows cols k1 k2 Heq. unfold memloader_2d_get.
  destruct (Z.leb 0 k1 && Z.ltb k1 rows && Z.leb 0 k2 && Z.ltb k2 cols) eqn:Hb; [| reflexivity].
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hb. f_equal. apply Heq.
  unfold addr_in_range, addr_shift. simpl.
  pose proof (memloader_2d_offset_bounds rows cols k1 k2 ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem memloader_2d_get_rev_upstream_unsound :
  let base_p := mk_addr 1 0 in let m : typed_mem := fun q => a_offset q in
  memloader_2d_get m base_p 2 3 0 1 = Some 1 /\
  memloader_2d_get_rev_upstream m base_p 2 3 0 1 = Some 3.
Proof. split; reflexivity. Qed.

Theorem memloader_oob_get_upstream_violates_framed :
  let base_p := mk_addr 1 0 in let m1 : typed_mem := fun _ => 0 in
  let m2 : typed_mem := tm_write m1 (addr_shift base_p 6) 42 in
  tm_eqmem m1 m2 base_p (2 * 3) /\
  memloader_oob_get_upstream m1 base_p 2 3 2 0 <>
  memloader_oob_get_upstream m2 base_p 2 3 2 0.
Proof.
  split; [| compute; discriminate].
  intros q [Hb Ho]. unfold tm_write, addr_shift. simpl in *.
  destruct (addr_eqb (mk_addr 1 6) q) eqn:Heq; [| reflexivity].
  apply addr_eqb_spec in Heq. subst. simpl in Ho. lia.
Qed.

(** [Layout.fits] byte-layout compatibility ([MemTyped.ml:662,755-903]). *)
Record field_layout : Type := mk_fl { fl_byte_off : Z; fl_size : Z; fl_chunk : chunk_kind }.

Definition field_layout_eqb (f1 f2 : field_layout) : bool :=
  Z.eqb (fl_byte_off f1) (fl_byte_off f2) && Z.eqb (fl_size f1) (fl_size f2) &&
  chunk_eqb (fl_chunk f1) (fl_chunk f2).

Theorem field_layout_eqb_spec : forall f1 f2, field_layout_eqb f1 f2 = true <-> f1 = f2.
Proof.
  intros [o1 s1 c1] [o2 s2 c2]. unfold field_layout_eqb. simpl.
  rewrite !andb_true_iff, !Z.eqb_eq, chunk_eqb_spec.
  split; [intros [[-> ->] ->]; reflexivity | intro H; inversion H; auto].
Qed.

Fixpoint layout_fits (dst src : list field_layout) : bool :=
  match dst, src with
  | [], [] => true
  | d :: ds, s :: ss => field_layout_eqb d s && layout_fits ds ss
  | _, _ => false
  end.

Fixpoint layout_fits_upstream (dst src : list field_layout) : bool :=
  match dst, src with
  | [], _ => true
  | d :: ds, s :: ss => chunk_eqb (fl_chunk d) (fl_chunk s) && layout_fits_upstream ds ss
  | _ :: _, [] => false
  end.

Theorem layout_fits_sound : forall dst src, layout_fits dst src = true <-> dst = src.
Proof.
  induction dst as [| d ds IH]; intros [| s ss]; simpl;
    try (split; intro H; reflexivity); try (split; intro H; discriminate).
  rewrite andb_true_iff, field_layout_eqb_spec, IH.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Record typed_field : Type := mk_tf { tf_layout : field_layout; tf_ptee : option chunk_kind }.

Definition option_chunk_eqb (o1 o2 : option chunk_kind) : bool :=
  match o1, o2 with None, None => true | Some c1, Some c2 => chunk_eqb c1 c2 | _, _ => false end.

Theorem option_chunk_eqb_spec : forall o1 o2, option_chunk_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [c1 |] [c2 |]; simpl;
    try (rewrite chunk_eqb_spec; split; [intro H; subst; reflexivity | intro H; inversion H; auto]);
    split; intro H; try reflexivity; discriminate.
Qed.

Fixpoint typed_fields_fit (dst src : list typed_field) : bool :=
  match dst, src with
  | [], [] => true
  | d :: ds, s :: ss =>
      field_layout_eqb (tf_layout d) (tf_layout s) &&
      option_chunk_eqb (tf_ptee d) (tf_ptee s) && typed_fields_fit ds ss
  | _, _ => false
  end.

Definition layout_fits_typed (dst_bytes src_bytes : Z) (dst src : list typed_field) : bool :=
  Z.eqb dst_bytes src_bytes && typed_fields_fit dst src.

Definition layout_fits_typed_upstream (_dst_bytes _src_bytes : Z) (dst src : list typed_field) : bool :=
  layout_fits_upstream (map tf_layout dst) (map tf_layout src).

Theorem layout_fits_typed_sound : forall dst_b src_b dst src,
  layout_fits_typed dst_b src_b dst src = true <-> (dst_b = src_b /\ dst = src).
Proof.
  intros dst_b src_b dst src. unfold layout_fits_typed. rewrite andb_true_iff, Z.eqb_eq.
  cut (typed_fields_fit dst src = true <-> dst = src); [tauto |].
  revert src. induction dst as [| [dl dp] ds IH]; intros [| [sl sp] ss]; simpl;
    try (split; intro H; reflexivity); try (split; intro H; discriminate).
  rewrite !andb_true_iff, field_layout_eqb_spec, option_chunk_eqb_spec, IH.
  split; [intros [[-> ->] ->]; reflexivity | intro H; inversion H; auto].
Qed.

Theorem layout_fits_upstream_unsound_padding_and_ptr :
  let f_s32_ptr := mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_S32) in
  let f_f32_ptr := mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_F32) in
  layout_fits_typed_upstream 8 16 [f_s32_ptr] [f_f32_ptr] = true /\
  layout_fits_typed 8 16 [f_s32_ptr] [f_f32_ptr] = false.
Proof. split; reflexivity. Qed.

(** [Cstring] literal byte decoding ([Cstring.ml:58]). *)
Definition cstring_char_val (signed_char : bool) (byte : Z) : Z :=
  let u := Z.modulo byte 256 in
  if signed_char then if Z.ltb u 128 then u else u - 256 else u.
Definition cstring_char_val_upstream (byte : Z) : Z := Z.modulo byte 256.

Theorem cstring_char_val_signed_bounds : forall byte, -128 <= cstring_char_val true byte <= 127.
Proof.
  intro byte. unfold cstring_char_val.
  pose proof (Z.mod_pos_bound byte 256 ltac:(lia)) as Hmod.
  destruct (Z.ltb (byte mod 256) 128) eqn:Hlt;
    [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt]; lia.
Qed.

Theorem cstring_char_val_unsigned_bounds : forall byte, 0 <= cstring_char_val false byte <= 255.
Proof. intro byte. unfold cstring_char_val. pose proof (Z.mod_pos_bound byte 256 ltac:(lia)). lia. Qed.

Theorem cstring_char_val_mod_256 : forall signed_char byte,
  Z.modulo (cstring_char_val signed_char byte) 256 = Z.modulo byte 256.
Proof.
  intros signed_char byte. unfold cstring_char_val.
  destruct signed_char; [| apply Z.mod_mod; lia].
  destruct (Z.ltb (byte mod 256) 128); [apply Z.mod_mod; lia |].
  replace (byte mod 256 - 256) with (byte mod 256 + (-1) * 256) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Theorem cstring_char_val_upstream_violates_sint8 :
  cstring_char_val_upstream 255 = 255 /\ cstring_char_val true 255 = -1 /\
  ~ (-128 <= cstring_char_val_upstream 255 <= 127).
Proof. split; [reflexivity | split; [reflexivity | replace (cstring_char_val_upstream 255) with 255 by reflexivity; lia]]. Qed.

(* ========================================================================= *)
(* 3. Typed+ref Model (MemVar, RefUsage)                                     *)
(* ========================================================================= *)

Inductive var_usage : Type := U_NoAccess | U_ByRef | U_ByArray | U_ByValue | U_ByAddr.

Definition usage_rank (u : var_usage) : Z :=
  match u with U_NoAccess => 0 | U_ByRef => 1 | U_ByArray => 2 | U_ByValue => 3 | U_ByAddr => 4 end.

Definition usage_le (u1 u2 : var_usage) : bool := Z.leb (usage_rank u1) (usage_rank u2).
Definition usage_cup (u1 u2 : var_usage) : var_usage := if usage_le u1 u2 then u2 else u1.

(** Fixed [refusage_param]: preserves [U_ByAddr] across call boundaries. *)
Definition refusage_param (u : var_usage) : var_usage :=
  match u with
  | U_NoAccess => U_NoAccess | U_ByRef => U_ByRef | U_ByArray => U_ByArray
  | U_ByValue => U_ByValue | U_ByAddr => U_ByAddr
  end.

(** Faithful model of upstream [RefUsage.ml:693-697]: drops [U_ByAddr] to [U_NoAccess]. *)
Definition refusage_param_upstream (u : var_usage) : var_usage :=
  match u with
  | U_NoAccess => U_NoAccess | U_ByRef => U_ByRef | U_ByArray => U_ByArray
  | U_ByValue => U_ByValue | U_ByAddr => U_NoAccess
  end.

Theorem usage_cup_comm : forall u1 u2, usage_cup u1 u2 = usage_cup u2 u1.
Proof. intros [] []; reflexivity. Qed.

Theorem usage_cup_assoc : forall u1 u2 u3,
  usage_cup (usage_cup u1 u2) u3 = usage_cup u1 (usage_cup u2 u3).
Proof. intros [] [] []; reflexivity. Qed.

Theorem usage_cup_idem : forall u, usage_cup u u = u.
Proof. intros []; reflexivity. Qed.

Theorem usage_cup_lub : forall u1 u2 w,
  usage_le (usage_cup u1 u2) w = true <-> (usage_le u1 w = true /\ usage_le u2 w = true).
Proof. intros [] [] []; simpl; tauto. Qed.

Theorem refusage_param_sound : forall u, usage_le u (refusage_param u) = true.
Proof. intros []; reflexivity. Qed.

Theorem refusage_param_monotone : forall u1 u2,
  usage_le u1 u2 = true -> usage_le (refusage_param u1) (refusage_param u2) = true.
Proof. intros [] [] H; exact H. Qed.

Theorem refusage_param_upstream_unsound :
  refusage_param_upstream U_ByAddr = U_NoAccess /\
  usage_le U_ByAddr (refusage_param_upstream U_ByAddr) = false.
Proof. split; reflexivity. Qed.

(** [MemVar] 2D range check ([MemVar.ml:706]). *)
Definition memvar_range_check_2d (n m k lo hi : Z) : bool :=
  Z.leb 0 k && Z.ltb k n && Z.leb 0 lo && Z.ltb hi m.
Definition memvar_range_check_2d_upstream (n m k lo hi : Z) : bool :=
  Z.leb 0 k && Z.ltb k n && Z.leb 0 lo && Z.ltb hi (n * m).

Theorem memvar_range_check_2d_sound : forall n m k lo hi,
  memvar_range_check_2d n m k lo hi = true ->
  forall j, lo <= j <= hi -> 0 <= k < n /\ 0 <= j < m /\ 0 <= k * m + j < n * m.
Proof.
  intros n m k lo hi Hchk j Hj. unfold memvar_range_check_2d in Hchk.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hchk. repeat split; try lia; nia.
Qed.

Theorem memvar_range_check_2d_upstream_unsound :
  memvar_range_check_2d_upstream 2 3 0 0 5 = true /\ memvar_range_check_2d 2 3 0 0 5 = false.
Proof. split; reflexivity. Qed.

(** [MemVar] pointer comparisons ([MemVar.ml:626-639]). *)
Inductive cmp_res : Type := CmpTrue | CmpFalse | CmpUnknown.

Definition cmp_res_eqb (c1 c2 : cmp_res) : bool :=
  match c1, c2 with CmpTrue, CmpTrue | CmpFalse, CmpFalse | CmpUnknown, CmpUnknown => true | _, _ => false end.

Definition memvar_loc_lt (same_var : bool) (o1 o2 : Z) : cmp_res :=
  if same_var then (if Z.ltb o1 o2 then CmpTrue else CmpFalse) else CmpUnknown.
Definition memvar_loc_lt_upstream (same_var : bool) (o1 o2 : Z) : cmp_res :=
  if same_var then (if Z.ltb o1 o2 then CmpTrue else CmpFalse) else CmpTrue.

Theorem memvar_loc_lt_sound : forall p q same_var,
  (same_var = true -> a_base p = a_base q) ->
  match memvar_loc_lt same_var (a_offset p) (a_offset q) with
  | CmpTrue => a_base p = a_base q /\ a_offset p < a_offset q
  | CmpFalse => a_base p = a_base q /\ a_offset q <= a_offset p
  | CmpUnknown => True
  end.
Proof.
  intros p q [|] Hsame; simpl; [| exact I].
  destruct (Z.ltb (a_offset p) (a_offset q)) eqn:Hlt;
    [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt]; auto.
Qed.

Theorem memvar_loc_lt_upstream_contradiction :
  memvar_loc_lt_upstream false 0 0 = CmpTrue /\ memvar_loc_lt false 0 0 = CmpUnknown.
Proof. split; reflexivity. Qed.

(** Total 11-arm dispatch for [MemVar.loc_compare] ([MemVar.ml:662-696]). *)
Inductive memvar_cmp_op : Type := MC_Eq | MC_Neq | MC_Lt | MC_Leq.
Inductive memvar_loc_kind : Type := MLK_Loc | MLK_Ref | MLK_Val.
Inductive memvar_cmp_action : Type :=
| MCA_Const (b : bool)
| MCA_DelegateLoc
| MCA_CmpOffset.

Definition memvar_distinct_action (op : memvar_cmp_op) : memvar_cmp_action :=
  match op with
  | MC_Eq => MCA_Const false
  | MC_Neq => MCA_Const true
  | MC_Lt | MC_Leq => MCA_DelegateLoc
  end.

Definition memvar_same_ref_action (op : memvar_cmp_op) : memvar_cmp_action :=
  match op with
  | MC_Eq | MC_Leq => MCA_Const true
  | MC_Neq | MC_Lt => MCA_Const false
  end.

Definition memvar_cmp_const (op : memvar_cmp_op) (z1 z2 : Z) : bool :=
  match op with
  | MC_Eq => Z.eqb z1 z2
  | MC_Neq => negb (Z.eqb z1 z2)
  | MC_Lt => Z.ltb z1 z2
  | MC_Leq => Z.leb z1 z2
  end.

Definition memvar_loc_compare
  (op : memvar_cmp_op) (k1 k2 : memvar_loc_kind) (same_var : bool)
  (o1 o2 : option Z) : memvar_cmp_action :=
  match k1, k2 with
  | MLK_Loc, MLK_Loc | MLK_Loc, MLK_Val | MLK_Val, MLK_Loc => MCA_DelegateLoc
  | MLK_Ref, MLK_Ref =>
      if same_var then memvar_same_ref_action op else memvar_distinct_action op
  | MLK_Val, MLK_Val =>
      if same_var then
        match o1, o2 with
        | Some z1, Some z2 => MCA_Const (memvar_cmp_const op z1 z2)
        | _, _ => MCA_CmpOffset
        end
      else memvar_distinct_action op
  | MLK_Ref, (MLK_Loc | MLK_Val) | (MLK_Loc | MLK_Val), MLK_Ref =>
      memvar_distinct_action op
  end.

Definition memvar_eval_op (op : memvar_cmp_op) (p1 p2 : wp_addr) : Prop :=
  match op with
  | MC_Eq => p1 = p2
  | MC_Neq => p1 <> p2
  | MC_Lt => a_base p1 = a_base p2 /\ a_offset p1 < a_offset p2
  | MC_Leq => a_base p1 = a_base p2 /\ a_offset p1 <= a_offset p2
  end.

Lemma memvar_loc_compare_cmo_characterization :
  forall op k1 k2 same_var o1 o2,
    memvar_loc_compare op k1 k2 same_var o1 o2 = MCA_CmpOffset ->
    k1 = MLK_Val /\ k2 = MLK_Val /\ same_var = true.
Proof.
  intros [] [] [] [] o1 o2 H; simpl in H;
    try match type of H with
        | (match o1 with Some _ => _ | None => _ end) = _ =>
            destruct o1, o2; simpl in H
        end;
    try discriminate; repeat split; reflexivity.
Qed.

Theorem memvar_loc_compare_sound :
  forall op k1 k2 same_var o1 o2 p1 p2,
    (k1 = MLK_Ref -> k2 = MLK_Ref -> same_var = true -> p1 = p2) ->
    (k1 = MLK_Val -> k2 = MLK_Val -> same_var = true -> a_base p1 = a_base p2) ->
    ((k1 = MLK_Ref \/ k2 = MLK_Ref) ->
     ~ (k1 = MLK_Ref /\ k2 = MLK_Ref /\ same_var = true) ->
     a_base p1 <> a_base p2) ->
    (k1 = MLK_Val -> k2 = MLK_Val -> same_var = false -> a_base p1 <> a_base p2) ->
    (forall z1, o1 = Some z1 -> a_offset p1 = z1) ->
    (forall z2, o2 = Some z2 -> a_offset p2 = z2) ->
    match memvar_loc_compare op k1 k2 same_var o1 o2 with
    | MCA_Const b => if b then memvar_eval_op op p1 p2 else ~ memvar_eval_op op p1 p2
    | MCA_DelegateLoc => True
    | MCA_CmpOffset =>
        a_base p1 = a_base p2 /\
        (memvar_eval_op op p1 p2 <->
         match op with
         | MC_Eq => a_offset p1 = a_offset p2
         | MC_Neq => a_offset p1 <> a_offset p2
         | MC_Lt => a_offset p1 < a_offset p2
         | MC_Leq => a_offset p1 <= a_offset p2
         end)
    end.
Proof.
  intros op k1 k2 same_var o1 o2 [b1 off1] [b2 off2]
    Href_eq Hval_same Href_diff Hval_diff Ho1 Ho2.
  destruct k1, k2; simpl; try exact I.
  - (* MLK_Loc, MLK_Ref *)
    assert (Hneq : b1 <> b2) by (apply Href_diff; [right; reflexivity | intros [Hc _]; discriminate]).
    destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
  - (* MLK_Ref, MLK_Loc *)
    assert (Hneq : b1 <> b2) by (apply Href_diff; [left; reflexivity | intros [_ [Hc _]]; discriminate]).
    destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
  - (* MLK_Ref, MLK_Ref *)
    destruct same_var.
    + pose proof (Href_eq eq_refl eq_refl eq_refl) as Heq.
      destruct op; simpl; inversion Heq; subst.
      * reflexivity.
      * intro H; apply H; reflexivity.
      * intros [_ Hlt]; lia.
      * split; [reflexivity | lia].
    + assert (Hneq : b1 <> b2) by (apply Href_diff; [left; reflexivity | intros [_ [_ Hc]]; discriminate]).
      destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
  - (* MLK_Ref, MLK_Val *)
    assert (Hneq : b1 <> b2) by (apply Href_diff; [left; reflexivity | intros [_ [Hc _]]; discriminate]).
    destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
  - (* MLK_Val, MLK_Ref *)
    assert (Hneq : b1 <> b2) by (apply Href_diff; [right; reflexivity | intros [Hc _]; discriminate]).
    destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
  - (* MLK_Val, MLK_Val *)
    destruct same_var.
    + pose proof (Hval_same eq_refl eq_refl eq_refl) as Hbase. simpl in Hbase. subst b2.
      assert (Hcmo :
        a_base {| a_base := b1; a_offset := off1 |} =
        a_base {| a_base := b1; a_offset := off2 |} /\
        (memvar_eval_op op {| a_base := b1; a_offset := off1 |}
          {| a_base := b1; a_offset := off2 |} <->
         match op with
         | MC_Eq => a_offset {| a_base := b1; a_offset := off1 |} =
                    a_offset {| a_base := b1; a_offset := off2 |}
         | MC_Neq => a_offset {| a_base := b1; a_offset := off1 |} <>
                     a_offset {| a_base := b1; a_offset := off2 |}
         | MC_Lt => a_offset {| a_base := b1; a_offset := off1 |} <
                    a_offset {| a_base := b1; a_offset := off2 |}
         | MC_Leq => a_offset {| a_base := b1; a_offset := off1 |} <=
                     a_offset {| a_base := b1; a_offset := off2 |}
         end)).
      { destruct op; simpl; split; try reflexivity; split;
          try (intro H; inversion H; auto);
          try (intro H; subst; reflexivity);
          try (intro H; intro Heq; apply H; inversion Heq; auto);
          try (intro H; intro Heq; inversion Heq; subst; contradiction);
          try (intros [_ H]; exact H);
          try (intro H; split; [reflexivity | exact H]). }
      destruct o1 as [z1 |], o2 as [z2 |]; try exact Hcmo.
      pose proof (Ho1 z1 eq_refl) as Hz1. pose proof (Ho2 z2 eq_refl) as Hz2.
      simpl in Hz1, Hz2. subst z1 z2.
      destruct op; simpl.
      * destruct (Z.eqb_spec off1 off2);
          [subst; reflexivity | intro Heq; inversion Heq; contradiction].
      * destruct (Z.eqb_spec off1 off2); simpl;
          [subst; intro H; apply H; reflexivity | intro Heq; inversion Heq; contradiction].
      * destruct (Z.ltb_spec off1 off2);
          [split; [reflexivity | lia] | intros [_ Hlt]; lia].
      * destruct (Z.leb_spec off1 off2);
          [split; [reflexivity | lia] | intros [_ Hle]; lia].
    + assert (Hneq : b1 <> b2) by (apply Hval_diff; reflexivity).
      destruct op; simpl; try exact I; intro Heq; inversion Heq; contradiction.
Qed.

Definition memvar_loc_eq_nullable (nullable1 nullable2 same_var is_null1 is_null2 : bool) : cmp_res :=
  if is_null1 && is_null2 then CmpTrue
  else if same_var then (if Bool.eqb is_null1 is_null2 then CmpTrue else CmpFalse)
  else if nullable1 && nullable2 then CmpUnknown else CmpFalse.

Definition memvar_loc_eq_nullable_upstream (_nullable1 _nullable2 same_var _is_null1 _is_null2 : bool) : cmp_res :=
  if same_var then CmpTrue else CmpFalse.

Theorem memvar_loc_eq_nullable_sound :
  forall p1 p2 nullable1 nullable2 same_var is_null1 is_null2,
  (is_null1 = true -> nullable1 = true /\ p1 = addr_null) ->
  (is_null1 = false -> a_base p1 <> 0 /\ a_offset p1 = 0) ->
  (is_null2 = true -> nullable2 = true /\ p2 = addr_null) ->
  (is_null2 = false -> a_base p2 <> 0 /\ a_offset p2 = 0) ->
  (same_var = true -> is_null1 = false -> is_null2 = false -> a_base p1 = a_base p2) ->
  (same_var = false -> is_null1 = false -> is_null2 = false -> a_base p1 <> a_base p2) ->
  match memvar_loc_eq_nullable nullable1 nullable2 same_var is_null1 is_null2 with
  | CmpTrue => p1 = p2 | CmpFalse => p1 <> p2 | CmpUnknown => True
  end.
Proof.
  intros [b1 o1] [b2 o2] n1 n2 sv z1 z2 Hz1t Hz1f Hz2t Hz2f Hsame Hdiff.
  unfold memvar_loc_eq_nullable. destruct z1, z2; simpl.
  - destruct (Hz1t eq_refl) as [_ H1]. destruct (Hz2t eq_refl) as [_ H2]. congruence.
  - destruct sv;
      [destruct (Hz1t eq_refl) as [_ H1]; destruct (Hz2f eq_refl) as [Hb2 _];
       simpl in *; inversion H1; intro Heq; inversion Heq; lia
      |destruct n1, n2; simpl; try exact I;
       destruct (Hz1t eq_refl) as [_ H1]; destruct (Hz2f eq_refl) as [Hb2 _];
       simpl in *; inversion H1; intro Heq; inversion Heq; lia].
  - destruct sv;
      [destruct (Hz1f eq_refl) as [Hb1 _]; destruct (Hz2t eq_refl) as [_ H2];
       simpl in *; inversion H2; intro Heq; inversion Heq; lia
      |destruct n1, n2; simpl; try exact I;
       destruct (Hz1f eq_refl) as [Hb1 _]; destruct (Hz2t eq_refl) as [_ H2];
       simpl in *; inversion H2; intro Heq; inversion Heq; lia].
  - destruct sv;
      [destruct (Hz1f eq_refl) as [_ Ho1]; destruct (Hz2f eq_refl) as [_ Ho2];
       pose proof (Hsame eq_refl eq_refl eq_refl); simpl in *; f_equal; lia
      |destruct n1, n2; simpl; try exact I;
       pose proof (Hdiff eq_refl eq_refl eq_refl); simpl in *; intro Heq; inversion Heq; contradiction].
Qed.

Theorem memvar_loc_eq_nullable_upstream_unsound :
  memvar_loc_eq_nullable true true false true true = CmpTrue /\
  memvar_loc_eq_nullable_upstream true true false true true = CmpFalse.
Proof. split; reflexivity. Qed.

(** [MemVar] [CREF] initialization ([MemVar.ml:541,899], [Cvalues.ml:175]). *)
Definition memvar_cref_initialized (sinit_p : bool) : bool := sinit_p.
Definition memvar_cref_initialized_upstream (_sinit_p : bool) : bool := true.

Theorem memvar_cref_initialized_sound : forall sinit_p, memvar_cref_initialized sinit_p = sinit_p.
Proof. reflexivity. Qed.

Theorem memvar_cref_initialized_upstream_unsound :
  memvar_cref_initialized false = false /\ memvar_cref_initialized_upstream false = true.
Proof. split; reflexivity. Qed.

(** [MemVar] [valid_base] const-correctness ([MemVar.ml:745-755]). *)
Definition memvar_valid_base (is_const for_write allocated : bool) : bool :=
  allocated && negb (is_const && for_write).
Definition memvar_valid_base_upstream (is_glob is_const for_write allocated : bool) : bool :=
  allocated && negb (is_glob && is_const && for_write).

Theorem memvar_valid_base_sound : forall alloc p n is_const allocated,
  0 < n -> a_base p <> 0 -> (is_const = true <-> a_base p < 0) ->
  (allocated = true <-> 0 <= a_offset p /\ a_offset p + n <= alloc (a_base p)) ->
  memvar_valid_base is_const true allocated = valid_rw alloc p n /\
  memvar_valid_base is_const false allocated = valid_rd alloc p n.
Proof.
  intros alloc p n is_const allocated Hn Hnz Hconst Halloc.
  split; apply eq_true_iff_eq; unfold memvar_valid_base.
  - rewrite andb_true_iff, negb_true_iff, andb_true_r, valid_rw_spec, Halloc.
    destruct is_const; simpl.
    + assert (Hneg : a_base p < 0) by (apply Hconst; reflexivity).
      split; [intros [_ H]; discriminate | lia].
    + assert (Hnneg : ~ a_base p < 0) by (intro H; apply Hconst in H; discriminate).
      split; [intros [[Hlo Hhi] _]; right; lia | intros [| [_ [Hlo Hhi]]]; lia].
  - rewrite andb_true_iff, andb_false_r, valid_rd_spec, Halloc. simpl.
    split; [intros [[Hlo Hhi] _]; right; lia | intros [| [_ [Hlo Hhi]]]; lia].
Qed.

Theorem memvar_valid_base_upstream_unsound_const_local :
  memvar_valid_base true true true = false /\ memvar_valid_base_upstream false true true true = true.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* 4. Typed+cast Model (MemTyped.Unsafe vs. Byte-Aware Memory)               *)
(* ========================================================================= *)

Inductive cast_mode : Type := CM_NoCast | CM_Fits | CM_Unsafe.

Definition cast_mode_eqb (m1 m2 : cast_mode) : bool :=
  match m1, m2 with CM_NoCast, CM_NoCast | CM_Fits, CM_Fits | CM_Unsafe, CM_Unsafe => true | _, _ => false end.

Definition typed_cast_sound (src_chunk dst_chunk : chunk_kind) : bool := chunk_eqb src_chunk dst_chunk.
Definition split_typed_heap : Type := chunk_kind -> typed_mem.
Definition sth_read (h : split_typed_heap) (c : chunk_kind) (p : wp_addr) : Z := h c p.
Definition sth_write (h : split_typed_heap) (c : chunk_kind) (p : wp_addr) (v : Z) : split_typed_heap :=
  fun c' => if chunk_eqb c c' then tm_write (h c') p v else h c'.

Definition typed_cast_read_after_write
  (mode : cast_mode) (src_chunk dst_chunk : chunk_kind)
  (h : split_typed_heap) (p : wp_addr) (new_val : Z) : option Z :=
  match mode with
  | CM_NoCast | CM_Fits =>
      if typed_cast_sound src_chunk dst_chunk
      then Some (sth_read (sth_write h src_chunk p new_val) dst_chunk p) else None
  | CM_Unsafe => None
  end.

(** Faithful model of upstream [MemTyped.ml:933-937] ([Typed+cast]). *)
Definition typed_cast_unsafe_read_after_write_upstream
  (write_chunk read_chunk : chunk_kind) (h : split_typed_heap) (p : wp_addr) (new_val : Z) : Z :=
  sth_read (sth_write h write_chunk p new_val) read_chunk p.

Theorem sth_read_write_same_chunk : forall h c p v, sth_read (sth_write h c p v) c p = v.
Proof. intros h c p v. unfold sth_read, sth_write. rewrite chunk_eqb_refl, tm_read_write_same. reflexivity. Qed.

Theorem sth_read_write_diff_chunk : forall h c1 c2 p q v,
  c1 <> c2 -> sth_read (sth_write h c1 p v) c2 q = sth_read h c2 q.
Proof.
  intros h c1 c2 p q v Hneq. unfold sth_read, sth_write.
  destruct (chunk_eqb c1 c2) eqn:Heq; [apply chunk_eqb_spec in Heq; contradiction | reflexivity].
Qed.

Theorem typed_cast_sound_spec : forall c1 c2, typed_cast_sound c1 c2 = true <-> c1 = c2.
Proof. intros c1 c2. unfold typed_cast_sound. apply chunk_eqb_spec. Qed.

Theorem typed_cast_read_after_write_sound : forall mode c1 c2 h p v r,
  typed_cast_read_after_write mode c1 c2 h p v = Some r -> r = v.
Proof.
  intros [] c1 c2 h p v r H; simpl in H; try discriminate;
    destruct (typed_cast_sound c1 c2) eqn:Hs; try discriminate;
    apply typed_cast_sound_spec in Hs; subst;
    rewrite sth_read_write_same_chunk in H; inversion H; reflexivity.
Qed.

(** Little-endian 32-bit byte-aware heap demonstrating true C99 behavior. *)
Definition byte_heap : Type := wp_addr -> Z.

Definition bh_write_u32_le (bh : byte_heap) (p : wp_addr) (v : Z) : byte_heap :=
  let b0 := Z.modulo v 256 in let b1 := Z.modulo (Z.div v 256) 256 in
  let b2 := Z.modulo (Z.div v 65536) 256 in let b3 := Z.modulo (Z.div v 16777216) 256 in
  tm_write (tm_write (tm_write (tm_write bh p b0)
    (addr_shift p 1) b1) (addr_shift p 2) b2) (addr_shift p 3) b3.

Definition bh_read_s32_le (bh : byte_heap) (p : wp_addr) : Z :=
  let u := bh p + 256 * bh (addr_shift p 1) +
           65536 * bh (addr_shift p 2) + 16777216 * bh (addr_shift p 3) in
  if Z.ltb u 2147483648 then u else u - 4294967296.

Theorem bh_write_u32_read_s32_small : forall bh p v,
  0 <= v < 2147483648 -> bh_read_s32_le (bh_write_u32_le bh p v) p = v.
Proof.
  intros bh [b o] v Hv. unfold bh_read_s32_le, bh_write_u32_le.
  repeat (rewrite tm_read_write_same ||
          (rewrite tm_read_write_other by (unfold addr_shift; intro H; inversion H; lia))).
  assert (Hdecomp :
    v mod 256 + 256 * ((v / 256) mod 256) +
    65536 * ((v / 65536) mod 256) + 16777216 * ((v / 16777216) mod 256) = v).
  { pose proof (Z.div_mod v 256 ltac:(lia)) as H1.
    pose proof (Z.div_mod (v / 256) 256 ltac:(lia)) as H2.
    pose proof (Z.div_mod (v / 65536) 256 ltac:(lia)) as H3.
    rewrite Z.div_div in H2 by lia. replace (256 * 256) with 65536 in H2 by reflexivity.
    rewrite Z.div_div in H3 by lia. replace (65536 * 256) with 16777216 in H3 by reflexivity.
    assert (Hsmall : 0 <= v / 16777216 < 256)
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    rewrite (Z.mod_small (v / 16777216) 256 Hsmall). lia. }
  cbv zeta. rewrite Hdecomp.
  destruct (Z.ltb v 2147483648) eqn:Hlt; [reflexivity | apply Z.ltb_ge in Hlt; lia].
Qed.

Theorem typed_cast_unsafe_read_after_write_upstream_unsound :
  let h0 : split_typed_heap := fun _ _ => 1 in
  let bh0 : byte_heap := bh_write_u32_le (fun _ => 0) (mk_addr 1 0) 1 in
  let p := mk_addr 1 0 in
  typed_cast_unsafe_read_after_write_upstream CM_U32 CM_S32 h0 p 2 = 1 /\
  bh_read_s32_le (bh_write_u32_le bh0 p 2) p = 2 /\
  typed_cast_read_after_write CM_Unsafe CM_U32 CM_S32 h0 p 2 = None.
Proof. repeat split; reflexivity. Qed.
