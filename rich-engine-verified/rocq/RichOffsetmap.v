(** * RichOffsetmap: periodic offsetmaps of one block.

    Operations on the typed periodic slices of one memory block
    ([RichMemTypes.rich_offsetmap]) carrying integers, IEEE-754 floats and
    64-bit pointers with their [{ v_init; v_esc }] flags:
    - [rom_find]: read of a chunk at a range of offsets (join of the cells
      that cover the range);
    - [rom_update_strong] / [rom_update_weak]: write of a chunk at one
      offset / at a range of offsets;
    - [rom_kill]: forget a byte range (periodic slices are split);
    - [rom_join], [rom_widen], [rom_narrow], [rom_incl]: lattice;
    - [rom_mark_esc]: flag the cells that may point into freed bases.

    Soundness is stated against upstream [Memory.Mem.load] and
    [Memory.Mem.store]; every theorem of this file is closed under the
    global context or depends only on the axioms of the CompCert float
    library reached through [Mem.load] (the 4 standard [Stdlib.Reals]
    axioms). *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge
  CvalOffsetmapBridge.
From EngineVerified Require Import EngineTypes.
From EngineVerified Require EvalExprs.
From RichEngineVerified Require Import RichMemTypes.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation cvou := CvalOffsetmapBridge.cval_or_uninit.
Local Abbreviation mk_cvou := CvalOffsetmapBridge.mk_cvou.
Local Abbreviation cvou_flags := CvalOffsetmapBridge.cvou_flags.
Local Abbreviation cvou_val := CvalOffsetmapBridge.cvou_val.

(** ========================================================================= *)
(** Section 1: Cells of a slice                                               *)
(** ========================================================================= *)

Definition slice_end (s : rich_slice) : Z :=
  rs_ofs s + rs_count s * size_chunk (rs_chunk s).

Definition with_val (s : rich_slice) (x : cvou) : rich_slice :=
  mk_rs (rs_ofs s) (rs_count s) (rs_chunk s) (rs_sg s) x.

(** [o] is the offset of a cell of [s], read with chunk [chunk]. *)
Definition slice_has (s : rich_slice) (chunk : memory_chunk) (o : Z) : bool :=
  chunk_eqb (rs_chunk s) chunk && (rs_ofs s <=? o) && (o <? slice_end s)
  && ((o - rs_ofs s) mod size_chunk chunk =? 0).

Lemma mod0_divide : forall x sz, 0 < sz -> ((x mod sz =? 0) = true <-> (sz | x)).
Proof.
  intros x sz H. rewrite Z.eqb_eq. apply Z.mod_divide. lia.
Qed.

Lemma slice_has_cell : forall s chunk o,
  slice_has s chunk o = true ->
  rs_chunk s = chunk /\
  exists k, 0 <= k < rs_count s /\ o = rs_ofs s + k * size_chunk chunk.
Proof.
  intros s chunk o H. unfold slice_has in H.
  apply andb_prop in H. destruct H as [H Hm].
  apply andb_prop in H. destruct H as [H He].
  apply andb_prop in H. destruct H as [Hc Hl].
  apply chunk_eqb_eq in Hc. apply Z.leb_le in Hl. apply Z.ltb_lt in He.
  apply Z.eqb_eq in Hm. split; [exact Hc|]. subst chunk.
  unfold slice_end in He.
  pose proof (size_chunk_pos' (rs_chunk s)) as Hsz.
  pose proof (Z_div_mod_eq_full (o - rs_ofs s) (size_chunk (rs_chunk s))) as D.
  rewrite Hm in D.
  assert (P : 0 <= (o - rs_ofs s) / size_chunk (rs_chunk s)) by (apply Z.div_pos; lia).
  exists ((o - rs_ofs s) / size_chunk (rs_chunk s)).
  split; [split; [exact P | nia] | nia].
Qed.

Lemma slice_has_gamma : forall dead M blk s chunk o v,
  gamma_slice dead M blk s -> slice_has s chunk o = true ->
  Mem.load chunk M blk o = Some v ->
  gamma_cvou dead (rs_sg s) (rs_val s) v.
Proof.
  intros dead M blk s chunk o v G H L.
  destruct (slice_has_cell _ _ _ H) as (Ec & k & Hk & Eo). subst chunk o.
  exact (G k v Hk L).
Qed.

(** ========================================================================= *)
(** Section 2: Covering a range of cells                                      *)
(** ========================================================================= *)

(** [cover fuel m chunk o hi]: slices of [m] whose cells contain every
    offset [o, o + sz, o + 2 sz, ...] up to [hi]. *)
Fixpoint cover (fuel : nat) (m : rich_offsetmap) (chunk : memory_chunk) (o hi : Z)
    {struct fuel} : option (list rich_slice) :=
  if hi <? o then Some []
  else
    match fuel with
    | O => None
    | S f =>
        match find (fun s => slice_has s chunk o) m with
        | None => None
        | Some s =>
            match cover f m chunk (slice_end s) hi with
            | Some l => Some (s :: l)
            | None => None
            end
        end
    end.

Lemma cover_incl : forall fuel m chunk o hi l,
  cover fuel m chunk o hi = Some l -> forall s, In s l -> In s m.
Proof.
  induction fuel as [| fuel IH]; intros m chunk o hi l H s Hin; cbn [cover] in H.
  - destruct (hi <? o); [injection H as <-; contradiction | discriminate H].
  - destruct (hi <? o); [injection H as <-; contradiction |].
    destruct (find (fun s0 => slice_has s0 chunk o) m) as [s0|] eqn:F; [|discriminate H].
    destruct (cover fuel m chunk (slice_end s0) hi) as [l'|] eqn:C; [|discriminate H].
    injection H as <-. destruct Hin as [<- | Hin].
    + apply find_some in F. exact (proj1 F).
    + eapply IH; eauto.
Qed.

Lemma cover_sound : forall fuel m chunk o hi l,
  cover fuel m chunk o hi = Some l ->
  forall p, o <= p <= hi -> (size_chunk chunk | p - o) ->
  exists s, In s l /\ slice_has s chunk p = true.
Proof.
  induction fuel as [| fuel IH]; intros m chunk o hi l H p Hp Hd; cbn [cover] in H.
  - destruct (hi <? o) eqn:E; [apply Z.ltb_lt in E; lia | discriminate H].
  - destruct (hi <? o) eqn:E; [apply Z.ltb_lt in E; lia |].
    destruct (find (fun s0 => slice_has s0 chunk o) m) as [s|] eqn:F; [|discriminate H].
    destruct (cover fuel m chunk (slice_end s) hi) as [l'|] eqn:C; [|discriminate H].
    injection H as <-. apply find_some in F. destruct F as [_ Hs].
    pose proof (size_chunk_pos' chunk) as Hsz.
    pose proof Hs as Hs0. unfold slice_has in Hs0.
    apply andb_prop in Hs0. destruct Hs0 as [Hs0 Hm].
    apply andb_prop in Hs0. destruct Hs0 as [Hs0 He].
    apply andb_prop in Hs0. destruct Hs0 as [Hc Hl].
    apply Z.leb_le in Hl. apply Z.ltb_lt in He.
    apply (mod0_divide _ _ Hsz) in Hm.
    destruct (Z_lt_le_dec p (slice_end s)) as [Lt | Ge].
    + exists s. split; [left; reflexivity|]. unfold slice_has.
      rewrite Hc. cbn [andb].
      assert (A : (rs_ofs s <=? p) = true) by (apply Z.leb_le; lia).
      assert (B : (p <? slice_end s) = true) by (apply Z.ltb_lt; lia).
      rewrite A, B. cbn [andb]. apply (mod0_divide _ _ Hsz).
      replace (p - rs_ofs s) with ((p - o) + (o - rs_ofs s)) by lia.
      apply Z.divide_add_r; assumption.
    + destruct (IH m chunk (slice_end s) hi l' C p) as (s' & I1 & I2); [lia | |].
      * apply chunk_eqb_eq in Hc. unfold slice_end. rewrite Hc.
        replace (p - (rs_ofs s + rs_count s * size_chunk chunk))
          with ((p - o) + ((o - rs_ofs s) + (- rs_count s) * size_chunk chunk)) by lia.
        apply Z.divide_add_r; [exact Hd|].
        apply Z.divide_add_r; [exact Hm|]. apply Z.divide_factor_r.
      * exists s'. split; [right; exact I1 | exact I2].
Qed.

(** Join of the values of a list of slices, reread at signedness [sg]. *)
Definition fold_vals (chunk : memory_chunk) (sg : bool) (l : list rich_slice) : cvou :=
  fold_right
    (fun s acc => cvou_join (cvou_reread chunk (rs_sg s) sg (rs_val s)) acc)
    cvou_bot l.

Lemma fold_vals_wf : forall chunk sg l,
  Forall wf_slice l -> wf_cvou (fold_vals chunk sg l).
Proof.
  intros chunk sg l H. induction H as [| s l Hs _ IH]; cbn [fold_vals fold_right].
  - apply cvou_bot_wf.
  - apply cvou_join_wf; [apply cvou_reread_wf; exact (proj2 Hs) | exact IH].
Qed.

Lemma fold_vals_sound : forall dead chunk sg l s v,
  Forall wf_slice l -> In s l -> chunk_ok chunk = true ->
  Val.has_type v (type_of_chunk chunk) ->
  gamma_cvou dead (rs_sg s) (rs_val s) v ->
  gamma_cvou dead sg (fold_vals chunk sg l) v.
Proof.
  intros dead chunk sg l s v H. induction H as [| s0 l Hs0 Hl IH]; intros Hin Ok Ht G.
  - contradiction.
  - cbn [fold_vals fold_right]. fold (fold_vals chunk sg l).
    assert (W0 : wf_cvou (cvou_reread chunk (rs_sg s0) sg (rs_val s0)))
      by (apply cvou_reread_wf; exact (proj2 Hs0)).
    assert (W1 : wf_cvou (fold_vals chunk sg l)) by (apply fold_vals_wf; exact Hl).
    destruct Hin as [<- | Hin].
    + apply gamma_cvou_join_l; [exact W0 | exact W1 |].
      apply gamma_cvou_reread; [exact Ok | exact Ht | exact (proj2 Hs0) | exact G].
    + apply gamma_cvou_join_r; [exact W0 | exact W1 | apply IH; assumption].
Qed.

(** ========================================================================= *)
(** Section 3: Reads                                                          *)
(** ========================================================================= *)

Definition rom_find (chunk : memory_chunk) (sg : bool) (lo hi : Z)
    (m : rich_offsetmap) : option cvou :=
  if chunk_ok chunk && (lo mod size_chunk chunk =? 0) then
    match cover (S (length m)) m chunk lo hi with
    | Some l => Some (fold_vals chunk sg l)
    | None => None
    end
  else None.

Lemma wf_rom_incl : forall m l,
  wf_rom m -> (forall s, In s l -> In s m) -> Forall wf_slice l.
Proof.
  intros m l W H. apply Forall_forall. intros s Hs.
  unfold wf_rom in W. rewrite Forall_forall in W. exact (W s (H s Hs)).
Qed.

Theorem rom_find_wf : forall chunk sg lo hi m x,
  wf_rom m -> rom_find chunk sg lo hi m = Some x -> wf_cvou x.
Proof.
  intros chunk sg lo hi m x W H. unfold rom_find in H.
  destruct (chunk_ok chunk && (lo mod size_chunk chunk =? 0)); [|discriminate H].
  destruct (cover (S (length m)) m chunk lo hi) as [l|] eqn:C; [|discriminate H].
  injection H as <-. apply fold_vals_wf.
  eapply wf_rom_incl; [exact W | eapply cover_incl; exact C].
Qed.

Theorem rom_find_sound : forall dead M blk chunk sg lo hi m x o v,
  wf_rom m -> gamma_rom dead M blk m ->
  rom_find chunk sg lo hi m = Some x ->
  lo <= o <= hi -> Mem.load chunk M blk o = Some v ->
  gamma_cvou dead sg x v.
Proof.
  intros dead M blk chunk sg lo hi m x o v W G H Ho L. unfold rom_find in H.
  destruct (chunk_ok chunk && (lo mod size_chunk chunk =? 0)) eqn:E; [|discriminate H].
  apply andb_prop in E. destruct E as [Ok Hlo].
  destruct (cover (S (length m)) m chunk lo hi) as [l|] eqn:C; [|discriminate H].
  injection H as <-.
  pose proof (size_chunk_pos' chunk) as Hsz.
  apply (mod0_divide _ _ Hsz) in Hlo.
  assert (Ha : (size_chunk chunk | o)).
  { pose proof (Mem.load_valid_access _ _ _ _ _ L) as [_ A].
    rewrite (chunk_ok_align _ Ok) in A. exact A. }
  destruct (cover_sound _ _ _ _ _ _ C o Ho) as (s & I1 & I2).
  { apply Z.divide_sub_r; assumption. }
  assert (Hin : In s m) by (eapply cover_incl; eauto).
  eapply fold_vals_sound; [| exact I1 | exact Ok | eapply Mem.load_type; exact L |].
  - eapply wf_rom_incl; [exact W | eapply cover_incl; exact C].
  - eapply slice_has_gamma; [| exact I2 | exact L].
    unfold gamma_rom in G. rewrite Forall_forall in G. exact (G s Hin).
Qed.

(** ========================================================================= *)
(** Section 4: Killing a byte range                                           *)
(** ========================================================================= *)

(** Cells of [s] that do not meet the byte range [lo, hi): a prefix and a
    suffix of the slice. *)
Definition rs_kill (lo hi : Z) (s : rich_slice) : list rich_slice :=
  let sz := size_chunk (rs_chunk s) in
  let kp := Z.max 0 (Z.min (rs_count s) ((lo - rs_ofs s) / sz)) in
  let ks := Z.max 0 ((hi - rs_ofs s + sz - 1) / sz) in
  (if 0 <? kp
   then [mk_rs (rs_ofs s) kp (rs_chunk s) (rs_sg s) (rs_val s)] else []) ++
  (if ks <? rs_count s
   then [mk_rs (rs_ofs s + ks * sz) (rs_count s - ks) (rs_chunk s) (rs_sg s) (rs_val s)]
   else []).

Definition rom_kill (lo hi : Z) (m : rich_offsetmap) : rich_offsetmap :=
  flat_map (rs_kill lo hi) m.

Lemma rs_kill_wf : forall lo hi s, wf_slice s -> Forall wf_slice (rs_kill lo hi s).
Proof.
  intros lo hi s W. unfold rs_kill. apply Forall_app. split.
  - destruct (0 <? _); constructor; [exact W | constructor].
  - destruct (_ <? rs_count s); constructor; [exact W | constructor].
Qed.

Lemma rom_kill_wf : forall lo hi m, wf_rom m -> wf_rom (rom_kill lo hi m).
Proof.
  intros lo hi m W. unfold rom_kill, wf_rom in *.
  induction W as [| s m Hs _ IH]; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [apply rs_kill_wf; exact Hs | exact IH].
Qed.

Lemma rs_kill_sound : forall dead M M' blk lo hi s,
  (forall chunk o, o + size_chunk chunk <= lo \/ hi <= o ->
     Mem.load chunk M' blk o = Mem.load chunk M blk o) ->
  gamma_slice dead M blk s -> Forall (gamma_slice dead M' blk) (rs_kill lo hi s).
Proof.
  intros dead M M' blk lo hi s U G. unfold rs_kill.
  pose proof (size_chunk_pos' (rs_chunk s)) as Hsz.
  set (sz := size_chunk (rs_chunk s)) in *.
  apply Forall_app. split.
  - destruct (0 <? Z.max 0 (Z.min (rs_count s) ((lo - rs_ofs s) / sz))) eqn:E;
      [|constructor].
    apply Z.ltb_lt in E. constructor; [|constructor].
    intros k v Hk L. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *. fold sz in L.
    pose proof (Z.mul_div_le (lo - rs_ofs s) sz Hsz) as D.
    assert (K1 : k + 1 <= (lo - rs_ofs s) / sz) by lia.
    rewrite U in L by (left; fold sz; nia).
    apply (G k v); [lia | exact L].
  - destruct (Z.max 0 ((hi - rs_ofs s + sz - 1) / sz) <? rs_count s) eqn:E; [|constructor].
    apply Z.ltb_lt in E. constructor; [|constructor].
    intros k v Hk L. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *. fold sz in L.
    set (ks := Z.max 0 ((hi - rs_ofs s + sz - 1) / sz)) in *.
    pose proof (Z_div_mod_eq_full (hi - rs_ofs s + sz - 1) sz) as D.
    pose proof (Z.mod_pos_bound (hi - rs_ofs s + sz - 1) sz Hsz) as B.
    assert (K1 : (hi - rs_ofs s + sz - 1) / sz <= ks) by (unfold ks; lia).
    assert (K0 : 0 <= ks) by (unfold ks; lia).
    rewrite U in L by (right; nia).
    replace (rs_ofs s + ks * sz + k * sz) with (rs_ofs s + (ks + k) * sz) in L by ring.
    apply (G (ks + k) v); [lia | exact L].
Qed.

Lemma rom_kill_sound : forall dead M M' blk lo hi m,
  (forall chunk o, o + size_chunk chunk <= lo \/ hi <= o ->
     Mem.load chunk M' blk o = Mem.load chunk M blk o) ->
  gamma_rom dead M blk m -> gamma_rom dead M' blk (rom_kill lo hi m).
Proof.
  intros dead M M' blk lo hi m U G. unfold rom_kill, gamma_rom in *.
  induction G as [| s m Hs _ IH]; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [eapply rs_kill_sound; eauto | exact IH].
Qed.

(** ========================================================================= *)
(** Section 5: Writes                                                         *)
(** ========================================================================= *)

Definition rom_update_strong (chunk : memory_chunk) (sg : bool) (o : Z) (x : cvou)
    (m : rich_offsetmap) : rich_offsetmap :=
  mk_rs o 1 chunk sg x :: rom_kill o (o + size_chunk chunk) m.

Theorem rom_update_strong_wf : forall chunk sg o x m,
  chunk_ok chunk = true -> wf_cvou x -> wf_rom m ->
  wf_rom (rom_update_strong chunk sg o x m).
Proof.
  intros chunk sg o x m Ok Wx W. constructor; [split; assumption|].
  apply rom_kill_wf. exact W.
Qed.

Theorem rom_update_strong_sound : forall dead M M' blk chunk sg o x v m,
  gamma_rom dead M blk m ->
  Mem.store chunk M blk o v = Some M' ->
  gamma_cvou dead sg x (Val.load_result chunk v) ->
  gamma_rom dead M' blk (rom_update_strong chunk sg o x m).
Proof.
  intros dead M M' blk chunk sg o x v m G S Gx. constructor.
  - intros k w Hk L. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *.
    assert (k = 0) by lia. subst k.
    replace (o + 0 * size_chunk chunk) with o in L by lia.
    rewrite (Mem.load_store_same _ _ _ _ _ _ S) in L. injection L as <-. exact Gx.
  - eapply rom_kill_sound; [|exact G].
    intros chunk' o' D. eapply Mem.load_store_other; [exact S|].
    right. lia.
Qed.

(** Write at an offset of [lo, hi]: the slices of the same chunk whose
    cells are aligned are joined with the written value, the other slices
    lose the bytes that may be overwritten. *)
Definition rs_weak (chunk : memory_chunk) (sg : bool) (lo hi : Z) (x : cvou)
    (s : rich_slice) : list rich_slice :=
  if chunk_eqb (rs_chunk s) chunk && (rs_ofs s mod size_chunk chunk =? 0)
     && chunk_ok chunk
  then [with_val s (cvou_join (rs_val s) (cvou_reread chunk sg (rs_sg s) x))]
  else rs_kill lo (hi + size_chunk chunk) s.

Definition rom_update_weak (chunk : memory_chunk) (sg : bool) (lo hi : Z) (x : cvou)
    (m : rich_offsetmap) : rich_offsetmap :=
  flat_map (rs_weak chunk sg lo hi x) m.

Theorem rom_update_weak_wf : forall chunk sg lo hi x m,
  wf_cvou x -> wf_rom m -> wf_rom (rom_update_weak chunk sg lo hi x m).
Proof.
  intros chunk sg lo hi x m Wx W. unfold rom_update_weak, wf_rom in *.
  induction W as [| s m Hs _ IH]; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [|exact IH]. unfold rs_weak.
  destruct (chunk_eqb (rs_chunk s) chunk && (rs_ofs s mod size_chunk chunk =? 0)
            && chunk_ok chunk).
  - constructor; [|constructor]. split; [exact (proj1 Hs)|].
    apply cvou_join_wf; [exact (proj2 Hs) | apply cvou_reread_wf; exact Wx].
  - apply rs_kill_wf. exact Hs.
Qed.

Theorem rom_update_weak_sound : forall dead M M' blk chunk sg lo hi o x v m,
  wf_cvou x -> wf_rom m ->
  gamma_rom dead M blk m ->
  Mem.store chunk M blk o v = Some M' -> lo <= o <= hi ->
  gamma_cvou dead sg x (Val.load_result chunk v) ->
  gamma_rom dead M' blk (rom_update_weak chunk sg lo hi x m).
Proof.
  intros dead M M' blk chunk sg lo hi o x v m Wx W G S Ho Gx.
  unfold rom_update_weak, gamma_rom, wf_rom in *.
  induction G as [| s m Hs _ IH]; cbn [flat_map]; [constructor|].
  inversion W as [| s0 m0 Ws Wm]; subst.
  apply Forall_app. split; [|apply IH; exact Wm]. unfold rs_weak.
  destruct (chunk_eqb (rs_chunk s) chunk && (rs_ofs s mod size_chunk chunk =? 0)
            && chunk_ok chunk) eqn:E.
  - apply andb_prop in E. destruct E as [E Ok]. apply andb_prop in E. destruct E as [Ec Em].
    apply chunk_eqb_eq in Ec.
    pose proof (size_chunk_pos' chunk) as Hsz.
    apply (mod0_divide _ _ Hsz) in Em.
    assert (Ha : (size_chunk chunk | o)).
    { pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ S) as [_ A].
      rewrite (chunk_ok_align _ Ok) in A. exact A. }
    assert (Wr : wf_cvou (cvou_reread chunk sg (rs_sg s) x)) by (apply cvou_reread_wf; exact Wx).
    constructor; [|constructor].
    intros k w Hk L. unfold with_val in *.
    cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *. rewrite Ec in L.
    destruct (Z.eq_dec (rs_ofs s + k * size_chunk chunk) o) as [Eo | Ne].
    + rewrite Eo in L. rewrite (Mem.load_store_same _ _ _ _ _ _ S) in L. injection L as <-.
      apply gamma_cvou_join_r; [exact (proj2 Ws) | exact Wr |].
      apply gamma_cvou_reread;
        [exact Ok | apply Val.load_result_type | exact Wx | exact Gx].
    + destruct Em as [q1 Eq1]. destruct Ha as [q2 Eq2].
      assert (D : q1 + k <> q2).
      { intro Eq. apply Ne. rewrite Eq1, Eq2, <- Eq. ring. }
      assert (D2 : q1 + k + 1 <= q2 \/ q2 + 1 <= q1 + k) by lia.
      rewrite (Mem.load_store_other _ _ _ _ _ _ S) in L
        by (right; destruct D2; [left | right]; nia).
      apply gamma_cvou_join_l; [exact (proj2 Ws) | exact Wr |].
      apply (Hs k w); [exact Hk | rewrite Ec; exact L].
  - eapply rs_kill_sound; [|exact Hs].
    intros chunk' o' D. eapply Mem.load_store_other; [exact S|]. right. lia.
Qed.

(** ========================================================================= *)
(** Section 6: Lattice                                                        *)
(** ========================================================================= *)

(** Value of the cells of [m] that cover every cell of [s]. *)
Definition covered_val (m : rich_offsetmap) (s : rich_slice) : option cvou :=
  match cover (S (length m)) m (rs_chunk s) (rs_ofs s)
          (rs_ofs s + (rs_count s - 1) * size_chunk (rs_chunk s)) with
  | Some l => Some (fold_vals (rs_chunk s) (rs_sg s) l)
  | None => None
  end.

Lemma covered_val_wf : forall m s x,
  wf_rom m -> covered_val m s = Some x -> wf_cvou x.
Proof.
  intros m s x W H. unfold covered_val in H.
  destruct (cover _ m _ _ _) as [l|] eqn:C; [|discriminate H]. injection H as <-.
  apply fold_vals_wf. eapply wf_rom_incl; [exact W | eapply cover_incl; exact C].
Qed.

Lemma covered_val_sound : forall dead M blk m s x,
  wf_rom m -> gamma_rom dead M blk m -> chunk_ok (rs_chunk s) = true ->
  covered_val m s = Some x -> gamma_slice dead M blk (with_val s x).
Proof.
  intros dead M blk m s x W G Ok H. unfold covered_val in H.
  destruct (cover _ m _ _ _) as [l|] eqn:C; [|discriminate H]. injection H as <-.
  intros k v Hk L. unfold with_val in *. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *.
  pose proof (size_chunk_pos' (rs_chunk s)) as Hsz.
  destruct (cover_sound _ _ _ _ _ _ C (rs_ofs s + k * size_chunk (rs_chunk s)))
    as (s' & I1 & I2).
  { nia. }
  { replace (rs_ofs s + k * size_chunk (rs_chunk s) - rs_ofs s)
      with (k * size_chunk (rs_chunk s)) by lia.
    apply Z.divide_factor_r. }
  assert (Hin : In s' m) by (eapply cover_incl; eauto).
  eapply fold_vals_sound; [| exact I1 | exact Ok | eapply Mem.load_type; exact L |].
  - eapply wf_rom_incl; [exact W | eapply cover_incl; exact C].
  - eapply slice_has_gamma; [| exact I2 | exact L].
    unfold gamma_rom in G. rewrite Forall_forall in G. exact (G s' Hin).
Qed.

Definition geom_covers (r : rich_offsetmap) (s : rich_slice) : bool :=
  match covered_val r s with
  | Some _ => true
  | None => false
  end.

Definition merge_new (f : cvou -> cvou -> cvou) (m1 : rich_offsetmap)
    (s2 : rich_slice) : list rich_slice :=
  match covered_val m1 s2 with
  | Some x => [with_val s2 (f x (rs_val s2))]
  | None => []
  end.

Definition merge_old (f : cvou -> cvou -> cvou) (r2 m2 : rich_offsetmap)
    (s1 : rich_slice) : list rich_slice :=
  if geom_covers r2 s1 then []
  else
    match covered_val m2 s1 with
    | Some x => [with_val s1 (f (rs_val s1) x)]
    | None => []
    end.

(** [rom_merge f m1 m2] ([m1] is the old state): the slices of [m2] whose
    cells are covered by [m1], then the slices of [m1] covered by [m2] and
    not already covered by the result. *)
Definition rom_merge (f : cvou -> cvou -> cvou) (m1 m2 : rich_offsetmap)
    : rich_offsetmap :=
  flat_map (merge_new f m1) m2 ++
  flat_map (merge_old f (flat_map (merge_new f m1) m2) m2) m1.

Definition f_wf (f : cvou -> cvou -> cvou) : Prop :=
  forall a b, wf_cvou a -> wf_cvou b -> wf_cvou (f a b).

Definition f_sound_l (f : cvou -> cvou -> cvou) : Prop :=
  forall dead sg a b v, wf_cvou a -> wf_cvou b ->
    gamma_cvou dead sg a v -> gamma_cvou dead sg (f a b) v.

Definition f_sound_r (f : cvou -> cvou -> cvou) : Prop :=
  forall dead sg a b v, wf_cvou a -> wf_cvou b ->
    gamma_cvou dead sg b v -> gamma_cvou dead sg (f a b) v.

Lemma Forall_flat_map_intro : forall (A B : Type) (P : B -> Prop) (g : A -> list B) l,
  (forall a, In a l -> Forall P (g a)) -> Forall P (flat_map g l).
Proof.
  intros A B P g l. induction l as [| a l IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [apply H; left; reflexivity|].
  apply IH. intros a' Ha. apply H. right. exact Ha.
Qed.

Lemma rom_merge_wf : forall f m1 m2,
  f_wf f -> wf_rom m1 -> wf_rom m2 -> wf_rom (rom_merge f m1 m2).
Proof.
  intros f m1 m2 Hf W1 W2. unfold rom_merge, wf_rom. apply Forall_app. split.
  - apply Forall_flat_map_intro. intros s2 Hin. unfold merge_new.
    destruct (covered_val m1 s2) as [x|] eqn:C; constructor; [|constructor].
    pose proof W2 as W2'. unfold wf_rom in W2'. rewrite Forall_forall in W2'.
    destruct (W2' s2 Hin) as [Ok Wv].
    split; [exact Ok | apply Hf; [exact (covered_val_wf m1 s2 x W1 C) | exact Wv]].
  - apply Forall_flat_map_intro. intros s1 Hin. unfold merge_old.
    destruct (geom_covers _ s1); [constructor|].
    destruct (covered_val m2 s1) as [x|] eqn:C; constructor; [|constructor].
    pose proof W1 as W1'. unfold wf_rom in W1'. rewrite Forall_forall in W1'.
    destruct (W1' s1 Hin) as [Ok Wv].
    split; [exact Ok | apply Hf; [exact Wv | exact (covered_val_wf m2 s1 x W2 C)]].
Qed.

Lemma gamma_slice_with_val : forall dead M blk s x y,
  (forall v, gamma_cvou dead (rs_sg s) x v -> gamma_cvou dead (rs_sg s) y v) ->
  gamma_slice dead M blk (with_val s x) -> gamma_slice dead M blk (with_val s y).
Proof.
  intros dead M blk s x y H G k v Hk L. unfold with_val in *.
  cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *. apply H. exact (G k v Hk L).
Qed.

Lemma with_val_id : forall s, with_val s (rs_val s) = s.
Proof. intros [o c ch sg v]. reflexivity. Qed.

Lemma rom_merge_sound_l : forall f dead M blk m1 m2,
  f_sound_l f -> wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m1 -> gamma_rom dead M blk (rom_merge f m1 m2).
Proof.
  intros f dead M blk m1 m2 Hf W1 W2 G. unfold rom_merge, gamma_rom. apply Forall_app.
  pose proof W1 as W1'. unfold wf_rom in W1'. rewrite Forall_forall in W1'.
  pose proof W2 as W2'. unfold wf_rom in W2'. rewrite Forall_forall in W2'.
  split.
  - apply Forall_flat_map_intro. intros s2 Hin. unfold merge_new.
    destruct (covered_val m1 s2) as [x|] eqn:C; constructor; [|constructor].
    destruct (W2' s2 Hin) as [Ok Wv].
    eapply gamma_slice_with_val; [| exact (covered_val_sound dead M blk m1 s2 x W1 G Ok C)].
    intros v Gv. apply Hf; [exact (covered_val_wf m1 s2 x W1 C) | exact Wv | exact Gv].
  - apply Forall_flat_map_intro. intros s1 Hin. unfold merge_old.
    destruct (geom_covers _ s1); [constructor|].
    destruct (covered_val m2 s1) as [x|] eqn:C; constructor; [|constructor].
    destruct (W1' s1 Hin) as [Ok Wv].
    eapply gamma_slice_with_val with (x := rs_val s1).
    + intros v Gv. apply Hf; [exact Wv | exact (covered_val_wf m2 s1 x W2 C) | exact Gv].
    + rewrite with_val_id. unfold gamma_rom in G. rewrite Forall_forall in G.
      exact (G s1 Hin).
Qed.

Lemma rom_merge_sound_r : forall f dead M blk m1 m2,
  f_sound_r f -> wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m2 -> gamma_rom dead M blk (rom_merge f m1 m2).
Proof.
  intros f dead M blk m1 m2 Hf W1 W2 G. unfold rom_merge, gamma_rom. apply Forall_app.
  pose proof W1 as W1'. unfold wf_rom in W1'. rewrite Forall_forall in W1'.
  pose proof W2 as W2'. unfold wf_rom in W2'. rewrite Forall_forall in W2'.
  split.
  - apply Forall_flat_map_intro. intros s2 Hin. unfold merge_new.
    destruct (covered_val m1 s2) as [x|] eqn:C; constructor; [|constructor].
    destruct (W2' s2 Hin) as [Ok Wv].
    eapply gamma_slice_with_val with (x := rs_val s2).
    + intros v Gv. apply Hf; [exact (covered_val_wf m1 s2 x W1 C) | exact Wv | exact Gv].
    + rewrite with_val_id. unfold gamma_rom in G. rewrite Forall_forall in G.
      exact (G s2 Hin).
  - apply Forall_flat_map_intro. intros s1 Hin. unfold merge_old.
    destruct (geom_covers _ s1); [constructor|].
    destruct (covered_val m2 s1) as [x|] eqn:C; constructor; [|constructor].
    destruct (W1' s1 Hin) as [Ok Wv].
    eapply gamma_slice_with_val; [| exact (covered_val_sound dead M blk m2 s1 x W2 G Ok C)].
    intros v Gv. apply Hf; [exact Wv | exact (covered_val_wf m2 s1 x W2 C) | exact Gv].
Qed.

Definition rom_join (m1 m2 : rich_offsetmap) : rich_offsetmap :=
  rom_merge cvou_join m1 m2.

Definition rom_widen (hints : list Z) (m1 m2 : rich_offsetmap) : rich_offsetmap :=
  rom_merge (cvou_widen hints) m1 m2.

Theorem rom_join_wf : forall m1 m2, wf_rom m1 -> wf_rom m2 -> wf_rom (rom_join m1 m2).
Proof. intros. apply rom_merge_wf; auto. exact cvou_join_wf. Qed.

Theorem rom_widen_wf : forall h m1 m2, wf_rom m1 -> wf_rom m2 -> wf_rom (rom_widen h m1 m2).
Proof. intros. apply rom_merge_wf; auto. exact (cvou_widen_wf h). Qed.

Theorem rom_join_sound_l : forall dead M blk m1 m2,
  wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m1 -> gamma_rom dead M blk (rom_join m1 m2).
Proof.
  intros. apply rom_merge_sound_l; auto.
  intros d sg a b v Wa Wb G. apply gamma_cvou_join_l; assumption.
Qed.

Theorem rom_join_sound_r : forall dead M blk m1 m2,
  wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m2 -> gamma_rom dead M blk (rom_join m1 m2).
Proof.
  intros. apply rom_merge_sound_r; auto.
  intros d sg a b v Wa Wb G. apply gamma_cvou_join_r; assumption.
Qed.

Theorem rom_widen_sound_l : forall dead M blk h m1 m2,
  wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m1 -> gamma_rom dead M blk (rom_widen h m1 m2).
Proof.
  intros. apply rom_merge_sound_l; auto.
  intros d sg a b v Wa Wb G. apply gamma_cvou_widen_l; assumption.
Qed.

Theorem rom_widen_sound_r : forall dead M blk h m1 m2,
  wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m2 -> gamma_rom dead M blk (rom_widen h m1 m2).
Proof.
  intros. apply rom_merge_sound_r; auto.
  intros d sg a b v Wa Wb G. apply gamma_cvou_widen_r; assumption.
Qed.

Definition rom_incl (m1 m2 : rich_offsetmap) : bool :=
  forallb
    (fun s2 =>
       match covered_val m1 s2 with
       | Some x => cvou_incl x (rs_val s2)
       | None => false
       end) m2.

Theorem rom_incl_sound : forall dead M blk m1 m2,
  wf_rom m1 -> wf_rom m2 -> rom_incl m1 m2 = true ->
  gamma_rom dead M blk m1 -> gamma_rom dead M blk m2.
Proof.
  intros dead M blk m1 m2 W1 W2 H G. unfold rom_incl in H. rewrite forallb_forall in H.
  unfold gamma_rom. apply Forall_forall. intros s2 Hin. specialize (H s2 Hin).
  unfold wf_rom in W2. rewrite Forall_forall in W2. destruct (W2 s2 Hin) as [Ok Wv].
  destruct (covered_val m1 s2) as [x|] eqn:C; [|discriminate H].
  rewrite <- (with_val_id s2).
  eapply gamma_slice_with_val; [| exact (covered_val_sound dead M blk m1 s2 x W1 G Ok C)].
  intros v Gv. eapply gamma_cvou_incl; [exact (covered_val_wf m1 s2 x W1 C) | exact Wv | exact H | exact Gv].
Qed.

Definition rom_narrow (m1 m2 : rich_offsetmap) : rich_offsetmap :=
  map (fun s1 =>
         match covered_val m2 s1 with
         | Some x => with_val s1 (cvou_narrow (rs_val s1) x)
         | None => s1
         end) m1.

Theorem rom_narrow_wf : forall m1 m2, wf_rom m1 -> wf_rom m2 -> wf_rom (rom_narrow m1 m2).
Proof.
  intros m1 m2 W1 W2. unfold rom_narrow, wf_rom in *. apply Forall_forall.
  intros s Hin. apply in_map_iff in Hin. destruct Hin as (s1 & E & Hin).
  rewrite Forall_forall in W1. destruct (W1 s1 Hin) as [Ok Wv].
  destruct (covered_val m2 s1) as [x|] eqn:C; subst s; [|split; assumption].
  split; [exact Ok | apply cvou_narrow_wf; [exact Wv | exact (covered_val_wf m2 s1 x W2 C)]].
Qed.

Theorem rom_narrow_sound : forall dead M blk m1 m2,
  wf_rom m1 -> wf_rom m2 ->
  gamma_rom dead M blk m1 -> gamma_rom dead M blk m2 ->
  gamma_rom dead M blk (rom_narrow m1 m2).
Proof.
  intros dead M blk m1 m2 W1 W2 G1 G2. unfold rom_narrow, gamma_rom in *.
  apply Forall_forall. intros s Hin. apply in_map_iff in Hin.
  destruct Hin as (s1 & E & Hin).
  pose proof W1 as W1'. unfold wf_rom in W1'. rewrite Forall_forall in W1'.
  destruct (W1' s1 Hin) as [Ok Wv].
  rewrite Forall_forall in G1. pose proof (G1 s1 Hin) as Gs.
  destruct (covered_val m2 s1) as [x|] eqn:C; subst s; [|exact Gs].
  pose proof (covered_val_sound dead M blk m2 s1 x W2 G2 Ok C) as Gc.
  intros k v Hk L. unfold with_val in *. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *.
  apply gamma_cvou_narrow; [exact Wv | exact (covered_val_wf m2 s1 x W2 C) | |].
  - exact (Gs k v Hk L).
  - exact (Gc k v Hk L).
Qed.

(** ========================================================================= *)
(** Section 7: Escaping addresses                                             *)
(** ========================================================================= *)

Definition cv_may_bases (bs : list Z) (cv : acv) : bool :=
  match cv with
  | CvalTypes.CVTop _ _ => true
  | CvalTypes.CVMap m => existsb (fun kv => existsb (Z.eqb (fst kv)) bs) m
  end.

Lemma cv_may_bases_sound : forall bs cv b o,
  gcv cv (CvalTypes.CCPtr b o) -> In b bs -> cv_may_bases bs cv = true.
Proof.
  intros bs cv b o G Hin. destruct cv as [bs' org | m]; [reflexivity|].
  cbn [cv_may_bases]. destruct G as [_ G].
  destruct (CvalTypes.map_lookup b m) as [iv|] eqn:E; [|contradiction].
  apply EvalExprs.map_lookup_in in E. apply existsb_exists. exists (b, iv).
  split; [exact E|]. apply existsb_exists. exists b. split; [exact Hin|].
  cbn [fst]. apply Z.eqb_refl.
Qed.

Definition cvou_mark (bs : list Z) (x : cvou) : cvou :=
  if cv_may_bases bs (cvou_val x)
  then mk_cvou (mk_v_flags (v_init (cvou_flags x)) true) (cvou_val x)
  else x.

Lemma cvou_mark_wf : forall bs x, wf_cvou x -> wf_cvou (cvou_mark bs x).
Proof. intros bs x W. unfold cvou_mark. destruct (cv_may_bases bs (cvou_val x)); exact W. Qed.

Lemma gamma_cvou_mark : forall dead bs sg x v,
  gamma_cvou dead sg x v -> gamma_cvou (bs ++ dead) sg (cvou_mark bs x) v.
Proof.
  intros dead bs sg x v (H1 & H2 & H3). unfold cvou_mark.
  destruct (cv_may_bases bs (cvou_val x)) eqn:E.
  - split; [|split]; cbn.
    + exact H1.
    + exact H2.
    + discriminate.
  - split; [exact H1 | split; [exact H2|]].
    intros Hesc b o Ev Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (G : gcc sg (cvou_val x) v) by (apply H2; subst v; discriminate).
      subst v. cbn in G.
      rewrite (cv_may_bases_sound bs _ _ _ G Hin) in E. discriminate E.
    + exact (H3 Hesc b o Ev Hin).
Qed.

Definition rom_mark_esc (bs : list Z) (m : rich_offsetmap) : rich_offsetmap :=
  map (fun s => with_val s (cvou_mark bs (rs_val s))) m.

Theorem rom_mark_esc_wf : forall bs m, wf_rom m -> wf_rom (rom_mark_esc bs m).
Proof.
  intros bs m W. unfold rom_mark_esc, wf_rom in *. apply Forall_forall.
  intros s Hin. apply in_map_iff in Hin. destruct Hin as (s0 & <- & Hin).
  rewrite Forall_forall in W. destruct (W s0 Hin) as [Ok Wv].
  split; [exact Ok | apply cvou_mark_wf; exact Wv].
Qed.

Theorem rom_mark_esc_sound : forall dead bs M M' blk m,
  (forall chunk o v, Mem.load chunk M' blk o = Some v -> Mem.load chunk M blk o = Some v) ->
  gamma_rom dead M blk m -> gamma_rom (bs ++ dead) M' blk (rom_mark_esc bs m).
Proof.
  intros dead bs M M' blk m U G. unfold rom_mark_esc, gamma_rom in *.
  apply Forall_forall. intros s Hin. apply in_map_iff in Hin.
  destruct Hin as (s0 & <- & Hin). rewrite Forall_forall in G.
  intros k v Hk L. unfold with_val in *. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *.
  apply gamma_cvou_mark. apply (G s0 Hin k v Hk). apply U. exact L.
Qed.

(** ========================================================================= *)
(** Section 8: Slice-preserving composite copy                                *)
(** ========================================================================= *)

(** Cells of [s] whose byte ranges lie completely inside [[src_ofs, src_ofs + sz)],
    shifted to the destination offset by [dst_ofs - src_ofs].  Slices whose
    chunk alignment is not preserved by the shift are dropped (sound top). *)
Definition rs_copy_shift (src_ofs dst_ofs sz : Z) (s : rich_slice) : list rich_slice :=
  let csz := size_chunk (rs_chunk s) in
  if (dst_ofs - src_ofs) mod csz =? 0 then
    let k0 := Z.max 0 ((src_ofs - rs_ofs s + csz - 1) / csz) in
    let k1 := Z.min (rs_count s) ((src_ofs + sz - rs_ofs s) / csz) in
    if k0 <? k1 then
      [mk_rs (rs_ofs s + k0 * csz + (dst_ofs - src_ofs)) (k1 - k0)
         (rs_chunk s) (rs_sg s) (rs_val s)]
    else []
  else [].

Definition rom_copy_slice (src_ofs dst_ofs sz : Z)
    (src_rom dst_rom : rich_offsetmap) : rich_offsetmap :=
  if 0 <=? sz then
    flat_map (rs_copy_shift src_ofs dst_ofs sz) src_rom ++
    rom_kill dst_ofs (dst_ofs + sz) dst_rom
  else
    rom_kill dst_ofs dst_ofs dst_rom.

Lemma rs_copy_shift_wf : forall src_ofs dst_ofs sz s,
  wf_slice s -> Forall wf_slice (rs_copy_shift src_ofs dst_ofs sz s).
Proof.
  intros src_ofs dst_ofs sz s W. unfold rs_copy_shift.
  destruct ((dst_ofs - src_ofs) mod size_chunk (rs_chunk s) =? 0); [|constructor].
  destruct (_ <? _); constructor; [exact W | constructor].
Qed.

Theorem rom_copy_slice_wf : forall src_ofs dst_ofs sz src_rom dst_rom,
  wf_rom src_rom -> wf_rom dst_rom ->
  wf_rom (rom_copy_slice src_ofs dst_ofs sz src_rom dst_rom).
Proof.
  intros src_ofs dst_ofs sz src_rom dst_rom Ws Wd. unfold rom_copy_slice.
  destruct (0 <=? sz); [|apply rom_kill_wf; exact Wd].
  unfold wf_rom in *. apply Forall_app. split; [|apply rom_kill_wf; exact Wd].
  apply Forall_flat_map_intro. intros s Hin.
  rewrite Forall_forall in Ws. apply rs_copy_shift_wf. exact (Ws s Hin).
Qed.

Lemma app_eq_length : forall (A : Type) (l1 l2 r1 r2 : list A),
  l1 ++ l2 = r1 ++ r2 -> length l1 = length r1 -> l1 = r1 /\ l2 = r2.
Proof.
  intros A l1. induction l1 as [| x l1 IH]; intros l2 [| y r1] r2 E L;
    cbn in E, L; try discriminate L.
  - split; [reflexivity | exact E].
  - injection E as <- E. injection L as L.
    destruct (IH l2 r1 r2 E L) as [<- <-]. split; reflexivity.
Qed.

Lemma loadbytes_subrange : forall M blk ofs n bytes d1 d2 d3,
  Mem.loadbytes M blk ofs n = Some bytes ->
  0 <= d1 -> 0 <= d2 -> 0 <= d3 -> d1 + (d2 + d3) = n ->
  exists b1 b2 b3,
    length b1 = Z.to_nat d1 /\
    length b2 = Z.to_nat d2 /\
    bytes = b1 ++ b2 ++ b3 /\
    Mem.loadbytes M blk (ofs + d1) d2 = Some b2.
Proof.
  intros M blk ofs n bytes d1 d2 d3 Lb Hd1 Hd2 Hd3 Hn.
  rewrite <- Hn in Lb.
  destruct (Mem.loadbytes_split M blk ofs d1 (d2 + d3) bytes Lb ltac:(lia) ltac:(lia))
    as (b1 & b23 & Lb1 & Lb23 & Eb).
  destruct (Mem.loadbytes_split M blk (ofs + d1) d2 d3 b23 Lb23 ltac:(lia) ltac:(lia))
    as (b2 & b3 & Lb2 & Lb3 & Eb23).
  exists b1, b2, b3.
  split; [eapply Mem.loadbytes_length; exact Lb1|].
  split; [eapply Mem.loadbytes_length; exact Lb2|].
  split; [subst; reflexivity | exact Lb2].
Qed.

Lemma load_storebytes_copy : forall M M' src_blk dst_blk src_ofs dst_ofs sz bytes chunk o v,
  0 <= sz ->
  Mem.loadbytes M src_blk src_ofs sz = Some bytes ->
  Mem.storebytes M dst_blk dst_ofs bytes = Some M' ->
  chunk_ok chunk = true ->
  (size_chunk chunk | dst_ofs - src_ofs) ->
  src_ofs <= o -> o + size_chunk chunk <= src_ofs + sz ->
  Mem.load chunk M' dst_blk (o + (dst_ofs - src_ofs)) = Some v ->
  Mem.load chunk M src_blk o = Some v.
Proof.
  intros M M' src_blk dst_blk src_ofs dst_ofs sz bytes chunk o v
    Hsz Lb Sb Ok Hdiv Ho1 Ho2 L.
  pose proof (size_chunk_pos' chunk) as Hcsz.
  destruct (Mem.load_loadbytes _ _ _ _ _ L) as (cell & Lcell & Ev).
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Sb) as Lb'.
  rewrite (Mem.loadbytes_length _ _ _ _ _ Lb) in Lb'.
  rewrite Z2Nat.id in Lb' by exact Hsz.
  set (d1 := o - src_ofs).
  set (d2 := size_chunk chunk).
  set (d3 := src_ofs + sz - (o + size_chunk chunk)).
  assert (Hd1 : 0 <= d1) by (unfold d1; lia).
  assert (Hd2 : 0 <= d2) by (unfold d2; lia).
  assert (Hd3 : 0 <= d3) by (unfold d3; lia).
  assert (Hsum : d1 + (d2 + d3) = sz) by (unfold d1, d2, d3; lia).
  destruct (loadbytes_subrange M src_blk src_ofs sz bytes d1 d2 d3 Lb Hd1 Hd2 Hd3 Hsum)
    as (b1 & b2 & b3 & Hl1 & Hl2 & Eb & Lsrc).
  destruct (loadbytes_subrange M' dst_blk dst_ofs sz bytes d1 d2 d3 Lb' Hd1 Hd2 Hd3 Hsum)
    as (c1 & c2 & c3 & Hc1 & Hc2 & Ec & Ldst).
  assert (Ebc : b1 ++ b2 ++ b3 = c1 ++ c2 ++ c3) by congruence.
  destruct (app_eq_length _ b1 (b2 ++ b3) c1 (c2 ++ c3) Ebc ltac:(congruence)) as [_ E23].
  destruct (app_eq_length _ b2 b3 c2 c3 E23 ltac:(congruence)) as [Eb2 _].
  replace (src_ofs + d1) with o in Lsrc by (unfold d1; lia).
  replace (dst_ofs + d1) with (o + (dst_ofs - src_ofs)) in Ldst by (unfold d1; lia).
  unfold d2 in Lsrc, Ldst.
  assert (Ecell : b2 = cell) by congruence.
  rewrite Ecell in Lsrc.
  rewrite Ev. apply Mem.loadbytes_load; [exact Lsrc|].
  pose proof (proj2 (Mem.load_valid_access _ _ _ _ _ L)) as Hal.
  rewrite (chunk_ok_align _ Ok) in Hal |- *.
  replace o with ((o + (dst_ofs - src_ofs)) - (dst_ofs - src_ofs)) by lia.
  apply Z.divide_sub_r; assumption.
Qed.

Lemma rs_copy_shift_sound : forall dead M M' src_blk dst_blk src_ofs dst_ofs sz bytes s,
  0 <= sz ->
  wf_slice s ->
  Mem.loadbytes M src_blk src_ofs sz = Some bytes ->
  Mem.storebytes M dst_blk dst_ofs bytes = Some M' ->
  gamma_slice dead M src_blk s ->
  Forall (gamma_slice dead M' dst_blk) (rs_copy_shift src_ofs dst_ofs sz s).
Proof.
  intros dead M M' src_blk dst_blk src_ofs dst_ofs sz bytes s Hsz [Ok _] Lb Sb G.
  unfold rs_copy_shift.
  pose proof (size_chunk_pos' (rs_chunk s)) as Hcsz.
  set (csz := size_chunk (rs_chunk s)) in *.
  destruct ((dst_ofs - src_ofs) mod csz =? 0) eqn:Hmod; [|constructor].
  apply (mod0_divide _ _ Hcsz) in Hmod.
  set (k0 := Z.max 0 ((src_ofs - rs_ofs s + csz - 1) / csz)).
  set (k1 := Z.min (rs_count s) ((src_ofs + sz - rs_ofs s) / csz)).
  destruct (k0 <? k1) eqn:Hk; [|constructor].
  apply Z.ltb_lt in Hk. constructor; [|constructor].
  intros k' v Hk' L. cbn [rs_ofs rs_count rs_chunk rs_sg rs_val] in *.
  fold csz in L.
  assert (Hlo : src_ofs <= rs_ofs s + (k0 + k') * csz).
  { pose proof (Z_div_mod_eq_full (src_ofs - rs_ofs s + csz - 1) csz) as D.
    pose proof (Z.mod_pos_bound (src_ofs - rs_ofs s + csz - 1) csz Hcsz) as B.
    assert (Hk0 : (src_ofs - rs_ofs s + csz - 1) / csz <= k0) by (unfold k0; lia).
    nia. }
  assert (Hhi : rs_ofs s + (k0 + k') * csz + csz <= src_ofs + sz).
  { pose proof (Z.mul_div_le (src_ofs + sz - rs_ofs s) csz Hcsz) as D.
    assert (Hk1 : k0 + k' + 1 <= (src_ofs + sz - rs_ofs s) / csz) by (unfold k1 in Hk'; lia).
    nia. }
  assert (Hidx : 0 <= k0 + k' < rs_count s) by (unfold k0, k1 in *; lia).
  replace (rs_ofs s + k0 * csz + (dst_ofs - src_ofs) + k' * csz)
    with (rs_ofs s + (k0 + k') * csz + (dst_ofs - src_ofs)) in L by ring.
  apply (G (k0 + k') v Hidx).
  eapply load_storebytes_copy; eassumption.
Qed.

Theorem rom_copy_slice_sound : forall dead M M' src_blk dst_blk src_ofs dst_ofs sz bytes
    src_rom dst_rom,
  wf_rom src_rom ->
  gamma_rom dead M src_blk src_rom ->
  gamma_rom dead M dst_blk dst_rom ->
  Mem.loadbytes M src_blk src_ofs sz = Some bytes ->
  Mem.storebytes M dst_blk dst_ofs bytes = Some M' ->
  gamma_rom dead M' dst_blk (rom_copy_slice src_ofs dst_ofs sz src_rom dst_rom).
Proof.
  intros dead M M' src_blk dst_blk src_ofs dst_ofs sz bytes src_rom dst_rom
    Ws Gs Gd Lb Sb.
  unfold rom_copy_slice. destruct (0 <=? sz) eqn:Hsz.
  - apply Z.leb_le in Hsz. unfold gamma_rom in *. apply Forall_app. split.
    + apply Forall_flat_map_intro. intros s Hin.
      unfold wf_rom in Ws. rewrite Forall_forall in Ws, Gs.
      eapply rs_copy_shift_sound;
        [exact Hsz | exact (Ws s Hin) | exact Lb | exact Sb | exact (Gs s Hin)].
    + eapply rom_kill_sound; [|exact Gd].
      intros chunk o Ho. eapply Mem.load_storebytes_other; [exact Sb|].
      rewrite (Mem.loadbytes_length _ _ _ _ _ Lb).
      rewrite Z2Nat.id by exact Hsz. right. exact Ho.
  - apply Z.leb_gt in Hsz. eapply rom_kill_sound; [|exact Gd].
    intros chunk o Ho. eapply Mem.load_storebytes_other; [exact Sb|].
    rewrite (Mem.loadbytes_length _ _ _ _ _ Lb).
    replace (Z.to_nat sz) with O by lia. cbn [Z.of_nat]. right. lia.
Qed.
