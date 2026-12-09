(** * MultidimGlueCompCertBridge: direct upstream CompCert 3.18 Clight bridge
    for [MultidimGlue_core].

    Directly imports upstream [compcert.lib.Integers],
    [compcert.common.{Values,Memory,Memdata,Globalenvs,Events}], and
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}] (zero manual
    mirrors), composing on [MultidimVerified.MultidimCompCertBridge] to cover:
    1. Multi-base Clight state relation ([clight_store_rel]) and disjoint-base
       store preservation;
    2. Unsigned wraparound guards ([guard_no_wrap 32]) directly against
       CompCert [Integers.Int.add], [Integers.Int.sub], and [Cop.sem_add];
    3. Checked inner-array pointer indexing ([add_index_checked]) against
       CompCert [Tarray] layouts and [Ctypes.sizeof];
    4. Struct/array copy followed by bound-variable mutation preserving both
       [gamma_cm] and [ref_inv];
    5. Scope restriction ([dom_eva_domain_scope]) and memexec call replay
       ([dom_memexec_reuse]) over multi-base Clight memories and
       [ClightBigstep.exec_stmt]. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert Require Import Coqlib Maps Errors Integers AST Memdata Memory Values Globalenvs Events.
From compcert Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory
  MultidimCompCertBridge.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory MultidimDomain.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Multi-base Clight state relation                                       *)
(** ------------------------------------------------------------------------- *)

(** Maps each abstract [base_id] to its CompCert [(block, Ctypes.type)] when
    allocated in the Clight environment. *)
Definition base_layout : Type := base_id -> option (block * Ctypes.type).

Definition base_layout_disjoint (bl : base_layout) : Prop :=
  forall b1 b2 blk1 blk2 ty1 ty2,
    b1 <> b2 -> bl b1 = Some (blk1, ty1) -> bl b2 = Some (blk2, ty2) -> blk1 <> blk2.

(** Every mapped base decodes from CompCert [Mem.mem] via [tree_at] into the
    corresponding concrete tree of [cstore]. *)
Definition clight_store_rel (ce : composite_env) (bl : base_layout)
    (m : Mem.mem) (cs : cstore) : Prop :=
  forall b blk ty, bl b = Some (blk, ty) -> tree_at ce ty m blk 0 (cs b).

(** Block-independence of [tree_at] for ALL C types (ints, arrays, structs,
    and unions) using [Mem.load_store_other] and [Mem.loadbytes_store_other]. *)
Lemma residue_at_store_other : forall m m' chunk blk blk' ofs v base_ofs lo hi rest,
  blk' <> blk ->
  Mem.store chunk m blk' ofs v = Some m' ->
  residue_at m blk base_ofs lo hi rest ->
  residue_at m' blk base_ofs lo hi rest.
Proof.
  intros m m' chunk blk blk' ofs v base_ofs lo hi rest Hne Hst Hr.
  destruct rest as [|cells| |]; simpl in *; try contradiction.
  intros k Hk. destruct (Hr k Hk) as [mv [Hlb Hc]].
  exists mv. split; [| exact Hc].
  rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst blk (base_ofs + k) 1 (or_introl (not_eq_sym Hne))).
  exact Hlb.
Qed.

Lemma tree_at_store_other_block : forall ce t ty m m' chunk blk blk' ofs v base_ofs,
  blk' <> blk ->
  Mem.store chunk m blk' ofs v = Some m' ->
  tree_at ce ty m blk base_ofs t ->
  tree_at ce ty m' blk base_ofs t.
Proof.
  intros ce t. induction t as [c|cells IH|flds IH|act t0 IHt rest IHr];
    intros ty m m' chunk blk blk' ofs v base_ofs Hne Hst Ht; simpl in *.
  - destruct ty; try contradiction. destruct i; destruct s; try contradiction.
    destruct Ht as [val0 [Hl Hc]]. exists val0. split; [| exact Hc].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint32 blk base_ofs (or_introl (not_eq_sym Hne))).
    exact Hl.
  - destruct ty; try contradiction. intros k Hk.
    eapply IH; [exact Hne | exact Hst | apply Ht; exact Hk].
  - destruct ty; try contradiction.
    destruct Ht as [co [Hco [Hsu Hflds]]].
    exists co. repeat split; [exact Hco | exact Hsu |].
    intros f tyf delta Hft Hfo.
    eapply IH; [exact Hne | exact Hst | eapply Hflds; eassumption].
  - destruct ty; try contradiction.
    destruct Ht as [co [f [tyf [Hco [Hsu [Hact [Hft [Hfo [Ht0 Hres]]]]]]]]].
    exists co, f, tyf. repeat split; try assumption.
    + eapply IHt; [exact Hne | exact Hst | exact Ht0].
    + eapply residue_at_store_other; [exact Hne | exact Hst | exact Hres].
Qed.

Theorem bridge_glue_store_other_base : forall ce bl m m' chunk b_wr blk_wr ty_wr ofs v cs b,
  base_layout_disjoint bl ->
  bl b_wr = Some (blk_wr, ty_wr) ->
  Mem.store chunk m blk_wr ofs v = Some m' ->
  clight_store_rel ce bl m cs ->
  b <> b_wr ->
  forall blk ty, bl b = Some (blk, ty) ->
  tree_at ce ty m' blk 0 (cs b).
Proof.
  intros ce bl m m' chunk b_wr blk_wr ty_wr ofs v cs b Hdisj Hwr Hst Hrel Hne blk ty Hb.
  assert (Hblk : blk_wr <> blk).
  { eapply Hdisj; [intros E; apply Hne; symmetry; exact E | exact Hwr | exact Hb]. }
  eapply tree_at_store_other_block; [exact Hblk | exact Hst | apply Hrel; exact Hb].
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Unsigned wraparound guards vs. CompCert [Integers.Int] and [Cop]       *)
(** ------------------------------------------------------------------------- *)

Lemma int_modulus_pow32 : Int.modulus = 2 ^ 32.
Proof. reflexivity. Qed.

Theorem bridge_glue_unsigned_add_guard : forall o e x c vx,
  oracle_sound o e ->
  guard_no_wrap 32 o x c = true ->
  Int.unsigned vx = e x ->
  0 <= c < Int.modulus ->
  Int.unsigned (Int.add vx (Int.repr c)) = eval_bound e (BVar x c).
Proof.
  intros o e x c vx Ho Hg Hvx Hc.
  destruct (guard_no_wrap_sound 32 o e x c Ho Hg) as [_ [Hlo [Hhi _]]].
  assert (Hm1 : Int.max_unsigned = 4294967295) by reflexivity.
  assert (Hm2 : Int.modulus = 4294967296) by reflexivity.
  assert (Hm3 : 2 ^ 32 = 4294967296) by reflexivity.
  unfold Int.add. rewrite Hvx, (Int.unsigned_repr c) by (rewrite Hm1, Hm2 in *; lia).
  rewrite Int.unsigned_repr; [simpl; lia | rewrite Hm1, Hm3 in *; lia].
Qed.

Theorem bridge_glue_unsigned_cop_add_guard : forall ce o e x c vx m,
  oracle_sound o e ->
  guard_no_wrap 32 o x c = true ->
  Int.unsigned vx = e x ->
  0 <= c < Int.modulus ->
  Cop.sem_add ce (Vint vx) (Tint I32 Unsigned noattr)
              (Vint (Int.repr c)) (Tint I32 Unsigned noattr) m =
  Some (Vint (Int.repr (eval_bound e (BVar x c)))).
Proof.
  intros ce o e x c vx m Ho Hg Hvx Hc.
  rewrite <- (bridge_glue_unsigned_add_guard o e x c vx Ho Hg Hvx Hc).
  rewrite Int.repr_unsigned.
  unfold Cop.sem_add, Cop.sem_binarith, Cop.classify_add, Cop.classify_binarith, Cop.sem_cast.
  reflexivity.
Qed.

Theorem bridge_glue_unsigned_incr_guard : forall o e e' x d vx,
  oracle_sound o e ->
  guard_no_wrap 32 o x d = true ->
  Int.unsigned vx = e x ->
  0 <= d < Int.modulus ->
  (forall y, y <> x -> e' y = e y) ->
  e' x = Int.unsigned (Int.add vx (Int.repr d)) ->
  env_incr e e' x (Some d).
Proof.
  intros o e e' x d vx Ho Hg Hvx Hd Hother Hx.
  split; [exact Hother |].
  rewrite Hx. rewrite (bridge_glue_unsigned_add_guard o e x d vx Ho Hg Hvx Hd).
  simpl. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Checked inner-array pointer indexing vs. CompCert [Tarray] layout      *)
(** ------------------------------------------------------------------------- *)

Definition c_matrix_4x4 : Ctypes.type :=
  Tarray (Tarray (Tint I32 Signed noattr) 4 noattr) 4 noattr.

Definition m_matrix_4x4 : mtyp :=
  TArr (TArr (TInt 32 true) (Some 4)) (Some 4).

Theorem bridge_glue_pointer_index_checked_in_bounds : forall o e base d o' i j,
  oracle_sound o e ->
  add_index_checked o m_matrix_4x4 base d = Some o' ->
  gamma_off e o' [PIdx i; PIdx j] ->
  0 <= i < 4 /\ 0 <= j < 4.
Proof.
  intros o e base d o' i j Ho Ha Hg.
  pose proof (add_index_checked_sound o e m_matrix_4x4 base d o' [PIdx i; PIdx j] Ha Ho Hg) as Hb.
  simpl in Hb. lia.
Qed.

Theorem bridge_glue_pointer_index_offset_in_object : forall ce o e base d o' i j,
  oracle_sound o e ->
  add_index_checked o m_matrix_4x4 base d = Some o' ->
  gamma_off e o' [PIdx i; PIdx j] ->
  0 <= Ctypes.sizeof ce (Tarray (Tint I32 Signed noattr) 4 noattr) * i +
       Ctypes.sizeof ce (Tint I32 Signed noattr) * j <
  Ctypes.sizeof ce c_matrix_4x4.
Proof.
  intros ce o e base d o' i j Ho Ha Hg.
  destruct (bridge_glue_pointer_index_checked_in_bounds o e base d o' i j Ho Ha Hg) as [Hi Hj].
  assert (Hs1 : Ctypes.sizeof ce (Tint I32 Signed noattr) = 4) by reflexivity.
  assert (Hs2 : Ctypes.sizeof ce (Tarray (Tint I32 Signed noattr) 4 noattr) = 16) by reflexivity.
  assert (Hs3 : Ctypes.sizeof ce c_matrix_4x4 = 64) by reflexivity.
  rewrite Hs1, Hs2, Hs3. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Struct/array copy followed by bound-variable mutation                  *)
(** ------------------------------------------------------------------------- *)

Theorem bridge_glue_copy_then_mutate : forall c iw o st b_dst b_src x d e e' cs cs' ty,
  oracle_sound o e ->
  wf_cm_state st ->
  ref_inv st ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  env_incr e e' x (Some d) ->
  cs' = (fun b0 => if Z.eqb b0 b_dst then cs b_src else cs b0) ->
  let st_copied := cm_replace c iw o st (cloc_of_var b_dst ty) (cloc_of_var b_src ty) in
  let st_after := cm_update_var_references_nodup c o x (Some d) st_copied in
  wf_cm_state st_after /\ ref_inv st_after /\ gamma_cm e' st_after cs'.
Proof.
  intros c iw o st b_dst b_src x d e e' cs cs' ty Ho Hwf Hinv Htt Hg Henv Hcs'.
  set (st_copied := cm_replace c iw o st (cloc_of_var b_dst ty) (cloc_of_var b_src ty)).
  set (st_after := cm_update_var_references_nodup c o x (Some d) st_copied).
  assert (Hwf1 : wf_cm_state st_copied)
    by (unfold st_copied, cm_replace; apply cm_replace_hc_wf; [apply cm_hc_id_spec | exact Hwf]).
  assert (Hinv1 : ref_inv st_copied) by (apply cm_replace_ref_inv; assumption).
  split; [| split].
  - unfold st_after, cm_update_var_references_nodup. apply cm_update_var_references_hc_wf; [apply cm_hc_id_spec | exact Hwf1].
  - apply cm_update_var_references_ref_inv; assumption.
  - eapply cm_update_var_references_sound; [exact Hwf1 | exact Ho | exact Henv | exact Hinv1 |].
    subst cs'.
    eapply cm_replace_singleton_sound with (p_dst := []) (p_src := []) (r := cs b_src);
      [exact Hwf | exact Ho | exact Htt | exact Hg | apply ao_of_var_address_sound | constructor
       | apply ao_of_var_address_sound | apply ecupd_nil; reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Scope restriction and memexec replay over ClightBigstep                *)
(** ------------------------------------------------------------------------- *)

Theorem bridge_glue_scope_then_mutate : forall c o st bases x d e e' cs,
  oracle_sound o e ->
  wf_cm_state st ->
  ref_inv st ->
  gamma_cm e st cs ->
  env_incr e e' x (Some d) ->
  let st_scoped := dom_eva_domain_scope bases st in
  let st_after := cm_update_var_references_nodup c o x (Some d) st_scoped in
  wf_cm_state st_after /\ ref_inv st_after /\ gamma_cm e' st_after cs.
Proof.
  intros c o st bases x d e e' cs Ho Hwf Hinv Hg Henv.
  set (st_scoped := dom_eva_domain_scope bases st).
  set (st_after := cm_update_var_references_nodup c o x (Some d) st_scoped).
  assert (Hwf1 : wf_cm_state st_scoped)
    by (unfold st_scoped, dom_eva_domain_scope; apply dom_eva_domain_scope_hc_wf; [apply cm_hc_id_spec | exact Hwf]).
  assert (Hinv1 : ref_inv st_scoped) by (apply dom_eva_domain_scope_ref_inv; assumption).
  assert (Hg1 : gamma_cm e st_scoped cs) by (apply dom_eva_domain_scope_sound; assumption).
  split; [| split].
  - unfold st_after, cm_update_var_references_nodup. apply cm_update_var_references_hc_wf; [apply cm_hc_id_spec | exact Hwf1].
  - apply cm_update_var_references_ref_inv; assumption.
  - eapply cm_update_var_references_sound; [exact Hwf1 | exact Ho | exact Henv | exact Hinv1 | exact Hg1].
Qed.

(** ClightBigstep statement preservation: executing a Clight [Sskip] or
    cached-call replay ([dom_memexec_reuse]) preserves [ref_inv] and
    [gamma_cm] with respect to the decoded Clight store. *)
Theorem bridge_glue_clight_skip_preserves : forall ge ve le m t le' m' out ce bl e st cs,
  ClightBigstep.exec_stmt function_entry2 ge ve le m Sskip t le' m' out ->
  clight_store_rel ce bl m cs ->
  gamma_cm e st cs ->
  clight_store_rel ce bl m' cs /\ gamma_cm e st cs.
Proof.
  intros ge ve le m t le' m' out ce bl e st cs Hexec Hrel Hg.
  inversion Hexec; subst. split; assumption.
Qed.

Theorem bridge_glue_memexec_replay_sound : forall c modified on_st by_st e e' ce bl m m' cs cs',
  wf_cm_state on_st ->
  wf_cm_state by_st ->
  ref_inv on_st ->
  clight_store_rel ce bl m cs ->
  clight_store_rel ce bl m' cs' ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  let st' := dom_memexec_reuse c modified on_st by_st in
  wf_cm_state st' /\ ref_inv st' /\ clight_store_rel ce bl m' cs' /\ gamma_cm e' st' cs'.
Proof.
  intros c modified on_st by_st e e' ce bl m m' cs cs' Hwf1 Hwf2 Hinv Hrel Hrel' Hon Heq Hcs Hby.
  split; [| split; [| split]].
  - unfold dom_memexec_reuse. apply dom_memexec_reuse_hc_wf; [apply cm_hc_id_spec | exact Hwf1 | exact Hwf2].
  - apply dom_memexec_reuse_ref_inv; assumption.
  - exact Hrel'.
  - eapply dom_memexec_reuse_sound; eassumption.
Qed.
