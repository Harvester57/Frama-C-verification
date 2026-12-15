(** * NegativeWitnesses: catalogue of the behaviours of Frama-C 34.0~beta
    [src/plugins/eva/domains/symbolic_locs.ml] that the verified
    SymbolicLocs_core does not reproduce, or reproduces only under a stated
    precondition.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_<stem>]: the faithful model of the upstream (or unguarded)
      behaviour violates a specification predicate (statement of the form
      [~ spec op], proved on a concrete, computed instance);
    - [fixed_<stem>_satisfies_spec]: the positive counterpart, for every
      input, proved for the verified SymbolicLocs_core operation;
    - [companion_<stem>_<what>]: a concrete instance or consequence.
    No theorem of this file depends on an axiom other than the four standard
    Stdlib.Reals axioms inherited from Flocq through [CvalTypes.gamma_cval].

    Machine-readable witness catalogue (read by verify.sh):

    WITNESS stem=memexec_stale_reuse class=bug lines=symbolic_locs.ml:407-414,583-605 diff=live_memexec_stale_reuse
    WITNESS stem=memexec_merge_crash class=bug lines=symbolic_locs.ml:59-63,425-432 diff=live_memexec_merge_crash
    WITNESS stem=free_dangling class=bug lines=symbolic_locs.ml:215-220 diff=live_free_dangling
    WITNESS stem=recursive_finalize_stale class=bug lines=symbolic_locs.ml:547 diff=live_recursive_finalize_stale
    WITNESS stem=recursive_start_stale class=bug lines=symbolic_locs.ml:343-349,538-545 diff=live_recursive_start_stale
    WITNESS stem=leave_scope_syntactic class=precond lines=symbolic_locs.ml:343-349,455-457 diff=none
    WITNESS stem=assign_self_reference class=precond lines=symbolic_locs.ml:357-372 diff=none
    WITNESS stem=widen_orphan_zone class=cand lines=symbolic_locs.ml:311-314 diff=none
*)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From SymbolicLocsVerified Require Import SymLocTypes SymLocState SymLocDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Shared concrete material                                                  *)
(** ========================================================================= *)

Ltac nw_wf := repeat (split || constructor); try (cbv; intuition discriminate).

(** A pointer variable [t] (base 3), and pointer values [&x] (base 1) and
    [&y] (base 2). *)
Definition nw_t : sym_expr := ELVar 3 TyPtr false.
Definition nw_ptr (b : base_id) : aval := CvalTypes.CVMap [(b, CvalTypes.ISet [0])].
Definition nw_zvar (b : base_id) : zone := ZMap [(b, IItvTop)].
Definition nw_int (z : Z) : aval := CvalSpec.cv_inject_int z.

Lemma nw_ptr_wf : forall b, 0 < b -> wf_aval 8 (nw_ptr b).
Proof.
  intros b Hb. unfold nw_ptr. split; [exact I |].
  constructor; [| constructor].
  split; [simpl; lia |]. split; [split; [exact I | simpl; lia] |].
  split; [exact I | intros _; exact I].
Qed.

Lemma nw_int_wf : forall z, wf_aval 8 (nw_int z).
Proof. intro z. apply CvalSpec.cv_inject_int_wf. lia. Qed.

Lemma nw_zvar_wf : forall b, 0 <= b -> wf_zone (nw_zvar b).
Proof.
  intros b Hb. unfold nw_zvar. split; [exact I |].
  constructor; [| constructor]. split; [exact Hb |]. split; [exact I | discriminate].
Qed.

Lemma nw_zvar_gamma : forall b p, gamma_zone (nw_zvar b) b p.
Proof.
  intros b p. exists IItvTop. split; [| exact I]. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma nw_ptr_gamma : forall b, 0 < b -> gamma_aval (nw_ptr b) (CCPtr b 0).
Proof.
  intros b Hb. unfold nw_ptr. simpl. split; [exact Hb |].
  rewrite Z.eqb_refl. simpl. left. reflexivity.
Qed.

(** A variable key holding [c] is valid with the zone of its own base. *)
Lemma nw_var_key_valid : forall st b c v,
  cell st b 0 = Some c -> gamma_aval v c -> nd st c ->
  key_valid st (ELVar b TyPtr false) v (nw_zvar b).
Proof.
  intros st b c v Hc Hg Hn. split.
  - exists c. split; [exact Hc |]. split; assumption.
  - intros st' Ha. change (cell st' b 0 = cell st b 0).
    apply Ha. apply nw_zvar_gamma.
Qed.

Definition nw_mem (f : base_id -> Z -> option conc) : cmem := mk_cmem f (fun _ => true).

(** The state [{ t -> {&x} }] with zone [t]. *)
Definition nw_t_x : sl_state := sl_add_key nw_t (nw_ptr 1) (nw_zvar 3) sl_top.

Lemma nw_t_x_wf : wf_state 8 nw_t_x.
Proof.
  apply sl_add_key_wf; [apply sl_top_wf | apply nw_ptr_wf; lia | apply nw_zvar_wf; lia].
Qed.

(** Memory where [t] holds [&x]. *)
Definition nw_st_t_x : cmem :=
  nw_mem (fun b p => if (b =? 3) && (p =? 0) then Some (CCPtr 1 0) else None).

Lemma nw_t_x_sound : gamma_state nw_t_x nw_st_t_x.
Proof.
  apply sl_add_key_sound; [apply kempty_wf | apply kempty_wf | apply sl_top_sound |].
  apply (nw_var_key_valid nw_st_t_x 3 (CCPtr 1 0));
    [reflexivity | apply nw_ptr_gamma; lia | reflexivity].
Qed.

(** ========================================================================= *)
(** Entry 1: [memexec_stale_reuse] (symbolic_locs.ml:407-414, 583-605)        *)
(** ========================================================================= *)

(** Soundness of a replay from the Mem_exec cache: the new output equals
    the new input outside the copied bases [B] and the previous output on
    [B]. *)
Definition reuse_sound_spec
    (reuse : list base_id -> sl_state -> sl_state -> option sl_state) : Prop :=
  forall sc B cur prev st_in st_out0 st_out s',
    wf_state sc cur -> wf_bindings sc prev ->
    gamma_state cur st_in ->
    gamma_state prev st_out0 ->
    base_frame B st_in st_out ->
    bases_agree B st_out0 st_out ->
    reuse B cur prev = Some s' ->
    gamma_state s' st_out.

Theorem fixed_memexec_stale_reuse_satisfies_spec :
  reuse_sound_spec (fun B cur prev => Some (sl_reuse B cur prev)).
Proof.
  intros sc B cur prev st_in st_out0 st_out s' Hwc Hwp Hgc Hgp Hbf Hba E.
  inversion E; subst s'.
  exact (sl_reuse_sound sc B cur prev st_in st_out0 st_out Hwc Hwp Hgc Hgp Hbf Hba).
Qed.

(** Previous call: [t] held [&x] and the callee wrote [x] (base 1, the
    only copied base).  [filter] keeps the key [t] because [x] occurs in
    its value.  Current call: [t] holds the integer 5. *)
Definition nw1_prev : sl_state := sl_filter [1] nw_t_x.
Definition nw1_in : cmem :=
  nw_mem (fun b p => if (b =? 3) && (p =? 0) then Some (CCInt 5) else None).
Definition nw1_bad : sl_state :=
  match sl_reuse_upstream [1] sl_top nw1_prev with
  | Some s => s
  | None => sl_top
  end.

Lemma nw1_prev_wf : wf_bindings 8 nw1_prev.
Proof. apply sl_filter_bindings. apply wf_state_bindings. exact nw_t_x_wf. Qed.

Lemma nw1_prev_sound : gamma_state nw1_prev nw_st_t_x.
Proof.
  apply sl_filter_sound; [exact (proj1 nw_t_x_wf) | exact (proj1 (proj2 nw_t_x_wf)) | exact nw_t_x_sound].
Qed.

Lemma nw1_frame : base_frame [1] nw1_in nw1_in.
Proof. intros b _. split; [reflexivity | intro p; reflexivity]. Qed.

Lemma nw1_agree : bases_agree [1] nw_st_t_x nw1_in.
Proof.
  intros b [<- | []]. split; [reflexivity | intro p; reflexivity].
Qed.

Theorem companion_memexec_stale_reuse_keeps_key :
  sl_reuse_upstream [1] sl_top nw1_prev = Some nw1_bad /\
  sl_find nw_t nw1_bad = Some (nw_ptr 1).
Proof. split; vm_compute; reflexivity. Qed.

Theorem refute_memexec_stale_reuse : ~ reuse_sound_spec sl_reuse_upstream.
Proof.
  intro H.
  pose proof (H 8 [1] sl_top nw1_prev nw1_in nw_st_t_x nw1_in nw1_bad
                (sl_top_wf 8) nw1_prev_wf (sl_top_sound nw1_in) nw1_prev_sound
                nw1_frame nw1_agree (proj1 companion_memexec_stale_reuse_keeps_key)) as Hg.
  destruct (kfind nw_t (sl_zones nw1_bad)) as [z |] eqn:Ez; [| vm_compute in Ez; discriminate].
  destruct (Hg nw_t (nw_ptr 1) z (proj2 companion_memexec_stale_reuse_keeps_key) Ez)
    as [[c [He [Hgc _]]] _].
  assert (Hc : c = CCInt 5) by (vm_compute in He; congruence).
  subst c. vm_compute in Hgc. exact Hgc.
Qed.

Theorem companion_memexec_stale_reuse_fixed_drops_key :
  sl_find nw_t (sl_reuse [1] sl_top nw1_prev) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Entry 2: [memexec_merge_crash] (symbolic_locs.ml:59-63, 425-432)          *)
(** ========================================================================= *)

(** The reuse answers a state on every well-formed input, and that state is
    sound for every output memory that agrees with the previous output on the
    bases [B] and with the current input elsewhere. *)
Definition reuse_total_spec
    (reuse : list base_id -> sl_state -> sl_state -> option sl_state) : Prop :=
  forall sc B cur prev,
    wf_state sc cur -> wf_bindings sc prev ->
    exists s, reuse B cur prev = Some s /\
      (forall st_in st_out0 st_out,
         gamma_state cur st_in -> gamma_state prev st_out0 ->
         base_frame B st_in st_out -> bases_agree B st_out0 st_out ->
         gamma_state s st_out).

Theorem fixed_memexec_merge_crash_satisfies_spec :
  reuse_total_spec (fun B cur prev => Some (sl_reuse B cur prev)).
Proof.
  intros sc B cur prev Hcur Hprev. exists (sl_reuse B cur prev). split; [reflexivity |].
  intros st_in st_out0 st_out Hg Hp Hf Ha.
  exact (sl_reuse_sound sc B cur prev st_in st_out0 st_out Hcur Hprev Hg Hp Hf Ha).
Qed.

(** Same previous output; in the current input [t] is bound to [&y]. *)
Definition nw2_cur : sl_state := sl_add_key nw_t (nw_ptr 2) (nw_zvar 3) sl_top.

Lemma nw2_cur_wf : wf_state 8 nw2_cur.
Proof.
  apply sl_add_key_wf; [apply sl_top_wf | apply nw_ptr_wf; lia | apply nw_zvar_wf; lia].
Qed.

Theorem refute_memexec_merge_crash : ~ reuse_total_spec sl_reuse_upstream.
Proof.
  intro H. destruct (H 8 [1] nw2_cur nw1_prev nw2_cur_wf nw1_prev_wf) as [s [Hs _]].
  vm_compute in Hs. discriminate.
Qed.

Theorem companion_memexec_merge_crash_fixed_keeps_current :
  sl_find nw_t (sl_reuse [1] nw2_cur nw1_prev) = Some (nw_ptr 2).
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Entry 3: [free_dangling] (symbolic_locs.ml:215-220)                       *)
(** ========================================================================= *)

Definition free_sound_spec (free : list base_id -> sl_state -> sl_state) : Prop :=
  forall sc bs s st,
    wf_state sc s -> gamma_state s st ->
    gamma_state (free bs s) (cm_kill bs st).

Theorem fixed_free_dangling_satisfies_spec : free_sound_spec sl_free.
Proof. exact sl_free_sound. Qed.

(** [t] holds the address of the allocated base 1, which is freed. *)
Theorem refute_free_dangling : ~ free_sound_spec sl_free_upstream.
Proof.
  intro H.
  pose proof (H 8 [1] nw_t_x nw_st_t_x nw_t_x_wf nw_t_x_sound) as Hg.
  unfold sl_free_upstream in Hg.
  destruct (Hg nw_t (nw_ptr 1) (nw_zvar 3) eq_refl eq_refl) as [[c [He [_ Hn]]] _].
  assert (Hc : c = CCPtr 1 0) by (vm_compute in He; congruence).
  subst c. vm_compute in Hn. discriminate.
Qed.

Theorem companion_free_dangling_fixed_drops_key :
  sl_find nw_t (sl_free [1] nw_t_x) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Entries 4 and 5: recursion (symbolic_locs.ml:343-349, 538-547)            *)
(** ========================================================================= *)

(** The key [*p] (p is base 4) bound to 7, with zone [{p, x}] (x is base 1,
    a local of the recursive function). *)
Definition nw_p : sym_expr := ELVar 4 TyPtr false.
Definition nw_deref : sym_expr := ELMem nw_p (TyInt 32 true) false.
Definition nw_zderef : zone := ZMap [(1, IItvTop); (4, IItvTop)].
Definition nw_deref_7 : sl_state := sl_add_key nw_deref (nw_int 7) nw_zderef sl_top.

Lemma nw_zderef_wf : wf_zone nw_zderef.
Proof.
  split; [cbv; split; [reflexivity | exact I] |].
  constructor; [| constructor; [| constructor]];
    (split; [simpl; lia |]; split; [exact I | discriminate]).
Qed.

Lemma nw_deref_7_wf : wf_state 8 nw_deref_7.
Proof.
  apply sl_add_key_wf; [apply sl_top_wf | apply nw_int_wf | exact nw_zderef_wf].
Qed.

(** Memory where [p] holds [&x] and [x] holds 7. *)
Definition nw_st_deref : cmem :=
  nw_mem (fun b p =>
    if (b =? 4) && (p =? 0) then Some (CCPtr 1 0)
    else if (b =? 1) && (p =? 0) then Some (CCInt 7)
    else None).

Lemma nw_deref_7_sound : gamma_state nw_deref_7 nw_st_deref.
Proof.
  apply sl_add_key_sound; [apply kempty_wf | apply kempty_wf | apply sl_top_sound |]. split.
  - exists (CCInt 7). split; [reflexivity |]. split; [| exact I].
    simpl. left. reflexivity.
  - intros st' Ha.
    assert (H4 : cell st' 4 0 = Some (CCPtr 1 0)).
    { rewrite (Ha 4 0); [reflexivity |]. exists IItvTop. split; [reflexivity | exact I]. }
    assert (H1 : cell st' 1 0 = Some (CCInt 7)).
    { rewrite (Ha 1 0); [reflexivity |]. exists IItvTop. split; [reflexivity | exact I]. }
    unfold nw_deref, nw_p. cbn [raw_eval]. rewrite H4, H1. reflexivity.
Qed.

(** The substitution of the recursive call swaps [x] (base 1) with its
    shadow copy (base 2). *)
Definition nw_sg (b : base_id) : base_id :=
  if b =? 1 then 2 else if b =? 2 then 1 else b.

Lemma nw_sg_involutive : involutive nw_sg.
Proof.
  intro b. unfold nw_sg.
  destruct (Z.eqb_spec b 1) as [-> | N1]; [reflexivity |].
  destruct (Z.eqb_spec b 2) as [-> | N2]; [reflexivity |].
  simpl.
  destruct (Z.eqb_spec b 1) as [E | _]; [contradiction |].
  destruct (Z.eqb_spec b 2) as [E | _]; [contradiction | reflexivity].
Qed.

Lemma nw_sg_fixes : forall b, ~ In b [1; 2] -> nw_sg b = b.
Proof.
  intros b H. unfold nw_sg.
  destruct (Z.eqb_spec b 1) as [-> | N1]; [exfalso; apply H; left; reflexivity |].
  destruct (Z.eqb_spec b 2) as [-> | N2];
    [exfalso; apply H; right; left; reflexivity | reflexivity].
Qed.

(** After the substitution, the new instance of [x] is written. *)
Definition nw_st_rec : cmem := cm_write (cm_rename nw_sg nw_st_deref) 2 0 (CCInt 9).

Lemma nw_rec_frame : base_frame [1; 2] (cm_rename nw_sg nw_st_deref) nw_st_rec.
Proof.
  intros b Hn. split; [reflexivity |]. intro p.
  unfold nw_st_rec, cm_write. cbn [cm_cell].
  destruct (Z.eqb_spec b 2) as [-> | N2];
    [exfalso; apply Hn; right; left; reflexivity | reflexivity].
Qed.

Definition finalize_recursive_sound_spec
    (fin : option (list base_id) -> sl_state -> sl_state) : Prop :=
  forall sc D sg post st st',
    wf_state sc post -> gamma_state post st ->
    involutive sg -> (forall b, ~ In b D -> sg b = b) ->
    base_frame D (cm_rename sg st) st' ->
    gamma_state (fin (Some D) post) st'.

Theorem fixed_recursive_finalize_stale_satisfies_spec :
  finalize_recursive_sound_spec sl_finalize_call.
Proof. exact sl_finalize_recursive_call_sound. Qed.

Theorem refute_recursive_finalize_stale :
  ~ finalize_recursive_sound_spec sl_finalize_call_upstream.
Proof.
  intro H.
  pose proof (H 8 [1; 2] nw_sg nw_deref_7 nw_st_deref nw_st_rec
                nw_deref_7_wf nw_deref_7_sound nw_sg_involutive nw_sg_fixes nw_rec_frame) as Hg.
  unfold sl_finalize_call_upstream in Hg.
  destruct (Hg nw_deref (nw_int 7) nw_zderef eq_refl eq_refl) as [[c [He [Hgc _]]] _].
  assert (Hc : c = CCInt 9) by (vm_compute in He; congruence).
  subst c. vm_compute in Hgc. destruct Hgc as [Hx | []]. discriminate.
Qed.

Theorem companion_recursive_finalize_stale_fixed_drops_key :
  sl_find nw_deref (sl_finalize_call (Some [1; 2]) nw_deref_7) = None.
Proof. vm_compute. reflexivity. Qed.

Definition start_recursive_sound_spec
    (start : list val_entry -> option (list base_id) -> sl_state -> sl_state) : Prop :=
  forall sc ents D sg s st st',
    Forall (entry_wf sc) ents -> wf_state sc s ->
    Forall (entry_sound st) ents -> gamma_state s st ->
    involutive sg -> (forall b, ~ In b D -> sg b = b) ->
    base_frame D (cm_rename sg st) st' ->
    gamma_state (start ents (Some D) s) st'.

Theorem fixed_recursive_start_stale_satisfies_spec :
  start_recursive_sound_spec sl_start_call.
Proof. exact sl_start_recursive_call_sound. Qed.

Theorem companion_recursive_start_stale_keeps_key :
  sl_find nw_deref (sl_start_call_upstream [] (Some [1; 2]) nw_deref_7) = Some (nw_int 7).
Proof. vm_compute. reflexivity. Qed.

Theorem refute_recursive_start_stale :
  ~ start_recursive_sound_spec sl_start_call_upstream.
Proof.
  intro H.
  pose proof (H 8 [] [1; 2] nw_sg nw_deref_7 nw_st_deref nw_st_rec
                (Forall_nil _) nw_deref_7_wf (Forall_nil _) nw_deref_7_sound
                nw_sg_involutive nw_sg_fixes nw_rec_frame) as Hg.
  destruct (kfind nw_deref (sl_zones (sl_start_call_upstream [] (Some [1; 2]) nw_deref_7)))
    as [z |] eqn:Ez; [| vm_compute in Ez; discriminate].
  destruct (Hg nw_deref (nw_int 7) z companion_recursive_start_stale_keeps_key Ez)
    as [[c [He [Hgc _]]] _].
  assert (Hc : c = CCInt 9) by (vm_compute in He; congruence).
  subst c. vm_compute in Hgc. destruct Hgc as [Hx | []]. discriminate.
Qed.

Theorem companion_recursive_start_stale_fixed_drops_key :
  sl_find nw_deref (sl_start_call [] (Some [1; 2]) nw_deref_7) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Entry 6: [leave_scope_syntactic] (symbolic_locs.ml:343-349, 455-457)      *)
(** ========================================================================= *)

(** Frama-C removes at scope exit the keys that mention a leaving variable
    in their syntax or in their value, not those whose zone covers it.  A
    key such as [*p] with [p] pointing to a leaving local survives; this is
    sound in Frama-C only because the engine re-evaluates the address [p]
    (now an escaping address) with the main memory domain.  The
    unconditional specification is refuted. *)
Definition leave_scope_sound_spec
    (leave : list base_id -> sl_state -> sl_state) : Prop :=
  forall sc vars s st,
    wf_state sc s -> gamma_state s st ->
    gamma_state (leave vars s) (cm_kill vars st).

Theorem fixed_leave_scope_syntactic_satisfies_spec :
  leave_scope_sound_spec sl_leave_scope.
Proof. exact sl_leave_scope_sound. Qed.

Theorem refute_leave_scope_syntactic :
  ~ leave_scope_sound_spec sl_leave_scope_upstream.
Proof.
  intro H.
  pose proof (H 8 [1] nw_deref_7 nw_st_deref nw_deref_7_wf nw_deref_7_sound) as Hg.
  destruct (kfind nw_deref (sl_values (sl_leave_scope_upstream [1] nw_deref_7)))
    as [v |] eqn:Ev; [| vm_compute in Ev; discriminate].
  destruct (kfind nw_deref (sl_zones (sl_leave_scope_upstream [1] nw_deref_7)))
    as [z |] eqn:Ez; [| vm_compute in Ez; discriminate].
  destruct (Hg nw_deref v z Ev Ez) as [[c [He _]] _].
  vm_compute in He. discriminate.
Qed.

Theorem companion_leave_scope_syntactic_fixed_drops_key :
  sl_find nw_deref (sl_leave_scope [1] nw_deref_7) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Entry 7: [assign_self_reference] (symbolic_locs.ml:357-372)               *)
(** ========================================================================= *)

(** [add_lv] binds the written lvalue only when its location does not
    intersect the zone its address depends on.  Without this guard, the
    assignment [*p = 7] with [p == &p] records a key that no longer
    evaluates. *)
Definition store_value_sound_spec
    (store : sym_expr -> zone -> zone -> aval -> bool -> sl_state -> sl_state) : Prop :=
  forall sc lv z_lv z_ind v exact s st b p c,
    wf_state sc s -> wf_zone z_lv -> wf_zone z_ind ->
    gamma_state s st ->
    eval_addr st lv = Some (b, p) -> cm_live st b = true ->
    gamma_zone z_lv b p ->
    addr_footprint z_ind lv st ->
    gamma_aval v c -> nd st c ->
    gamma_state (store lv z_lv z_ind v exact s) (cm_write st b p c).

Theorem fixed_assign_self_reference_satisfies_spec :
  store_value_sound_spec sl_store_value.
Proof. exact sl_store_value_sound. Qed.

Definition sl_store_value_unguarded (lv : sym_expr) (z_lv z_ind : zone) (v : aval)
    (exact : bool) (s : sl_state) : sl_state :=
  sl_add_key lv v (z_join z_lv z_ind) (sl_kill z_lv s).

Definition nw7_st : cmem :=
  nw_mem (fun b p => if (b =? 4) && (p =? 0) then Some (CCPtr 4 0) else None).

Lemma nw7_addr_footprint : addr_footprint (nw_zvar 4) nw_deref nw7_st.
Proof.
  intros st' Ha. unfold nw_deref, nw_p. cbn [eval_addr raw_eval].
  rewrite (Ha 4 0 (nw_zvar_gamma 4 0)). reflexivity.
Qed.

Theorem refute_assign_self_reference :
  ~ store_value_sound_spec sl_store_value_unguarded.
Proof.
  intro H.
  assert (Hz : wf_zone (nw_zvar 4)) by (apply nw_zvar_wf; lia).
  pose proof (H 8 nw_deref (nw_zvar 4) (nw_zvar 4) (nw_int 7) false sl_top nw7_st 4 0 (CCInt 7)
                (sl_top_wf 8) Hz Hz (sl_top_sound nw7_st) eq_refl eq_refl
                (nw_zvar_gamma 4 0) nw7_addr_footprint) as Hg.
  assert (Hg7 : gamma_aval (nw_int 7) (CCInt 7)) by (simpl; left; reflexivity).
  specialize (Hg Hg7 I).
  destruct (kfind nw_deref
              (sl_values (sl_store_value_unguarded nw_deref (nw_zvar 4) (nw_zvar 4)
                            (nw_int 7) false sl_top)))
    as [v |] eqn:Ev; [| vm_compute in Ev; discriminate].
  destruct (kfind nw_deref
              (sl_zones (sl_store_value_unguarded nw_deref (nw_zvar 4) (nw_zvar 4)
                           (nw_int 7) false sl_top)))
    as [z |] eqn:Ez; [| vm_compute in Ez; discriminate].
  destruct (Hg nw_deref v z Ev Ez) as [[c [He _]] _].
  vm_compute in He. discriminate.
Qed.

Theorem companion_assign_self_reference_fixed_drops_key :
  sl_find nw_deref
    (sl_store_value nw_deref (nw_zvar 4) (nw_zvar 4) (nw_int 7) false sl_top) = None.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Companion: [Memory.widen] (symbolic_locs.ml:311-314)                      *)
(** ========================================================================= *)

(** Frama-C's widening keeps the zones and indexes of its second argument
    for keys that are no longer bound to a value: the result has a zone
    for a key without value.  The lookup functions never read such an
    entry, so this is not a soundness defect; the verified [sl_widen]
    prunes both maps. *)
Theorem companion_widen_orphan_zone_upstream :
  kfind nw_t (sl_values (sl_widen_upstream 8 [] sl_top nw_t_x)) = None /\
  kfind nw_t (sl_zones (sl_widen_upstream 8 [] sl_top nw_t_x)) = Some (nw_zvar 3).
Proof. split; vm_compute; reflexivity. Qed.
