From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From KernelStdlibAuxVerified Require Import KsaBase.
From KernelStdlibAuxVerified Require Export KsaAnalysisCore.

Open Scope Z_scope.

(** * KsaAnalysis: Formal Verification of Frama-C Kernel Analysis and Filecheck

    Stage 47 (KernelStdlibAux_core) formal models, verified implementations,
    faithful upstream models, soundness theorems, and negative witnesses for:
      1-3. Re-exported from KsaAnalysisCore (destructors, undefined_sequence, bit_utils)
      4. service_graph.ml (KSA-ANA-04, #393)
      5. exn_flow.ml      (KSA-ANA-05, #394)
      6. logic_deps.ml    (KSA-ANA-06, #395)
      7. dataflow2.ml     (post-fixpoint soundness)
      8. dominators.ml    (path-containment soundness via KsaBase.cfg_path)
      9. filecheck.ml     (AST well-typedness invariant)
*)

(** ** 4. Service Graph Root-Fixpoint Invariant (service_graph.ml, #393) *)

Record sg_status : Type := mk_sg_status {
  sg_is_root : bool;
  sg_root : node_id;
}.

Definition sg_state : Type := node_id -> sg_status.

Definition sg_upd (st : sg_state) (v : node_id) (s : sg_status) : sg_state :=
  fun x => if Z.eqb x v then s else st x.

Fixpoint has_diff_pred_root (edges : list cfg_edge) (st : sg_state) (v : node_id) : bool :=
  match edges with
  | [] => false
  | (u, w) :: rest =>
    (Z.eqb w v && negb (Z.eqb (sg_root (st u)) (sg_root (st v))))
    || has_diff_pred_root rest st v
  end.

Definition sg_update_vertex (edges : list cfg_edge) (st : sg_state) (v : node_id) : sg_state * bool :=
  if negb (sg_is_root (st v)) && has_diff_pred_root edges st v then
    (sg_upd st v (mk_sg_status true v), true)
  else
    (st, false).

Fixpoint sg_pass (edges : list cfg_edge) (order : list node_id) (st : sg_state)
  : sg_state * bool :=
  match order with
  | [] => (st, false)
  | v :: rest =>
    let '(st1, ch1) := sg_update_vertex edges st v in
    let '(st2, ch2) := sg_pass edges rest st1 in
    (st2, ch1 || ch2)
  end.

(* Upstream service_graph.ml:272-281: executes only a single pass of update_vertex. *)
Definition service_graph_compute_upstream
  (edges : list cfg_edge) (order : list node_id) (init : sg_state) : sg_state :=
  fst (sg_pass edges order init).

Fixpoint sg_fixpoint (fuel : nat) (edges : list cfg_edge) (order : list node_id) (st : sg_state)
  : sg_state :=
  match fuel with
  | O => st
  | S fuel' =>
    let '(st', changed) := sg_pass edges order st in
    if changed then sg_fixpoint fuel' edges order st' else st'
  end.

(* Verified: iterates update_vertex until fixpoint (bounded by S (length order)). *)
Definition service_graph_compute_verified
  (edges : list cfg_edge) (order : list node_id) (init : sg_state) : sg_state :=
  sg_fixpoint (S (length order)) edges order init.

Definition sg_edge_invariant (edges : list cfg_edge) (st : sg_state) : Prop :=
  forall u v, In (u, v) edges ->
    sg_root (st u) = sg_root (st v) \/ sg_is_root (st v) = true.

(* 5-node witness matching repro_sg.c: R1=1, R2=2, A=3, B=4, C=5. *)
Definition sg_witness_edges : list cfg_edge :=
  [ (1, 3); (1, 5); (2, 4); (3, 4); (4, 5); (5, 3) ].

Definition sg_witness_order : list node_id := [1; 2; 3; 4; 5].

Definition sg_witness_init : sg_state := fun v =>
  if Z.eqb v 1 then mk_sg_status true 1
  else if Z.eqb v 2 then mk_sg_status true 2
  else if Z.eqb v 3 then mk_sg_status false 1
  else if Z.eqb v 4 then mk_sg_status false 2
  else mk_sg_status false 1.

Theorem refute_buggy_service_graph_single_pass :
  let st_bug := service_graph_compute_upstream sg_witness_edges sg_witness_order sg_witness_init in
  let st_fix := service_graph_compute_verified sg_witness_edges sg_witness_order sg_witness_init in
  ~ sg_edge_invariant sg_witness_edges st_bug /\
  sg_is_root (st_bug 5) = true /\
  sg_is_root (st_bug 3) = false /\
  sg_root (st_bug 5) = 5 /\
  sg_root (st_bug 3) = 1 /\
  sg_is_root (st_fix 3) = true.
Proof.
  simpl. repeat split; try reflexivity.
  intro Hinv.
  destruct (Hinv 5 3 ltac:(simpl; auto 10)) as [Heq | Hroot]; simpl in *; discriminate.
Qed.

Fixpoint count_non_roots (order : list node_id) (st : sg_state) : nat :=
  match order with
  | [] => O
  | v :: rest =>
    (if sg_is_root (st v) then O else 1%nat) + count_non_roots rest st
  end.

Lemma count_non_roots_le_length : forall order st,
  (count_non_roots order st <= length order)%nat.
Proof.
  induction order as [| v rest IH]; intro st; simpl; [lia |].
  specialize (IH st). destruct (sg_is_root (st v)); lia.
Qed.

Lemma has_diff_pred_root_false_iff : forall edges st v,
  has_diff_pred_root edges st v = false <->
  forall u, In (u, v) edges -> sg_root (st u) = sg_root (st v).
Proof.
  induction edges as [| [a b] rest IH]; intros st v; simpl.
  - split; [intros _ ? [] | intros _; reflexivity].
  - rewrite orb_false_iff, IH.
    split.
    + intros [Hab Hrest] u [Heq | Hin].
      * inversion Heq; subst. rewrite Z.eqb_refl in Hab. simpl in Hab.
        apply negb_false_iff in Hab. apply Z.eqb_eq in Hab. exact Hab.
      * exact (Hrest u Hin).
    + intro H. split.
      * destruct (Z.eqb b v) eqn:Hbv; [| reflexivity].
        apply Z.eqb_eq in Hbv. subst b.
        rewrite (H a (or_introl eq_refl)), Z.eqb_refl. reflexivity.
      * intros u Hin. apply H. right. exact Hin.
Qed.

Lemma sg_update_vertex_mono : forall edges st v x,
  sg_is_root (st x) = true ->
  sg_is_root (fst (sg_update_vertex edges st v) x) = true.
Proof.
  intros edges st v x Hx. unfold sg_update_vertex.
  destruct (negb (sg_is_root (st v)) && has_diff_pred_root edges st v); simpl; [| exact Hx].
  unfold sg_upd. destruct (Z.eqb x v); [reflexivity | exact Hx].
Qed.

Lemma sg_pass_unchanged : forall edges order st st',
  sg_pass edges order st = (st', false) ->
  st' = st /\
  (forall v, In v order ->
     sg_is_root (st v) = true \/
     forall u, In (u, v) edges -> sg_root (st u) = sg_root (st v)).
Proof.
  induction order as [| v rest IH]; intros st st' Hpass; simpl in Hpass.
  - inversion Hpass; subst. split; [reflexivity | intros ? []].
  - destruct (sg_update_vertex edges st v) as [st1 ch1] eqn:Hu.
    destruct (sg_pass edges rest st1) as [st2 ch2] eqn:Hp.
    inversion Hpass; subst.
    apply orb_false_iff in H1. destruct H1 as [-> ->].
    unfold sg_update_vertex in Hu.
    destruct (negb (sg_is_root (st v)) && has_diff_pred_root edges st v) eqn:Hc;
      [inversion Hu; discriminate |].
    inversion Hu; subst st1.
    destruct (IH st st' Hp) as [<- Hrest].
    split; [reflexivity |].
    intros w [<- | Hin]; [| exact (Hrest w Hin)].
    apply andb_false_iff in Hc. destruct Hc as [Hr | Hdiff].
    + left. apply negb_false_iff in Hr. exact Hr.
    + right. apply has_diff_pred_root_false_iff. exact Hdiff.
Qed.

Lemma count_non_roots_mono : forall xs st1 st2,
  (forall x, sg_is_root (st1 x) = true -> sg_is_root (st2 x) = true) ->
  (count_non_roots xs st2 <= count_non_roots xs st1)%nat.
Proof.
  induction xs as [| y rest IH]; intros st1 st2 Hmono; simpl; [lia |].
  specialize (IH st1 st2 Hmono).
  destruct (sg_is_root (st1 y)) eqn:H1.
  - rewrite (Hmono y H1). lia.
  - destruct (sg_is_root (st2 y)); lia.
Qed.

Lemma count_non_roots_strict : forall xs st1 st2 v,
  In v xs ->
  (forall x, sg_is_root (st1 x) = true -> sg_is_root (st2 x) = true) ->
  sg_is_root (st1 v) = false ->
  sg_is_root (st2 v) = true ->
  (count_non_roots xs st2 < count_non_roots xs st1)%nat.
Proof.
  induction xs as [| y rest IH]; intros st1 st2 v Hin Hmono H1 H2; simpl in *; [contradiction |].
  destruct Hin as [<- | Hin].
  - rewrite H1, H2. pose proof (count_non_roots_mono rest st1 st2 Hmono). lia.
  - pose proof (IH st1 st2 v Hin Hmono H1 H2).
    destruct (sg_is_root (st1 y)) eqn:Hy1.
    + rewrite (Hmono y Hy1). lia.
    + destruct (sg_is_root (st2 y)); lia.
Qed.

Lemma sg_pass_changed_decreases : forall edges full_order order st st' ch,
  (forall v, In v order -> In v full_order) ->
  sg_pass edges order st = (st', ch) ->
  (forall x, sg_is_root (st x) = true -> sg_is_root (st' x) = true) /\
  (ch = true -> (count_non_roots full_order st' < count_non_roots full_order st)%nat).
Proof.
  induction order as [| v rest IH]; intros st st' ch Hsub Hpass; simpl in Hpass.
  - inversion Hpass; subst. split; [intros x H; exact H | discriminate].
  - destruct (sg_update_vertex edges st v) as [st1 ch1] eqn:Hu.
    destruct (sg_pass edges rest st1) as [st2 ch2] eqn:Hp.
    inversion Hpass; subst.
    assert (Hmono1 : forall x, sg_is_root (st x) = true -> sg_is_root (st1 x) = true).
    { intros x Hx. pose proof (sg_update_vertex_mono edges st v x Hx) as Hm.
      rewrite Hu in Hm. exact Hm. }
    assert (Hsub_rest : forall w, In w rest -> In w full_order) by (intros w Hw; apply Hsub; right; exact Hw).
    destruct (IH st1 st' ch2 Hsub_rest Hp) as [Hmono2 Hdec2].
    split.
    + intros x Hx. apply Hmono2. apply Hmono1. exact Hx.
    + intro Hch. apply orb_true_iff in Hch. destruct Hch as [Hch1 | Hch2].
      * unfold sg_update_vertex in Hu.
        destruct (negb (sg_is_root (st v)) && has_diff_pred_root edges st v) eqn:Hc;
          [| inversion Hu; subst; discriminate].
        inversion Hu; subst st1 ch1.
        apply andb_true_iff in Hc. destruct Hc as [Hnr _].
        apply negb_true_iff in Hnr.
        assert (Hlt1 : (count_non_roots full_order (sg_upd st v (mk_sg_status true v)) <
                        count_non_roots full_order st)%nat).
        { apply count_non_roots_strict with (v := v).
          - apply Hsub. left. reflexivity.
          - exact Hmono1.
          - exact Hnr.
          - unfold sg_upd. rewrite Z.eqb_refl. reflexivity. }
        pose proof (count_non_roots_mono full_order _ st' Hmono2). lia.
      * pose proof (Hdec2 Hch2).
        pose proof (count_non_roots_mono full_order st st1 Hmono1). lia.
Qed.

Lemma sg_fixpoint_sound : forall fuel edges order st,
  (forall u v, In (u, v) edges -> In v order) ->
  (count_non_roots order st < fuel)%nat ->
  sg_edge_invariant edges (sg_fixpoint fuel edges order st).
Proof.
  induction fuel as [| fuel' IH]; intros edges order st Hcov Hlt; [lia |].
  simpl. destruct (sg_pass edges order st) as [st' ch] eqn:Hp.
  destruct ch.
  - apply IH; [exact Hcov |].
    destruct (sg_pass_changed_decreases edges order order st st' true (fun _ H => H) Hp) as [_ Hdec].
    specialize (Hdec eq_refl). lia.
  - destruct (sg_pass_unchanged edges order st st' Hp) as [-> Hinv].
    intros u v Huv.
    destruct (Hinv v (Hcov u v Huv)) as [Hr | Heq].
    + right. exact Hr.
    + left. exact (Heq u Huv).
Qed.

Theorem fixed_service_graph_fixpoint_satisfies_spec :
  forall edges order init,
    (forall u v, In (u, v) edges -> In v order) ->
    sg_edge_invariant edges (service_graph_compute_verified edges order init).
Proof.
  intros edges order init Hcov.
  unfold service_graph_compute_verified.
  apply sg_fixpoint_sound; [exact Hcov |].
  pose proof (count_non_roots_le_length order init). lia.
Qed.

(** ** 5. Exception Dispatch Scoping & Rethrow (exn_flow.ml, #394) *)

Definition exn_ty : Type := Z.
Definition handler_lbl : Type := Z.

Definition TY_INT : exn_ty := 1.
Definition TY_DOUBLE : exn_ty := 2.
Definition TY_EXN_STRUCT : exn_ty := 99.
Definition LBL_RET : handler_lbl := 0.

Record catch_frame : Type := mk_catch_frame {
  cf_typed : list (exn_ty * handler_lbl);
  cf_catch_all : option handler_lbl;
}.

Definition handler_stack : Type := list catch_frame.

Inductive throw_stmt : Type :=
| ThrowVal (ty : exn_ty)
| ThrowRethrow.

Fixpoint assoc_exn (ty : exn_ty) (tbl : list (exn_ty * handler_lbl)) : option handler_lbl :=
  match tbl with
  | [] => None
  | (t, lbl) :: rest => if Z.eqb ty t then Some lbl else assoc_exn ty rest
  end.

Fixpoint flat_typed_lookup (ty : exn_ty) (stack : handler_stack) : option handler_lbl :=
  match stack with
  | [] => None
  | f :: rest =>
    match assoc_exn ty (cf_typed f) with
    | Some lbl => Some lbl
    | None => flat_typed_lookup ty rest
    end
  end.

Fixpoint innermost_catch_all (stack : handler_stack) : option handler_lbl :=
  match stack with
  | [] => None
  | f :: rest =>
    match cf_catch_all f with
    | Some lbl => Some lbl
    | None => innermost_catch_all rest
    end
  end.

(* Upstream exn_flow.ml:535-541, 774-781: flat typed lookup before catch_all; struct type on rethrow. *)
Definition exn_dispatch_upstream
  (stack : handler_stack) (active_ty : exn_ty) (th : throw_stmt) : handler_lbl :=
  let lookup_ty := match th with ThrowVal t => t | ThrowRethrow => TY_EXN_STRUCT end in
  match flat_typed_lookup lookup_ty stack with
  | Some lbl => lbl
  | None =>
    match innermost_catch_all stack with
    | Some lbl => lbl
    | None => LBL_RET
    end
  end.

Definition effective_exn_ty (active_ty : exn_ty) (th : throw_stmt) : exn_ty :=
  match th with
  | ThrowVal t => t
  | ThrowRethrow => active_ty
  end.

Fixpoint exn_dispatch_stack (stack : handler_stack) (eff_ty : exn_ty) : handler_lbl :=
  match stack with
  | [] => LBL_RET
  | f :: rest =>
    match assoc_exn eff_ty (cf_typed f) with
    | Some lbl => lbl
    | None =>
      match cf_catch_all f with
      | Some lbl => lbl
      | None => exn_dispatch_stack rest eff_ty
      end
    end
  end.

(* Verified: innermost lexical frame first (catch(...) shadows outer typed handlers) + active_ty rethrow. *)
Definition exn_dispatch_verified
  (stack : handler_stack) (active_ty : exn_ty) (th : throw_stmt) : handler_lbl :=
  exn_dispatch_stack stack (effective_exn_ty active_ty th).

Inductive cpp_exn_spec : handler_stack -> exn_ty -> handler_lbl -> Prop :=
| CppExnEmpty : forall ty,
    cpp_exn_spec [] ty LBL_RET
| CppExnTyped : forall f rest ty lbl,
    assoc_exn ty (cf_typed f) = Some lbl ->
    cpp_exn_spec (f :: rest) ty lbl
| CppExnCatchAll : forall f rest ty lbl,
    assoc_exn ty (cf_typed f) = None ->
    cf_catch_all f = Some lbl ->
    cpp_exn_spec (f :: rest) ty lbl
| CppExnUnwind : forall f rest ty lbl,
    assoc_exn ty (cf_typed f) = None ->
    cf_catch_all f = None ->
    cpp_exn_spec rest ty lbl ->
    cpp_exn_spec (f :: rest) ty lbl.

(* Witness matching try { try { throw 1; } catch (...) { throw; } } catch (int e) {} *)
Definition exn_inner_frame : catch_frame := mk_catch_frame [] (Some 10).
Definition exn_outer_frame : catch_frame := mk_catch_frame [(TY_INT, 20)] None.

Theorem refute_buggy_exn_flow_rethrow_and_catch_all :
  let nested := [exn_inner_frame; exn_outer_frame] in
  let outer := [exn_outer_frame] in
  exn_dispatch_upstream nested TY_INT (ThrowVal TY_INT) = 20 /\
  exn_dispatch_verified nested TY_INT (ThrowVal TY_INT) = 10 /\
  ~ cpp_exn_spec nested TY_INT (exn_dispatch_upstream nested TY_INT (ThrowVal TY_INT)) /\
  exn_dispatch_upstream outer TY_INT ThrowRethrow = LBL_RET /\
  exn_dispatch_verified outer TY_INT ThrowRethrow = 20 /\
  ~ cpp_exn_spec outer TY_INT (exn_dispatch_upstream outer TY_INT ThrowRethrow).
Proof.
  simpl. repeat split; try reflexivity.
  - intro H. inversion H; subst; simpl in *; discriminate.
  - intro H. inversion H; subst; simpl in *; discriminate.
Qed.

Theorem fixed_exn_flow_dispatch_satisfies_spec :
  forall stack active_ty th,
    cpp_exn_spec stack (effective_exn_ty active_ty th)
      (exn_dispatch_verified stack active_ty th) /\
    (forall lbl,
       cpp_exn_spec stack (effective_exn_ty active_ty th) lbl ->
       lbl = exn_dispatch_verified stack active_ty th).
Proof.
  intros stack active_ty th.
  unfold exn_dispatch_verified.
  set (eff := effective_exn_ty active_ty th).
  induction stack as [| f rest IH]; simpl.
  - split; [constructor | intros lbl H; inversion H; reflexivity].
  - destruct (assoc_exn eff (cf_typed f)) as [lbl |] eqn:Ht.
    + split; [apply CppExnTyped; exact Ht |].
      intros lbl' H. inversion H; subst; congruence.
    + destruct (cf_catch_all f) as [lbl |] eqn:Hca.
      * split; [apply CppExnCatchAll; assumption |].
        intros lbl' H. inversion H; subst; congruence.
      * destruct IH as [Hspec Huniq].
        split; [apply CppExnUnwind; assumption |].
        intros lbl' H. inversion H; subst; try congruence.
        apply Huniq. assumption.
Qed.

(** ** 6. Logic Dependency Completeness & Safety (logic_deps.ml, #395) *)

Inductive dep_zone : Type :=
| DepZone (z : zone)
| DepTop.

Definition dep_mem (b off : Z) (d : dep_zone) : bool :=
  match d with
  | DepTop => true
  | DepZone z => zone_mem b off z
  end.

Definition dep_zone_join (d1 d2 : dep_zone) : dep_zone :=
  match d1, d2 with
  | DepTop, _ | _, DepTop => DepTop
  | DepZone z1, DepZone z2 => DepZone (z1 ++ z2)
  end.

Record dep_summary : Type := mk_dep_summary {
  ds_zone : dep_zone;
  ds_alloc : bool;
}.

Definition dep_empty : dep_summary := mk_dep_summary (DepZone []) false.

Definition dep_join (d1 d2 : dep_summary) : dep_summary :=
  mk_dep_summary (dep_zone_join (ds_zone d1) (ds_zone d2)) (ds_alloc d1 || ds_alloc d2).

Inductive logic_label : Type :=
| LHere
| LPre
| LPost
| LOld
| LStmt (sid : Z).

Inductive acsl_term : Type :=
| ATConst (v : Z)
| ATLval (b : loc_id) (off : Z)
| ATAdd (t1 t2 : acsl_term)
| ATApp (lbls : list logic_label) (args : acsl_term_list)
with acsl_term_list : Type :=
| ATNil
| ATCons (h : acsl_term) (t : acsl_term_list).

Inductive acsl_pred : Type :=
| APEq (t1 t2 : acsl_term)
| APAnd (p1 p2 : acsl_pred)
| APValid (lbl : logic_label) (ptr : acsl_term).

(* Upstream logic_deps.ml:388-411: omits Tapp memory labels; ignores deallocation on Pvalid. *)
Fixpoint logic_deps_term_upstream (t : acsl_term) : dep_summary :=
  match t with
  | ATConst _ => dep_empty
  | ATLval b off => mk_dep_summary (DepZone [mk_byte_range b off (off + 1)]) false
  | ATAdd t1 t2 => dep_join (logic_deps_term_upstream t1) (logic_deps_term_upstream t2)
  | ATApp _ args => logic_deps_terms_upstream args
  end
with logic_deps_terms_upstream (xs : acsl_term_list) : dep_summary :=
  match xs with
  | ATNil => dep_empty
  | ATCons h r => dep_join (logic_deps_term_upstream h) (logic_deps_terms_upstream r)
  end.

Fixpoint logic_deps_pred_upstream (p : acsl_pred) : dep_summary :=
  match p with
  | APEq t1 t2 => dep_join (logic_deps_term_upstream t1) (logic_deps_term_upstream t2)
  | APAnd p1 p2 => dep_join (logic_deps_pred_upstream p1) (logic_deps_pred_upstream p2)
  | APValid _ ptr => logic_deps_term_upstream ptr
  end.

(* Verified: conservatively marks memory-labeled Tapp as DepTop and Pvalid as allocation-dependent. *)
Fixpoint logic_deps_term_verified (t : acsl_term) : dep_summary :=
  match t with
  | ATConst _ => dep_empty
  | ATLval b off => mk_dep_summary (DepZone [mk_byte_range b off (off + 1)]) false
  | ATAdd t1 t2 => dep_join (logic_deps_term_verified t1) (logic_deps_term_verified t2)
  | ATApp lbls args =>
    match lbls with
    | [] => logic_deps_terms_verified args
    | _ :: _ => mk_dep_summary DepTop true
    end
  end
with logic_deps_terms_verified (xs : acsl_term_list) : dep_summary :=
  match xs with
  | ATNil => dep_empty
  | ATCons h r => dep_join (logic_deps_term_verified h) (logic_deps_terms_verified r)
  end.

Fixpoint logic_deps_pred_verified (p : acsl_pred) : dep_summary :=
  match p with
  | APEq t1 t2 => dep_join (logic_deps_term_verified t1) (logic_deps_term_verified t2)
  | APAnd p1 p2 => dep_join (logic_deps_pred_verified p1) (logic_deps_pred_verified p2)
  | APValid _ ptr => dep_join (logic_deps_term_verified ptr) (mk_dep_summary (DepZone []) true)
  end.

Record logic_state : Type := mk_logic_state {
  ls_mem : loc_id -> Z -> Z;
  ls_alloc : loc_id -> bool;
}.

Definition states_agree_on (d : dep_summary) (s1 s2 : logic_state) : Prop :=
  (forall b off, dep_mem b off (ds_zone d) = true -> ls_mem s1 b off = ls_mem s2 b off) /\
  (ds_alloc d = true -> forall b, ls_alloc s1 b = ls_alloc s2 b).

(* Semantic evaluation parameterized by pure vs memory-reading logic function oracle. *)
Fixpoint eval_acsl_term
  (pure_fn : list Z -> Z) (mem_fn : logic_state -> list Z -> Z)
  (s : logic_state) (t : acsl_term) : Z :=
  match t with
  | ATConst v => v
  | ATLval b off => ls_mem s b off
  | ATAdd t1 t2 => eval_acsl_term pure_fn mem_fn s t1 + eval_acsl_term pure_fn mem_fn s t2
  | ATApp lbls args =>
    let vs := eval_acsl_terms pure_fn mem_fn s args in
    match lbls with
    | [] => pure_fn vs
    | _ :: _ => mem_fn s vs
    end
  end
with eval_acsl_terms
  (pure_fn : list Z -> Z) (mem_fn : logic_state -> list Z -> Z)
  (s : logic_state) (xs : acsl_term_list) : list Z :=
  match xs with
  | ATNil => []
  | ATCons h r => eval_acsl_term pure_fn mem_fn s h :: eval_acsl_terms pure_fn mem_fn s r
  end.

Fixpoint eval_acsl_pred
  (pure_fn : list Z -> Z) (mem_fn : logic_state -> list Z -> Z)
  (s : logic_state) (p : acsl_pred) : bool :=
  match p with
  | APEq t1 t2 => Z.eqb (eval_acsl_term pure_fn mem_fn s t1) (eval_acsl_term pure_fn mem_fn s t2)
  | APAnd p1 p2 => eval_acsl_pred pure_fn mem_fn s p1 && eval_acsl_pred pure_fn mem_fn s p2
  | APValid _ ptr => ls_alloc s (eval_acsl_term pure_fn mem_fn s ptr)
  end.

Lemma dep_mem_join : forall b off d1 d2,
  dep_mem b off (dep_zone_join d1 d2) = dep_mem b off d1 || dep_mem b off d2.
Proof.
  intros b off [z1 |] [z2 |]; simpl; try reflexivity.
  - apply zone_mem_app.
  - symmetry. apply orb_true_r.
Qed.

Lemma states_agree_join_l : forall d1 d2 s1 s2,
  states_agree_on (dep_join d1 d2) s1 s2 -> states_agree_on d1 s1 s2.
Proof.
  intros d1 d2 s1 s2 [Hm Ha]. split.
  - intros b off H. apply Hm. simpl. rewrite dep_mem_join, H. reflexivity.
  - intro H. apply Ha. simpl. rewrite H. reflexivity.
Qed.

Lemma states_agree_join_r : forall d1 d2 s1 s2,
  states_agree_on (dep_join d1 d2) s1 s2 -> states_agree_on d2 s1 s2.
Proof.
  intros d1 d2 s1 s2 [Hm Ha]. split.
  - intros b off H. apply Hm. simpl. rewrite dep_mem_join, H, orb_true_r. reflexivity.
  - intro H. apply Ha. simpl. rewrite H, orb_true_r. reflexivity.
Qed.

Theorem refute_buggy_logic_deps_tapp_and_valid :
  let pure_fn := fun (_ : list Z) => 0 in
  let mem_fn := fun (s : logic_state) (_ : list Z) => ls_mem s 10 0 in
  let s1 := mk_logic_state (fun b _ => if Z.eqb b 10 then 42 else 0) (fun _ => true) in
  let s2 := mk_logic_state (fun _ _ => 0) (fun b => negb (Z.eqb b 20)) in
  let p_tapp := APEq (ATApp [LHere] ATNil) (ATConst 42) in
  let p_valid := APValid LHere (ATConst 20) in
  states_agree_on (logic_deps_pred_upstream p_tapp) s1 s2 /\
  eval_acsl_pred pure_fn mem_fn s1 p_tapp <> eval_acsl_pred pure_fn mem_fn s2 p_tapp /\
  states_agree_on (logic_deps_pred_upstream p_valid) s1 s2 /\
  eval_acsl_pred pure_fn mem_fn s1 p_valid <> eval_acsl_pred pure_fn mem_fn s2 p_valid.
Proof.
  simpl. repeat split; discriminate.
Qed.

Lemma logic_deps_term_verified_sound :
  forall pure_fn mem_fn
    (Hext : forall s1 s2 vs,
       (forall b off, ls_mem s1 b off = ls_mem s2 b off) ->
       (forall b, ls_alloc s1 b = ls_alloc s2 b) ->
       mem_fn s1 vs = mem_fn s2 vs)
    t s1 s2,
    states_agree_on (logic_deps_term_verified t) s1 s2 ->
    eval_acsl_term pure_fn mem_fn s1 t = eval_acsl_term pure_fn mem_fn s2 t.
Proof.
  intros pure_fn mem_fn Hext.
  fix IH 1. intros t s1 s2 Hag.
  destruct t as [v | b off | t1 t2 | lbls args]; simpl in *.
  - reflexivity.
  - destruct Hag as [Hm _]. apply Hm. simpl. unfold in_byte_range. simpl.
    rewrite Z.eqb_refl, Z.leb_refl.
    assert (Hlt : Z.ltb off (off + 1) = true) by (apply Z.ltb_lt; lia).
    rewrite Hlt. reflexivity.
  - f_equal.
    + apply IH. eapply states_agree_join_l. exact Hag.
    + apply IH. eapply states_agree_join_r. exact Hag.
  - destruct lbls as [| l ls].
    + f_equal.
      revert Hag. induction args as [| a rest IHa]; intro Hag; simpl in *; [reflexivity |].
      f_equal.
      * apply IH. eapply states_agree_join_l. exact Hag.
      * apply IHa. eapply states_agree_join_r. exact Hag.
    + destruct Hag as [Hm Ha].
      assert (Hmem : forall b off, ls_mem s1 b off = ls_mem s2 b off) by (intros b off; apply Hm; reflexivity).
      assert (Hall : forall b, ls_alloc s1 b = ls_alloc s2 b) by (apply Ha; reflexivity).
      assert (Hargs : eval_acsl_terms pure_fn mem_fn s1 args = eval_acsl_terms pure_fn mem_fn s2 args).
      { induction args as [| a rest IHa]; simpl; [reflexivity |].
        f_equal; [| exact IHa].
        apply IH. split; [intros b off _; exact (Hmem b off) | intros _ b; exact (Hall b)]. }
      rewrite Hargs. apply Hext; assumption.
Qed.

Theorem fixed_logic_deps_tapp_and_valid_satisfies_spec :
  forall pure_fn mem_fn
    (Hext : forall s1 s2 vs,
       (forall b off, ls_mem s1 b off = ls_mem s2 b off) ->
       (forall b, ls_alloc s1 b = ls_alloc s2 b) ->
       mem_fn s1 vs = mem_fn s2 vs)
    p s1 s2,
    states_agree_on (logic_deps_pred_verified p) s1 s2 ->
    eval_acsl_pred pure_fn mem_fn s1 p = eval_acsl_pred pure_fn mem_fn s2 p.
Proof.
  intros pure_fn mem_fn Hext.
  induction p as [t1 t2 | p1 IHp1 p2 IHp2 | lbl ptr]; intros s1 s2 Hag; simpl in *.
  - f_equal.
    + apply (logic_deps_term_verified_sound pure_fn mem_fn Hext).
      eapply states_agree_join_l. exact Hag.
    + apply (logic_deps_term_verified_sound pure_fn mem_fn Hext).
      eapply states_agree_join_r. exact Hag.
  - f_equal.
    + apply IHp1. eapply states_agree_join_l. exact Hag.
    + apply IHp2. eapply states_agree_join_r. exact Hag.
  - assert (Hptr : eval_acsl_term pure_fn mem_fn s1 ptr = eval_acsl_term pure_fn mem_fn s2 ptr).
    { apply (logic_deps_term_verified_sound pure_fn mem_fn Hext).
      eapply states_agree_join_l. exact Hag. }
    rewrite Hptr.
    destruct (states_agree_join_r _ _ _ _ Hag) as [_ Ha].
    apply Ha. reflexivity.
Qed.

(* Empty loop body and Pre/Post contract labels (logic_deps.ml:280-282, 302-304, 490-570). *)
Definition loop_annot_target_upstream (loop_sid : Z) (body : list Z) : ksa_res Z :=
  match body with
  | [] => KErr KErrCrash
  | b :: _ => KOk b
  end.

Definition loop_annot_target_verified (loop_sid : Z) (body : list Z) : ksa_res Z :=
  match body with
  | [] => KOk loop_sid
  | b :: _ => KOk b
  end.

Definition resolve_contract_label_upstream (in_ensures : bool) (lbl : logic_label)
  : ksa_res logic_label :=
  match lbl with
  | LPre => KErr KErrCrash
  | LPost => KErr KErrCrash
  | _ => KOk lbl
  end.

Definition resolve_contract_label_verified (in_ensures : bool) (lbl : logic_label)
  : ksa_res logic_label :=
  match lbl with
  | LPre => KOk LOld
  | LPost => KOk (if in_ensures then LHere else LPost)
  | LOld => KOk LOld
  | LHere => KOk LHere
  | LStmt sid => KOk (LStmt sid)
  end.

Theorem refute_buggy_logic_deps_empty_loop_and_labels :
  loop_annot_target_upstream 5 [] = KErr KErrCrash /\
  resolve_contract_label_upstream true LPre = KErr KErrCrash /\
  resolve_contract_label_upstream true LPost = KErr KErrCrash /\
  loop_annot_target_verified 5 [] = KOk 5 /\
  resolve_contract_label_verified true LPre = KOk LOld /\
  resolve_contract_label_verified true LPost = KOk LHere.
Proof.
  repeat split; reflexivity.
Qed.

Theorem fixed_logic_deps_empty_loop_and_labels_satisfies_spec :
  (forall loop_sid body, ksa_is_ok (loop_annot_target_verified loop_sid body) = true) /\
  (forall in_ensures lbl, ksa_is_ok (resolve_contract_label_verified in_ensures lbl) = true).
Proof.
  split.
  - intros loop_sid [| b rest]; reflexivity.
  - intros in_ensures []; reflexivity.
Qed.

(** ** 7. Dataflow2 Post-Fixpoint Soundness (dataflow2.ml) *)

Definition df_post_fixpoint {A : Type}
  (le : A -> A -> Prop) (transfer : cfg_edge -> A -> A)
  (edges : list cfg_edge) (entry : node_id) (init_val : A) (st : node_id -> A) : Prop :=
  le init_val (st entry) /\
  forall u v, In (u, v) edges -> le (transfer (u, v) (st u)) (st v).

Fixpoint df_eval_path {A : Type} (transfer : cfg_edge -> A -> A) (cur : A) (p : list node_id) : A :=
  match p with
  | [] => cur
  | [_] => cur
  | u :: ((v :: _) as rest) => df_eval_path transfer (transfer (u, v) cur) rest
  end.

Lemma df_post_fixpoint_path_aux :
  forall (A : Type) (le : A -> A -> Prop) (transfer : cfg_edge -> A -> A)
         (edges : list cfg_edge) (st : node_id -> A),
    (forall x, le x x) ->
    (forall x y z, le x y -> le y z -> le x z) ->
    (forall e x y, le x y -> le (transfer e x) (transfer e y)) ->
    (forall u v, In (u, v) edges -> le (transfer (u, v) (st u)) (st v)) ->
    forall u w p cur,
      cfg_path edges u w p ->
      le cur (st u) ->
      le (df_eval_path transfer cur p) (st w).
Proof.
  intros A le transfer edges st Hrefl Htrans Hmono Hpf u w p cur Hpath.
  revert cur. induction Hpath as [u | u v w p Huv Hrest IH]; intros cur Hle; simpl.
  - exact Hle.
  - inversion Hrest; subst; simpl.
    + eapply Htrans; [apply Hmono; exact Hle | apply Hpf; exact Huv].
    + apply IH. eapply Htrans; [apply Hmono; exact Hle | apply Hpf; exact Huv].
Qed.

Theorem dataflow2_post_fixpoint_sound :
  forall (A : Type) (le : A -> A -> Prop) (transfer : cfg_edge -> A -> A)
         (edges : list cfg_edge) (entry w : node_id) (p : list node_id)
         (init_val : A) (st : node_id -> A),
    (forall x, le x x) ->
    (forall x y z, le x y -> le y z -> le x z) ->
    (forall e x y, le x y -> le (transfer e x) (transfer e y)) ->
    df_post_fixpoint le transfer edges entry init_val st ->
    cfg_path edges entry w p ->
    le (df_eval_path transfer init_val p) (st w).
Proof.
  intros A le transfer edges entry w p init_val st Hrefl Htrans Hmono [Hinit Hpf] Hpath.
  eapply df_post_fixpoint_path_aux; eassumption.
Qed.

Fixpoint dataflow2_check_edges
  (transfer : cfg_edge -> Z -> Z) (edges : list cfg_edge) (st : node_id -> Z) : bool :=
  match edges with
  | [] => true
  | (u, v) :: rest =>
    Z.leb (transfer (u, v) (st u)) (st v) && dataflow2_check_edges transfer rest st
  end.

Definition dataflow2_check_post_fixpoint
  (transfer : cfg_edge -> Z -> Z) (edges : list cfg_edge)
  (entry : node_id) (init_val : Z) (st : node_id -> Z) : bool :=
  Z.leb init_val (st entry) && dataflow2_check_edges transfer edges st.

Theorem dataflow2_check_post_fixpoint_sound :
  forall transfer edges entry init_val st,
    dataflow2_check_post_fixpoint transfer edges entry init_val st = true ->
    df_post_fixpoint Z.le transfer edges entry init_val st.
Proof.
  intros transfer edges entry init_val st Hchk.
  unfold dataflow2_check_post_fixpoint in Hchk.
  apply andb_true_iff in Hchk. destruct Hchk as [Hinit Hedges].
  apply Z.leb_le in Hinit. split; [exact Hinit |].
  clear Hinit. induction edges as [| [a b] rest IH]; intros u v Hin; simpl in *.
  - contradiction.
  - apply andb_true_iff in Hedges. destruct Hedges as [Hab Hrest].
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. apply Z.leb_le in Hab. exact Hab.
    + exact (IH Hrest u v Hin).
Qed.

(** ** 8. Dominators Path-Containment Soundness (dominators.ml) *)

Definition dominates (edges : list cfg_edge) (entry d w : node_id) : Prop :=
  forall p, cfg_path edges entry w p -> In d p.

Definition dom_equation_sound
  (edges : list cfg_edge) (entry : node_id) (doms : node_id -> list node_id) : Prop :=
  (forall d, In d (doms entry) -> d = entry) /\
  (forall u v d, In (u, v) edges -> In d (doms v) -> d = v \/ In d (doms u)).

Lemma dom_path_aux : forall edges entry doms,
  dom_equation_sound edges entry doms ->
  forall u w p,
    cfg_path edges u w p ->
    forall d, In d (doms w) -> In d p \/ In d (doms u).
Proof.
  intros edges entry doms [_ Hedges] u w p Hpath.
  induction Hpath as [u | u v w p Huv Hrest IH]; intros d Hd; simpl.
  - right. exact Hd.
  - destruct (IH d Hd) as [Hinp | Hinv].
    + left. right. exact Hinp.
    + destruct (Hedges u v d Huv Hinv) as [-> | Hinu].
      * left. right. exact (cfg_path_start_in _ _ _ _ Hrest).
      * right. exact Hinu.
Qed.

Theorem dominators_path_containment_sound :
  forall edges entry doms,
    dom_equation_sound edges entry doms ->
    forall w d, In d (doms w) -> dominates edges entry d w.
Proof.
  intros edges entry doms Hdom w d Hd p Hpath.
  destruct (dom_path_aux edges entry doms Hdom entry w p Hpath d Hd) as [Hinp | Hine].
  - exact Hinp.
  - destruct Hdom as [Hentry _].
    rewrite (Hentry d Hine).
    exact (cfg_path_start_in _ _ _ _ Hpath).
Qed.

Theorem dominates_refl : forall edges entry w,
  dominates edges entry w w.
Proof.
  intros edges entry w p Hpath.
  exact (cfg_path_end_in _ _ _ _ Hpath).
Qed.

Lemma cfg_path_split_prefix : forall edges u w p x,
  cfg_path edges u w p ->
  In x p ->
  exists p1, cfg_path edges u x p1 /\ (forall y, In y p1 -> In y p).
Proof.
  intros edges u w p x Hpath.
  induction Hpath as [u | u v w p Huv Hrest IH]; intro Hinx; simpl in Hinx.
  - destruct Hinx as [<- | []]. exists [u]. split; [constructor | intros y Hy; exact Hy].
  - destruct Hinx as [<- | Hinx].
    + exists [u]. split; [constructor | intros y [<- | []]; left; reflexivity].
    + destruct (IH Hinx) as [p1 [Hp1 Hsub]].
      exists (u :: p1). split.
      * apply CFGPathStep with (v := v); assumption.
      * intros y [<- | Hy]; [left; reflexivity | right; exact (Hsub y Hy)].
Qed.

Theorem dominates_trans : forall edges entry a b c,
  dominates edges entry a b ->
  dominates edges entry b c ->
  dominates edges entry a c.
Proof.
  intros edges entry a b c Hab Hbc p Hpath.
  pose proof (Hbc p Hpath) as Hinb.
  destruct (cfg_path_split_prefix edges entry c p b Hpath Hinb) as [p1 [Hp1 Hsub]].
  apply Hsub. apply Hab. exact Hp1.
Qed.

Fixpoint dom_check_edges (edges : list cfg_edge) (doms : node_id -> list node_id) : bool :=
  match edges with
  | [] => true
  | (u, v) :: rest =>
    z_subset (doms v) (v :: doms u) && dom_check_edges rest doms
  end.

Theorem dom_check_edges_sound :
  forall edges entry doms,
    z_subset (doms entry) [entry] = true ->
    dom_check_edges edges doms = true ->
    dom_equation_sound edges entry doms.
Proof.
  intros edges entry doms Hent Hedges. split.
  - intros d Hd. rewrite z_subset_iff in Hent.
    destruct (Hent d Hd) as [<- | []]; reflexivity.
  - clear Hent. induction edges as [| [a b] rest IH]; intros u v d Hin Hd; simpl in *.
    + contradiction.
    + apply andb_true_iff in Hedges. destruct Hedges as [Hab Hrest].
      destruct Hin as [Heq | Hin].
      * inversion Heq; subst. rewrite z_subset_iff in Hab.
        destruct (Hab d Hd) as [<- | Hdu]; [left; reflexivity | right; exact Hdu].
      * exact (IH Hrest u v d Hin Hd).
Qed.

(** ** 9. Filecheck AST Well-Typedness Invariant (filecheck.ml) *)

Inductive fc_typ : Type :=
| FCVoid
| FCInt (k : c_int_kind)
| FCPtr (t : fc_typ).

Definition c_int_kind_eqb (k1 k2 : c_int_kind) : bool :=
  match k1, k2 with
  | CIKBool, CIKBool
  | CIKChar, CIKChar
  | CIKSChar, CIKSChar
  | CIKUChar, CIKUChar
  | CIKShort, CIKShort
  | CIKUShort, CIKUShort
  | CIKInt, CIKInt
  | CIKUInt, CIKUInt
  | CIKLong, CIKLong
  | CIKULong, CIKULong
  | CIKLongLong, CIKLongLong
  | CIKULongLong, CIKULongLong
  | CIKInt128, CIKInt128
  | CIKUInt128, CIKUInt128 => true
  | _, _ => false
  end.

Lemma c_int_kind_eqb_iff : forall k1 k2,
  c_int_kind_eqb k1 k2 = true <-> k1 = k2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; discriminate.
Qed.

Fixpoint fc_typ_eqb (t1 t2 : fc_typ) : bool :=
  match t1, t2 with
  | FCVoid, FCVoid => true
  | FCInt k1, FCInt k2 => c_int_kind_eqb k1 k2
  | FCPtr u1, FCPtr u2 => fc_typ_eqb u1 u2
  | _, _ => false
  end.

Lemma fc_typ_eqb_iff : forall t1 t2,
  fc_typ_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1 as [| k1 | u1 IH]; intros [| k2 | u2]; simpl;
    try (split; [discriminate | discriminate]).
  - split; reflexivity.
  - rewrite c_int_kind_eqb_iff. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite IH. split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Theorem filecheck_bool_distinct_uchar :
  fc_typ_eqb (FCInt CIKBool) (FCInt CIKUChar) = false.
Proof.
  reflexivity.
Qed.

Inductive fc_expr : Type :=
| FCEConst (k : c_int_kind) (v : Z)
| FCEVar (vid : Z)
| FCEAdd (e1 e2 : fc_expr)
| FCEDeref (e : fc_expr).

Inductive fc_stmt : Type :=
| FCSAssign (vid : Z) (e : fc_expr)
| FCSSeq (s1 s2 : fc_stmt)
| FCSReturn (e : option fc_expr).

Definition fc_env : Type := list (Z * fc_typ).

Fixpoint fc_env_lookup (env : fc_env) (vid : Z) : option fc_typ :=
  match env with
  | [] => None
  | (x, t) :: rest => if Z.eqb x vid then Some t else fc_env_lookup rest vid
  end.

Fixpoint filecheck_expr (env : fc_env) (e : fc_expr) : option fc_typ :=
  match e with
  | FCEConst k v => if c_int_in_range k v then Some (FCInt k) else None
  | FCEVar vid => fc_env_lookup env vid
  | FCEAdd e1 e2 =>
    match filecheck_expr env e1, filecheck_expr env e2 with
    | Some (FCInt k1), Some (FCInt k2) =>
      if c_int_kind_eqb k1 k2 then Some (FCInt (c_int_promote k1)) else None
    | _, _ => None
    end
  | FCEDeref e1 =>
    match filecheck_expr env e1 with
    | Some (FCPtr t) => Some t
    | _ => None
    end
  end.

Fixpoint filecheck_stmt (env : fc_env) (ret_ty : fc_typ) (s : fc_stmt) : bool :=
  match s with
  | FCSAssign vid e =>
    match fc_env_lookup env vid, filecheck_expr env e with
    | Some tv, Some te => fc_typ_eqb tv te
    | _, _ => false
    end
  | FCSSeq s1 s2 =>
    filecheck_stmt env ret_ty s1 && filecheck_stmt env ret_ty s2
  | FCSReturn None => fc_typ_eqb ret_ty FCVoid
  | FCSReturn (Some e) =>
    match filecheck_expr env e with
    | Some te => fc_typ_eqb ret_ty te
    | None => false
    end
  end.

Inductive fc_expr_has_type (env : fc_env) : fc_expr -> fc_typ -> Prop :=
| FCTConst : forall k v,
    c_int_min k <= v <= c_int_max k ->
    fc_expr_has_type env (FCEConst k v) (FCInt k)
| FCTVar : forall vid t,
    fc_env_lookup env vid = Some t ->
    fc_expr_has_type env (FCEVar vid) t
| FCTAdd : forall e1 e2 k,
    fc_expr_has_type env e1 (FCInt k) ->
    fc_expr_has_type env e2 (FCInt k) ->
    fc_expr_has_type env (FCEAdd e1 e2) (FCInt (c_int_promote k))
| FCTDeref : forall e t,
    fc_expr_has_type env e (FCPtr t) ->
    fc_expr_has_type env (FCEDeref e) t.

Inductive fc_stmt_well_typed (env : fc_env) (ret_ty : fc_typ) : fc_stmt -> Prop :=
| FCWAssign : forall vid e t,
    fc_env_lookup env vid = Some t ->
    fc_expr_has_type env e t ->
    fc_stmt_well_typed env ret_ty (FCSAssign vid e)
| FCWSeq : forall s1 s2,
    fc_stmt_well_typed env ret_ty s1 ->
    fc_stmt_well_typed env ret_ty s2 ->
    fc_stmt_well_typed env ret_ty (FCSSeq s1 s2)
| FCWReturnVoid :
    ret_ty = FCVoid ->
    fc_stmt_well_typed env ret_ty (FCSReturn None)
| FCWReturnVal : forall e,
    fc_expr_has_type env e ret_ty ->
    fc_stmt_well_typed env ret_ty (FCSReturn (Some e)).

Theorem filecheck_expr_sound : forall env e t,
  filecheck_expr env e = Some t -> fc_expr_has_type env e t.
Proof.
  intros env e. induction e as [k v | vid | e1 IH1 e2 IH2 | e1 IH1]; intros t H; simpl in H.
  - destruct (c_int_in_range k v) eqn:Hr; [| discriminate].
    inversion H; subst. apply FCTConst. apply c_int_in_range_iff. exact Hr.
  - apply FCTVar. exact H.
  - destruct (filecheck_expr env e1) as [[| k1 | u1] |] eqn:E1; try discriminate.
    destruct (filecheck_expr env e2) as [[| k2 | u2] |] eqn:E2; try discriminate.
    destruct (c_int_kind_eqb k1 k2) eqn:Hk; [| discriminate].
    apply c_int_kind_eqb_iff in Hk. subst k2. inversion H; subst.
    apply FCTAdd; [apply IH1; reflexivity | apply IH2; reflexivity].
  - destruct (filecheck_expr env e1) as [[| k1 | u1] |] eqn:E1; try discriminate.
    inversion H; subst. apply FCTDeref. apply IH1. reflexivity.
Qed.

Theorem filecheck_stmt_sound : forall env ret_ty s,
  filecheck_stmt env ret_ty s = true -> fc_stmt_well_typed env ret_ty s.
Proof.
  intros env ret_ty s. induction s as [vid e | s1 IH1 s2 IH2 | [e |]]; intro H; simpl in H.
  - destruct (fc_env_lookup env vid) as [tv |] eqn:Hv; [| discriminate].
    destruct (filecheck_expr env e) as [te |] eqn:He; [| discriminate].
    apply fc_typ_eqb_iff in H. subst te.
    apply FCWAssign with (t := tv); [exact Hv | apply filecheck_expr_sound; exact He].
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply FCWSeq; [apply IH1; exact H1 | apply IH2; exact H2].
  - destruct (filecheck_expr env e) as [te |] eqn:He; [| discriminate].
    apply fc_typ_eqb_iff in H. subst te.
    apply FCWReturnVal. apply filecheck_expr_sound. exact He.
  - apply fc_typ_eqb_iff in H. apply FCWReturnVoid. exact H.
Qed.
