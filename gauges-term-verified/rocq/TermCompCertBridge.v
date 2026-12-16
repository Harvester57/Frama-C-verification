(** * TermCompCertBridge: GaugesTerm_core against upstream CompCert 3.18

    Direct bridge from [GaugesTermVerified] ([TermTypes], [TermWTO], [TermApi])
    and [GaugesVerified] ([GaugesTypes], [GaugesCompCertBridge]) to upstream
    CompCert 3.18 ([Smallstep], [Events], [Values], [Integers], [Clight],
    [ClightBigstep]) with zero manual CompCert mirrors.

    Structure:
    - Section 1: Generic refutation of upstream [Smallstep.forever_silent],
      [Smallstep.forever_silent_N], [Smallstep.forever], and
      [Smallstep.forever_N] via any well-founded measure, instantiated on
      [Clight.step1], [Clight.step2], [Clight.semantics1], and
      [Clight.semantics2].
    - Section 2: Bridge from [GaugesCompCertBridge.env_match] / [bridge_gamma]
      and [GaugesTypes.gamma_gstate] to [TermTypes.extract_loop_bound],
      [TermTypes.classify_loop_verdict], and [TermWTO.emit_loop_variant].
    - Section 3: End-to-end Clight WTO + acyclic callgraph termination theorem
      ([clight_gauges_bounded_no_forever]) over the lexicographic triple
      [(call_rank, wto_step_rank bounds counters, intra_step_rank)].
    - Section 4: Concrete Clight [Sloop] and [ClightBigstep.exec_stmt]
      termination corollaries instantiated on [GaugesCompCertBridge.exa_inv]
      and a counted Clight [Sloop].

    Assumption budget:
    - Pure order / measure helper lemmas: closed under the global context.
    - Theorems naming CompCert [Smallstep], [Values], [Clight], or
      [ClightBigstep]: only the 4 standard [Stdlib.Reals] axioms and CompCert's
      [Events.external_functions_sem] / [Events.inline_assembly_sem]. *)

From Stdlib Require Import ZArith Lia Bool List Arith Wf_nat.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From GaugesVerified Require Import GaugesTypes GaugesBounds GaugesLattice
  GaugesTransfer GaugesCexp GaugesCompCertBridge.
From GaugesTermVerified Require Import TermTypes TermWTO TermApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Generic upstream [Smallstep] divergence refutation             *)
(** ========================================================================= *)

(** Reachable-state refutation of [Smallstep.forever_silent]: if an invariant
    [Inv] is preserved by silent transitions and every silent transition from
    an [Inv]-state strictly decreases a measure into a well-founded order [R],
    then no [Inv]-state can execute silently forever. *)
Theorem smallstep_inv_wf_no_forever_silent :
  forall (G S A : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (Inv : S -> Prop) (R : A -> A -> Prop) (meas : S -> A),
    well_founded R ->
    (forall s s', Inv s -> step ge s E0 s' -> Inv s' /\ R (meas s') (meas s)) ->
    forall s, Inv s -> ~ Smallstep.forever_silent step ge s.
Proof.
  intros G S A step ge Inv R meas Hwf Hdec s Hinv.
  remember (meas s) as a eqn:Ha.
  revert s Hinv Ha.
  induction (Hwf a) as [a _ IH].
  intros s Hinv Ha Hfor.
  inversion Hfor as [s1 s2 Hstep Hfor2 Heq]; subst.
  destruct (Hdec s s2 Hinv Hstep) as [Hinv2 Hlt].
  exact (IH (meas s2) Hlt s2 Hinv2 eq_refl Hfor2).
Qed.

(** Unguarded refutation of [Smallstep.forever_silent] via a well-founded
    measure. *)
Theorem smallstep_wf_no_forever_silent :
  forall (G S A : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (R : A -> A -> Prop) (meas : S -> A),
    well_founded R ->
    (forall s s', step ge s E0 s' -> R (meas s') (meas s)) ->
    forall s, ~ Smallstep.forever_silent step ge s.
Proof.
  intros G S A step ge R meas Hwf Hdec s.
  eapply (smallstep_inv_wf_no_forever_silent G S A step ge (fun _ => True) R meas Hwf).
  - intros s1 s2 _ Hstep. split; [exact I | exact (Hdec s1 s2 Hstep)].
  - exact I.
Qed.

(** Specialization to a [nat]-valued measure decreasing under [lt]. *)
Theorem smallstep_nat_no_forever_silent :
  forall (G S : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (meas : S -> nat),
    (forall s s', step ge s E0 s' -> (meas s' < meas s)%nat) ->
    forall s, ~ Smallstep.forever_silent step ge s.
Proof.
  intros G S step ge meas Hdec s.
  exact (smallstep_wf_no_forever_silent G S nat step ge lt meas lt_wf Hdec s).
Qed.

(** Refutation of [Smallstep.forever_silent_N] via [Smallstep.forever_silent_N_forever]. *)
Theorem smallstep_inv_wf_no_forever_silent_N :
  forall (G S A B : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (Inv : S -> Prop) (R : A -> A -> Prop) (meas : S -> A)
         (order : B -> B -> Prop),
    well_founded R ->
    well_founded order ->
    (forall s s', Inv s -> step ge s E0 s' -> Inv s' /\ R (meas s') (meas s)) ->
    forall b s, Inv s -> ~ Smallstep.forever_silent_N step order ge b s.
Proof.
  intros G S A B step ge Inv R meas order Hwf Hord Hdec b s Hinv Hfn.
  apply (smallstep_inv_wf_no_forever_silent G S A step ge Inv R meas Hwf Hdec s Hinv).
  exact (Smallstep.forever_silent_N_forever Hord Hfn).
Qed.

(** Refutation of general (possibly event-emitting) [Smallstep.forever] under
    an invariant and well-founded measure. *)
Theorem smallstep_inv_wf_no_forever :
  forall (G S A : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (Inv : S -> Prop) (R : A -> A -> Prop) (meas : S -> A),
    well_founded R ->
    (forall s t s', Inv s -> step ge s t s' -> Inv s' /\ R (meas s') (meas s)) ->
    forall s T, Inv s -> ~ Smallstep.forever step ge s T.
Proof.
  intros G S A step ge Inv R meas Hwf Hdec s T Hinv.
  remember (meas s) as a eqn:Ha.
  revert s T Hinv Ha.
  induction (Hwf a) as [a _ IH].
  intros s T Hinv Ha Hfor.
  inversion Hfor as [s1 t s2 T2 Hstep Hfor2 Heqs HeqT]; subst.
  destruct (Hdec s t s2 Hinv Hstep) as [Hinv2 Hlt].
  exact (IH (meas s2) Hlt s2 T2 Hinv2 eq_refl Hfor2).
Qed.

(** Refutation of [Smallstep.forever_N] via [Smallstep.forever_N_forever]. *)
Theorem smallstep_no_forever_N :
  forall (G S A B : Type) (step : G -> S -> trace -> S -> Prop) (ge : G)
         (Inv : S -> Prop) (R : A -> A -> Prop) (meas : S -> A)
         (order : B -> B -> Prop),
    well_founded R ->
    well_founded order ->
    (forall s t s', Inv s -> step ge s t s' -> Inv s' /\ R (meas s') (meas s)) ->
    forall b s T, Inv s -> ~ Smallstep.forever_N step order ge b s T.
Proof.
  intros G S A B step ge Inv R meas order Hwf Hord Hdec b s T Hinv Hfn.
  apply (smallstep_inv_wf_no_forever G S A step ge Inv R meas Hwf Hdec s T Hinv).
  exact (Smallstep.forever_N_forever Hord Hfn).
Qed.

(** Direct instantiation on CompCert [Clight.step2] (with reachable invariant). *)
Theorem clight_step2_wf_no_forever_silent :
  forall (A : Type) (ge : Clight.genv) (Inv : Clight.state -> Prop)
         (R : A -> A -> Prop) (meas : Clight.state -> A),
    well_founded R ->
    (forall st st',
       Inv st -> Clight.step2 ge st E0 st' -> Inv st' /\ R (meas st') (meas st)) ->
    forall st, Inv st -> ~ Smallstep.forever_silent Clight.step2 ge st.
Proof.
  intros A ge Inv R meas Hwf Hdec st Hinv.
  exact (smallstep_inv_wf_no_forever_silent
           Clight.genv Clight.state A Clight.step2 ge Inv R meas Hwf Hdec st Hinv).
Qed.

(** Direct instantiation on CompCert [Clight.semantics2]. *)
Theorem clight_semantics2_wf_no_forever_silent :
  forall (A : Type) (p : Clight.program) (Inv : Clight.state -> Prop)
         (R : A -> A -> Prop) (meas : Clight.state -> A),
    well_founded R ->
    (forall st st',
       Inv st ->
       Smallstep.step (Clight.semantics2 p)
         (Smallstep.globalenv (Clight.semantics2 p)) st E0 st' ->
       Inv st' /\ R (meas st') (meas st)) ->
    forall st, Inv st ->
      ~ Smallstep.forever_silent
          (Smallstep.step (Clight.semantics2 p))
          (Smallstep.globalenv (Clight.semantics2 p))
          st.
Proof.
  intros A p Inv R meas Hwf Hdec st Hinv.
  exact (clight_step2_wf_no_forever_silent
           A (Clight.globalenv p) Inv R meas Hwf Hdec st Hinv).
Qed.

(** Direct instantiation on CompCert [Clight.step1] and [Clight.semantics1]. *)
Theorem clight_step1_wf_no_forever_silent :
  forall (A : Type) (ge : Clight.genv) (Inv : Clight.state -> Prop)
         (R : A -> A -> Prop) (meas : Clight.state -> A),
    well_founded R ->
    (forall st st',
       Inv st -> Clight.step1 ge st E0 st' -> Inv st' /\ R (meas st') (meas st)) ->
    forall st, Inv st -> ~ Smallstep.forever_silent Clight.step1 ge st.
Proof.
  intros A ge Inv R meas Hwf Hdec st Hinv.
  exact (smallstep_inv_wf_no_forever_silent
           Clight.genv Clight.state A Clight.step1 ge Inv R meas Hwf Hdec st Hinv).
Qed.

Theorem clight_semantics1_wf_no_forever_silent :
  forall (A : Type) (p : Clight.program) (Inv : Clight.state -> Prop)
         (R : A -> A -> Prop) (meas : Clight.state -> A),
    well_founded R ->
    (forall st st',
       Inv st ->
       Smallstep.step (Clight.semantics1 p)
         (Smallstep.globalenv (Clight.semantics1 p)) st E0 st' ->
       Inv st' /\ R (meas st') (meas st)) ->
    forall st, Inv st ->
      ~ Smallstep.forever_silent
          (Smallstep.step (Clight.semantics1 p))
          (Smallstep.globalenv (Clight.semantics1 p))
          st.
Proof.
  intros A p Inv R meas Hwf Hdec st Hinv.
  exact (clight_step1_wf_no_forever_silent
           A (Clight.globalenv p) Inv R meas Hwf Hdec st Hinv).
Qed.

(** ========================================================================= *)
(** Section 2: [Gauges_core] + [GaugesCompCertBridge] loop counter bounds     *)
(** ========================================================================= *)

(** If [extract_loop_bound l (GSVal s) = Some m] and a concrete Clight
    [temp_env] [le] matches an environment [rho] satisfying [gamma_gstate s]
    with ghost counters [lams], then the counter [lam] for loop [l] satisfies
    [0 <= lam <= m]. *)
Theorem clight_gauges_extract_bound_sound :
  forall sgn l s le rho lams m lam,
    extract_loop_bound l (GSVal s) = Some m ->
    env_match sgn le rho ->
    gamma_gstate s (mk_gcs rho lams) ->
    find_loop_lam l (gs_loops s) lams = Some lam ->
    0 <= lam <= m.
Proof.
  intros sgn l s le rho lams m lam Hext _ Hgamma Hfl.
  exact (extract_loop_bound_lam_le l s (mk_gcs rho lams) m lam Hext Hgamma Hfl).
Qed.

(** Existential form over [GaugesCompCertBridge.bridge_gamma] and
    [TermApi.api_term_extract_loop_bound]: any Clight temporary environment
    matching [s] carries a ghost counter for [l] bounded by [0 <= lam <= m]. *)
Theorem clight_gauges_bridge_gamma_bound :
  forall sgn l s lams le m,
    api_term_extract_loop_bound l (GSVal s) = Some m ->
    bridge_gamma sgn s lams le ->
    exists lam, find_loop_lam l (gs_loops s) lams = Some lam /\ 0 <= lam <= m.
Proof.
  intros sgn l s lams le m Hext [rho [Hmatch Hgamma]].
  exact (api_term_extract_loop_bound_sound l (GSVal s) (mk_gcs rho lams) m Hext Hgamma).
Qed.

(** Single-loop specialization connecting [bridge_affine_readout] directly to
    [extract_loop_bound]: the Clight temporary [id] equals [c0 + k * lam]
    with [0 <= lam <= m]. *)
Theorem clight_gauges_affine_temp_bounded :
  forall sgn s lam le id vv c l nb coeffs c0 k m,
    bridge_gamma sgn s [lam] le ->
    le ! id = Some vv ->
    conc_of_val (sgn id) vv = Some c ->
    gs_loops s = [(l, MultipleIterations nb coeffs)] ->
    am_find (Z.pos id) (gs_mv s) = Some (gv_of_int c0) ->
    am_find (Z.pos id) coeffs = Some (gb_singleton k) ->
    extract_loop_bound l (GSVal s) = Some m ->
    0 <= lam <= m /\ c = (base_null, c0 + k * lam).
Proof.
  intros sgn s lam le id vv c l nb coeffs c0 k m Hbg Hle Hc Hloops Hmv Hcoeff Hext.
  destruct (bridge_affine_readout sgn s lam le id vv c l nb coeffs c0 k
              Hbg Hle Hc Hloops Hmv Hcoeff) as [_ [_ Heq]].
  destruct Hbg as [rho [Hmatch Hgamma]].
  assert (Hfl : find_loop_lam l (gs_loops s) [lam] = Some lam).
  { rewrite Hloops. simpl. rewrite Z.eqb_refl. reflexivity. }
  split.
  - exact (clight_gauges_extract_bound_sound sgn l s le rho [lam] m lam
             Hext Hmatch Hgamma Hfl).
  - exact Heq.
Qed.

(** Soundness of emitted ACSL loop variants for classified verdicts:
    if [classify_loop_verdict] returns [TV_Terminates m] and
    [emit_loop_variant l v = Some ve], then for any iteration count
    [0 <= k <= m], [0 <= eval_variant ve k] and
    [eval_variant ve (k + 1) < eval_variant ve k]. *)
Theorem clight_loop_variant_sound :
  forall is_rec head_r exits_unr ovf bound fb l v ve m k,
    v = classify_loop_verdict is_rec head_r exits_unr ovf bound fb ->
    v = TV_Terminates m ->
    emit_loop_variant l v = Some ve ->
    0 <= k <= m ->
    0 <= eval_variant ve k /\
    eval_variant ve (k + 1) < eval_variant ve k.
Proof.
  intros is_rec head_r exits_unr ovf bound fb l v ve m k _ Hv Hemit Hk.
  subst v.
  split.
  - exact (emit_loop_variant_nonneg l m ve k Hemit Hk).
  - exact (emit_loop_variant_decreases ve k).
Qed.

(** Combined Clight + Gauges + Variant theorem: whenever a Clight state
    satisfies [bridge_gamma sgn s lams le], [api_term_extract_loop_bound]
    yields [Some m], [api_term_classify_loop] returns [TV_Terminates m], and
    [api_term_emit_loop_variant] emits [ve], the concrete ghost counter [lam]
    for loop [l] satisfies [0 <= eval_variant ve lam], strict decrease on
    [lam + 1], and well-foundedness of the variant order. *)
Theorem clight_gauges_variant_bridge :
  forall sgn is_rec head_r exits_unr ovf fb l s lams le m v ve,
    api_term_extract_loop_bound l (GSVal s) = Some m ->
    v = api_term_classify_loop is_rec head_r exits_unr ovf (Some m) fb ->
    api_term_emit_loop_variant l v = Some ve ->
    bridge_gamma sgn s lams le ->
    exists lam,
      find_loop_lam l (gs_loops s) lams = Some lam /\
      0 <= lam <= m /\
      0 <= eval_variant ve lam /\
      eval_variant ve (lam + 1) < eval_variant ve lam /\
      well_founded
        (fun k' k => 0 <= eval_variant ve k' /\ eval_variant ve k' < eval_variant ve k).
Proof.
  intros sgn is_rec head_r exits_unr ovf fb l s lams le m v ve Hext Hv Hemit Hbg.
  destruct (api_term_emit_loop_variant_sound l v ve Hemit)
    as [m0 [Hv0 [_ [Hnonneg [Hdec Hwf]]]]].
  assert (Hm_eq : m0 = m).
  { rewrite Hv in Hv0.
    destruct (api_term_classify_loop_guards is_rec head_r exits_unr ovf (Some m) fb m0 Hv0)
      as [_ [_ [_ [Hopt _]]]].
    inversion Hopt. reflexivity. }
  subst m0.
  destruct (clight_gauges_bridge_gamma_bound sgn l s lams le m Hext Hbg)
    as [lam [Hfl Hlam]].
  exists lam.
  split; [exact Hfl |].
  split; [exact Hlam |].
  split; [exact (Hnonneg lam Hlam) |].
  split; [exact (Hdec lam) | exact Hwf].
Qed.

(** ========================================================================= *)
(** Section 3: End-to-end Clight WTO + acyclic callgraph termination          *)
(** ========================================================================= *)

(** Strict lexicographic order on [nat * nat * nat] representing
    [(call_rank, wto_step_rank, intra_step_rank)]. *)
Definition lex_nat_triple (t1 t2 : nat * nat * nat) : Prop :=
  match t1, t2 with
  | (a1, b1, c1), (a2, b2, c2) =>
      (a1 < a2)%nat \/
      (a1 = a2 /\ (b1 < b2)%nat) \/
      (a1 = a2 /\ b1 = b2 /\ (c1 < c2)%nat)
  end.

(** Constructive well-foundedness of [lex_nat_triple] (closed under global context). *)
Theorem wf_lex_nat_triple : well_founded lex_nat_triple.
Proof.
  intros [[a b] c]. revert b c.
  induction a as [a IHa] using lt_wf_ind.
  intros b c. revert c.
  induction b as [b IHb] using lt_wf_ind.
  intro c.
  induction c as [c IHc] using lt_wf_ind.
  constructor. intros [[a' b'] c'] Hlt.
  unfold lex_nat_triple in Hlt.
  destruct Hlt as [Ha | [[Heqa Hb] | [Heqa [Heqb Hc]]]].
  - exact (IHa a' Ha b' c').
  - subst a'. exact (IHb b' Hb c').
  - subst a' b'. exact (IHc c' Hc).
Qed.

(** Lexicographic termination measure on Clight states combining:
    1. Interprocedural callgraph topological rank ([fn_rank_nat ranks (fn_of st)]),
    2. Mixed-radix WTO loop-counter rank ([wto_step_rank (bounds_of f) (counters_of st)]),
    3. Finite intra-iteration CFG step rank ([intra_of st]). *)
Definition clight_term_measure
    (ranks : list (fn_id * Z))
    (bounds_of : fn_id -> list Z)
    (fn_of : Clight.state -> fn_id)
    (counters_of : Clight.state -> list Z)
    (intra_of : Clight.state -> nat)
    (st : Clight.state) : nat * nat * nat :=
  (fn_rank_nat ranks (fn_of st),
   wto_step_rank (bounds_of (fn_of st)) (counters_of st),
   intra_of st).

(** A silent Clight transition respects verified Gauges WTO bounds and the
    callgraph [g] when it is either:
    - an intra-iteration CFG step decreasing [intra_of] with unchanged function
      and WTO counters,
    - a WTO back-edge step satisfying [wto_counter_step] within the same function,
    - or a call step along an edge of [g] between valid WTO counter states. *)
Definition clight_gauges_step_ok
    (g : cg_graph)
    (bounds_of : fn_id -> list Z)
    (fn_of : Clight.state -> fn_id)
    (counters_of : Clight.state -> list Z)
    (intra_of : Clight.state -> nat)
    (st st' : Clight.state) : Prop :=
  (fn_of st' = fn_of st /\
   counters_of st' = counters_of st /\
   (intra_of st' < intra_of st)%nat) \/
  (fn_of st' = fn_of st /\
   wto_counter_step (bounds_of (fn_of st)) (counters_of st) (counters_of st')) \/
  (cg_has_edge g (fn_of st) (fn_of st') /\
   wto_counters_valid (bounds_of (fn_of st)) (counters_of st) /\
   wto_counters_valid (bounds_of (fn_of st')) (counters_of st')).

Lemma clight_term_measure_decreases :
  forall g ranks bounds_of fn_of counters_of intra_of st st',
    cg_verify_ranks g ranks = true ->
    clight_gauges_step_ok g bounds_of fn_of counters_of intra_of st st' ->
    lex_nat_triple
      (clight_term_measure ranks bounds_of fn_of counters_of intra_of st')
      (clight_term_measure ranks bounds_of fn_of counters_of intra_of st).
Proof.
  intros g ranks bounds_of fn_of counters_of intra_of st st' Hver Hstep.
  unfold clight_term_measure, lex_nat_triple.
  destruct Hstep as [[Hfn [Hcnt Hintra]] | [[Hfn Hwto] | [Hedge [_ _]]]].
  - right. right. rewrite Hfn, Hcnt. repeat split; exact Hintra.
  - right. left. rewrite Hfn. split; [reflexivity |].
    exact (wto_step_rank_decreases (bounds_of (fn_of st))
             (counters_of st) (counters_of st') Hwto).
  - left. unfold fn_rank_nat.
    destruct (cg_verify_ranks_sound g ranks (fn_of st) (fn_of st') Hver Hedge)
      as [rf [rf' [Hf [Hf' [H0 Hlt]]]]].
    rewrite Hf, Hf'. lia.
Qed.

(** End-to-end Clight WTO + acyclic callgraph termination theorem:
    for any Clight program [p] with [ge = Clight.globalenv p] and state [st],
    if [cg_is_acyclic g = true] and every reachable silent [Clight.step2]
    transition preserves [Inv] and respects verified [Gauges_core] WTO counter
    bounds, acyclic callgraph edges, and finite intra-iteration steps, then
    NO infinite silent [Clight.step2] execution trace exists from [st]. *)
Theorem clight_gauges_bounded_no_forever :
  forall (p : Clight.program) (g : cg_graph)
         (bounds_of : fn_id -> list Z)
         (fn_of : Clight.state -> fn_id)
         (counters_of : Clight.state -> list Z)
         (intra_of : Clight.state -> nat)
         (Inv : Clight.state -> Prop)
         (st : Clight.state),
    cg_is_acyclic g = true ->
    Inv st ->
    (forall s s',
       Inv s ->
       Clight.step2 (Clight.globalenv p) s E0 s' ->
       Inv s' /\
       wto_counters_valid (bounds_of (fn_of s)) (counters_of s) /\
       clight_gauges_step_ok g bounds_of fn_of counters_of intra_of s s') ->
    ~ Smallstep.forever_silent Clight.step2 (Clight.globalenv p) st.
Proof.
  intros p g bounds_of fn_of counters_of intra_of Inv st Hacyc Hinv Hstep.
  unfold cg_is_acyclic in Hacyc.
  destruct (cg_compute_ranks g) as [ranks |] eqn:Hr; [| discriminate].
  eapply (clight_step2_wf_no_forever_silent
            (nat * nat * nat) (Clight.globalenv p) Inv lex_nat_triple
            (clight_term_measure ranks bounds_of fn_of counters_of intra_of)
            wf_lex_nat_triple).
  - intros s s' Hs Htr.
    destruct (Hstep s s' Hs Htr) as [Hs' [_ Hok]].
    split; [exact Hs' |].
    exact (clight_term_measure_decreases g ranks bounds_of fn_of counters_of
             intra_of s s' Hacyc Hok).
  - exact Hinv.
Qed.

(** Corollary stated directly on [Clight.semantics2 p]. *)
Theorem clight_semantics2_gauges_bounded_no_forever :
  forall (p : Clight.program) (g : cg_graph)
         (bounds_of : fn_id -> list Z)
         (fn_of : Clight.state -> fn_id)
         (counters_of : Clight.state -> list Z)
         (intra_of : Clight.state -> nat)
         (Inv : Clight.state -> Prop)
         (st : Clight.state),
    api_term_cg_is_acyclic g = true ->
    Inv st ->
    (forall s s',
       Inv s ->
       Smallstep.step (Clight.semantics2 p)
         (Smallstep.globalenv (Clight.semantics2 p)) s E0 s' ->
       Inv s' /\
       wto_counters_valid (bounds_of (fn_of s)) (counters_of s) /\
       clight_gauges_step_ok g bounds_of fn_of counters_of intra_of s s') ->
    ~ Smallstep.forever_silent
        (Smallstep.step (Clight.semantics2 p))
        (Smallstep.globalenv (Clight.semantics2 p))
        st.
Proof.
  intros p g bounds_of fn_of counters_of intra_of Inv st Hacyc Hinv Hstep.
  exact (clight_gauges_bounded_no_forever
           p g bounds_of fn_of counters_of intra_of Inv st Hacyc Hinv Hstep).
Qed.

(** Partial-callgraph variant: even if [g] contains cycles elsewhere, any
    Clight execution starting in a function ranked by [cg_leaf_peel g] stays
    within the ranked non-recursive subgraph and cannot diverge silently. *)
Theorem clight_gauges_ranked_no_forever :
  forall (p : Clight.program) (g : cg_graph)
         (bounds_of : fn_id -> list Z)
         (fn_of : Clight.state -> fn_id)
         (counters_of : Clight.state -> list Z)
         (intra_of : Clight.state -> nat)
         (Inv : Clight.state -> Prop)
         (st : Clight.state) (r0 : Z),
    rank_lookup (cg_leaf_peel g) (fn_of st) = Some r0 ->
    Inv st ->
    (forall s s',
       Inv s ->
       Clight.step2 (Clight.globalenv p) s E0 s' ->
       Inv s' /\
       clight_gauges_step_ok g bounds_of fn_of counters_of intra_of s s') ->
    ~ Smallstep.forever_silent Clight.step2 (Clight.globalenv p) st.
Proof.
  intros p g bounds_of fn_of counters_of intra_of Inv st r0 Hr0 Hinv Hstep.
  set (InvR := fun s =>
    Inv s /\ exists r, rank_lookup (cg_leaf_peel g) (fn_of s) = Some r).
  eapply (clight_step2_wf_no_forever_silent
            (nat * nat * nat) (Clight.globalenv p) InvR lex_nat_triple
            (clight_term_measure (cg_leaf_peel g) bounds_of fn_of counters_of intra_of)
            wf_lex_nat_triple).
  - intros s s' [Hs [rs Hrs]] Htr.
    destruct (Hstep s s' Hs Htr) as [Hs' Hok].
    unfold clight_term_measure, lex_nat_triple.
    destruct Hok as [[Hfn [Hcnt Hintra]] | [[Hfn Hwto] | [Hedge [_ _]]]].
    + split.
      * split; [exact Hs' | exists rs; rewrite Hfn; exact Hrs].
      * right. right. rewrite Hfn, Hcnt. repeat split; exact Hintra.
    + split.
      * split; [exact Hs' | exists rs; rewrite Hfn; exact Hrs].
      * right. left. rewrite Hfn. split; [reflexivity |].
        exact (wto_step_rank_decreases (bounds_of (fn_of s))
                 (counters_of s) (counters_of s') Hwto).
    + destruct (cg_leaf_peel_rank_strict g (fn_of s) rs (fn_of s') Hrs Hedge)
        as [rs' [Hrs' [H0 Hlt]]].
      split.
      * split; [exact Hs' | exists rs'; exact Hrs'].
      * left. unfold fn_rank_nat. rewrite Hrs, Hrs'. lia.
  - split; [exact Hinv | exists r0; exact Hr0].
Qed.

(** ========================================================================= *)
(** Section 4: Concrete Clight [Sloop] and [ClightBigstep] termination        *)
(** ========================================================================= *)

(** Concrete computation on the verified [GaugesCompCertBridge] examples:
    - Example (a) (32-bit loop, [0 <= n <= 100]): extracts [Some 100],
      classifies as [TV_Terminates 100], and emits variant [100 - lam_7].
    - Example (b) (64-bit loop, [0 <= n <= 5000000000] > [2^32]): extracts
      [Some 5000000000] without 32-bit truncation. *)
Theorem clight_exa_exb_term_verdicts :
  api_term_extract_loop_bound exa_loop (GSVal exa_inv) = Some 100 /\
  api_term_classify_loop false true false false
    (api_term_extract_loop_bound exa_loop (GSVal exa_inv)) UR_NonAffine =
    TV_Terminates 100 /\
  api_term_emit_loop_variant exa_loop (TV_Terminates 100) =
    Some (VE_SubBoundCounter 100 exa_loop) /\
  api_term_extract_loop_bound exb_loop (GSVal exb_inv) = Some 5000000000 /\
  api_term_classify_loop false true false false
    (api_term_extract_loop_bound exb_loop (GSVal exb_inv)) UR_NonAffine =
    TV_Terminates 5000000000.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** End-to-end [ClightBigstep.exec_stmt] corollary for [exa_prog]:
    any terminating execution from [0 <= Int.signed nv <= 100] has an
    iteration count [lam] for which the emitted variant
    [VE_SubBoundCounter 100 exa_loop] is non-negative and strictly decreasing. *)
Theorem clight_exa_bigstep_variant_sound :
  forall fe ge e le m t le' m' nv xv,
    le ! ex_n = Some (Vint nv) ->
    0 <= Int.signed nv <= 100 ->
    exec_stmt fe ge e le m exa_prog t le' m' Out_normal ->
    le' ! ex_x = Some (Vint xv) ->
    exists ve lam,
      api_term_emit_loop_variant exa_loop (TV_Terminates 100) = Some ve /\
      0 <= lam <= 100 /\
      Int.signed xv = 7 + 3 * lam /\
      0 <= eval_variant ve lam /\
      eval_variant ve (lam + 1) < eval_variant ve lam.
Proof.
  intros fe ge e le m t le' m' nv xv Hn Hrange Hex Hx.
  destruct (bridge_example_a_sound fe ge e le m t le' m' nv Hn Hrange Hex)
    as [_ Hpost].
  destruct (Hpost xv Hx) as [[lam [Hlam Hxv]] _].
  exists (VE_SubBoundCounter 100 exa_loop), lam.
  split; [vm_compute; reflexivity |].
  split; [exact Hlam |].
  split; [exact Hxv |].
  split; unfold eval_variant; lia.
Qed.

(** Constructive [ClightBigstep.exec_stmt] termination of a concrete counted
    Clight [Sloop]: [loop { if (i < n) {} else break; i = i + 1; }] with
    [0 <= Int.signed iv <= Int.signed nv <= 100] terminates in [E0] steps
    with final counter [Int.signed nv], proved by induction on the emitted
    variant [eval_variant (VE_SubBoundCounter (Int.signed nv) exa_loop)]. *)
Definition concrete_counted_sloop : statement :=
  Sloop
    (Ssequence
       (Sifthenelse
          (Ebinop Olt (Etempvar ex_i exa_t) (Etempvar ex_n exa_t)
             (Tint I32 Signed noattr))
          Sskip Sbreak)
       (Sset ex_i exa_inci))
    Sskip.

Lemma sem_cmp_olt_i32 : forall ge m iv nv,
  sem_binary_operation ge Olt (Vint iv) exa_t (Vint nv) exa_t m =
  Some (Val.of_bool (if zlt (Int.signed iv) (Int.signed nv) then true else false)).
Proof.
  intros ge m iv nv.
  unfold sem_binary_operation, sem_cmp, Cop.classify_cmp,
         sem_binarith, Cop.classify_binarith, binarith_type,
         sem_cast, classify_cast, cast_int_int, exa_t.
  cbn [Int.cmp]. unfold Int.lt. reflexivity.
Qed.

Lemma concrete_sloop_terminates_aux :
  forall (k : nat) fe ge e m nv le iv,
    le ! ex_n = Some (Vint nv) ->
    le ! ex_i = Some (Vint iv) ->
    0 <= Int.signed iv <= Int.signed nv ->
    Int.signed nv <= 100 ->
    Z.to_nat (eval_variant (VE_SubBoundCounter (Int.signed nv) exa_loop) (Int.signed iv)) = k ->
    exists le',
      exec_stmt fe ge e le m concrete_counted_sloop E0 le' m Out_normal /\
      le' ! ex_i = Some (Vint nv).
Proof.
  induction k as [| k' IH]; intros fe ge e m nv le iv Hn Hi Hrange Hn100 Hk;
    simpl in Hk.
  - assert (Heq : Int.signed iv = Int.signed nv) by lia.
    exists le. split; [| rewrite <- (Int.repr_signed nv), <- Heq, Int.repr_signed; exact Hi].
    eapply exec_Sloop_stop1 with (out' := Out_break); [| apply Out_break_or_return_B].
    eapply exec_Sseq_2.
    + eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
      * eapply eval_Ebinop.
        -- apply eval_Etempvar. exact Hi.
        -- apply eval_Etempvar. exact Hn.
        -- cbn [typeof]. rewrite sem_cmp_olt_i32.
           destruct (zlt (Int.signed iv) (Int.signed nv)); [lia | reflexivity].
      * reflexivity.
      * apply exec_Sbreak.
    + discriminate.
  - assert (Hlt : Int.signed iv < Int.signed nv) by lia.
    set (iv1 := Int.add iv (Int.repr 1)).
    set (le1 := PTree.set ex_i (Vint iv1) le).
    assert (Hiv1_signed : Int.signed iv1 = Int.signed iv + 1).
    { unfold iv1. rewrite Int.add_signed.
      change (Int.signed (Int.repr 1)) with 1.
      apply Int.signed_repr.
      pose proof (Int.signed_range iv).
      change Int.min_signed with (-2147483648).
      change Int.max_signed with 2147483647.
      lia. }
    assert (Hn1 : le1 ! ex_n = Some (Vint nv)).
    { unfold le1. rewrite PTree.gso; [exact Hn | unfold ex_n, ex_i; discriminate]. }
    assert (Hi1 : le1 ! ex_i = Some (Vint iv1)).
    { unfold le1. rewrite PTree.gss. reflexivity. }
    assert (Hrange1 : 0 <= Int.signed iv1 <= Int.signed nv) by lia.
    assert (Hk' :
      Z.to_nat (eval_variant (VE_SubBoundCounter (Int.signed nv) exa_loop) (Int.signed iv1)) = k').
    { simpl. lia. }
    destruct (IH fe ge e m nv le1 iv1 Hn1 Hi1 Hrange1 Hn100 Hk') as [le' [Hexec' Hi']].
    exists le'. split; [| exact Hi'].
    change E0 with (E0 ** E0 ** E0).
    eapply exec_Sloop_loop with (t1 := E0) (le1 := le1) (m1 := m) (out := Out_normal)
                                (t2 := E0) (le2 := le1) (m2 := m) (t3 := E0).
    + change E0 with (E0 ** E0).
      eapply exec_Sseq_1 with (le1 := le) (m1 := m).
      * eapply exec_Sifthenelse with (v1 := Vint Int.one) (b := true).
        -- eapply eval_Ebinop.
           ++ apply eval_Etempvar. exact Hi.
           ++ apply eval_Etempvar. exact Hn.
           ++ cbn [typeof]. rewrite sem_cmp_olt_i32.
              destruct (zlt (Int.signed iv) (Int.signed nv)); [reflexivity | lia].
        -- reflexivity.
        -- apply exec_Sskip.
      * eapply exec_Sset.
        eapply eval_Ebinop.
        -- apply eval_Etempvar. exact Hi.
        -- apply eval_Econst_int.
        -- reflexivity.
    + apply Out_normal_or_continue_N.
    + apply exec_Sskip.
    + exact Hexec'.
Qed.

Theorem clight_concrete_sloop_terminates :
  forall fe ge e m nv le,
    le ! ex_n = Some (Vint nv) ->
    le ! ex_i = Some (Vint (Int.repr 0)) ->
    0 <= Int.signed nv <= 100 ->
    exists le',
      exec_stmt fe ge e le m concrete_counted_sloop E0 le' m Out_normal /\
      le' ! ex_i = Some (Vint nv).
Proof.
  intros fe ge e m nv le Hn Hi Hrange.
  eapply concrete_sloop_terminates_aux
    with (k := Z.to_nat (eval_variant (VE_SubBoundCounter (Int.signed nv) exa_loop)
                           (Int.signed (Int.repr 0))));
    try eassumption; try reflexivity;
    try (change (Int.signed (Int.repr 0)) with 0; lia).
Qed.
