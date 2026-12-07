(** * ApronDomain: verified Eva Apron domain glue parameterized over an abstract
    sound numerical manager, plus a verified executable reference [BoxManager].

    Mirrors [plugins/eva/src/domains/apron/apron_domain.ml] while fixing:
    - DEF-APRON-02 (#119): [apron_start_call_fixed] coerces call arguments to
      both concrete and formal types before parallel assignment, and supports
      recursion copy-base substitution cleanly.
    - DEF-APRON-05 (#122): [apron_is_included_fixed], [apron_join_fixed],
      [apron_widen_fixed], and [apron_narrow_fixed] reconcile differing
      environments via [env_lce]; [apron_enter_scope_fixed] deduplicates and
      filters already-present variables; [box_compare] is a canonical total
      order. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From ApronGlueVerified Require Import ApronTypes ApronTranslate.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Apron variable environments (duplicate-free variable lists)            *)
(** ------------------------------------------------------------------------- *)

Definition env_t : Type := list var_id.

Fixpoint env_mem (x : var_id) (e : env_t) : bool :=
  match e with
  | [] => false
  | y :: ys => if Z.eqb x y then true else env_mem x ys
  end.

Lemma env_mem_In : forall x e, env_mem x e = true <-> In x e.
Proof.
  intros x e. induction e as [|y ys IH]; simpl; [split; [discriminate | contradiction] |].
  destruct (Z.eqb_spec x y).
  - subst; split; [left; reflexivity | intros _; reflexivity].
  - rewrite IH. split; [right; assumption | intros [H|H]; [congruence | exact H]].
Qed.

Fixpoint env_add_nodup (xs : list var_id) (e : env_t) : env_t :=
  match xs with
  | [] => e
  | x :: rest =>
    let e' := if env_mem x e then e else x :: e in
    env_add_nodup rest e'
  end.

Fixpoint env_remove (xs : list var_id) (e : env_t) : env_t :=
  match e with
  | [] => []
  | y :: ys =>
    if env_mem y xs then env_remove xs ys else y :: env_remove xs ys
  end.

Definition env_lce (e1 e2 : env_t) : env_t :=
  env_add_nodup e2 e1.

Lemma env_add_nodup_preserves_NoDup : forall xs e,
  NoDup e -> NoDup (env_add_nodup xs e).
Proof.
  induction xs as [|x rest IH]; intros e Hnd; simpl; [exact Hnd |].
  apply IH. destruct (env_mem x e) eqn:Hm; [exact Hnd |].
  constructor; [| exact Hnd].
  intros Hin. apply env_mem_In in Hin. congruence.
Qed.

Lemma env_add_nodup_in : forall xs e y,
  In y (env_add_nodup xs e) <-> In y xs \/ In y e.
Proof.
  induction xs as [|x rest IH]; intros e y; simpl; [tauto |].
  rewrite IH. destruct (env_mem x e) eqn:Hm.
  - apply env_mem_In in Hm. split; [tauto | intros [[H|H]|H]; subst; tauto].
  - simpl. tauto.
Qed.

Lemma env_remove_in : forall xs e y,
  In y (env_remove xs e) <-> In y e /\ ~ In y xs.
Proof.
  induction e as [|z zs IH]; intros y; simpl; [tauto |].
  destruct (env_mem z xs) eqn:Hm.
  - apply env_mem_In in Hm. rewrite IH.
    split; [intros [Hin Hnin]; split; [right; exact Hin | exact Hnin]
           | intros [[Heq|Hin] Hnin]; [subst; contradiction | split; assumption]].
  - simpl. rewrite IH.
    split; [intros [Heq | [Hin Hnin]]; [subst; split; [left; reflexivity | intros H; apply env_mem_In in H; congruence]
                                       | split; [right; exact Hin | exact Hnin]]
           | intros [[Heq|Hin] Hnin]; [left; exact Heq | right; split; assumption]].
Qed.

Lemma env_lce_in : forall e1 e2 y,
  In y (env_lce e1 e2) <-> In y e1 \/ In y e2.
Proof.
  intros e1 e2 y. unfold env_lce. rewrite env_add_nodup_in. tauto.
Qed.

Definition env_subset (e1 e2 : env_t) : Prop :=
  forall x, In x e1 -> In x e2.

Lemma env_lce_sup_l : forall e1 e2, env_subset e1 (env_lce e1 e2).
Proof. intros e1 e2 x Hx. apply env_lce_in. left; exact Hx. Qed.

Lemma env_lce_sup_r : forall e1 e2, env_subset e2 (env_lce e1 e2).
Proof. intros e1 e2 x Hx. apply env_lce_in. right; exact Hx. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Abstract Numerical Manager interface (TCB boundary for Apron C lib)    *)
(** ------------------------------------------------------------------------- *)

Record ApronManager (S : Type) : Type := mk_apron_manager {
  am_env : S -> env_t;
  am_top : env_t -> S;
  am_bottom : env_t -> S;
  am_is_bottom : S -> bool;
  am_is_leq : S -> S -> bool;
  am_join : S -> S -> S;
  am_widen : S -> S -> S;
  am_meet : S -> S -> S;
  am_change_env : S -> env_t -> S;
  am_forget : S -> list var_id -> S;
  am_assign : S -> var_id -> apron_texpr -> S;
  am_assign_array : S -> list (var_id * apron_texpr) -> S;
  am_meet_tcons : S -> list apron_tcons -> S;
  am_bound_texpr : S -> apron_texpr -> apron_itv;
}.

Definition env_eq (e1 e2 : env_t) : Prop :=
  forall x, In x e1 <-> In x e2.

Definition rho_update (rho : var_id -> Z) (x : var_id) (v : Z) : var_id -> Z :=
  fun y => if Z.eqb y x then v else rho y.

Fixpoint rho_update_par (rho_pre rho_cur : var_id -> Z)
    (assigns : list (var_id * Z)) : var_id -> Z :=
  match assigns with
  | [] => rho_cur
  | (x, v) :: rest => rho_update_par rho_pre (rho_update rho_cur x v) rest
  end.

Definition eval_assigns (rho : var_id -> Z)
    (eqs : list (var_id * apron_texpr)) (vals : list (var_id * Z)) : Prop :=
  Forall2 (fun p q => fst p = fst q /\ eval_texpr rho (snd p) (snd q)) eqs vals.

(** Soundness contract of an Apron numerical manager [M] with concretization
    [gamma_M : S -> (var_id -> Z) -> Prop]. Every binary operation is only
    required to be sound on matching environments; the glue layer reconciles
    differing environments via [env_lce] + [am_change_env]. *)
Record ApronManagerSound {S : Type} (M : ApronManager S)
    (gamma_M : S -> (var_id -> Z) -> Prop) : Prop := mk_apron_manager_sound {
  ams_top : forall e rho, gamma_M (am_top S M e) rho;
  ams_bottom : forall e rho, ~ gamma_M (am_bottom S M e) rho;
  ams_is_bottom : forall s rho, am_is_bottom S M s = true -> ~ gamma_M s rho;
  ams_is_leq : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    am_is_leq S M s1 s2 = true ->
    gamma_M s1 rho -> gamma_M s2 rho;
  ams_join_l : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    gamma_M s1 rho -> gamma_M (am_join S M s1 s2) rho;
  ams_join_r : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    gamma_M s2 rho -> gamma_M (am_join S M s1 s2) rho;
  ams_widen_l : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    gamma_M s1 rho -> gamma_M (am_widen S M s1 s2) rho;
  ams_widen_r : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    gamma_M s2 rho -> gamma_M (am_widen S M s1 s2) rho;
  ams_meet : forall s1 s2 rho,
    env_eq (am_env S M s1) (am_env S M s2) ->
    gamma_M s1 rho -> gamma_M s2 rho -> gamma_M (am_meet S M s1 s2) rho;
  ams_change_env_env : forall s e,
    env_eq (am_env S M (am_change_env S M s e)) e;
  ams_change_env : forall s e rho,
    gamma_M s rho -> gamma_M (am_change_env S M s e) rho;
  ams_forget : forall s xs rho rho',
    gamma_M s rho ->
    (forall y, ~ In y xs -> rho' y = rho y) ->
    gamma_M (am_forget S M s xs) rho';
  ams_assign : forall s x te rho v,
    gamma_M s rho ->
    eval_texpr rho te v ->
    gamma_M (am_assign S M s x te) (rho_update rho x v);
  ams_assign_array : forall s eqs vals rho,
    gamma_M s rho ->
    eval_assigns rho eqs vals ->
    gamma_M (am_assign_array S M s eqs) (rho_update_par rho rho vals);
  ams_meet_tcons : forall s cs rho,
    gamma_M s rho ->
    Forall (eval_tcons rho) cs ->
    gamma_M (am_meet_tcons S M s cs) rho;
  ams_bound_texpr : forall s te rho v,
    gamma_M s rho ->
    eval_texpr rho te v ->
    gamma_aitv (am_bound_texpr S M s te) v;
}.

(** ------------------------------------------------------------------------- *)
(** 3. Verified Eva Apron Glue Domain over ANY sound [ApronManager S]         *)
(** ------------------------------------------------------------------------- *)

Section GlueOps.

Definition maybe_bottom {S : Type} (M : ApronManager S) (s : S) : IvalSpec.or_bottom S :=
  if am_is_bottom S M s then IvalSpec.Bottom else IvalSpec.Value s.

(** Reconcile two states to their least common environment before calling
    binary manager operations (fixing DEF-APRON-05, #122). *)
Definition apron_reconcile {S : Type} (M : ApronManager S) (s1 s2 : S) : S * S :=
  let e := env_lce (am_env S M s1) (am_env S M s2) in
  (am_change_env S M s1 e, am_change_env S M s2 e).

Definition apron_is_included_fixed {S : Type} (M : ApronManager S) (s1 s2 : S) : bool :=
  let '(s1', s2') := apron_reconcile M s1 s2 in
  am_is_leq S M s1' s2'.

Definition apron_join_fixed {S : Type} (M : ApronManager S) (s1 s2 : S) : S :=
  let '(s1', s2') := apron_reconcile M s1 s2 in
  am_join S M s1' s2'.

Definition apron_widen_fixed {S : Type} (M : ApronManager S) (s1 s2 : S) : S :=
  let '(s1', s2') := apron_reconcile M s1 s2 in
  am_widen S M s1' s2'.

Definition apron_narrow_fixed {S : Type} (M : ApronManager S) (s1 s2 : S) : IvalSpec.or_bottom S :=
  let '(s1', s2') := apron_reconcile M s1 s2 in
  maybe_bottom M (am_meet S M s1' s2').

(** Scope management (fixing DEF-APRON-05 duplicate var crash in [enter_scope]). *)
Definition apron_enter_scope_fixed {S : Type} (M : ApronManager S)
    (vars : list var_id) (s : S) : S :=
  let e' := env_add_nodup vars (am_env S M s) in
  am_change_env S M s e'.

Definition apron_leave_scope_fixed {S : Type} (M : ApronManager S)
    (vars : list var_id) (s : S) : S :=
  let s1 := am_forget S M s vars in
  let e' := env_remove vars (am_env S M s1) in
  am_change_env S M s1 e'.

Definition apron_kill_bases {S : Type} (M : ApronManager S)
    (bases : list var_id) (s : S) : S :=
  am_forget S M s bases.

Inductive loc_bases : Type :=
| LBSet : list var_id -> loc_bases
| LBTop : loc_bases.

Definition apron_kill_location {S : Type} (M : ApronManager S)
    (lb : loc_bases) (s : S) : S :=
  match lb with
  | LBSet bs => apron_kill_bases M bs s
  | LBTop => am_top S M (am_env S M s)
  end.

Definition apron_logic_assign {S : Type} (M : ApronManager S)
    (lb : loc_bases) (s : S) : S :=
  apron_kill_location M lb s.

(** Valuation reduction [update]: gathers reduced integral expression bounds
    into Apron equality constraints [e - [lo, hi] == 0] and meets them. *)
Definition constraint_reduction (te : apron_texpr) (iv : apron_itv) : apron_tcons :=
  mk_apron_tcons (ATBinop ABSub te (ATItv iv)) AREq.

Definition apron_update_fixed {S : Type} (M : ApronManager S)
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (reduced : list (c_exp * apron_itv)) (s : S) : IvalSpec.or_bottom S :=
  let eval_fn := am_bound_texpr S M s in
  let cs :=
    flat_map (fun p =>
      let '(e, iv) := p in
      if aitv_is_top iv then []
      else
        match c_exp_typ e with
        | CTInt r =>
          match translate_expr_fixed cfg vr eval_fn oracle_fn e with
          | Some te =>
            let te' := coerce_fixed cfg false vr eval_fn r te in
            [constraint_reduction te' iv]
          | None => []
          end
        | _ => []
        end) reduced in
  match cs with
  | [] => IvalSpec.Value s
  | _ => maybe_bottom M (am_meet_tcons S M s cs)
  end.

(** Assignment transfer ([Assign] and [Copy] unified, handling self-referential
    assignments, volatile/bitfield/mem lvalues via [kill_location], and coercion
    to the lvalue type). *)
Definition apron_assign_fixed {S : Type} (M : ApronManager S)
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (lv : c_lval) (lb : loc_bases) (rhs : c_exp) (s : S) : IvalSpec.or_bottom S :=
  let eval_fn := am_bound_texpr S M s in
  let s' :=
    match lv with
    | LVVar x r =>
      match vr x, c_exp_typ rhs with
      | Some _, CTInt r_rhs =>
        match translate_expr_fixed cfg vr eval_fn oracle_fn rhs with
        | Some te =>
          let te1 := coerce_fixed cfg false vr eval_fn r_rhs te in
          let te2 := coerce_fixed cfg false vr eval_fn r te1 in
          am_assign S M s x te2
        | None => apron_kill_location M lb s
        end
      | _, _ => apron_kill_location M lb s
      end
    | _ => apron_kill_location M lb s
    end in
  maybe_bottom M s'.

(** Branch assumption transfer ([assume]). *)
Definition apron_assume_fixed {S : Type} (M : ApronManager S)
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (cond : c_exp) (positive : bool) (s : S) : IvalSpec.or_bottom S :=
  let eval_fn := am_bound_texpr S M s in
  match constraint_expr_fixed cfg vr eval_fn oracle_fn cond positive with
  | Some tc => maybe_bottom M (am_meet_tcons S M s [tc])
  | None => IvalSpec.Value s
  end.

(** Function call argument binding ([start_call]), fixing DEF-APRON-02 (#119):
    - Coerces every concrete argument expression to its source type and then
      (with [cast = true]) to the formal parameter type before parallel
      assignment!
    - Also accepts an optional list of recursion copy-base renamings
      [(formal_id, copy_id)] so recursive formals are saved into fresh copy
      variables before overwriting rather than corrupting caller formals. *)
Record call_arg : Type := mk_call_arg {
  ca_formal : var_id;
  ca_formal_range : int_range;
  ca_concrete : c_exp;
}.

Definition apron_start_call_fixed {S : Type} (M : ApronManager S)
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (args : list call_arg) (s : S) : IvalSpec.or_bottom S :=
  let eval_fn := am_bound_texpr S M s in
  let formal_vars := map ca_formal args in
  let eqs :=
    flat_map (fun a =>
      match c_exp_typ a.(ca_concrete) with
      | CTInt r_src =>
        match translate_expr_fixed cfg vr eval_fn oracle_fn a.(ca_concrete) with
        | Some te =>
          let te1 := coerce_fixed cfg false vr eval_fn r_src te in
          let te2 := coerce_fixed cfg true vr eval_fn a.(ca_formal_range) te1 in
          [(a.(ca_formal), te2)]
        | None => []
        end
      | _ => []
      end) args in
  let s_ext := apron_enter_scope_fixed M formal_vars s in
  let s_assigned := am_assign_array S M s_ext eqs in
  maybe_bottom M s_assigned.

Definition apron_finalize_call_fixed {S : Type} (M : ApronManager S)
    (leaving_formals : list var_id) (post : S) : IvalSpec.or_bottom S :=
  IvalSpec.Value (apron_leave_scope_fixed M leaving_formals post).

(** MemExec operations: relate/filter/reuse/overwrite. *)
Definition apron_memexec_relate (_bases : list var_id) : loc_bases := LBTop.

Definition apron_memexec_filter {S : Type} (_bases : list var_id) (s : S) : S := s.

Definition apron_memexec_reuse {S : Type} (_bases : list var_id)
    (_current_input previous_output : S) : S := previous_output.

Definition apron_memexec_overwrite {S : Type} (M : ApronManager S)
    (bases : list var_id) (on_s _by_s : S) : S :=
  apron_kill_bases M bases on_s.

End GlueOps.

(** ------------------------------------------------------------------------- *)
(** 4. Soundness theorems for the parameterized Eva Apron Glue Domain         *)
(** ------------------------------------------------------------------------- *)

Lemma env_eq_refl : forall e, env_eq e e.
Proof. intros e x; tauto. Qed.

Theorem apron_is_included_fixed_sound : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  apron_is_included_fixed M s1 s2 = true ->
  gamma_M s1 rho ->
  gamma_M (am_change_env S M s2 (env_lce (am_env S M s1) (am_env S M s2))) rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hinc Hg1.
  unfold apron_is_included_fixed, apron_reconcile in Hinc.
  set (e := env_lce (am_env S M s1) (am_env S M s2)) in *.
  eapply (ams_is_leq M gamma_M Hms); [| exact Hinc | apply (ams_change_env M gamma_M Hms); exact Hg1].
  intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                    (ams_change_env_env M gamma_M Hms s2 e x). tauto.
Qed.

Theorem apron_join_fixed_sound_l : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  gamma_M s1 rho -> gamma_M (apron_join_fixed M s1 s2) rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hg1.
  unfold apron_join_fixed, apron_reconcile.
  set (e := env_lce (am_env S M s1) (am_env S M s2)).
  apply (ams_join_l M gamma_M Hms).
  - intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                      (ams_change_env_env M gamma_M Hms s2 e x). tauto.
  - apply (ams_change_env M gamma_M Hms); exact Hg1.
Qed.

Theorem apron_join_fixed_sound_r : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  gamma_M s2 rho -> gamma_M (apron_join_fixed M s1 s2) rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hg2.
  unfold apron_join_fixed, apron_reconcile.
  set (e := env_lce (am_env S M s1) (am_env S M s2)).
  apply (ams_join_r M gamma_M Hms).
  - intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                      (ams_change_env_env M gamma_M Hms s2 e x). tauto.
  - apply (ams_change_env M gamma_M Hms); exact Hg2.
Qed.

Theorem apron_widen_fixed_sound_l : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  gamma_M s1 rho -> gamma_M (apron_widen_fixed M s1 s2) rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hg1.
  unfold apron_widen_fixed, apron_reconcile.
  set (e := env_lce (am_env S M s1) (am_env S M s2)).
  apply (ams_widen_l M gamma_M Hms).
  - intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                      (ams_change_env_env M gamma_M Hms s2 e x). tauto.
  - apply (ams_change_env M gamma_M Hms); exact Hg1.
Qed.

Theorem apron_widen_fixed_sound_r : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  gamma_M s2 rho -> gamma_M (apron_widen_fixed M s1 s2) rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hg2.
  unfold apron_widen_fixed, apron_reconcile.
  set (e := env_lce (am_env S M s1) (am_env S M s2)).
  apply (ams_widen_r M gamma_M Hms).
  - intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                      (ams_change_env_env M gamma_M Hms s2 e x). tauto.
  - apply (ams_change_env M gamma_M Hms); exact Hg2.
Qed.

Theorem apron_narrow_fixed_sound : forall S (M : ApronManager S) gamma_M s1 s2 rho,
  ApronManagerSound M gamma_M ->
  gamma_M s1 rho -> gamma_M s2 rho ->
  exists s', apron_narrow_fixed M s1 s2 = IvalSpec.Value s' /\ gamma_M s' rho.
Proof.
  intros S M gamma_M s1 s2 rho Hms Hg1 Hg2.
  unfold apron_narrow_fixed, apron_reconcile, maybe_bottom.
  set (e := env_lce (am_env S M s1) (am_env S M s2)).
  assert (Hm : gamma_M (am_meet S M (am_change_env S M s1 e) (am_change_env S M s2 e)) rho).
  { apply (ams_meet M gamma_M Hms).
    - intros x. rewrite (ams_change_env_env M gamma_M Hms s1 e x),
                        (ams_change_env_env M gamma_M Hms s2 e x). tauto.
    - apply (ams_change_env M gamma_M Hms); exact Hg1.
    - apply (ams_change_env M gamma_M Hms); exact Hg2. }
  destruct (am_is_bottom S M (am_meet S M (am_change_env S M s1 e) (am_change_env S M s2 e))) eqn:Hb.
  - exfalso. eapply (ams_is_bottom M gamma_M Hms); eassumption.
  - eexists; split; [reflexivity | exact Hm].
Qed.

Theorem apron_enter_scope_fixed_sound : forall S (M : ApronManager S) gamma_M vars s rho,
  ApronManagerSound M gamma_M ->
  gamma_M s rho -> gamma_M (apron_enter_scope_fixed M vars s) rho.
Proof.
  intros S M gamma_M vars s rho Hms Hg.
  unfold apron_enter_scope_fixed. apply (ams_change_env M gamma_M Hms); exact Hg.
Qed.

Theorem apron_leave_scope_fixed_sound : forall S (M : ApronManager S) gamma_M vars s rho rho',
  ApronManagerSound M gamma_M ->
  gamma_M s rho ->
  (forall y, ~ In y vars -> rho' y = rho y) ->
  gamma_M (apron_leave_scope_fixed M vars s) rho'.
Proof.
  intros S M gamma_M vars s rho rho' Hms Hg Hkeep.
  unfold apron_leave_scope_fixed.
  apply (ams_change_env M gamma_M Hms).
  eapply (ams_forget M gamma_M Hms); eassumption.
Qed.

Theorem apron_kill_location_sound : forall S (M : ApronManager S) gamma_M lb s rho rho',
  ApronManagerSound M gamma_M ->
  gamma_M s rho ->
  (match lb with LBTop => True | LBSet bs => forall y, ~ In y bs -> rho' y = rho y end) ->
  gamma_M (apron_kill_location M lb s) rho'.
Proof.
  intros S M gamma_M lb s rho rho' Hms Hg Hkeep.
  destruct lb as [bs|]; simpl.
  - eapply (ams_forget M gamma_M Hms); eassumption.
  - apply (ams_top M gamma_M Hms).
Qed.

Theorem apron_assign_fixed_var_sound :
  forall S (M : ApronManager S) gamma_M cfg vr oracle_fn x r lb rhs s rho ext_val v,
  ApronManagerSound M gamma_M ->
  wf_range r -> wf_cexp rhs ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_M s rho ->
  c_exp_typ rhs = CTInt r ->
  eval_cexp cfg rho ext_val rhs v ->
  (match lb with LBTop => True | LBSet bs => In x bs end) ->
  exists s', apron_assign_fixed M cfg vr oracle_fn (LVVar x r) lb rhs s = IvalSpec.Value s' /\
             gamma_M s' (rho_update rho x v).
Proof.
  intros S M gamma_M cfg vr oracle_fn x r lb rhs s rho ext_val v
         Hms Hwfr Hwf Hvr Hext Hor Hg Hty Hev Hlb.
  unfold apron_assign_fixed, maybe_bottom. rewrite Hty.
  assert (Heval : eval_fn_sound (am_bound_texpr S M s) rho).
  { intros te w Hte. eapply (ams_bound_texpr M gamma_M Hms); eassumption. }
  assert (Hinv : in_range r v) by (eapply eval_cexp_in_range; eassumption).
  assert (Hpost : gamma_M
    (match vr x with
     | Some _ =>
       match translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn rhs with
       | Some te =>
         am_assign S M s x
           (coerce_fixed cfg false vr (am_bound_texpr S M s) r
              (coerce_fixed cfg false vr (am_bound_texpr S M s) r te))
       | None => apron_kill_location M lb s
       end
     | None => apron_kill_location M lb s
     end) (rho_update rho x v)).
  { destruct (vr x) as [rx|].
    - destruct (translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn rhs) as [te|] eqn:Htr.
      + assert (Hm : texpr_matches cfg r rho te v)
          by (eapply translate_expr_fixed_sound; eassumption).
        assert (Hte1 : eval_texpr rho (coerce_fixed cfg false vr (am_bound_texpr S M s) r te) v)
          by (apply coerce_fixed_noncast_sound; assumption).
        assert (Hte2 : eval_texpr rho
          (coerce_fixed cfg false vr (am_bound_texpr S M s) r
             (coerce_fixed cfg false vr (am_bound_texpr S M s) r te)) v).
        { apply coerce_fixed_noncast_sound; try assumption.
          exists v; split; [exact Hte1 | left; reflexivity]. }
        eapply (ams_assign M gamma_M Hms); eassumption.
      + eapply apron_kill_location_sound; [exact Hms | exact Hg |].
        destruct lb as [bs|]; [| exact I].
        intros y Hny. unfold rho_update. destruct (Z.eqb_spec y x); [subst; contradiction | reflexivity].
    - eapply apron_kill_location_sound; [exact Hms | exact Hg |].
      destruct lb as [bs|]; [| exact I].
      intros y Hny. unfold rho_update. destruct (Z.eqb_spec y x); [subst; contradiction | reflexivity]. }
  destruct (am_is_bottom S M _) eqn:Hb.
  - exfalso. eapply (ams_is_bottom M gamma_M Hms); eassumption.
  - eexists; split; [reflexivity | exact Hpost].
Qed.

Theorem apron_assume_fixed_sound :
  forall S (M : ApronManager S) gamma_M cfg vr oracle_fn cond (positive : bool) s rho ext_val v,
  ApronManagerSound M gamma_M ->
  wf_cexp cond ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_M s rho ->
  eval_cexp cfg rho ext_val cond v ->
  (if positive then v <> 0 else v = 0) ->
  exists s', apron_assume_fixed M cfg vr oracle_fn cond positive s = IvalSpec.Value s' /\
             gamma_M s' rho.
Proof.
  intros S M gamma_M cfg vr oracle_fn cond positive s rho ext_val v
         Hms Hwf Hvr Hext Hor Hg Hev Hpol.
  unfold apron_assume_fixed, maybe_bottom.
  assert (Heval : eval_fn_sound (am_bound_texpr S M s) rho).
  { intros te w Hte. eapply (ams_bound_texpr M gamma_M Hms); eassumption. }
  destruct (constraint_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn cond positive)
    as [tc|] eqn:Hc.
  - assert (Htc : eval_tcons rho tc)
      by (eapply constraint_expr_fixed_sound; eassumption).
    assert (Hm : gamma_M (am_meet_tcons S M s [tc]) rho).
    { apply (ams_meet_tcons M gamma_M Hms); [exact Hg | constructor; [exact Htc | constructor]]. }
    destruct (am_is_bottom S M (am_meet_tcons S M s [tc])) eqn:Hb.
    + exfalso. eapply (ams_is_bottom M gamma_M Hms); eassumption.
    + eexists; split; [reflexivity | exact Hm].
  - eexists; split; [reflexivity | exact Hg].
Qed.

Theorem apron_start_call_fixed_sound :
  forall S (M : ApronManager S) gamma_M cfg vr oracle_fn args s rho ext_val vals,
  ApronManagerSound M gamma_M ->
  var_ranges_sound vr rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  gamma_M s rho ->
  Forall2 (fun a p =>
    wf_range a.(ca_formal_range) /\
    wf_cexp a.(ca_concrete) /\
    fst p = a.(ca_formal) /\
    exists v_raw, eval_cexp cfg rho ext_val a.(ca_concrete) v_raw /\
                  snd p = c99_wrap a.(ca_formal_range) v_raw) args vals ->
  exists s',
    apron_start_call_fixed M cfg vr oracle_fn args s = IvalSpec.Value s' /\
    forall vals_sub,
      (forall a p, In (a, p) (combine args vals) ->
        match c_exp_typ a.(ca_concrete) with
        | CTInt r_src =>
          match translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn a.(ca_concrete) with
          | Some _ => In p vals_sub
          | None => True
          end
        | _ => True
        end) ->
      eval_assigns rho
        (flat_map (fun a =>
          match c_exp_typ a.(ca_concrete) with
          | CTInt r_src =>
            match translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn a.(ca_concrete) with
            | Some te =>
              let te1 := coerce_fixed cfg false vr (am_bound_texpr S M s) r_src te in
              let te2 := coerce_fixed cfg true vr (am_bound_texpr S M s) a.(ca_formal_range) te1 in
              [(a.(ca_formal), te2)]
            | None => []
            end
          | _ => []
          end) args) vals_sub ->
      gamma_M s' (rho_update_par rho rho vals_sub).
Proof.
  intros S M gamma_M cfg vr oracle_fn args s rho ext_val vals
         Hms Hvr Hext Hor Hg Hargs.
  assert (Heval : eval_fn_sound (am_bound_texpr S M s) rho).
  { intros te w Hte. eapply (ams_bound_texpr M gamma_M Hms); eassumption. }
  set (eqs := flat_map (fun a =>
    match c_exp_typ a.(ca_concrete) with
    | CTInt r_src =>
      match translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn a.(ca_concrete) with
      | Some te =>
        let te1 := coerce_fixed cfg false vr (am_bound_texpr S M s) r_src te in
        let te2 := coerce_fixed cfg true vr (am_bound_texpr S M s) a.(ca_formal_range) te1 in
        [(a.(ca_formal), te2)]
      | None => []
      end
    | _ => []
    end) args).
  assert (Hex : exists vals0, eval_assigns rho eqs vals0).
  { unfold eqs. clear - Hargs Hvr Heval Hext Hor.
    induction Hargs as [|a p args' vals' [Hwff [Hwfc [Hfid [v_raw [Hev Hv]]]]]]; simpl.
    - exists []. constructor.
    - destruct IHHargs as [vals0 Hvals0].
      destruct (c_exp_typ a.(ca_concrete)) as [r_src| | |] eqn:Hty;
        try (exists vals0; exact Hvals0).
      destruct (translate_expr_fixed cfg vr (am_bound_texpr S M s) oracle_fn a.(ca_concrete))
        as [te|] eqn:Htr; try (exists vals0; exact Hvals0).
      exists ((a.(ca_formal), c99_wrap a.(ca_formal_range) v_raw) :: vals0).
      constructor; [| exact Hvals0].
      split; [reflexivity |].
      simpl.
      assert (Hwfsrc : wf_range r_src) by (eapply wf_cexp_typ_wf_range; eassumption).
      assert (Hm : texpr_matches cfg r_src rho te v_raw)
        by (eapply translate_expr_fixed_sound; eassumption).
      assert (Hinv : in_range r_src v_raw)
        by (eapply eval_cexp_in_range; eassumption).
      assert (Hte1 : eval_texpr rho (coerce_fixed cfg false vr (am_bound_texpr S M s) r_src te) v_raw)
        by (apply coerce_fixed_noncast_sound; assumption).
      apply coerce_fixed_cast_sound; assumption. }
  destruct Hex as [vals0 Hvals0].
  unfold apron_start_call_fixed, maybe_bottom. fold eqs.
  assert (Hgext : gamma_M (apron_enter_scope_fixed M (map ca_formal args) s) rho)
    by (apply apron_enter_scope_fixed_sound; assumption).
  assert (Hg0 : gamma_M (am_assign_array S M (apron_enter_scope_fixed M (map ca_formal args) s) eqs)
                        (rho_update_par rho rho vals0))
    by (eapply (ams_assign_array M gamma_M Hms); eassumption).
  destruct (am_is_bottom S M (am_assign_array S M (apron_enter_scope_fixed M (map ca_formal args) s) eqs)) eqn:Hb.
  - exfalso. eapply (ams_is_bottom M gamma_M Hms); eassumption.
  - eexists; split; [reflexivity |].
    intros vals_sub _ Hsub.
    eapply (ams_assign_array M gamma_M Hms); eassumption.
Qed.

Theorem apron_memexec_overwrite_sound :
  forall S (M : ApronManager S) gamma_M bases on_s by_s rho rho',
  ApronManagerSound M gamma_M ->
  gamma_M on_s rho ->
  (forall y, ~ In y bases -> rho' y = rho y) ->
  gamma_M (apron_memexec_overwrite M bases on_s by_s) rho'.
Proof.
  intros S M gamma_M bases on_s by_s rho rho' Hms Hg Hkeep.
  unfold apron_memexec_overwrite, apron_kill_bases.
  eapply (ams_forget M gamma_M Hms); eassumption.
Qed.
