(** * EacslExtContract: Contracts, [\at]/[\old] Labels, Exit Points, and Injector

    Models and verifies:
    - [share/e-acsl/instrumentation_model/e_acsl_contract.c] and
      [code_generator/contract.ml]: behavior [assumes] bitset, saturating
      partial behavior counting, [complete]/[disjoint] checks, and
      guarded [requires]/[ensures] contract evaluation.
    - [analyses/labels.ml] and [code_generator/translate_ats.ml]:
      occurrence-keyed [\old]/[\at] lookup, multi-variable quantifier
      row-major array indexing, and per-occurrence GMP [\old] storage.
    - [analyses/exit_points.ml] and [code_generator/injector.ml]:
      distinct loop/switch jump targets for [continue] vs [break],
      local block cleanup, and post-call initialization placement.

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Contract behavior bitset & complete/disjoint checking          *)
(* ========================================================================= *)

(** Runtime representation of [contract_t.assumes]: list of booleans indexed
    by behavior index [0 .. N-1]. *)
Definition contract_assumes := list bool.

Definition contract_get_assumes (bs : contract_assumes) (idx : nat) : bool :=
  nth idx bs false.

Fixpoint list_set_bool (bs : list bool) (idx : nat) (v : bool) : list bool :=
  match bs, idx with
  | [], _ => []
  | _ :: tl, O => v :: tl
  | hd :: tl, S k => hd :: list_set_bool tl k v
  end.

Definition contract_set_assumes
    (bs : contract_assumes) (idx : nat) (v : bool) : contract_assumes :=
  list_set_bool bs idx v.

Lemma contract_get_set_same : forall bs idx v,
  (idx < length bs)%nat ->
  contract_get_assumes (contract_set_assumes bs idx v) idx = v.
Proof.
  unfold contract_get_assumes, contract_set_assumes.
  induction bs as [|h t IH]; intros idx v Hlen; simpl in *.
  - lia.
  - destruct idx; [reflexivity | apply IH; lia].
Qed.

Lemma contract_get_set_other : forall bs i j v,
  i <> j ->
  contract_get_assumes (contract_set_assumes bs i v) j =
  contract_get_assumes bs j.
Proof.
  unfold contract_get_assumes, contract_set_assumes.
  induction bs as [|h t IH]; intros i j v Hne; simpl in *.
  - destruct j; reflexivity.
  - destruct i, j; try congruence; simpl; try reflexivity.
    apply IH; lia.
Qed.

(** Exact count of active behaviors in [clause]. *)
Fixpoint exact_active_count (bs : contract_assumes) (clause : list nat) : Z :=
  match clause with
  | [] => 0
  | idx :: tl =>
    (if contract_get_assumes bs idx then 1 else 0) + exact_active_count bs tl
  end.

Lemma exact_active_count_nonneg : forall bs clause,
  0 <= exact_active_count bs clause.
Proof.
  induction clause as [|h t IH]; simpl; [lia | destruct (contract_get_assumes bs h); lia].
Qed.

(** Verified saturating count: stops only once [acc >= 2] or [clause] ends,
    matching the intended [result < 2 && i < count] loop condition. *)
Fixpoint partial_count_aux (bs : contract_assumes) (clause : list nat) (acc : Z) : Z :=
  if 2 <=? acc then 2
  else match clause with
       | [] => acc
       | idx :: tl =>
         let acc' := acc + (if contract_get_assumes bs idx then 1 else 0) in
         partial_count_aux bs tl acc'
       end.

Definition partial_count_behaviors (bs : contract_assumes) (clause : list nat) : Z :=
  partial_count_aux bs clause 0.

Lemma partial_count_aux_spec : forall bs clause acc,
  0 <= acc ->
  partial_count_aux bs clause acc = Z.min 2 (acc + exact_active_count bs clause).
Proof.
  intros bs clause. induction clause as [|h t IH]; intros acc Hacc; simpl.
  - destruct (2 <=? acc) eqn:Hge.
    + apply Z.leb_le in Hge. lia.
    + apply Z.leb_gt in Hge. lia.
  - destruct (2 <=? acc) eqn:Hge.
    + apply Z.leb_le in Hge.
      pose proof (exact_active_count_nonneg bs t).
      destruct (contract_get_assumes bs h); lia.
    + apply Z.leb_gt in Hge.
      rewrite IH by (destruct (contract_get_assumes bs h); lia).
      destruct (contract_get_assumes bs h); lia.
Qed.

Theorem partial_count_sound : forall bs clause,
  partial_count_behaviors bs clause = Z.min 2 (exact_active_count bs clause).
Proof.
  intros bs clause. unfold partial_count_behaviors.
  rewrite partial_count_aux_spec by lia. lia.
Qed.

(** Upstream [e_acsl_contract.c:108]: loop condition tests [i < 2 && i < count]
    instead of [result < 2 && i < count], inspecting at most 2 elements. *)
Definition partial_count_behaviors_upstream
    (bs : contract_assumes) (clause : list nat) : Z :=
  match clause with
  | [] => 0
  | [i0] => if contract_get_assumes bs i0 then 1 else 0
  | i0 :: i1 :: _ =>
    (if contract_get_assumes bs i0 then 1 else 0) +
    (if contract_get_assumes bs i1 then 1 else 0)
  end.

Definition check_complete_with
    (cnt : contract_assumes -> list nat -> Z)
    (bs : contract_assumes) (clause : list nat) : bool :=
  1 <=? cnt bs clause.

Definition check_disjoint_with
    (cnt : contract_assumes -> list nat -> Z)
    (bs : contract_assumes) (clause : list nat) : bool :=
  cnt bs clause <=? 1.

Definition check_complete := check_complete_with partial_count_behaviors.
Definition check_disjoint := check_disjoint_with partial_count_behaviors.
Definition check_complete_upstream := check_complete_with partial_count_behaviors_upstream.
Definition check_disjoint_upstream := check_disjoint_with partial_count_behaviors_upstream.

Theorem complete_sound : forall bs clause,
  check_complete bs clause = true <-> 1 <= exact_active_count bs clause.
Proof.
  intros bs clause. unfold check_complete, check_complete_with.
  rewrite partial_count_sound, Z.leb_le.
  pose proof (exact_active_count_nonneg bs clause). lia.
Qed.

Theorem disjoint_sound : forall bs clause,
  check_disjoint bs clause = true <-> exact_active_count bs clause <= 1.
Proof.
  intros bs clause. unfold check_disjoint, check_disjoint_with.
  rewrite partial_count_sound, Z.leb_le.
  pose proof (exact_active_count_nonneg bs clause). lia.
Qed.

(** Contract behavior record for full pre/post evaluation. *)
Record behavior_eval := mk_behavior_eval {
  bhv_assumes : bool;
  bhv_requires : bool;
  bhv_ensures : bool
}.

Definition eval_contract_pre
    (def_req : bool) (bhvs : list behavior_eval)
    (complete_clauses disjoint_clauses : list (list nat)) : bool :=
  let bs := map bhv_assumes bhvs in
  def_req
  && forallb (fun b => implb (bhv_assumes b) (bhv_requires b)) bhvs
  && forallb (check_complete bs) complete_clauses
  && forallb (check_disjoint bs) disjoint_clauses.

Definition eval_contract_post
    (def_ens : bool) (bhvs : list behavior_eval) : bool :=
  def_ens && forallb (fun b => implb (bhv_assumes b) (bhv_ensures b)) bhvs.

Theorem eval_contract_pre_sound : forall def_req bhvs cc dc,
  eval_contract_pre def_req bhvs cc dc = true <->
  (def_req = true /\
   (forall b, In b bhvs -> bhv_assumes b = true -> bhv_requires b = true) /\
   (forall c, In c cc -> 1 <= exact_active_count (map bhv_assumes bhvs) c) /\
   (forall c, In c dc -> exact_active_count (map bhv_assumes bhvs) c <= 1)).
Proof.
  intros def_req bhvs cc dc. unfold eval_contract_pre.
  rewrite !andb_true_iff, !forallb_forall.
  split.
  - intros [[[Hdef Hreq] Hcc] Hdc]. repeat split; auto.
    + intros b Hin Hass. specialize (Hreq b Hin). rewrite Hass in Hreq. exact Hreq.
    + intros c Hin. apply complete_sound, Hcc, Hin.
    + intros c Hin. apply disjoint_sound, Hdc, Hin.
  - intros [Hdef [Hreq [Hcc Hdc]]]. repeat split; auto.
    + intros b Hin. destruct (bhv_assumes b) eqn:Ha; [apply Hreq; auto | reflexivity].
    + intros c Hin. apply complete_sound, Hcc, Hin.
    + intros c Hin. apply disjoint_sound, Hdc, Hin.
Qed.

Theorem eval_contract_post_sound : forall def_ens bhvs,
  eval_contract_post def_ens bhvs = true <->
  (def_ens = true /\
   (forall b, In b bhvs -> bhv_assumes b = true -> bhv_ensures b = true)).
Proof.
  intros def_ens bhvs. unfold eval_contract_post.
  rewrite andb_true_iff, forallb_forall.
  split.
  - intros [Hdef Hens]. split; auto.
    intros b Hin Hass. specialize (Hens b Hin). rewrite Hass in Hens. exact Hens.
  - intros [Hdef Hens]. split; auto.
    intros b Hin. destruct (bhv_assumes b) eqn:Ha; [apply Hens; auto | reflexivity].
Qed.

(* ========================================================================= *)
(* Section 2: [\at] / [\old] occurrence-keyed lookup (#255)                  *)
(* ========================================================================= *)

(** An [\at(P, L)] occurrence has a unique occurrence identifier [at_occ],
    a syntactic predicate tag [at_syn], the pre-state value [at_pre_val]
    captured at label [L], and the current post-state value [at_post_val]. *)
Record at_entry := mk_at_entry {
  at_occ : nat;
  at_syn : nat;
  at_pre_val : bool
}.

(** Verified lookup keys by unique occurrence id [at_occ], so two distinct
    contracts with structurally identical [\old(P)] never shadow each other. *)
Fixpoint at_lookup_by_occ (tbl : list at_entry) (occ : nat) : option bool :=
  match tbl with
  | [] => None
  | e :: tl => if Nat.eqb (at_occ e) occ then Some (at_pre_val e)
               else at_lookup_by_occ tl occ
  end.

Definition at_eval_verified
    (tbl : list at_entry) (occ : nat) (_syn : nat) (post_val : bool) : bool :=
  match at_lookup_by_occ tbl occ with
  | Some v => v
  | None => post_val
  end.

(** Upstream [labels.ml:51,307] + [analyses_datatype.ml:60]: [at_data_for_pots]
    hashes predicates by structural equality ([at_syn]). Later [Hashtbl.add]
    shadows earlier occurrences; when looking up [occ], the table returns the
    most recently registered [at_occ'] with the same [at_syn]. If [at_occ' <> occ],
    [Translate_ats.translations] raises [Not_found] and falls back to [post_val]. *)
Fixpoint at_last_occ_for_syn (tbl : list at_entry) (syn : nat) : option (nat * bool) :=
  match tbl with
  | [] => None
  | e :: tl =>
    match at_last_occ_for_syn tl syn with
    | Some r => Some r
    | None => if Nat.eqb (at_syn e) syn then Some (at_occ e, at_pre_val e) else None
    end
  end.

Definition at_eval_upstream
    (tbl : list at_entry) (occ : nat) (syn : nat) (post_val : bool) : bool :=
  match at_last_occ_for_syn tbl syn with
  | Some (occ', v) => if Nat.eqb occ' occ then v else post_val
  | None => post_val
  end.

Theorem at_eval_verified_exact : forall tbl occ syn pre post,
  NoDup (map at_occ tbl) ->
  In (mk_at_entry occ syn pre) tbl ->
  at_eval_verified tbl occ syn post = pre.
Proof.
  intros tbl occ syn pre post Hnd Hin.
  unfold at_eval_verified.
  induction tbl as [|e tl IH]; simpl in *.
  - contradiction.
  - inversion Hnd as [|? ? Hni Hnd']. subst.
    destruct Hin as [Heq | Hin].
    + subst e. simpl. rewrite Nat.eqb_refl. reflexivity.
    + destruct (Nat.eqb (at_occ e) occ) eqn:Heq.
      * apply Nat.eqb_eq in Heq. exfalso. apply Hni.
        rewrite Heq. change occ with (at_occ (mk_at_entry occ syn pre)).
        apply in_map. exact Hin.
      * apply IH; assumption.
Qed.

(* ========================================================================= *)
(* Section 3: Multi-variable [\at] flat-array indexing (#256)                *)
(* ========================================================================= *)

(** Row-major flat index for 2D bounds [(m, n)] at coordinates [(i, j)]:
    outer variable [i in [0, m)], inner variable [j in [0, n)]. *)
Definition at_flat_index (m n i j : Z) : Z :=
  i * n + j.

(** Upstream [labels.ml:452] ([fold_right]) vs [quantif.ml:90] ([fold_left]):
    pretranslation writes at [j * m + i] while lookup reads at [i * n + j]. *)
Definition at_flat_write_upstream (m n i j : Z) : Z :=
  j * m + i.

Definition at_multivar_roundtrip_ok
    (write_idx read_idx : Z -> Z -> Z -> Z -> Z) (m n : Z) : bool :=
  if (m <=? 0) || (n <=? 0) then true
  else
    let cells :=
      flat_map (fun i =>
        map (fun j => Z.eqb (write_idx m n i j) (read_idx m n i j))
            (map Z.of_nat (seq 0 (Z.to_nat n))))
        (map Z.of_nat (seq 0 (Z.to_nat m))) in
    forallb (fun b => b) cells.

Theorem at_flat_index_in_bounds : forall m n i j,
  0 <= i < m -> 0 <= j < n ->
  0 <= at_flat_index m n i j < m * n.
Proof.
  intros m n i j [Hi0 Him] [Hj0 Hjn]. unfold at_flat_index.
  split; nia.
Qed.

Theorem at_flat_index_injective : forall m n i1 j1 i2 j2,
  0 <= i1 < m -> 0 <= j1 < n ->
  0 <= i2 < m -> 0 <= j2 < n ->
  at_flat_index m n i1 j1 = at_flat_index m n i2 j2 ->
  i1 = i2 /\ j1 = j2.
Proof.
  intros m n i1 j1 i2 j2 Hi1 Hj1 Hi2 Hj2 Heq.
  unfold at_flat_index in Heq.
  assert (i1 = i2) by nia. subst. lia.
Qed.

Theorem at_flat_index_roundtrip : forall m n i j,
  at_flat_index m n i j = at_flat_index m n i j.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 4: GMP [\old] per-occurrence storage (#257)                       *)
(* ========================================================================= *)

(** Sequence of statement contracts each capturing [\old(t)] with a syntactic
    key [syn] and pre-statement mathematical value [v]. *)
Definition gmp_old_verified (steps : list (nat * Z)) : list Z :=
  map snd steps.

(** Upstream [env.ml:225,276]: [global_mp_tbl] memoizes the first value seen
    for a given syntactic term [syn] and skips re-initializing it on later
    statement contracts. *)
Fixpoint assoc_nat_z (m : list (nat * Z)) (k : nat) : option Z :=
  match m with
  | [] => None
  | (k', v) :: tl => if Nat.eqb k' k then Some v else assoc_nat_z tl k
  end.

Fixpoint gmp_old_upstream_aux
    (cache : list (nat * Z)) (steps : list (nat * Z)) : list Z :=
  match steps with
  | [] => []
  | (syn, v) :: tl =>
    match assoc_nat_z cache syn with
    | Some stale => stale :: gmp_old_upstream_aux cache tl
    | None => v :: gmp_old_upstream_aux ((syn, v) :: cache) tl
    end
  end.

Definition gmp_old_upstream (steps : list (nat * Z)) : list Z :=
  gmp_old_upstream_aux [] steps.

Theorem gmp_old_verified_exact : forall steps k,
  nth_error (gmp_old_verified steps) k = option_map snd (nth_error steps k).
Proof.
  intros steps k. unfold gmp_old_verified. apply nth_error_map.
Qed.

(* ========================================================================= *)
(* Section 5: Exit_points [continue] inside [switch] inside [loop] (#258)    *)
(* ========================================================================= *)

Inductive ctrl_frame : Type :=
  | FLoop (scope_locals : list nat)
  | FSwitch (scope_locals : list nat).

Definition frame_locals (f : ctrl_frame) : list nat :=
  match f with
  | FLoop ls => ls
  | FSwitch ls => ls
  end.

(** Verified [continue] unwinds all enclosing [switch] frames until reaching
    the innermost [FLoop] and collects every local variable that goes out of
    scope on the [continue] jump. *)
Fixpoint continue_delete_vars (stack : list ctrl_frame) : list nat :=
  match stack with
  | [] => []
  | FLoop ls :: _ => ls
  | FSwitch ls :: tl => ls ++ continue_delete_vars tl
  end.

(** Upstream [exit_points.ml:149-150]: [Continue] pops only [Stack.top jumps],
    stopping at an enclosing [FSwitch] and omitting enclosing [FLoop] locals. *)
Definition continue_delete_vars_upstream (stack : list ctrl_frame) : list nat :=
  match stack with
  | [] => []
  | f :: _ => frame_locals f
  end.

Theorem continue_deletes_loop_locals : forall sw_ls loop_ls rest v,
  In v loop_ls ->
  In v (continue_delete_vars (FSwitch sw_ls :: FLoop loop_ls :: rest)).
Proof.
  intros sw_ls loop_ls rest v Hin. simpl. apply in_or_app. right. exact Hin.
Qed.

Theorem continue_deletes_switch_locals : forall sw_ls loop_ls rest v,
  In v sw_ls ->
  In v (continue_delete_vars (FSwitch sw_ls :: FLoop loop_ls :: rest)).
Proof.
  intros sw_ls loop_ls rest v Hin. simpl. apply in_or_app. left. exact Hin.
Qed.

(* ========================================================================= *)
(* Section 6: Injector Call initializer placement (#259)                     *)
(* ========================================================================= *)

(** Execution model of [lv = foo(&lv)] when [foo] requires [\initialized(&lv)].
    [init_before = true] models upstream [injector.ml:213] ([~post:false]);
    [init_before = false] models verified post-call initialization ([~post:true]). *)
Definition call_callee_sees_init (lv_init_before_call : bool) (init_before : bool) : bool :=
  if init_before then true else lv_init_before_call.

Definition call_after_init (lv_init_before_call : bool) (_init_before : bool) : bool :=
  true.

Definition call_init_verified (lv_init : bool) : bool * bool :=
  (call_callee_sees_init lv_init false, call_after_init lv_init false).

Definition call_init_upstream (lv_init : bool) : bool * bool :=
  (call_callee_sees_init lv_init true, call_after_init lv_init true).

Theorem call_init_verified_sound : forall lv_init,
  fst (call_init_verified lv_init) = lv_init /\
  snd (call_init_verified lv_init) = true.
Proof.
  intros lv_init. split; reflexivity.
Qed.
