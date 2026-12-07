(** * TransferStmt: the statement transfer functions of [transfer_stmt.ml].

    - [assign] mirrors [Transfer_stmt.assign_lv_or_ret] (lines 208-255) and
      [Cvalue_transfer.assign] (lines 172-189): the left location is
      evaluated first ([lvaluate]); when the assignment is a copy
      ([find_lval] of a same-kind, non-bitfield right lvalue, with
      [-eva-warn-copy-indeterminate] disabled: [do_copy_at], lines 36-39)
      the right cell is copied with its indeterminate flag and without
      alarm ([Copy]); otherwise the right expression is evaluated, the
      reductions of its valuation are written back ([update]), and the value
      is stored ([Assign]), truncated to the width of a bitfield.  A single
      exact location is a strong update, several candidates a weak one
      ([add_indeterminate_binding ~exact]).
    - [copy_struct] mirrors the struct copy of [assign_lv_or_ret] with
      [check_overlap] (lines 189-199): [n] consecutive cells are copied as a
      snapshot of the source, and a partial overlap of the source and the
      destination emits [Alarms.Overlap].
    - [switch] mirrors the guards [e == c] that the interpreted automaton
      builds for the cases of a [switch], with each case label converted to
      the (promoted) kind of the controlling expression, and the default
      branch that assumes every [e != c].
    - [call] mirrors [Transfer_stmt.call] / [do_one_call] / [treat_return]
      (lines 405-433, 381-389) and [Cvalue_transfer.start_call]: arguments
      are evaluated, the formals are bound, the callee summary is applied,
      the arguments whose formal and actual variable are not written by the
      callee are reduced by the final value of the formal
      ([gather_reduced_arguments] / [reduce_arguments], lines 337-374), and
      the returned value is copied into the left value of the call.

    Each transfer function is proved sound against a concrete big-step
    semantics: every concrete successor state is in the abstract result. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
From EvalTransferVerified Require Import ValuationTypes ForwardEval BackwardEval.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: left values and locations                                      *)
(** ========================================================================= *)

Inductive lhost : Type :=
| HVar (x : Z)
| HMem (p : expr).

Record lval : Type := mk_lv {
  lv_host : lhost;
  lv_off : Z;
  lv_kind : ikind;
  lv_bf : option Z
}.

Definition lval_expr (lv : lval) : expr :=
  match lv_host lv with
  | HVar x => EVar x (lv_off lv) (lv_kind lv)
  | HMem p => EMem p (lv_off lv) (lv_kind lv)
  end.

Definition wf_lval (lv : lval) : Prop := wf_expr (lval_expr lv).

(** The concrete base designated by a left value (a valid cell). *)
Inductive cloc (E : venv) (M : cmem) : lval -> Z -> Prop :=
| CL_var : forall x off k bf,
    validb E x off = true -> cloc E M (mk_lv (HVar x) off k bf) x
| CL_mem : forall p off k bf b,
    ceval E M p (RVal b) -> validb E b off = true -> cloc E M (mk_lv (HMem p) off k bf) b.

(** [lvaluate]: the candidate bases of a left value, with the alarms of its
    evaluation. *)
Definition lvaluate (E : venv) (S : amem) (V : valuation) (lv : lval)
  : valuation * option (list Z) * list alarm :=
  match lv_host lv with
  | HVar x =>
    if validb E x (lv_off lv) then (V, Some [x], []) else (V, None, [a_mem])
  | HMem p =>
    let '(V1, r) := fwd E S V p in
    match fr_val r with
    | IvalSpec.Bottom => (V1, None, fr_alarms r)
    | IvalSpec.Value pv =>
      let '(bases, inv) := candidates E pv (lv_off lv) in
      let al := fr_alarms r ++ (if inv then [a_mem] else []) in
      match bases with
      | [] => (V1, None, al)
      | _ => (V1, Some bases, al)
      end
    end
  end.

Lemma lvaluate_sound : forall E S M V lv b,
  wf_amem S -> gamma_mem E S M -> wf_lval lv -> vsound E M V -> cloc E M lv b ->
  let '(V1, ob, _) := lvaluate E S V lv in
  vsound E M V1 /\ exists bases, ob = Some bases /\ In b bases.
Proof.
  intros E S M V lv b HS HM Hw HV Hl. unfold lvaluate.
  inversion Hl as [x off k bf Hv | p off k bf b' Hp Hv]; subst; simpl.
  - rewrite Hv. split; [exact HV |]. exists [b]. split; [reflexivity | left; reflexivity].
  - unfold wf_lval in Hw. simpl in Hw. destruct Hw as [Hk Hwp].
    pose proof (fwd_sound E S M p V HS HM Hwp HV) as [_ [_ Hval]].
    destruct (fwd E S V p) as [V1 r]. simpl in Hval.
    destruct (Hval b Hp) as [HV1 [v [rc [Hv0 [Hg _]]]]]. rewrite Hv0.
    pose proof (candidates_valid E v off b Hg Hv) as Hin.
    destruct (candidates E v off) as [bases inv]. simpl in Hin.
    destruct bases as [| b0 bs]; [destruct Hin |].
    split; [exact HV1 |]. exists (b0 :: bs). auto.
Qed.

Lemma lvaluate_alarms_ext : forall E S V lv,
  let '(V1, _, _) := lvaluate E S V lv in ext V1 V.
Proof.
  intros E S V lv. unfold lvaluate. destruct (lv_host lv) as [x | p].
  - destruct (validb E x (lv_off lv)); apply ext_refl.
  - pose proof (fwd_grows E S p V) as G. destruct (fwd E S V p) as [V1 r]. simpl in G.
    destruct (fr_val r) as [|pv]; [exact G |].
    destruct (candidates E pv (lv_off lv)) as [[|b bs] inv]; exact G.
Qed.

(** ========================================================================= *)
(** Section 2: writes                                                         *)
(** ========================================================================= *)

Definition weak_store (S : amem) (bases : list Z) (off : Z) (c : acell) : amem :=
  fun b o => if Z.eqb o off && existsb (Z.eqb b) bases then join_cell (S b o) c else S b o.

(** [add_indeterminate_binding ~exact]: strong update on one base, weak
    update on several. *)
Definition write_cell (S : amem) (bases : list Z) (off : Z) (c : acell) : amem :=
  match bases with
  | [b] => astore S b off c
  | _ => weak_store S bases off c
  end.

Lemma write_cell_wf : forall S bases off c, wf_amem S -> wf_cell c -> wf_amem (write_cell S bases off c).
Proof.
  intros S bases off c HS Hc. unfold write_cell.
  destruct bases as [| b [| b' bs]]; try (apply astore_wf; auto);
    intros b1 o1; unfold weak_store; destruct (_ && _); auto; apply join_cell_wf; auto.
Qed.

Lemma write_cell_sound : forall E S M bases b off c v,
  wf_amem S -> wf_cell c -> gamma_mem E S M -> In b bases -> gamma_cell c v ->
  gamma_mem E (write_cell S bases off c) (cstore M b off v).
Proof.
  intros E S M bases b off c v HS Hc HM Hin Hv. unfold write_cell.
  destruct bases as [| b0 [| b1 bs]]; [destruct Hin | |].
  - destruct Hin as [-> | []]. apply astore_sound; auto.
  - set (bases := b0 :: b1 :: bs) in *.
    intros b' o' Hv' Hvol'. unfold weak_store, cstore.
    destruct (Z.eqb_spec o' off) as [-> | Hne].
    + rewrite ?andb_true_l, ?andb_true_r.
      destruct (Z.eqb_spec b' b) as [-> | Hb].
      * assert (He : existsb (Z.eqb b) bases = true) by
          (apply existsb_exists; exists b; split; [exact Hin | apply Z.eqb_refl]).
        rewrite He. apply join_cell_sound_r; auto.
      * destruct (existsb (Z.eqb b') bases); [apply join_cell_sound_l; auto | apply HM; auto].
    + rewrite ?andb_false_l, ?andb_false_r. apply HM; auto.
Qed.

(** ========================================================================= *)
(** Section 3: scalar assignment ([Assign] and [Copy])                        *)
(** ========================================================================= *)

Definition bf_trunc (lv : lval) (z : Z) : Z :=
  match lv_bf lv with
  | None => z
  | Some w => IvalSpec.z_cast w (ik_signed (lv_kind lv)) z
  end.

Definition bf_abs (lv : lval) (v : itv) : itv :=
  match lv_bf lv with
  | None => v
  | Some w => if 1 <=? w then IvalArith.cast w (ik_signed (lv_kind lv)) v else IvalSpec.top
  end.

Lemma bf_abs_wf : forall lv v, IvalSpec.wf v -> IvalSpec.wf (bf_abs lv v).
Proof.
  intros lv v Hv. unfold bf_abs. destruct (lv_bf lv) as [w|]; [| exact Hv].
  destruct (Z.leb_spec 1 w); [apply IvalArith.cast_wf; auto | apply IvalSpec.top_wf].
Qed.

Lemma bf_abs_sound : forall lv v z, IvalSpec.wf v -> IvalSpec.gamma v z ->
  IvalSpec.gamma (bf_abs lv v) (bf_trunc lv z).
Proof.
  intros lv v z Hv Hz. unfold bf_abs, bf_trunc. destruct (lv_bf lv) as [w|]; [| exact Hz].
  destruct (Z.leb_spec 1 w); [apply IvalArith.cast_sound; auto | apply IvalSpec.top_sound].
Qed.

(** [find_lval] under [do_copy_at]: a right lvalue of the same kind, and no
    bitfield on either side. *)
Definition copy_source (copy : bool) (lv : lval) (e : expr) : option lval :=
  if copy then
    match lv_bf lv, e with
    | None, EVar x off k =>
      if ikind_eq_dec k (lv_kind lv) then Some (mk_lv (HVar x) off k None) else None
    | None, EMem p off k =>
      if ikind_eq_dec k (lv_kind lv) then Some (mk_lv (HMem p) off k None) else None
    | _, _ => None
    end
  else None.

(** A raw read of a cell, as copied by [Copy]: the contents of a
    non-volatile cell (possibly indeterminate), any value of the kind for a
    volatile one. *)
Inductive craw (E : venv) (M : cmem) (b off : Z) (k : ikind) : cval -> Prop :=
| CRaw_mem : is_volb E b = false -> craw E M b off k (M b off)
| CRaw_vol : forall z, is_volb E b = true -> in_range k z -> craw E M b off k (CInt z).

(** The abstract raw read: the join of the candidate cells, keeping the
    indeterminate flag ([copy_lvalue] / [indeterminate_copy]). *)
Definition read_raw (E : venv) (S : amem) (bases : list Z) (off : Z) (k : ikind) : acell :=
  let '(v, u, _) := read_bases E S bases off k in mk_acell v u.

Lemma read_raw_wf : forall E S bases off k, wf_amem S -> wf_ik k -> wf_cell (read_raw E S bases off k).
Proof.
  intros E S bases off k HS Hk. unfold read_raw.
  pose proof (read_bases_wf E S bases off k HS Hk) as W.
  destruct (read_bases E S bases off k) as [[v u] vo]. exact W.
Qed.

Lemma read_raw_sound : forall E S M bases b off k v,
  wf_amem S -> wf_ik k -> gamma_mem E S M -> In b bases -> validb E b off = true ->
  craw E M b off k v -> gamma_cell (read_raw E S bases off k) v.
Proof.
  intros E S M bases b off k v HS Hk HM Hin Hv Hr. unfold read_raw.
  destruct v as [| z].
  - inversion Hr as [Hvol Hm |]; subst.
    assert (Hc : cread E M b off k (RUB a_init)) by (apply CR_uninit; auto).
    pose proof (read_bases_uninit E S M bases off k b HM Hin Hc) as Hu.
    destruct (read_bases E S bases off k) as [[v u] vo]. simpl in *. rewrite Hm. exact Hu.
  - assert (Hc : cread E M b off k (RVal z)).
    { inversion Hr; subst; [apply CR_init; auto | apply CR_volatile; auto]. }
    destruct (read_bases_sound E S M bases off k b z HS Hk HM Hin Hc) as [t [Ht Hg]].
    destruct (read_bases E S bases off k) as [[v u] vo]. simpl in *. exists t. auto.
Qed.

Inductive cassign (E : venv) (M : cmem) (lv : lval) (e : expr) (copy : bool) : cmem -> Prop :=
| CA_assign : forall b z,
    copy_source copy lv e = None -> cloc E M lv b -> ceval E M e (RVal z) ->
    cassign E M lv e copy (cstore M b (lv_off lv) (CInt (bf_trunc lv z)))
| CA_copy : forall rlv b b' v,
    copy_source copy lv e = Some rlv -> cloc E M lv b -> cloc E M rlv b' ->
    craw E M b' (lv_off rlv) (lv_kind rlv) v ->
    cassign E M lv e copy (cstore M b (lv_off lv) v).

Definition assign (E : venv) (S : amem) (lv : lval) (e : expr) (copy : bool)
  : IvalSpec.or_bottom amem * list alarm :=
  let '(V0, ob, al0) := lvaluate E S [] lv in
  match ob with
  | None => (IvalSpec.Bottom, al0)
  | Some bases =>
    match copy_source copy lv e with
    | Some rlv =>
      let '(_, orb, al1) := lvaluate E S V0 rlv in
      match orb with
      | None => (IvalSpec.Bottom, al0 ++ al1)
      | Some rbases =>
        (IvalSpec.Value (write_cell S bases (lv_off lv)
                           (read_raw E S rbases (lv_off rlv) (lv_kind rlv))), al0 ++ al1)
      end
    | None =>
      let '(V1, r) := fwd E S V0 e in
      match fr_val r with
      | IvalSpec.Bottom => (IvalSpec.Bottom, al0 ++ fr_alarms r)
      | IvalSpec.Value v =>
        (IvalSpec.Value (write_cell (update E V1 S) bases (lv_off lv)
                           (mk_acell (Some (bf_abs lv v)) false)), al0 ++ fr_alarms r)
      end
    end
  end.

Lemma copy_source_wf : forall copy lv e rlv,
  copy_source copy lv e = Some rlv -> wf_expr e -> wf_lval rlv.
Proof.
  intros copy lv e rlv H Hw. unfold copy_source in H.
  destruct copy; [| discriminate].
  destruct (lv_bf lv); [discriminate |].
  destruct e; try discriminate;
    destruct (ikind_eq_dec k (lv_kind lv)); inversion H; subst; exact Hw.
Qed.

Theorem assign_sound : forall E S M lv e copy M',
  wf_amem S -> gamma_mem E S M -> wf_lval lv -> wf_expr e ->
  cassign E M lv e copy M' ->
  exists S', fst (assign E S lv e copy) = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M'.
Proof.
  intros E S M lv e copy M' HS HM Hwl Hwe Hc. unfold assign.
  assert (Hk : wf_ik (lv_kind lv)).
  { unfold wf_lval, lval_expr in Hwl. destruct (lv_host lv); simpl in Hwl; tauto. }
  inversion Hc as [b z Hcs Hl Hz | rlv b b' v Hcs Hl Hl' Hr]; subst.
  - pose proof (lvaluate_sound E S M [] lv b HS HM Hwl (vsound_nil E M) Hl) as P.
    destruct (lvaluate E S [] lv) as [[V0 ob] al0]. destruct P as [HV0 [bases [-> Hin]]].
    rewrite Hcs.
    pose proof (fwd_sound E S M e V0 HS HM Hwe HV0) as [_ [_ Hval]].
    destruct (fwd E S V0 e) as [V1 r]. simpl in Hval.
    destruct (Hval z Hz) as [HV1 [v [rc [Hv [Hg [Hw _]]]]]]. rewrite Hv. simpl.
    destruct (update_sound E M V1 S HV1 HS HM) as [W G].
    eexists. split; [reflexivity |]. split.
    + apply write_cell_wf; [exact W |]. unfold wf_cell; simpl. apply bf_abs_wf; exact Hw.
    + apply write_cell_sound; auto.
      * unfold wf_cell; simpl. apply bf_abs_wf; exact Hw.
      * simpl. eexists. split; [reflexivity |]. apply bf_abs_sound; auto.
  - pose proof (lvaluate_sound E S M [] lv b HS HM Hwl (vsound_nil E M) Hl) as P.
    destruct (lvaluate E S [] lv) as [[V0 ob] al0]. destruct P as [HV0 [bases [-> Hin]]].
    rewrite Hcs.
    assert (Hwr : wf_lval rlv) by (eapply copy_source_wf; eauto).
    pose proof (lvaluate_sound E S M V0 rlv b' HS HM Hwr HV0 Hl') as P'.
    destruct (lvaluate E S V0 rlv) as [[V1 orb] al1]. destruct P' as [_ [rbases [-> Hin']]].
    simpl.
    assert (Hkr : wf_ik (lv_kind rlv)).
    { unfold wf_lval, lval_expr in Hwr. destruct (lv_host rlv); simpl in Hwr; tauto. }
    assert (Hvb : validb E b' (lv_off rlv) = true) by (inversion Hl'; assumption).
    eexists. split; [reflexivity |]. split.
    + apply write_cell_wf; [exact HS | apply read_raw_wf; auto].
    + apply write_cell_sound; auto.
      * apply read_raw_wf; auto.
      * eapply read_raw_sound; eauto.
Qed.

(** An undefined evaluation of the right expression of an [Assign] emits an
    alarm. *)
Theorem assign_alarms : forall E S M lv e copy b a,
  wf_amem S -> gamma_mem E S M -> wf_lval lv -> wf_expr e ->
  cloc E M lv b -> copy_source copy lv e = None -> ceval E M e (RUB a) ->
  snd (assign E S lv e copy) <> [].
Proof.
  intros E S M lv e copy b a HS HM Hwl Hwe Hl Hcs Ha. unfold assign.
  pose proof (lvaluate_sound E S M [] lv b HS HM Hwl (vsound_nil E M) Hl) as P.
  destruct (lvaluate E S [] lv) as [[V0 ob] al0]. destruct P as [HV0 [bases [-> _]]].
  rewrite Hcs.
  pose proof (fwd_sound E S M e V0 HS HM Hwe HV0) as [_ [Hal _]].
  destruct (fwd E S V0 e) as [V1 r]. simpl in Hal.
  destruct (fr_val r); simpl; apply app_ne_r; exact (Hal a Ha).
Qed.

(** ========================================================================= *)
(** Section 4: struct copy and [check_overlap]                                *)
(** ========================================================================= *)

(** The source cell [i] of a copy: the join of the candidate cells; a
    volatile source cell may hold anything. *)
Fixpoint src_cell (E : venv) (S : amem) (sbases : list Z) (o : Z) : acell :=
  match sbases with
  | [] => mk_acell None false
  | b :: r =>
    join_cell (if is_volb E b then mk_acell (Some IvalSpec.top) true else S b o)
              (src_cell E S r o)
  end.

Lemma src_cell_wf : forall E S sbases o, wf_amem S -> wf_cell (src_cell E S sbases o).
Proof.
  intros E S sbases o HS. induction sbases as [| b r IH]; simpl; [exact I |].
  apply join_cell_wf; [| exact IH].
  destruct (is_volb E b); [apply IvalSpec.top_wf | apply HS].
Qed.

Lemma src_cell_sound : forall E S M sbases b o v,
  wf_amem S -> gamma_mem E S M -> In b sbases -> validb E b o = true ->
  (is_volb E b = false -> v = M b o) ->
  gamma_cell (src_cell E S sbases o) v.
Proof.
  intros E S M sbases b o v HS HM. induction sbases as [| b0 r IH]; simpl; intros Hin Hv Hval;
    [destruct Hin |].
  assert (W0 : wf_cell (if is_volb E b0 then mk_acell (Some IvalSpec.top) true else S b0 o))
    by (destruct (is_volb E b0); [apply IvalSpec.top_wf | apply HS]).
  destruct Hin as [-> | Hin].
  - apply join_cell_sound_l; [exact W0 | apply src_cell_wf; exact HS |].
    destruct (is_volb E b) eqn:Hvol.
    + destruct v as [| z]; simpl; [reflexivity |]. eexists; split; [reflexivity | apply IvalSpec.top_sound].
    + rewrite (Hval eq_refl). apply HM; auto.
  - apply join_cell_sound_r; [exact W0 | apply src_cell_wf; exact HS | apply IH; auto].
Qed.

Definition in_window (doff n o : Z) : bool := (doff <=? o) && (o <? doff + n).

(** Copy of the [n] cells [soff ..] of a source base into [doff ..] of a
    destination base (exact when there is one destination base). *)
Definition copy_cells (E : venv) (S : amem) (dbases sbases : list Z) (doff soff n : Z) : amem :=
  fun b o =>
    if in_window doff n o && existsb (Z.eqb b) dbases then
      let c := src_cell E S sbases (soff + (o - doff)) in
      match dbases with
      | [_] => c
      | _ => join_cell (S b o) c
      end
    else S b o.

(** [check_overlap]: a partial overlap of the source and destination of a
    copy may occur. *)
Definition overlap_alarm (dbases sbases : list Z) (doff soff n : Z) : list alarm :=
  if existsb (fun b => existsb (Z.eqb b) dbases) sbases && negb (Z.eqb doff soff) &&
     (Z.abs (doff - soff) <? n)
  then [AOverlap] else [].

(** Concrete struct copy: [n] cells read from the source before any write.
    Volatile source cells are havocked (any value). *)
Definition ccopy_rel (E : venv) (M : cmem) (bd doff bs soff n : Z) (M' : cmem) : Prop :=
  forall b o,
    (b = bd /\ doff <= o < doff + n ->
       (is_volb E bs = false -> M' b o = M bs (soff + (o - doff)))) /\
    (~ (b = bd /\ doff <= o < doff + n) -> M' b o = M b o).

(** C99 6.5.16.1p3: a copy between partially overlapping objects is
    undefined. *)
Definition c_overlap (bd doff bs soff n : Z) : Prop :=
  bd = bs /\ doff <> soff /\ Z.abs (doff - soff) < n.

Definition copy_struct (E : venv) (S : amem) (dst src : lhost) (doff soff n : Z)
  : IvalSpec.or_bottom amem * list alarm :=
  let ldst := mk_lv dst doff k_int None in
  let lsrc := mk_lv src soff k_int None in
  let '(V0, odb, al0) := lvaluate E S [] ldst in
  let '(_, osb, al1) := lvaluate E S V0 lsrc in
  match odb, osb with
  | Some dbases, Some sbases =>
    (IvalSpec.Value (copy_cells E S dbases sbases doff soff n),
     al0 ++ al1 ++ overlap_alarm dbases sbases doff soff n)
  | _, _ => (IvalSpec.Bottom, al0 ++ al1)
  end.

Theorem copy_struct_sound : forall E S M dst src doff soff n bd bs M',
  wf_amem S -> gamma_mem E S M ->
  wf_lval (mk_lv dst doff k_int None) -> wf_lval (mk_lv src soff k_int None) ->
  cloc E M (mk_lv dst doff k_int None) bd -> cloc E M (mk_lv src soff k_int None) bs ->
  (forall i, 0 <= i < n -> validb E bs (soff + i) = true) ->
  ccopy_rel E M bd doff bs soff n M' ->
  exists S', fst (copy_struct E S dst src doff soff n) = IvalSpec.Value S' /\
             wf_amem S' /\ gamma_mem E S' M' /\
             (c_overlap bd doff bs soff n -> In AOverlap (snd (copy_struct E S dst src doff soff n))).
Proof.
  intros E S M dst src doff soff n bd bs M' HS HM Hwd Hws Hld Hls Hvs Hrel.
  unfold copy_struct.
  pose proof (lvaluate_sound E S M [] _ bd HS HM Hwd (vsound_nil E M) Hld) as P.
  destruct (lvaluate E S [] (mk_lv dst doff k_int None)) as [[V0 odb] al0].
  destruct P as [HV0 [dbases [-> Hind]]].
  pose proof (lvaluate_sound E S M V0 _ bs HS HM Hws HV0 Hls) as P'.
  destruct (lvaluate E S V0 (mk_lv src soff k_int None)) as [[V1 osb] al1].
  destruct P' as [_ [sbases [-> Hins]]].
  eexists. split; [reflexivity |]. split; [| split].
  - intros b o. unfold copy_cells.
    destruct (in_window doff n o && existsb (Z.eqb b) dbases); [| apply HS].
    destruct dbases as [| d [| d' ds]]; try apply join_cell_wf; try apply HS; apply src_cell_wf; exact HS.
  - intros b o Hv Hvol. unfold copy_cells.
    destruct (Hrel b o) as [Hin Hout].
    destruct (Z.eq_dec b bd) as [-> | Hb]; [destruct (in_window doff n o) eqn:Hw |].
    + (* inside the destination window *)
      assert (Hwin : doff <= o < doff + n)
        by (unfold in_window in Hw; apply andb_true_iff in Hw; destruct Hw as [H1 H2];
            apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia).
      assert (He : existsb (Z.eqb bd) dbases = true)
        by (apply existsb_exists; exists bd; split; [exact Hind | apply Z.eqb_refl]).
      rewrite He. simpl.
      assert (Hvi : validb E bs (soff + (o - doff)) = true) by (apply Hvs; lia).
      assert (Hc : gamma_cell (src_cell E S sbases (soff + (o - doff))) (M' bd o)).
      { eapply src_cell_sound; [exact HS | exact HM | exact Hins | exact Hvi |].
        intros Hvb. apply Hin; [split; [reflexivity | lia] | exact Hvb]. }
      destruct dbases as [| d [| d' ds]]; [destruct Hind | exact Hc |].
      apply join_cell_sound_r; [apply HS | apply src_cell_wf; exact HS | exact Hc].
    + assert (Hnwin : ~ (bd = bd /\ doff <= o < doff + n)).
      { intros [_ [H1 H2]]. unfold in_window in Hw.
        rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.ltb_lt _ _) H2) in Hw. discriminate. }
      rewrite (Hout Hnwin). simpl. apply HM; auto.
    + rewrite (Hout ltac:(lia)).
      destruct (in_window doff n o && existsb (Z.eqb b) dbases) eqn:Hw; [| apply HM; auto].
      destruct dbases as [| d [| d' ds]]; simpl in Hw.
      * rewrite andb_false_r in Hw. discriminate.
      * apply andb_true_iff in Hw. destruct Hw as [_ Hw]. rewrite orb_false_r in Hw.
        apply Z.eqb_eq in Hw. subst d. destruct Hind as [-> | []]. congruence.
      * apply join_cell_sound_l; [apply HS | apply src_cell_wf; exact HS | apply HM; auto].
  - intros [Heq [Hne Hlt]]. subst bs. simpl.
    unfold overlap_alarm.
    assert (Hx : existsb (fun b => existsb (Z.eqb b) dbases) sbases = true).
    { apply existsb_exists. exists bd. split; [exact Hins |].
      apply existsb_exists. exists bd. split; [exact Hind | apply Z.eqb_refl]. }
    rewrite Hx. rewrite (proj2 (Z.eqb_neq doff soff) Hne). simpl.
    rewrite (proj2 (Z.ltb_lt _ _) Hlt).
    apply in_or_app. right. apply in_or_app. right. left. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 5: switch                                                         *)
(** ========================================================================= *)

(** C99 6.8.4.2p5: each case label is converted to the promoted type of the
    controlling expression. *)
Definition case_conv (k : ikind) (c : Z) : Z := wrap k c.

Definition case_guard (e : expr) (c : Z) (r : IvalSpec.relation) : expr :=
  EBinop (BCmp r) e (EConst (case_conv (ekind e) c) (ekind e)) k_int.

Definition switch_cases (E : venv) (S : amem) (e : expr) (cases : list Z)
  : list (IvalSpec.or_bottom amem) :=
  map (fun c => fst (reduce E S (case_guard e c IvalSpec.Eq) true)) cases.

Definition switch_default (E : venv) (S : amem) (e : expr) (cases : list Z)
  : IvalSpec.or_bottom amem :=
  fold_left (fun acc c =>
               match acc with
               | IvalSpec.Bottom => IvalSpec.Bottom
               | IvalSpec.Value S' => fst (reduce E S' (case_guard e c IvalSpec.Ne) true)
               end) cases (IvalSpec.Value S).

Lemma case_guard_run : forall E M e c r z,
  ceval E M e (RVal z) ->
  ceval E M (case_guard e c r) (RVal (if eval_relb r z (case_conv (ekind e) c) then 1 else 0)).
Proof.
  intros E M e c r z Hz. unfold case_guard.
  change (RVal (if eval_relb r z (case_conv (ekind e) c) then 1 else 0))
    with (sem_binop (BCmp r) k_int z (case_conv (ekind e) c)).
  apply CE_binop; [exact Hz | constructor].
Qed.

Lemma case_guard_wf : forall e c r, wf_expr e -> wf_expr (case_guard e c r).
Proof.
  intros e c r H. unfold case_guard. simpl. split; [exact k_int_wf |].
  split; [exact H | exact (wf_expr_kind e H)].
Qed.

(** The state of the case whose converted label equals the value of the
    controlling expression keeps the concrete state. *)
Theorem switch_case_sound : forall E S M e cases i c z,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> ceval E M e (RVal z) ->
  nth_error cases i = Some c -> z = case_conv (ekind e) c ->
  exists S', nth_error (switch_cases E S e cases) i = Some (IvalSpec.Value S') /\
             wf_amem S' /\ gamma_mem E S' M.
Proof.
  intros E S M e cases i c z HS HM Hw Hz Hi Hc. unfold switch_cases.
  rewrite nth_error_map, Hi. simpl.
  destruct (reduce_sound E S M (case_guard e c IvalSpec.Eq) true 1 HS HM (case_guard_wf e c _ Hw))
    as [S' [H1 [W G]]].
  - pose proof (case_guard_run E M e c IvalSpec.Eq z Hz) as R. simpl in R.
    rewrite <- Hc, Z.eqb_refl in R. exact R.
  - simpl. lia.
  - exists S'. rewrite H1. auto.
Qed.

(** When no converted label matches, the default state keeps the concrete
    state. *)
Theorem switch_default_sound : forall E S M e cases z,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> ceval E M e (RVal z) ->
  (forall c, In c cases -> z <> case_conv (ekind e) c) ->
  exists S', switch_default E S e cases = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M.
Proof.
  intros E S M e cases z HS HM Hw Hz Hnone. unfold switch_default.
  revert S HS HM. induction cases as [| c cs IH]; intros S HS HM; simpl; [exists S; auto |].
  destruct (reduce_sound E S M (case_guard e c IvalSpec.Ne) true 1 HS HM (case_guard_wf e c _ Hw))
    as [S' [H1 [W G]]].
  - pose proof (case_guard_run E M e c IvalSpec.Ne z Hz) as R. simpl in R.
    rewrite (proj2 (Z.eqb_neq _ _) (Hnone c (or_introl eq_refl))) in R. exact R.
  - simpl. lia.
  - rewrite H1. apply IH; auto. intros c' Hc'. apply Hnone. right; exact Hc'.
Qed.

(** ========================================================================= *)
(** Section 6: calls                                                          *)
(** ========================================================================= *)

(** A callee: the bases of its formals (one cell each), of its return
    variable, the bases it may write ([Backward_formals.written_formals]
    together with the written locations), and its abstract summary. *)
Record callee : Type := mk_callee {
  cl_formals : list Z;
  cl_ret : Z;
  cl_written : list Z;
  cl_body : amem -> IvalSpec.or_bottom amem
}.

(** Soundness of a callee summary against a concrete body relation, and
    completeness of its written set. *)
Definition callee_sound (E : venv) (f : callee) (cbody : cmem -> cmem -> Prop) : Prop :=
  (forall S M M', wf_amem S -> gamma_mem E S M -> cbody M M' ->
     exists S', cl_body f S = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M') /\
  (forall M M' b o, cbody M M' -> ~ In b (cl_written f) -> M' b o = M b o).

(** Evaluation of the actual arguments ([compute_actuals], by [Assign]). *)
Fixpoint eval_args (E : venv) (S : amem) (args : list expr)
  : IvalSpec.or_bottom (list itv) * list alarm :=
  match args with
  | [] => (IvalSpec.Value [], [])
  | a :: r =>
    let '(_, ra) := fwd E S [] a in
    let '(ov, al) := eval_args E S r in
    match fr_val ra, ov with
    | IvalSpec.Value v, IvalSpec.Value vs => (IvalSpec.Value (v :: vs), fr_alarms ra ++ al)
    | _, _ => (IvalSpec.Bottom, fr_alarms ra ++ al)
    end
  end.

Fixpoint bind_formals (S : amem) (formals : list Z) (vals : list itv) : amem :=
  match formals, vals with
  | f :: fs, v :: vs => bind_formals (astore S f 0 (mk_acell (Some v) false)) fs vs
  | _, _ => S
  end.

(** [gather_reduced_arguments] / [reduce_arguments]: an actual [x] (a
    non-volatile variable) whose formal [f] and itself are not written by
    the callee is reduced by the final value of [f]. *)
Definition reduce_one_arg (E : venv) (written formals : list Z) (S : amem) (fa : Z * expr) : amem :=
  let '(f, a) := fa in
  match a with
  | EVar x 0 _ =>
    if existsb (Z.eqb f) written || existsb (Z.eqb x) written || existsb (Z.eqb x) formals ||
       is_volb E x || negb (validb E x 0)
    then S
    else
      match S f 0, S x 0 with
      | mk_acell (Some t) false, mk_acell (Some tx) ux =>
        match IvalLattice.narrow tx t with
        | IvalSpec.Value t' => astore S x 0 (mk_acell (Some t') ux)
        | IvalSpec.Bottom => S
        end
      | _, _ => S
      end
  | _ => S
  end.

Definition reduce_args (E : venv) (f : callee) (args : list expr) (S : amem) : amem :=
  fold_left (reduce_one_arg E (cl_written f) (cl_formals f)) (combine (cl_formals f) args) S.

Definition call (E : venv) (S : amem) (f : callee) (args : list expr) (ret : option lval)
  : IvalSpec.or_bottom amem * list alarm :=
  let '(ovs, al) := eval_args E S args in
  match ovs with
  | IvalSpec.Bottom => (IvalSpec.Bottom, al)
  | IvalSpec.Value vs =>
    match cl_body f (bind_formals S (cl_formals f) vs) with
    | IvalSpec.Bottom => (IvalSpec.Bottom, al)
    | IvalSpec.Value S2 =>
      let S3 := reduce_args E f args S2 in
      match ret with
      | None => (IvalSpec.Value S3, al)
      | Some lv =>
        (* [treat_return]: [assign_ret] copies the return variable *)
        let '(_, ob, al2) := lvaluate E S3 [] lv in
        match ob with
        | None => (IvalSpec.Bottom, al ++ al2)
        | Some bases =>
          (IvalSpec.Value (write_cell S3 bases (lv_off lv) (S3 (cl_ret f) 0)), al ++ al2)
        end
      end
    end
  end.

(** Concrete call. *)
Fixpoint cbind (M : cmem) (formals : list Z) (vals : list Z) : cmem :=
  match formals, vals with
  | f :: fs, v :: vs => cbind (cstore M f 0 (CInt v)) fs vs
  | _, _ => M
  end.

Inductive cargs (E : venv) (M : cmem) : list expr -> list Z -> Prop :=
| CArgs_nil : cargs E M [] []
| CArgs_cons : forall a r z zs, ceval E M a (RVal z) -> cargs E M r zs -> cargs E M (a :: r) (z :: zs).

Inductive ccall (E : venv) (cbody : cmem -> cmem -> Prop) (M : cmem) (f : callee)
  (args : list expr) : option lval -> cmem -> Prop :=
| CC_noret : forall zs M2,
    cargs E M args zs -> cbody (cbind M (cl_formals f) zs) M2 ->
    ccall E cbody M f args None M2
| CC_ret : forall zs M2 lv b,
    cargs E M args zs -> cbody (cbind M (cl_formals f) zs) M2 ->
    cloc E M2 lv b ->
    ccall E cbody M f args (Some lv) (cstore M2 b (lv_off lv) (M2 (cl_ret f) 0)).

(** Static well-formedness of a call site: the formals are distinct valid
    non-volatile one-cell bases, one per argument; the return variable is
    a valid non-volatile cell. *)
Definition wf_call (E : venv) (f : callee) (args : list expr) : Prop :=
  NoDup (cl_formals f) /\ length (cl_formals f) = length args /\
  (forall x, In x (cl_formals f) -> validb E x 0 = true /\ is_volb E x = false) /\
  validb E (cl_ret f) 0 = true /\ is_volb E (cl_ret f) = false /\
  Forall wf_expr args.

Lemma eval_args_sound : forall E S M args zs,
  wf_amem S -> gamma_mem E S M -> Forall wf_expr args -> cargs E M args zs ->
  exists vs, fst (eval_args E S args) = IvalSpec.Value vs /\ Forall2 (fun v z => IvalSpec.wf v /\ IvalSpec.gamma v z) vs zs.
Proof.
  intros E S M args zs HS HM Hw Hc. induction Hc as [| a r z zs Ha Hr IH]; simpl.
  - exists []. split; [reflexivity | constructor].
  - inversion Hw as [| ? ? Wa Wr]; subst.
    pose proof (fwd_sound E S M a [] HS HM Wa (vsound_nil E M)) as [_ [_ Hval]].
    destruct (fwd E S [] a) as [V ra]. simpl in Hval.
    destruct (Hval z Ha) as [_ [v [rc [Hv [Hg [Wv _]]]]]].
    destruct (IH Wr) as [vs [Hvs F]].
    destruct (eval_args E S r) as [ov al]. simpl in Hvs. subst ov. rewrite Hv.
    exists (v :: vs). split; [reflexivity | constructor; auto].
Qed.

Lemma bind_formals_sound : forall E S M formals vs zs,
  wf_amem S -> gamma_mem E S M -> Forall2 (fun v z => IvalSpec.wf v /\ IvalSpec.gamma v z) vs zs ->
  wf_amem (bind_formals S formals vs) /\ gamma_mem E (bind_formals S formals vs) (cbind M formals zs).
Proof.
  intros E S M formals. revert S M. induction formals as [| f fs IH]; intros S M vs zs HS HM F; simpl.
  - destruct vs; auto.
  - inversion F as [| v z vs' zs' [Wv Gv] F']; subst; [auto |].
    apply IH; [apply astore_wf; auto | | exact F'].
    apply astore_sound; [exact HM |]. eexists; split; [reflexivity | exact Gv].
Qed.

Lemma cbind_other : forall formals M zs b o, ~ In b formals -> cbind M formals zs b o = M b o.
Proof.
  induction formals as [| f fs IH]; intros M zs b o Hn; simpl; [destruct zs; reflexivity |].
  destruct zs as [| z zs]; [reflexivity |].
  rewrite IH by (intros H; apply Hn; right; exact H).
  unfold cstore. destruct (Z.eqb_spec b f) as [-> | Hne]; [exfalso; apply Hn; left; reflexivity |].
  reflexivity.
Qed.

Lemma cbind_nth : forall formals M zs i f z,
  NoDup formals -> nth_error formals i = Some f -> nth_error zs i = Some z ->
  cbind M formals zs f 0 = CInt z.
Proof.
  induction formals as [| f0 fs IH]; intros M zs i f z Hnd Hf Hz; [destruct i; discriminate |].
  destruct zs as [| z0 zs]; [destruct i; discriminate |].
  inversion Hnd as [| ? ? Hnin Hnd']; subst. simpl.
  destruct i as [| i]; simpl in Hf, Hz.
  - inversion Hf; inversion Hz; subst. rewrite cbind_other by exact Hnin.
    unfold cstore. rewrite !Z.eqb_refl. reflexivity.
  - apply (IH _ zs i f z Hnd' Hf Hz).
Qed.

Lemma cargs_nth : forall E M args zs i a, cargs E M args zs -> nth_error args i = Some a ->
  exists z, nth_error zs i = Some z /\ ceval E M a (RVal z).
Proof.
  intros E M args zs i a Hc. revert i. induction Hc as [| a0 r z zs Ha Hr IH]; intros i Hi;
    [destruct i; discriminate |].
  destruct i as [| i]; simpl in Hi.
  - inversion Hi; subst. exists z. auto.
  - apply IH; exact Hi.
Qed.

(** One step of the argument reduction keeps a concrete post-state in which
    the formal and the actual still hold the same value. *)
Lemma reduce_one_arg_sound : forall E written formals S M2 f a,
  wf_amem S -> gamma_mem E S M2 ->
  (forall x k, a = EVar x 0 k -> ~ In f written -> ~ In x written -> ~ In x formals ->
     is_volb E x = false -> validb E x 0 = true ->
     M2 x 0 = M2 f 0 /\ validb E f 0 = true /\ is_volb E f = false) ->
  wf_amem (reduce_one_arg E written formals S (f, a)) /\
  gamma_mem E (reduce_one_arg E written formals S (f, a)) M2.
Proof.
  intros E written formals S M2 f a HS HM Hrel. unfold reduce_one_arg.
  destruct a as [c k | x off k | p off k | op e k | op e1 e2 k | k e]; try (split; assumption).
  destruct off as [| po | no]; try (split; assumption).
  destruct (existsb (Z.eqb f) written || existsb (Z.eqb x) written || existsb (Z.eqb x) formals ||
            is_volb E x || negb (validb E x 0)) eqn:Hc; [split; assumption |].
  repeat rewrite orb_false_iff in Hc.
  destruct Hc as [[[[Hf Hx] Hxf] Hvol] Hval]. apply negb_false_iff in Hval.
  assert (Nin : forall y l, existsb (Z.eqb y) l = false -> ~ In y l).
  { intros y l H Hin. assert (existsb (Z.eqb y) l = true)
      by (apply existsb_exists; exists y; split; [exact Hin | apply Z.eqb_refl]). congruence. }
  destruct (Hrel x k eq_refl (Nin _ _ Hf) (Nin _ _ Hx) (Nin _ _ Hxf) Hvol Hval) as [Heq [Hvf Hvolf]].
  destruct (S f 0) as [[t|] [|]] eqn:Hsf; try (split; assumption).
  destruct (S x 0) as [[tx|] ux] eqn:Hsx; try (split; assumption).
  destruct (IvalLattice.narrow tx t) as [|t'] eqn:Hn; [split; assumption |].
  assert (Wt : IvalSpec.wf t) by (pose proof (HS f 0) as W; unfold wf_cell in W; rewrite Hsf in W; exact W).
  assert (Wtx : IvalSpec.wf tx) by (pose proof (HS x 0) as W; unfold wf_cell in W; rewrite Hsx in W; exact W).
  split.
  - apply astore_wf; [exact HS |]. unfold wf_cell; simpl.
    eapply IvalLattice.narrow_wf; [exact Wtx | exact Wt | exact Hn].
  - intros b o Hv Hvb. unfold astore.
    destruct (Z.eqb_spec b x) as [-> | Hne]; destruct (Z.eqb_spec o 0) as [-> | Hne']; simpl;
      try (apply HM; assumption).
    pose proof (HM f 0 Hvf Hvolf) as Gf. rewrite Hsf, <- Heq in Gf.
    destruct (M2 x 0) as [| z] eqn:Hmx; [simpl in Gf; discriminate |].
    destruct Gf as [t1 [Ht1 G1]]. inversion Ht1; subst t1.
    pose proof (HM x 0 Hval Hvol) as Gx. rewrite Hsx, Hmx in Gx.
    destruct Gx as [t0 [Ht0 Gz]]. inversion Ht0; subst t0.
    destruct (IvalLattice.narrow_sound tx t Wtx Wt z Gz G1) as [t'' [Hn' G'']].
    rewrite Hn in Hn'. inversion Hn'; subst. simpl. eexists; split; [reflexivity | exact G''].
Qed.

Lemma reduce_fold_sound : forall E written formals M2 l S,
  wf_amem S -> gamma_mem E S M2 ->
  (forall f a, In (f, a) l ->
     forall x k, a = EVar x 0 k -> ~ In f written -> ~ In x written -> ~ In x formals ->
     is_volb E x = false -> validb E x 0 = true ->
     M2 x 0 = M2 f 0 /\ validb E f 0 = true /\ is_volb E f = false) ->
  wf_amem (fold_left (reduce_one_arg E written formals) l S) /\
  gamma_mem E (fold_left (reduce_one_arg E written formals) l S) M2.
Proof.
  intros E written formals M2 l. induction l as [| [f a] l IH]; intros S HS HM Hl; simpl; [auto |].
  destruct (reduce_one_arg_sound E written formals S M2 f a HS HM (Hl f a (or_introl eq_refl)))
    as [W G].
  apply IH; auto. intros f' a' Hin. apply Hl. right; exact Hin.
Qed.

Lemma in_combine_nth : forall {A B} (l1 : list A) (l2 : list B) x y,
  In (x, y) (combine l1 l2) -> exists i, nth_error l1 i = Some x /\ nth_error l2 i = Some y.
Proof.
  intros A B l1. induction l1 as [| a l1 IH]; intros l2 x y H; [destruct H |].
  destruct l2 as [| b l2]; [destruct H |]. simpl in H. destruct H as [H | H].
  - inversion H; subst. exists 0%nat. auto.
  - destruct (IH l2 x y H) as [i [H1 H2]]. exists (S i). auto.
Qed.

Lemma nth_error_in : forall {A} (l : list A) i x, nth_error l i = Some x -> In x l.
Proof. intros A l i x H. eapply nth_error_In; eauto. Qed.

(** No concrete post-state of a call is dropped, including after the
    back-propagation of the formals' final values to the actual
    arguments.  The hypothesis [callee_sound] requires the written set to
    contain every base the body writes: [Backward_formals.written_formals]
    breaks it for formals written by [asm] (issue #112). *)
Theorem call_sound : forall E S M f cbody args ret M',
  wf_amem S -> gamma_mem E S M -> wf_call E f args -> callee_sound E f cbody ->
  (forall lv, ret = Some lv -> wf_lval lv) ->
  ccall E cbody M f args ret M' ->
  exists S', fst (call E S f args ret) = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M'.
Proof.
  intros E S M f cbody args ret M' HS HM Hwc [Hbody Hframe] Hwr Hc.
  destruct Hwc as [Hnd [Hlen [Hform [Hretv [Hretvol Hwa]]]]].
  assert (Common : forall zs M2, cargs E M args zs -> cbody (cbind M (cl_formals f) zs) M2 ->
            exists S3, (forall (cont : amem -> list alarm -> IvalSpec.or_bottom amem * list alarm), (let '(ovs, al) := eval_args E S args in
                 match ovs with
                 | IvalSpec.Bottom => (IvalSpec.Bottom, al)
                 | IvalSpec.Value vs =>
                   match cl_body f (bind_formals S (cl_formals f) vs) with
                   | IvalSpec.Bottom => (IvalSpec.Bottom, al)
                   | IvalSpec.Value S2 => cont (reduce_args E f args S2) al
                   end
                 end) = cont S3 (snd (eval_args E S args))) /\
              wf_amem S3 /\ gamma_mem E S3 M2).
  { intros zs M2 Hargs Hb.
    destruct (eval_args_sound E S M args zs HS HM Hwa Hargs) as [vs [Hvs F]].
    destruct (bind_formals_sound E S M (cl_formals f) vs zs HS HM F) as [W1 G1].
    destruct (Hbody _ _ _ W1 G1 Hb) as [S2 [HS2 [W2 G2]]].
    destruct (reduce_fold_sound E (cl_written f) (cl_formals f) M2
                (combine (cl_formals f) args) S2 W2 G2) as [W3 G3].
    - intros fo a Hin x k -> Hfw Hxw Hxf Hxvol Hxv.
      destruct (in_combine_nth _ _ _ _ Hin) as [i [Hfi Hai]].
      destruct (cargs_nth E M args zs i _ Hargs Hai) as [z [Hzi Hrun]].
      assert (Hmx : M x 0 = CInt z).
      { inversion Hrun as [| ? ? ? ? Hrd | | | | | | | | |]; subst.
        inversion Hrd; subst; congruence. }
      assert (Hfo : cbind M (cl_formals f) zs fo 0 = CInt z) by (eapply cbind_nth; eauto).
      rewrite (Hframe _ _ x 0 Hb Hxw), (Hframe _ _ fo 0 Hb Hfw), Hfo.
      rewrite cbind_other by exact Hxf. split; [exact Hmx |].
      apply Hform. eapply nth_error_in; eauto.
    - exists (reduce_args E f args S2). split; [| auto].
      intros cont. destruct (eval_args E S args) as [ovs al]. simpl in Hvs. subst ovs.
      rewrite HS2. reflexivity. }
  unfold call. inversion Hc as [zs M2 Hargs Hb | zs M2 lv b Hargs Hb Hl]; subst.
  - destruct (Common zs M' Hargs Hb) as [S3 [Heq [W3 G3]]].
    rewrite (Heq (fun S3 al => (IvalSpec.Value S3, al))). exists S3. auto.
  - destruct (Common zs M2 Hargs Hb) as [S3 [Heq [W3 G3]]].
    rewrite (Heq (fun S3 al =>
               let '(_, ob, al2) := lvaluate E S3 [] lv in
               match ob with
               | None => (IvalSpec.Bottom, al ++ al2)
               | Some bases =>
                 (IvalSpec.Value (write_cell S3 bases (lv_off lv) (S3 (cl_ret f) 0)), al ++ al2)
               end)).
    pose proof (lvaluate_sound E S3 M2 [] lv b W3 G3 (Hwr lv eq_refl) (vsound_nil E M2) Hl) as P.
    destruct (lvaluate E S3 [] lv) as [[V0 ob] al2]. destruct P as [_ [bases [-> Hin]]].
    eexists. split; [reflexivity |]. split.
    + apply write_cell_wf; [exact W3 | apply W3].
    + apply write_cell_sound; auto.
Qed.
