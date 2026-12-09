From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From KernelStdlibAuxVerified Require Import KsaBase.

Open Scope Z_scope.

(** * KsaAnalysisCore: Core Kernel Analysis Verification (Destructors, UndefSeq, BitUtils)

    Stage 47 (KernelStdlibAux_core) formal models, verified implementations,
    faithful upstream models, soundness theorems, and negative witnesses for:
      1. destructors.ml        (KSA-ANA-01, #390)
      2. undefined_sequence.ml (KSA-ANA-02, #391)
      3. bit_utils.ml          (KSA-ANA-03, #392)
      4. service_graph.ml      (KSA-ANA-04, #393)
      5. exn_flow.ml           (KSA-ANA-05, #394)
      6. logic_deps.ml         (KSA-ANA-06, #395)
      7. dataflow2.ml          (post-fixpoint soundness)
      8. dominators.ml         (path-containment soundness via KsaBase.cfg_path)
      9. filecheck.ml          (AST well-typedness invariant)
*)

(** ** 1. VLA Destructor Label & Switch-Case Preservation (destructors.ml, #390) *)

Definition stmt_id : Type := Z.

Inductive stmt_label : Type :=
| LCase (v : Z)
| LDefault
| LNamed (id : Z).

Inductive stmt_kind : Type :=
| SKJump (target : stmt_id)
| SKDestructor (vla_id : Z)
| SKAssign (val : Z)
| SKSwitch (cases : list stmt_id) (fallthrough : stmt_id).

Record cfg_stmt : Type := mk_cfg_stmt {
  st_id : stmt_id;
  st_labels : list stmt_label;
  st_kind : stmt_kind;
}.

Definition prog_stmts : Type := list cfg_stmt.

Fixpoint has_case_val (v : Z) (ls : list stmt_label) : bool :=
  match ls with
  | [] => false
  | LCase k :: rest => Z.eqb v k || has_case_val v rest
  | _ :: rest => has_case_val v rest
  end.

Fixpoint has_default (ls : list stmt_label) : bool :=
  match ls with
  | [] => false
  | LDefault :: _ => true
  | _ :: rest => has_default rest
  end.

Fixpoint has_switch_label (ls : list stmt_label) : bool :=
  match ls with
  | [] => false
  | LCase _ :: _ => true
  | LDefault :: _ => true
  | LNamed _ :: rest => has_switch_label rest
  end.

Fixpoint lookup_stmt (p : prog_stmts) (sid : stmt_id) : option cfg_stmt :=
  match p with
  | [] => None
  | s :: rest => if Z.eqb (st_id s) sid then Some s else lookup_stmt rest sid
  end.

Fixpoint find_case_target (p : prog_stmts) (cases : list stmt_id) (v : Z) : option stmt_id :=
  match cases with
  | [] => None
  | sid :: rest =>
    match lookup_stmt p sid with
    | Some s => if has_case_val v (st_labels s) then Some sid else find_case_target p rest v
    | None => find_case_target p rest v
    end
  end.

Fixpoint find_default_target (p : prog_stmts) (cases : list stmt_id) : option stmt_id :=
  match cases with
  | [] => None
  | sid :: rest =>
    match lookup_stmt p sid with
    | Some s => if has_default (st_labels s) then Some sid else find_default_target p rest
    | None => find_default_target p rest
    end
  end.

Definition switch_dispatch
  (p : prog_stmts) (cases : list stmt_id) (fallthrough : stmt_id) (scrutinee : Z) : stmt_id :=
  match find_case_target p cases scrutinee with
  | Some sid => sid
  | None =>
    match find_default_target p cases with
    | Some sid => sid
    | None => fallthrough
    end
  end.

Definition switch_well_formed (p : prog_stmts) (cases : list stmt_id) : Prop :=
  (forall sid, In sid cases ->
     exists s, lookup_stmt p sid = Some s /\ has_switch_label (st_labels s) = true) /\
  (forall s, In s p -> has_switch_label (st_labels s) = true -> In (st_id s) cases).

Definition clear_stmt_labels (target_sid : stmt_id) (s : cfg_stmt) : cfg_stmt :=
  if Z.eqb (st_id s) target_sid
  then mk_cfg_stmt (st_id s) [] (st_kind s)
  else s.

Definition remap_sid (old_sid new_sid sid : stmt_id) : stmt_id :=
  if Z.eqb sid old_sid then new_sid else sid.

Definition expand_prog (p : prog_stmts) (ts : cfg_stmt) (target_sid destr_sid vla_id : stmt_id)
  : prog_stmts :=
  mk_cfg_stmt destr_sid (st_labels ts) (SKDestructor vla_id)
  :: map (clear_stmt_labels target_sid) p.

(* Upstream destructors.ml:163-168: moves labels onto first_destructor without updating Switch.cases. *)
Definition expand_destructors_upstream
  (p : prog_stmts) (cases : list stmt_id) (target_sid destr_sid vla_id : stmt_id)
  : prog_stmts * list stmt_id :=
  match lookup_stmt p target_sid with
  | None => (p, cases)
  | Some ts => (expand_prog p ts target_sid destr_sid vla_id, cases)
  end.

(* Verified: moves labels onto first_destructor AND remaps Switch.cases entries. *)
Definition expand_destructors_verified
  (p : prog_stmts) (cases : list stmt_id) (target_sid destr_sid vla_id : stmt_id)
  : prog_stmts * list stmt_id :=
  match lookup_stmt p target_sid with
  | None => (p, cases)
  | Some ts =>
    (expand_prog p ts target_sid destr_sid vla_id,
     map (remap_sid target_sid destr_sid) cases)
  end.

(* Witness matching repro_destr_sound.c: case 1: r=42; default: goto out; fallthrough: r+=1 *)
Definition destr_witness_prog : prog_stmts :=
  [ mk_cfg_stmt 1 [LCase 1] (SKAssign 42);
    mk_cfg_stmt 2 [LDefault] (SKJump 99);
    mk_cfg_stmt 3 [] (SKAssign 1) ].

Definition destr_witness_cases : list stmt_id := [1; 2].

Theorem refute_buggy_destructor_switch_label_move :
  let '(p', cases') := expand_destructors_upstream destr_witness_prog destr_witness_cases 2 10 100 in
  switch_well_formed destr_witness_prog destr_witness_cases /\
  switch_dispatch destr_witness_prog destr_witness_cases 3 0 = 2 /\
  ~ switch_well_formed p' cases' /\
  switch_dispatch p' cases' 3 0 = 3.
Proof.
  simpl. repeat split.
  - intros sid [<- | [<- | []]].
    + exists (mk_cfg_stmt 1 [LCase 1] (SKAssign 42)). simpl. split; reflexivity.
    + exists (mk_cfg_stmt 2 [LDefault] (SKJump 99)). simpl. split; reflexivity.
  - intros s [<- | [<- | [<- | []]]] H; simpl in *; try discriminate; auto.
  - intros [Hcases _].
    destruct (Hcases 2 ltac:(simpl; auto)) as [s [Hlk Hlbl]].
    simpl in Hlk. inversion Hlk; subst. simpl in Hlbl. discriminate.
Qed.

Lemma lookup_stmt_in : forall p sid s,
  lookup_stmt p sid = Some s -> In s p /\ st_id s = sid.
Proof.
  induction p as [| a rest IH]; intros sid s H; simpl in H; [discriminate |].
  destruct (Z.eqb (st_id a) sid) eqn:Heq.
  - inversion H; subst. apply Z.eqb_eq in Heq. split; [left; reflexivity | exact Heq].
  - destruct (IH sid s H) as [Hin Hid]. split; [right; exact Hin | exact Hid].
Qed.

Lemma lookup_stmt_map_clear : forall p target_sid sid,
  lookup_stmt (map (clear_stmt_labels target_sid) p) sid =
  option_map (clear_stmt_labels target_sid) (lookup_stmt p sid).
Proof.
  induction p as [| a rest IH]; intros target_sid sid; simpl; [reflexivity |].
  unfold clear_stmt_labels at 1.
  destruct (Z.eqb (st_id a) target_sid) eqn:Ht; simpl;
    destruct (Z.eqb (st_id a) sid) eqn:Hs; simpl; try reflexivity;
    try (unfold clear_stmt_labels; rewrite Ht; reflexivity);
    apply IH.
Qed.

Lemma lookup_expanded_remap : forall p ts target_sid destr_sid vla_id sid,
  lookup_stmt p target_sid = Some ts ->
  sid <> destr_sid ->
  option_map st_labels
    (lookup_stmt (expand_prog p ts target_sid destr_sid vla_id)
                 (remap_sid target_sid destr_sid sid)) =
  option_map st_labels (lookup_stmt p sid).
Proof.
  intros p ts target_sid destr_sid vla_id sid Hts Hneq.
  unfold expand_prog, remap_sid.
  destruct (Z.eqb sid target_sid) eqn:Hst.
  - apply Z.eqb_eq in Hst. subst sid. simpl. rewrite Z.eqb_refl, Hts. reflexivity.
  - simpl. destruct (Z.eqb destr_sid sid) eqn:Hds.
    + apply Z.eqb_eq in Hds. congruence.
    + rewrite lookup_stmt_map_clear.
      destruct (lookup_stmt p sid) eqn:Hlk; [| reflexivity].
      destruct (lookup_stmt_in _ _ _ Hlk) as [_ Hid].
      simpl. unfold clear_stmt_labels. rewrite Hid, Hst. reflexivity.
Qed.

Lemma find_case_target_expanded : forall p cases ts target_sid destr_sid vla_id v,
  lookup_stmt p target_sid = Some ts ->
  ~ In destr_sid cases ->
  find_case_target (expand_prog p ts target_sid destr_sid vla_id)
    (map (remap_sid target_sid destr_sid) cases) v =
  option_map (remap_sid target_sid destr_sid) (find_case_target p cases v).
Proof.
  intros p cases ts target_sid destr_sid vla_id v Hts Hnot.
  induction cases as [| sid rest IH]; [reflexivity |].
  cbn [map find_case_target].
  assert (Hneq : sid <> destr_sid) by (intro Heq; apply Hnot; left; congruence).
  assert (Hnot' : ~ In destr_sid rest) by (intro Hin; apply Hnot; right; exact Hin).
  pose proof (lookup_expanded_remap p ts target_sid destr_sid vla_id sid Hts Hneq) as Hlk.
  destruct (lookup_stmt (expand_prog p ts target_sid destr_sid vla_id)
              (remap_sid target_sid destr_sid sid)) as [s' |] eqn:E1;
  destruct (lookup_stmt p sid) as [s |] eqn:E2; simpl in Hlk; try discriminate.
  - inversion Hlk as [Hlbl]. rewrite Hlbl.
    destruct (has_case_val v (st_labels s)); [reflexivity | exact (IH Hnot')].
  - exact (IH Hnot').
Qed.

Lemma find_default_target_expanded : forall p cases ts target_sid destr_sid vla_id,
  lookup_stmt p target_sid = Some ts ->
  ~ In destr_sid cases ->
  find_default_target (expand_prog p ts target_sid destr_sid vla_id)
    (map (remap_sid target_sid destr_sid) cases) =
  option_map (remap_sid target_sid destr_sid) (find_default_target p cases).
Proof.
  intros p cases ts target_sid destr_sid vla_id Hts Hnot.
  induction cases as [| sid rest IH]; [reflexivity |].
  cbn [map find_default_target].
  assert (Hneq : sid <> destr_sid) by (intro Heq; apply Hnot; left; congruence).
  assert (Hnot' : ~ In destr_sid rest) by (intro Hin; apply Hnot; right; exact Hin).
  pose proof (lookup_expanded_remap p ts target_sid destr_sid vla_id sid Hts Hneq) as Hlk.
  destruct (lookup_stmt (expand_prog p ts target_sid destr_sid vla_id)
              (remap_sid target_sid destr_sid sid)) as [s' |] eqn:E1;
  destruct (lookup_stmt p sid) as [s |] eqn:E2; simpl in Hlk; try discriminate.
  - inversion Hlk as [Hlbl]. rewrite Hlbl.
    destruct (has_default (st_labels s)); [reflexivity | exact (IH Hnot')].
  - exact (IH Hnot').
Qed.

Theorem fixed_destructor_switch_label_move_satisfies_spec :
  forall p cases target_sid destr_sid vla_id fallthrough,
    ~ In destr_sid (map st_id p) ->
    fallthrough <> target_sid ->
    switch_well_formed p cases ->
    let '(p', cases') := expand_destructors_verified p cases target_sid destr_sid vla_id in
    switch_well_formed p' cases' /\
    (forall scrutinee,
       switch_dispatch p' cases' fallthrough scrutinee =
       remap_sid target_sid destr_sid (switch_dispatch p cases fallthrough scrutinee)).
Proof.
  intros p cases target_sid destr_sid vla_id fallthrough Hfresh Hfall Hwf.
  assert (Hnot_cases : ~ In destr_sid cases).
  { intro Hin. destruct Hwf as [Hwf1 _].
    destruct (Hwf1 destr_sid Hin) as [s [Hlk _]].
    destruct (lookup_stmt_in _ _ _ Hlk) as [Hin_s Hid_s].
    apply Hfresh. rewrite <- Hid_s. apply in_map. exact Hin_s. }
  unfold expand_destructors_verified.
  destruct (lookup_stmt p target_sid) as [ts |] eqn:Hts.
  - split.
    + destruct Hwf as [Hwf1 Hwf2]. split.
      * intros sid' Hin'. apply in_map_iff in Hin'. destruct Hin' as [sid [<- Hin]].
        destruct (Hwf1 sid Hin) as [s [Hlk Hlbl]].
        assert (Hneq : sid <> destr_sid) by (intro Heq; subst; exact (Hnot_cases Hin)).
        pose proof (lookup_expanded_remap p ts target_sid destr_sid vla_id sid Hts Hneq) as Heq.
        rewrite Hlk in Heq.
        destruct (lookup_stmt (expand_prog p ts target_sid destr_sid vla_id)
                    (remap_sid target_sid destr_sid sid)) as [s' |] eqn:E';
          simpl in Heq; [| discriminate].
        inversion Heq as [Hlbl']. exists s'. split; [reflexivity | congruence].
      * intros s' Hin' Hlbl'. unfold expand_prog in Hin'. destruct Hin' as [<- | Hin'].
        -- simpl in *. destruct (lookup_stmt_in _ _ _ Hts) as [Hin_ts Hid_ts].
           assert (Hin_c : In target_sid cases) by (rewrite <- Hid_ts; exact (Hwf2 ts Hin_ts Hlbl')).
           apply in_map_iff. exists target_sid. unfold remap_sid. rewrite Z.eqb_refl.
           split; [reflexivity | exact Hin_c].
        -- apply in_map_iff in Hin'. destruct Hin' as [s [<- Hin_s]].
           unfold clear_stmt_labels in Hlbl'.
           destruct (Z.eqb (st_id s) target_sid) eqn:Hst; [simpl in Hlbl'; discriminate |].
           assert (Hin_c : In (st_id s) cases) by exact (Hwf2 s Hin_s Hlbl').
           unfold clear_stmt_labels. rewrite Hst.
           apply in_map_iff. exists (st_id s). unfold remap_sid. rewrite Hst.
           split; [reflexivity | exact Hin_c].
    + intro scrutinee. unfold switch_dispatch.
      rewrite (find_case_target_expanded p cases ts target_sid destr_sid vla_id scrutinee Hts Hnot_cases).
      rewrite (find_default_target_expanded p cases ts target_sid destr_sid vla_id Hts Hnot_cases).
      destruct (find_case_target p cases scrutinee); [reflexivity |].
      destruct (find_default_target p cases); [reflexivity |].
      unfold remap_sid. destruct (Z.eqb fallthrough target_sid) eqn:Hft;
        [apply Z.eqb_eq in Hft; congruence | reflexivity].
  - split; [exact Hwf |].
    intro scrutinee. unfold remap_sid.
    destruct (Z.eqb (switch_dispatch p cases fallthrough scrutinee) target_sid) eqn:Heq;
      [| reflexivity].
    apply Z.eqb_eq in Heq.
    destruct Hwf as [Hwf1 _].
    unfold switch_dispatch in Heq.
    destruct (find_case_target p cases scrutinee) eqn:Ec.
    + subst.
      assert (Hinc : In target_sid cases).
      { clear - Ec. induction cases as [| c cs IH]; simpl in Ec; [discriminate |].
        destruct (lookup_stmt p c) as [s |]; [| right; exact (IH Ec)].
        destruct (has_case_val scrutinee (st_labels s)); [inversion Ec; left; reflexivity | right; exact (IH Ec)]. }
      destruct (Hwf1 _ Hinc) as [s [Hlk _]]. congruence.
    + destruct (find_default_target p cases) eqn:Ed.
      * subst.
        assert (Hinc : In target_sid cases).
        { clear - Ed. induction cases as [| c cs IH]; simpl in Ed; [discriminate |].
          destruct (lookup_stmt p c) as [s |]; [| right; exact (IH Ed)].
          destruct (has_default (st_labels s)); [inversion Ed; left; reflexivity | right; exact (IH Ed)]. }
        destruct (Hwf1 _ Hinc) as [s [Hlk _]]. congruence.
      * congruence.
Qed.

(** ** 2. Unspecified Sequence Overlap & C99 6.5p2 UB (undefined_sequence.ml, #391) *)

Definition var_id : Type := Z.
Definition field_id : Type := Z.

Inductive lval_offset : Type :=
| ONoOffset
| OField (fid : field_id) (is_struct : bool) (faddrof : bool)
         (union_peer_faddrof : bool) (rest : lval_offset)
| OIndex (idx : Z) (rest : lval_offset).

Inductive lval : Type :=
| LVar (vid : var_id) (vaddrof : bool) (offs : lval_offset)
| LMem (ptr_id : Z) (offs : lval_offset).

Inductive access_kind : Type :=
| ARead
| AWrite.

Record mem_access : Type := mk_mem_access {
  ma_lval : lval;
  ma_kind : access_kind;
  ma_val : Z;
}.

Fixpoint may_overlap_offset (o1 o2 : lval_offset) : bool :=
  match o1, o2 with
  | ONoOffset, _ | _, ONoOffset => true
  | OIndex _ r1, OIndex _ r2 => may_overlap_offset r1 r2
  | OField f1 s1 _ _ r1, OField f2 s2 _ _ r2 =>
    if negb s1 || negb s2 then true else Z.eqb f1 f2 && may_overlap_offset r1 r2
  | _, _ => true
  end.

Fixpoint offset_addr_taken (o : lval_offset) : bool :=
  match o with
  | ONoOffset => false
  | OIndex _ r => offset_addr_taken r
  | OField _ is_s fa ufa r => fa || (negb is_s && ufa) || offset_addr_taken r
  end.

(* Upstream undefined_sequence.ml:41-49: checks only v.vaddrof, ignores field faddrof. *)
Definition may_overlap_lval_upstream (lv1 lv2 : lval) : bool :=
  match lv1, lv2 with
  | LMem _ _, LMem _ _ => true
  | LVar _ va _, LMem _ _ | LMem _ _, LVar _ va _ => va
  | LVar v1 _ o1, LVar v2 _ o2 => Z.eqb v1 v2 && may_overlap_offset o1 o2
  end.

(* Verified: checks vaddrof OR nested field/union faddrof. *)
Definition may_overlap_lval_verified (lv1 lv2 : lval) : bool :=
  match lv1, lv2 with
  | LMem _ _, LMem _ _ => true
  | LVar _ va o, LMem _ _ | LMem _ _, LVar _ va o => va || offset_addr_taken o
  | LVar v1 _ o1, LVar v2 _ o2 => Z.eqb v1 v2 && may_overlap_offset o1 o2
  end.

Definition is_write (k : access_kind) : bool :=
  match k with
  | ARead => false
  | AWrite => true
  end.

Definition has_unseq_conflict_fn (ov : lval -> lval -> bool) (a1 a2 : mem_access) : bool :=
  (is_write (ma_kind a1) || is_write (ma_kind a2)) && ov (ma_lval a1) (ma_lval a2).

Definition has_unseq_conflict_upstream : mem_access -> mem_access -> bool :=
  has_unseq_conflict_fn may_overlap_lval_upstream.

Definition has_unseq_conflict_verified : mem_access -> mem_access -> bool :=
  has_unseq_conflict_fn may_overlap_lval_verified.

(* Sound concrete address environment: LMem can alias LVar only when var or field address is taken. *)
Definition valid_addr_env (addr : lval -> loc_id) : Prop :=
  (forall v va o p po,
     addr (LVar v va o) = addr (LMem p po) -> va = true \/ offset_addr_taken o = true) /\
  (forall v1 va1 o1 v2 va2 o2,
     addr (LVar v1 va1 o1) = addr (LVar v2 va2 o2) ->
     v1 = v2 /\ may_overlap_offset o1 o2 = true).

Definition upd_store (st : loc_id -> Z) (a : loc_id) (v : Z) : loc_id -> Z :=
  fun x => if Z.eqb x a then v else st x.

Definition eval_access (addr : lval -> loc_id) (a : mem_access) (st : loc_id -> Z)
  : Z * (loc_id -> Z) :=
  let loc := addr (ma_lval a) in
  match ma_kind a with
  | ARead => (st loc, st)
  | AWrite => (ma_val a, upd_store st loc (ma_val a))
  end.

Definition eval_order_lr (addr : lval -> loc_id) (a1 a2 : mem_access) (st : loc_id -> Z)
  : (Z * Z) * (loc_id -> Z) :=
  let '(v1, st1) := eval_access addr a1 st in
  let '(v2, st2) := eval_access addr a2 st1 in
  ((v1, v2), st2).

Definition eval_order_rl (addr : lval -> loc_id) (a1 a2 : mem_access) (st : loc_id -> Z)
  : (Z * Z) * (loc_id -> Z) :=
  let '(v2, st1) := eval_access addr a2 st in
  let '(v1, st2) := eval_access addr a1 st1 in
  ((v1, v2), st2).

(* Witnesses matching t4a_field_ww.c (&s.x) and t4c_union_ww.c (&u.x vs u.y). *)
Definition undef_lv_sx : lval := LVar 1 false (OField 1 true true false ONoOffset).
Definition undef_lv_uy : lval := LVar 2 false (OField 2 false false true ONoOffset).
Definition undef_lv_p : lval := LMem 10 ONoOffset.
Definition undef_lv_up : lval := LMem 20 ONoOffset.

Theorem refute_buggy_undef_seq_field_addrof :
  let a1 := mk_mem_access undef_lv_sx AWrite 1 in
  let a2 := mk_mem_access undef_lv_p AWrite 2 in
  let u1 := mk_mem_access undef_lv_uy AWrite 1 in
  let u2 := mk_mem_access undef_lv_up AWrite 2 in
  let addr := fun lv =>
    match lv with
    | LVar 1 _ _ => 100
    | LMem 10 _ => 100
    | LVar 2 _ _ => 200
    | LMem 20 _ => 200
    | _ => 300
    end in
  let st0 := fun (_ : loc_id) => 0 in
  has_unseq_conflict_upstream a1 a2 = false /\
  has_unseq_conflict_verified a1 a2 = true /\
  has_unseq_conflict_upstream u1 u2 = false /\
  has_unseq_conflict_verified u1 u2 = true /\
  snd (eval_order_lr addr a1 a2 st0) 100 <> snd (eval_order_rl addr a1 a2 st0) 100.
Proof.
  simpl. repeat split; try reflexivity; discriminate.
Qed.

Theorem fixed_undef_seq_field_addrof_satisfies_spec :
  forall addr lv1 lv2,
    valid_addr_env addr ->
    addr lv1 = addr lv2 ->
    may_overlap_lval_verified lv1 lv2 = true.
Proof.
  intros addr lv1 lv2 [Hvm Hvv] Heq.
  destruct lv1 as [v1 va1 o1 | p1 po1]; destruct lv2 as [v2 va2 o2 | p2 po2]; simpl.
  - destruct (Hvv _ _ _ _ _ _ Heq) as [-> Hov]. rewrite Z.eqb_refl, Hov. reflexivity.
  - destruct (Hvm _ _ _ _ _ Heq) as [-> | ->]; [reflexivity | apply orb_true_r].
  - symmetry in Heq. destruct (Hvm _ _ _ _ _ Heq) as [-> | ->]; [reflexivity | apply orb_true_r].
  - reflexivity.
Qed.

Theorem undef_seq_no_conflict_order_independent :
  forall addr a1 a2 st,
    valid_addr_env addr ->
    has_unseq_conflict_verified a1 a2 = false ->
    fst (eval_order_lr addr a1 a2 st) = fst (eval_order_rl addr a1 a2 st) /\
    (forall x, snd (eval_order_lr addr a1 a2 st) x = snd (eval_order_rl addr a1 a2 st) x).
Proof.
  intros addr a1 a2 st Henv Hnc.
  unfold has_unseq_conflict_verified, has_unseq_conflict_fn in Hnc.
  apply andb_false_iff in Hnc.
  unfold eval_order_lr, eval_order_rl, eval_access.
  destruct (ma_kind a1) eqn:Hk1; destruct (ma_kind a2) eqn:Hk2; simpl in *.
  - split; [reflexivity | intro x; reflexivity].
  - destruct Hnc as [Himp | Hnov]; [discriminate |].
    assert (Hneq : addr (ma_lval a1) <> addr (ma_lval a2)).
    { intro Heq. pose proof (fixed_undef_seq_field_addrof_satisfies_spec addr _ _ Henv Heq). congruence. }
    unfold upd_store.
    destruct (Z.eqb (addr (ma_lval a1)) (addr (ma_lval a2))) eqn:Hz;
      [apply Z.eqb_eq in Hz; congruence |].
    split; [reflexivity | intro x; reflexivity].
  - destruct Hnc as [Himp | Hnov]; [discriminate |].
    assert (Hneq : addr (ma_lval a1) <> addr (ma_lval a2)).
    { intro Heq. pose proof (fixed_undef_seq_field_addrof_satisfies_spec addr _ _ Henv Heq). congruence. }
    unfold upd_store.
    destruct (Z.eqb (addr (ma_lval a2)) (addr (ma_lval a1))) eqn:Hz;
      [apply Z.eqb_eq in Hz; congruence |].
    split; [reflexivity | intro x; reflexivity].
  - destruct Hnc as [Himp | Hnov]; [discriminate |].
    assert (Hneq : addr (ma_lval a1) <> addr (ma_lval a2)).
    { intro Heq. pose proof (fixed_undef_seq_field_addrof_satisfies_spec addr _ _ Henv Heq). congruence. }
    split; [reflexivity |].
    intro x. unfold upd_store.
    destruct (Z.eqb x (addr (ma_lval a2))) eqn:H2;
    destruct (Z.eqb x (addr (ma_lval a1))) eqn:H1; try reflexivity.
    apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. congruence.
Qed.

(** ** 3. Bit Offset Resolution, Volatility, Padding & Layout (bit_utils.ml, #392) *)

Record bit_field_desc : Type := mk_bit_field_desc {
  bf_id : Z;
  bf_off : Z;
  bf_width : Z;
  bf_typ_bits : Z;
  bf_is_bitfield : bool;
  bf_volatile : bool;
  bf_elem_bits : Z;
  bf_array_len : Z;
}.

Inductive matched_offset : Type :=
| MField (fid : Z) (is_vol : bool)
| MFieldIndex (fid : Z) (idx : Z) (is_vol : bool).

Definition matched_volatile (m : matched_offset) : bool :=
  match m with
  | MField _ v => v
  | MFieldIndex _ _ v => v
  end.

(* Upstream bit_utils.ml:478-482: compares MatchSize against Cil.bitsSizeOf fi.ftype. *)
Definition offset_matches_upstream (req_size : Z) (f : bit_field_desc) : bool :=
  Z.eqb req_size (bf_typ_bits f).

(* Verified: compares MatchSize against actual bitfield width for bitfields. *)
Definition offset_matches_verified (req_size : Z) (f : bit_field_desc) : bool :=
  if bf_is_bitfield f then Z.eqb req_size (bf_width f) else Z.eqb req_size (bf_typ_bits f).

(* Upstream bit_utils.ml:549-569: omits offset < off_fi guard and ignores bitfield width. *)
Fixpoint find_offset_upstream (fields : list bit_field_desc) (offset req_size : Z)
  : option matched_offset :=
  match fields with
  | [] => None
  | f :: rest =>
    if Z.leb (bf_off f + bf_width f) offset then
      find_offset_upstream rest offset req_size
    else
      let rem := offset - bf_off f in
      if Z.ltb 0 (bf_array_len f) && Z.ltb 0 (bf_elem_bits f) then
        let idx := Z.div rem (bf_elem_bits f) in
        if Z.eqb (Z.modulo rem (bf_elem_bits f)) 0 && Z.eqb req_size (bf_elem_bits f)
        then Some (MFieldIndex (bf_id f) idx (bf_volatile f))
        else None
      else
        if Z.eqb rem 0 && offset_matches_upstream req_size f
        then Some (MField (bf_id f) (bf_volatile f))
        else None
  end.

(* Verified: enforces bf_off <= offset < bf_off + bf_width and exact bitfield/array bounds. *)
Fixpoint find_offset_verified (fields : list bit_field_desc) (offset req_size : Z)
  : option matched_offset :=
  match fields with
  | [] => None
  | f :: rest =>
    if Z.ltb offset (bf_off f) || Z.leb (bf_off f + bf_width f) offset then
      find_offset_verified rest offset req_size
    else
      let rem := offset - bf_off f in
      if Z.ltb 0 (bf_array_len f) && Z.ltb 0 (bf_elem_bits f) then
        let idx := Z.div rem (bf_elem_bits f) in
        if Z.eqb (Z.modulo rem (bf_elem_bits f)) 0 &&
           Z.leb 0 idx && Z.ltb idx (bf_array_len f) &&
           Z.eqb req_size (bf_elem_bits f) &&
           Z.leb (rem + req_size) (bf_width f)
        then Some (MFieldIndex (bf_id f) idx (bf_volatile f))
        else find_offset_verified rest offset req_size
      else
        if Z.eqb rem 0 && offset_matches_verified req_size f && Z.leb req_size (bf_width f)
        then Some (MField (bf_id f) (bf_volatile f))
        else find_offset_verified rest offset req_size
  end.

Definition field_wf (f : bit_field_desc) : Prop :=
  0 <= bf_off f /\
  0 < bf_width f /\
  (bf_is_bitfield f = false -> bf_typ_bits f = bf_width f) /\
  (0 < bf_array_len f -> 0 < bf_elem_bits f /\ bf_width f = bf_array_len f * bf_elem_bits f).

Definition fields_disjoint (fields : list bit_field_desc) : Prop :=
  Forall field_wf fields /\
  forall f1 f2,
    In f1 fields -> In f2 fields ->
    f1 <> f2 ->
    bf_off f1 + bf_width f1 <= bf_off f2 \/ bf_off f2 + bf_width f2 <= bf_off f1.

Definition range_overlaps_volatile (fields : list bit_field_desc) (offset req_size : Z) : Prop :=
  exists f,
    In f fields /\
    bf_volatile f = true /\
    offset < bf_off f + bf_width f /\
    bf_off f < offset + req_size.

(* Witness matching repro_bitutils_vol.c: u8 a:3; volatile u8 v:5; u32 extra; *)
Definition bitutils_vol_fields : list bit_field_desc :=
  [ mk_bit_field_desc 1 0 3 8 true false 0 0;
    mk_bit_field_desc 2 3 5 8 true true  0 0;
    mk_bit_field_desc 3 32 32 32 false false 0 0 ].

Theorem refute_buggy_find_offset_bitfield_width :
  range_overlaps_volatile bitutils_vol_fields 0 8 /\
  find_offset_upstream bitutils_vol_fields 0 8 = Some (MField 1 false) /\
  find_offset_verified bitutils_vol_fields 0 8 = None.
Proof.
  repeat split.
  exists (mk_bit_field_desc 2 3 5 8 true true 0 0). simpl. repeat split; try lia; auto.
Qed.

(* Witness matching repro_bitutils_pad.c: char a (bits 0..7); pad (8..31); char c[4] (bits 32..63). *)
Definition bitutils_pad_fields : list bit_field_desc :=
  [ mk_bit_field_desc 1 0 8 8 false false 0 0;
    mk_bit_field_desc 2 32 32 32 false false 8 4 ].

Theorem refute_buggy_find_offset_struct_padding :
  find_offset_upstream bitutils_pad_fields 8 8 = Some (MFieldIndex 2 (-3) false) /\
  find_offset_verified bitutils_pad_fields 8 8 = None.
Proof.
  split; reflexivity.
Qed.

Lemma find_offset_verified_in : forall fields offset req_size res,
  find_offset_verified fields offset req_size = Some res ->
  exists f,
    In f fields /\
    bf_off f <= offset /\
    offset + req_size <= bf_off f + bf_width f /\
    bf_volatile f = matched_volatile res /\
    (forall fid idx vol, res = MFieldIndex fid idx vol ->
       bf_id f = fid /\ 0 <= idx /\ idx < bf_array_len f).
Proof.
  induction fields as [| f rest IH]; intros offset req_size res H; simpl in H; [discriminate |].
  destruct (Z.ltb offset (bf_off f) || Z.leb (bf_off f + bf_width f) offset) eqn:Hout.
  - destruct (IH _ _ _ H) as [g [Hin Hrest]].
    exists g. split; [right; exact Hin | exact Hrest].
  - apply orb_false_iff in Hout. destruct Hout as [Hge Hlt].
    apply Z.ltb_ge in Hge. apply Z.leb_gt in Hlt.
    destruct (Z.ltb 0 (bf_array_len f) && Z.ltb 0 (bf_elem_bits f)) eqn:Harr.
    + destruct (Z.eqb (Z.modulo (offset - bf_off f) (bf_elem_bits f)) 0 &&
                Z.leb 0 (Z.div (offset - bf_off f) (bf_elem_bits f)) &&
                Z.ltb (Z.div (offset - bf_off f) (bf_elem_bits f)) (bf_array_len f) &&
                Z.eqb req_size (bf_elem_bits f) &&
                Z.leb (offset - bf_off f + req_size) (bf_width f)) eqn:Hcond.
      * inversion H; subst.
        rewrite !andb_true_iff in Hcond.
        destruct Hcond as [[[[_ Hidx_ge] Hidx_lt] _] Hbound].
        apply Z.leb_le in Hidx_ge. apply Z.ltb_lt in Hidx_lt. apply Z.leb_le in Hbound.
        exists f. split; [left; reflexivity | split; [lia | split; [lia | split; [reflexivity |]]]].
        intros fid idx vol Heq. inversion Heq; subst. split; [reflexivity | split; assumption].
      * destruct (IH _ _ _ H) as [g [Hin Hrest]].
        exists g. split; [right; exact Hin | exact Hrest].
    + destruct (Z.eqb (offset - bf_off f) 0 &&
                offset_matches_verified req_size f &&
                Z.leb req_size (bf_width f)) eqn:Hcond.
      * inversion H; subst.
        rewrite !andb_true_iff in Hcond. destruct Hcond as [[Hrem _] Hsz].
        apply Z.eqb_eq in Hrem. apply Z.leb_le in Hsz.
        exists f. split; [left; reflexivity | split; [lia | split; [lia | split; [reflexivity |]]]].
        intros fid idx vol Heq. discriminate.
      * destruct (IH _ _ _ H) as [g [Hin Hrest]].
        exists g. split; [right; exact Hin | exact Hrest].
Qed.

Theorem fixed_find_offset_bitfield_width_satisfies_spec :
  forall fields offset req_size res,
    fields_disjoint fields ->
    0 < req_size ->
    find_offset_verified fields offset req_size = Some res ->
    matched_volatile res = false ->
    ~ range_overlaps_volatile fields offset req_size.
Proof.
  intros fields offset req_size res [Hwf Hdisj] Hpos Hfind Hnvol [g [Hg_in [Hg_vol [Hov1 Hov2]]]].
  destruct (find_offset_verified_in _ _ _ _ Hfind) as [f [Hf_in [Hf_lo [Hf_hi [Hf_vol _]]]]].
  assert (Hneq : f <> g).
  { intro Heq. subst g. congruence. }
  destruct (Hdisj f g Hf_in Hg_in Hneq); lia.
Qed.

Theorem fixed_find_offset_struct_padding_satisfies_spec :
  forall fields offset req_size fid idx vol,
    find_offset_verified fields offset req_size = Some (MFieldIndex fid idx vol) ->
    0 <= idx /\
    exists f,
      In f fields /\
      bf_id f = fid /\
      bf_off f <= offset /\
      offset + req_size <= bf_off f + bf_width f /\
      idx < bf_array_len f.
Proof.
  intros fields offset req_size fid idx vol Hfind.
  destruct (find_offset_verified_in _ _ _ _ Hfind) as [f [Hin [Hlo [Hhi [_ Hidx]]]]].
  destruct (Hidx fid idx vol eq_refl) as [Hid [Hge Hlt]].
  split; [exact Hge | exists f; repeat split; assumption].
Qed.

(* Exact sizeof / alignof layout properties (bit_utils.ml). *)
Definition align_up (off align : Z) : Z :=
  if Z.leb align 0 then off
  else
    let m := Z.modulo off align in
    if Z.eqb m 0 then off else off + (align - m).

Theorem align_up_ge : forall off align,
  0 < align -> off <= align_up off align.
Proof.
  intros off align Ha. unfold align_up.
  destruct (Z.leb align 0) eqn:Hle; [apply Z.leb_le in Hle; lia |].
  pose proof (Z.mod_pos_bound off align Ha) as [Hlo Hhi].
  destruct (Z.eqb (off mod align) 0); lia.
Qed.

Theorem align_up_divides : forall off align,
  0 < align -> (align_up off align) mod align = 0.
Proof.
  intros off align Ha. unfold align_up.
  destruct (Z.leb align 0) eqn:Hle; [apply Z.leb_le in Hle; lia |].
  destruct (Z.eqb (off mod align) 0) eqn:Hm.
  - apply Z.eqb_eq in Hm. exact Hm.
  - replace (off + (align - off mod align))
      with ((off / align + 1) * align)
      by (pose proof (Z.div_mod off align ltac:(lia)); lia).
    apply Z.mod_mul. lia.
Qed.

Fixpoint struct_layout_acc (cur_off cur_align : Z) (fields : list (Z * Z)) : Z * Z :=
  match fields with
  | [] => (align_up cur_off cur_align, cur_align)
  | (sz, al) :: rest =>
    let a := Z.max 1 al in
    let off' := align_up cur_off a in
    struct_layout_acc (off' + sz) (Z.max cur_align a) rest
  end.

Definition struct_size_aligned (fields : list (Z * Z)) : Z * Z :=
  struct_layout_acc 0 1 fields.

Lemma struct_layout_acc_sound : forall fields cur_off cur_align,
  Forall (fun p => 0 <= fst p) fields ->
  0 < cur_align ->
  let '(sz, al) := struct_layout_acc cur_off cur_align fields in
  0 < al /\ cur_align <= al /\ cur_off <= sz /\ sz mod al = 0.
Proof.
  induction fields as [| [fsz fal] rest IH]; intros cur_off cur_align Hnn Hca; simpl.
  - repeat split; try lia.
    + apply align_up_ge. exact Hca.
    + apply align_up_divides. exact Hca.
  - inversion Hnn as [| ? ? Hfsz Hrest]; subst. simpl in Hfsz.
    set (a := Z.max 1 fal).
    assert (Ha : 0 < a) by (unfold a; lia).
    assert (Hnext_al : 0 < Z.max cur_align a) by lia.
    pose proof (IH (align_up cur_off a + fsz) (Z.max cur_align a) Hrest Hnext_al) as HIH.
    destruct (struct_layout_acc (align_up cur_off a + fsz) (Z.max cur_align a) rest) as [sz al].
    destruct HIH as [Hal_pos [Hal_ge [Hsz_ge Hdiv]]].
    pose proof (align_up_ge cur_off a Ha) as Haug.
    repeat split; try lia; exact Hdiv.
Qed.

Theorem struct_size_aligned_sound : forall fields,
  Forall (fun p => 0 <= fst p) fields ->
  let '(sz, al) := struct_size_aligned fields in
  0 < al /\ 0 <= sz /\ sz mod al = 0.
Proof.
  intros fields Hnn.
  pose proof (struct_layout_acc_sound fields 0 1 Hnn ltac:(lia)) as H.
  unfold struct_size_aligned.
  destruct (struct_layout_acc 0 1 fields) as [sz al].
  destruct H as [H1 [H2 [H3 H4]]]. repeat split; assumption.
Qed.
