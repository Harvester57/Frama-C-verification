(** * CertifiedEvaLower: Pure, extractable Clight-to-CFG lowering for
      CertifiedEvaChecker, with ID freshness, address-taken soundness,
      state monotonicity, load-temporary freshness, and typing invariants.

    Purely constructive (Track B Rocq 9.2), zero custom axioms, zero
    Classical/Reals dependencies, extracts to pure OCaml 5.5. *)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep
  CertifiedEvaDomain CertifiedEvaMemSound CertifiedEvaChecker.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. List membership and ID encoding / freshness                            *)
(* ========================================================================= *)

Fixpoint z_in_list_b (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: tl => Z.eqb x y || z_in_list_b x tl
  end.

Theorem z_in_list_b_iff : forall x l,
  z_in_list_b x l = true <-> In x l.
Proof.
  intros x l. induction l as [|y tl IH]; simpl.
  - split; intro H; [discriminate | contradiction].
  - rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H | H]; [left; congruence | right; exact H | left; congruence | right; exact H].
Qed.

Lemma z_in_list_b_app : forall x l1 l2,
  z_in_list_b x (l1 ++ l2) = z_in_list_b x l1 || z_in_list_b x l2.
Proof.
  intros x l1 l2. induction l1 as [|y tl IH]; simpl; [reflexivity | rewrite IH, orb_assoc; reflexivity].
Qed.

Definition var_cfg_id (vid : Z) : Z := 2 * vid + 1.
Definition tmp_cfg_id (tid : Z) : Z := 2 * tid.

Fixpoint max_id_expr (e : clight_expr) : Z :=
  match e with
  | KEVar vid _ => Z.max 0 vid
  | KETemp tid _ => Z.max 0 tid
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => max_id_expr a
  | KEBinop _ a b _ => Z.max (max_id_expr a) (max_id_expr b)
  | _ => 0
  end.

Fixpoint max_id_expr_list (es : list clight_expr) : Z :=
  match es with
  | nil => 0
  | e :: tl => Z.max (max_id_expr e) (max_id_expr_list tl)
  end.

Fixpoint max_id_stmt (s : clight_stmt) : Z :=
  match s with
  | KSSkip | KSBreak | KSContinue | KSAsm _ | KSGoto _ | KSReturn None => 0
  | KSAssign l r => Z.max (max_id_expr l) (max_id_expr r)
  | KSSet tid r => Z.max (Z.max 0 tid) (max_id_expr r)
  | KSCall ret_opt fn args =>
      let rmax := match ret_opt with Some tid => Z.max 0 tid | None => 0 end in
      Z.max rmax (Z.max (max_id_expr fn) (max_id_expr_list args))
  | KSVolatileLoad ret addr _ => Z.max (Z.max 0 ret) (max_id_expr addr)
  | KSVolatileStore addr rhs _ => Z.max (max_id_expr addr) (max_id_expr rhs)
  | KSSeq s1 s2 | KSLoop s1 s2 => Z.max (max_id_stmt s1) (max_id_stmt s2)
  | KSIf c t e => Z.max (max_id_expr c) (Z.max (max_id_stmt t) (max_id_stmt e))
  | KSSwitch c cs =>
      Z.max (max_id_expr c)
        ((fix go l := match l with nil => 0 | (_, b) :: tl => Z.max (max_id_stmt b) (go tl) end) cs)
  | KSReturn (Some e) => max_id_expr e
  | KSLabel _ s1 => max_id_stmt s1
  end.

Fixpoint max_id_zlist (l : list Z) : Z :=
  match l with nil => 0 | x :: tl => Z.max (Z.max 0 x) (max_id_zlist tl) end.

Fixpoint max_id_bindings (bs : list (Z * btype)) : Z :=
  match bs with nil => 0 | (id, _) :: tl => Z.max (Z.max 0 id) (max_id_bindings tl) end.

Definition max_id_func (gvars : list Z) (kf : clight_function) : Z :=
  Z.max (max_id_zlist gvars)
    (Z.max (max_id_bindings (kf_params kf))
      (Z.max (max_id_bindings (kf_vars kf))
        (Z.max (max_id_bindings (kf_temps kf)) (max_id_stmt (kf_body kf))))).

Definition fresh_tmp_base (gvars : list Z) (kf : clight_function) : Z :=
  2 * max_id_func gvars kf + 2.

Theorem var_cfg_id_inj : forall vid1 vid2, var_cfg_id vid1 = var_cfg_id vid2 -> vid1 = vid2.
Proof. unfold var_cfg_id; lia. Qed.

Theorem tmp_cfg_id_inj : forall tid1 tid2, tmp_cfg_id tid1 = tmp_cfg_id tid2 -> tid1 = tid2.
Proof. unfold tmp_cfg_id; lia. Qed.

Theorem var_cfg_id_pos : forall vid, vid > 0 -> var_cfg_id vid > 0.
Proof. unfold var_cfg_id; lia. Qed.

Theorem tmp_cfg_id_pos : forall tid, tid > 0 -> tmp_cfg_id tid > 0.
Proof. unfold tmp_cfg_id; lia. Qed.

Theorem var_tmp_fresh_disjoint : forall vid tid max_id fresh_base ft,
  fresh_base = 2 * max_id + 2 ->
  var_cfg_id vid <> tmp_cfg_id tid /\
  (vid <= max_id -> ft >= fresh_base -> var_cfg_id vid <> ft) /\
  (tid <= max_id -> ft >= fresh_base -> tmp_cfg_id tid <> ft).
Proof. unfold var_cfg_id, tmp_cfg_id; intros; repeat split; lia. Qed.

Lemma max_id_zlist_nonneg : forall l, 0 <= max_id_zlist l.
Proof. induction l as [|x tl IH]; simpl; lia. Qed.

Theorem max_id_func_nonneg : forall gvars kf, 0 <= max_id_func gvars kf.
Proof. intros gvars kf; unfold max_id_func; pose proof (max_id_zlist_nonneg gvars); lia. Qed.

Theorem fresh_tmp_base_ge_2 : forall gvars kf, 2 <= fresh_tmp_base gvars kf.
Proof. intros gvars kf; unfold fresh_tmp_base; pose proof (max_id_func_nonneg gvars kf); lia. Qed.

(* ========================================================================= *)
(* 2. Pure address-taken and memory-variable analysis                        *)
(* ========================================================================= *)

Definition is_agg_btype (t : btype) : bool :=
  match t with BTarray _ _ _ | BTstruct _ _ | BTunion _ _ => true | _ => false end.

Fixpoint collect_addr_taken_expr (e : clight_expr) : list Z :=
  match e with
  | KEAddrof inner _ => collect_addr_taken_lval inner
  | KEDeref a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => collect_addr_taken_expr a
  | KEBinop _ a b _ => collect_addr_taken_expr a ++ collect_addr_taken_expr b
  | _ => nil
  end
with collect_addr_taken_lval (lv : clight_expr) : list Z :=
  match lv with
  | KEVar vid _ => [vid]
  | KEField base _ _ => collect_addr_taken_lval base
  | KEAddrof inner _ => collect_addr_taken_lval inner
  | KEDeref a _ | KEUnop _ a _ | KECast a _ => collect_addr_taken_expr a
  | KEBinop _ a b _ => collect_addr_taken_expr a ++ collect_addr_taken_expr b
  | _ => nil
  end.

Fixpoint collect_addr_taken_exprs (es : list clight_expr) : list Z :=
  match es with nil => nil | e :: tl => collect_addr_taken_expr e ++ collect_addr_taken_exprs tl end.

Fixpoint collect_addr_taken_stmt (s : clight_stmt) : list Z :=
  match s with
  | KSSkip | KSBreak | KSContinue | KSAsm _ | KSGoto _ | KSReturn None => nil
  | KSReturn (Some e) | KSSet _ e => collect_addr_taken_expr e
  | KSAssign l r | KSVolatileStore l r _ => collect_addr_taken_expr l ++ collect_addr_taken_expr r
  | KSVolatileLoad _ a _ => collect_addr_taken_expr a
  | KSSeq a b | KSLoop a b => collect_addr_taken_stmt a ++ collect_addr_taken_stmt b
  | KSIf c t e => collect_addr_taken_expr c ++ collect_addr_taken_stmt t ++ collect_addr_taken_stmt e
  | KSSwitch c cs =>
      collect_addr_taken_expr c ++
      ((fix go l := match l with nil => nil | (_, b) :: tl => collect_addr_taken_stmt b ++ go tl end) cs)
  | KSCall _ fn args => collect_addr_taken_expr fn ++ collect_addr_taken_exprs args
  | KSLabel _ s1 => collect_addr_taken_stmt s1
  end.

Fixpoint collect_agg_vars (bs : list (Z * btype)) : list Z :=
  match bs with
  | nil => nil
  | (vid, ty) :: tl => if is_agg_btype ty then vid :: collect_agg_vars tl else collect_agg_vars tl
  end.

Definition collect_mem_vars (gvars : list Z) (kf : clight_function) : list Z :=
  gvars ++ collect_addr_taken_stmt (kf_body kf) ++ collect_agg_vars (kf_params kf ++ kf_vars kf).

Definition is_mem_var (mem_vars : list Z) (vid : Z) : bool := z_in_list_b vid mem_vars.

Fixpoint expr_has_addrof_var (vid : Z) (e : clight_expr) : Prop :=
  match e with
  | KEAddrof inner _ => lval_has_addrof_var vid inner
  | KEDeref a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ => expr_has_addrof_var vid a
  | KEBinop _ a b _ => expr_has_addrof_var vid a \/ expr_has_addrof_var vid b
  | _ => False
  end
with lval_has_addrof_var (vid : Z) (lv : clight_expr) : Prop :=
  match lv with
  | KEVar v _ => v = vid
  | KEField base _ _ => lval_has_addrof_var vid base
  | KEAddrof inner _ => lval_has_addrof_var vid inner
  | KEDeref a _ | KEUnop _ a _ | KECast a _ => expr_has_addrof_var vid a
  | KEBinop _ a b _ => expr_has_addrof_var vid a \/ expr_has_addrof_var vid b
  | _ => False
  end.

Fixpoint exprs_have_addrof_var (vid : Z) (es : list clight_expr) : Prop :=
  match es with nil => False | e :: tl => expr_has_addrof_var vid e \/ exprs_have_addrof_var vid tl end.

Fixpoint stmt_has_addrof_var (vid : Z) (s : clight_stmt) : Prop :=
  match s with
  | KSSkip | KSBreak | KSContinue | KSAsm _ | KSGoto _ | KSReturn None => False
  | KSReturn (Some e) | KSSet _ e => expr_has_addrof_var vid e
  | KSAssign l r | KSVolatileStore l r _ => expr_has_addrof_var vid l \/ expr_has_addrof_var vid r
  | KSVolatileLoad _ a _ => expr_has_addrof_var vid a
  | KSSeq a b | KSLoop a b => stmt_has_addrof_var vid a \/ stmt_has_addrof_var vid b
  | KSIf c t e => expr_has_addrof_var vid c \/ stmt_has_addrof_var vid t \/ stmt_has_addrof_var vid e
  | KSSwitch c cs =>
      expr_has_addrof_var vid c \/
      ((fix go l := match l with nil => False | (_, b) :: tl => stmt_has_addrof_var vid b \/ go tl end) cs)
  | KSCall _ fn args => expr_has_addrof_var vid fn \/ exprs_have_addrof_var vid args
  | KSLabel _ s1 => stmt_has_addrof_var vid s1
  end.

Lemma collect_addr_taken_expr_lval_iff : forall vid e,
  (In vid (collect_addr_taken_expr e) <-> expr_has_addrof_var vid e) /\
  (In vid (collect_addr_taken_lval e) <-> lval_has_addrof_var vid e).
Proof.
  intros vid e. induction e; cbn; try now (split; intuition).
  destruct IHe1 as [IH1 _]. destruct IHe2 as [IH2 _].
  split; rewrite in_app_iff, IH1, IH2; intuition.
Qed.

Lemma collect_addr_taken_exprs_iff : forall vid es,
  In vid (collect_addr_taken_exprs es) <-> exprs_have_addrof_var vid es.
Proof.
  intros vid es. induction es as [|e tl IH]; cbn; [intuition|].
  rewrite in_app_iff, IH. destruct (collect_addr_taken_expr_lval_iff vid e) as [He _].
  rewrite He. intuition.
Qed.

Lemma collect_addr_taken_stmt_iff : forall vid s,
  In vid (collect_addr_taken_stmt s) <-> stmt_has_addrof_var vid s.
Proof.
  intro vid. fix IH 1. intro s.
  destruct s; cbn; try now intuition; try (apply collect_addr_taken_expr_lval_iff).
  - rewrite in_app_iff; destruct (collect_addr_taken_expr_lval_iff vid lhs) as [Hl _];
      destruct (collect_addr_taken_expr_lval_iff vid rhs) as [Hr _]; rewrite Hl, Hr; intuition.
  - rewrite in_app_iff, collect_addr_taken_exprs_iff;
      destruct (collect_addr_taken_expr_lval_iff vid fn_expr) as [Hf _]; rewrite Hf; intuition.
  - rewrite in_app_iff; destruct (collect_addr_taken_expr_lval_iff vid addr) as [Ha _];
      destruct (collect_addr_taken_expr_lval_iff vid rhs) as [Hr _]; rewrite Ha, Hr; intuition.
  - rewrite in_app_iff, IH, IH; intuition.
  - rewrite !in_app_iff, IH, IH;
      destruct (collect_addr_taken_expr_lval_iff vid cond) as [Hc _]; rewrite Hc; intuition.
  - rewrite in_app_iff, IH, IH; intuition.
  - rewrite in_app_iff; destruct (collect_addr_taken_expr_lval_iff vid cond) as [Hc _]; rewrite Hc.
    assert (Hcs :
      In vid ((fix go l := match l with nil => nil | (_, b) :: tl => collect_addr_taken_stmt b ++ go tl end) cases) <->
      ((fix go l := match l with nil => False | (_, b) :: tl => stmt_has_addrof_var vid b \/ go tl end) cases)).
    { induction cases as [|[k b] tl IHcs]; simpl; [intuition|]. rewrite in_app_iff, IH, IHcs; intuition. }
    rewrite Hcs; intuition.
  - destruct e as [e|]; cbn; [apply collect_addr_taken_expr_lval_iff | intuition].
  - apply IH.
Qed.

Theorem collect_addr_taken_expr_sound : forall vid e,
  is_mem_var (collect_addr_taken_expr e) vid = false -> ~ expr_has_addrof_var vid e.
Proof.
  intros vid e Hmem Hhas. unfold is_mem_var in Hmem.
  destruct (collect_addr_taken_expr_lval_iff vid e) as [He _].
  apply He in Hhas. apply z_in_list_b_iff in Hhas. congruence.
Qed.

Theorem collect_addr_taken_stmt_sound : forall vid s,
  is_mem_var (collect_addr_taken_stmt s) vid = false -> ~ stmt_has_addrof_var vid s.
Proof.
  intros vid s Hmem Hhas. unfold is_mem_var in Hmem.
  apply collect_addr_taken_stmt_iff in Hhas. apply z_in_list_b_iff in Hhas. congruence.
Qed.

Lemma collect_agg_vars_in : forall bs vid ty,
  In (vid, ty) bs -> is_agg_btype ty = true -> In vid (collect_agg_vars bs).
Proof.
  induction bs as [|[v t] tl IH]; intros vid ty Hin Hagg; simpl in *; [contradiction|].
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst. rewrite Hagg. left; reflexivity.
  - destruct (is_agg_btype t); [right |]; eapply IH; eassumption.
Qed.

Theorem collect_mem_vars_sound : forall gvars kf vid,
  is_mem_var (collect_mem_vars gvars kf) vid = false ->
  ~ In vid gvars /\ ~ stmt_has_addrof_var vid (kf_body kf) /\
  (forall ty, In (vid, ty) (kf_params kf ++ kf_vars kf) -> is_agg_btype ty = false).
Proof.
  intros gvars kf vid Hmem. unfold is_mem_var, collect_mem_vars in Hmem.
  rewrite !z_in_list_b_app in Hmem.
  apply orb_false_iff in Hmem; destruct Hmem as [Hg Hrest].
  apply orb_false_iff in Hrest; destruct Hrest as [Hst Hagg].
  repeat split.
  - intro Hin. apply z_in_list_b_iff in Hin. congruence.
  - apply collect_addr_taken_stmt_sound. exact Hst.
  - intros ty Hin. destruct (is_agg_btype ty) eqn:E; [|reflexivity].
    pose proof (collect_agg_vars_in _ vid ty Hin E) as Hin'.
    apply z_in_list_b_iff in Hin'. congruence.
Qed.

(* ========================================================================= *)
(* 3. Lowering configuration, state, and pure helpers                        *)
(* ========================================================================= *)

Record lower_config : Type := mk_lower_config {
  lc_machdep : cil_machdep;
  lc_composites : list comp_desc;
  lc_global_vars : list Z;
  lc_pure_externs : list Z;
  lc_verified_callees : list Z;
}.

Record lower_state : Type := mk_lower_state {
  ls_next_pc : Z;
  ls_next_tmp : Z;
  ls_nodes : list cfg_node;
}.

Definition alloc_pc (st : lower_state) : Z * lower_state :=
  (ls_next_pc st, mk_lower_state (ls_next_pc st + 1) (ls_next_tmp st) (ls_nodes st)).

Definition alloc_tmp (st : lower_state) : Z * lower_state :=
  (ls_next_tmp st, mk_lower_state (ls_next_pc st) (ls_next_tmp st + 1) (ls_nodes st)).

Definition emit_node (pc : Z) (ins : cfg_instr) (st : lower_state) : lower_state :=
  mk_lower_state (ls_next_pc st) (ls_next_tmp st) (mk_cfg_node pc ins :: ls_nodes st).

Definition retype_ptr (e : clight_expr) (target_elem : btype) : clight_expr :=
  let pt := BTpointer target_elem false in
  match e with
  | KETemp id (BTpointer _ false) => KETemp id pt
  | _ => if btype_eqb (clight_typeof e) pt then e else KECast e pt
  end.

Definition add_byte_offset (base_ptr : clight_expr) (off : Z) (elem_ty : btype) : clight_expr :=
  if Z.eqb off 0 then retype_ptr base_ptr elem_ty
  else
    let i32s := BTint BI32 BSigned false in
    let '(step_ty, step_sz) :=
      if Z.eqb (Z.modulo off 8) 0 then (BTlong BUnsigned false, 8)
      else if Z.eqb (Z.modulo off 4) 0 then (BTint BI32 BUnsigned false, 4)
      else if Z.eqb (Z.modulo off 2) 0 then (BTint BI16 BUnsigned false, 2)
      else (BTint BI8 BUnsigned false, 1) in
    let advanced :=
      KEBinop BAdd (retype_ptr base_ptr step_ty)
        (KEConstInt (Z.div off step_sz) i32s) (BTpointer step_ty false) in
    retype_ptr advanced elem_ty.

Definition is_idempotent_cast_btype (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Definition cast_for_assign (kr : clight_expr) (dst_ty : btype) : clight_expr :=
  if btype_eqb (clight_typeof kr) dst_ty && is_idempotent_cast_btype dst_ty then kr
  else KECast kr dst_ty.

Fixpoint btype_composites_closed_b (ce : list comp_desc) (t : btype) : bool :=
  match t with
  | BTarray elem _ _ => btype_composites_closed_b ce elem
  | BTstruct cid _ | BTunion cid _ =>
      match lookup_comp ce cid with Some _ => true | None => false end
  | _ => true
  end.

Theorem btype_composites_closed_b_sound : forall ce t,
  btype_composites_closed_b ce t = true -> btype_composites_closed ce t.
Proof.
  intros ce t. induction t; simpl; intro H; try exact I; try (apply IHt; exact H).
  - destruct (lookup_comp ce cid) as [c|]; [exists c; reflexivity | discriminate].
  - destruct (lookup_comp ce cid) as [c|]; [exists c; reflexivity | discriminate].
Qed.

Theorem retype_ptr_typeof : forall e et,
  clight_typeof (retype_ptr e et) = BTpointer et false.
Proof.
  intros e et. unfold retype_ptr.
  destruct e;
    try (destruct (btype_eqb _ (BTpointer et false)) eqn:E;
         [apply btype_eqb_eq in E; exact E | reflexivity]).
  destruct ty; try (destruct vol);
    try (destruct (btype_eqb _ (BTpointer et false)) eqn:E;
         [apply btype_eqb_eq in E; exact E | reflexivity]);
    reflexivity.
Qed.

Theorem add_byte_offset_typeof : forall base off et,
  clight_typeof (add_byte_offset base off et) = BTpointer et false.
Proof.
  intros base off et. unfold add_byte_offset.
  destruct (Z.eqb off 0); [apply retype_ptr_typeof|].
  destruct (Z.eqb (Z.modulo off 8) 0); [apply retype_ptr_typeof|].
  destruct (Z.eqb (Z.modulo off 4) 0); [apply retype_ptr_typeof|].
  destruct (Z.eqb (Z.modulo off 2) 0); apply retype_ptr_typeof.
Qed.

Theorem cast_for_assign_typeof : forall kr dst_ty,
  clight_typeof (cast_for_assign kr dst_ty) = dst_ty.
Proof.
  intros kr dst_ty. unfold cast_for_assign.
  destruct (btype_eqb (clight_typeof kr) dst_ty && is_idempotent_cast_btype dst_ty) eqn:E;
    [apply andb_true_iff in E; destruct E as [Heq _]; apply btype_eqb_eq in Heq; exact Heq | reflexivity].
Qed.

(* ========================================================================= *)
(* 4. CompCert-faithful expression, lvalue, and statement lowering           *)
(* ========================================================================= *)

Definition is_float_binop_ok (op : bbinop) : bool :=
  match op with
  | BAdd | BSub | BMul | BDiv | BEq | BNe | BLt | BLe | BGt | BGe => true
  | _ => false
  end.

Definition check_binop_types (op : bbinop) (t1 t2 ty : btype) : bool :=
  if btype_volatile ty then false
  else
    match t1, t2, ty with
    | BTfloat BF64 false, BTfloat BF64 false, BTfloat BF64 false
    | BTfloat BF64 false, BTfloat BF64 false, BTint BI32 BSigned false
    | BTfloat BF32 false, BTfloat BF32 false, BTfloat BF32 false
    | BTfloat BF32 false, BTfloat BF32 false, BTint BI32 BSigned false => is_float_binop_ok op
    | BTfloat _ _, _, _ | _, BTfloat _ _, _ | _, _, BTfloat _ _ => false
    | _, _, _ => true
    end.

Definition resolve_field_addr (comps : list comp_desc) (base_ptr : clight_expr)
  (base_ty : btype) (fid : Z) (fty : btype) : validation_result (clight_expr * btype) :=
  match base_ty with
  | BTstruct cid false =>
      match lookup_comp comps cid with
      | Some c =>
          if cd_is_struct c && negb (cd_packed c) then
            match lookup_field (cd_fields c) fid with
            | Some f =>
                if negb (fd_is_bitfield f) && negb (btype_volatile fty) &&
                   btype_eqb (fd_type f) fty &&
                   Z.leb 0 (fd_offset f) && Z.leb (fd_offset f) i32_max then
                  let target_elem :=
                    match fty with
                    | BTarray et _ false => et
                    | BTstruct _ _ | BTunion _ _ => BTint BI8 BUnsigned false
                    | _ => fty
                    end in
                  VOk (add_byte_offset base_ptr (fd_offset f) target_elem, fty)
                else VErr (BitfieldUnsupported fid)
            | None => VErr (TypeOrSignednessMismatch 610)
            end
          else VErr (BitfieldUnsupported cid)
      | None => VErr (TypeOrSignednessMismatch 611)
      end
  | _ => VErr (TypeOrSignednessMismatch 612)
  end.

Fixpoint lower_expr (cfg : lower_config) (mem_vars : list Z)
  (e : clight_expr) (st : lower_state)
  : validation_result (clight_expr * list (Z * clight_expr * btype) * lower_state) :=
  match e with
  | KEConstInt v ty =>
      match ty with BTint _ _ false => VOk (KEConstInt v ty, nil, st) | _ => VErr (TypeOrSignednessMismatch 620) end
  | KEConstLong v ty =>
      match ty with BTlong _ false => VOk (KEConstLong v ty, nil, st) | _ => VErr (TypeOrSignednessMismatch 621) end
  | KEConstFloat32 b ty =>
      match ty with BTfloat BF32 false => VOk (KEConstFloat32 b ty, nil, st) | _ => VErr (VolatileMismatch 622) end
  | KEConstFloat64 b ty =>
      match ty with BTfloat BF64 false => VOk (KEConstFloat64 b ty, nil, st) | _ => VErr (VolatileMismatch 623) end
  | KETemp tid ty =>
      if Z.gtb tid 0 && negb (btype_volatile ty) then VOk (KETemp (tmp_cfg_id tid) ty, nil, st)
      else VErr (TypeOrSignednessMismatch 624)
  | KEVar vid ty =>
      if negb (Z.gtb vid 0) then VErr (TypeOrSignednessMismatch 624)
      else if btype_volatile ty then VErr (VolatileMismatch 624)
      else
        match ty with
        | BTarray et _ false =>
            if is_mem_var mem_vars vid then VOk (KETemp (var_cfg_id vid) (BTpointer et false), nil, st)
            else VErr (TypeOrSignednessMismatch 625)
        | BTstruct _ false | BTunion _ false =>
            if is_mem_var mem_vars vid then
              VOk (KETemp (var_cfg_id vid) (BTpointer (BTint BI8 BUnsigned false) false), nil, st)
            else VErr (TypeOrSignednessMismatch 626)
        | _ =>
            if is_mem_var mem_vars vid then
              if is_supported_mem_btype ty then
                let '(t, st1) := alloc_tmp st in
                VOk (KETemp t ty, [(t, KETemp (var_cfg_id vid) (BTpointer ty false), ty)], st1)
              else VErr (TypeOrSignednessMismatch 627)
            else if is_supported_mem_btype ty then VOk (KETemp (var_cfg_id vid) ty, nil, st)
            else VErr (TypeOrSignednessMismatch 628)
        end
  | KEAddrof inner ptr_ty =>
      match ptr_ty with
      | BTpointer et false =>
          vbind (lower_lval_addr cfg mem_vars inner st)
            (fun '(addr_e, _, loads, st1) => VOk (retype_ptr addr_e et, loads, st1))
      | _ => VErr (TypeOrSignednessMismatch 629)
      end
  | KEDeref pe elem_ty =>
      if is_supported_mem_btype elem_ty then
        vbind (lower_expr cfg mem_vars pe st)
          (fun '(kptr, loads, st1) =>
             match clight_typeof kptr with
             | BTpointer _ false =>
                 let '(t, st2) := alloc_tmp st1 in
                 VOk (KETemp t elem_ty, loads ++ [(t, kptr, elem_ty)], st2)
             | _ => VErr (TypeOrSignednessMismatch 630)
             end)
      else VErr (TypeOrSignednessMismatch 631)
  | KEField base fid fty =>
      vbind (lower_lval_addr cfg mem_vars base st)
        (fun '(base_ptr, base_ty, loads, st1) =>
           vbind (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid fty)
             (fun '(addr_e, fty') =>
                match fty' with
                | BTarray et _ false => VOk (retype_ptr addr_e et, loads, st1)
                | _ =>
                    if is_supported_mem_btype fty' then
                      let '(t, st2) := alloc_tmp st1 in
                      VOk (KETemp t fty', loads ++ [(t, addr_e, fty')], st2)
                    else VErr (TypeOrSignednessMismatch 613)
                end))
  | KEUnop op a ty =>
      match op with
      | BAbsfloat => VErr (TypeOrSignednessMismatch 632)
      | _ =>
          if btype_volatile ty then VErr (VolatileMismatch 632)
          else
            vbind (lower_expr cfg mem_vars a st)
              (fun '(ka, loads, st1) =>
                 match clight_typeof ka with
                 | BTfloat _ true => VErr (VolatileMismatch 632)
                 | _ => VOk (KEUnop op ka ty, loads, st1)
                 end)
      end
  | KEBinop op a b ty =>
      if btype_volatile ty then VErr (VolatileMismatch 633)
      else
        vbind (lower_expr cfg mem_vars a st)
          (fun '(ka, loads1, st1) =>
             vbind (lower_expr cfg mem_vars b st1)
               (fun '(kb, loads2, st2) =>
                  if check_binop_types op (clight_typeof ka) (clight_typeof kb) ty then
                    VOk (KEBinop op ka kb ty, loads1 ++ loads2, st2)
                  else VErr (TypeOrSignednessMismatch 633)))
  | KECast a ty =>
      if btype_volatile ty then VErr (VolatileMismatch 634)
      else if is_agg_btype ty then VErr (TypeOrSignednessMismatch 634)
      else
        vbind (lower_expr cfg mem_vars a st)
          (fun '(ka, loads, st1) =>
             let src_ty := clight_typeof ka in
             match src_ty with
             | BTfloat _ true => VErr (VolatileMismatch 634)
             | BTpointer _ false =>
                 match ty with
                 | BTpointer et false => VOk (retype_ptr ka et, loads, st1)
                 | _ => VOk (KECast ka ty, loads, st1)
                 end
             | _ =>
                 if btype_eqb src_ty ty && is_idempotent_cast_btype ty then VOk (ka, loads, st1)
                 else VOk (KECast ka ty, loads, st1)
             end)
  | KESizeof aty ty =>
      match ty with
      | BTlong _ false =>
          if btype_composites_closed_b (lc_composites cfg) aty then
            VOk (KEConstLong (cil_sizeof_type (lc_machdep cfg) (lc_composites cfg) aty) ty, nil, st)
          else VErr (MachdepMismatch 635)
      | _ => VErr (TypeOrSignednessMismatch 635)
      end
  | KEAlignof aty ty =>
      match ty with
      | BTlong _ false =>
          if btype_composites_closed_b (lc_composites cfg) aty then
            VOk (KEConstLong (cil_alignof_type (lc_machdep cfg) (lc_composites cfg) aty) ty, nil, st)
          else VErr (MachdepMismatch 636)
      | _ => VErr (TypeOrSignednessMismatch 636)
      end
  end
with lower_lval_addr (cfg : lower_config) (mem_vars : list Z)
  (lv : clight_expr) (st : lower_state)
  : validation_result (clight_expr * btype * list (Z * clight_expr * btype) * lower_state) :=
  match lv with
  | KEDeref pe ty =>
      if btype_volatile ty then VErr (VolatileMismatch 637)
      else
        vbind (lower_expr cfg mem_vars pe st)
          (fun '(kptr, loads, st1) =>
             match clight_typeof kptr with
             | BTpointer _ false => VOk (retype_ptr kptr ty, ty, loads, st1)
             | _ => VErr (TypeOrSignednessMismatch 637)
             end)
  | KEVar vid ty =>
      if Z.gtb vid 0 && negb (btype_volatile ty) && is_mem_var mem_vars vid then
        let pt :=
          match ty with
          | BTarray et _ false => BTpointer et false
          | BTstruct _ _ | BTunion _ _ => BTpointer (BTint BI8 BUnsigned false) false
          | _ => BTpointer ty false
          end in
        VOk (KETemp (var_cfg_id vid) pt, ty, nil, st)
      else VErr (TypeOrSignednessMismatch 638)
  | KEField base_lv fid fty =>
      vbind (lower_lval_addr cfg mem_vars base_lv st)
        (fun '(base_ptr, base_ty, loads, st1) =>
           vbind (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid fty)
             (fun '(addr_e, fty') => VOk (addr_e, fty', loads, st1)))
  | _ => VErr (TypeOrSignednessMismatch 639)
  end.

Fixpoint lower_expr_list (cfg : lower_config) (mem_vars : list Z)
  (es : list clight_expr) (st : lower_state)
  : validation_result (list clight_expr * list (Z * clight_expr * btype) * lower_state) :=
  match es with
  | nil => VOk (nil, nil, st)
  | e :: tl =>
      vbind (lower_expr cfg mem_vars e st)
        (fun '(ke, loads1, st1) =>
           vbind (lower_expr_list cfg mem_vars tl st1)
             (fun '(ktl, loads2, st2) => VOk (ke :: ktl, loads1 ++ loads2, st2)))
  end.

Fixpoint emit_loads (start_pc : Z) (loads : list (Z * clight_expr * btype))
  (st : lower_state) : Z * lower_state :=
  match loads with
  | nil => (start_pc, st)
  | (dst, ptr_e, elem_ty) :: tl =>
      let '(nxt, st1) := alloc_pc st in
      emit_loads nxt tl (emit_node start_pc (CILoad dst ptr_e elem_ty nxt) st1)
  end.

Definition is_branch_cmp_ty (t : btype) : bool :=
  match t with
  | BTint _ _ false | BTlong _ false | BTpointer _ false | BTfloat _ false => true
  | _ => false
  end.

Fixpoint emit_branch (br_pc : Z) (kc : clight_expr) (t_pc f_pc : Z)
  (st : lower_state) : lower_state :=
  match kc with
  | KEUnop BNotbool inner (BTint _ _ false) => emit_branch br_pc inner f_pc t_pc st
  | KEBinop op e1 e2 (BTint BI32 BSigned false) =>
      let t1 := clight_typeof e1 in
      let t2 := clight_typeof e2 in
      let ptr_ok :=
        match t1, t2 with
        | BTpointer _ _, _ | _, BTpointer _ _ => match op with BEq | BNe => true | _ => false end
        | _, _ => true
        end in
      if is_cmp_binop op && is_branch_cmp_ty t1 && is_branch_cmp_ty t2 && ptr_ok then
        emit_node br_pc (CIBranchCmp op e1 e2 t_pc f_pc) st
      else emit_node br_pc (CIBranchBool kc t_pc f_pc) st
  | _ => emit_node br_pc (CIBranchBool kc t_pc f_pc) st
  end.

Fixpoint switch_cases_valid (seen_keys : list Z) (seen_def : bool)
  (cases : list (option Z * clight_stmt)) : bool :=
  match cases with
  | nil => true
  | (None, _) :: tl => if seen_def then false else switch_cases_valid seen_keys true tl
  | (Some k, _) :: tl =>
      if z_in_list_b k seen_keys then false else switch_cases_valid (k :: seen_keys) seen_def tl
  end.

Fixpoint alloc_n_pcs {A : Type} (l : list A) (st : lower_state) : list Z * lower_state :=
  match l with
  | nil => (nil, st)
  | _ :: tl =>
      let '(pc, st1) := alloc_pc st in
      let '(pcs, st2) := alloc_n_pcs tl st1 in
      (pc :: pcs, st2)
  end.

Fixpoint build_switch_targets (cases : list (option Z * clight_stmt))
  (pcs : list Z) (fallback_def : Z) : list (Z * Z) * Z :=
  match cases, pcs with
  | (Some k, _) :: ctl, cpc :: ptl =>
      let '(ts, dp) := build_switch_targets ctl ptl fallback_def in ((k, cpc) :: ts, dp)
  | (None, _) :: ctl, cpc :: ptl =>
      let '(ts, _) := build_switch_targets ctl ptl fallback_def in (ts, cpc)
  | _, _ => (nil, fallback_def)
  end.

Definition lower_mem_store (cfg : lower_config) (mem_vars : list Z)
  (entry_pc next_pc : Z) (lhs rhs : clight_expr) (st : lower_state)
  : validation_result lower_state :=
  vbind (lower_lval_addr cfg mem_vars lhs st)
    (fun '(addr_e, elem_ty, loads1, st1) =>
       if is_supported_mem_btype elem_ty then
         vbind (lower_expr cfg mem_vars rhs st1)
           (fun '(kr, loads2, st2) =>
              let '(after, st3) := emit_loads entry_pc (loads1 ++ loads2) st2 in
              VOk (emit_node after (CIStore addr_e (cast_for_assign kr elem_ty) elem_ty next_pc) st3))
       else VErr (TypeOrSignednessMismatch 640)).

Definition is_skip_stmt (s : clight_stmt) : bool :=
  match s with KSSkip => true | _ => false end.

Lemma is_skip_stmt_true : forall s, is_skip_stmt s = true -> s = KSSkip.
Proof. destruct s; simpl; intro H; [reflexivity | discriminate ..]. Qed.

Fixpoint lower_stmt (cfg : lower_config) (mem_vars : list Z)
  (entry_pc next_pc : Z) (break_pc cont_pc : option Z)
  (s : clight_stmt) (st : lower_state) : validation_result lower_state :=
  match s with
  | KSSkip => VOk (emit_node entry_pc (CISkip next_pc) st)
  | KSSeq s1 s2 =>
      let '(mid, st1) := alloc_pc st in
      vbind (lower_stmt cfg mem_vars entry_pc mid break_pc cont_pc s1 st1)
        (fun st2 => lower_stmt cfg mem_vars mid next_pc break_pc cont_pc s2 st2)
  | KSSet tid rhs =>
      if Z.gtb tid 0 then
        vbind (lower_expr cfg mem_vars rhs st)
          (fun '(kr, loads, st1) =>
             let '(after, st2) := emit_loads entry_pc loads st1 in
             VOk (emit_node after (CISet (tmp_cfg_id tid) kr next_pc) st2))
      else VErr (TypeOrSignednessMismatch 641)
  | KSAssign lhs rhs =>
      match lhs with
      | KEVar vid ty =>
          if negb (is_mem_var mem_vars vid) then
            if Z.gtb vid 0 && is_supported_mem_btype ty then
              vbind (lower_expr cfg mem_vars rhs st)
                (fun '(kr, loads, st1) =>
                   let '(after, st2) := emit_loads entry_pc loads st1 in
                   VOk (emit_node after (CISet (var_cfg_id vid) (cast_for_assign kr ty) next_pc) st2))
            else VErr (TypeOrSignednessMismatch 642)
          else lower_mem_store cfg mem_vars entry_pc next_pc lhs rhs st
      | _ => lower_mem_store cfg mem_vars entry_pc next_pc lhs rhs st
      end
  | KSIf cond t_br e_br =>
      vbind (lower_expr cfg mem_vars cond st)
        (fun '(kc, loads, st1) =>
           let '(br_pc, st2) := emit_loads entry_pc loads st1 in
           let '(t_pc, st3) := alloc_pc st2 in
           let '(f_pc, st4) := alloc_pc st3 in
           let st5 := emit_branch br_pc kc t_pc f_pc st4 in
           vbind (lower_stmt cfg mem_vars t_pc next_pc break_pc cont_pc t_br st5)
             (fun st6 => lower_stmt cfg mem_vars f_pc next_pc break_pc cont_pc e_br st6))
  | KSLoop body inc =>
      let '(hdr_pc, st1) := alloc_pc st in
      let st2 := emit_node entry_pc (CISkip hdr_pc) st1 in
      if is_skip_stmt inc then
        lower_stmt cfg mem_vars hdr_pc hdr_pc (Some next_pc) (Some hdr_pc) body st2
      else
        let '(inc_pc, st3) := alloc_pc st2 in
        vbind (lower_stmt cfg mem_vars hdr_pc inc_pc (Some next_pc) (Some inc_pc) body st3)
          (fun st4 => lower_stmt cfg mem_vars inc_pc hdr_pc (Some next_pc) (Some hdr_pc) inc st4)
  | KSSwitch scrut cases =>
      if negb (switch_cases_valid nil false cases) then VErr (ControlFlowMismatch 603)
      else
        vbind (lower_expr cfg mem_vars scrut st)
          (fun '(kscrut, loads, st1) =>
             let '(sw_pc, st2) := emit_loads entry_pc loads st1 in
             let '(pcs, st3) := alloc_n_pcs cases st2 in
             let '(targets, def_pc) := build_switch_targets cases pcs next_pc in
             let st4 := emit_node sw_pc (CISwitch kscrut targets def_pc) st3 in
             (fix lower_cases (cs : list (option Z * clight_stmt)) (ps : list Z)
                (cur_st : lower_state) : validation_result lower_state :=
                match cs, ps with
                | nil, nil => VOk cur_st
                | (_, body) :: ctl, cpc :: ptl =>
                    let fall_pc := match ptl with npc :: _ => npc | nil => next_pc end in
                    vbind (lower_stmt cfg mem_vars cpc fall_pc (Some next_pc) cont_pc body cur_st)
                      (fun st' => lower_cases ctl ptl st')
                | _, _ => VErr (ControlFlowMismatch 604)
                end) cases pcs st4)
  | KSBreak => match break_pc with Some bp => VOk (emit_node entry_pc (CISkip bp) st) | None => VErr (ControlFlowMismatch 601) end
  | KSContinue => match cont_pc with Some cp => VOk (emit_node entry_pc (CISkip cp) st) | None => VErr (ControlFlowMismatch 602) end
  | KSReturn None => VOk (emit_node entry_pc CIReturnVoid st)
  | KSReturn (Some e) =>
      vbind (lower_expr cfg mem_vars e st)
        (fun '(ke, loads, st1) =>
           let '(after, st2) := emit_loads entry_pc loads st1 in
           VOk (emit_node after (CIReturn ke) st2))
  | KSCall ret_opt (KEVar fid _) args =>
      if negb (Z.gtb fid 0) then VErr (UnresolvedExtern fid)
      else
        vbind (lower_expr_list cfg mem_vars args st)
          (fun '(kargs, loads, st1) =>
             let '(after, st2) := emit_loads entry_pc loads st1 in
             match ret_opt with
             | None =>
                 if z_in_list_b fid (lc_pure_externs cfg) then
                   VOk (emit_node after (CIExternPure kargs next_pc) st2)
                 else if z_in_list_b fid (lc_verified_callees cfg) then
                   VOk (emit_node after (CICall None fid kargs next_pc) st2)
                 else VErr (UnresolvedExtern fid)
             | Some tid =>
                 if Z.gtb tid 0 && z_in_list_b fid (lc_verified_callees cfg) then
                   VOk (emit_node after (CICall (Some (tmp_cfg_id tid)) fid kargs next_pc) st2)
                 else VErr (UnresolvedExtern fid)
             end)
  | KSCall _ _ _ => VErr (UnresolvedExtern 0)
  | KSVolatileLoad _ _ _ => VErr (VolatileMismatch 643)
  | KSVolatileStore _ _ _ => VErr (VolatileMismatch 644)
  | KSAsm c => VErr (UnsupportedAsmOrGnuExt c)
  | KSGoto l => VErr (ControlFlowMismatch l)
  | KSLabel l _ => VErr (ControlFlowMismatch l)
  end.

Definition lower_clight_function (cfg : lower_config) (entry_env : abs_env)
  (kf : clight_function) : validation_result cfg_func :=
  let mem_vars := collect_mem_vars (lc_global_vars cfg) kf in
  let fbase := fresh_tmp_base (lc_global_vars cfg) kf in
  let init_st := mk_lower_state 2 fbase [mk_cfg_node 1 CIReturnVoid] in
  vbind (lower_stmt cfg mem_vars 0 1 None None (kf_body kf) init_st)
    (fun st' => VOk (mk_cfg_func 0 entry_env (ls_nodes st'))).

(* ========================================================================= *)
(* 5. State monotonicity, load-temp freshness, and expression typing proofs  *)
(* ========================================================================= *)

Definition ls_extends (st st' : lower_state) : Prop :=
  ls_next_pc st <= ls_next_pc st' /\
  ls_next_tmp st <= ls_next_tmp st' /\
  forall nd, In nd (ls_nodes st) -> In nd (ls_nodes st').

Lemma ls_extends_refl : forall st, ls_extends st st.
Proof. intro st; repeat split; try lia; auto. Qed.

Lemma ls_extends_trans : forall st1 st2 st3,
  ls_extends st1 st2 -> ls_extends st2 st3 -> ls_extends st1 st3.
Proof. intros st1 st2 st3 [? [? ?]] [? [? ?]]; repeat split; try lia; auto. Qed.

Lemma alloc_pc_mono : forall st pc st',
  alloc_pc st = (pc, st') -> pc = ls_next_pc st /\ ls_extends st st'.
Proof.
  intros st pc st' H. unfold alloc_pc in H. inversion H; subst.
  unfold ls_extends; simpl; repeat split; try lia; auto.
Qed.

Lemma alloc_tmp_mono : forall st t st',
  alloc_tmp st = (t, st') ->
  t = ls_next_tmp st /\ ls_next_tmp st' = ls_next_tmp st + 1 /\ ls_extends st st'.
Proof.
  intros st t st' H. unfold alloc_tmp in H. inversion H; subst.
  unfold ls_extends; simpl; repeat split; try lia; auto.
Qed.

Lemma emit_node_mono : forall pc ins st, ls_extends st (emit_node pc ins st).
Proof.
  intros pc ins st. unfold emit_node, ls_extends; simpl.
  repeat split; [lia | lia | intros nd Hin; right; exact Hin].
Qed.

Theorem emit_loads_app : forall pc l1 l2 st,
  emit_loads pc (l1 ++ l2) st =
  let '(mid, st1) := emit_loads pc l1 st in emit_loads mid l2 st1.
Proof.
  intros pc l1. revert pc.
  induction l1 as [|[[dst ptr] ty] tl IH]; intros pc l2 st; cbn [app emit_loads]; [reflexivity|].
  destruct (alloc_pc st) as [nxt st1]. apply IH.
Qed.

Theorem emit_loads_mono : forall start_pc loads st after_pc st',
  emit_loads start_pc loads st = (after_pc, st') -> ls_extends st st'.
Proof.
  intros start_pc loads. revert start_pc.
  induction loads as [|[[dst ptr] ty] tl IH]; intros start_pc st after_pc st' H; cbn [emit_loads] in H.
  - inversion H; subst; apply ls_extends_refl.
  - destruct (alloc_pc st) as [nxt st1] eqn:Ea.
    apply alloc_pc_mono in Ea; destruct Ea as [_ H1].
    eapply ls_extends_trans; [exact H1|].
    eapply ls_extends_trans; [apply emit_node_mono | eapply IH; exact H].
Qed.

Lemma emit_branch_mono : forall br_pc kc t_pc f_pc st,
  ls_extends st (emit_branch br_pc kc t_pc f_pc st).
Proof.
  intros br_pc kc. revert br_pc.
  induction kc; intros br_pc t_pc f_pc st; cbn [emit_branch]; try apply emit_node_mono.
  - destruct op; try apply emit_node_mono.
    destruct ty; try apply emit_node_mono.
    destruct vol; [apply emit_node_mono | apply IHkc].
  - destruct ty; try apply emit_node_mono.
    destruct sz, sg, vol; try apply emit_node_mono.
    destruct (_ && _); apply emit_node_mono.
Qed.

Lemma alloc_n_pcs_mono : forall A (l : list A) st pcs st',
  alloc_n_pcs l st = (pcs, st') -> ls_extends st st'.
Proof.
  intros A l. induction l as [|x tl IH]; intros st pcs st' H; cbn [alloc_n_pcs] in H.
  - inversion H; subst; apply ls_extends_refl.
  - destruct (alloc_pc st) as [pc st1] eqn:Ea.
    destruct (alloc_n_pcs tl st1) as [pcs1 st2] eqn:Er.
    inversion H; subst.
    apply alloc_pc_mono in Ea; destruct Ea as [_ H1].
    eapply ls_extends_trans; [exact H1 | eapply IH; exact Er].
Qed.

Definition load_dsts (loads : list (Z * clight_expr * btype)) : list Z :=
  map (fun x => fst (fst x)) loads.

Definition loads_fresh_in (lo hi : Z) (loads : list (Z * clight_expr * btype)) : Prop :=
  (forall dst ptr ty, In (dst, ptr, ty) loads -> lo <= dst < hi) /\ NoDup (load_dsts loads).

Lemma loads_fresh_in_nil : forall lo hi, loads_fresh_in lo hi nil.
Proof. intros lo hi; split; [intros ? ? ? H; contradiction | constructor]. Qed.

Lemma loads_fresh_in_single : forall t ptr ty, loads_fresh_in t (t + 1) [(t, ptr, ty)].
Proof.
  intros t ptr ty; split;
    [intros dst p et [H | []]; inversion H; subst; lia | constructor; [simpl; intuition | constructor]].
Qed.

Lemma in_load_dsts_exists : forall d loads,
  In d (load_dsts loads) -> exists ptr ty, In (d, ptr, ty) loads.
Proof.
  intros d loads Hin. unfold load_dsts in Hin. apply in_map_iff in Hin.
  destruct Hin as [[[dst ptr] ty] [Heq Hin]]; simpl in Heq; subst; exists ptr, ty; exact Hin.
Qed.

Lemma nodup_app_disjoint : forall (A : Type) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x tl IH]; intros l2 H1 H2 Hdisj; simpl; [exact H2|].
  inversion H1; subst. constructor.
  - rewrite in_app_iff; intros [Hin | Hin]; [contradiction | eapply Hdisj; [left; reflexivity | exact Hin]].
  - apply IH; [assumption | assumption | intros y Hy; apply Hdisj; right; exact Hy].
Qed.

Lemma loads_fresh_in_app : forall t0 t1 t2 l1 l2,
  t0 <= t1 -> t1 <= t2 -> loads_fresh_in t0 t1 l1 -> loads_fresh_in t1 t2 l2 ->
  loads_fresh_in t0 t2 (l1 ++ l2).
Proof.
  intros t0 t1 t2 l1 l2 H01 H12 [Hr1 Hnd1] [Hr2 Hnd2]. split.
  - intros dst ptr ty Hin. apply in_app_iff in Hin; destruct Hin as [Hin | Hin];
      [apply Hr1 in Hin | apply Hr2 in Hin]; lia.
  - unfold load_dsts; rewrite map_app. apply nodup_app_disjoint; try assumption.
    intros d H1 H2.
    apply in_load_dsts_exists in H1; destruct H1 as [? [? H1]].
    apply in_load_dsts_exists in H2; destruct H2 as [? [? H2]].
    apply Hr1 in H1; apply Hr2 in H2; lia.
Qed.

Lemma resolve_field_addr_inv : forall comps base_ptr base_ty fid fty addr_e fty',
  resolve_field_addr comps base_ptr base_ty fid fty = VOk (addr_e, fty') ->
  fty' = fty /\ btype_volatile fty = false /\ exists et, clight_typeof addr_e = BTpointer et false.
Proof.
  intros comps base_ptr base_ty fid fty addr_e fty' H. unfold resolve_field_addr in H.
  destruct base_ty; try discriminate; destruct vol; try discriminate.
  destruct (lookup_comp comps cid) as [c|]; try discriminate.
  destruct (cd_is_struct c && negb (cd_packed c)); try discriminate.
  destruct (lookup_field (cd_fields c) fid) as [f|]; try discriminate.
  destruct (negb (fd_is_bitfield f) && negb (btype_volatile fty) &&
            btype_eqb (fd_type f) fty && Z.leb 0 (fd_offset f) && Z.leb (fd_offset f) i32_max) eqn:E;
    try discriminate.
  inversion H; subst.
  repeat match goal with H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H' end.
  match goal with Hnv : negb (btype_volatile _) = true |- _ => apply negb_true_iff in Hnv end.
  repeat split; [assumption | eexists; apply add_byte_offset_typeof].
Qed.

Lemma is_supported_mem_btype_nonvol : forall t,
  is_supported_mem_btype t = true -> btype_volatile t = false.
Proof.
  intros t H. destruct t; simpl in *; try discriminate; destruct vol; try discriminate; reflexivity.
Qed.

Local Ltac split5 := split; [| split; [| split; [| split]]].

Local Ltac finish_leaf :=
  split5; try apply ls_extends_refl; try apply loads_fresh_in_nil;
    try reflexivity; try discriminate; try (intros; discriminate); auto.

Lemma lower_expr_lval_inv : forall cfg mem_vars e,
  (forall st ke loads st',
     lower_expr cfg mem_vars e st = VOk (ke, loads, st') ->
     ls_extends st st' /\
     loads_fresh_in (ls_next_tmp st) (ls_next_tmp st') loads /\
     btype_volatile (clight_typeof ke) = false /\
     (is_agg_btype (clight_typeof e) = false -> clight_typeof ke = clight_typeof e) /\
     (forall et n, clight_typeof e = BTarray et n false ->
        match e with KEVar _ _ | KEField _ _ _ => clight_typeof ke = BTpointer et false | _ => True end)) /\
  (forall st addr_e ty loads st',
     lower_lval_addr cfg mem_vars e st = VOk (addr_e, ty, loads, st') ->
     ls_extends st st' /\
     loads_fresh_in (ls_next_tmp st) (ls_next_tmp st') loads /\
     ty = clight_typeof e /\
     btype_volatile ty = false /\
     exists et, clight_typeof addr_e = BTpointer et false).
Proof.
  intros cfg mem_vars e.
  induction e; split; intros st;
    [ intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct vol; try discriminate; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct vol; try discriminate; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct fsz, vol; try discriminate; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct fsz, vol; try discriminate; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KEVar expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (Z.gtb id 0); cbn [negb] in H; cbn iota in H; [|discriminate];
      destruct (btype_volatile ty) eqn:Hvol; cbn iota in H; [discriminate|];
      destruct ty; simpl in Hvol; try subst vol; cbn [is_supported_mem_btype] in H; cbn iota in H;
      (destruct (is_mem_var mem_vars id); cbn iota in H; try discriminate);
      (try now (destruct (alloc_tmp st) as [t st1] eqn:Ea;
                apply alloc_tmp_mono in Ea; destruct Ea as [Ht [Hnt Hext]];
                inversion H; subst;
                split5; [exact Hext | rewrite Hnt; apply loads_fresh_in_single | reflexivity | intro; reflexivity | intros; discriminate]));
      inversion H; subst;
      (try now finish_leaf);
      split5; [apply ls_extends_refl | apply loads_fresh_in_nil | reflexivity | discriminate | intros et n Heq; inversion Heq; subst; reflexivity]
    | (* KEVar lval *)
      intros addr_e ty' loads st' H; cbn [lower_lval_addr] in H;
      destruct (Z.gtb id 0 && negb (btype_volatile ty) && is_mem_var mem_vars id) eqn:Ec; [|discriminate];
      inversion H; subst;
      apply andb_true_iff in Ec; destruct Ec as [Ec _];
      apply andb_true_iff in Ec; destruct Ec as [_ Hnv]; apply negb_true_iff in Hnv;
      split; [apply ls_extends_refl |
      split; [apply loads_fresh_in_nil |
      split; [reflexivity |
      split; [exact Hnv |
              destruct ty'; try (destruct vol); eexists; reflexivity]]]]
    | (* KETemp expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (Z.gtb tid 0 && negb (btype_volatile ty)) eqn:Ec; [|discriminate];
      apply andb_true_iff in Ec; destruct Ec as [_ Hnv]; apply negb_true_iff in Hnv;
      inversion H; subst;
      split5; [apply ls_extends_refl | apply loads_fresh_in_nil | exact Hnv | intro; reflexivity | intros; exact I]
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KEDeref expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (is_supported_mem_btype ty) eqn:Hs; [|discriminate];
      destruct (lower_expr cfg mem_vars e st) as [[[kptr loads1] st1]|] eqn:El; [|discriminate];
      cbn [vbind] in H; destruct (clight_typeof kptr) eqn:Ek; try discriminate; destruct vol; try discriminate;
      destruct (alloc_tmp st1) as [t st2] eqn:Ea;
      apply alloc_tmp_mono in Ea; destruct Ea as [Ht [Hnt Hext2]];
      inversion H; subst; destruct IHe as [IHe _]; apply IHe in El; destruct El as [Hext1 [Hfr1 _]];
      split5;
        [ eapply ls_extends_trans; [exact Hext1 | exact Hext2]
        | apply loads_fresh_in_app with (t1 := ls_next_tmp st1); [destruct Hext1 as [_ [? _]]; lia | lia | exact Hfr1 | rewrite Hnt; apply loads_fresh_in_single]
        | apply is_supported_mem_btype_nonvol; exact Hs
        | intro; reflexivity | intros; exact I ]
    | (* KEDeref lval *)
      intros addr_e ty' loads st' H; cbn [lower_lval_addr] in H;
      destruct (btype_volatile ty) eqn:Hvol; [discriminate|];
      destruct (lower_expr cfg mem_vars e st) as [[[kptr loads1] st1]|] eqn:El; [|discriminate];
      cbn [vbind] in H; destruct (clight_typeof kptr) eqn:Ek; try discriminate; destruct vol; try discriminate;
      inversion H; subst; destruct IHe as [IHe _]; apply IHe in El; destruct El as [Hext1 [Hfr1 _]];
      split; [exact Hext1 | split; [exact Hfr1 | split; [reflexivity | split; [exact Hvol | exists ty'; apply retype_ptr_typeof]]]]
    | (* KEAddrof expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct ty; try discriminate; destruct vol; try discriminate;
      destruct (lower_lval_addr cfg mem_vars e st) as [[[[addr_e ty0] loads1] st1]|] eqn:El; [|discriminate];
      cbn [vbind] in H; inversion H; subst; destruct IHe as [_ IHlv]; apply IHlv in El; destruct El as [Hext1 [Hfr1 _]];
      split5; [exact Hext1 | exact Hfr1 | rewrite retype_ptr_typeof; reflexivity | intro; apply retype_ptr_typeof | intros; discriminate]
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KEUnop expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct op; try discriminate;
      (destruct (btype_volatile ty) eqn:Hvol; [discriminate|]);
      (destruct (lower_expr cfg mem_vars e st) as [[[ka loads1] st1]|] eqn:El; [|discriminate]);
      cbn [vbind] in H;
      (destruct (clight_typeof ka); try (destruct vol; [discriminate|]));
      inversion H; subst; destruct IHe as [IHe _]; apply IHe in El; destruct El as [Hext1 [Hfr1 _]];
      (split5; [exact Hext1 | exact Hfr1 | exact Hvol | intro; reflexivity | intros; exact I])
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KEBinop expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (btype_volatile ty) eqn:Hvol; [discriminate|];
      destruct (lower_expr cfg mem_vars e1 st) as [[[ka loads1] st1]|] eqn:El1; [|discriminate]; cbn [vbind] in H;
      destruct (lower_expr cfg mem_vars e2 st1) as [[[kb loads2] st2]|] eqn:El2; [|discriminate]; cbn [vbind] in H;
      destruct (check_binop_types op (clight_typeof ka) (clight_typeof kb) ty); [|discriminate];
      inversion H; subst;
      destruct IHe1 as [IH1 _]; apply IH1 in El1; destruct El1 as [Hext1 [Hfr1 _]];
      destruct IHe2 as [IH2 _]; apply IH2 in El2; destruct El2 as [Hext2 [Hfr2 _]];
      split5;
        [ eapply ls_extends_trans; [exact Hext1 | exact Hext2]
        | apply loads_fresh_in_app with (t1 := ls_next_tmp st1); [destruct Hext1 as [_ [? _]]; lia | destruct Hext2 as [_ [? _]]; lia | exact Hfr1 | exact Hfr2]
        | exact Hvol | intro; reflexivity | intros; exact I ]
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KECast expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (btype_volatile ty) eqn:Hvol; [discriminate|];
      destruct (is_agg_btype ty); [discriminate|];
      destruct (lower_expr cfg mem_vars e st) as [[[ka loads1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H;
      destruct IHe as [IHe _]; apply IHe in El; destruct El as [Hext1 [Hfr1 [Hvol_ka _]]];
      destruct (clight_typeof ka) eqn:Ek; simpl in Hvol_ka; try subst vol; cbn iota beta zeta in H;
      (try now (destruct (btype_eqb _ ty && is_idempotent_cast_btype ty) eqn:Eid; cbn iota in H; inversion H; subst;
                [ apply andb_true_iff in Eid; destruct Eid as [Heq _]; apply btype_eqb_eq in Heq;
                  split5; [exact Hext1 | exact Hfr1 | rewrite Ek, Heq; exact Hvol | intro; rewrite Ek, Heq; reflexivity | intros; exact I]
                | split5; [exact Hext1 | exact Hfr1 | exact Hvol | intro; reflexivity | intros; exact I] ]));
      destruct ty; simpl in Hvol; try subst vol; cbn iota in H; inversion H; subst;
      (try now (split5; [exact Hext1 | exact Hfr1 | reflexivity | intro; reflexivity | intros; exact I]));
      split5; [exact Hext1 | exact Hfr1 | rewrite retype_ptr_typeof; reflexivity | intro; apply retype_ptr_typeof | intros; exact I]
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | (* KEField expr *)
      intros ke loads st' H; cbn [lower_expr] in H;
      destruct (lower_lval_addr cfg mem_vars e st) as [[[[base_ptr base_ty] loads1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H;
      destruct (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid ty) as [[addr_e fty']|] eqn:Ef; [|discriminate]; cbn [vbind] in H;
      apply resolve_field_addr_inv in Ef; destruct Ef as [? [Hvol _]]; subst fty';
      destruct IHe as [_ IHlv]; apply IHlv in El; destruct El as [Hext1 [Hfr1 _]];
      destruct ty; simpl in Hvol; try subst vol; cbn [is_supported_mem_btype] in H; cbn iota in H; try discriminate;
      (try now (destruct (alloc_tmp st1) as [t st2] eqn:Ea;
                apply alloc_tmp_mono in Ea; destruct Ea as [Ht [Hnt Hext2]];
                inversion H; subst;
                split5;
                  [ eapply ls_extends_trans; [exact Hext1 | exact Hext2]
                  | apply loads_fresh_in_app with (t1 := ls_next_tmp st1); [destruct Hext1 as [_ [? _]]; lia | lia | exact Hfr1 | rewrite Hnt; apply loads_fresh_in_single]
                  | reflexivity | intro; reflexivity | intros; discriminate ]));
      inversion H; subst;
      split5; [exact Hext1 | exact Hfr1 | rewrite retype_ptr_typeof; reflexivity | discriminate | intros et n Heq; inversion Heq; subst; apply retype_ptr_typeof]
    | (* KEField lval *)
      intros addr_e ty' loads st' H; cbn [lower_lval_addr] in H;
      destruct (lower_lval_addr cfg mem_vars e st) as [[[[base_ptr base_ty] loads1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H;
      destruct (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid ty) as [[addr_e' fty']|] eqn:Ef; [|discriminate]; cbn [vbind] in H;
      inversion H; subst; apply resolve_field_addr_inv in Ef; destruct Ef as [? [Hvol Hptr]]; subst;
      destruct IHe as [_ IHlv]; apply IHlv in El; destruct El as [Hext1 [Hfr1 _]];
      split; [exact Hext1 | split; [exact Hfr1 | split; [reflexivity | split; [exact Hvol | exact Hptr]]]]
    | intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct vol; try discriminate;
      destruct (btype_composites_closed_b (lc_composites cfg) arg_ty); [|discriminate]; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate
    | intros ke loads st' H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct vol; try discriminate;
      destruct (btype_composites_closed_b (lc_composites cfg) arg_ty); [|discriminate]; inversion H; subst; finish_leaf
    | intros ? ? ? ? H; cbn [lower_lval_addr] in H; discriminate ].
Qed.

Theorem lower_expr_mono : forall cfg mem_vars e st ke loads st',
  lower_expr cfg mem_vars e st = VOk (ke, loads, st') -> ls_extends st st'.
Proof. intros cfg mem_vars e st ke loads st' H; destruct (lower_expr_lval_inv cfg mem_vars e) as [He _]; apply He in H; intuition. Qed.

Theorem lower_lval_addr_mono : forall cfg mem_vars lv st addr_e ty loads st',
  lower_lval_addr cfg mem_vars lv st = VOk (addr_e, ty, loads, st') -> ls_extends st st'.
Proof. intros cfg mem_vars lv st addr_e ty loads st' H; destruct (lower_expr_lval_inv cfg mem_vars lv) as [_ Hlv]; apply Hlv in H; intuition. Qed.

Theorem lower_expr_loads_fresh : forall cfg mem_vars e st ke loads st',
  lower_expr cfg mem_vars e st = VOk (ke, loads, st') ->
  loads_fresh_in (ls_next_tmp st) (ls_next_tmp st') loads.
Proof. intros cfg mem_vars e st ke loads st' H; destruct (lower_expr_lval_inv cfg mem_vars e) as [He _]; apply He in H; intuition. Qed.

Theorem lower_lval_addr_loads_fresh : forall cfg mem_vars lv st addr_e ty loads st',
  lower_lval_addr cfg mem_vars lv st = VOk (addr_e, ty, loads, st') ->
  loads_fresh_in (ls_next_tmp st) (ls_next_tmp st') loads.
Proof. intros cfg mem_vars lv st addr_e ty loads st' H; destruct (lower_expr_lval_inv cfg mem_vars lv) as [_ Hlv]; apply Hlv in H; intuition. Qed.

Theorem lower_expr_typeof : forall cfg mem_vars e st ke loads st',
  lower_expr cfg mem_vars e st = VOk (ke, loads, st') ->
  btype_volatile (clight_typeof ke) = false /\
  (is_agg_btype (clight_typeof e) = false -> clight_typeof ke = clight_typeof e) /\
  (forall et n, clight_typeof e = BTarray et n false ->
     match e with KEVar _ _ | KEField _ _ _ => clight_typeof ke = BTpointer et false | _ => True end).
Proof. intros cfg mem_vars e st ke loads st' H; destruct (lower_expr_lval_inv cfg mem_vars e) as [He _]; apply He in H; intuition. Qed.

Theorem lower_lval_addr_typeof : forall cfg mem_vars lv st addr_e ty loads st',
  lower_lval_addr cfg mem_vars lv st = VOk (addr_e, ty, loads, st') ->
  ty = clight_typeof lv /\ btype_volatile ty = false /\
  exists et, clight_typeof addr_e = BTpointer et false.
Proof. intros cfg mem_vars lv st addr_e ty loads st' H; destruct (lower_expr_lval_inv cfg mem_vars lv) as [_ Hlv]; apply Hlv in H; intuition. Qed.

Theorem lower_expr_list_mono : forall cfg mem_vars es st kes loads st',
  lower_expr_list cfg mem_vars es st = VOk (kes, loads, st') ->
  ls_extends st st' /\ loads_fresh_in (ls_next_tmp st) (ls_next_tmp st') loads.
Proof.
  intros cfg mem_vars es. induction es as [|e tl IH]; intros st kes loads st' H; cbn [lower_expr_list] in H.
  - inversion H; subst; split; [apply ls_extends_refl | apply loads_fresh_in_nil].
  - destruct (lower_expr cfg mem_vars e st) as [[[ke loads1] st1]|] eqn:El1; [|discriminate]; simpl in H.
    destruct (lower_expr_list cfg mem_vars tl st1) as [[[ktl loads2] st2]|] eqn:El2; [|discriminate]; simpl in H.
    inversion H; subst.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ El1) as H1.
    pose proof (lower_expr_loads_fresh _ _ _ _ _ _ _ El1) as F1.
    apply IH in El2; destruct El2 as [H2 F2].
    split; [eapply ls_extends_trans; [exact H1 | exact H2]|].
    apply loads_fresh_in_app with (t1 := ls_next_tmp st1); [destruct H1 as [_ [? _]]; lia | destruct H2 as [_ [? _]]; lia | exact F1 | exact F2].
Qed.

Local Ltac ls_step H := eapply ls_extends_trans; [exact H |].

Lemma lower_mem_store_mono : forall cfg mem_vars ep np lhs rhs st st',
  lower_mem_store cfg mem_vars ep np lhs rhs st = VOk st' -> ls_extends st st'.
Proof.
  intros cfg mem_vars ep np lhs rhs st st' H. unfold lower_mem_store in H.
  destruct (lower_lval_addr cfg mem_vars lhs st) as [[[[addr_e et] l1] st1]|] eqn:E1; [|discriminate]; simpl in H.
  destruct (is_supported_mem_btype et); [|discriminate].
  destruct (lower_expr cfg mem_vars rhs st1) as [[[kr l2] st2]|] eqn:E2; [|discriminate]; simpl in H.
  destruct (emit_loads ep (l1 ++ l2) st2) as [after st3] eqn:Em.
  inversion H; subst.
  apply lower_lval_addr_mono in E1; apply lower_expr_mono in E2; apply emit_loads_mono in Em.
  ls_step E1; ls_step E2; ls_step Em; apply emit_node_mono.
Qed.

Theorem lower_stmt_mono : forall cfg mem_vars ep np bp cp s st st',
  lower_stmt cfg mem_vars ep np bp cp s st = VOk st' -> ls_extends st st'.
Proof.
  intros cfg mem_vars. fix IH 5. intros ep np bp cp s st st' H.
  destruct s as [|lhs rhs|tid rhs|ret fn_expr args|? ? ?|? ? ?|s1 s2|cond s_then s_else|body incr|cond cases| | |e|?|?|? ?];
    cbn [lower_stmt] in H; try discriminate.
  - inversion H; subst; apply emit_node_mono.
  - destruct lhs; try (eapply lower_mem_store_mono; exact H).
    destruct (is_mem_var mem_vars id); cbn [negb] in H; [eapply lower_mem_store_mono; exact H|].
    destruct (Z.gtb id 0 && is_supported_mem_btype ty); [|discriminate].
    destruct (lower_expr cfg mem_vars rhs st) as [[[kr loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em. inversion H; subst.
    apply lower_expr_mono in El; apply emit_loads_mono in Em.
    ls_step El; ls_step Em; apply emit_node_mono.
  - destruct (Z.gtb tid 0); [|discriminate].
    destruct (lower_expr cfg mem_vars rhs st) as [[[kr loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em. inversion H; subst.
    apply lower_expr_mono in El; apply emit_loads_mono in Em.
    ls_step El; ls_step Em; apply emit_node_mono.
  - destruct fn_expr; try discriminate. destruct (Z.gtb id 0); cbn [negb] in H; [|discriminate].
    destruct (lower_expr_list cfg mem_vars args st) as [[[kargs loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em.
    apply lower_expr_list_mono in El; destruct El as [H1 _]; apply emit_loads_mono in Em.
    destruct ret as [tid|].
    + destruct (Z.gtb tid 0 && z_in_list_b id (lc_verified_callees cfg)); [|discriminate].
      inversion H; subst; ls_step H1; ls_step Em; apply emit_node_mono.
    + destruct (z_in_list_b id (lc_pure_externs cfg));
        [inversion H; subst; ls_step H1; ls_step Em; apply emit_node_mono|].
      destruct (z_in_list_b id (lc_verified_callees cfg)); [|discriminate].
      inversion H; subst; ls_step H1; ls_step Em; apply emit_node_mono.
  - destruct (alloc_pc st) as [mid st1] eqn:Ea; apply alloc_pc_mono in Ea; destruct Ea as [_ H1].
    destruct (lower_stmt cfg mem_vars ep mid bp cp s1 st1) as [st2|] eqn:E1; [|discriminate]; cbn [vbind] in H.
    apply IH in E1; apply IH in H; ls_step H1; ls_step E1; exact H.
  - destruct (lower_expr cfg mem_vars cond st) as [[[kc loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [br_pc st2] eqn:Em.
    destruct (alloc_pc st2) as [t_pc st3] eqn:Ea1; destruct (alloc_pc st3) as [f_pc st4] eqn:Ea2.
    destruct (lower_stmt cfg mem_vars t_pc np bp cp s_then (emit_branch br_pc kc t_pc f_pc st4))
      as [st6|] eqn:Et; [|discriminate]; cbn [vbind] in H.
    apply lower_expr_mono in El; apply emit_loads_mono in Em.
    apply alloc_pc_mono in Ea1; destruct Ea1 as [_ H3]; apply alloc_pc_mono in Ea2; destruct Ea2 as [_ H4].
    pose proof (emit_branch_mono br_pc kc t_pc f_pc st4) as H5.
    apply IH in Et; apply IH in H.
    ls_step El; ls_step Em; ls_step H3; ls_step H4; ls_step H5; ls_step Et; exact H.
  - destruct (alloc_pc st) as [hdr_pc st1] eqn:Ea1; apply alloc_pc_mono in Ea1; destruct Ea1 as [_ H1].
    pose proof (emit_node_mono ep (CISkip hdr_pc) st1) as H2.
    destruct (is_skip_stmt incr).
    + apply IH in H; ls_step H1; ls_step H2; exact H.
    + destruct (alloc_pc (emit_node ep (CISkip hdr_pc) st1)) as [inc_pc st3] eqn:Ea2;
      apply alloc_pc_mono in Ea2; destruct Ea2 as [_ H3].
      destruct (lower_stmt cfg mem_vars hdr_pc inc_pc (Some np) (Some inc_pc) body st3) as [st4|] eqn:Eb;
        [|discriminate]; cbn [vbind] in H.
      apply IH in Eb; apply IH in H;
      ls_step H1; ls_step H2; ls_step H3; ls_step Eb; exact H.
  - destruct (switch_cases_valid nil false cases); cbn [negb] in H; [|discriminate].
    destruct (lower_expr cfg mem_vars cond st) as [[[kscrut loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [sw_pc st2] eqn:Em.
    destruct (alloc_n_pcs cases st2) as [pcs st3] eqn:En.
    destruct (build_switch_targets cases pcs np) as [targets def_pc].
    apply lower_expr_mono in El; apply emit_loads_mono in Em; apply alloc_n_pcs_mono in En.
    set (st4 := emit_node sw_pc (CISwitch kscrut targets def_pc) st3) in *.
    assert (H4 : ls_extends st3 st4) by apply emit_node_mono.
    ls_step El; ls_step Em; ls_step En; ls_step H4.
    clearbody st4. clear El Em En H4 targets def_pc kscrut loads sw_pc st st1 st2 st3.
    revert pcs st4 st' H.
    induction cases as [|[k b] ctl IHc]; intros ps cur_st res_st Hc;
      destruct ps as [|cpc ptl]; try discriminate.
    + inversion Hc; subst; apply ls_extends_refl.
    + cbn beta iota zeta in Hc.
      destruct (lower_stmt cfg mem_vars cpc (match ptl with npc :: _ => npc | nil => np end)
                  (Some np) cp b cur_st) as [st'0|] eqn:Eb; cbn [vbind] in Hc; [|discriminate].
      apply IH in Eb; apply IHc in Hc; ls_step Eb; exact Hc.
  - destruct bp; [inversion H; subst; apply emit_node_mono | discriminate].
  - destruct cp; [inversion H; subst; apply emit_node_mono | discriminate].
  - destruct e as [e|]; [|inversion H; subst; apply emit_node_mono].
    destruct (lower_expr cfg mem_vars e st) as [[[ke loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em. inversion H; subst.
    apply lower_expr_mono in El; apply emit_loads_mono in Em; ls_step El; ls_step Em; apply emit_node_mono.
Qed.
