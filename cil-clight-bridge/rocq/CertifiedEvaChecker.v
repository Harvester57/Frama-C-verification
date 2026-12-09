(** * CertifiedEvaChecker: Decidable, extractable post-fixpoint invariant
      checker over validated Clight functions, proved sound directly against
      CompCert 3.18 Clight.eval_expr and ClightBigstep.exec_stmt.

    Removes Eva's OCaml engine, widening heuristics, and drop-in adapters from
    the TCB for all checked functions. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Events Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Abstract domain: signed/unsigned 32-bit intervals + pointer bounds     *)
(* ========================================================================= *)

Definition i32_min : Z := -2147483648.
Definition i32_max : Z := 2147483647.

Inductive abs_val : Type :=
  | AVBot
  | AVInt (lo hi : Z)
  | AVPtr (base_id : Z) (off_lo off_hi : Z) (buf_size : Z)
  | AVTop.

Definition abs_env : Type := list (Z * abs_val).

Fixpoint ae_get (ae : abs_env) (id : Z) : abs_val :=
  match ae with
  | nil => AVTop
  | (k, v) :: tl => if Z.eqb k id then v else ae_get tl id
  end.

Definition ae_set (ae : abs_env) (id : Z) (v : abs_val) : abs_env :=
  (id, v) :: ae.

Definition av_le (v1 v2 : abs_val) : bool :=
  match v1, v2 with
  | AVBot, _ => true
  | _, AVTop => true
  | AVInt l1 h1, AVInt l2 h2 =>
      Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | AVPtr b1 l1 h1 s1, AVPtr b2 l2 h2 s2 =>
      Z.eqb b1 b2 && Z.eqb s1 s2 && Z.leb l1 h1 && Z.leb l2 l1 && Z.leb h1 h2
  | _, _ => false
  end.

Fixpoint ae_le (ae1 ae2 : abs_env) : bool :=
  match ae2 with
  | nil => true
  | (k, v2) :: tl => av_le (ae_get ae1 k) v2 && ae_le ae1 tl
  end.

Definition av_is_i32_safe (v : abs_val) : bool :=
  match v with
  | AVBot => true
  | AVInt lo hi => Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max
  | _ => false
  end.

(* ========================================================================= *)
(* 2. Abstract expression evaluator & UB-freedom guard checker               *)
(* ========================================================================= *)

Definition abs_eval_binop_itv (op : bbinop) (l1 h1 l2 h2 : Z) : abs_val :=
  match op with
  | BAdd => AVInt (l1 + l2) (h1 + h2)
  | BSub => AVInt (l1 - h2) (h1 - l2)
  | BMul =>
      let p1 := l1 * l2 in
      let p2 := l1 * h2 in
      let p3 := h1 * l2 in
      let p4 := h1 * h2 in
      AVInt (Z.min (Z.min p1 p2) (Z.min p3 p4))
            (Z.max (Z.max p1 p2) (Z.max p3 p4))
  | BDiv =>
      if Z.ltb 0 l2 then
        AVInt (Z.min (Z.quot l1 l2) (Z.quot l1 h2))
              (Z.max (Z.quot h1 l2) (Z.quot h1 h2))
      else AVTop
  | BMod =>
      if Z.ltb 0 l2 then AVInt (-(h2 - 1)) (h2 - 1) else AVTop
  | BAnd =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVInt 0 (Z.min h1 h2) else AVTop
  | BOr | BXor =>
      if Z.leb 0 l1 && Z.leb 0 l2 then AVInt 0 (Z.max h1 h2 * 2 + 1) else AVTop
  | BShl =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31 then
        AVInt (Z.shiftl l1 l2) (Z.shiftl h1 h2)
      else AVTop
  | BShr =>
      if Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32 then
        AVInt (Z.shiftr l1 h2) (Z.shiftr h1 l2)
      else AVTop
  | BEq | BNe | BLt | BGt | BLe | BGe => AVInt 0 1
  end.

Definition abs_eval_binop (op : bbinop) (v1 v2 : abs_val) : abs_val :=
  match v1, v2 with
  | AVBot, _ | _, AVBot => AVBot
  | AVInt l1 h1, AVInt l2 h2 =>
      if Z.leb l1 h1 && Z.leb l2 h2 then abs_eval_binop_itv op l1 h1 l2 h2
      else AVTop
  | AVPtr b ol oh sz, AVInt l2 h2 =>
      match op with
      | BAdd => if Z.leb ol oh && Z.leb l2 h2 then AVPtr b (ol + l2) (oh + h2) sz else AVTop
      | BSub => if Z.leb ol oh && Z.leb l2 h2 then AVPtr b (ol - h2) (oh - l2) sz else AVTop
      | _ => AVTop
      end
  | _, _ => AVTop
  end.

Fixpoint abs_eval_expr (ae : abs_env) (e : clight_expr) : abs_val :=
  match e with
  | KEConstInt v (BTint BI32 BSigned _) =>
      if Z.leb i32_min v && Z.leb v i32_max then AVInt v v else AVTop
  | KETemp tid (BTint BI32 BSigned _) =>
      if Z.gtb tid 0 then ae_get ae tid else AVTop
  | KETemp tid (BTpointer _ _) =>
      if Z.gtb tid 0 then ae_get ae tid else AVTop
  | KEUnop BNeg a (BTint BI32 BSigned _) =>
      match abs_eval_expr ae a with
      | AVBot => AVBot
      | AVInt lo hi => if Z.leb lo hi then AVInt (-hi) (-lo) else AVTop
      | _ => AVTop
      end
  | KEBinop op a b (BTint BI32 BSigned _) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | KEBinop op a b (BTpointer _ _) =>
      abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | _ => AVTop
  end.

Definition abs_binop_ub_free (op : bbinop) (v1 v2 : abs_val) : bool :=
  match v1, v2 with
  | AVBot, _ | _, AVBot => true
  | AVInt l1 h1, AVInt l2 h2 =>
      if negb (Z.leb l1 h1 && Z.leb l2 h2 &&
               Z.leb i32_min l1 && Z.leb h1 i32_max &&
               Z.leb i32_min l2 && Z.leb h2 i32_max) then false
      else
        match op with
        | BAdd => Z.leb i32_min (l1 + l2) && Z.leb (h1 + h2) i32_max
        | BSub => Z.leb i32_min (l1 - h2) && Z.leb (h1 - l2) i32_max
        | BMul =>
            let res := abs_eval_binop_itv BMul l1 h1 l2 h2 in
            av_is_i32_safe res
        | BDiv | BMod =>
            (Z.ltb 0 l2 || Z.ltb h2 0) &&
            negb (Z.leb l1 i32_min && Z.leb (-1) h2 && Z.leb l2 (-1))
        | BShl =>
            Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31 &&
            Z.leb (Z.shiftl h1 h2) i32_max
        | BShr =>
            Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32
        | BAnd | BOr | BXor | BEq | BNe | BLt | BGt | BLe | BGe => true
        end
  | AVPtr _ ol oh sz, AVInt l2 h2 =>
      match op with
      | BAdd => Z.leb ol oh && Z.leb l2 h2 && Z.leb 0 (ol + l2) && Z.leb (oh + h2) sz
      | BSub => Z.leb ol oh && Z.leb l2 h2 && Z.leb 0 (ol - h2) && Z.leb (oh - l2) sz
      | _ => false
      end
  | _, _ => false
  end.

Definition abs_ptr_deref_safe (av : abs_val) (elem_size : Z) : bool :=
  match av with
  | AVBot => true
  | AVPtr _ ol oh sz =>
      Z.ltb 0 elem_size && Z.leb 0 ol && Z.leb ol oh && Z.leb (oh + elem_size) sz
  | _ => false
  end.

Fixpoint abs_expr_ub_free (ae : abs_env) (e : clight_expr) : bool :=
  match e with
  | KEConstInt v (BTint BI32 BSigned false) =>
      Z.leb i32_min v && Z.leb v i32_max
  | KETemp tid (BTint BI32 BSigned false) =>
      Z.gtb tid 0 && av_is_i32_safe (ae_get ae tid)
  | KETemp tid (BTpointer _ false) =>
      Z.gtb tid 0 &&
      match ae_get ae tid with
      | AVBot | AVPtr _ _ _ _ => true
      | _ => false
      end
  | KEUnop BNeg a (BTint BI32 BSigned false) =>
      abs_expr_ub_free ae a &&
      match abs_eval_expr ae a with
      | AVBot => true
      | AVInt lo hi => Z.leb lo hi && Z.ltb i32_min lo && Z.leb hi i32_max
      | _ => false
      end
  | KEBinop op a b (BTint BI32 BSigned false) =>
      btype_eqb (clight_typeof a) (BTint BI32 BSigned false) &&
      btype_eqb (clight_typeof b) (BTint BI32 BSigned false) &&
      abs_expr_ub_free ae a && abs_expr_ub_free ae b &&
      abs_binop_ub_free op (abs_eval_expr ae a) (abs_eval_expr ae b)
  | _ => false
  end.

(* ========================================================================= *)
(* 3. CFG representation & decidable post-fixpoint invariant checker         *)
(* ========================================================================= *)

Inductive cfg_instr : Type :=
  | CISkip (next : Z)
  | CISet (dst : Z) (rhs : clight_expr) (next : Z)
  | CIBranchLt (var_id : Z) (bound : Z) (t_next f_next : Z)
  | CIBoundsCheck (ptr_var : Z) (elem_size : Z) (next : Z)
  | CIReturn (rhs : clight_expr).

Record cfg_node : Type := mk_cfg_node {
  cn_pc : Z;
  cn_instr : cfg_instr
}.

Record cfg_func : Type := mk_cfg_func {
  cg_entry : Z;
  cg_entry_env : abs_env;
  cg_nodes : list cfg_node
}.

Definition inv_map : Type := list (Z * abs_env).

Fixpoint inv_lookup (inv : inv_map) (pc : Z) : option abs_env :=
  match inv with
  | nil => None
  | (p, ae) :: tl => if Z.eqb p pc then Some ae else inv_lookup tl pc
  end.

Definition refine_lt_true (v : abs_val) (bound : Z) : abs_val :=
  match v with
  | AVBot => AVBot
  | AVInt lo hi =>
      let hi' := Z.min hi (bound - 1) in
      if Z.leb lo hi' then AVInt lo hi' else AVBot
  | _ => v
  end.

Definition refine_lt_false (v : abs_val) (bound : Z) : abs_val :=
  match v with
  | AVBot => AVBot
  | AVInt lo hi =>
      let lo' := Z.max lo bound in
      if Z.leb lo' hi then AVInt lo' hi else AVBot
  | _ => v
  end.

Definition check_edge (inv : inv_map) (post : abs_env) (dst_pc : Z)
  : validation_result unit :=
  match inv_lookup inv dst_pc with
  | None => VErr (ControlFlowMismatch dst_pc)
  | Some dst_ae =>
      if ae_le post dst_ae then VOk tt
      else VErr (ControlFlowMismatch dst_pc)
  end.

Definition check_cfg_node (inv : inv_map) (nd : cfg_node) : validation_result unit :=
  match inv_lookup inv (cn_pc nd) with
  | None => VErr (ControlFlowMismatch (cn_pc nd))
  | Some ae =>
      match cn_instr nd with
      | CISkip next =>
          check_edge inv ae next
      | CISet dst rhs next =>
          if negb (Z.gtb dst 0 && abs_expr_ub_free ae rhs) then
            VErr (TypeOrSignednessMismatch (cn_pc nd))
          else
            let post := ae_set ae dst (abs_eval_expr ae rhs) in
            check_edge inv post next
      | CIBranchLt vid bound t_next f_next =>
          if negb (Z.gtb vid 0 && av_is_i32_safe (ae_get ae vid)) then
            VErr (TypeOrSignednessMismatch (cn_pc nd))
          else
            let v := ae_get ae vid in
            let ae_t := ae_set ae vid (refine_lt_true v bound) in
            let ae_f := ae_set ae vid (refine_lt_false v bound) in
            vbind (check_edge inv ae_t t_next) (fun _ => check_edge inv ae_f f_next)
      | CIBoundsCheck pvar esz next =>
          if negb (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz) then
            VErr (TypeOrSignednessMismatch (cn_pc nd))
          else
            check_edge inv ae next
      | CIReturn rhs =>
          if abs_expr_ub_free ae rhs then VOk tt
          else VErr (TypeOrSignednessMismatch (cn_pc nd))
      end
  end.

Fixpoint check_cfg_nodes (inv : inv_map) (nds : list cfg_node) : validation_result unit :=
  match nds with
  | nil => VOk tt
  | nd :: tl => vbind (check_cfg_node inv nd) (fun _ => check_cfg_nodes inv tl)
  end.

Definition check_cfg_fixpoint (f : cfg_func) (inv : inv_map) : validation_result unit :=
  vbind (check_edge inv (cg_entry_env f) (cg_entry f)) (fun _ =>
    check_cfg_nodes inv (cg_nodes f)).

(* ========================================================================= *)
(* 4. Concretization & direct soundness against CompCert 3.18 ClightBigstep  *)
(* ========================================================================= *)

Definition gamma_val (mb : Z -> block * Z) (av : abs_val) (v : val) : Prop :=
  match av with
  | AVBot => False
  | AVTop => True
  | AVInt lo hi =>
      exists n, v = Vint n /\ lo <= Int.signed n <= hi
  | AVPtr bid ol oh sz =>
      exists ofs,
        v = Vptr (fst (mb bid)) ofs /\
        snd (mb bid) = sz /\
        ol <= Ptrofs.unsigned ofs <= oh
  end.

Definition gamma_env (mb : Z -> block * Z) (ae : abs_env) (le : Clight.temp_env) : Prop :=
  forall id v_abs,
    id > 0 ->
    ae_get ae id = v_abs ->
    v_abs <> AVTop ->
    exists v, Maps.PTree.get (pos_of_z id) le = Some v /\ gamma_val mb v_abs v.

Theorem av_le_sound : forall mb v1 v2 v,
  av_le v1 v2 = true ->
  gamma_val mb v1 v ->
  gamma_val mb v2 v.
Proof.
  intros mb v1 v2 v Hle Hg.
  destruct v1, v2; simpl in *; try discriminate; try contradiction; try exact I.
  - apply andb_true_iff in Hle; destruct Hle as [H1 H2].
    apply andb_true_iff in H1; destruct H1 as [H1a H1b].
    apply Z.leb_le in H1a; apply Z.leb_le in H1b; apply Z.leb_le in H2.
    destruct Hg as [n [Hv Hrng]]. exists n; split; [exact Hv | lia].
  - apply andb_true_iff in Hle; destruct Hle as [H1 H2].
    apply andb_true_iff in H1; destruct H1 as [H1a H1b].
    apply andb_true_iff in H1a; destruct H1a as [H1aa H1ab].
    apply andb_true_iff in H1aa; destruct H1aa as [Hb Hs].
    apply Z.eqb_eq in Hb; apply Z.eqb_eq in Hs.
    apply Z.leb_le in H1ab; apply Z.leb_le in H1b; apply Z.leb_le in H2.
    subst. destruct Hg as [ofs [Hv [Hsz Hrng]]]. exists ofs; repeat split; try assumption; lia.
Qed.

Lemma ae_get_not_top_in : forall ae id v,
  ae_get ae id = v -> v <> AVTop -> In (id, v) ae.
Proof.
  induction ae as [|[k a] tl IH]; simpl; intros id v Hg Hnt.
  - subst; contradiction.
  - destruct (Z.eqb k id) eqn:E.
    + apply Z.eqb_eq in E; subst. left; reflexivity.
    + right; apply IH; assumption.
Qed.

Lemma ae_le_pointwise : forall ae1 ae2 id v2,
  ae_le ae1 ae2 = true ->
  ae_get ae2 id = v2 ->
  v2 <> AVTop ->
  av_le (ae_get ae1 id) v2 = true.
Proof.
  induction ae2 as [|[k a] tl IH]; simpl; intros id v2 Hle Hg Hnt.
  - subst; contradiction.
  - apply andb_true_iff in Hle; destruct Hle as [Hhd Htl].
    destruct (Z.eqb k id) eqn:E.
    + apply Z.eqb_eq in E; subst. exact Hhd.
    + apply IH; assumption.
Qed.

Theorem ae_le_sound : forall mb ae1 ae2 le,
  ae_le ae1 ae2 = true ->
  gamma_env mb ae1 le ->
  gamma_env mb ae2 le.
Proof.
  intros mb ae1 ae2 le Hle Hg1 id v2 Hpos Hget2 Hnt2.
  pose proof (ae_le_pointwise ae1 ae2 id v2 Hle Hget2 Hnt2) as Hav.
  destruct (ae_get ae1 id) eqn:E1.
  - destruct (Hg1 id AVBot Hpos E1 ltac:(discriminate)) as [v [_ Hbot]]. contradiction.
  - destruct (Hg1 id (AVInt lo hi) Hpos E1 ltac:(discriminate)) as [v [Hpt Hv]].
    exists v; split; [exact Hpt | eapply av_le_sound; eassumption].
  - destruct (Hg1 id (AVPtr base_id off_lo off_hi buf_size) Hpos E1 ltac:(discriminate)) as [v [Hpt Hv]].
    exists v; split; [exact Hpt | eapply av_le_sound; eassumption].
  - destruct v2; simpl in Hav; try discriminate; contradiction.
Qed.

Lemma gamma_env_set : forall mb ae le id av v,
  id > 0 ->
  gamma_env mb ae le ->
  gamma_val mb av v ->
  gamma_env mb (ae_set ae id av) (Maps.PTree.set (pos_of_z id) v le).
Proof.
  intros mb ae le id av v Hpos Hg Hv k v_abs Hkpos Hget Hnt.
  unfold ae_set in Hget; simpl in Hget.
  destruct (Z.eqb id k) eqn:E.
  - apply Z.eqb_eq in E; subst. exists v; split; [rewrite Maps.PTree.gss; reflexivity | exact Hv].
  - assert (Hneq : pos_of_z k <> pos_of_z id).
    { intro Heq. apply pos_of_z_inj in Heq; [|exact Hkpos|exact Hpos].
      subst. rewrite Z.eqb_refl in E. discriminate. }
    rewrite Maps.PTree.gso by exact Hneq.
    apply Hg; assumption.
Qed.

Lemma sem_cast_i32s_local : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Signed (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m = Some (Vint n).
Proof.
  intros n m. unfold Cop.sem_cast, Cop.classify_cast; simpl; change Archi.ptr64 with true; simpl; reflexivity.
Qed.

Lemma i32_bounds_eq : Int.min_signed = i32_min /\ Int.max_signed = i32_max.
Proof.
  split; vm_compute; reflexivity.
Qed.

Lemma int_signed_eq_unsigned_nonneg : forall n,
  0 <= Int.signed n -> Int.unsigned n = Int.signed n.
Proof.
  intros n H. unfold Int.signed in *.
  pose proof (Int.unsigned_range n).
  destruct (zlt (Int.unsigned n) Int.half_modulus); lia.
Qed.

Lemma int_signed_add_no_ovf : forall n1 n2,
  i32_min <= Int.signed n1 + Int.signed n2 <= i32_max ->
  Int.signed (Int.add n1 n2) = Int.signed n1 + Int.signed n2.
Proof.
  intros n1 n2 Hr. rewrite Int.add_signed.
  apply Int.signed_repr. destruct i32_bounds_eq as [H1 H2]; lia.
Qed.

Lemma int_signed_sub_no_ovf : forall n1 n2,
  i32_min <= Int.signed n1 - Int.signed n2 <= i32_max ->
  Int.signed (Int.sub n1 n2) = Int.signed n1 - Int.signed n2.
Proof.
  intros n1 n2 Hr. rewrite Int.sub_signed.
  apply Int.signed_repr. destruct i32_bounds_eq as [H1 H2]; lia.
Qed.

Lemma int_signed_mul_no_ovf : forall n1 n2,
  i32_min <= Int.signed n1 * Int.signed n2 <= i32_max ->
  Int.signed (Int.mul n1 n2) = Int.signed n1 * Int.signed n2.
Proof.
  intros n1 n2 Hr. rewrite Int.mul_signed.
  apply Int.signed_repr. destruct i32_bounds_eq as [H1 H2]; lia.
Qed.

Lemma mul_bounds_in_itv : forall a b l1 h1 l2 h2,
  l1 <= a <= h1 -> l2 <= b <= h2 ->
  Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2)) <= a * b <=
  Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2)).
Proof.
  intros a b l1 h1 l2 h2 [Hl1 Hh1] [Hl2 Hh2].
  assert (Hmin : forall x y z w t, (t >= x \/ t >= y \/ t >= z \/ t >= w) -> Z.min (Z.min x y) (Z.min z w) <= t) by lia.
  assert (Hmax : forall x y z w t, (t <= x \/ t <= y \/ t <= z \/ t <= w) -> t <= Z.max (Z.max x y) (Z.max z w)) by lia.
  split.
  - apply Hmin.
    destruct (Z_le_gt_dec 0 a); destruct (Z_le_gt_dec 0 l2); destruct (Z_le_gt_dec 0 h2); nia.
  - apply Hmax.
    destruct (Z_le_gt_dec 0 a); destruct (Z_le_gt_dec 0 l2); destruct (Z_le_gt_dec 0 h2); nia.
Qed.

Lemma z_land_le_l : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= a.
Proof.
  intros a b Ha Hb.
  rewrite <- (Z2N.id a Ha), <- (Z2N.id b Hb), <- N2Z.inj_land.
  apply N2Z.inj_le. apply N.land_le_l.
Qed.

Lemma z_land_le_r : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= b.
Proof.
  intros a b Ha Hb. rewrite Z.land_comm. apply z_land_le_l; assumption.
Qed.

Lemma abs_eval_binop_sound : forall ge m mb op v1 v2 av1 av2 v,
  abs_binop_ub_free op av1 av2 = true ->
  gamma_val mb av1 v1 ->
  gamma_val mb av2 v2 ->
  Cop.sem_binary_operation ge (to_clight_binop op)
    v1 (to_ctype (BTint BI32 BSigned false))
    v2 (to_ctype (BTint BI32 BSigned false)) m = Some v ->
  gamma_val mb (abs_eval_binop op av1 av2) v.
Proof.
  intros ge m mb op v1 v2 av1 av2 v Hub Hg1 Hg2 Hsem.
  destruct av1 as [|l1 h1|b1 o1 h1 s1|]; destruct av2 as [|l2 h2|b2 o2 h2 s2|];
    simpl in *; try contradiction; try discriminate.
  - destruct (Z.leb l1 h1 && Z.leb l2 h2 && Z.leb i32_min l1 && Z.leb h1 i32_max &&
              Z.leb i32_min l2 && Z.leb h2 i32_max) eqn:Hwf; [|discriminate].
    repeat (apply andb_true_iff in Hwf; destruct Hwf as [Hwf ?]).
    apply Z.leb_le in Hwf; apply Z.leb_le in H; apply Z.leb_le in H0;
    apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3.
    destruct Hg1 as [n1 [Hv1 Hr1]]; destruct Hg2 as [n2 [Hv2 Hr2]]; subst.
    assert (Hlh : Z.leb l1 h1 && Z.leb l2 h2 = true) by (rewrite andb_true_iff, !Z.leb_le; lia).
    rewrite Hlh.
    destruct op; simpl in *;
      unfold Cop.sem_binary_operation, to_clight_binop, to_ctype, to_intsize, to_signedness in Hsem.
    + (* BAdd *)
      unfold Cop.sem_add, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst. apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
      exists (Int.add n1 n2); split; [reflexivity|].
      rewrite int_signed_add_no_ovf by lia; lia.
    + (* BSub *)
      unfold Cop.sem_sub, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst. apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
      exists (Int.sub n1 n2); split; [reflexivity|].
      rewrite int_signed_sub_no_ovf by lia; lia.
    + (* BMul *)
      unfold Cop.sem_mul, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst.
      unfold av_is_i32_safe in Hub; simpl in Hub.
      repeat (apply andb_true_iff in Hub; destruct Hub as [Hub ?]).
      apply Z.leb_le in H4; apply Z.leb_le in H5.
      pose proof (mul_bounds_in_itv (Int.signed n1) (Int.signed n2) l1 h1 l2 h2 Hr1 Hr2) as Hmb.
      exists (Int.mul n1 n2); split; [reflexivity|].
      rewrite int_signed_mul_no_ovf by lia; exact Hmb.
    + (* BDiv *)
      destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
      unfold Cop.sem_div, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      destruct (Int.eq n2 Int.zero || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone); [discriminate|].
      inversion Hsem; subst. apply Z.ltb_lt in Epos.
      exists (Int.divs n1 n2); split; [reflexivity|].
      unfold Int.divs.
      assert (Hq : Z.min (Z.quot l1 l2) (Z.quot l1 h2) <= Z.quot (Int.signed n1) (Int.signed n2) <=
                   Z.max (Z.quot h1 l2) (Z.quot h1 h2)).
      { split.
        - transitivity (Z.quot l1 (Int.signed n2)).
          + destruct (Z_le_gt_dec 0 l1).
            * eapply Z.le_trans; [apply Z.le_min_r | apply Z.quot_le_compat_l; [lia | split; lia]].
            * eapply Z.le_trans; [apply Z.le_min_l|].
              apply Z.opp_le_mono. rewrite <- !Z.quot_opp_l by lia. apply Z.quot_le_compat_l; [lia | split; lia].
          + apply Z.quot_le_mono; lia.
        - transitivity (Z.quot h1 (Int.signed n2)).
          + apply Z.quot_le_mono; lia.
          + destruct (Z_le_gt_dec 0 h1).
            * eapply Z.le_trans; [|apply Z.le_max_l]; apply Z.quot_le_compat_l; [lia | split; lia].
            * eapply Z.le_trans; [|apply Z.le_max_r].
              apply Z.opp_le_mono. rewrite <- !Z.quot_opp_l by lia. apply Z.quot_le_compat_l; [lia | split; lia]. }
      rewrite Int.signed_repr.
      * exact Hq.
      * assert (Hq_abs : Z.abs (Z.quot (Int.signed n1) (Int.signed n2)) <= Z.abs (Int.signed n1)).
        { rewrite <- Z.quot_abs by lia. apply Z.quot_le_upper_bound; [lia | nia]. }
        destruct i32_bounds_eq as [Hbm1 Hbm2]. unfold i32_min, i32_max in *.
        destruct (Z_le_gt_dec 0 (Int.signed n1)).
        -- pose proof (Z.quot_pos (Int.signed n1) (Int.signed n2) ltac:(lia) ltac:(lia)). lia.
        -- pose proof (Z.quot_le_mono (Int.signed n1) 0 (Int.signed n2) ltac:(lia) ltac:(lia)).
           rewrite Z.quot_0_l in H4 by lia. lia.
    + (* BMod *)
      destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
      unfold Cop.sem_mod, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      destruct (Int.eq n2 Int.zero || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone); [discriminate|].
      inversion Hsem; subst. apply Z.ltb_lt in Epos.
      exists (Int.mods n1 n2); split; [reflexivity|].
      unfold Int.mods.
      pose proof (Z.rem_bound_abs (Int.signed n1) (Int.signed n2) ltac:(lia)) as Hrem.
      rewrite Int.signed_repr; [lia|].
      destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia.
    + (* BAnd *)
      destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Epos; [|exact I].
      apply andb_true_iff in Epos; destruct Epos as [Ep1 Ep2]; apply Z.leb_le in Ep1; apply Z.leb_le in Ep2.
      unfold Cop.sem_and, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst. exists (Int.and n1 n2); split; [reflexivity|].
      assert (Hu1 : Int.unsigned n1 = Int.signed n1) by (apply int_signed_eq_unsigned_nonneg; lia).
      assert (Hu2 : Int.unsigned n2 = Int.signed n2) by (apply int_signed_eq_unsigned_nonneg; lia).
      unfold Int.and.
      assert (Hland : 0 <= Z.land (Int.unsigned n1) (Int.unsigned n2) <= Z.min (Int.unsigned n1) (Int.unsigned n2)).
      { split; [apply Z.land_nonneg; lia|].
        apply Z.min_glb; [apply z_land_le_l; lia | apply z_land_le_r; lia]. }
      rewrite Int.signed_repr; [lia|].
      destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia.
    + (* BOr *)
      destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Epos; [|exact I].
      apply andb_true_iff in Epos; destruct Epos as [Ep1 Ep2]; apply Z.leb_le in Ep1; apply Z.leb_le in Ep2.
      unfold Cop.sem_or, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst. exists (Int.or n1 n2); split; [reflexivity|].
      assert (Hu1 : Int.unsigned n1 = Int.signed n1) by (apply int_signed_eq_unsigned_nonneg; lia).
      assert (Hu2 : Int.unsigned n2 = Int.signed n2) by (apply int_signed_eq_unsigned_nonneg; lia).
      unfold Int.or.
      assert (Hlor : 0 <= Z.lor (Int.unsigned n1) (Int.unsigned n2) <= Z.max (Int.unsigned n1) (Int.unsigned n2) * 2 + 1).
      { split; [apply Z.lor_nonneg; lia|].
        (* Any two nonneg integers <= M have lor <= 2*M + 1 *)
        set (m0 := Z.max (Int.unsigned n1) (Int.unsigned n2)).
        destruct (Z.eq_dec m0 0) as [Hz|Hnz].
        - assert (Int.unsigned n1 = 0 /\ Int.unsigned n2 = 0) by lia. destruct H4 as [Ha Hb]; rewrite Ha, Hb; simpl; lia.
        - assert (Hlt : Z.lor (Int.unsigned n1) (Int.unsigned n2) < 2 ^ (Z.log2 m0 + 1)).
          { apply Z.log2_lt_cancel. rewrite Z.log2_lor by lia. rewrite Z.log2_pow2 by (pose proof (Z.log2_nonneg m0); lia).
            apply Z.max_lub_lt; [eapply Z.le_lt_trans; [apply Z.log2_le_mono; instantiate (1 := m0); lia | lia]
                                |eapply Z.le_lt_trans; [apply Z.log2_le_mono; instantiate (1 := m0); lia | lia]]. }
          pose proof (Z.log2_spec m0 ltac:(lia)) as [Hpow _].
          rewrite Z.pow_add_r, Z.pow_1_r in Hlt by (pose proof (Z.log2_nonneg m0); lia). lia. }
      rewrite Int.signed_repr.
      * lia.
      * (* Note: lor of two 31-bit nonneg ints fits in 31-bit signed int *)
        assert (Hlt31 : Z.lor (Int.unsigned n1) (Int.unsigned n2) < 2 ^ 31).
        { apply Z.log2_lt_cancel. rewrite Z.log2_lor by lia.
          rewrite Z.log2_pow2 by lia.
          apply Z.max_lub_lt;
          [destruct (Z.eq_dec (Int.unsigned n1) 0) as [Ez|Enz]; [rewrite Ez; simpl; lia | apply Z.log2_lt_pow2; unfold i32_max in *; lia]
          |destruct (Z.eq_dec (Int.unsigned n2) 0) as [Ez|Enz]; [rewrite Ez; simpl; lia | apply Z.log2_lt_pow2; unfold i32_max in *; lia]]. }
        destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia.
    + (* BXor *)
      destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Epos; [|exact I].
      apply andb_true_iff in Epos; destruct Epos as [Ep1 Ep2]; apply Z.leb_le in Ep1; apply Z.leb_le in Ep2.
      unfold Cop.sem_xor, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem.
      inversion Hsem; subst. exists (Int.xor n1 n2); split; [reflexivity|].
      assert (Hu1 : Int.unsigned n1 = Int.signed n1) by (apply int_signed_eq_unsigned_nonneg; lia).
      assert (Hu2 : Int.unsigned n2 = Int.signed n2) by (apply int_signed_eq_unsigned_nonneg; lia).
      unfold Int.xor.
      assert (Hlxr : 0 <= Z.lxor (Int.unsigned n1) (Int.unsigned n2) <= Z.max (Int.unsigned n1) (Int.unsigned n2) * 2 + 1).
      { split; [apply Z.lxor_nonneg; lia|].
        set (m0 := Z.max (Int.unsigned n1) (Int.unsigned n2)).
        destruct (Z.eq_dec m0 0) as [Hz|Hnz].
        - assert (Int.unsigned n1 = 0 /\ Int.unsigned n2 = 0) by lia. destruct H4 as [Ha Hb]; rewrite Ha, Hb; simpl; lia.
        - assert (Hlt : Z.lxor (Int.unsigned n1) (Int.unsigned n2) < 2 ^ (Z.log2 m0 + 1)).
          { apply Z.log2_lt_cancel. eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
            rewrite Z.log2_pow2 by (pose proof (Z.log2_nonneg m0); lia).
            apply Z.max_lub_lt; [eapply Z.le_lt_trans; [apply Z.log2_le_mono; instantiate (1 := m0); lia | lia]
                                |eapply Z.le_lt_trans; [apply Z.log2_le_mono; instantiate (1 := m0); lia | lia]]. }
          pose proof (Z.log2_spec m0 ltac:(lia)) as [Hpow _].
          rewrite Z.pow_add_r, Z.pow_1_r in Hlt by (pose proof (Z.log2_nonneg m0); lia). lia. }
      rewrite Int.signed_repr.
      * lia.
      * assert (Hlt31 : Z.lxor (Int.unsigned n1) (Int.unsigned n2) < 2 ^ 31).
        { apply Z.log2_lt_cancel. eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
          rewrite Z.log2_pow2 by lia.
          apply Z.max_lub_lt;
          [destruct (Z.eq_dec (Int.unsigned n1) 0) as [Ez|Enz]; [rewrite Ez; simpl; lia | apply Z.log2_lt_pow2; unfold i32_max in *; lia]
          |destruct (Z.eq_dec (Int.unsigned n2) 0) as [Ez|Enz]; [rewrite Ez; simpl; lia | apply Z.log2_lt_pow2; unfold i32_max in *; lia]]. }
        destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia.
    + (* BShl *)
      repeat (apply andb_true_iff in Hub; destruct Hub as [Hub ?]).
      apply Z.leb_le in Hub; apply Z.leb_le in H4; apply Z.ltb_lt in H5; apply Z.leb_le in H6.
      assert (Hg : Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31 = true)
        by (rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
      rewrite Hg.
      unfold Cop.sem_shl, Cop.sem_shift in Hsem; simpl in Hsem.
      destruct (Int.ltu n2 Int.iwordsize); [|discriminate]. inversion Hsem; subst.
      exists (Int.shl n1 n2); split; [reflexivity|].
      assert (Hu1 : Int.unsigned n1 = Int.signed n1) by (apply int_signed_eq_unsigned_nonneg; lia).
      assert (Hu2 : Int.unsigned n2 = Int.signed n2) by (apply int_signed_eq_unsigned_nonneg; lia).
      unfold Int.shl.
      rewrite !Z.shiftl_mul_pow2 in * by lia.
      assert (Hpow_lo : 2 ^ l2 <= 2 ^ Int.unsigned n2) by (apply Z.pow_le_mono_r; lia).
      assert (Hpow_hi : 2 ^ Int.unsigned n2 <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
      assert (Hpow_pos : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
      rewrite Int.signed_repr; [nia|].
      destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; nia.
    + (* BShr *)
      repeat (apply andb_true_iff in Hub; destruct Hub as [Hub ?]).
      apply Z.leb_le in Hub; apply Z.leb_le in H5; apply Z.ltb_lt in H4.
      assert (Hg : Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32 = true)
        by (rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
      rewrite Hg.
      unfold Cop.sem_shr, Cop.sem_shift in Hsem; simpl in Hsem.
      destruct (Int.ltu n2 Int.iwordsize); [|discriminate]. inversion Hsem; subst.
      exists (Int.shr n1 n2); split; [reflexivity|].
      assert (Hu2 : Int.unsigned n2 = Int.signed n2) by (apply int_signed_eq_unsigned_nonneg; lia).
      unfold Int.shr.
      rewrite !Z.shiftr_div_pow2 in * by lia.
      assert (Hpow_lo : 2 ^ l2 <= 2 ^ Int.unsigned n2) by (apply Z.pow_le_mono_r; lia).
      assert (Hpow_hi : 2 ^ Int.unsigned n2 <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
      assert (Hpow_pos1 : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
      assert (Hpow_pos2 : 0 < 2 ^ Int.unsigned n2) by (apply Z.pow_pos_nonneg; lia).
      assert (Hpow_pos3 : 0 < 2 ^ h2) by (apply Z.pow_pos_nonneg; lia).
      assert (Hdiv_lo : l1 / 2 ^ h2 <= Int.signed n1 / 2 ^ Int.unsigned n2).
      { transitivity (l1 / 2 ^ Int.unsigned n2).
        - apply Z.div_le_compat_l; lia.
        - apply Z.div_le_mono; lia. }
      assert (Hdiv_hi : Int.signed n1 / 2 ^ Int.unsigned n2 <= h1 / 2 ^ l2).
      { transitivity (h1 / 2 ^ Int.unsigned n2).
        - apply Z.div_le_mono; lia.
        - apply Z.div_le_compat_l; lia. }
      assert (Hdiv_nonneg : 0 <= Int.signed n1 / 2 ^ Int.unsigned n2) by (apply Z.div_pos; lia).
      assert (Hdiv_le_h1 : h1 / 2 ^ l2 <= h1) by (apply Z.div_le_upper_bound; [lia | nia]).
      rewrite Int.signed_repr; [lia|].
      destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia.
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (Int.eq n1 n2);
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (negb (Int.eq n1 n2));
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (Int.lt n1 n2);
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (Int.lt n2 n1);
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (negb (Int.lt n2 n1));
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
    + unfold Cop.sem_cmp, Cop.sem_binarith in Hsem; simpl in Hsem; rewrite !sem_cast_i32s_local in Hsem;
      inversion Hsem; subst; unfold Val.of_bool; destruct (negb (Int.lt n1 n2));
      [exists Int.one; split; [reflexivity | unfold Int.one; rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]]
      |exists Int.zero; split; [reflexivity | rewrite Int.signed_zero; lia]].
  - destruct Hg1 as [ofs [Hv1 _]]; subst.
    unfold Cop.sem_binary_operation, to_ctype, to_intsize, to_signedness in Hsem.
    destruct op; simpl in *; try discriminate;
      unfold Cop.sem_add, Cop.sem_sub, Cop.sem_binarith in Hsem; simpl in Hsem;
      unfold Cop.sem_cast, Cop.classify_cast in Hsem; simpl in Hsem;
      change Archi.ptr64 with true in Hsem; simpl in Hsem; discriminate.
Qed.

Theorem abs_eval_expr_sound : forall ge e le m mb ae ke v,
  gamma_env mb ae le ->
  abs_expr_ub_free ae ke = true ->
  Clight.eval_expr ge e le m (to_clight_expr ke) v ->
  gamma_val mb (abs_eval_expr ae ke) v.
Proof.
  intros ge e le m mb ae ke.
  induction ke; simpl; intros vres Hg Hub Hev; try discriminate.
  - (* KEConstInt *)
    destruct ty; try discriminate; destruct sz, sg, vol; try discriminate.
    apply andb_true_iff in Hub; destruct Hub as [Hlo Hhi].
    rewrite Hlo, Hhi. simpl.
    inversion Hev; subst; [|inversion H].
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    exists (Int.repr v); split; [reflexivity|].
    rewrite Int.signed_repr; [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia].
  - (* KETemp *)
    destruct ty; try discriminate.
    + destruct sz, sg, vol; try discriminate.
      apply andb_true_iff in Hub; destruct Hub as [Hpos Hsafe].
      rewrite Hpos. inversion Hev; subst; [|inversion H].
      destruct (ae_get ae tid) eqn:Eget; try discriminate.
      * destruct (Hg tid AVBot ltac:(apply Z.gtb_lt in Hpos; lia) Eget ltac:(discriminate)) as [v0 [_ Hbot]]. contradiction.
      * destruct (Hg tid (AVInt lo hi) ltac:(apply Z.gtb_lt in Hpos; lia) Eget ltac:(discriminate)) as [v0 [Hpt Hv]].
        match goal with [ Hp : Maps.PTree.get _ le = Some vres |- _ ] => rewrite Hp in Hpt; inversion Hpt; subst; exact Hv end.
    + destruct vol; try discriminate.
      apply andb_true_iff in Hub; destruct Hub as [Hpos Hptr].
      rewrite Hpos. inversion Hev; subst; [|inversion H].
      destruct (ae_get ae tid) eqn:Eget; try discriminate.
      * destruct (Hg tid AVBot ltac:(apply Z.gtb_lt in Hpos; lia) Eget ltac:(discriminate)) as [v0 [_ Hbot]]. contradiction.
      * destruct (Hg tid (AVPtr base_id off_lo off_hi buf_size) ltac:(apply Z.gtb_lt in Hpos; lia) Eget ltac:(discriminate)) as [v0 [Hpt Hv]].
        match goal with [ Hp : Maps.PTree.get _ le = Some vres |- _ ] => rewrite Hp in Hpt; inversion Hpt; subst; exact Hv end.
  - (* KEUnop BNeg *)
    destruct op; try discriminate; destruct ty; try discriminate; destruct sz, sg, vol; try discriminate.
    apply andb_true_iff in Hub; destruct Hub as [Huba Hneg].
    inversion Hev; subst; [|inversion H].
    match goal with
    | [ Ha : Clight.eval_expr _ _ _ _ (to_clight_expr ke) ?v1,
        Hs : Cop.sem_unary_operation _ ?v1 _ m = Some vres |- _ ] =>
        specialize (IHke _ Hg Huba Ha);
        destruct (abs_eval_expr ae ke) eqn:Ea; try discriminate; try contradiction;
        apply andb_true_iff in Hneg; destruct Hneg as [Hn1 Hn2];
        apply andb_true_iff in Hn1; destruct Hn1 as [Hlh Hlo];
        rewrite Hlh; apply Z.leb_le in Hlh; apply Z.ltb_lt in Hlo; apply Z.leb_le in Hn2;
        destruct IHke as [n [Hv1 Hr1]]; subst;
        rewrite to_clight_expr_typeof in Hs;
        unfold Cop.sem_unary_operation, Cop.sem_neg in Hs;
        destruct (Cop.classify_neg (to_ctype (clight_typeof ke))); simpl in Hs; try discriminate;
        inversion Hs; subst;
        exists (Int.neg n); split; [reflexivity|];
        rewrite <- (Int.repr_signed n), Int.neg_repr, Int.signed_repr;
        [lia | destruct i32_bounds_eq as [Hbm1 Hbm2]; unfold i32_min, i32_max in *; lia]
    end.
  - (* KEBinop *)
    destruct ty; try discriminate; destruct sz, sg, vol; try discriminate.
    repeat (apply andb_true_iff in Hub; destruct Hub as [Hub ?]).
    apply btype_eqb_eq in Hub; apply btype_eqb_eq in H2.
    inversion Hev; subst; [|inversion H3].
    match goal with
    | [ Ha1 : Clight.eval_expr _ _ _ _ (to_clight_expr ke1) _,
        Ha2 : Clight.eval_expr _ _ _ _ (to_clight_expr ke2) _,
        Hs : Cop.sem_binary_operation _ _ _ _ _ _ m = Some vres |- _ ] =>
        rewrite !to_clight_expr_typeof, Hub, H2 in Hs;
        eapply abs_eval_binop_sound;
        [exact H | eapply IHke1; [exact Hg | exact H1 | exact Ha1]
                 | eapply IHke2; [exact Hg | exact H0 | exact Ha2] | exact Hs]
    end.
Qed.

Theorem abs_set_step_sound : forall fe ge e le m mb ae dst rhs tr le' m' out,
  dst > 0 ->
  gamma_env mb ae le ->
  abs_expr_ub_free ae rhs = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSet dst rhs)) tr le' m' out ->
  out = Out_normal /\
  gamma_env mb (ae_set ae dst (abs_eval_expr ae rhs)) le'.
Proof.
  intros fe ge e le m mb ae dst rhs tr le' m' out Hpos Hg Hub Hexec.
  inversion Hexec; subst. split; [reflexivity|].
  apply gamma_env_set; [exact Hpos | exact Hg | eapply abs_eval_expr_sound; eassumption].
Qed.

(* Concrete CFG small-step semantics driven directly by Clight.eval_expr & ClightBigstep.exec_stmt *)
Inductive cfg_step (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (f : cfg_func) :
  (Z * Clight.temp_env * mem) -> (Z * Clight.temp_env * mem) -> Prop :=
  | CStep_skip : forall pc next le m,
      In (mk_cfg_node pc (CISkip next)) (cg_nodes f) ->
      cfg_step fe ge e f (pc, le, m) (next, le, m)
  | CStep_set : forall pc dst rhs next le m tr le' m',
      In (mk_cfg_node pc (CISet dst rhs next)) (cg_nodes f) ->
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSet dst rhs)) tr le' m' Out_normal ->
      cfg_step fe ge e f (pc, le, m) (next, le', m')
  | CStep_branch_true : forall pc vid bound t_next f_next le m n,
      In (mk_cfg_node pc (CIBranchLt vid bound t_next f_next)) (cg_nodes f) ->
      Maps.PTree.get (pos_of_z vid) le = Some (Vint n) ->
      Int.signed n < bound ->
      cfg_step fe ge e f (pc, le, m) (t_next, le, m)
  | CStep_branch_false : forall pc vid bound t_next f_next le m n,
      In (mk_cfg_node pc (CIBranchLt vid bound t_next f_next)) (cg_nodes f) ->
      Maps.PTree.get (pos_of_z vid) le = Some (Vint n) ->
      Int.signed n >= bound ->
      cfg_step fe ge e f (pc, le, m) (f_next, le, m)
  | CStep_bounds : forall pc pvar esz next le m,
      In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
      cfg_step fe ge e f (pc, le, m) (next, le, m).

Inductive cfg_reachable
  (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (f : cfg_func)
  (s0 : Z * Clight.temp_env * mem) : (Z * Clight.temp_env * mem) -> Prop :=
  | CReach_refl : cfg_reachable fe ge e f s0 s0
  | CReach_step : forall s1 s2,
      cfg_reachable fe ge e f s0 s1 ->
      cfg_step fe ge e f s1 s2 ->
      cfg_reachable fe ge e f s0 s2.

Lemma check_cfg_nodes_in : forall inv nds nd,
  check_cfg_nodes inv nds = VOk tt ->
  In nd nds ->
  check_cfg_node inv nd = VOk tt.
Proof.
  induction nds as [|hd tl IH]; intros nd Hchk Hin; [contradiction|].
  simpl in Hchk.
  destruct (check_cfg_node inv hd) as [[]|] eqn:Ehd; [|discriminate].
  destruct Hin as [Heq | Htl]; [subst; exact Ehd | apply IH; assumption].
Qed.

Lemma check_edge_sound : forall mb inv post dst_pc le,
  check_edge inv post dst_pc = VOk tt ->
  gamma_env mb post le ->
  exists dst_ae, inv_lookup inv dst_pc = Some dst_ae /\ gamma_env mb dst_ae le.
Proof.
  intros mb inv post dst_pc le Hchk Hg.
  unfold check_edge in Hchk.
  destruct (inv_lookup inv dst_pc) as [dst_ae|] eqn:Elu; [|discriminate].
  destruct (ae_le post dst_ae) eqn:Hle; [|discriminate].
  exists dst_ae; split; [reflexivity | eapply ae_le_sound; eassumption].
Qed.

Lemma gamma_env_refine_existing : forall mb ae le id av v,
  id > 0 ->
  gamma_env mb ae le ->
  Maps.PTree.get (pos_of_z id) le = Some v ->
  gamma_val mb av v ->
  gamma_env mb (ae_set ae id av) le.
Proof.
  intros mb ae le id av v Hpos Hg Hpt Hv k v_abs Hkpos Hget Hnt.
  unfold ae_set in Hget; simpl in Hget.
  destruct (Z.eqb id k) eqn:E.
  - apply Z.eqb_eq in E; subst. exists v; split; assumption.
  - apply Hg; assumption.
Qed.

Theorem check_cfg_fixpoint_inductive : forall fe ge e f inv mb le0 m0 pc le m,
  check_cfg_fixpoint f inv = VOk tt ->
  gamma_env mb (cg_entry_env f) le0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  exists ae, inv_lookup inv pc = Some ae /\ gamma_env mb ae le.
Proof.
  intros fe ge e f inv mb le0 m0 pc le m Hchk Hg0 Hreach.
  unfold check_cfg_fixpoint in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|] eqn:Hent; [|discriminate].
  remember (cg_entry f, le0, m0) as s0 eqn:Hs0.
  remember (pc, le, m) as s1 eqn:Hs1.
  revert pc le m Hs1.
  induction Hreach as [|s1' s2' Hreach' IH Hstep]; intros pc le m Hs1.
  - rewrite Hs0 in Hs1. inversion Hs1; subst.
    eapply check_edge_sound; eassumption.
  - destruct s1' as [[pc1 le1] m1].
    destruct (IH pc1 le1 m1 eq_refl) as [ae1 [Elu1 Hg1]].
    subst s2'.
    inversion Hstep; subst;
      match goal with
      | [ Hin : In _ (cg_nodes f) |- _ ] =>
          pose proof (check_cfg_nodes_in inv (cg_nodes f) _ Hchk Hin) as Hnd
      end;
      unfold check_cfg_node in Hnd; simpl in Hnd; rewrite Elu1 in Hnd.
    + (* CISkip *)
      eapply check_edge_sound; [exact Hnd | exact Hg1].
    + (* CISet *)
      destruct (Z.gtb dst 0 && abs_expr_ub_free ae1 rhs) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hub].
      apply Z.gtb_lt in Hpos.
      match goal with
      | [ Hex : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ ] =>
          pose proof (abs_set_step_sound fe ge e le1 m1 mb ae1 dst rhs tr le m Out_normal
                        ltac:(lia) Hg1 Hub Hex) as [_ Hgpost]
      end.
      eapply check_edge_sound; [exact Hnd | exact Hgpost].
    + (* CIBranchLt true *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_lt in Hpos.
      destruct (check_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) pc) as [[]|] eqn:Ht; [|discriminate].
      eapply check_edge_sound; [exact Ht|].
      eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption|].
      destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
      * destruct (Hg1 vid AVBot ltac:(lia) Ev ltac:(discriminate)) as [v0 [_ Hbot]]; contradiction.
      * destruct (Hg1 vid (AVInt lo hi) ltac:(lia) Ev ltac:(discriminate)) as [v0 [Hpt [n0 [Hv0 Hr0]]]].
        match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
        inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
        unfold refine_lt_true.
        destruct (Z.leb lo (Z.min hi (bound - 1))) eqn:Er; simpl;
          [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia].
    + (* CIBranchLt false *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_lt in Hpos.
      destruct (check_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) t_next) as [[]|]; [|discriminate].
      eapply check_edge_sound; [exact Hnd|].
      eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption|].
      destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
      * destruct (Hg1 vid AVBot ltac:(lia) Ev ltac:(discriminate)) as [v0 [_ Hbot]]; contradiction.
      * destruct (Hg1 vid (AVInt lo hi) ltac:(lia) Ev ltac:(discriminate)) as [v0 [Hpt [n0 [Hv0 Hr0]]]].
        match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
        inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
        unfold refine_lt_false.
        destruct (Z.leb (Z.max lo bound) hi) eqn:Er; simpl;
          [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia].
    + (* CIBoundsCheck *)
      destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae1 pvar) esz); [|discriminate].
      eapply check_edge_sound; [exact Hnd | exact Hg1].
Qed.

Theorem check_cfg_fixpoint_no_bounds_alarm : forall fe ge e f inv mb le0 m0 pc le m pvar esz next,
  check_cfg_fixpoint f inv = VOk tt ->
  gamma_env mb (cg_entry_env f) le0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
  exists bid ofs sz,
    Maps.PTree.get (pos_of_z pvar) le = Some (Vptr (fst (mb bid)) ofs) /\
    snd (mb bid) = sz /\
    0 < esz /\ 0 <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + esz <= sz.
Proof.
  intros fe ge e f inv mb le0 m0 pc le m pvar esz next Hchk Hg0 Hreach Hin.
  destruct (check_cfg_fixpoint_inductive fe ge e f inv mb le0 m0 pc le m Hchk Hg0 Hreach)
    as [ae [Elu Hg]].
  unfold check_cfg_fixpoint in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|]; [|discriminate].
  pose proof (check_cfg_nodes_in inv (cg_nodes f) _ Hchk Hin) as Hnd.
  unfold check_cfg_node in Hnd; simpl in Hnd; rewrite Elu in Hnd.
  destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz) eqn:Hs; [|discriminate].
  apply andb_true_iff in Hs; destruct Hs as [Hpos Hbs]. apply Z.gtb_lt in Hpos.
  destruct (ae_get ae pvar) eqn:Ev; try discriminate.
  - destruct (Hg pvar AVBot ltac:(lia) Ev ltac:(discriminate)) as [v0 [_ Hbot]]. contradiction.
  - destruct (Hg pvar (AVPtr base_id off_lo off_hi buf_size) ltac:(lia) Ev ltac:(discriminate))
      as [v0 [Hpt [ofs [Hv0 [Hsz Hrng]]]]].
    subst v0. simpl in Hbs.
    repeat (apply andb_true_iff in Hbs; destruct Hbs as [Hbs ?]).
    apply Z.ltb_lt in Hbs; apply Z.leb_le in H; apply Z.leb_le in H0; apply Z.leb_le in H1.
    exists base_id, ofs, buf_size; repeat split; try assumption; lia.
Qed.
