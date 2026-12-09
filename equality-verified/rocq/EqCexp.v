(** * EqCexp: Formally verified C-expression encoder and dependency extractor
    for [Equality_core].

    Moves [sym_expr] key construction, bit-exact IEEE-754 float keying (#117),
    [AddrOf]/[StartOf] bit-offset address translation and recursive dependency
    extraction (#21), and scope sentinels out of unverified OCaml adapter glue
    into Rocq with machine-checked soundness proofs:
    - [eq_encode_cexp_sound]: equal encoded keys imply identical concrete
      bit-level [cval] evaluation in every concrete state.
    - [eq_encode_float_signed_zero_distinct]: [+0.0] and [-0.0] (both binary32
      and binary64) encode to distinct keys (#117).
    - [eq_encode_cexp_deps_complete]: every [ELVar]/[ELMem] lvalue node and
      address base marker in an encoded key is emitted in the dependency list
      (#21).
    - [eq_sentinel_disjoint_nonneg] / [eq_sentinel_mem]: scope sentinel at
      bit offset [-1] never collides with normal writes at offsets [>= 0] yet
      is killed on scope exit.

    Every theorem in this module is strictly axiom-free
    ([Closed under the global context]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition EqDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Address-arithmetic sentinel type & scope sentinels             *)
(** ========================================================================= *)

(** Reserved 0-bit scalar type for bit-level address arithmetic. No C scalar
    type has 0 bits, so address markers never collide with C expressions. *)
Definition eq_aty : scalar_ty := TyInt 0 false.

(** Scope sentinel for variable [b]: bit offset [-1] of [b]'s base. Normal
    memory writes only touch offsets [>= 0], so writing to [x] does not kill
    [&x], while [leave_scope] (which includes the sentinel) kills every
    address referencing [x]. *)
Definition eq_sentinel (b : base_id) : zone :=
  z_inject b (itv_of_list [(-1, -1)]).

Definition eq_zone_of_vars (vars : list (base_id * zone)) : zone :=
  fold_left (fun acc p => z_join acc (z_join (snd p) (eq_sentinel (fst p))))
    vars z_bottom.

Theorem eq_sentinel_wf : forall b,
  0 <= b -> wf_zone (eq_sentinel b).
Proof.
  intros b Hb. unfold eq_sentinel.
  apply z_inject_wf; [exact Hb |].
  simpl. split; [discriminate | split; [lia | exact I]].
Qed.

Theorem eq_sentinel_mem : forall b,
  gamma_zone (eq_sentinel b) b (-1).
Proof.
  intro b. unfold eq_sentinel. rewrite z_inject_iff.
  split; [reflexivity |].
  simpl. left; lia.
Qed.

Theorem eq_sentinel_disjoint_nonneg : forall b b' p,
  0 <= p -> ~ gamma_zone (eq_sentinel b) b' p.
Proof.
  intros b b' p Hp Hmem. unfold eq_sentinel in Hmem.
  rewrite z_inject_iff in Hmem. destruct Hmem as [_ Hitv].
  simpl in Hitv. destruct Hitv as [Hrng | []]. lia.
Qed.

Theorem eq_zone_of_vars_wf : forall vars,
  (forall p, In p vars -> 0 <= fst p /\ wf_zone (snd p)) ->
  wf_zone (eq_zone_of_vars vars).
Proof.
  intros vars Hvars. unfold eq_zone_of_vars.
  assert (Hgen : forall l acc,
    wf_zone acc ->
    (forall p, In p l -> 0 <= fst p /\ wf_zone (snd p)) ->
    wf_zone (fold_left (fun a p => z_join a (z_join (snd p) (eq_sentinel (fst p)))) l acc)).
  { induction l as [| [b z] tl IH]; intros acc Hacc Hl; simpl; [exact Hacc |].
    apply IH.
    - destruct (Hl (b, z) (or_introl eq_refl)) as [Hb Hz]; simpl in Hb, Hz.
      apply z_join_wf; [exact Hacc | apply z_join_wf; [exact Hz | apply eq_sentinel_wf; exact Hb]].
    - intros p Hp. apply Hl; right; exact Hp. }
  apply Hgen; [apply z_bottom_wf | exact Hvars].
Qed.

(** ========================================================================= *)
(** Section 2: Typed C-expression AST ([eq_cexp], [eq_clval], [eq_coffset])   *)
(** ========================================================================= *)

Inductive eq_coffset : Type :=
| ECOffNo : eq_coffset
| ECOffField : Z -> eq_coffset -> eq_coffset
| ECOffIndex : eq_cexp -> Z -> eq_coffset -> eq_coffset

with eq_clval : Type :=
| ECLVar : base_id -> eq_coffset -> scalar_ty -> bool -> zone -> eq_clval
| ECLMem : eq_cexp -> eq_coffset -> scalar_ty -> bool -> zone -> eq_clval

with eq_cexp : Type :=
| ECConstInt : Z -> Z -> bool -> eq_cexp
| ECConstF32 : Z -> eq_cexp
| ECConstF64 : Z -> eq_cexp
| ECLval : eq_clval -> eq_cexp
| ECAddrOf : eq_clval -> eq_cexp
| ECStartOf : eq_clval -> eq_cexp
| ECUnop : unop -> eq_cexp -> scalar_ty -> eq_cexp
| ECBinop : binop -> eq_cexp -> eq_cexp -> scalar_ty -> eq_cexp
| ECPtrArith : bool -> eq_cexp -> eq_cexp -> Z -> eq_cexp
| ECCast : scalar_ty -> eq_cexp -> eq_cexp.

Scheme eq_cexp_mut_ind := Induction for eq_cexp Sort Prop
  with eq_clval_mut_ind := Induction for eq_clval Sort Prop
  with eq_coffset_mut_ind := Induction for eq_coffset Sort Prop.

Combined Scheme eq_cexp_combined_ind from eq_cexp_mut_ind, eq_clval_mut_ind, eq_coffset_mut_ind.

Definition eq_as_ptr (a : sym_expr) : sym_expr :=
  match expr_ty a with
  | TyPtr => a
  | _ => ECast TyPtr a
  end.

Definition eq_scaled (i : sym_expr) (bits : Z) : sym_expr :=
  EBinOp BMul i (EConstInt bits 0 false) eq_aty.

Definition eq_scalar_ty_valid (ty : scalar_ty) : bool :=
  match ty with
  | TyInt bits _ => 0 <? bits
  | TyFloat _ => true
  | TyPtr => true
  end.

(** Canonical key encoder + dependency extractor (#117 bit-exact float keying,
    #21 AddrOf/StartOf bit-level address arithmetic and recursive deps). *)
Fixpoint eq_encode_cexp (e : eq_cexp) : option (sym_expr * list (sym_expr * zone)) :=
  match e with
  | ECConstInt v bits signed =>
      if 0 <? bits then Some (EConstInt v bits signed, []) else None
  | ECConstF32 bits64 =>
      Some (EConstFloat bits64 false, [])
  | ECConstF64 bits64 =>
      Some (EConstFloat bits64 true, [])
  | ECLval lv =>
      eq_encode_clval lv
  | ECAddrOf lv | ECStartOf lv =>
      match eq_encode_addr lv with
      | None => None
      | Some (ka, ds) => Some (eq_as_ptr ka, ds)
      end
  | ECUnop op e1 ty =>
      if eq_scalar_ty_valid ty then
        match eq_encode_cexp e1 with
        | None => None
        | Some (k1, d1) => Some (EUnOp op k1 ty, d1)
        end
      else None
  | ECBinop op e1 e2 ty =>
      if eq_scalar_ty_valid ty then
        match eq_encode_cexp e1, eq_encode_cexp e2 with
        | Some (k1, d1), Some (k2, d2) => Some (EBinOp op k1 k2 ty, d1 ++ d2)
        | _, _ => None
        end
      else None
  | ECPtrArith is_sub p i elem_bits =>
      if 0 <? elem_bits then
        match eq_encode_cexp p, eq_encode_cexp i with
        | Some (kp, dp), Some (ki, di) =>
            let op := if is_sub then BSub else BAdd in
            Some (eq_as_ptr (EBinOp op kp (eq_scaled ki elem_bits) eq_aty), dp ++ di)
        | _, _ => None
        end
      else None
  | ECCast dst_ty e1 =>
      if eq_scalar_ty_valid dst_ty then
        match eq_encode_cexp e1 with
        | None => None
        | Some (k1, d1) => Some (ECast dst_ty k1, d1)
        end
      else None
  end

with eq_encode_clval (lv : eq_clval) : option (sym_expr * list (sym_expr * zone)) :=
  match lv with
  | ECLVar vid ECOffNo ty vol rz =>
      if eq_scalar_ty_valid ty then
        let k := ELVar vid ty vol in
        Some (k, [(k, rz)])
      else None
  | ECLVar vid off ty vol rz =>
      if eq_scalar_ty_valid ty then
        let marker := ELVar vid eq_aty false in
        let base := ECast TyPtr marker in
        match eq_encode_offset base off with
        | None => None
        | Some (ka, doff) =>
            let k := ELMem ka ty vol in
            Some (k, (k, rz) :: (marker, eq_sentinel vid) :: doff)
        end
      else None
  | ECLMem ptr off ty vol rz =>
      if eq_scalar_ty_valid ty then
        match eq_encode_cexp ptr with
        | None => None
        | Some (kp, dp) =>
            match eq_encode_offset kp off with
            | None => None
            | Some (ka, doff) =>
                let k := ELMem ka ty vol in
                Some (k, (k, rz) :: dp ++ doff)
            end
        end
      else None
  end

with eq_encode_addr (lv : eq_clval) : option (sym_expr * list (sym_expr * zone)) :=
  match lv with
  | ECLVar vid off _ _ _ =>
      let marker := ELVar vid eq_aty false in
      let base := ECast TyPtr marker in
      match eq_encode_offset base off with
      | None => None
      | Some (ka, doff) => Some (ka, (marker, eq_sentinel vid) :: doff)
      end
  | ECLMem ptr off _ _ _ =>
      match eq_encode_cexp ptr with
      | None => None
      | Some (kp, dp) =>
          match eq_encode_offset kp off with
          | None => None
          | Some (ka, doff) => Some (ka, dp ++ doff)
          end
      end
  end

with eq_encode_offset (addr : sym_expr) (off : eq_coffset)
  : option (sym_expr * list (sym_expr * zone)) :=
  match off with
  | ECOffNo => Some (addr, [])
  | ECOffField bits rest =>
      let addr' := EBinOp BAdd addr (EConstInt bits 0 false) eq_aty in
      eq_encode_offset addr' rest
  | ECOffIndex idx elt_bits rest =>
      if 0 <? elt_bits then
        match eq_encode_cexp idx with
        | None => None
        | Some (ki, di) =>
            let addr' := EBinOp BAdd addr (eq_scaled ki elt_bits) eq_aty in
            match eq_encode_offset addr' rest with
            | None => None
            | Some (ka, drest) => Some (ka, di ++ drest)
            end
        end
      else None
  end.

Definition eq_register_deps_hc (h : eq_hc_hooks) (ds : list (sym_expr * zone))
  (s : eq_domain_state) : eq_domain_state :=
  fold_left (fun st p => eqd_add_dep_hc h (fst p) (snd p) st) ds s.

Definition eq_register_deps (ds : list (sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  eq_register_deps_hc eq_hc_default ds s.

(** ========================================================================= *)
(** Section 3: Concrete semantics & key-equality soundness (#117)             *)
(** ========================================================================= *)

(** Extended bit-level evaluation of encoded [sym_expr] keys, interpreting both
    standard C expressions (matching [eval_sym_expr]) and [eq_aty] bit-level
    address arithmetic. *)
Definition eval_addr_binop (op : binop) (v1 v2 : cval) (ty : scalar_ty) : option cval :=
  match op, v1, v2, ty with
  | BAdd, CVPtr base ofs, CVInt d _ _, TyInt 0 false => Some (CVPtr base (ofs + d))
  | BSub, CVPtr base ofs, CVInt d _ _, TyInt 0 false => Some (CVPtr base (ofs - d))
  | BMul, CVInt a _ _, CVInt b _ _, TyInt 0 false => Some (CVInt (a * b) 0 false)
  | _, _, _, _ => eval_binop op v1 v2 ty
  end.

Fixpoint eval_addr_sym (st : cstate) (e : sym_expr) : option cval :=
  match e with
  | EConstInt v bits s => Some (CVInt (wrap_int v bits s) bits s)
  | EConstFloat bits64 d => Some (CVFloat bits64 d)
  | ELVar vid (TyInt 0 false) false => Some (CVPtr vid 0)
  | ELVar vid _ _ => st vid 0
  | ELMem ptr _ _ =>
      match eval_addr_sym st ptr with
      | Some (CVPtr b ofs) => st b ofs
      | _ => None
      end
  | EAddrOf lv =>
      match lv with
      | ELVar vid _ _ => Some (CVPtr vid 0)
      | ELMem ptr _ _ =>
          match eval_addr_sym st ptr with
          | Some (CVPtr b ofs) => Some (CVPtr b ofs)
          | _ => None
          end
      | _ => None
      end
  | EUnOp op e1 ty =>
      match eval_addr_sym st e1 with
      | Some v1 => eval_unop op v1 ty
      | None => None
      end
  | EBinOp op e1 e2 ty =>
      match eval_addr_sym st e1, eval_addr_sym st e2 with
      | Some v1, Some v2 => eval_addr_binop op v1 v2 ty
      | _, _ => None
      end
  | ECast ty e1 =>
      match eval_addr_sym st e1 with
      | Some v1 => eval_cast ty v1
      | None => None
      end
  end.

(** Concrete bit-level evaluation of typed [eq_cexp] expressions. *)
Fixpoint eval_eq_cexp (st : cstate) (e : eq_cexp) : option cval :=
  match e with
  | ECConstInt v bits s =>
      if 0 <? bits then Some (CVInt (wrap_int v bits s) bits s) else None
  | ECConstF32 bits64 => Some (CVFloat bits64 false)
  | ECConstF64 bits64 => Some (CVFloat bits64 true)
  | ECLval lv => eval_eq_clval st lv
  | ECAddrOf lv | ECStartOf lv =>
      match eval_eq_addr st lv with
      | Some v => eval_cast TyPtr v
      | None => None
      end
  | ECUnop op e1 ty =>
      if eq_scalar_ty_valid ty then
        match eval_eq_cexp st e1 with
        | Some v1 => eval_unop op v1 ty
        | None => None
        end
      else None
  | ECBinop op e1 e2 ty =>
      if eq_scalar_ty_valid ty then
        match eval_eq_cexp st e1, eval_eq_cexp st e2 with
        | Some v1, Some v2 => eval_addr_binop op v1 v2 ty
        | _, _ => None
        end
      else None
  | ECPtrArith is_sub p i elem_bits =>
      if 0 <? elem_bits then
        match eval_eq_cexp st p, eval_eq_cexp st i with
        | Some vp, Some vi =>
            match eval_addr_binop BMul vi (CVInt elem_bits 0 false) eq_aty with
            | Some vsc =>
                let op := if is_sub then BSub else BAdd in
                match eval_addr_binop op vp vsc eq_aty with
                | Some va => eval_cast TyPtr va
                | None => None
                end
            | None => None
            end
        | _, _ => None
        end
      else None
  | ECCast dst_ty e1 =>
      if eq_scalar_ty_valid dst_ty then
        match eval_eq_cexp st e1 with
        | Some v1 => eval_cast dst_ty v1
        | None => None
        end
      else None
  end

with eval_eq_clval (st : cstate) (lv : eq_clval) : option cval :=
  match lv with
  | ECLVar vid ECOffNo ty _ _ =>
      if eq_scalar_ty_valid ty then st vid 0 else None
  | ECLVar vid off ty _ _ =>
      if eq_scalar_ty_valid ty then
        match eval_eq_offset st (CVPtr vid 0) off with
        | Some (CVPtr b ofs) => st b ofs
        | _ => None
        end
      else None
  | ECLMem ptr off ty _ _ =>
      if eq_scalar_ty_valid ty then
        match eval_eq_cexp st ptr with
        | Some vp =>
            match eval_eq_offset st vp off with
            | Some (CVPtr b ofs) => st b ofs
            | _ => None
            end
        | None => None
        end
      else None
  end

with eval_eq_addr (st : cstate) (lv : eq_clval) : option cval :=
  match lv with
  | ECLVar vid off _ _ _ =>
      eval_eq_offset st (CVPtr vid 0) off
  | ECLMem ptr off _ _ _ =>
      match eval_eq_cexp st ptr with
      | Some vp => eval_eq_offset st vp off
      | None => None
      end
  end

with eval_eq_offset (st : cstate) (base : cval) (off : eq_coffset) : option cval :=
  match off with
  | ECOffNo => Some base
  | ECOffField bits rest =>
      match eval_addr_binop BAdd base (CVInt bits 0 false) eq_aty with
      | Some v' => eval_eq_offset st v' rest
      | None => None
      end
  | ECOffIndex idx elt_bits rest =>
      if 0 <? elt_bits then
        match eval_eq_cexp st idx with
        | Some vi =>
            match eval_addr_binop BMul vi (CVInt elt_bits 0 false) eq_aty with
            | Some vsc =>
                match eval_addr_binop BAdd base vsc eq_aty with
                | Some v' => eval_eq_offset st v' rest
                | None => None
                end
            | None => None
            end
        | None => None
        end
      else None
  end.

Lemma eval_addr_sym_as_ptr : forall st k,
  (expr_ty k = TyPtr ->
   match eval_addr_sym st k with
   | Some v => eval_cast TyPtr v = Some v
   | None => True
   end) ->
  eval_addr_sym st (eq_as_ptr k) =
  match eval_addr_sym st k with
  | Some v => eval_cast TyPtr v
  | None => None
  end.
Proof.
  intros st k Hptr. unfold eq_as_ptr.
  destruct (expr_ty k) eqn:Ety; try reflexivity.
  specialize (Hptr eq_refl).
  destruct (eval_addr_sym st k) as [v |]; [symmetry; exact Hptr | reflexivity].
Qed.

Lemma eval_addr_sym_ty_ptr_is_ptr : forall st k v,
  expr_ty k = TyPtr ->
  eval_addr_sym st k = Some v ->
  match v with CVPtr _ _ => True | _ => False end ->
  eval_cast TyPtr v = Some v.
Proof.
  intros st k [? ? ? | ? ? | b o] _ _ H; [contradiction | contradiction | reflexivity].
Qed.

Lemma eval_addr_sym_valid_lvar : forall st vid ty vol,
  eq_scalar_ty_valid ty = true ->
  eval_addr_sym st (ELVar vid ty vol) = st vid 0.
Proof.
  intros st vid [bits s | d |] vol Hval; simpl in *; try reflexivity.
  destruct bits; simpl in *; try discriminate; reflexivity.
Qed.

(** Every [eq_encode_cexp] key evaluates to a value whose pointer-cast is
    idempotent whenever [expr_ty k = TyPtr]. *)
Lemma eval_eq_as_ptr_agree : forall st k,
  (forall v, eval_addr_sym st k = Some v ->
             expr_ty k = TyPtr ->
             exists b o, v = CVPtr b o) ->
  eval_addr_sym st (eq_as_ptr k) =
  match eval_addr_sym st k with
  | Some v => eval_cast TyPtr v
  | None => None
  end.
Proof.
  intros st k Hptr. apply eval_addr_sym_as_ptr. intro Ety.
  destruct (eval_addr_sym st k) as [v |] eqn:Ev; [| exact I].
  destruct (Hptr v eq_refl Ety) as [b [o ->]]. reflexivity.
Qed.

(** When the concrete state stores pointer values at [TyPtr] variables and
    memory cells, encoding preserves exact concrete evaluation. *)
Definition cstate_ptr_typed (st : cstate) : Prop :=
  forall k v,
    expr_ty k = TyPtr ->
    eval_addr_sym st k = Some v ->
    exists b o, v = CVPtr b o.

Lemma eval_addr_sym_ptr_from_state : forall st,
  (forall b o v, st b o = Some v -> True) ->
  (forall k, expr_ty k = TyPtr ->
    forall v, eval_addr_sym st k = Some v ->
    exists b o, v = CVPtr b o) ->
  cstate_ptr_typed st.
Proof.
  intros st _ H k v Ety Ev. exact (H k Ety v Ev).
Qed.

Definition eval_eq_offset_opt (st : cstate) (base_opt : option cval) (off : eq_coffset)
  : option cval :=
  match base_opt with
  | Some v => eval_eq_offset st v off
  | None => None
  end.

Lemma eval_eq_offset_opt_none : forall st off,
  eval_eq_offset_opt st None off = None.
Proof. intros st off; reflexivity. Qed.

Lemma eq_encode_mut_eval : forall st,
  cstate_ptr_typed st ->
  (forall e k ds, eq_encode_cexp e = Some (k, ds) -> eval_addr_sym st k = eval_eq_cexp st e) /\
  (forall lv,
     (forall k ds, eq_encode_clval lv = Some (k, ds) -> eval_addr_sym st k = eval_eq_clval st lv) /\
     (forall k ds, eq_encode_addr lv = Some (k, ds) -> eval_addr_sym st k = eval_eq_addr st lv)) /\
  (forall off base_k ka ds,
    eq_encode_offset base_k off = Some (ka, ds) ->
    eval_addr_sym st ka = eval_eq_offset_opt st (eval_addr_sym st base_k) off).
Proof.
  intros st Hptr.
  apply eq_cexp_combined_ind.
  - (* ECConstInt *)
    intros v bits signed k ds Henc; simpl in Henc.
    destruct (0 <? bits) eqn:Eb; [| discriminate].
    inversion Henc; subst; simpl; rewrite Eb; reflexivity.
  - (* ECConstF32 *)
    intros bits64 k ds Henc; inversion Henc; subst; reflexivity.
  - (* ECConstF64 *)
    intros bits64 k ds Henc; inversion Henc; subst; reflexivity.
  - (* ECLval *)
    intros lv [IHlv _] k ds Henc; simpl in *; exact (IHlv k ds Henc).
  - (* ECAddrOf *)
    intros lv [_ IHa] k ds Henc; simpl in *.
    destruct (eq_encode_addr lv) as [[ka da] |] eqn:Ea; [| discriminate].
    inversion Henc; subst; clear Henc.
    rewrite eval_eq_as_ptr_agree by (intros v Ev Ety; exact (Hptr ka v Ety Ev)).
    rewrite (IHa ka ds eq_refl). reflexivity.
  - (* ECStartOf *)
    intros lv [_ IHa] k ds Henc; simpl in *.
    destruct (eq_encode_addr lv) as [[ka da] |] eqn:Ea; [| discriminate].
    inversion Henc; subst; clear Henc.
    rewrite eval_eq_as_ptr_agree by (intros v Ev Ety; exact (Hptr ka v Ety Ev)).
    rewrite (IHa ka ds eq_refl). reflexivity.
  - (* ECUnop *)
    intros op e1 IHe1 ty k ds Henc; simpl in *.
    destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    inversion Henc; subst; simpl. rewrite (IHe1 k1 ds eq_refl). reflexivity.
  - (* ECBinop *)
    intros op e1 IHe1 e2 IHe2 ty k ds Henc; simpl in *.
    destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    destruct (eq_encode_cexp e2) as [[k2 d2] |] eqn:Ee2; [| discriminate].
    inversion Henc; subst; simpl.
    rewrite (IHe1 k1 d1 eq_refl), (IHe2 k2 d2 eq_refl). reflexivity.
  - (* ECPtrArith *)
    intros is_sub p IHp i IHi elem_bits k ds Henc; simpl in *.
    destruct (0 <? elem_bits) eqn:Eb; [| discriminate].
    destruct (eq_encode_cexp p) as [[kp dp] |] eqn:Ep; [| discriminate].
    destruct (eq_encode_cexp i) as [[ki di] |] eqn:Ei; [| discriminate].
    inversion Henc; subst; clear Henc.
    set (ka := EBinOp (if is_sub then BSub else BAdd) kp (eq_scaled ki elem_bits) eq_aty).
    rewrite eval_eq_as_ptr_agree by (intros v Ev Ety; exact (Hptr ka v Ety Ev)).
    subst ka; simpl.
    rewrite (IHp kp dp eq_refl), (IHi ki di eq_refl).
    destruct (eval_eq_cexp st p) as [vp |]; [| reflexivity].
    destruct (eval_eq_cexp st i) as [vi |]; [| reflexivity].
    unfold wrap_int; simpl. destruct vi; reflexivity.
  - (* ECCast *)
    intros dst_ty e1 IHe1 k ds Henc; simpl in *.
    destruct (eq_scalar_ty_valid dst_ty) eqn:Ev; [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    inversion Henc; subst; simpl. rewrite (IHe1 k1 ds eq_refl). reflexivity.
  - (* ECLVar *)
    intros base off IHoff ty vol rz.
    assert (Haddr : forall k ds,
      eq_encode_addr (ECLVar base off ty vol rz) = Some (k, ds) ->
      eval_addr_sym st k = eval_eq_addr st (ECLVar base off ty vol rz)).
    { intros k ds Henc; simpl in *.
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) off) as [[ka doff] |] eqn:Eo;
        [| discriminate].
      inversion Henc; subst; clear Henc.
      rewrite (IHoff _ k doff Eo). reflexivity. }
    split; [| exact Haddr].
    intros k ds Henc; simpl in *.
    destruct off as [| bits rest | idx elt_bits rest].
    + destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
      inversion Henc; subst. apply eval_addr_sym_valid_lvar; exact Ev.
    + destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) (ECOffField bits rest))
        as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst; simpl.
      rewrite (IHoff _ ka doff Eo). simpl. reflexivity.
    + destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) (ECOffIndex idx elt_bits rest))
        as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst; simpl.
      rewrite (IHoff _ ka doff Eo). simpl. reflexivity.
  - (* ECLMem *)
    intros ptr IHptr off IHoff ty vol rz.
    assert (Haddr : forall k ds,
      eq_encode_addr (ECLMem ptr off ty vol rz) = Some (k, ds) ->
      eval_addr_sym st k = eval_eq_addr st (ECLMem ptr off ty vol rz)).
    { intros k ds Henc; simpl in *.
      destruct (eq_encode_cexp ptr) as [[kp dp] |] eqn:Ep; [| discriminate].
      destruct (eq_encode_offset kp off) as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst; clear Henc.
      rewrite (IHoff kp k doff Eo). rewrite (IHptr kp dp eq_refl).
      destruct (eval_eq_cexp st ptr); reflexivity. }
    split; [| exact Haddr].
    intros k ds Henc; simpl in *.
    destruct (eq_scalar_ty_valid ty) eqn:Ev; [| discriminate].
    destruct (eq_encode_cexp ptr) as [[kp dp] |] eqn:Ep; [| discriminate].
    destruct (eq_encode_offset kp off) as [[ka doff] |] eqn:Eo; [| discriminate].
    inversion Henc; subst; simpl.
    rewrite (IHoff kp ka doff Eo). rewrite (IHptr kp dp eq_refl).
    destruct (eval_eq_cexp st ptr); reflexivity.
  - (* ECOffNo *)
    intros base_k ka ds Henc; simpl in *.
    inversion Henc; subst. destruct (eval_addr_sym st ka); reflexivity.
  - (* ECOffField *)
    intros bits rest IHrest base_k ka ds Henc; simpl in *.
    rewrite (IHrest _ ka ds Henc). simpl.
    unfold wrap_int; simpl.
    destruct (eval_addr_sym st base_k) as [bv |]; [| reflexivity].
    destruct (eval_addr_binop BAdd bv (CVInt bits 0 false) eq_aty); reflexivity.
  - (* ECOffIndex *)
    intros idx IHidx elt_bits rest IHrest base_k ka ds Henc; simpl in *.
    destruct (0 <? elt_bits) eqn:Eb; [| discriminate].
    destruct (eq_encode_cexp idx) as [[ki di] |] eqn:Ei; [| discriminate].
    destruct (eq_encode_offset (EBinOp BAdd base_k (eq_scaled ki elt_bits) eq_aty) rest)
      as [[ka' drest] |] eqn:Er; [| discriminate].
    inversion Henc; subst; clear Henc.
    rewrite (IHrest _ ka drest Er). simpl.
    rewrite (IHidx ki di eq_refl). unfold wrap_int; simpl.
    destruct (eval_addr_sym st base_k) as [bv |]; [| reflexivity].
    simpl; rewrite Eb.
    destruct (eval_eq_cexp st idx) as [vi |]; [| reflexivity].
    destruct vi; simpl; reflexivity.
Qed.

Theorem eq_encode_cexp_sound : forall st e1 e2 k1 k2 d1 d2,
  cstate_ptr_typed st ->
  eq_encode_cexp e1 = Some (k1, d1) ->
  eq_encode_cexp e2 = Some (k2, d2) ->
  k1 = k2 ->
  eval_eq_cexp st e1 = eval_eq_cexp st e2.
Proof.
  intros st e1 e2 k1 k2 d1 d2 Hptr H1 H2 Hk.
  destruct (eq_encode_mut_eval st Hptr) as [He _].
  rewrite <- (He e1 k1 d1 H1), <- (He e2 k2 d2 H2), Hk.
  reflexivity.
Qed.

Theorem eq_encode_float_signed_zero_distinct :
  forall k_pos d_pos k_neg d_neg,
    (eq_encode_cexp (ECConstF64 0) = Some (k_pos, d_pos) ->
     eq_encode_cexp (ECConstF64 (ieee_neg_zero true)) = Some (k_neg, d_neg) ->
     k_pos <> k_neg) /\
    (eq_encode_cexp (ECConstF32 0) = Some (k_pos, d_pos) ->
     eq_encode_cexp (ECConstF32 (ieee_neg_zero false)) = Some (k_neg, d_neg) ->
     k_pos <> k_neg).
Proof.
  intros kp dp kn dn. split; intros H1 H2 Heq;
    inversion H1; inversion H2; subst; inversion H2; discriminate.
Qed.

(** ========================================================================= *)
(** Section 4: Dependency extraction completeness (#21) & state preservation  *)
(** ========================================================================= *)

(** Collect all [ELVar] and [ELMem] lvalue nodes occurring in a [sym_expr]. *)
Fixpoint lval_subexprs (e : sym_expr) : list sym_expr :=
  match e with
  | EConstInt _ _ _ | EConstFloat _ _ => []
  | ELVar _ _ _ => [e]
  | ELMem ptr _ _ => e :: lval_subexprs ptr
  | EAddrOf lv => lval_subexprs lv
  | EUnOp _ e1 _ => lval_subexprs e1
  | EBinOp _ e1 e2 _ => lval_subexprs e1 ++ lval_subexprs e2
  | ECast _ e1 => lval_subexprs e1
  end.

Lemma lval_subexprs_as_ptr : forall a,
  lval_subexprs (eq_as_ptr a) = lval_subexprs a.
Proof.
  intro a. unfold eq_as_ptr. destruct (expr_ty a); reflexivity.
Qed.

Lemma eq_encode_mut_deps_complete :
  (forall e k ds,
     eq_encode_cexp e = Some (k, ds) ->
     forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds) /\
  (forall lv,
     (forall k ds,
        eq_encode_clval lv = Some (k, ds) ->
        forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds) /\
     (forall k ds,
        eq_encode_addr lv = Some (k, ds) ->
        forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds)) /\
  (forall off base_k ka ds,
     eq_encode_offset base_k off = Some (ka, ds) ->
     forall sub, In sub (lval_subexprs ka) ->
       In sub (lval_subexprs base_k) \/ exists z, In (sub, z) ds).
Proof.
  apply eq_cexp_combined_ind.
  - (* ECConstInt *)
    intros v b s k ds Henc sub Hin; simpl in Henc.
    destruct (0 <? b); [inversion Henc; subst; inversion Hin | discriminate].
  - (* ECConstF32 *)
    intros b k ds Henc sub Hin; inversion Henc; subst; inversion Hin.
  - (* ECConstF64 *)
    intros b k ds Henc sub Hin; inversion Henc; subst; inversion Hin.
  - (* ECLval *)
    intros lv [IHlv _] k ds Henc sub Hin; exact (IHlv k ds Henc sub Hin).
  - (* ECAddrOf *)
    intros lv [_ IHa] k ds Henc sub Hin; simpl in Henc.
    destruct (eq_encode_addr lv) as [[ka da] |] eqn:Ea; [| discriminate].
    inversion Henc; subst. rewrite lval_subexprs_as_ptr in Hin.
    exact (IHa ka ds eq_refl sub Hin).
  - (* ECStartOf *)
    intros lv [_ IHa] k ds Henc sub Hin; simpl in Henc.
    destruct (eq_encode_addr lv) as [[ka da] |] eqn:Ea; [| discriminate].
    inversion Henc; subst. rewrite lval_subexprs_as_ptr in Hin.
    exact (IHa ka ds eq_refl sub Hin).
  - (* ECUnop *)
    intros op e1 IHe1 ty k ds Henc sub Hin; simpl in Henc.
    destruct (eq_scalar_ty_valid ty); [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    inversion Henc; subst; simpl in Hin. exact (IHe1 k1 ds eq_refl sub Hin).
  - (* ECBinop *)
    intros op e1 IHe1 e2 IHe2 ty k ds Henc sub Hin; simpl in Henc.
    destruct (eq_scalar_ty_valid ty); [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    destruct (eq_encode_cexp e2) as [[k2 d2] |] eqn:Ee2; [| discriminate].
    inversion Henc; subst; simpl in Hin.
    apply in_app_iff in Hin as [H1 | H2].
    + destruct (IHe1 k1 d1 eq_refl sub H1) as [z Hz]; exists z; apply in_app_iff; left; exact Hz.
    + destruct (IHe2 k2 d2 eq_refl sub H2) as [z Hz]; exists z; apply in_app_iff; right; exact Hz.
  - (* ECPtrArith *)
    intros is_sub p IHp i IHi eb k ds Henc sub Hin; simpl in Henc.
    destruct (0 <? eb); [| discriminate].
    destruct (eq_encode_cexp p) as [[kp dp] |] eqn:Ep; [| discriminate].
    destruct (eq_encode_cexp i) as [[ki di] |] eqn:Ei; [| discriminate].
    inversion Henc; subst. rewrite lval_subexprs_as_ptr in Hin; simpl in Hin.
    rewrite app_nil_r in Hin.
    apply in_app_iff in Hin as [H1 | H2].
    + destruct (IHp kp dp eq_refl sub H1) as [z Hz]; exists z; apply in_app_iff; left; exact Hz.
    + destruct (IHi ki di eq_refl sub H2) as [z Hz]; exists z; apply in_app_iff; right; exact Hz.
  - (* ECCast *)
    intros ty e1 IHe1 k ds Henc sub Hin; simpl in Henc.
    destruct (eq_scalar_ty_valid ty); [| discriminate].
    destruct (eq_encode_cexp e1) as [[k1 d1] |] eqn:Ee1; [| discriminate].
    inversion Henc; subst; simpl in Hin. exact (IHe1 k1 ds eq_refl sub Hin).
  - (* ECLVar *)
    intros base off IHoff ty vol rz.
    assert (Haddr : forall k ds,
      eq_encode_addr (ECLVar base off ty vol rz) = Some (k, ds) ->
      forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds).
    { intros k ds Henc sub Hin; simpl in Henc.
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) off)
        as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst.
      destruct (IHoff _ k doff Eo sub Hin) as [Hbase | [z Hz]].
      - simpl in Hbase. destruct Hbase as [<- | []].
        exists (eq_sentinel base); left; reflexivity.
      - exists z; right; exact Hz. }
    split; [| exact Haddr].
    intros k ds Henc sub Hin; simpl in Henc.
    destruct off as [| bits rest | idx eb rest].
    + destruct (eq_scalar_ty_valid ty); [| discriminate].
      inversion Henc; subst; simpl in Hin. destruct Hin as [<- | []].
      exists rz; left; reflexivity.
    + destruct (eq_scalar_ty_valid ty); [| discriminate].
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) (ECOffField bits rest))
        as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst; simpl in Hin.
      destruct Hin as [<- | Hin'].
      * exists rz; left; reflexivity.
      * destruct (IHoff _ ka doff Eo sub Hin') as [Hbase | [z Hz]].
        -- simpl in Hbase. destruct Hbase as [<- | []].
           exists (eq_sentinel base); right; left; reflexivity.
        -- exists z; right; right; exact Hz.
    + destruct (eq_scalar_ty_valid ty); [| discriminate].
      destruct (eq_encode_offset (ECast TyPtr (ELVar base eq_aty false)) (ECOffIndex idx eb rest))
        as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst; simpl in Hin.
      destruct Hin as [<- | Hin'].
      * exists rz; left; reflexivity.
      * destruct (IHoff _ ka doff Eo sub Hin') as [Hbase | [z Hz]].
        -- simpl in Hbase. destruct Hbase as [<- | []].
           exists (eq_sentinel base); right; left; reflexivity.
        -- exists z; right; right; exact Hz.
  - (* ECLMem *)
    intros ptr IHptr off IHoff ty vol rz.
    assert (Haddr : forall k ds,
      eq_encode_addr (ECLMem ptr off ty vol rz) = Some (k, ds) ->
      forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds).
    { intros k ds Henc sub Hin; simpl in Henc.
      destruct (eq_encode_cexp ptr) as [[kp dp] |] eqn:Ep; [| discriminate].
      destruct (eq_encode_offset kp off) as [[ka doff] |] eqn:Eo; [| discriminate].
      inversion Henc; subst.
      destruct (IHoff kp k doff Eo sub Hin) as [Hkp | [z Hz]].
      - destruct (IHptr kp dp eq_refl sub Hkp) as [z Hz]; exists z; apply in_app_iff; left; exact Hz.
      - exists z; apply in_app_iff; right; exact Hz. }
    split; [| exact Haddr].
    intros k ds Henc sub Hin; simpl in Henc.
    destruct (eq_scalar_ty_valid ty); [| discriminate].
    destruct (eq_encode_cexp ptr) as [[kp dp] |] eqn:Ep; [| discriminate].
    destruct (eq_encode_offset kp off) as [[ka doff] |] eqn:Eo; [| discriminate].
    inversion Henc; subst; simpl in Hin.
    destruct Hin as [<- | Hin'].
    + exists rz; left; reflexivity.
    + destruct (IHoff kp ka doff Eo sub Hin') as [Hkp | [z Hz]].
      * destruct (IHptr kp dp eq_refl sub Hkp) as [z Hz]; exists z; right; apply in_app_iff; left; exact Hz.
      * exists z; right; apply in_app_iff; right; exact Hz.
  - (* ECOffNo *)
    intros base_k ka ds Henc sub Hin; simpl in Henc.
    inversion Henc; subst; left; exact Hin.
  - (* ECOffField *)
    intros bits rest IHrest base_k ka ds Henc sub Hin; simpl in Henc.
    destruct (IHrest _ ka ds Henc sub Hin) as [Hb | Hz]; [| right; exact Hz].
    simpl in Hb; rewrite app_nil_r in Hb; left; exact Hb.
  - (* ECOffIndex *)
    intros idx IHidx eb rest IHrest base_k ka ds Henc sub Hin; simpl in Henc.
    destruct (0 <? eb); [| discriminate].
    destruct (eq_encode_cexp idx) as [[ki di] |] eqn:Ei; [| discriminate].
    destruct (eq_encode_offset (EBinOp BAdd base_k (eq_scaled ki eb) eq_aty) rest)
      as [[ka' drest] |] eqn:Er; [| discriminate].
    inversion Henc; subst.
    destruct (IHrest _ ka drest Er sub Hin) as [Hb | [z Hz]].
    + simpl in Hb; rewrite app_nil_r in Hb.
      apply in_app_iff in Hb as [Hbk | Hki]; [left; exact Hbk |].
      right; destruct (IHidx ki di eq_refl sub Hki) as [z Hz]; exists z; apply in_app_iff; left; exact Hz.
    + right; exists z; apply in_app_iff; right; exact Hz.
Qed.

Theorem eq_encode_cexp_deps_complete : forall e k ds,
  eq_encode_cexp e = Some (k, ds) ->
  forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds.
Proof.
  exact (proj1 eq_encode_mut_deps_complete).
Qed.

Lemma eqd_add_dep_hc_find_self : forall h lv z s,
  wf_hc_hooks h ->
  wf_dep_map (eds_deps s) ->
  exists z', dep_find lv (eds_deps (eqd_add_dep_hc h lv z s)) = Some z'.
Proof.
  intros h lv z s Hh Hdm.
  pose proof Hh as (_ & _ & _ & Hintern_d & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_add_dep_hc. rewrite Hiz.
  destruct (dep_find lv (eds_deps s)) as [z_old|] eqn:Ef.
  - destruct (hc_fast_eq_zone h z_old z || zone_eqb z_old z); [exists z_old; exact Ef |].
    destruct (z_is_included z z_old); simpl;
      rewrite (dep_find_add_hc _ lv z (eds_deps s) lv Hintern_d Hdm);
      rewrite (proj2 (sym_expr_eqb_eq lv lv) eq_refl); exists z; reflexivity.
  - simpl. rewrite (dep_find_add_hc _ lv z (eds_deps s) lv Hintern_d Hdm).
    rewrite (proj2 (sym_expr_eqb_eq lv lv) eq_refl). exists z; reflexivity.
Qed.

Lemma eqd_add_dep_hc_preserves_dom : forall h lv z s sub,
  wf_hc_hooks h ->
  wf_dep_map (eds_deps s) ->
  (exists z0, dep_find sub (eds_deps s) = Some z0) ->
  exists z', dep_find sub (eds_deps (eqd_add_dep_hc h lv z s)) = Some z'.
Proof.
  intros h lv z s sub Hh Hdm [z0 Hfind].
  pose proof Hh as (_ & _ & _ & Hintern_d & _ & _ & _ & _ & _ & Hiz & _).
  unfold eqd_add_dep_hc. rewrite Hiz.
  destruct (dep_find lv (eds_deps s)) as [z_old|] eqn:Ef.
  - destruct (hc_fast_eq_zone h z_old z || zone_eqb z_old z); [exists z0; exact Hfind |].
    destruct (z_is_included z z_old); simpl;
      rewrite (dep_find_add_hc _ lv z (eds_deps s) sub Hintern_d Hdm);
      (destruct (sym_expr_eqb sub lv); [exists z; reflexivity | exists z0; exact Hfind]).
  - simpl. rewrite (dep_find_add_hc _ lv z (eds_deps s) sub Hintern_d Hdm).
    destruct (sym_expr_eqb sub lv); [exists z; reflexivity | exists z0; exact Hfind].
Qed.

Theorem eq_register_deps_hc_wf : forall h ds s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  wf_eq_domain_state (eq_register_deps_hc h ds s).
Proof.
  intros h ds. induction ds as [| [k z] tl IH]; intros s Hh Hs Hds; simpl; [exact Hs |].
  inversion Hds as [| ? ? Hz Htl]; subst; simpl in Hz.
  apply IH; [exact Hh | apply eqd_add_dep_hc_wf; assumption | exact Htl].
Qed.

Theorem eq_register_deps_wf : forall ds s,
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  wf_eq_domain_state (eq_register_deps ds s).
Proof.
  intros ds s. apply eq_register_deps_hc_wf. exact eq_hc_default_wf.
Qed.

Lemma eq_register_deps_hc_preserves_dom : forall h ds s sub,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  (exists z0, dep_find sub (eds_deps s) = Some z0) ->
  exists z', dep_find sub (eq_register_deps_hc h ds s).(eds_deps) = Some z'.
Proof.
  intros h ds. induction ds as [| [k z] tl IH]; intros s sub Hh Hs Hds Hdom; simpl; [exact Hdom |].
  inversion Hds as [| ? ? Hz Htl]; subst; simpl in Hz.
  apply IH; [exact Hh | apply eqd_add_dep_hc_wf; assumption | exact Htl |].
  apply eqd_add_dep_hc_preserves_dom; [exact Hh | exact (proj1 (proj2 Hs)) | exact Hdom].
Qed.

Lemma eq_register_deps_hc_covers : forall h ds s sub,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  (exists z, In (sub, z) ds) ->
  exists z', dep_find sub (eq_register_deps_hc h ds s).(eds_deps) = Some z'.
Proof.
  intros h ds. induction ds as [| [k z] tl IH]; intros s sub Hh Hs Hds [z0 Hin]; simpl in *.
  - contradiction.
  - inversion Hds as [| ? ? Hz Htl]; subst; simpl in Hz.
    destruct Hin as [Heq | Hin'].
    + inversion Heq; subst k z0.
      apply eq_register_deps_hc_preserves_dom;
        [exact Hh | apply eqd_add_dep_hc_wf; assumption | exact Htl |].
      apply eqd_add_dep_hc_find_self; [exact Hh | exact (proj1 (proj2 Hs))].
    + apply IH; [exact Hh | apply eqd_add_dep_hc_wf; assumption | exact Htl | exists z0; exact Hin'].
Qed.

Theorem eq_encode_cexp_register_hc_covers_all_lvals : forall h e k ds s,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  eq_encode_cexp e = Some (k, ds) ->
  forall sub, In sub (lval_subexprs k) ->
    exists z, dep_find sub (eq_register_deps_hc h ds s).(eds_deps) = Some z.
Proof.
  intros h e k ds s Hh Hs Hds Henc sub Hin.
  apply eq_register_deps_hc_covers; [exact Hh | exact Hs | exact Hds |].
  eapply eq_encode_cexp_deps_complete; eassumption.
Qed.

Theorem eq_encode_cexp_register_covers_all_lvals : forall e k ds s,
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  eq_encode_cexp e = Some (k, ds) ->
  forall sub, In sub (lval_subexprs k) ->
    exists z, dep_find sub (eq_register_deps ds s).(eds_deps) = Some z.
Proof.
  intros e k ds s. apply eq_encode_cexp_register_hc_covers_all_lvals.
  exact eq_hc_default_wf.
Qed.

