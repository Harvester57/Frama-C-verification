(** * RichEval: abstract states and the expression evaluator.

    Abstract states of [RichEngine_core] are triples (temporaries, rich
    memory model, octagon).  The evaluator [rev] follows the structure of
    [EngineVerified.EvalExprs.ev_i] and reuses its pure transfer
    functions ([abs_unop], [abs_binop], [abs_cast], alarms); it differs
    on three points:
    - memory reads go through [RichModel.rm_load]: typed cells holding
      integers, IEEE-754 floats and pointers, with initialization and
      escaping flags;
    - pointer subtraction ([sub_case_pp], Frama-C [MinusPP]) is evaluated
      from the offset ranges of the two operands;
    - pointer comparisons ([cmp_case_pp]) are decided when the operands
      point into distinct bases, compare against [NULL], or have ordered
      offset ranges in the same base.

    Soundness is stated against upstream [Clight.eval_expr] and
    [Clight.eval_lvalue]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From OffsetmapVerified Require Import VOrUninit.
From OctagonsVerified Require OctTypes.
From ModelVerified Require Import ModelTypes.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge
  CvalOffsetmapBridge.
From EngineVerified Require Import EngineTypes AlarmsetSpec EvalExprs.
From EngineVerified Require TransferStmt.
From RichEngineVerified Require Import RichMemTypes RichOffsetmap RichModel OctProduct.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation ctop := CvalSpec.cv_top.
Local Abbreviation inj := CvalSpec.cv_inject_int.
Local Abbreviation cvou := CvalOffsetmapBridge.cval_or_uninit.
Local Abbreviation mk_cvou := CvalOffsetmapBridge.mk_cvou.
Local Abbreviation cvou_flags := CvalOffsetmapBridge.cvou_flags.
Local Abbreviation cvou_val := CvalOffsetmapBridge.cvou_val.
Local Abbreviation oct := OctTypes.oct_state.

(** ========================================================================= *)
(** Section 1: Abstract states                                                *)
(** ========================================================================= *)

Inductive rstate : Type :=
| RBot
| RSt (tm : temp_map) (mem : rich_model) (oc : oct).

Definition wf_rst (st : rstate) : Prop :=
  match st with
  | RBot => True
  | RSt tm mem oc => wf_temps tm /\ wf_rm mem /\ OctTypes.wf_oct oc
  end.

Definition gamma_rst (st : rstate) (le : temp_env) (m : mem) : Prop :=
  match st with
  | RBot => False
  | RSt tm mem oc => gamma_temps tm le /\ gamma_rm mem m /\ goct oc le
  end.

(** ========================================================================= *)
(** Section 2: Stored values are fixpoints of [Val.load_result]               *)
(** ========================================================================= *)

Lemma val_casted_load_result : forall v ty chunk,
  val_casted v ty -> access_mode ty = By_value chunk -> Val.load_result chunk v = v.
Proof.
  intros v ty chunk H A. inversion H; subst; cbn in A;
    try discriminate A;
    try (match goal with X : Archi.ptr64 = false |- _ => cbv in X; discriminate X end);
    try (injection A as <-; reflexivity).
  - destruct sz; [destruct si | destruct si | |]; injection A as <-; cbn in *;
      try congruence.
    destruct (Int.eq n Int.zero); subst n; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Pointer subtraction and pointer comparisons                    *)
(** ========================================================================= *)

Lemma single_lookup : forall (k b : Z) (iv iv' : CvalTypes.ival),
  CvalTypes.map_lookup b [(k, iv)] = Some iv' -> k = b /\ iv' = iv.
Proof.
  intros k b iv iv' H. cbn [CvalTypes.map_lookup] in H.
  destruct (Z.eqb_spec k b) as [E | E].
  - injection H as <-. split; [exact E | reflexivity].
  - destruct (b <? k); discriminate H.
Qed.

Definition p62 : Z := 4611686018427387904.

Definition psub_pp (sz : Z) (sgo : bool) (c1 c2 : acv) : option acv :=
  match c1, c2 with
  | CvalTypes.CVMap [(k1, iv1)], CvalTypes.CVMap [(k2, iv2)] =>
      match iv_range iv1, iv_range iv2 with
      | Some (lo1, hi1), Some (lo2, hi2) =>
          if sgo && (0 <? sz) && (0 <=? lo1) && (hi1 <? p62) && (0 <=? lo2)
             && (hi2 <? p62) && (lo1 - hi2 <=? hi1 - lo2)
          then Some (rng_cval (Some (Z.quot (lo1 - hi2) sz)) (Some (Z.quot (hi1 - lo2) sz)))
          else None
      | _, _ => None
      end
  | _, _ => None
  end.

Lemma psub_pp_wf : forall sz sgo c1 c2 c, psub_pp sz sgo c1 c2 = Some c -> wfc c.
Proof.
  intros sz sgo c1 c2 c H. unfold psub_pp in H.
  destruct c1 as [? ? | [| [k1 iv1] [| ? ?]]]; try discriminate H.
  destruct c2 as [? ? | [| [k2 iv2] [| ? ?]]]; try discriminate H.
  destruct (iv_range iv1) as [[lo1 hi1]|]; [|discriminate H].
  destruct (iv_range iv2) as [[lo2 hi2]|]; [|discriminate H].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:C end; [|discriminate H].
  injection H as <-. repeat (apply andb_prop in C; destruct C as [C ?]).
  apply rng_cval_wf. apply Z.quot_le_mono; [apply Z.ltb_lt; assumption | apply Z.leb_le; assumption].
Qed.

Lemma to_int64_signed : forall q,
  - p62 <= q <= p62 ->
  Int64.signed (Ptrofs.to_int64 (Ptrofs.repr q)) = q.
Proof.
  intros q Hq. unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr_eq.
  assert (E : Int64.repr (q mod Ptrofs.modulus) = Int64.repr q).
  { apply Int64.eqm_samerepr. rewrite (Ptrofs.modulus_eq64 eq_refl).
    apply Int64.eqm_sym. apply Zbits.eqmod_mod. reflexivity. }
  rewrite E. apply Int64.signed_repr.
  assert (Int64.min_signed = -9223372036854775808) by reflexivity.
  assert (Int64.max_signed = 9223372036854775807) by reflexivity.
  unfold p62 in Hq. lia.
Qed.

Lemma psub_pp_sound : forall sz sgo c1 c2 c b o1 o2,
  wfc c1 -> wfc c2 ->
  gcv c1 (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o1)) ->
  gcv c2 (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o2)) ->
  sz <= Ptrofs.max_signed ->
  psub_pp sz sgo c1 c2 = Some c ->
  gcc sgo c (Vptrofs (Ptrofs.divs (Ptrofs.sub o1 o2) (Ptrofs.repr sz))).
Proof.
  intros sz sgo c1 c2 c b o1 o2 W1 W2 G1 G2 Hsz H. unfold psub_pp in H.
  destruct c1 as [? ? | [| [k1 iv1] [| ? ?]]]; try discriminate H.
  destruct c2 as [? ? | [| [k2 iv2] [| ? ?]]]; try discriminate H.
  destruct (iv_range iv1) as [[lo1 hi1]|] eqn:R1; [|discriminate H].
  destruct (iv_range iv2) as [[lo2 hi2]|] eqn:R2; [|discriminate H].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:C end; [|discriminate H].
  injection H as <-.
  apply andb_prop in C. destruct C as [C C7]. apply andb_prop in C. destruct C as [C C6].
  apply andb_prop in C. destruct C as [C C5]. apply andb_prop in C. destruct C as [C C4].
  apply andb_prop in C. destruct C as [C C3]. apply andb_prop in C. destruct C as [C1 C2].
  subst sgo. apply Z.ltb_lt in C2, C4, C6. apply Z.leb_le in C3, C5, C7.
  destruct (ptr_lookup _ _ _ W1 G1) as (i1 & L1 & Wi1 & Gi1).
  destruct (ptr_lookup _ _ _ W2 G2) as (i2 & L2 & Wi2 & Gi2).
  destruct (single_lookup _ _ _ _ L1) as [_ ->].
  destruct (single_lookup _ _ _ _ L2) as [_ ->].
  pose proof (iv_range_sound _ _ _ _ Wi1 R1 Gi1) as B1.
  pose proof (iv_range_sound _ _ _ _ Wi2 R2 Gi2) as B2.
  assert (Mx : Ptrofs.max_signed = 9223372036854775807) by reflexivity.
  assert (Mn : Ptrofs.min_signed = -9223372036854775808) by reflexivity.
  unfold p62 in *.
  assert (Sd : Ptrofs.signed (Ptrofs.sub o1 o2) = Ptrofs.unsigned o1 - Ptrofs.unsigned o2).
  { unfold Ptrofs.sub. apply Ptrofs.signed_repr. lia. }
  assert (Ss : Ptrofs.signed (Ptrofs.repr sz) = sz).
  { apply Ptrofs.signed_repr. lia. }
  unfold Ptrofs.divs. rewrite Sd, Ss.
  set (d := Ptrofs.unsigned o1 - Ptrofs.unsigned o2).
  assert (Q1 : Z.quot (lo1 - hi2) sz <= Z.quot d sz) by (apply Z.quot_le_mono; unfold d; lia).
  assert (Q2 : Z.quot d sz <= Z.quot (hi1 - lo2) sz) by (apply Z.quot_le_mono; unfold d; lia).
  assert (Q3 : Z.quot d sz <= 4611686018427387904).
  { apply Z.quot_le_upper_bound; [lia|]. unfold d. nia. }
  assert (Q4 : - 4611686018427387904 <= Z.quot d sz).
  { assert (A : Z.quot (- d) sz <= 4611686018427387904).
    { apply Z.quot_le_upper_bound; [lia|]. unfold d. nia. }
    rewrite Z.quot_opp_l in A by lia. lia. }
  change (Vptrofs (Ptrofs.repr (Z.quot d sz)))
    with (Vlong (Ptrofs.to_int64 (Ptrofs.repr (Z.quot d sz)))).
  rewrite gcc_vlong. unfold rd64. rewrite to_int64_signed by (unfold p62; lia).
  apply rng_cval_g; cbn; lia.
Qed.

Definition no_null (m : list (Z * CvalTypes.ival)) : bool :=
  forallb (fun kv => 0 <? fst kv) m.

Definition keys_disjoint (m1 m2 : list (Z * CvalTypes.ival)) : bool :=
  forallb (fun kv => negb (existsb (fun kv2 => fst kv2 =? fst kv) m2)) m1.

Definition is_null (m : list (Z * CvalTypes.ival)) : bool :=
  match m with
  | [(k, CvalTypes.ISet [z])] => (k =? 0) && (z =? 0)
  | _ => false
  end.

Definition ucmp_itv (c : comparison) (lo1 hi1 lo2 hi2 : Z) : option bool :=
  match c with
  | Ceq => if (hi1 <? lo2) || (hi2 <? lo1) then Some false
           else if (lo1 =? hi1) && (lo2 =? hi2) && (lo1 =? lo2) then Some true else None
  | Cne => if (hi1 <? lo2) || (hi2 <? lo1) then Some true
           else if (lo1 =? hi1) && (lo2 =? hi2) && (lo1 =? lo2) then Some false else None
  | Clt => if hi1 <? lo2 then Some true else if hi2 <=? lo1 then Some false else None
  | Cle => if hi1 <=? lo2 then Some true else if hi2 <? lo1 then Some false else None
  | Cgt => if hi2 <? lo1 then Some true else if hi1 <=? lo2 then Some false else None
  | Cge => if hi2 <=? lo1 then Some true else if hi1 <? lo2 then Some false else None
  end.

Lemma ucmp_itv_sound : forall c lo1 hi1 lo2 hi2 o1 o2 b,
  ucmp_itv c lo1 hi1 lo2 hi2 = Some b ->
  lo1 <= Ptrofs.unsigned o1 <= hi1 -> lo2 <= Ptrofs.unsigned o2 <= hi2 ->
  Ptrofs.cmpu c o1 o2 = b.
Proof.
  intros c lo1 hi1 lo2 hi2 o1 o2 b H B1 B2.
  destruct c; cbn [ucmp_itv Ptrofs.cmpu] in *; unfold Ptrofs.eq, Ptrofs.ltu;
    repeat match type of H with
           | context [?a <? ?b] => destruct (Z.ltb_spec a b)
           | context [?a <=? ?b] => destruct (Z.leb_spec a b)
           | context [?a =? ?b] => destruct (Z.eqb_spec a b)
           end; cbn in H; try discriminate H; injection H as <-;
    repeat match goal with
           | |- context [zeq ?a ?b] => destruct (zeq a b)
           | |- context [zlt ?a ?b] => destruct (zlt a b)
           end; cbn; try reflexivity; lia.
Qed.

Definition diff_blocks_res (c : comparison) : option bool :=
  match c with
  | Ceq => Some false
  | Cne => Some true
  | _ => None
  end.

Definition ptr_cmp (c : comparison) (c1 c2 : acv) : option bool :=
  match c1, c2 with
  | CvalTypes.CVMap m1, CvalTypes.CVMap m2 =>
      if no_null m1 then
        if is_null m2 then diff_blocks_res c
        else if no_null m2 then
          if keys_disjoint m1 m2 then diff_blocks_res c
          else
            match m1, m2 with
            | [(k1, iv1)], [(k2, iv2)] =>
                match iv_range iv1, iv_range iv2 with
                | Some (lo1, hi1), Some (lo2, hi2) => ucmp_itv c lo1 hi1 lo2 hi2
                | _, _ => None
                end
            | _, _ => None
            end
        else None
      else None
  | _, _ => None
  end.

Lemma no_null_ptr : forall m sg v,
  no_null m = true -> gcc sg (CvalTypes.CVMap m) v -> exists b o, v = Vptr b o.
Proof.
  intros m sg v H G.
  assert (N : CvalTypes.map_lookup 0 m = None).
  { destruct (CvalTypes.map_lookup 0 m) as [iv|] eqn:L; [|reflexivity].
    apply map_lookup_in in L. unfold no_null in H. rewrite forallb_forall in H.
    specialize (H _ L). discriminate H. }
  unfold CvalCompCertBridge.gamma_cc_val in G.
  destruct v; try contradiction; eauto;
    cbn [CvalTypes.gamma_cval] in G; change CvalTypes.base_null with 0 in G;
    rewrite N in G; contradiction.
Qed.

Lemma cmp_diff_res : forall c b b',
  Val.cmp_different_blocks c = Some b -> diff_blocks_res c = Some b' -> b = b'.
Proof. intros c b b' H1 H2. destruct c; cbn in *; congruence. Qed.

Lemma ptr_cmp_sound : forall vp c c1 c2 v1 v2 b b',
  wfc c1 -> wfc c2 -> gcc false c1 v1 -> gcc false c2 v2 ->
  Val.cmplu_bool vp c v1 v2 = Some b -> ptr_cmp c c1 c2 = Some b' -> b = b'.
Proof.
  intros vp c c1 c2 v1 v2 b b' W1 W2 G1 G2 Hc H. unfold ptr_cmp in H.
  destruct c1 as [? ? | m1]; [discriminate H|].
  destruct c2 as [? ? | m2]; [discriminate H|].
  destruct (no_null m1) eqn:N1; [|discriminate H].
  destruct (no_null_ptr _ _ _ N1 G1) as (b1 & o1 & ->).
  destruct (is_null m2) eqn:Z2.
  - unfold is_null in Z2.
    destruct m2 as [| [k iv] l2]; [discriminate Z2|].
    destruct iv as [s | | |]; try (destruct l2; discriminate Z2).
    destruct s as [| z [| ? ?]]; try (destruct l2; discriminate Z2).
    destruct l2; [|discriminate Z2].
    apply andb_prop in Z2. destruct Z2 as [Zk Zz]. apply Z.eqb_eq in Zk, Zz. subst k z.
    unfold CvalCompCertBridge.gamma_cc_val in G2.
    destruct v2; try contradiction; try (cbn in Hc; discriminate Hc).
    + cbn [Val.cmplu_bool] in Hc. cbn [negb] in Hc.
      change (negb Archi.ptr64) with false in Hc. cbn iota in Hc.
      destruct (Int64.eq i Int64.zero && _); [|discriminate Hc].
      eapply cmp_diff_res; eauto.
    + cbn [CvalTypes.gamma_cval] in G2. destruct G2 as [_ G2].
      unfold engine_bm in G2. cbn in G2. contradiction.
  - destruct (no_null m2) eqn:N2; [|discriminate H].
    destruct (no_null_ptr _ _ _ N2 G2) as (b2 & o2 & ->).
    cbn [Val.cmplu_bool] in Hc. change (negb Archi.ptr64) with false in Hc. cbn iota in Hc.
    unfold CvalCompCertBridge.gamma_cc_val, engine_bm in G1, G2.
    destruct (ptr_lookup _ _ _ W1 G1) as (i1 & L1 & Wi1 & Gi1).
    destruct (ptr_lookup _ _ _ W2 G2) as (i2 & L2 & Wi2 & Gi2).
    destruct (keys_disjoint m1 m2) eqn:D.
    + destruct (eq_block b1 b2) as [E | E].
      * exfalso. subst b2. unfold keys_disjoint in D. rewrite forallb_forall in D.
        pose proof (D _ (map_lookup_in _ _ _ L1)) as D1. cbn [fst] in D1.
        apply negb_true_iff in D1. rewrite <- not_true_iff_false in D1. apply D1.
        apply existsb_exists. exists (Z.pos b1, i2).
        split; [exact (map_lookup_in _ _ _ L2) | apply Z.eqb_refl].
      * destruct (_ && _); [|discriminate Hc]. eapply cmp_diff_res; eauto.
    + destruct m1 as [| [k1 iv1] [| ? ?]]; try discriminate H.
      destruct m2 as [| [k2 iv2] [| ? ?]]; try discriminate H.
      destruct (single_lookup _ _ _ _ L1) as [K1 ->].
      destruct (single_lookup _ _ _ _ L2) as [K2 ->].
      destruct (iv_range iv1) as [[lo1 hi1]|] eqn:R1; [|discriminate H].
      destruct (iv_range iv2) as [[lo2 hi2]|] eqn:R2; [|discriminate H].
      pose proof (iv_range_sound _ _ _ _ Wi1 R1 Gi1) as B1.
      pose proof (iv_range_sound _ _ _ _ Wi2 R2 Gi2) as B2.
      destruct (eq_block b1 b2) as [E | E].
      * destruct (_ && _); [|discriminate Hc]. injection Hc as <-.
        eapply ucmp_itv_sound; eauto.
      * exfalso. apply E. cbn in D.
        destruct (Z.eqb_spec k2 k1) as [Ek | Ek]; [|discriminate D]. congruence.
Qed.

Lemma binop_val_wf : forall ce op t1 t2 sgo c1 c2,
  wfc c1 -> wfc c2 -> wfc (binop_val ce op t1 t2 sgo c1 c2).
Proof.
  intros ce op t1 t2 sgo c1 c2 W1 W2. unfold binop_val.
  destruct (abs_binop ce op t1 t2 sgo c1 c2) eqn:E;
    [eapply abs_binop_wf; [exact W1 | exact W2 | exact E] | apply ctop_wf].
Qed.

Lemma binop_val_sound : forall ce op t1 t2 sgo c1 c2 v1 v2 v m,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  gcc sgo (binop_val ce op t1 t2 sgo c1 c2) v.
Proof.
  intros ce op t1 t2 sgo c1 c2 v1 v2 v m W1 W2 G1 G2 Hs. unfold binop_val.
  destruct (abs_binop ce op t1 t2 sgo c1 c2) eqn:E.
  - eapply abs_binop_sound; [exact W1 | exact W2 | exact G1 | exact G2 | exact Hs | exact E].
  - apply gcc_ctop. eapply sem_binop_defined; eauto.
Qed.

Definition rbinop (ce : composite_env) (op : binary_operation) (t1 t2 : type)
    (sgo : bool) (c1 c2 : acv) : acv :=
  match op with
  | Osub =>
      match classify_sub t1 t2 with
      | sub_case_pp ty =>
          match psub_pp (sizeof ce ty) sgo c1 c2 with
          | Some c => c
          | None => ctop
          end
      | _ => binop_val ce op t1 t2 sgo c1 c2
      end
  | _ =>
      match cmp_of op, classify_cmp t1 t2 with
      | Some c, cmp_case_pp =>
          match ptr_cmp c (rr 64 (sg_of_type t1) false c1)
                  (rr 64 (sg_of_type t2) false c2) with
          | Some b => inj (if b then 1 else 0)
          | None => binop_val ce op t1 t2 sgo c1 c2
          end
      | _, _ => binop_val ce op t1 t2 sgo c1 c2
      end
  end.

Lemma rbinop_wf : forall ce op t1 t2 sgo c1 c2,
  wfc c1 -> wfc c2 -> wfc (rbinop ce op t1 t2 sgo c1 c2).
Proof.
  intros ce op t1 t2 sgo c1 c2 W1 W2. unfold rbinop.
  assert (B : wfc (binop_val ce op t1 t2 sgo c1 c2)) by (apply binop_val_wf; assumption).
  destruct op; cbv beta iota delta [cmp_of]; try exact B;
    try (destruct (classify_cmp t1 t2); try exact B;
         match goal with |- context [ptr_cmp ?c ?a ?b] => destruct (ptr_cmp c a b) end;
         [apply inj_wf | exact B]).
  destruct (classify_sub t1 t2); try exact B.
  destruct (psub_pp (sizeof ce ty) sgo c1 c2) eqn:E; [|apply ctop_wf].
  eapply psub_pp_wf; eauto.
Qed.

Lemma rr64_any : forall f cv v,
  wfc cv -> gcc f cv v -> (exists b o, v = Vptr b o) \/ (exists n, v = Vlong n) ->
  gcc false (rr 64 f false cv) v.
Proof.
  intros f cv v W G [(b & o & ->) | (n & ->)].
  - apply rr_ptr; [exact W | lia | exact G].
  - apply rr64; assumption.
Qed.

Lemma cmplu_args : forall vp c v1 v2 b,
  Val.cmplu_bool vp c v1 v2 = Some b ->
  ((exists b1 o1, v1 = Vptr b1 o1) \/ (exists n, v1 = Vlong n)) /\
  ((exists b2 o2, v2 = Vptr b2 o2) \/ (exists n, v2 = Vlong n)).
Proof.
  intros vp c v1 v2 b H. destruct v1; try discriminate H; destruct v2; try discriminate H;
    split; eauto.
Qed.

Lemma rbinop_sound : forall ce op t1 t2 sgo c1 c2 v1 v2 v m,
  wfc c1 -> wfc c2 ->
  gcc (sg_of_type t1) c1 v1 -> gcc (sg_of_type t2) c2 v2 ->
  sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  gcc sgo (rbinop ce op t1 t2 sgo c1 c2) v.
Proof.
  intros ce op t1 t2 sgo c1 c2 v1 v2 v m W1 W2 G1 G2 Hs. unfold rbinop.
  assert (B : gcc sgo (binop_val ce op t1 t2 sgo c1 c2) v)
    by (eapply binop_val_sound; eauto).
  assert (P : forall c, cmp_of op = Some c ->
            sem_cmp c v1 t1 v2 t2 m = Some v ->
            gcc sgo
              match classify_cmp t1 t2 with
              | cmp_case_pp =>
                  match ptr_cmp c (rr 64 (sg_of_type t1) false c1)
                          (rr 64 (sg_of_type t2) false c2) with
                  | Some b => inj (if b then 1 else 0)
                  | None => binop_val ce op t1 t2 sgo c1 c2
                  end
              | _ => binop_val ce op t1 t2 sgo c1 c2
              end v).
  { intros c _ Hc. unfold sem_cmp in Hc. destruct (classify_cmp t1 t2); try exact B.
    destruct (ptr_cmp c _ _) as [b'|] eqn:E; [|exact B].
    unfold cmp_ptr in Hc. change Archi.ptr64 with true in Hc. cbn iota in Hc.
    destruct (Val.cmplu_bool (Mem.valid_pointer m) c v1 v2) as [b|] eqn:Hb;
      [|discriminate Hc].
    cbn [option_map] in Hc. injection Hc as <-.
    destruct (cmplu_args _ _ _ _ _ Hb) as [A1 A2].
    pose proof (ptr_cmp_sound _ _ _ _ _ _ _ _ (rr_wf 64 _ false _ W1) (rr_wf 64 _ false _ W2)
                  (rr64_any _ _ _ W1 G1 A1) (rr64_any _ _ _ W2 G2 A2) Hb E) as ->.
    apply gcc_of_bool. apply CvalSpec.cv_inject_int_sound. reflexivity. }
  destruct op; cbv beta iota delta [cmp_of]; try exact B;
    try (refine (P _ eq_refl _); exact Hs).
  pose proof (sem_binop_defined _ _ _ _ _ _ _ _ Hs) as Dv.
  cbn [sem_binary_operation] in Hs. unfold sem_sub in Hs.
  destruct (classify_sub t1 t2) eqn:C; try exact B.
  destruct (psub_pp (sizeof ce ty) sgo c1 c2) as [c|] eqn:E;
    [|apply gcc_ctop; exact Dv].
  destruct v1; try discriminate Hs. destruct v2; try discriminate Hs.
  destruct (eq_block b b0) as [Eb | Eb]; [|discriminate Hs]. subst b0.
  destruct (zlt 0 (sizeof ce ty) && zle (sizeof ce ty) Ptrofs.max_signed) eqn:Z;
    [|discriminate Hs].
  injection Hs as <-. apply andb_prop in Z. destruct Z as [_ Z].
  destruct (zle (sizeof ce ty) Ptrofs.max_signed) as [Zl | Zl]; [|discriminate Z].
  unfold CvalCompCertBridge.gamma_cc_val, engine_bm in G1, G2.
  exact (psub_pp_sound _ _ _ _ _ _ _ _ W1 W2 G1 G2 Zl E).
Qed.

Definition rbinop_oct (oc : oct) (op : binary_operation) (a1 a2 : expr) (sgo : bool)
    (base : acv) : acv :=
  if sgo then
    match op, a1, a2 with
    | Oadd, Etempvar x t1, Etempvar y t2 =>
        if is_si t1 && is_si t2 then
          match op_eval_add x y oc with
          | Some co => CvalLattice.cv_narrow base co
          | None => base
          end
        else base
    | Osub, Etempvar x t1, Etempvar y t2 =>
        if is_si t1 && is_si t2 then
          match op_eval_sub x y oc with
          | Some co => CvalLattice.cv_narrow base co
          | None => base
          end
        else base
    | _, _, _ => base
    end
  else base.

Lemma rbinop_oct_wf : forall oc op a1 a2 sgo base,
  OctTypes.wf_oct oc -> wfc base ->
  wfc (rbinop_oct oc op a1 a2 sgo base).
Proof.
  intros oc op a1 a2 sgo base Woc Wb. unfold rbinop_oct.
  destruct sgo; [|exact Wb].
  destruct op; try exact Wb.
  - destruct a1; try exact Wb; destruct a2; try exact Wb.
    destruct (is_si t && is_si t0); [|exact Wb].
    destruct (op_eval_add i i0 oc) as [co|] eqn:Eo; [|exact Wb].
    apply CvalLattice.cv_narrow_wf; [apply sc_ge0 | exact Wb | eapply op_eval_add_wf; eassumption].
  - destruct a1; try exact Wb; destruct a2; try exact Wb.
    destruct (is_si t && is_si t0); [|exact Wb].
    destruct (op_eval_sub i i0 oc) as [co|] eqn:Eo; [|exact Wb].
    apply CvalLattice.cv_narrow_wf; [apply sc_ge0 | exact Wb | eapply op_eval_sub_wf; eassumption].
Qed.

Lemma rbinop_oct_sound : forall ge e le m oc op a1 a2 sgo base v1 v2 v,
  OctTypes.wf_oct oc -> goct oc le ->
  wfc base -> gcc sgo base v ->
  eval_expr ge e le m a1 v1 -> eval_expr ge e le m a2 v2 ->
  sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v ->
  gcc sgo (rbinop_oct oc op a1 a2 sgo base) v.
Proof.
  intros ge e le m oc op a1 a2 sgo base v1 v2 v Woc Goc Wb Gb E1 E2 Hs.
  unfold rbinop_oct. destruct sgo; [|exact Gb].
  destruct op; try exact Gb.
  - destruct a1; try exact Gb; destruct a2; try exact Gb.
    destruct (is_si t && is_si t0) eqn:S; [|exact Gb].
    apply andb_prop in S. destruct S as [S1 S2]. cbn [typeof] in Hs.
    destruct (op_eval_add i i0 oc) as [co|] eqn:Eo; [|exact Gb].
    destruct (sem_add_si _ _ _ _ _ _ _ S1 S2 Hs) as (i1 & i2 & -> & -> & ->).
    pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E1) as Hx.
    pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E2) as Hy.
    apply gcc_narrow; [exact Wb | eapply op_eval_add_wf; eassumption | exact Gb |].
    eapply op_eval_add_sound; eassumption.
  - destruct a1; try exact Gb; destruct a2; try exact Gb.
    destruct (is_si t && is_si t0) eqn:S; [|exact Gb].
    apply andb_prop in S. destruct S as [S1 S2]. cbn [typeof] in Hs.
    destruct (op_eval_sub i i0 oc) as [co|] eqn:Eo; [|exact Gb].
    destruct (sem_sub_si _ _ _ _ _ _ _ S1 S2 Hs) as (i1 & i2 & -> & -> & ->).
    pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E1) as Hx.
    pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E2) as Hy.
    apply gcc_narrow; [exact Wb | eapply op_eval_sub_wf; eassumption | exact Gb |].
    eapply op_eval_sub_sound; eassumption.
Qed.

(** ========================================================================= *)
(** Section 4: Memory reads                                                   *)
(** ========================================================================= *)

Definition rread (site : Z) (mem : rich_model) (ty : type) (p : acv) (al : alarmset)
    : res :=
  match access_mode ty with
  | By_value chunk =>
      (cvou_val (rm_load chunk (sg_of_type ty) p mem),
       v_init (cvou_flags (rm_load chunk (sg_of_type ty) p mem)),
       al_merge al
         (al_merge
            (al1 AKMemoryAccess site
               (if rm_access_ok (size_chunk chunk) p mem then STTrue else STUnknown))
            (al_merge
               (al1 AKInitialization site
                  (if v_init (cvou_flags (rm_load chunk (sg_of_type ty) p mem))
                   then STTrue else STUnknown))
               (al1 AKDangling site
                  (if v_esc (cvou_flags (rm_load chunk (sg_of_type ty) p mem))
                   then STUnknown else STTrue)))))
  | By_reference => (p, true, al)
  | By_copy => (p, true, al)
  | By_nothing => (ctop, false, al)
  end.

Lemma rread_sound : forall site mem ty p al m b o v,
  wfc p -> wf_alarmset al -> wf_rm mem -> gamma_rm mem m ->
  gcv p (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o)) ->
  deref_loc ty m b o Full v ->
  res_ok (sg_of_type ty) (rread site mem ty p al) v.
Proof.
  intros site mem ty p al m b o v Wp Wal Wm Gm Gp Hd. unfold rread.
  inversion Hd as [chunk v0 Ha Hl | Ha | Ha | ]; subst; rewrite Ha.
  - cbn [Mem.loadv] in Hl. destruct (zle _ _); [|discriminate Hl].
    pose proof (rm_load_sound chunk (sg_of_type ty) p mem m b _ v Wp Wm Gm Gp Hl)
      as (G1 & G2 & _).
    split; [split|]; cbn [fst snd].
    + apply rm_load_wf. exact Wm.
    + destruct (v_init (cvou_flags (rm_load chunk (sg_of_type ty) p mem))) eqn:I.
      * apply G2. intro E. specialize (G1 E). congruence.
      * destruct (Val.eq v Vundef) as [E | E]; [left; exact E | right; exact (G2 E)].
    + repeat apply al_merge_wf; auto using al1_wf.
  - apply res_ok_def; assumption.
  - apply res_ok_def; assumption.
Qed.

(** ========================================================================= *)
(** Section 5: The evaluator                                                  *)
(** ========================================================================= *)

Fixpoint rev (ax : actx) (site : Z) (tm : temp_map) (mem : rich_model) (oc : oct) (a : expr)
    {struct a} : res :=
  match a with
  | Econst_int i ty => (inj (rd32 (sg_of_type ty) i), true, as_none)
  | Econst_float f _ => (fconst64 f, true, as_none)
  | Econst_single f _ => (fconst32 f, true, as_none)
  | Econst_long i ty => (inj (rd64 (sg_of_type ty) i), true, as_none)
  | Evar id ty => rread site mem ty (lv_var ax id) as_none
  | Etempvar id ty =>
      (fst (find_temp tm id (sg_of_type ty)), snd (find_temp tm id (sg_of_type ty)),
       as_none)
  | Ederef a1 ty =>
      rread site mem ty (fst (fst (rev ax site tm mem oc a1))) (snd (rev ax site tm mem oc a1))
  | Eaddrof a1 ty =>
      (fst (lv_ptr ax (rev ax site tm mem oc) a1), true,
       snd (lv_ptr ax (rev ax site tm mem oc) a1))
  | Eunop op a1 ty =>
      (abs_unop op (typeof a1) (sg_of_type ty) (fst (fst (rev ax site tm mem oc a1))),
       true,
       al_merge (snd (rev ax site tm mem oc a1))
         (unop_alarms site op (typeof a1) (fst (fst (rev ax site tm mem oc a1)))))
  | Ebinop op a1 a2 ty =>
      (rbinop_oct oc op a1 a2 (sg_of_type ty)
         (rbinop (ax_cenv ax) op (typeof a1) (typeof a2) (sg_of_type ty)
            (fst (fst (rev ax site tm mem oc a1))) (fst (fst (rev ax site tm mem oc a2)))),
       true,
       al_merge
         (al_merge (snd (rev ax site tm mem oc a1)) (snd (rev ax site tm mem oc a2)))
         (binop_alarms site op (typeof a1) (typeof a2)
            (fst (fst (rev ax site tm mem oc a1))) (fst (fst (rev ax site tm mem oc a2)))))
  | Ecast a1 ty =>
      (abs_cast (typeof a1) ty (fst (fst (rev ax site tm mem oc a1))),
       snd (fst (rev ax site tm mem oc a1)),
       al_merge (snd (rev ax site tm mem oc a1)) (cast_alarms site (typeof a1) ty))
  | Efield a1 i ty =>
      match fld_ptr (ax_cenv ax) (typeof a1) i (fst (fst (rev ax site tm mem oc a1))) with
      | Some p => rread site mem ty p (snd (rev ax site tm mem oc a1))
      | None =>
          (ctop, false,
           al_merge (snd (rev ax site tm mem oc a1)) (al1 AKMemoryAccess site STUnknown))
      end
  | Esizeof _ _ => (ctop, true, as_none)
  | Ealignof _ _ => (ctop, true, as_none)
  end.

Lemma rev_sound : forall ge ax site tm mem oc e le m,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  (forall a v, eval_expr ge e le m a v ->
     res_ok (sg_of_type (typeof a)) (rev ax site tm mem oc a) v) /\
  (forall a b o bf, eval_lvalue ge e le m a b o bf ->
     lv_ok ax (rev ax site tm mem oc) a b o bf).
Proof.
  intros ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc.
  apply eval_expr_lvalue_ind.
  - intros i ty. cbn [rev typeof].
    apply res_ok_def; [apply inj_wf | rewrite gcc_vint; apply inj_g | apply as_none_wf].
  - intros f ty. cbn [rev].
    apply res_ok_def; [apply fconst64_wf | apply fconst64_g | apply as_none_wf].
  - intros f ty. cbn [rev].
    apply res_ok_def; [apply fconst32_wf | apply fconst32_g | apply as_none_wf].
  - intros i ty. cbn [rev typeof].
    apply res_ok_def; [apply inj_wf | rewrite gcc_vlong; apply inj_g | apply as_none_wf].
  - intros id ty v Hv. cbn [rev typeof]. eapply find_temp_ok; eauto.
  - intros a ty loc ofs _ (W & Wal & G & _). cbn [rev].
    apply res_ok_def; [exact W | exact G | exact Wal].
  - intros op a ty v1 v _ [R Wal] Hs. cbn [rev typeof].
    pose proof (rsound_strong _ _ _ _ R (sem_unop_arg_def _ _ _ _ _ Hs)) as G.
    apply res_ok_def; [apply abs_unop_wf; exact (proj1 R) |
                       | apply al_merge_wf; [exact Wal | apply unop_alarms_wf]].
    eapply abs_unop_sound; [exact (proj1 R) | exact G | exact Hs].
  - intros op a1 a2 ty v1 v2 v Ev1 [R1 Wal1] Ev2 [R2 Wal2] Hs. cbn [rev typeof].
    destruct (sem_binop_args_def _ _ _ _ _ _ _ _ Hs) as [D1 D2].
    pose proof (rsound_strong _ _ _ _ R1 D1) as G1.
    pose proof (rsound_strong _ _ _ _ R2 D2) as G2.
    pose proof Hs as Hs0.
    rewrite <- (proj1 Hctx) in Hs.
    apply res_ok_def.
    + apply rbinop_oct_wf; [exact Woc | apply rbinop_wf; [exact (proj1 R1) | exact (proj1 R2)]].
    + eapply rbinop_oct_sound; [exact Woc | exact Goc | apply rbinop_wf; [exact (proj1 R1) | exact (proj1 R2)] | | exact Ev1 | exact Ev2 | exact Hs0].
      eapply rbinop_sound; [exact (proj1 R1) | exact (proj1 R2) | exact G1 | exact G2 | exact Hs].
    + apply al_merge_wf; [apply al_merge_wf; assumption | apply binop_alarms_wf].
  - intros a ty v1 v _ [[W G] Wal] Hs. cbn [rev typeof].
    split; [split|]; cbn [fst snd].
    + apply abs_cast_wf. exact W.
    + destruct (snd (fst (rev ax site tm mem oc a))).
      * eapply abs_cast_sound; eauto.
      * destruct G as [-> | G].
        -- left. eapply sem_cast_undef; eauto.
        -- right. eapply abs_cast_sound; eauto.
    + apply al_merge_wf; [exact Wal | apply cast_alarms_wf].
  - intros ty1 ty. cbn [rev]. apply res_ok_top; [apply vptrofs_def | apply as_none_wf].
  - intros ty1 ty. cbn [rev]. apply res_ok_top; [apply vptrofs_def | apply as_none_wf].
  - intros a loc ofs bf v Hl (W & Wal & G & Bf) Hd.
    destruct a; try (inversion Hl; fail); cbn [rev typeof]; cbn [lv_ptr fst snd] in *.
    + subst bf. eapply rread_sound; eauto.
    + subst bf. eapply rread_sound; eauto.
    + match goal with
      | |- context [fld_ptr ?ce ?t ?i ?c] =>
          destruct (fld_ptr ce t i c) as [p|] eqn:E
      end.
      * assert (bf = Full).
        { revert Bf E. unfold fld_ptr. destruct (fld_ofs _ _ _); intros Bf E;
            [exact Bf | discriminate E]. }
        subst bf. eapply rread_sound; eauto.
      * split; [apply rsound_top|]. cbn [snd].
        apply al_merge_wf; [exact Wal | apply al1_wf].
  - intros id l ty He. unfold lv_ok. cbn [lv_ptr fst snd].
    destruct (lv_var_ok ge ax e id l Hctx) as [W G]; [left; eauto|].
    rewrite Ptrofs.unsigned_zero. auto using as_none_wf.
  - intros id l ty He Hf. unfold lv_ok. cbn [lv_ptr fst snd].
    destruct (lv_var_ok ge ax e id l Hctx) as [W G]; [right; auto|].
    rewrite Ptrofs.unsigned_zero. auto using as_none_wf.
  - intros a ty l ofs _ [R Wal]. unfold lv_ok. cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    split; [exact (proj1 R) | split; [exact Wal | split; [exact G | reflexivity]]].
  - intros a i ty l ofs id co att delta bf _ [R Wal] Hty Hco Hfo. unfold lv_ok.
    cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    rewrite <- (proj1 Hctx) in Hco, Hfo.
    destruct (fld_ofs (ax_cenv ax) (typeof a) i) as [d|] eqn:Eo.
    + pose proof Eo as Eo'. rewrite Hty in Eo'.
      destruct (fld_ofs_struct _ _ _ _ _ _ _ _ Hco Hfo Eo') as [-> ->].
      destruct (fld_ptr (ax_cenv ax) (typeof a) i (fst (fst (rev ax site tm mem oc a))))
        as [p|] eqn:Ep; [|unfold fld_ptr in Ep; rewrite Eo in Ep; discriminate Ep].
      split; [exact (fld_ptr_wf _ _ _ _ _ (proj1 R) Ep)
             | split; [exact Wal | split; [|reflexivity]]].
      exact (fld_ptr_g _ _ _ _ _ _ _ _ (proj1 R) G Eo Ep).
    + unfold fld_ptr. rewrite Eo.
      split; [apply ctop_wf | split; [exact Wal | split; [|exact I]]].
      apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos l) _)). reflexivity.
  - intros a i ty l ofs id co att delta bf _ [R Wal] Hty Hco Hfo. unfold lv_ok.
    cbn [lv_ptr fst snd].
    pose proof (rsound_strong _ _ _ _ R ltac:(discriminate)) as G.
    rewrite <- (proj1 Hctx) in Hco, Hfo.
    destruct (fld_ofs (ax_cenv ax) (typeof a) i) as [d|] eqn:Eo.
    + pose proof Eo as Eo'. rewrite Hty in Eo'.
      destruct (fld_ofs_union _ _ _ _ _ _ _ _ Hco Hfo Eo') as [-> ->].
      destruct (fld_ptr (ax_cenv ax) (typeof a) i (fst (fst (rev ax site tm mem oc a))))
        as [p|] eqn:Ep; [|unfold fld_ptr in Ep; rewrite Eo in Ep; discriminate Ep].
      split; [exact (fld_ptr_wf _ _ _ _ _ (proj1 R) Ep)
             | split; [exact Wal | split; [|reflexivity]]].
      exact (fld_ptr_g _ _ _ _ _ _ _ _ (proj1 R) G Eo Ep).
    + unfold fld_ptr. rewrite Eo.
      split; [apply ctop_wf | split; [exact Wal | split; [|exact I]]].
      apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos l) _)). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 6: Guarded entry points (well-formed on every input)              *)
(** ========================================================================= *)

Lemma guard_gcc : forall sg cv v, gcc sg cv v -> gcc sg (TransferStmt.ts_guard_cval cv) v.
Proof.
  intros sg cv v G. unfold TransferStmt.ts_guard_cval.
  destruct (TransferStmt.ts_wf_cval_b cv); [exact G|].
  apply gcc_ctop. eapply gcc_def; eauto.
Qed.

Lemma guard_ptr : forall cv b o,
  gcv cv (CvalTypes.CCPtr (Z.pos b) o) ->
  gcv (TransferStmt.ts_guard_cval cv) (CvalTypes.CCPtr (Z.pos b) o).
Proof.
  intros cv b o G. unfold TransferStmt.ts_guard_cval.
  destruct (TransferStmt.ts_wf_cval_b cv); [exact G|].
  apply (CvalSpec.cv_top_sound (CvalTypes.CCPtr (Z.pos b) o)). reflexivity.
Qed.

Definition rev_expr (ax : actx) (site : Z) (tm : temp_map) (mem : rich_model) (oc : oct)
    (a : expr) : res :=
  (TransferStmt.ts_guard_cval (fst (fst (rev ax site tm mem oc a))),
   snd (fst (rev ax site tm mem oc a)),
   TransferStmt.ts_guard_alarms (snd (rev ax site tm mem oc a))).

Definition rev_lval (ax : actx) (site : Z) (tm : temp_map) (mem : rich_model) (oc : oct)
    (a : expr) : acv * alarmset :=
  (TransferStmt.ts_guard_cval (fst (lv_ptr ax (rev ax site tm mem oc) a)),
   TransferStmt.ts_guard_alarms (snd (lv_ptr ax (rev ax site tm mem oc) a))).

Definition lv_full (ax : actx) (a : expr) : bool :=
  match a with
  | Efield a1 i _ =>
      match fld_ofs (ax_cenv ax) (typeof a1) i with
      | Some _ => true
      | None => false
      end
  | _ => true
  end.

Theorem rev_expr_wf : forall ax site tm mem oc a,
  wfc (fst (fst (rev_expr ax site tm mem oc a))) /\
  wf_alarmset (snd (rev_expr ax site tm mem oc a)).
Proof.
  intros. split; [apply TransferStmt.ts_guard_cval_wf | apply TransferStmt.ts_guard_alarms_wf].
Qed.

Theorem rev_lval_wf : forall ax site tm mem oc a,
  wfc (fst (rev_lval ax site tm mem oc a)) /\ wf_alarmset (snd (rev_lval ax site tm mem oc a)).
Proof.
  intros. split; [apply TransferStmt.ts_guard_cval_wf | apply TransferStmt.ts_guard_alarms_wf].
Qed.

Theorem rev_expr_sound : forall ge ax site tm mem oc e le m a v,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  eval_expr ge e le m a v ->
  if snd (fst (rev_expr ax site tm mem oc a))
  then gcc (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))) v
  else v = Vundef \/ gcc (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))) v.
Proof.
  intros ge ax site tm mem oc e le m a v Wax Wt Wm Woc Hctx Gt Gm Goc Ev.
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [S _].
  destruct (S _ _ Ev) as [[W G] _]. unfold rev_expr. cbn [fst snd].
  destruct (snd (fst (rev ax site tm mem oc a))).
  - apply guard_gcc. exact G.
  - destruct G as [G | G]; [left; exact G | right; apply guard_gcc; exact G].
Qed.

Theorem rev_lval_sound : forall ge ax site tm mem oc e le m a b o bf,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> OctTypes.wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  eval_lvalue ge e le m a b o bf ->
  gcv (fst (rev_lval ax site tm mem oc a)) (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned o)) /\
  (lv_full ax a = true -> bf = Full).
Proof.
  intros ge ax site tm mem oc e le m a b o bf Wax Wt Wm Woc Hctx Gt Gm Goc Ev.
  destruct (rev_sound ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc) as [_ S].
  destruct (S _ _ _ _ Ev) as (W & Wal & G & Bf). unfold rev_lval. cbn [fst snd].
  split; [apply guard_ptr; exact G|].
  intros F. destruct a; try exact Bf. cbn [lv_full] in F.
  destruct (fld_ofs (ax_cenv ax) (typeof a) i); [exact Bf | discriminate F].
Qed.
