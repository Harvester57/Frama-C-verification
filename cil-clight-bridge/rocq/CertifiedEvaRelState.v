(** * CertifiedEvaRelState: Relational buffer-length, linear-difference,
      and NUL-terminated C-string abstract state and CompCert 3.18 soundness.

      Extends `CertifiedEvaDomain` with lightweight relational predicates
      proved directly against CompCert 3.18 `Clight.eval_expr`, `Cop`, and
      `Memory.Mem`:
      - `PRRemGe`: remaining buffer bytes >= coeff * var + bias (vacuous on NULL)
      - `PRDiffLe`: linear integer difference lhs - rhs <= bound
      - `PRSubDef` / `PRAddDef`: 3-variable linear definitions
      - `PRDecOf`: unsigned wrap-guarded post-decrement relation
      - `cstr_nul_terminated`: NUL-terminated readable byte string in CompCert `Mem`
      - `copy_prefix`: byte-wise prefix equality between disjoint buffers *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Integer representation tags and value decoding                         *)
(* ========================================================================= *)

Inductive int_repr : Type :=
  | IRI32
  | IRU32
  | IRI64
  | IRU64.

Definition int_repr_eqb (r1 r2 : int_repr) : bool :=
  match r1, r2 with
  | IRI32, IRI32 => true
  | IRU32, IRU32 => true
  | IRI64, IRI64 => true
  | IRU64, IRU64 => true
  | _, _ => false
  end.

Lemma int_repr_eqb_eq : forall r1 r2, int_repr_eqb r1 r2 = true <-> r1 = r2.
Proof.
  destruct r1, r2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Definition eval_int_repr (ir : int_repr) (v : val) (z : Z) : Prop :=
  match ir, v with
  | IRI32, Vint n => z = Int.signed n
  | IRU32, Vint n => z = Int.unsigned n
  | IRI64, Vlong n => z = Int64.signed n
  | IRU64, Vlong n => z = Int64.unsigned n
  | _, _ => False
  end.

Lemma eval_int_repr_det : forall ir v z1 z2,
  eval_int_repr ir v z1 -> eval_int_repr ir v z2 -> z1 = z2.
Proof.
  intros ir v z1 z2 H1 H2.
  destruct ir, v; simpl in *; try contradiction; congruence.
Qed.

Definition btype_int_repr (t : btype) : option int_repr :=
  match t with
  | BTint _ BSigned false => Some IRI32
  | BTint _ BUnsigned false => Some IRU32
  | BTlong BSigned false => Some IRI64
  | BTlong BUnsigned false => Some IRU64
  | _ => None
  end.

Definition av_bounds_for_repr (ir : int_repr) (av : abs_val) : option (Z * Z) :=
  match ir, av with
  | IRI32, AVInt lo hi => if Z.leb lo hi then Some (lo, hi) else None
  | IRU32, AVUInt lo hi => if Z.leb lo hi then Some (lo, hi) else None
  | IRI64, AVI64 lo hi => if Z.leb lo hi then Some (lo, hi) else None
  | IRU64, AVU64 lo hi => if Z.leb lo hi then Some (lo, hi) else None
  | _, _ => None
  end.

Lemma av_bounds_for_repr_sound : forall mb bs ir av v lo hi,
  av_bounds_for_repr ir av = Some (lo, hi) ->
  gamma_val mb bs av v ->
  exists z, eval_int_repr ir v z /\ lo <= z <= hi.
Proof.
  intros mb bs ir av v lo hi Hbr Hg.
  destruct ir, av; simpl in Hbr; try discriminate;
    destruct (Z.leb lo0 hi0) eqn:Hle; try discriminate;
    injection Hbr as <- <-;
    destruct Hg as [n [-> Hrng]];
    (eexists; split; [reflexivity | exact Hrng]).
Qed.

(* ========================================================================= *)
(* 2. Relational predicates and C-string / copy-prefix invariants            *)
(* ========================================================================= *)

Inductive ptr_rel : Type :=
  | PRRemGe (ptr_id : Z) (coeff : Z) (var_id : Z) (var_ir : int_repr) (bias : Z)
  | PRDiffLe (lhs_id : Z) (lhs_ir : int_repr) (rhs_id : Z) (rhs_ir : int_repr) (bound : Z)
  | PRSubDef (dst_id : Z) (dst_ir : int_repr) (a_id : Z) (a_ir : int_repr)
             (b_id : Z) (b_ir : int_repr) (bias : Z)
  | PRAddDef (dst_id : Z) (dst_ir : int_repr) (a_id : Z) (a_ir : int_repr)
             (b_id : Z) (b_ir : int_repr) (bias : Z)
  | PRDecOf (new_id : Z) (old_id : Z) (ir : int_repr).

Definition ptr_rel_eqb (r1 r2 : ptr_rel) : bool :=
  match r1, r2 with
  | PRRemGe p1 c1 v1 ir1 b1, PRRemGe p2 c2 v2 ir2 b2 =>
      Z.eqb p1 p2 && Z.eqb c1 c2 && Z.eqb v1 v2 && int_repr_eqb ir1 ir2 && Z.eqb b1 b2
  | PRDiffLe l1 ir1 r1_ ir2 b1, PRDiffLe l2 ir3 r2_ ir4 b2 =>
      Z.eqb l1 l2 && int_repr_eqb ir1 ir3 && Z.eqb r1_ r2_ && int_repr_eqb ir2 ir4 && Z.eqb b1 b2
  | PRSubDef d1 id1 a1 ia1 b1 ib1 k1, PRSubDef d2 id2 a2 ia2 b2 ib2 k2 =>
      Z.eqb d1 d2 && int_repr_eqb id1 id2 && Z.eqb a1 a2 && int_repr_eqb ia1 ia2 &&
      Z.eqb b1 b2 && int_repr_eqb ib1 ib2 && Z.eqb k1 k2
  | PRAddDef d1 id1 a1 ia1 b1 ib1 k1, PRAddDef d2 id2 a2 ia2 b2 ib2 k2 =>
      Z.eqb d1 d2 && int_repr_eqb id1 id2 && Z.eqb a1 a2 && int_repr_eqb ia1 ia2 &&
      Z.eqb b1 b2 && int_repr_eqb ib1 ib2 && Z.eqb k1 k2
  | PRDecOf n1 o1 ir1, PRDecOf n2 o2 ir2 =>
      Z.eqb n1 n2 && Z.eqb o1 o2 && int_repr_eqb ir1 ir2
  | _, _ => false
  end.

Lemma ptr_rel_eqb_eq : forall r1 r2, ptr_rel_eqb r1 r2 = true <-> r1 = r2.
Proof.
  destruct r1, r2; simpl; split; intro H; try discriminate;
    try (inversion H; subst; repeat rewrite andb_true_iff;
         repeat split; try apply Z.eqb_refl; try apply int_repr_eqb_eq; reflexivity);
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H1 : _ /\ _ |- _ => destruct H1
    | H1 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H1
    | H1 : int_repr_eqb _ _ = true |- _ => apply int_repr_eqb_eq in H1
    end; subst; reflexivity.
Qed.

Definition gamma_ptr_rel (bs : block -> Z) (le : Clight.temp_env) (r : ptr_rel) : Prop :=
  match r with
  | PRRemGe pid coeff vid vir bias =>
      pid > 0 /\ vid > 0 /\
      exists vp vv zv,
        Maps.PTree.get (pos_of_z pid) le = Some vp /\
        Maps.PTree.get (pos_of_z vid) le = Some vv /\
        eval_int_repr vir vv zv /\
        (vp = Vlong Int64.zero \/
         exists b ofs,
           vp = Vptr b ofs /\
           Ptrofs.unsigned ofs <= bs b /\
           bs b - Ptrofs.unsigned ofs >= coeff * zv + bias)
  | PRDiffLe lid lir rid rir bound =>
      lid > 0 /\ rid > 0 /\
      exists vl vr zl zr,
        Maps.PTree.get (pos_of_z lid) le = Some vl /\
        Maps.PTree.get (pos_of_z rid) le = Some vr /\
        eval_int_repr lir vl zl /\
        eval_int_repr rir vr zr /\
        zl - zr <= bound
  | PRSubDef did dir aid air bid bir bias =>
      did > 0 /\ aid > 0 /\ bid > 0 /\
      exists vd va vb zd za zb,
        Maps.PTree.get (pos_of_z did) le = Some vd /\
        Maps.PTree.get (pos_of_z aid) le = Some va /\
        Maps.PTree.get (pos_of_z bid) le = Some vb /\
        eval_int_repr dir vd zd /\
        eval_int_repr air va za /\
        eval_int_repr bir vb zb /\
        zd = za - zb + bias
  | PRAddDef did dir aid air bid bir bias =>
      did > 0 /\ aid > 0 /\ bid > 0 /\
      exists vd va vb zd za zb,
        Maps.PTree.get (pos_of_z did) le = Some vd /\
        Maps.PTree.get (pos_of_z aid) le = Some va /\
        Maps.PTree.get (pos_of_z bid) le = Some vb /\
        eval_int_repr dir vd zd /\
        eval_int_repr air va za /\
        eval_int_repr bir vb zb /\
        zd = za + zb + bias
  | PRDecOf nid oid ir =>
      nid > 0 /\ oid > 0 /\
      (ir = IRU32 \/ ir = IRU64) /\
      exists vn vo zn zo,
        Maps.PTree.get (pos_of_z nid) le = Some vn /\
        Maps.PTree.get (pos_of_z oid) le = Some vo /\
        eval_int_repr ir vn zn /\
        eval_int_repr ir vo zo /\
        (zo > 0 -> zn = zo - 1)
  end.

Definition gamma_ptr_rels (bs : block -> Z) (le : Clight.temp_env)
  (rels : list ptr_rel) : Prop :=
  forall r, In r rels -> gamma_ptr_rel bs le r.

Definition cstr_nul_terminated (bs : block -> Z) (m : mem) (b : block) (ofs : Z) : Prop :=
  0 <= ofs /\ ofs < bs b /\ bs b <= u64_max /\
  exists k,
    ofs <= k < bs b /\
    (forall j, ofs <= j <= k -> Mem.valid_access m Mint8unsigned b j Readable) /\
    Mem.load Mint8unsigned m b k = Some (Vint Int.zero).

Definition gamma_cstrs (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (cstrs : list Z) : Prop :=
  forall pid, In pid cstrs ->
    pid > 0 /\
    exists b ofs,
      Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) /\
      cstr_nul_terminated bs m b (Ptrofs.unsigned ofs).

Record cstr_byte_alias : Type := mk_cstr_byte_alias { cba_tmp : Z; cba_ptr : Z; cba_ir : int_repr; cba_nz : bool }.
Definition cba_eqb (a1 a2 : cstr_byte_alias) : bool :=
  Z.eqb (cba_tmp a1) (cba_tmp a2) && Z.eqb (cba_ptr a1) (cba_ptr a2) &&
  int_repr_eqb (cba_ir a1) (cba_ir a2) && Bool.eqb (cba_nz a1) (cba_nz a2).
Lemma cba_eqb_eq : forall a1 a2, cba_eqb a1 a2 = true <-> a1 = a2.
Proof.
  destruct a1, a2; unfold cba_eqb; simpl; split; intro H;
  [ repeat rewrite andb_true_iff in H; destruct H as [[[H1 H2] H3] H4];
    apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; apply int_repr_eqb_eq in H3; apply Bool.eqb_prop in H4; congruence
  | injection H as -> -> -> ->; repeat rewrite andb_true_iff; repeat split; try apply Z.eqb_refl; try apply Bool.eqb_reflx; apply int_repr_eqb_eq; reflexivity ].
Qed.

Definition gamma_cstr_alias (le : Clight.temp_env) (m : mem) (a : cstr_byte_alias) : Prop :=
  cba_tmp a > 0 /\ cba_ptr a > 0 /\
  exists vt zt b ofs vb,
    Maps.PTree.get (pos_of_z (cba_tmp a)) le = Some vt /\ eval_int_repr (cba_ir a) vt zt /\
    Maps.PTree.get (pos_of_z (cba_ptr a)) le = Some (Vptr b ofs) /\
    Mem.load Mint8unsigned m b (Ptrofs.unsigned ofs) = Some (Vint vb) /\ (zt <> 0 <-> vb <> Int.zero) /\
    (cba_nz a = true -> zt <> 0).

Definition gamma_cstr_aliases (le : Clight.temp_env) (m : mem) (als : list cstr_byte_alias) : Prop :=
  forall a, In a als -> gamma_cstr_alias le m a.

Record copy_prefix : Type := mk_copy_prefix { cp_dst : Z; cp_src : Z; cp_idx : Z; cp_ir : int_repr; cp_len : Z }.
Definition cp_eqb (c1 c2 : copy_prefix) : bool :=
  Z.eqb (cp_dst c1) (cp_dst c2) && Z.eqb (cp_src c1) (cp_src c2) &&
  Z.eqb (cp_idx c1) (cp_idx c2) && int_repr_eqb (cp_ir c1) (cp_ir c2) && Z.eqb (cp_len c1) (cp_len c2).
Lemma cp_eqb_eq : forall c1 c2, cp_eqb c1 c2 = true <-> c1 = c2.
Proof.
  destruct c1, c2; unfold cp_eqb; simpl; split; intro H;
  [ repeat rewrite andb_true_iff in H; destruct H as [[[[H1 H2] H3] H4] H5];
    apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; apply Z.eqb_eq in H3;
    apply int_repr_eqb_eq in H4; apply Z.eqb_eq in H5; congruence
  | injection H as -> -> -> -> ->; repeat rewrite andb_true_iff; repeat split; try apply Z.eqb_refl; apply int_repr_eqb_eq; reflexivity ].
Qed.

Definition gamma_copy_prefix (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (cp : copy_prefix) : Prop :=
  cp_dst cp > 0 /\ cp_src cp > 0 /\ cp_idx cp > 0 /\ cp_len cp > 0 /\
  exists bd bsrc vi zi,
    Maps.PTree.get (pos_of_z (cp_dst cp)) le = Some (Vptr bd Ptrofs.zero) /\
    Maps.PTree.get (pos_of_z (cp_src cp)) le = Some (Vptr bsrc Ptrofs.zero) /\
    Maps.PTree.get (pos_of_z (cp_idx cp)) le = Some vi /\
    eval_int_repr (cp_ir cp) vi zi /\
    bd <> bsrc /\
    cp_len cp <= bs bd /\
    bs bsrc = cp_len cp /\
    forall j, 0 <= j < zi ->
      Mem.load Mint8unsigned m bd j = Mem.load Mint8unsigned m bsrc j.

Definition gamma_copy_prefixes (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (cps : list copy_prefix) : Prop :=
  forall cp, In cp cps -> gamma_copy_prefix bs le m cp.

Record byte_idx_alias : Type := mk_byte_idx_alias {
  bia_tmp : Z;
  bia_src : Z;
  bia_idx : Z;
  bia_ir : int_repr;
}.

Definition bia_eqb (a1 a2 : byte_idx_alias) : bool :=
  Z.eqb (bia_tmp a1) (bia_tmp a2) &&
  Z.eqb (bia_src a1) (bia_src a2) &&
  Z.eqb (bia_idx a1) (bia_idx a2) &&
  int_repr_eqb (bia_ir a1) (bia_ir a2).

Lemma bia_eqb_eq : forall a1 a2, bia_eqb a1 a2 = true <-> a1 = a2.
Proof.
  destruct a1, a2; unfold bia_eqb; simpl; split; intro H.
  - repeat rewrite andb_true_iff in H; destruct H as [[[H1 H2] H3] H4].
    apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; apply Z.eqb_eq in H3;
    apply int_repr_eqb_eq in H4; congruence.
  - injection H as -> -> -> ->; repeat rewrite andb_true_iff;
    repeat split; try apply Z.eqb_refl; apply int_repr_eqb_eq; reflexivity.
Qed.

Definition gamma_byte_idx_alias (le : Clight.temp_env) (m : mem)
  (a : byte_idx_alias) : Prop :=
  bia_tmp a > 0 /\ bia_src a > 0 /\ bia_idx a > 0 /\
  exists vt bsrc vi zi vb,
    Maps.PTree.get (pos_of_z (bia_tmp a)) le = Some vt /\
    Maps.PTree.get (pos_of_z (bia_src a)) le = Some (Vptr bsrc Ptrofs.zero) /\
    Maps.PTree.get (pos_of_z (bia_idx a)) le = Some vi /\
    eval_int_repr (bia_ir a) vi zi /\
    0 <= zi /\
    Mem.load Mint8unsigned m bsrc zi = Some (Vint vb) /\
    (vt = Vint (Int.zero_ext 8 vb) \/ vt = Vint (Int.sign_ext 8 vb)).

Definition gamma_byte_idx_aliases (le : Clight.temp_env) (m : mem)
  (als : list byte_idx_alias) : Prop :=
  forall a, In a als -> gamma_byte_idx_alias le m a.

Definition gamma_distinct_bases (le : Clight.temp_env) (dbs : list (Z * Z)) : Prop :=
  forall p1 p2, In (p1, p2) dbs ->
    p1 > 0 /\ p2 > 0 /\
    forall b1 o1 b2 o2,
      Maps.PTree.get (pos_of_z p1) le = Some (Vptr b1 o1) ->
      Maps.PTree.get (pos_of_z p2) le = Some (Vptr b2 o2) ->
      b1 <> b2.

Definition pair_distinct (dbs : list (Z * Z)) (p1 p2 : Z) : bool :=
  existsb (fun '(a, b) =>
    (Z.eqb a p1 && Z.eqb b p2) || (Z.eqb a p2 && Z.eqb b p1)) dbs.

Lemma pair_distinct_sound : forall le dbs p1 p2 b1 o1 b2 o2,
  gamma_distinct_bases le dbs ->
  pair_distinct dbs p1 p2 = true ->
  Maps.PTree.get (pos_of_z p1) le = Some (Vptr b1 o1) ->
  Maps.PTree.get (pos_of_z p2) le = Some (Vptr b2 o2) ->
  b1 <> b2.
Proof.
  intros le dbs p1 p2 b1 o1 b2 o2 Hdb Hpd H1 H2.
  unfold pair_distinct in Hpd. apply existsb_exists in Hpd.
  destruct Hpd as [[a b] [Hin Heq]].
  destruct (Hdb a b Hin) as [_ [_ Hneq]].
  apply orb_true_iff in Heq; destruct Heq as [Heq | Heq];
    apply andb_true_iff in Heq; destruct Heq as [Ea Eb];
    apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; subst.
  - eapply Hneq; eassumption.
  - intro Heq; subst; eapply Hneq; eauto.
Qed.

(* ========================================================================= *)
(* 3. Relational queries: remaining bytes, differences, non-NUL C-strings    *)
(* ========================================================================= *)

Definition av_is_nonnull_ptr (av : abs_val) : bool :=
  match av with
  | AVPtr _ ol oh sz => Z.leb 0 ol && Z.leb ol oh && Z.leb oh sz
  | AVPtrBound ol oh rem al => Z.leb 0 ol && Z.leb ol oh && Z.leb 0 rem && Z.ltb 0 al
  | _ => false
  end.

Definition av_ptr_align (av : abs_val) : Z :=
  match av with
  | AVPtr _ _ _ _ => 1
  | AVPtrBound _ _ _ al => if Z.ltb 0 al then al else 1
  | _ => 1
  end.

Definition av_static_rem (av : abs_val) : Z :=
  match av with
  | AVPtr _ ol oh sz =>
      if Z.leb 0 ol && Z.leb ol oh && Z.leb oh sz then sz - oh else 0
  | AVPtrBound ol oh rem al =>
      if Z.leb 0 ol && Z.leb ol oh && Z.leb 0 rem && Z.ltb 0 al then rem else 0
  | _ => 0
  end.

Definition eval_lin_lb (coeff lo hi bias : Z) : Z :=
  if Z.leb 0 coeff then coeff * lo + bias
  else coeff * hi + bias.

Lemma eval_lin_lb_sound : forall coeff lo hi bias z,
  lo <= z <= hi ->
  coeff * z + bias >= eval_lin_lb coeff lo hi bias.
Proof.
  intros coeff lo hi bias z Hrng.
  unfold eval_lin_lb. destruct (Z.leb 0 coeff) eqn:Hc.
  - apply Z.leb_le in Hc. nia.
  - apply Z.leb_gt in Hc. nia.
Qed.

Fixpoint rel_var_rem_lb_aux (ae : abs_env) (rels : list ptr_rel) (pid : Z) : Z :=
  match rels with
  | nil => 0
  | PRRemGe p coeff vid vir bias :: tl =>
      let rest := rel_var_rem_lb_aux ae tl pid in
      if Z.eqb p pid then
        match av_bounds_for_repr vir (ae_get ae vid) with
        | Some (lo, hi) => Z.max rest (eval_lin_lb coeff lo hi bias)
        | None => rest
        end
      else rest
  | _ :: tl => rel_var_rem_lb_aux ae tl pid
  end.

Definition rel_var_rem_lb (ae : abs_env) (rels : list ptr_rel) (cstrs : list Z)
  (pid : Z) : Z :=
  let s_rem := av_static_rem (ae_get ae pid) in
  let r_rem := rel_var_rem_lb_aux ae rels pid in
  let c_rem := if existsb (Z.eqb pid) cstrs then 1 else 0 in
  Z.max (Z.max s_rem r_rem) c_rem.

Lemma av_is_nonnull_ptr_sound : forall mb bs av v,
  av_is_nonnull_ptr av = true ->
  gamma_val mb bs av v ->
  exists b ofs,
    v = Vptr b ofs /\
    0 <= Ptrofs.unsigned ofs /\
    Ptrofs.unsigned ofs <= bs b /\
    0 < av_ptr_align av /\
    (av_ptr_align av | Ptrofs.unsigned ofs).
Proof.
  intros mb bs av v Hnn Hg.
  destruct av; simpl in Hnn, Hg; try discriminate.
  - repeat rewrite andb_true_iff in Hnn; destruct Hnn as [[H1 H2] H3].
    apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3.
    destruct Hg as [ofs [-> [_ [Hbs Hro]]]].
    exists (fst (mb base_id)), ofs. repeat split; try lia; apply Z.divide_1_l.
  - repeat rewrite andb_true_iff in Hnn; destruct Hnn as [[[H1 H2] H3] H4].
    apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.ltb_lt in H4.
    destruct Hg as [b [ofs [-> [_ [Hro [Hrem [Hal Hdiv]]]]]]].
    exists b, ofs. simpl.
    destruct (Z.ltb 0 align) eqn:Ea; [|apply Z.ltb_ge in Ea; lia].
    repeat split; try lia; assumption.
Qed.

Lemma av_static_rem_pos_sound : forall mb bs av b ofs,
  gamma_val mb bs av (Vptr b ofs) ->
  av_static_rem av > 0 ->
  Ptrofs.unsigned ofs + av_static_rem av <= bs b.
Proof.
  intros mb bs av b ofs Hg Hpos.
  destruct av; simpl in *; try lia; try contradiction.
  - destruct Hg as [ofs0 [Heq [_ [Hbs Hro]]]]. injection Heq as Hb <-; subst b.
    destruct (Z.leb 0 off_lo && Z.leb off_lo off_hi && Z.leb off_hi buf_size) eqn:Hc; [|lia].
    repeat rewrite andb_true_iff in Hc; destruct Hc as [[H1 H2] H3].
    apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3. lia.
  - destruct Hg as [b0 [ofs0 [Heq [_ [Hro [Hrem _]]]]]]. injection Heq as <- <-.
    destruct (Z.leb 0 off_lo && Z.leb off_lo off_hi && Z.leb 0 rem_lo && Z.ltb 0 align) eqn:Hc; [|lia].
    lia.
Qed.

Lemma rel_var_rem_lb_aux_sound : forall mb bs ae rels le pid b ofs,
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Ptrofs.unsigned ofs <= bs b ->
  bs b - Ptrofs.unsigned ofs >= rel_var_rem_lb_aux ae rels pid.
Proof.
  intros mb bs ae rels le pid b ofs Hge Hgr Hpt Hle.
  induction rels as [|r tl IH]; simpl; [lia|].
  assert (IH' : bs b - Ptrofs.unsigned ofs >= rel_var_rem_lb_aux ae tl pid).
  { apply IH. intros r' Hin. apply Hgr. right. exact Hin. }
  destruct r as [p coeff vid vir bias | | | |]; try exact IH'.
  destruct (Z.eqb p pid) eqn:Ep; [|exact IH'].
  apply Z.eqb_eq in Ep; subst p.
  destruct (av_bounds_for_repr vir (ae_get ae vid)) as [[lo hi]|] eqn:Ebr; [|exact IH'].
  destruct (Hgr (PRRemGe pid coeff vid vir bias) (or_introl eq_refl))
    as [Hpid [Hvid [vp [vv [zv [Hptp [Hptv [Hevir Hdisj]]]]]]]].
  assert (Hnt : ae_get ae vid <> AVTop).
  { intro Ht. rewrite Ht in Ebr. destruct vir; discriminate. }
  destruct (Hge vid Hvid Hnt) as [vv' [Hptv' Hgv']].
  rewrite Hptv in Hptv'; injection Hptv' as <-.
  destruct (av_bounds_for_repr_sound mb bs vir (ae_get ae vid) vv lo hi Ebr Hgv')
    as [zv' [Hevir' Hrng]].
  assert (Ez : zv = zv') by (eapply eval_int_repr_det; eassumption); subst zv'.
  rewrite Hpt in Hptp; injection Hptp as <-.
  destruct Hdisj as [Habs | [b' [ofs' [Heq [_ Hrem]]]]]; [discriminate|].
  injection Heq as <- <-.
  pose proof (eval_lin_lb_sound coeff lo hi bias zv Hrng) as Hlb.
  lia.
Qed.

Lemma rel_var_rem_lb_sound : forall mb bs ae rels cstrs le m pid b ofs,
  pid > 0 ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Ptrofs.unsigned ofs <= bs b ->
  Ptrofs.unsigned ofs + rel_var_rem_lb ae rels cstrs pid <= bs b.
Proof.
  intros mb bs ae rels cstrs le m pid b ofs Hpid Hge Hgr Hgc Hpt Hle.
  unfold rel_var_rem_lb.
  assert (Hs : Ptrofs.unsigned ofs + av_static_rem (ae_get ae pid) <= bs b).
  { destruct (Z.gtb (av_static_rem (ae_get ae pid)) 0) eqn:Hp.
    - apply Z.gtb_gt in Hp.
      assert (Hnt : ae_get ae pid <> AVTop) by (intro Ht; rewrite Ht in Hp; simpl in Hp; lia).
      destruct (Hge pid Hpid Hnt) as [v [Hpt' Hgv]].
      rewrite Hpt in Hpt'; injection Hpt' as <-.
      eapply av_static_rem_pos_sound; eassumption.
    - rewrite Z.gtb_ltb in Hp; apply Z.ltb_ge in Hp.
      assert (Hnonneg : 0 <= av_static_rem (ae_get ae pid)).
      { destruct (ae_get ae pid); simpl; try lia;
        repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
        try lia;
        repeat rewrite andb_true_iff in *;
        repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end; lia. }
      lia. }
  assert (Hr : Ptrofs.unsigned ofs + rel_var_rem_lb_aux ae rels pid <= bs b).
  { pose proof (rel_var_rem_lb_aux_sound mb bs ae rels le pid b ofs Hge Hgr Hpt Hle). lia. }
  assert (Hc : Ptrofs.unsigned ofs + (if existsb (Z.eqb pid) cstrs then 1 else 0) <= bs b).
  { destruct (existsb (Z.eqb pid) cstrs) eqn:Ec; [|lia].
    apply existsb_exists in Ec; destruct Ec as [p [Hin Heq]].
    apply Z.eqb_eq in Heq; subst p.
    destruct (Hgc pid Hin) as [_ [b' [ofs' [Hpt' Hcs]]]].
    rewrite Hpt in Hpt'; injection Hpt' as <- <-.
    destruct Hcs as [_ [Hlt _]]. lia. }
  lia.
Qed.

(* Direct and 2-hop transitive upper bound on val(lhs) - val(rhs) *)
Fixpoint direct_diff_ub (rels : list ptr_rel) (x : Z) (xir : int_repr)
  (y : Z) (yir : int_repr) : option Z :=
  match rels with
  | nil => None
  | PRDiffLe l lir r rir d :: tl =>
      let rest := direct_diff_ub tl x xir y yir in
      if Z.eqb l x && int_repr_eqb lir xir && Z.eqb r y && int_repr_eqb rir yir then
        match rest with
        | Some d0 => Some (Z.min d d0)
        | None => Some d
        end
      else rest
  | _ :: tl => direct_diff_ub tl x xir y yir
  end.

Lemma direct_diff_ub_sound : forall bs le rels x xir y yir d vx vy zx zy,
  gamma_ptr_rels bs le rels ->
  direct_diff_ub rels x xir y yir = Some d ->
  Maps.PTree.get (pos_of_z x) le = Some vx ->
  Maps.PTree.get (pos_of_z y) le = Some vy ->
  eval_int_repr xir vx zx ->
  eval_int_repr yir vy zy ->
  zx - zy <= d.
Proof.
  intros bs le rels x xir y yir d vx vy zx zy Hgr. revert d.
  induction rels as [|r tl IH]; intros d Hdu Hpx Hpy Hex Hey; [simpl in Hdu; discriminate|].
  assert (Hgr_tl : gamma_ptr_rels bs le tl) by (intros r' Hin; apply Hgr; right; exact Hin).
  simpl in Hdu.
  destruct r as [|l lir r_ rir bnd | | |]; try (eapply IH; eassumption).
  destruct (Z.eqb l x && int_repr_eqb lir xir && Z.eqb r_ y && int_repr_eqb rir yir) eqn:Em.
  - repeat rewrite andb_true_iff in Em; destruct Em as [[[El Elir] Er] Erir].
    apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir;
    apply Z.eqb_eq in Er; apply int_repr_eqb_eq in Erir; subst.
    destruct (Hgr (PRDiffLe x xir y yir bnd) (or_introl eq_refl))
      as [_ [_ [vl [vr [zl [zr [Hpl [Hpr [Hel [Her Hle]]]]]]]]]].
    rewrite Hpx in Hpl; injection Hpl as <-.
    rewrite Hpy in Hpr; injection Hpr as <-.
    assert (zx = zl) by (eapply eval_int_repr_det; eassumption).
    assert (zy = zr) by (eapply eval_int_repr_det; eassumption).
    subst.
    destruct (direct_diff_ub tl x xir y yir) as [d0|] eqn:Etl.
    + injection Hdu as <-.
      pose proof (IH Hgr_tl d0 eq_refl Hpx Hpy Hex Hey). lia.
    + injection Hdu as <-. exact Hle.
  - eapply IH; eassumption.
Qed.

Fixpoint trans_diff_ub_aux (all_rels scan : list ptr_rel) (x : Z) (xir : int_repr)
  (y : Z) (yir : int_repr) : option Z :=
  match scan with
  | nil => None
  | PRDiffLe l lir m mir d1 :: tl =>
      let rest := trans_diff_ub_aux all_rels tl x xir y yir in
      if Z.eqb l x && int_repr_eqb lir xir then
        match direct_diff_ub all_rels m mir y yir with
        | Some d2 =>
            let cand := d1 + d2 in
            match rest with
            | Some d0 => Some (Z.min cand d0)
            | None => Some cand
            end
        | None => rest
        end
      else rest
  | _ :: tl => trans_diff_ub_aux all_rels tl x xir y yir
  end.

Definition rel_diff_ub (rels : list ptr_rel) (x : Z) (xir : int_repr)
  (y : Z) (yir : int_repr) : option Z :=
  if Z.eqb x y && int_repr_eqb xir yir then Some 0
  else
    match direct_diff_ub rels x xir y yir, trans_diff_ub_aux rels rels x xir y yir with
    | Some d1, Some d2 => Some (Z.min d1 d2)
    | Some d1, None => Some d1
    | None, Some d2 => Some d2
    | None, None => None
    end.

Lemma trans_diff_ub_aux_sound : forall bs le all_rels scan x xir y yir d vx vy zx zy,
  gamma_ptr_rels bs le all_rels ->
  (forall r, In r scan -> In r all_rels) ->
  trans_diff_ub_aux all_rels scan x xir y yir = Some d ->
  Maps.PTree.get (pos_of_z x) le = Some vx ->
  Maps.PTree.get (pos_of_z y) le = Some vy ->
  eval_int_repr xir vx zx ->
  eval_int_repr yir vy zy ->
  zx - zy <= d.
Proof.
  intros bs le all_rels scan x xir y yir d vx vy zx zy Hgr. revert d.
  induction scan as [|r tl IH]; intros d Hsub Htu Hpx Hpy Hex Hey; [simpl in Htu; discriminate|].
  assert (Hsub_tl : forall r', In r' tl -> In r' all_rels) by (intros r' Hin; apply Hsub; right; exact Hin).
  simpl in Htu.
  destruct r as [|l lir m mir d1 | | |]; try (eapply IH; eassumption).
  destruct (Z.eqb l x && int_repr_eqb lir xir) eqn:Em; [|eapply IH; eassumption].
  apply andb_true_iff in Em; destruct Em as [El Elir].
  apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir; subst.
  destruct (direct_diff_ub all_rels m mir y yir) as [d2|] eqn:Ed2; [|eapply IH; eassumption].
  destruct (Hgr (PRDiffLe x xir m mir d1) (Hsub _ (or_introl eq_refl)))
    as [_ [_ [vl [vm [zl [zm [Hpl [Hpm [Hel [Hem Hle1]]]]]]]]]].
  rewrite Hpx in Hpl; injection Hpl as <-.
  assert (zx = zl) by (eapply eval_int_repr_det; eassumption); subst zl.
  pose proof (direct_diff_ub_sound bs le all_rels m mir y yir d2 vm vy zm zy Hgr Ed2 Hpm Hpy Hem Hey) as Hle2.
  destruct (trans_diff_ub_aux all_rels tl x xir y yir) as [d0|] eqn:Etl.
  - injection Htu as <-.
    pose proof (IH d0 Hsub_tl eq_refl Hpx Hpy Hex Hey). lia.
  - injection Htu as <-. lia.
Qed.

Lemma rel_diff_ub_sound : forall bs le rels x xir y yir d vx vy zx zy,
  gamma_ptr_rels bs le rels ->
  rel_diff_ub rels x xir y yir = Some d ->
  Maps.PTree.get (pos_of_z x) le = Some vx ->
  Maps.PTree.get (pos_of_z y) le = Some vy ->
  eval_int_repr xir vx zx ->
  eval_int_repr yir vy zy ->
  zx - zy <= d.
Proof.
  intros bs le rels x xir y yir d vx vy zx zy Hgr Hdu Hpx Hpy Hex Hey.
  unfold rel_diff_ub in Hdu.
  destruct (Z.eqb x y && int_repr_eqb xir yir) eqn:Eeq.
  - apply andb_true_iff in Eeq; destruct Eeq as [Ex Eir].
    apply Z.eqb_eq in Ex; apply int_repr_eqb_eq in Eir; subst.
    rewrite Hpx in Hpy; injection Hpy as <-.
    assert (zx = zy) by (eapply eval_int_repr_det; eassumption).
    injection Hdu as <-. lia.
  - destruct (direct_diff_ub rels x xir y yir) as [d1|] eqn:E1;
    destruct (trans_diff_ub_aux rels rels x xir y yir) as [d2|] eqn:E2;
    try discriminate; injection Hdu as <-.
    + pose proof (direct_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr E1 Hpx Hpy Hex Hey).
      pose proof (trans_diff_ub_aux_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Hgr (fun _ h => h) E2 Hpx Hpy Hex Hey).
      lia.
    + exact (direct_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr E1 Hpx Hpy Hex Hey).
    + exact (trans_diff_ub_aux_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Hgr (fun _ h => h) E2 Hpx Hpy Hex Hey).
Qed.

Definition var_is_nonzero (ae : abs_env) (vid : Z) (ir : int_repr) : bool :=
  match av_bounds_for_repr ir (ae_get ae vid) with
  | Some (lo, hi) => Z.ltb 0 lo || Z.ltb hi 0
  | None => false
  end.

Definition vars_equal_by_diff (rels : list ptr_rel) (v1 : Z) (ir1 : int_repr)
  (v2 : Z) (ir2 : int_repr) : bool :=
  match rel_diff_ub rels v1 ir1 v2 ir2, rel_diff_ub rels v2 ir2 v1 ir1 with
  | Some d1, Some d2 => Z.leb d1 0 && Z.leb d2 0
  | _, _ => false
  end.

Definition var_known_nonzero (ae : abs_env) (rels : list ptr_rel)
  (vid : Z) (ir : int_repr) : bool :=
  var_is_nonzero ae vid ir ||
  existsb (fun r =>
    match r with
    | PRDiffLe l lir r_ rir _ =>
        (Z.eqb l vid && int_repr_eqb lir ir &&
         vars_equal_by_diff rels vid ir r_ rir && var_is_nonzero ae r_ rir) ||
        (Z.eqb r_ vid && int_repr_eqb rir ir &&
         vars_equal_by_diff rels vid ir l lir && var_is_nonzero ae l lir)
    | _ => false
    end) rels.

Definition cstr_known_non_nul (ae : abs_env) (rels : list ptr_rel)
  (aliases : list cstr_byte_alias) (pid : Z) : bool :=
  existsb (fun a =>
    Z.eqb (cba_ptr a) pid &&
    (cba_nz a || var_known_nonzero ae rels (cba_tmp a) (cba_ir a) ||
     existsb (fun a2 =>
       vars_equal_by_diff rels (cba_tmp a) (cba_ir a) (cba_tmp a2) (cba_ir a2) &&
       existsb (fun a3 =>
         Z.eqb (cba_ptr a3) (cba_ptr a2) &&
         (cba_nz a3 || var_known_nonzero ae rels (cba_tmp a3) (cba_ir a3))) aliases) aliases)) aliases.

Lemma var_is_nonzero_sound : forall mb bs ae le vid ir v z,
  vid > 0 -> gamma_env mb bs ae le -> var_is_nonzero ae vid ir = true ->
  Maps.PTree.get (pos_of_z vid) le = Some v -> eval_int_repr ir v z -> z <> 0.
Proof.
  intros mb bs ae le vid ir v z Hpos Hge Hnz Hpt Hev; unfold var_is_nonzero in Hnz.
  destruct (av_bounds_for_repr ir (ae_get ae vid)) as [[lo hi]|] eqn:Ebr; [|discriminate].
  assert (Hnt : ae_get ae vid <> AVTop) by (intro Ht; rewrite Ht in Ebr; destruct ir; discriminate).
  destruct (Hge vid Hpos Hnt) as [v' [Hpt' Hgv]]; rewrite Hpt in Hpt'; injection Hpt' as <-.
  destruct (av_bounds_for_repr_sound mb bs ir (ae_get ae vid) v lo hi Ebr Hgv) as [z' [Hev' Hrng]].
  assert (z = z') by (eapply eval_int_repr_det; eassumption); subst z'.
  apply orb_true_iff in Hnz; destruct Hnz as [Hlt | Hlt]; apply Z.ltb_lt in Hlt; lia.
Qed.

Lemma var_known_nonzero_sound : forall mb bs ae rels le vid ir v z,
  vid > 0 -> gamma_env mb bs ae le -> gamma_ptr_rels bs le rels ->
  var_known_nonzero ae rels vid ir = true ->
  Maps.PTree.get (pos_of_z vid) le = Some v -> eval_int_repr ir v z -> z <> 0.
Proof.
  intros mb bs ae rels le vid ir v z Hpos Hge Hgr Hnz Hpt Hev.
  unfold var_known_nonzero in Hnz; apply orb_true_iff in Hnz; destruct Hnz as [H1 | H2].
  - exact (var_is_nonzero_sound _ _ _ _ _ _ _ _ Hpos Hge H1 Hpt Hev).
  - apply existsb_exists in H2; destruct H2 as [r [Hinr Hc]].
    destruct r as [|l lir r_ rir bnd | | |]; try discriminate.
    destruct (Hgr (PRDiffLe l lir r_ rir bnd) Hinr) as [Hlpos [Hrpos [vl [vr [zl [zr [Hpl [Hpr [Hel [Her _]]]]]]]]]].
    apply orb_true_iff in Hc; destruct Hc as [Hc | Hc];
      repeat rewrite andb_true_iff in Hc; destruct Hc as [[[E1 E2] Heqv] Hnz2];
      apply Z.eqb_eq in E1; apply int_repr_eqb_eq in E2; subst;
      unfold vars_equal_by_diff in Heqv;
      destruct (rel_diff_ub rels vid ir _ _) as [d1|] eqn:Ed1; try discriminate;
      destruct (rel_diff_ub rels _ _ vid ir) as [d2|] eqn:Ed2; try discriminate;
      apply andb_true_iff in Heqv; destruct Heqv as [Hd1 Hd2]; apply Z.leb_le in Hd1; apply Z.leb_le in Hd2;
      [ pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed1 Hpt Hpr Hev Her);
        pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed2 Hpr Hpt Her Hev);
        pose proof (var_is_nonzero_sound _ _ _ _ _ _ _ _ Hrpos Hge Hnz2 Hpr Her); lia
      | pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed1 Hpt Hpl Hev Hel);
        pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed2 Hpl Hpt Hel Hev);
        pose proof (var_is_nonzero_sound _ _ _ _ _ _ _ _ Hlpos Hge Hnz2 Hpl Hel); lia ].
Qed.

Lemma cstr_known_non_nul_sound : forall mb bs ae rels aliases le m pid b ofs,
  gamma_env mb bs ae le -> gamma_ptr_rels bs le rels -> gamma_cstr_aliases le m aliases ->
  cstr_known_non_nul ae rels aliases pid = true ->
  Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Mem.load Mint8unsigned m b (Ptrofs.unsigned ofs) <> Some (Vint Int.zero).
Proof.
  intros mb bs ae rels aliases le m pid b ofs Hge Hgr Hga Hnn Hpt.
  unfold cstr_known_non_nul in Hnn; apply existsb_exists in Hnn; destruct Hnn as [a [Hin Hcond]].
  apply andb_true_iff in Hcond; destruct Hcond as [Ep Hnz]; apply Z.eqb_eq in Ep.
  destruct (Hga a Hin) as [Htmp [Hptr [vt [zt [b' [ofs' [vb [Hpt_t [Hevt [Hpt_p [Hld [Himp Hnzf]]]]]]]]]]]].
  rewrite Ep, Hpt in Hpt_p; injection Hpt_p as <- <-.
  assert (Hzt : zt <> 0).
  { apply orb_true_iff in Hnz; destruct Hnz as [H1 | H2].
    - apply orb_true_iff in H1; destruct H1 as [H1a | H1b];
        [exact (Hnzf H1a) | exact (var_known_nonzero_sound _ _ _ _ _ _ _ _ _ Htmp Hge Hgr H1b Hpt_t Hevt)].
    - apply existsb_exists in H2; destruct H2 as [a2 [Hin2 Hc2]]; apply andb_true_iff in Hc2; destruct Hc2 as [Heqv H3].
      apply existsb_exists in H3; destruct H3 as [a3 [Hin3 Hc3]]; apply andb_true_iff in Hc3; destruct Hc3 as [Ep3 Hnz3]; apply Z.eqb_eq in Ep3.
      destruct (Hga a2 Hin2) as [_ [_ [vt2 [zt2 [b2 [ofs2 [vb2 [Hpt_t2 [Hevt2 [Hpt_p2 [Hld2 [Himp2 _]]]]]]]]]]]].
      destruct (Hga a3 Hin3) as [Htmp3 [_ [vt3 [zt3 [b3 [ofs3 [vb3 [Hpt_t3 [Hevt3 [Hpt_p3 [Hld3 [Himp3 Hnzf3]]]]]]]]]]]].
      rewrite Ep3, Hpt_p2 in Hpt_p3; injection Hpt_p3 as <- <-; rewrite Hld2 in Hld3; injection Hld3 as <-.
      assert (Hzt3 : zt3 <> 0) by (apply orb_true_iff in Hnz3; destruct Hnz3 as [Ha | Hb]; [exact (Hnzf3 Ha) | exact (var_known_nonzero_sound _ _ _ _ _ _ _ _ _ Htmp3 Hge Hgr Hb Hpt_t3 Hevt3)]).
      assert (Hzt2 : zt2 <> 0) by (apply (proj2 Himp2); apply (proj1 Himp3); exact Hzt3).
      unfold vars_equal_by_diff in Heqv;
      destruct (rel_diff_ub rels (cba_tmp a) (cba_ir a) (cba_tmp a2) (cba_ir a2)) as [d1|] eqn:Ed1; try discriminate;
      destruct (rel_diff_ub rels (cba_tmp a2) (cba_ir a2) (cba_tmp a) (cba_ir a)) as [d2|] eqn:Ed2; try discriminate;
      apply andb_true_iff in Heqv; destruct Heqv as [Hd1 Hd2]; apply Z.leb_le in Hd1; apply Z.leb_le in Hd2.
      pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed1 Hpt_t Hpt_t2 Hevt Hevt2).
      pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hgr Ed2 Hpt_t2 Hpt_t Hevt2 Hevt); lia. }
  apply (proj1 Himp) in Hzt; rewrite Hld; intro Heq; injection Heq as Heq; contradiction.
Qed.

(* ========================================================================= *)
(* 4. Relational pointer-offset & dereference soundness                      *)
(* ========================================================================= *)

Fixpoint strip_ptr_casts_var (e : clight_expr) : option Z :=
  match e with
  | KETemp pid (BTpointer _ false) => if Z.gtb pid 0 then Some pid else None
  | KECast inner (BTpointer _ false) =>
      match clight_typeof inner with
      | BTpointer _ false => strip_ptr_casts_var inner
      | _ => None
      end
  | _ => None
  end.

Lemma strip_ptr_casts_var_eval : forall ge e le m ptr v pid,
  strip_ptr_casts_var ptr = Some pid ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  pid > 0 /\ Maps.PTree.get (pos_of_z pid) le = Some v.
Proof.
  intros ge e le m ptr. induction ptr; intros val0 pid Hs Hev; simpl in Hs; try discriminate.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [|discriminate].
    apply Z.gtb_gt in Hp; injection Hs as <-.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    split; assumption.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (clight_typeof ptr) as [| | | |et1 vol1| | | |] eqn:Eti; try discriminate.
    destruct vol1; try discriminate.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr) ?v1,
      Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        rewrite to_clight_expr_typeof, Eti in Hsc;
        cbn [to_ctype] in Hsc; unfold Cop.sem_cast, Cop.classify_cast in Hsc; simpl in Hsc;
        destruct v1; try discriminate; injection Hsc as <-;
        eapply IHptr; eassumption
    end.
Qed.

Definition unwrap_int_temp (e : clight_expr) : option (Z * int_repr) :=
  match e with
  | KETemp vid ty =>
      if Z.gtb vid 0 then
        match btype_int_repr ty with
        | Some ir => Some (vid, ir)
        | None => None
        end
      else None
  | KECast (KETemp vid src_ty) dst_ty =>
      if Z.gtb vid 0 then
        match src_ty, dst_ty with
        | BTint BI32 BSigned false, BTlong BSigned false =>
            Some (vid, IRI32)
        | BTint BI32 BUnsigned false, (BTlong BSigned false | BTlong BUnsigned false) =>
            Some (vid, IRU32)
        | _, _ => None
        end
      else None
  | _ => None
  end.

Definition expr_int_bounds (ae : abs_env) (e : clight_expr) : option (int_repr * Z * Z) :=
  if abs_expr_ub_free ae e then
    match clight_typeof e, abs_eval_expr ae e with
    | BTint _ BSigned false, AVInt lo hi => if Z.leb lo hi then Some (IRI32, lo, hi) else None
    | BTint BI32 BUnsigned false, AVUInt lo hi => if Z.leb lo hi then Some (IRU32, lo, hi) else None
    | BTint (BI8 | BI16 | BIBool) BUnsigned false, AVUInt lo hi =>
        if Z.leb lo hi && Z.leb hi i32_max then Some (IRU32, lo, hi) else None
    | BTlong BSigned false, AVI64 lo hi => if Z.leb lo hi then Some (IRI64, lo, hi) else None
    | BTlong BUnsigned false, AVU64 lo hi => if Z.leb lo hi then Some (IRU64, lo, hi) else None
    | _, _ => None
    end
  else None.

Lemma expr_int_bounds_sound : forall ge e le m mb bs ae expr v ir lo hi,
  (forall b, bs b <= u64_max) ->
  gamma_env mb bs ae le ->
  expr_int_bounds ae expr = Some (ir, lo, hi) ->
  Clight.eval_expr ge e le m (to_clight_expr expr) v ->
  exists z,
    eval_int_repr ir v z /\ lo <= z <= hi /\
    btype_int_repr (clight_typeof expr) = Some ir /\
    (match clight_typeof expr with
     | BTint (BI8 | BI16 | BIBool) BUnsigned false => z <= i32_max
     | _ => True
     end).
Proof.
  intros ge e le m mb bs ae expr v ir lo hi Hbsmax Hge Hbr Hev.
  unfold expr_int_bounds in Hbr.
  destruct (abs_expr_ub_free ae expr) eqn:Hub; [|discriminate].
  pose proof (abs_eval_expr_sound ge e le m mb bs ae expr v Hbsmax Hge Hub Hev) as Hgv.
  destruct (clight_typeof expr) as [|sz sg vol|sg vol| | | | | |] eqn:Ety; try discriminate;
    [ destruct sz, sg, vol; try discriminate;
      destruct (abs_eval_expr ae expr); try discriminate;
      repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:? ; try discriminate end;
      injection Hbr as <- <- <-;
      destruct Hgv as [n [-> Hrng]];
      repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end;
      repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
      (eexists; split; [reflexivity | split; [exact Hrng | split; [reflexivity | try exact I; lia]]])
    | destruct sg, vol; try discriminate;
      destruct (abs_eval_expr ae expr); try discriminate;
      destruct (Z.leb lo0 hi0) eqn:Hle; try discriminate;
      injection Hbr as <- <- <-;
      destruct Hgv as [n [-> Hrng]];
      (eexists; split; [reflexivity | split; [exact Hrng | split; [reflexivity | exact I]]]) ].
Qed.

Lemma unwrap_int_temp_eval : forall ge e le m mb bs ae idx v vid vir ir lo hi,
  (forall b, bs b <= u64_max) ->
  gamma_env mb bs ae le ->
  unwrap_int_temp idx = Some (vid, vir) ->
  expr_int_bounds ae idx = Some (ir, lo, hi) ->
  0 <= lo ->
  Clight.eval_expr ge e le m (to_clight_expr idx) v ->
  exists vv z,
    Maps.PTree.get (pos_of_z vid) le = Some vv /\
    eval_int_repr vir vv z /\
    eval_int_repr ir v z /\
    lo <= z <= hi.
Proof.
  intros ge e le m mb bs ae idx v vid vir ir lo hi Hbsmax Hge Hunw Hbr Hlo Hev.
  pose proof (expr_int_bounds_sound ge e le m mb bs ae idx v ir lo hi Hbsmax Hge Hbr Hev)
    as [z [Hevir [Hrng [Hbt_eq _]]]].
  destruct idx; simpl in Hunw; try discriminate.
  - destruct (Z.gtb tid 0) eqn:Hp; [|discriminate].
    destruct (btype_int_repr ty) as [ir0|] eqn:Ebt; [|discriminate].
    injection Hunw as <- <-.
    cbn [clight_typeof] in Hbt_eq; rewrite Ebt in Hbt_eq; injection Hbt_eq as <-.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    exists v, z; split; [assumption | split; [exact Hevir | split; [exact Hevir | exact Hrng]]].
  - destruct idx; simpl in Hunw; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [|discriminate].
    destruct ty0 as [|sz0 sg0 vol0| | | | | | |]; try discriminate;
      destruct sz0, sg0, vol0; try discriminate;
      destruct ty as [| |sg1 vol1| | | | | |]; try discriminate;
      destruct sg1, vol1; try discriminate;
      injection Hunw as <- <-;
      inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
      lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
        Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
          inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          cbn [to_clight_expr to_ctype to_intsize to_signedness to_attr Clight.typeof] in Hsc;
          unfold Cop.sem_cast, Cop.classify_cast in Hsc; simpl in Hsc;
          destruct v1 as [|n1| | | |]; try discriminate; injection Hsc as <-;
          exists (Vint n1), z; split; [assumption | split; [| split; [exact Hevir | exact Hrng]]];
          cbn [clight_typeof btype_int_repr] in Hbt_eq; injection Hbt_eq as <-;
          unfold eval_int_repr in Hevir |- *;
          pose proof (Int.signed_range n1); pose proof (Int.unsigned_range n1);
          rewrite ?Int64.signed_repr in Hevir by (unfold Int64.min_signed, Int64.max_signed, Int64.half_modulus, Int64.modulus, Int.min_signed, Int.max_signed, Int.max_unsigned, Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia);
          rewrite ?Int64.unsigned_repr in Hevir by (unfold Int64.max_unsigned, Int64.modulus, Int.min_signed, Int.max_signed, Int.max_unsigned, Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia);
          lia
      end.
Qed.

Fixpoint rel_ptr_add_var_rem_lb_all (all_rels scan : list ptr_rel) (pid : Z)
  (vid : Z) (vir : int_repr) : Z :=
  match scan with
  | nil => 0
  | PRRemGe p coeff lim_id lim_ir bias :: tl =>
      let rest := rel_ptr_add_var_rem_lb_all all_rels tl pid vid vir in
      if Z.eqb p pid && Z.eqb coeff 1 then
        match rel_diff_ub all_rels vid vir lim_id lim_ir with
        | Some d => Z.max rest (bias - d)
        | None => rest
        end
      else rest
  | _ :: tl => rel_ptr_add_var_rem_lb_all all_rels tl pid vid vir
  end.

Lemma rel_ptr_add_var_rem_lb_all_sound : forall bs le all_rels scan pid vid vir b ofs vv zv,
  gamma_ptr_rels bs le all_rels ->
  (forall r, In r scan -> In r all_rels) ->
  Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Maps.PTree.get (pos_of_z vid) le = Some vv ->
  eval_int_repr vir vv zv ->
  0 <= zv ->
  rel_ptr_add_var_rem_lb_all all_rels scan pid vid vir > 0 ->
  Ptrofs.unsigned ofs + zv + rel_ptr_add_var_rem_lb_all all_rels scan pid vid vir <= bs b.
Proof.
  intros bs le all_rels scan pid vid vir b ofs vv zv Hgr.
  induction scan as [|r tl IH]; intros Hsub Hptp Hptv Hev Hz0 Hpos; [simpl in Hpos; lia|].
  assert (Hsub_tl : forall r', In r' tl -> In r' all_rels) by (intros r' Hin; apply Hsub; right; exact Hin).
  simpl in *.
  destruct r as [p coeff lim_id lim_ir bias | | | |]; try (eapply IH; eassumption).
  destruct (Z.eqb p pid && Z.eqb coeff 1) eqn:Em; [|eapply IH; eassumption].
  apply andb_true_iff in Em; destruct Em as [Ep Ec];
  apply Z.eqb_eq in Ep; apply Z.eqb_eq in Ec; subst p coeff.
  destruct (rel_diff_ub all_rels vid vir lim_id lim_ir) as [d|] eqn:Edu; [|eapply IH; eassumption].
  assert (Hcur : Ptrofs.unsigned ofs + zv + (bias - d) <= bs b).
  { destruct (Hgr (PRRemGe pid 1 lim_id lim_ir bias) (Hsub _ (or_introl eq_refl)))
      as [_ [_ [vp [vlim [zlim [Hptp' [Hptl [Helim Hdisj]]]]]]]].
    rewrite Hptp in Hptp'; injection Hptp' as <-.
    destruct Hdisj as [Habs | [b' [ofs' [Heq [_ Hrem]]]]]; [discriminate|].
    injection Heq as <- <-.
    pose proof (rel_diff_ub_sound bs le all_rels vid vir lim_id lim_ir d vv vlim zv zlim Hgr Edu Hptv Hptl Hev Helim).
    lia. }
  destruct (Z.leb (rel_ptr_add_var_rem_lb_all all_rels tl pid vid vir) (bias - d)) eqn:Ecmp.
  - apply Z.leb_le in Ecmp. rewrite Z.max_r by lia. exact Hcur.
  - apply Z.leb_gt in Ecmp. rewrite Z.max_l in * by lia.
    eapply IH; eassumption.
Qed.

Lemma cop_sem_add_ptr_int_exact : forall ge et it b ofs vidx ir z esz m,
  btype_elem_size et = esz ->
  0 < esz ->
  eval_int_repr ir vidx z ->
  btype_int_repr it = Some ir ->
  (match it with
   | BTint (BI8 | BI16 | BIBool) BUnsigned false => z <= i32_max
   | _ => True
   end) ->
  0 <= z ->
  Ptrofs.unsigned ofs + z * esz <= u64_max ->
  exists ofs',
    Cop.sem_binary_operation ge Cop.Oadd
      (Vptr b ofs) (to_ctype (BTpointer et false))
      vidx (to_ctype it) m = Some (Vptr b ofs') /\
    Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + z * esz.
Proof.
  intros ge et it b ofs vidx ir z esz m Heszeq Heszp Hevir Hbt Hsm Hz0 Hmax.
  pose proof (Ptrofs.unsigned_range ofs).
  assert (Hsz_c : Ctypes.sizeof ge (to_ctype et) = esz).
  { rewrite <- Heszeq. apply ctype_sizeof_elem_eq; lia. }
  destruct it as [|sz sg vol|sg vol| | | | | |]; simpl in Hbt; try discriminate.
  - destruct sz, sg, vol; try discriminate; injection Hbt as <-;
      destruct vidx as [|n| | | |]; simpl in Hevir; try contradiction; subst z;
      cbn [to_ctype to_intsize to_signedness to_attr];
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.classify_add
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes
           Cop.sem_add_ptr_int Cop.ptrofs_of_int];
      change Archi.ptr64 with true; cbv beta iota zeta;
      rewrite Hsz_c; (eexists; split; [reflexivity|]);
      first [ apply ptrofs_add_signed_exact; unfold u64_max in *; nia
            | apply ptrofs_add_unsigned_exact; unfold u64_max in *; nia
            | (assert (Hs : Int.signed n = Int.unsigned n)
                by (unfold Int.signed; destruct (zlt (Int.unsigned n) Int.half_modulus);
                    [reflexivity | change Int.half_modulus with 2147483648 in *; unfold i32_max in *; lia]);
               rewrite <- Hs; apply ptrofs_add_signed_exact; rewrite Hs; unfold u64_max in *; nia) ].
  - destruct sg, vol; try discriminate; injection Hbt as <-;
      destruct vidx as [| |n| | |]; simpl in Hevir; try contradiction; subst z;
      cbn [to_ctype to_signedness to_attr];
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.classify_add
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes
           Cop.sem_add_ptr_long];
      change Archi.ptr64 with true; cbv beta iota zeta;
      rewrite Hsz_c; (eexists; split; [reflexivity|]);
      first [ apply ptrofs_add_i64_exact; unfold u64_max in *; nia
            | apply ptrofs_add_u64_exact; unfold u64_max in *; nia ].
Qed.

Fixpoint rel_ptr_expr_info (ae : abs_env) (rels : list ptr_rel) (cstrs : list Z)
  (ptr : clight_expr) : option (Z * Z) :=
  match ptr with
  | KETemp pid (BTpointer _ false) =>
      if Z.gtb pid 0 &&
         (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs) then
        let rem := rel_var_rem_lb ae rels cstrs pid in
        let al := av_ptr_align (ae_get ae pid) in
        Some (rem, al)
      else None
  | KECast inner (BTpointer _ false) =>
      match clight_typeof inner with
      | BTpointer _ false => rel_ptr_expr_info ae rels cstrs inner
      | _ => None
      end
  | KEBinop BAdd p idx (BTpointer et false) =>
      let esz := btype_elem_size et in
      if btype_eqb (clight_typeof p) (BTpointer et false) && Z.ltb 0 esz then
        match expr_int_bounds ae idx with
        | Some (_, lo, hi) =>
            if Z.leb 0 lo then
              let rem_diff :=
                if Z.eqb esz 1 then
                  match strip_ptr_casts_var p, unwrap_int_temp idx with
                  | Some pid, Some (vid, vir) =>
                      if av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs then
                        rel_ptr_add_var_rem_lb_all rels rels pid vid vir
                      else 0
                  | _, _ => 0
                  end
                else 0 in
              match rel_ptr_expr_info ae rels cstrs p with
              | Some (rem_p, al_p) =>
                  if Z.leb (hi * esz) rem_p then
                    let al' := Z.gcd al_p esz in
                    Some (Z.max (rem_p - hi * esz) rem_diff, if Z.ltb 0 al' then al' else 1)
                  else if Z.ltb 0 rem_diff then Some (rem_diff, 1)
                  else None
              | None =>
                  if Z.ltb 0 rem_diff then Some (rem_diff, 1) else None
              end
            else None
        | None => None
        end
      else None
  | _ => None
  end.

Lemma rel_ptr_expr_info_sound : forall ge e le m mb bs ae rels cstrs ptr v rem al,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  rel_ptr_expr_info ae rels cstrs ptr = Some (rem, al) ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs,
    v = Vptr b ofs /\
    0 <= Ptrofs.unsigned ofs /\
    Ptrofs.unsigned ofs + rem <= bs b /\
    0 < al /\ (al | Ptrofs.unsigned ofs).
Proof.
  intros ge e le m mb bs ae rels cstrs ptr.
  induction ptr; intros val0 rem al Hmok Hge Hgr Hgc Hinfo Hev;
    destruct Hmok as [Hbsmax Hperm];
    simpl in Hinfo; try discriminate.
  - (* KETemp *)
    destruct ty as [| | | |et0 vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0 && (av_is_nonnull_ptr (ae_get ae tid) || existsb (Z.eqb tid) cstrs)) eqn:Hgd;
      [|discriminate].
    apply andb_true_iff in Hgd; destruct Hgd as [Hid Hsrc].
    apply Z.gtb_gt in Hid.
    injection Hinfo as <- <-.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with Hpt : Maps.PTree.get (pos_of_z tid) le = Some val0 |- _ =>
      assert (Hbase : exists b ofs,
        val0 = Vptr b ofs /\ 0 <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs <= bs b /\
        0 < av_ptr_align (ae_get ae tid) /\ (av_ptr_align (ae_get ae tid) | Ptrofs.unsigned ofs));
      [ apply orb_true_iff in Hsrc; destruct Hsrc as [Hnn | Hcs];
        [ assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Hnn; discriminate);
          destruct (Hge tid Hid Hnt) as [v' [Hpt' Hgv]];
          rewrite Hpt in Hpt'; injection Hpt' as <-;
          eapply av_is_nonnull_ptr_sound; eassumption
        | apply existsb_exists in Hcs; destruct Hcs as [p [Hin Heq]];
          apply Z.eqb_eq in Heq; subst p;
          destruct (Hgc tid Hin) as [_ [b [ofs [Hpt' [H0 [Hlt _]]]]]];
          rewrite Hpt in Hpt'; injection Hpt' as ->;
          assert (Hal_ok : 0 < av_ptr_align (ae_get ae tid) /\ (av_ptr_align (ae_get ae tid) | Ptrofs.unsigned ofs));
          [ destruct (ae_get ae tid) eqn:Eae; simpl; try (split; [lia | apply Z.divide_1_l]);
            destruct (Z.ltb 0 align) eqn:Ea; [|split; [lia | apply Z.divide_1_l]];
            assert (Hnt : ae_get ae tid <> AVTop) by (rewrite Eae; discriminate);
            destruct (Hge tid Hid Hnt) as [v'' [Hpt'' Hgv'']];
            rewrite Hpt in Hpt''; injection Hpt'' as <-; rewrite Eae in Hgv'';
            destruct Hgv'' as [b2 [ofs2 [Heq2 [_ [_ [_ [Hal2 Hdiv2]]]]]]];
            injection Heq2 as <- <-; split; assumption
          | destruct Hal_ok as [Hal_ok1 Hal_ok2]; exists b, ofs; repeat split; try lia; assumption ] ]
      | destruct Hbase as [b [ofs [Hv [H0 [Hle [Hal Hdiv]]]]]]; subst val0;
        pose proof (rel_var_rem_lb_sound mb bs ae rels cstrs le m tid b ofs Hid Hge Hgr Hgc Hpt Hle);
        exists b, ofs; repeat split; assumption ]
    end.
  - (* KEBinop BAdd *)
    destruct op; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof ptr1) (BTpointer et false) && Z.ltb 0 (btype_elem_size et)) eqn:Hty;
      [|discriminate].
    apply andb_true_iff in Hty; destruct Hty as [Htp Heszp].
    apply btype_eqb_eq in Htp; apply Z.ltb_lt in Heszp.
    destruct (expr_int_bounds ae ptr2) as [[[ir lo] hi]|] eqn:Eidx; [|discriminate].
    destruct (Z.leb 0 lo) eqn:Hlo; [|discriminate].
    apply Z.leb_le in Hlo.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr1) ?v1,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr2) ?v2,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        rewrite !to_clight_expr_typeof, Htp in Hsem;
        pose proof (expr_int_bounds_sound ge e le m mb bs ae ptr2 v2 ir lo hi Hbsmax Hge Eidx Hev2)
          as [z [Hevz [Hrng [Hbt2 Hsm2]]]];
        set (rem_diff :=
          if Z.eqb (btype_elem_size et) 1 then
            match strip_ptr_casts_var ptr1, unwrap_int_temp ptr2 with
            | Some pid, Some (vid, vir) =>
                if av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs then
                  rel_ptr_add_var_rem_lb_all rels rels pid vid vir
                else 0
            | _, _ => 0
            end
          else 0) in Hinfo;
        assert (Hdiff_sound : rem_diff > 0 ->
          exists b0 ofs0,
            v1 = Vptr b0 ofs0 /\ btype_elem_size et = 1 /\
            Ptrofs.unsigned ofs0 + z + rem_diff <= bs b0);
        [ intro Hdp; subst rem_diff;
          destruct (Z.eqb (btype_elem_size et) 1) eqn:Ee1; [|lia];
          apply Z.eqb_eq in Ee1;
          destruct (strip_ptr_casts_var ptr1) as [pid|] eqn:Esp; [|lia];
          destruct (unwrap_int_temp ptr2) as [[vid vir]|] eqn:Eunw; [|lia];
          destruct (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs) eqn:Hsrc; [|lia];
          destruct (strip_ptr_casts_var_eval ge e le m ptr1 v1 pid Esp Hev1) as [Hpid Hptp];
          destruct (unwrap_int_temp_eval ge e le m mb bs ae ptr2 v2 vid vir ir lo hi
                      Hbsmax Hge Eunw Eidx Hlo Hev2) as [vv [z' [Hptv [Hevir' [Hevir2 _]]]]];
          assert (z = z') by (eapply eval_int_repr_det; eassumption); subst z';
          assert (Hv1ptr : exists b0 ofs0, v1 = Vptr b0 ofs0);
          [ apply orb_true_iff in Hsrc; destruct Hsrc as [Hnn | Hcs];
            [ assert (Hnt : ae_get ae pid <> AVTop) by (intro Ht; rewrite Ht in Hnn; discriminate);
              destruct (Hge pid Hpid Hnt) as [v' [Hpt' Hgv]];
              rewrite Hptp in Hpt'; injection Hpt' as <-;
              destruct (av_is_nonnull_ptr_sound mb bs _ _ Hnn Hgv) as [b0 [ofs0 [Hv1 _]]];
              exists b0, ofs0; exact Hv1
            | apply existsb_exists in Hcs; destruct Hcs as [p0 [Hin0 Heq0]];
              apply Z.eqb_eq in Heq0; subst p0;
              destruct (Hgc pid Hin0) as [_ [b0 [ofs0 [Hpt' _]]]];
              rewrite Hptp in Hpt'; injection Hpt' as ->;
              exists b0, ofs0; reflexivity ]
          | destruct Hv1ptr as [b0 [ofs0 ->]];
            exists b0, ofs0; repeat split; try exact Ee1;
            eapply rel_ptr_add_var_rem_lb_all_sound; try eassumption; try lia; auto ]
        | ];
        destruct (rel_ptr_expr_info ae rels cstrs ptr1) as [[rem_p al_p]|] eqn:Erp;
        [ destruct (Z.leb (hi * btype_elem_size et) rem_p) eqn:Ehi;
          [ (* Case 1: recursive bound succeeds *)
            injection Hinfo as <- <-;
            destruct (IHptr1 v1 rem_p al_p (conj Hbsmax Hperm) Hge Hgr Hgc ltac:(try exact Erp; reflexivity) Hev1)
              as [b0 [ofs0 [Hv1 [H0 [Hremp [Halp Hdivp]]]]]]; subst v1;
            apply Z.leb_le in Ehi;
            assert (Hmax0 : Ptrofs.unsigned ofs0 + z * btype_elem_size et <= u64_max)
              by (pose proof (Hbsmax b0); nia);
            destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof ptr2) b0 ofs0 v2 ir z (btype_elem_size et) m
                        eq_refl Heszp Hevz Hbt2 Hsm2 ltac:(lia) Hmax0) as [ofs' [Hsem' Hofs']];
            rewrite Hsem' in Hsem; injection Hsem as <-;
            exists b0, ofs'; repeat split; try (rewrite Hofs'; nia);
            [ rewrite Hofs';
              assert (Hrem_rec : Ptrofs.unsigned ofs0 + z * btype_elem_size et + (rem_p - hi * btype_elem_size et) <= bs b0) by nia;
              destruct (Z.gtb rem_diff 0) eqn:Edp;
              [ apply Z.gtb_gt in Edp;
                destruct (Hdiff_sound Edp) as [b1 [ofs1 [Heq1 [Ee1 Hrd]]]];
                injection Heq1 as <- <-; rewrite Ee1 in *;
                destruct (Z.leb (rem_p - hi * 1) rem_diff) eqn:Em;
                [ rewrite Z.max_r by (apply Z.leb_le in Em; lia); lia
                | rewrite Z.max_l by (apply Z.leb_gt in Em; lia); exact Hrem_rec ]
              | rewrite Z.gtb_ltb in Edp; apply Z.ltb_ge in Edp;
                rewrite Z.max_l by lia; exact Hrem_rec ]
            | destruct (Z.ltb 0 (Z.gcd al_p (btype_elem_size et))) eqn:Eg; [apply Z.ltb_lt in Eg; lia | lia]
            | destruct (Z.ltb 0 (Z.gcd al_p (btype_elem_size et))) eqn:Eg; [|apply Z.divide_1_l];
              rewrite Hofs';
              apply Z.divide_add_r;
              [ eapply Z.divide_trans; [apply Z.gcd_divide_l | exact Hdivp]
              | apply Z.divide_mul_r; apply Z.gcd_divide_r ] ]
          | (* Case 2: only rem_diff succeeds *)
            destruct (Z.ltb 0 rem_diff) eqn:Edp; [|discriminate];
            apply Z.ltb_lt in Edp; injection Hinfo as <- <-;
            destruct (Hdiff_sound ltac:(lia)) as [b0 [ofs0 [Hv1 [Ee1 Hrd]]]]; subst v1;
            pose proof (Ptrofs.unsigned_range ofs0);
            assert (Hmax0 : Ptrofs.unsigned ofs0 + z * btype_elem_size et <= u64_max)
              by (pose proof (Hbsmax b0); rewrite Ee1; lia);
            destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof ptr2) b0 ofs0 v2 ir z (btype_elem_size et) m
                        eq_refl Heszp Hevz Hbt2 Hsm2 ltac:(lia) Hmax0) as [ofs' [Hsem' Hofs']];
            rewrite Hsem' in Hsem; injection Hsem as <-;
            exists b0, ofs'; repeat split; try apply Z.divide_1_l; rewrite ?Hofs', Ee1 in *; lia ]
        | (* Case 3: Erp = None, rem_diff > 0 *)
          destruct (Z.ltb 0 rem_diff) eqn:Edp; [|discriminate];
          apply Z.ltb_lt in Edp; injection Hinfo as <- <-;
          destruct (Hdiff_sound ltac:(lia)) as [b0 [ofs0 [Hv1 [Ee1 Hrd]]]]; subst v1;
          pose proof (Ptrofs.unsigned_range ofs0);
          assert (Hmax0 : Ptrofs.unsigned ofs0 + z * btype_elem_size et <= u64_max)
            by (pose proof (Hbsmax b0); rewrite Ee1; lia);
          destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof ptr2) b0 ofs0 v2 ir z (btype_elem_size et) m
                      eq_refl Heszp Hevz Hbt2 Hsm2 ltac:(lia) Hmax0) as [ofs' [Hsem' Hofs']];
          rewrite Hsem' in Hsem; injection Hsem as <-;
          exists b0, ofs'; repeat split; try apply Z.divide_1_l; rewrite ?Hofs', Ee1 in *; lia ]
    end.
  - (* KECast *)
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (clight_typeof ptr) as [| | | |et1 vol1| | | |] eqn:Eti; try discriminate.
    destruct vol1; try discriminate.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr) ?v1,
      Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        rewrite to_clight_expr_typeof, Eti in Hsc;
        cbn [to_ctype] in Hsc; unfold Cop.sem_cast, Cop.classify_cast in Hsc; simpl in Hsc;
        destruct v1; try discriminate; injection Hsc as <-;
        eapply IHptr; try eassumption; split; assumption
    end.
Qed.

(* Relational pointer dereference safety check (subsumes abs_ptr_expr_aligned_ok) *)
Definition rel_ptr_expr_aligned_ok (ae : abs_env) (rels : list ptr_rel)
  (cstrs : list Z) (ptr : clight_expr) (elem_size elem_align : Z) : bool :=
  (abs_expr_ub_free ae ptr && abs_ptr_expr_aligned_ok ae ptr elem_size elem_align) ||
  match rel_ptr_expr_info ae rels cstrs ptr with
  | Some (rem, al) =>
      Z.ltb 0 elem_size && Z.ltb 0 elem_align &&
      Z.leb elem_size rem && Z.eqb (Z.modulo al elem_align) 0
  | None => false
  end.

Theorem rel_ptr_expr_aligned_valid_access : forall ge e le m mb bs ae rels cstrs ptr ty v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  is_supported_mem_btype ty = true ->
  rel_ptr_expr_aligned_ok ae rels cstrs ptr (btype_elem_size ty) (btype_elem_align ty) = true ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs,
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.valid_access m (chunk_of_btype ty) b (Ptrofs.unsigned ofs) Readable.
Proof.
  intros ge e le m mb bs ae rels cstrs ptr ty v Hmok Hge Hgr Hgc Hsup Hok Hev.
  unfold rel_ptr_expr_aligned_ok in Hok.
  apply orb_true_iff in Hok; destruct Hok as [Habs | Hrel].
  - apply andb_true_iff in Habs; destruct Habs as [Hub Hal].
    eapply abs_ptr_expr_aligned_valid_access; eassumption.
  - destruct (rel_ptr_expr_info ae rels cstrs ptr) as [[rem al]|] eqn:Einfo; [|discriminate].
    repeat rewrite andb_true_iff in Hrel; destruct Hrel as [[[Hszp Halp] Hrem] Hmod].
    apply Z.ltb_lt in Hszp; apply Z.ltb_lt in Halp;
    apply Z.leb_le in Hrem; apply Z.eqb_eq in Hmod.
    destruct (rel_ptr_expr_info_sound ge e le m mb bs ae rels cstrs ptr v rem al
                Hmok Hge Hgr Hgc Einfo Hev) as [b [ofs [Hv [H0 [Hrem_b [Hal_p Hdiv]]]]]].
    pose proof (chunk_size_align_eq ty Hsup) as [Hsz_eq [Halg_eq _]].
    destruct Hmok as [_ Hperm].
    assert (Halg_div : (align_chunk (chunk_of_btype ty) | Ptrofs.unsigned ofs)).
    { rewrite Halg_eq. eapply Z.divide_trans; [apply Z.mod_divide; [lia | exact Hmod] | exact Hdiv]. }
    assert (Hrp : Mem.range_perm m b (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Cur Writable).
    { intros o Ho. apply Hperm. rewrite Hsz_eq in Ho. lia. }
    exists b, ofs; repeat split; try assumption.
    eapply Mem.range_perm_implies; [exact Hrp | constructor].
Qed.

(* ========================================================================= *)
(* 5. Relational expression UB-freedom & evaluation                          *)
(* ========================================================================= *)

(* Check if `x` is bounded strictly below i32_max by some `PRDiffLe x IRI32 y yir d` *)
Definition rel_i32_inc_safe (ae : abs_env) (rels : list ptr_rel) (xid : Z) (k : Z) : bool :=
  match ae_get ae xid with
  | AVInt lo hi =>
      Z.leb i32_min lo && Z.leb lo hi && Z.leb 0 k && Z.leb k i32_max &&
      existsb (fun r =>
        match r with
        | PRDiffLe l IRI32 y yir d =>
            if Z.eqb l xid then
              match av_bounds_for_repr yir (ae_get ae y) with
              | Some (_, yhi) => Z.leb (yhi + d + k) i32_max
              | None => false
              end
            else false
        | _ => false
        end) rels
  | _ => false
  end.

Definition rel_expr_ub_free (ae : abs_env) (rels : list ptr_rel)
  (cstrs : list Z) (aliases : list cstr_byte_alias) (e : clight_expr) : bool :=
  abs_expr_ub_free ae e ||
  match e with
  | KEBinop BAdd p idx ty =>
      match ty with
      | BTpointer et false =>
          match rel_ptr_expr_info ae rels cstrs e with
          | Some _ => true
          | None =>
              btype_eqb (clight_typeof p) (BTpointer et false) &&
              Z.eqb (btype_elem_size et) 1 &&
              match strip_ptr_casts_var p, expr_int_bounds ae idx with
              | Some pid, Some (_, lo, hi) =>
                  Z.eqb lo 1 && Z.eqb hi 1 &&
                  existsb (Z.eqb pid) cstrs &&
                  cstr_known_non_nul ae rels aliases pid
              | _, _ => false
              end
          end
      | BTint BI32 BSigned false =>
          match p, idx with
          | KETemp xid (BTint BI32 BSigned false), KEConstInt k (BTint BI32 BSigned false) =>
              Z.gtb xid 0 && rel_i32_inc_safe ae rels xid k
          | _, _ => false
          end
      | _ => false
      end
  | _ => false
  end.

Definition rel_eval_expr (ae : abs_env) (rels : list ptr_rel)
  (cstrs : list Z) (aliases : list cstr_byte_alias) (e : clight_expr) : abs_val :=
  if abs_expr_ub_free ae e then abs_eval_expr ae e
  else
    match e with
    | KEBinop BAdd p idx ty =>
        match ty with
        | BTpointer et false =>
            match rel_ptr_expr_info ae rels cstrs e with
            | Some (rem, al) => AVPtrBound 0 u64_max (Z.max 0 rem) al
            | None =>
                match strip_ptr_casts_var p, expr_int_bounds ae idx with
                | Some pid, Some (_, lo, hi) =>
                    if btype_eqb (clight_typeof p) (BTpointer et false) &&
                       Z.eqb (btype_elem_size et) 1 &&
                       Z.eqb lo 1 && Z.eqb hi 1 &&
                       existsb (Z.eqb pid) cstrs &&
                       cstr_known_non_nul ae rels aliases pid
                    then AVPtrBound 0 u64_max 1 1
                    else AVTop
                | _, _ => AVTop
                end
            end
        | BTint BI32 BSigned false =>
            match p, idx with
            | KETemp xid (BTint BI32 BSigned false), KEConstInt k (BTint BI32 BSigned false) =>
                match ae_get ae xid with
                | AVInt lo _ =>
                    if Z.gtb xid 0 && rel_i32_inc_safe ae rels xid k then
                      AVInt (lo + k) i32_max
                    else AVTop
                | _ => AVTop
                end
            | _, _ => AVTop
            end
        | _ => AVTop
        end
    | _ => AVTop
    end.

Theorem rel_eval_expr_sound : forall ge e le m mb bs ae rels cstrs aliases expr v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  gamma_cstr_aliases le m aliases ->
  rel_expr_ub_free ae rels cstrs aliases expr = true ->
  Clight.eval_expr ge e le m (to_clight_expr expr) v ->
  gamma_val mb bs (rel_eval_expr ae rels cstrs aliases expr) v.
Proof.
  intros ge e le m mb bs ae rels cstrs aliases expr val0 Hmok Hge Hgr Hgc Hga Hub Hev.
  unfold rel_expr_ub_free, rel_eval_expr in *.
  destruct (abs_expr_ub_free ae expr) eqn:Habs.
  - eapply abs_eval_expr_sound; [exact (proj1 Hmok) | exact Hge | exact Habs | exact Hev].
  - destruct expr; try discriminate; destruct op; try discriminate.
    destruct ty as [|sz sg vol| | |et vol| | | |]; cbn [orb] in Hub; try discriminate.
    + destruct sz, sg, vol; try discriminate.
      destruct expr1; try discriminate.
      destruct ty as [|sz1 sg1 vol1| | | | | | |]; try discriminate.
      destruct sz1, sg1, vol1; try discriminate.
      destruct expr2; try discriminate.
      destruct ty as [|sz2 sg2 vol2| | | | | | |]; try discriminate.
      destruct sz2, sg2, vol2; try discriminate.
      apply andb_true_iff in Hub; destruct Hub as [Hxpos Hinc].
      unfold rel_i32_inc_safe in Hinc.
      destruct (ae_get ae tid) as [|lo hi| | | | | | | | | | | |] eqn:Eae; try discriminate.
      repeat rewrite andb_true_iff in Hinc; destruct Hinc as [[[[Hlo Hlh] Hk0] Hkmax] Hex].
      apply Z.leb_le in Hlo; apply Z.leb_le in Hlh; apply Z.leb_le in Hk0; apply Z.leb_le in Hkmax.
      apply existsb_exists in Hex; destruct Hex as [r [Hinr Hr]].
      destruct r as [|l lir y yir d | | |]; try discriminate.
      destruct lir; try discriminate.
      destruct (Z.eqb l tid) eqn:El; [|discriminate]; apply Z.eqb_eq in El; subst l.
      destruct (av_bounds_for_repr yir (ae_get ae y)) as [[ylo yhi]|] eqn:Eby; [|discriminate].
      apply Z.leb_le in Hr.
      assert (Hchk : (Z.gtb tid 0 && rel_i32_inc_safe ae rels tid v) = true).
      { apply andb_true_iff; split; [exact Hxpos|].
        unfold rel_i32_inc_safe; rewrite Eae.
        repeat rewrite andb_true_iff; repeat split; try apply Z.leb_le; try lia.
        apply existsb_exists; exists (PRDiffLe tid IRI32 y yir d); split; [exact Hinr|].
        rewrite Z.eqb_refl, Eby; apply Z.leb_le; exact Hr. }
      rewrite Hchk.
      apply Z.gtb_gt in Hxpos.
      destruct (Hgr (PRDiffLe tid IRI32 y yir d) Hinr)
        as [_ [Hypos [vl [vy [zl [zy [Hpl [Hpy [Hel [Hey Hdiff]]]]]]]]]].
      assert (Hnty : ae_get ae y <> AVTop) by (intro Ht; rewrite Ht in Eby; destruct yir; discriminate).
      destruct (Hge y Hypos Hnty) as [vy' [Hpy' Hgvy]].
      rewrite Hpy in Hpy'; injection Hpy' as <-.
      destruct (av_bounds_for_repr_sound mb bs yir (ae_get ae y) vy ylo yhi Eby Hgvy)
        as [zy' [Hey' Hyrng]].
      assert (zy = zy') by (eapply eval_int_repr_det; eassumption); subst zy'.
      inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
        Hev2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int (Int.repr v) _) ?v2,
        Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
          inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ =>
            rewrite Hpl in Hpt1; injection Hpt1 as <- end;
          destruct vl as [|n1| | | |]; simpl in Hel; try contradiction; subst zl;
          destruct (Hge tid Hxpos ltac:(rewrite Eae; discriminate)) as [v1' [Hpt1' Hgv1]];
          rewrite Hpl in Hpt1'; injection Hpt1' as <-; rewrite Eae in Hgv1;
          destruct Hgv1 as [n1' [Heq1 Hrng1]]; injection Heq1 as <-;
          cbn [to_clight_expr to_ctype to_intsize to_signedness to_attr Clight.typeof] in Hsem;
          cbv [Cop.sem_binary_operation Cop.sem_add Cop.classify_add Cop.sem_binarith
               Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv
               Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
          change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
          injection Hsem as <-;
          simpl; exists (Int.add n1 (Int.repr v)); split; [reflexivity|];
          rewrite Int.add_signed;
          rewrite (Int.signed_repr v) by (unfold i32_min, i32_max, Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia);
          rewrite Int.signed_repr by (unfold i32_min, i32_max, Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia);
          lia
      end.
    + (* Pointer addition *)
      destruct vol; try discriminate.
      destruct (rel_ptr_expr_info ae rels cstrs (KEBinop BAdd expr1 expr2 (BTpointer et false)))
        as [[rem al]|] eqn:Einfo.
      * destruct (rel_ptr_expr_info_sound ge e le m mb bs ae rels cstrs
                    (KEBinop BAdd expr1 expr2 (BTpointer et false)) val0 rem al
                    Hmok Hge Hgr Hgc Einfo Hev) as [b [ofs [Hv [H0 [Hrem [Hal Hdiv]]]]]].
        simpl; exists b, ofs; repeat split; try assumption; try lia.
        pose proof (Ptrofs.unsigned_range ofs); change Ptrofs.modulus with 18446744073709551616 in *; unfold u64_max in *; lia.
        destruct (Z.leb 0 rem) eqn:Er; [rewrite Z.max_r by (apply Z.leb_le in Er; lia); exact Hrem|].
        rewrite Z.max_l by (apply Z.leb_gt in Er; lia).
        assert (Hrem0 : 0 <= rem).
        { clear - Einfo. simpl in Einfo.
          destruct (btype_eqb (clight_typeof expr1) (BTpointer et false) && Z.ltb 0 (btype_elem_size et)); [|discriminate].
          destruct (expr_int_bounds ae expr2) as [[[ir lo] hi]|]; [|discriminate].
          destruct (Z.leb 0 lo); [|discriminate].
          destruct (rel_ptr_expr_info ae rels cstrs expr1) as [[rem_p al_p]|].
          - destruct (Z.leb (hi * btype_elem_size et) rem_p) eqn:Ehi.
            + apply Z.leb_le in Ehi; injection Einfo as <- _; lia.
            + destruct (Z.ltb 0 _) eqn:Edp; [apply Z.ltb_lt in Edp; injection Einfo as <- _; lia | discriminate].
          - destruct (Z.ltb 0 _) eqn:Edp; [apply Z.ltb_lt in Edp; injection Einfo as <- _; lia | discriminate]. }
        lia.
      * cbv iota in Hub.
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Htp He1] Hcs_chk].
        destruct (strip_ptr_casts_var expr1) as [pid|] eqn:Esp; [|discriminate].
        destruct (expr_int_bounds ae expr2) as [[[ir lo] hi]|] eqn:Eidx; [|discriminate].
        repeat rewrite andb_true_iff in Hcs_chk; destruct Hcs_chk as [[[Hlo Hhi] Hinc] Hnn].
        rewrite Htp, He1, Hlo, Hhi, Hinc, Hnn; simpl.
        apply btype_eqb_eq in Htp; apply Z.eqb_eq in He1;
        apply Z.eqb_eq in Hlo; apply Z.eqb_eq in Hhi; subst lo hi.
        apply existsb_exists in Hinc; destruct Hinc as [p0 [Hinp Heqp]]; apply Z.eqb_eq in Heqp; subst p0.
        inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
        lazymatch goal with
        | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr expr1) ?v1,
          Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr expr2) ?v2,
          Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
            rewrite !to_clight_expr_typeof, Htp in Hsem;
            destruct (strip_ptr_casts_var_eval ge e le m expr1 v1 pid Esp Hev1) as [Hpid Hptp];
            destruct (Hgc pid Hinp) as [_ [b0 [ofs0 [Hptc [H0 [Hlt [Hbsm [k [Hk [Hva Hld0]]]]]]]]]];
            rewrite Hptp in Hptc; injection Hptc as ->;
            pose proof (cstr_known_non_nul_sound mb bs ae rels aliases le m pid b0 ofs0
                          Hge Hgr Hga Hnn Hptp) as Hne0;
            assert (Hofs_lt_k : Ptrofs.unsigned ofs0 < k);
            [ assert (Hne : Ptrofs.unsigned ofs0 <> k) by (intro Heq; rewrite Heq in Hne0; contradiction);
              lia | ];
            pose proof (expr_int_bounds_sound ge e le m mb bs ae expr2 v2 ir 1 1 (proj1 Hmok) Hge Eidx Hev2)
              as [z [Hevz [Hrng [Hbt2 Hsm2]]]];
            assert (Ez1 : z = 1) by lia; subst z;
            destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof expr2) b0 ofs0 v2 ir 1 1 m
                        He1 ltac:(lia) Hevz Hbt2 Hsm2 ltac:(lia) ltac:(lia)) as [ofs' [Hsem' Hofs']];
            rewrite Hsem' in Hsem; injection Hsem as <-;
            exists b0, ofs'; repeat split; try apply Z.divide_1_l; try (rewrite Hofs'; lia);
            pose proof (Ptrofs.unsigned_range ofs'); change Ptrofs.modulus with 18446744073709551616 in *; unfold u64_max in *; lia
        end.
Qed.
