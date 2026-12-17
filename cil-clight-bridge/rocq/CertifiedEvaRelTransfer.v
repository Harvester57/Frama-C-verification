(** * CertifiedEvaRelTransfer: Sound relational, C-string, and copy-prefix
      transfer functions for `CertifiedEvaRelChecker` against CompCert 3.18.

      Implements and proves sound:
      - `rel_transfer_set`: variable copies, pointer advances (`p+k`, `p+i`,
        `p+i+k`), unsigned decrements (`n-k`, wrap-guarded `PRDecOf`), linear
        definitions (`a-b`, `t-k`, `a+k`, `a+b`), and `copy_prefix` stepping.
      - `rel_transfer_branch_cmp` / `rel_transfer_branch_bool`: relational
        inequalities, `PRSubDef` bounds, `PRDecOf` resolution, `cstr` promotion.
      - `rel_transfer_load` / `rel_transfer_store` / `rel_transfer_alloc`:
        byte-load aliases, prefix-copy updates, distinct-block tracking.
      - `rel_entails`: decidable state entailment for CFG edges and loops. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Bounded NUL-terminated string facts and extended copy-prefix record    *)
(* ========================================================================= *)

(* Bounded NUL-terminated string at offset 0: NUL byte exists strictly below `bound`. *)
Definition gamma_cstr_bounds (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (cbnds : list (Z * Z)) : Prop :=
  forall pid bnd, In (pid, bnd) cbnds ->
    pid > 0 /\ bnd > 0 /\
    exists b,
      Maps.PTree.get (pos_of_z pid) le = Some (Vptr b Ptrofs.zero) /\
      bs b <= u64_max /\
      exists k, 0 <= k < bnd /\ k < bs b /\
        Mem.load Mint8unsigned m b k = Some (Vint Int.zero).

Record copy_prefix_ext : Type := mk_copy_prefix_ext {
  cpe_dst : Z; cpe_src : Z; cpe_idx : Z; cpe_ir : int_repr; cpe_len : Z; cpe_extra : Z }.

Definition cpe_eqb (c1 c2 : copy_prefix_ext) : bool :=
  Z.eqb (cpe_dst c1) (cpe_dst c2) && Z.eqb (cpe_src c1) (cpe_src c2) &&
  Z.eqb (cpe_idx c1) (cpe_idx c2) && int_repr_eqb (cpe_ir c1) (cpe_ir c2) &&
  Z.eqb (cpe_len c1) (cpe_len c2) && Z.eqb (cpe_extra c1) (cpe_extra c2).

Lemma cpe_eqb_eq : forall c1 c2, cpe_eqb c1 c2 = true <-> c1 = c2.
Proof.
  destruct c1, c2; unfold cpe_eqb; simpl; split; intro H.
  - repeat rewrite andb_true_iff in H; destruct H as [[[[[H1 H2] H3] H4] H5] H6].
    apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; apply Z.eqb_eq in H3;
    apply int_repr_eqb_eq in H4; apply Z.eqb_eq in H5; apply Z.eqb_eq in H6; congruence.
  - injection H as -> -> -> -> -> ->; repeat rewrite andb_true_iff;
    repeat split; try apply Z.eqb_refl; apply int_repr_eqb_eq; reflexivity.
Qed.

Definition gamma_copy_prefix_ext (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (cp : copy_prefix_ext) : Prop :=
  cpe_dst cp > 0 /\ cpe_src cp > 0 /\ cpe_idx cp > 0 /\ cpe_len cp > 0 /\
  exists bd bsrc vi zi,
    Maps.PTree.get (pos_of_z (cpe_dst cp)) le = Some (Vptr bd Ptrofs.zero) /\
    Maps.PTree.get (pos_of_z (cpe_src cp)) le = Some (Vptr bsrc Ptrofs.zero) /\
    Maps.PTree.get (pos_of_z (cpe_idx cp)) le = Some vi /\
    eval_int_repr (cpe_ir cp) vi zi /\ bd <> bsrc /\ cpe_len cp <= bs bd /\
    forall j, 0 <= j < zi + cpe_extra cp ->
      Mem.load Mint8unsigned m bd j = Mem.load Mint8unsigned m bsrc j.

Definition gamma_copy_prefixes_ext bs le m (cps : list copy_prefix_ext) : Prop :=
  forall cp, In cp cps -> gamma_copy_prefix_ext bs le m cp.

Record rel_bundle : Type := mk_rel_bundle {
  rb_rels : list ptr_rel; rb_cstrs : list Z; rb_cbnds : list (Z * Z);
  rb_cals : list cstr_byte_alias; rb_cps : list copy_prefix_ext;
  rb_bias : list byte_idx_alias; rb_dbs : list (Z * Z) }.

Definition empty_rel_bundle : rel_bundle := mk_rel_bundle nil nil nil nil nil nil nil.

Definition gamma_rel_bundle (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (rb : rel_bundle) : Prop :=
  gamma_ptr_rels bs le (rb_rels rb) /\ gamma_cstrs bs le m (rb_cstrs rb) /\
  gamma_cstr_bounds bs le m (rb_cbnds rb) /\ gamma_cstr_aliases le m (rb_cals rb) /\
  gamma_copy_prefixes_ext bs le m (rb_cps rb) /\ gamma_byte_idx_aliases le m (rb_bias rb) /\
  gamma_distinct_bases le (rb_dbs rb).

(* ========================================================================= *)
(* 2. Preservation under variable kills and PTree.set                        *)
(* ========================================================================= *)

Definition ptr_rel_mentions (v : Z) (r : ptr_rel) : bool :=
  match r with
  | PRRemGe p _ x _ _ => Z.eqb p v || Z.eqb x v
  | PRDiffLe l _ r_ _ _ => Z.eqb l v || Z.eqb r_ v
  | PRSubDef d _ a _ b _ _ => Z.eqb d v || Z.eqb a v || Z.eqb b v
  | PRAddDef d _ a _ b _ _ => Z.eqb d v || Z.eqb a v || Z.eqb b v
  | PRDecOf n o _ => Z.eqb n v || Z.eqb o v
  end.

Definition kill_rels (dst : Z) := filter (fun r => negb (ptr_rel_mentions dst r)).
Definition kill_cstrs (dst : Z) := filter (fun p => negb (Z.eqb p dst)).
Definition kill_cbnds (dst : Z) (cbnds : list (Z * Z)) := filter (fun '(p, _) => negb (Z.eqb p dst)) cbnds.
Definition kill_cals (dst : Z) := filter (fun a => negb (Z.eqb (cba_tmp a) dst || Z.eqb (cba_ptr a) dst)).
Definition kill_cps (dst : Z) := filter (fun cp => negb (Z.eqb (cpe_dst cp) dst || Z.eqb (cpe_src cp) dst || Z.eqb (cpe_idx cp) dst)).
Definition kill_bias (dst : Z) := filter (fun a => negb (Z.eqb (bia_tmp a) dst || Z.eqb (bia_src a) dst || Z.eqb (bia_idx a) dst)).
Definition kill_dbs (dst : Z) (dbs : list (Z * Z)) := filter (fun '(a, b) => negb (Z.eqb a dst || Z.eqb b dst)) dbs.
Definition kill_rel_bundle (dst : Z) (rb : rel_bundle) : rel_bundle :=
  mk_rel_bundle (kill_rels dst (rb_rels rb)) (kill_cstrs dst (rb_cstrs rb))
    (kill_cbnds dst (rb_cbnds rb)) (kill_cals dst (rb_cals rb))
    (kill_cps dst (rb_cps rb)) (kill_bias dst (rb_bias rb)) (kill_dbs dst (rb_dbs rb)).

Lemma pos_of_z_neq : forall a b, a > 0 -> b > 0 -> a <> b -> pos_of_z a <> pos_of_z b.
Proof.
  intros a b Ha Hb Hneq Heq. apply Hneq.
  unfold pos_of_z in Heq. destruct a, b; try lia.
Qed.

Lemma kill_rel_bundle_sound : forall bs le m rb dst v,
  dst > 0 ->
  gamma_rel_bundle bs le m rb ->
  gamma_rel_bundle bs (Maps.PTree.set (pos_of_z dst) v le) m (kill_rel_bundle dst rb).
Proof.
  intros bs le m rb dst v Hdst [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
  unfold gamma_rel_bundle. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros r Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm]; specialize (Hr r Hin).
    destruct r; simpl in Hnm, Hr |- *; rewrite negb_true_iff in Hnm; repeat rewrite orb_false_iff in Hnm;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H end;
      [ match goal with He : exists _, _ |- _ => destruct He as [vp [vv [zv [G1 [G2 [G3 G4]]]]]] end; repeat split; try assumption; exists vp, vv, zv
      | match goal with He : exists _, _ |- _ => destruct He as [vl [vr [zl [zr [G1 [G2 [G3 [G4 G5]]]]]]]] end; repeat split; try assumption; exists vl, vr, zl, zr
      | match goal with He : exists _, _ |- _ => destruct He as [vd [va [vb [zd [za [zb [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]]]] end; repeat split; try assumption; exists vd, va, vb, zd, za, zb
      | match goal with He : exists _, _ |- _ => destruct He as [vd [va [vb [zd [za [zb [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]]]] end; repeat split; try assumption; exists vd, va, vb, zd, za, zb
      | match goal with He : exists _, _ |- _ => destruct He as [vn [vo [zn [zo [G1 [G2 [G3 [G4 G5]]]]]]]] end; repeat split; try assumption; exists vn, vo, zn, zo ];
      rewrite !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat (try assumption; split).
  - intros p Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, Z.eqb_neq in Hnm.
    destruct (Hc p Hin) as [Hp [b [ofs [Hpt Hcs]]]].
    split; [exact Hp|]; exists b, ofs; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; assumption.
  - intros p bnd Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, Z.eqb_neq in Hnm.
    destruct (Hcb p bnd Hin) as [Hp [Hbnd [b [Hpt Hrest]]]].
    repeat split; try assumption; exists b; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; assumption.
  - intros a Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, orb_false_iff in Hnm; destruct Hnm as [H1 H2].
    apply Z.eqb_neq in H1; apply Z.eqb_neq in H2.
    destruct (Hca a Hin) as [Ht [Hp [vt [zt [b [ofs [vb [Hpt1 [Hev [Hpt2 [Hld Himp]]]]]]]]]]].
    repeat split; try assumption; exists vt, zt, b, ofs, vb;
    rewrite !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat (try assumption; split).
  - intros cp Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, orb_false_iff in Hnm; destruct Hnm as [H12 H3].
    apply orb_false_iff in H12; destruct H12 as [H1 H2].
    apply Z.eqb_neq in H1; apply Z.eqb_neq in H2; apply Z.eqb_neq in H3.
    destruct (Hcp cp Hin) as [Hd [Hs [Hi [Hl [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hev [Hneq [Hlen Hcopy]]]]]]]]]]]]]].
    repeat split; try assumption; exists bd, bsrc, vi, zi;
    rewrite !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat (try assumption; split).
  - intros a Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, orb_false_iff in Hnm; destruct Hnm as [H12 H3].
    apply orb_false_iff in H12; destruct H12 as [H1 H2].
    apply Z.eqb_neq in H1; apply Z.eqb_neq in H2; apply Z.eqb_neq in H3.
    destruct (Hbi a Hin) as [Ht [Hs [Hi [vt [bsrc [vi [zi [vb [Hpt1 [Hpt2 [Hpt3 [Hev [Hz0 [Hld Hext]]]]]]]]]]]]]].
    repeat split; try assumption; exists vt, bsrc, vi, zi, vb;
    rewrite !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat (try assumption; split).
  - intros p1 p2 Hin. apply filter_In in Hin; destruct Hin as [Hin Hnm].
    apply negb_true_iff, orb_false_iff in Hnm; destruct Hnm as [H1 H2].
    apply Z.eqb_neq in H1; apply Z.eqb_neq in H2.
    destruct (Hdb p1 p2 Hin) as [Hp1 [Hp2 Hneq]].
    repeat split; try assumption; intros b1 o1 b2 o2 Hpt1 Hpt2.
    rewrite Maps.PTree.gso in Hpt1, Hpt2 by (apply pos_of_z_neq; lia).
    eapply Hneq; eassumption.
Qed.

(* ========================================================================= *)
(* 3. CISet relational transfer functions and CompCert soundness             *)
(* ========================================================================= *)

(* Copy relations from `src` to `dst` (when dst <> src) *)
Definition copy_rels_for_var (dst src : Z) (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r =>
    match r with
    | PRRemGe p c v vir b =>
        (if Z.eqb p src then [PRRemGe dst c v vir b] else nil) ++
        (if Z.eqb v src then [PRRemGe p c dst vir b] else nil)
    | PRDiffLe l lir r_ rir b =>
        (if Z.eqb l src then [PRDiffLe dst lir r_ rir b] else nil) ++
        (if Z.eqb r_ src then [PRDiffLe l lir dst rir b] else nil)
    | PRSubDef d dir a air b bir k =>
        if Z.eqb d src then [PRSubDef dst dir a air b bir k] else nil
    | PRAddDef d dir a air b bir k =>
        if Z.eqb d src then [PRAddDef dst dir a air b bir k] else nil
    | PRDecOf _ _ _ => nil
    end) rels.

Definition copy_dbs_for_var (dst src : Z) (dbs : list (Z * Z)) : list (Z * Z) :=
  flat_map (fun '(a, b) =>
    if Z.eqb a src then [(dst, b)]
    else if Z.eqb b src then [(a, dst)]
    else nil) dbs.

(* Shift PRRemGe relations when `dst = src + k` (byte pointer advance) *)
Definition shift_rem_rels (dst src k : Z) (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r =>
    match r with
    | PRRemGe p c v vir b =>
        if Z.eqb p src && negb (Z.eqb v dst) then [PRRemGe dst c v vir (b - k)]
        else nil
    | _ => nil
    end) rels.

(* Derive `PRRemGe dst 1 avail avail_ir (bias - sub_c - extra_k)` from
   `PRRemGe base 1 len len_ir bias` and `PRSubDef avail avail_ir len len_ir idx idx_ir sub_c`
   when `dst = base + idx + extra_k`. *)
Definition derive_rem_from_subdef (dst base idx : Z) (idx_ir : int_repr) (extra_k : Z)
  (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r1 =>
    match r1 with
    | PRRemGe p c len_id len_ir bias =>
        if Z.eqb p base && Z.eqb c 1 then
          flat_map (fun r2 =>
            match r2 with
            | PRSubDef av_id av_ir a_id a_ir b_id b_ir sub_c =>
                if Z.eqb a_id len_id && int_repr_eqb a_ir len_ir && Z.eqb b_id idx && int_repr_eqb b_ir idx_ir && negb (Z.eqb av_id dst) then
                  let b0 := bias - sub_c - extra_k in
                  PRRemGe dst 1 av_id av_ir b0 ::
                  flat_map (fun r3 => match r3 with
                    | PRDiffLe l lir rr rir d => if Z.eqb rr av_id && int_repr_eqb rir av_ir && negb (Z.eqb l dst) then [PRRemGe dst 1 l lir (b0 - d)] else nil
                    | _ => nil end) rels
                else nil
            | _ => nil end) rels
        else nil
    | _ => nil end) rels.

(* Shift PRDiffLe when `dst = src + k` (exact, non-overflowing int addition) *)
Definition shift_diff_rels (dst src : Z) (ir : int_repr) (k : Z)
  (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r =>
    match r with
    | PRDiffLe l lir r_ rir d =>
        (if Z.eqb l src && int_repr_eqb lir ir && negb (Z.eqb r_ dst) then
           [PRDiffLe dst ir r_ rir (d + k)] else nil) ++
        (if Z.eqb r_ src && int_repr_eqb rir ir && negb (Z.eqb l dst) then
           [PRDiffLe l lir dst ir (d - k)] else nil)
    | _ => nil
    end) rels.

(* Shift PRRemGe when `dst = src - k` (non-wrapping int subtraction, coeff >= 0) *)
Definition shift_rem_on_sub (dst src : Z) (ir : int_repr) (k : Z)
  (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r =>
    match r with
    | PRRemGe p c v vir b =>
        if Z.eqb v src && int_repr_eqb vir ir && Z.leb 0 c && negb (Z.eqb p dst) then
          [PRRemGe p c dst ir (b + c * k)]
        else nil
    | _ => nil
    end) rels.

(* Generate PRDecOf dst old ir when `dst = dst - 1` (unsigned) and `old == dst` *)
Definition make_dec_of_rels (dst : Z) (ir : int_repr) (rels : list ptr_rel) : list ptr_rel :=
  match ir with
  | IRU32 | IRU64 =>
      flat_map (fun r =>
        match r with
        | PRDiffLe l lir r_ rir d =>
            if Z.eqb r_ dst && int_repr_eqb rir ir && int_repr_eqb lir ir &&
               negb (Z.eqb l dst) && Z.leb d 0 &&
               vars_equal_by_diff rels l ir dst ir then
              [PRDecOf dst l ir]
            else nil
        | _ => nil
        end) rels
  | _ => nil
  end.

(* Advance copy_prefix_ext when `idx = idx + 1` *)
Definition advance_cps_on_inc (dst : Z) (ir : int_repr) (cps : list copy_prefix_ext)
  : list copy_prefix_ext :=
  flat_map (fun cp =>
    if Z.eqb (cpe_idx cp) dst && int_repr_eqb (cpe_ir cp) ir &&
       negb (Z.eqb (cpe_dst cp) dst) && negb (Z.eqb (cpe_src cp) dst) then
      [mk_copy_prefix_ext (cpe_dst cp) (cpe_src cp) dst ir (cpe_len cp) (cpe_extra cp - 1)]
    else nil) cps.

(* Check if `rhs` is an exact non-wrapping constant integer value `k` *)
Definition const_int_of_expr (e : clight_expr) : option (int_repr * Z) :=
  match e with
  | KEConstInt k (BTint BI32 BSigned false) =>
      if Z.leb i32_min k && Z.leb k i32_max then Some (IRI32, k) else None
  | KEConstInt k (BTint BI32 BUnsigned false) =>
      if Z.leb 0 k && Z.leb k u32_max then Some (IRU32, k) else None
  | KEConstLong k (BTlong BSigned false) =>
      if Z.leb i64_min k && Z.leb k i64_max then Some (IRI64, k) else None
  | KEConstLong k (BTlong BUnsigned false) =>
      if Z.leb 0 k && Z.leb k u64_max then Some (IRU64, k) else None
  | _ => None
  end.

(* Check if `x + k` or `x - k` does not wrap under `ae` *)
Definition int_add_const_exact (ae : abs_env) (ir : int_repr) (x k : Z) : bool :=
  match ir, av_bounds_for_repr ir (ae_get ae x) with
  | IRI32, Some (lo, hi) => Z.leb i32_min (lo + k) && Z.leb (hi + k) i32_max
  | IRU32, Some (lo, hi) => Z.leb 0 (lo + k) && Z.leb (hi + k) u32_max
  | IRI64, Some (lo, hi) => Z.leb i64_min (lo + k) && Z.leb (hi + k) i64_max
  | IRU64, Some (lo, hi) => Z.leb 0 (lo + k) && Z.leb (hi + k) u64_max
  | _, _ => false
  end.

(* Full relational transfer for `CISet dst rhs next` *)
Definition rel_transfer_set (ae : abs_env) (rb : rel_bundle)
  (dst : Z) (rhs : clight_expr) : rel_bundle :=
  let base := kill_rel_bundle dst rb in
  let rels0 := rb_rels rb in
  let cstrs0 := rb_cstrs rb in
  let cbnds0 := rb_cbnds rb in
  let cals0 := rb_cals rb in
  let cps0 := rb_cps rb in
  let dbs0 := rb_dbs rb in
  (* 1. Pointer copy/cast: dst = cast src *)
  match strip_ptr_casts_var rhs with
  | Some src =>
      if Z.eqb dst src then rb
      else
        mk_rel_bundle
          (copy_rels_for_var dst src (rb_rels base) ++ rb_rels base)
          ((if existsb (Z.eqb src) cstrs0 then [dst] else nil) ++ rb_cstrs base)
          ((flat_map (fun '(p, bnd) => if Z.eqb p src then [(dst, bnd)] else nil) cbnds0) ++ rb_cbnds base)
          (rb_cals base)
          (rb_cps base)
          (rb_bias base)
          (copy_dbs_for_var dst src (rb_dbs base) ++ rb_dbs base)
  | None =>
      match rhs with
      (* 2. Integer variable copy: `dst = src` *)
      | KETemp src ty =>
          match btype_int_repr ty with
          | Some ir =>
              if Z.gtb src 0 then
                if Z.eqb dst src then rb
                else
                  let eq_rels :=
                    match av_bounds_for_repr ir (ae_get ae src) with
                    | Some _ => [PRDiffLe dst ir src ir 0; PRDiffLe src ir dst ir 0]
                    | None => nil
                    end in
                  mk_rel_bundle
                    (eq_rels ++ copy_rels_for_var dst src (rb_rels base) ++ rb_rels base)
                    (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                    (rb_cps base) (rb_bias base) (rb_dbs base)
              else base
          | None => base
          end
      (* 3. Pointer advance: `dst = p + idx` or `dst = (p + idx) + k` *)
      | KEBinop BAdd p idx (BTpointer et false) =>
          if btype_eqb (clight_typeof p) (BTpointer et false) &&
             Z.eqb (btype_elem_size et) 1 &&
             rel_expr_ub_free ae rels0 cstrs0 cals0 rhs then
            match strip_ptr_casts_var p, expr_int_bounds ae idx with
            | Some pid, Some (_, lo, hi) =>
                if Z.eqb lo hi && Z.ltb 0 lo &&
                   (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs0) then
                  let shifted := shift_rem_rels dst pid lo rels0 in
                  let new_cstrs :=
                    if Z.eqb lo 1 && existsb (Z.eqb pid) cstrs0 &&
                       cstr_known_non_nul ae rels0 cals0 pid
                    then [dst] else nil in
                  let new_dbs := copy_dbs_for_var dst pid (rb_dbs base) in
                  mk_rel_bundle
                    (shifted ++ rb_rels base)
                    (new_cstrs ++ rb_cstrs base)
                    (rb_cbnds base) (rb_cals base) (rb_cps base) (rb_bias base)
                    (new_dbs ++ rb_dbs base)
                else
                  match unwrap_int_temp idx with
                  | Some (vid, vir) =>
                      if Z.leb 0 lo &&
                         (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs0) then
                        let derived := derive_rem_from_subdef dst pid vid vir 0 rels0 in
                        let new_dbs := copy_dbs_for_var dst pid (rb_dbs base) in
                        mk_rel_bundle
                          (derived ++ rb_rels base)
                          (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                          (rb_cps base) (rb_bias base)
                          (new_dbs ++ rb_dbs base)
                      else base
                  | None => base
                  end
            | None, Some (_, lo2, hi2) =>
                match p with
                | KEBinop BAdd p0 idx0 (BTpointer et0 false) =>
                    if btype_eqb (clight_typeof p0) (BTpointer et0 false) &&
                       Z.eqb (btype_elem_size et0) 1 &&
                       Z.eqb lo2 hi2 && Z.leb 0 lo2 then
                      match strip_ptr_casts_var p0, unwrap_int_temp idx0, expr_int_bounds ae idx0 with
                      | Some pid, Some (vid, vir), Some (_, lo0, _) =>
                          if Z.leb 0 lo0 &&
                             (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs0) then
                            let derived := derive_rem_from_subdef dst pid vid vir lo2 rels0 in
                            let new_dbs := copy_dbs_for_var dst pid (rb_dbs base) in
                            mk_rel_bundle
                              (derived ++ rb_rels base)
                              (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                              (rb_cps base) (rb_bias base)
                              (new_dbs ++ rb_dbs base)
                          else base
                      | _, _, _ => base
                      end
                    else base
                | _ => base
                end
            | _, _ => base
            end
          else base
      (* 4. Integer addition `dst = a + b` or `dst = a + k` *)
      | KEBinop BAdd e1 e2 ty =>
          match btype_int_repr ty with
          | Some ir =>
              match e1, const_int_of_expr e2 with
              | KETemp a ty1, Some (ir2, k) =>
                  if Z.gtb a 0 && btype_eqb ty1 ty && int_repr_eqb ir ir2 &&
                     (int_add_const_exact ae ir a k ||
                      (int_repr_eqb ir IRI32 && rel_i32_inc_safe ae rels0 a k)) then
                    let new_diffs := shift_diff_rels dst a ir k rels0 in
                    let new_cps :=
                      if Z.eqb dst a && Z.eqb k 1 then advance_cps_on_inc dst ir cps0 else nil in
                    let eq_shift :=
                      if negb (Z.eqb dst a) then
                        [PRDiffLe dst ir a ir k; PRDiffLe a ir dst ir (-k)]
                      else nil in
                    mk_rel_bundle
                      (eq_shift ++ new_diffs ++ rb_rels base)
                      (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                      (new_cps ++ rb_cps base) (rb_bias base) (rb_dbs base)
                  else base
              | KETemp a ty1, None =>
                  match e2 with
                  | KETemp b ty2 =>
                      if Z.gtb a 0 && Z.gtb b 0 && btype_eqb ty1 ty && btype_eqb ty2 ty &&
                         negb (Z.eqb a dst) && negb (Z.eqb b dst) then
                        (* Check no-wrap exactness of a + b *)
                        match av_bounds_for_repr ir (ae_get ae a), av_bounds_for_repr ir (ae_get ae b) with
                        | Some (la, ha), Some (lb, hb) =>
                            let exact_ok :=
                              match ir with
                              | IRI32 => Z.leb i32_min (la + lb) && Z.leb (ha + hb) i32_max
                              | IRU32 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u32_max
                              | IRI64 => Z.leb i64_min (la + lb) && Z.leb (ha + hb) i64_max
                              | IRU64 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u64_max
                              end in
                            if exact_ok then
                              (* Also propagate `a = orig + k` into `PRAddDef dst orig b k` *)
                              let from_shifted :=
                                flat_map (fun r =>
                                  match r with
                                  | PRDiffLe l lir orig oir k =>
                                      if Z.eqb l a && int_repr_eqb lir ir && int_repr_eqb oir ir &&
                                         negb (Z.eqb orig dst) &&
                                         match rel_diff_ub rels0 orig ir a ir with
                                         | Some d2 => Z.eqb (k + d2) 0
                                         | None => false
                                         end
                                      then [PRAddDef dst ir orig ir b ir k]
                                      else nil
                                  | _ => nil
                                  end) rels0 in
                              mk_rel_bundle
                                (PRAddDef dst ir a ir b ir 0 :: from_shifted ++ rb_rels base)
                                (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                                (rb_cps base) (rb_bias base) (rb_dbs base)
                            else base
                        | _, _ => base
                        end
                      else base
                  | _ => base
                  end
              | _, _ => base
              end
          | None => base
          end
      (* 5. Integer subtraction `dst = a - b` or `dst = a - k` *)
      | KEBinop BSub e1 e2 ty =>
          match btype_int_repr ty with
          | Some ir =>
              match e1, const_int_of_expr e2 with
              | KETemp a ty1, Some (ir2, k) =>
                  if Z.gtb a 0 && btype_eqb ty1 ty && int_repr_eqb ir ir2 then
                    if int_add_const_exact ae ir a (-k) then
                      let sh_rem := shift_rem_on_sub dst a ir k rels0 in
                      let sh_diff := shift_diff_rels dst a ir (-k) rels0 in
                      let sh_sub :=
                        flat_map (fun r =>
                          match r with
                          | PRSubDef d dir x xir y yir c =>
                              if Z.eqb d a && int_repr_eqb dir ir &&
                                 negb (Z.eqb x dst) && negb (Z.eqb y dst) then
                                [PRSubDef dst ir x xir y yir (c - k)]
                              else nil
                          | _ => nil
                          end) rels0 in
                      mk_rel_bundle
                        (sh_rem ++ sh_diff ++ sh_sub ++ rb_rels base)
                        (rb_cstrs base) (rb_cbnds base) (rb_cals base)
                        (rb_cps base) (rb_bias base) (rb_dbs base)
                    else if Z.eqb dst a && Z.eqb k 1 then
                      (* Wrap-guarded unsigned post-decrement: `n = n - 1` *)
                      let decs := make_dec_of_rels dst ir rels0 in
                      mk_rel_bundle (decs ++ rb_rels base) (rb_cstrs base) (rb_cbnds base) (rb_cals base) (rb_cps base) (rb_bias base) (rb_dbs base)
                    else base
                  else base
              | KEBinop BSub (KETemp a (BTint BI32 BSigned false)) (KETemp b (BTint BI32 BSigned false)) (BTint BI32 BSigned false), Some (IRI32, k) =>
                  if btype_eqb ty (BTint BI32 BSigned false) && Z.gtb a 0 && Z.gtb b 0 && negb (Z.eqb a dst) && negb (Z.eqb b dst) then
                    match av_bounds_for_repr IRI32 (ae_get ae a), av_bounds_for_repr IRI32 (ae_get ae b) with
                    | Some (la, ha), Some (lb, hb) =>
                        if Z.leb i32_min (la - hb) && Z.leb (ha - lb) i32_max && Z.leb i32_min (la - hb - k) && Z.leb (ha - lb - k) i32_max then
                          mk_rel_bundle (PRSubDef dst IRI32 a IRI32 b IRI32 (-k) :: rb_rels base) (rb_cstrs base) (rb_cbnds base) (rb_cals base) (rb_cps base) (rb_bias base) (rb_dbs base)
                        else base
                    | _, _ => base
                    end
                  else base
              | KETemp a ty1, None =>
                  match e2 with
                  | KETemp b ty2 =>
                      if Z.gtb a 0 && Z.gtb b 0 && btype_eqb ty1 ty && btype_eqb ty2 ty && negb (Z.eqb a dst) && negb (Z.eqb b dst) then
                        match av_bounds_for_repr ir (ae_get ae a), av_bounds_for_repr ir (ae_get ae b) with
                        | Some (la, ha), Some (lb, hb) =>
                            let exact_ok :=
                              match ir with
                              | IRI32 => Z.leb i32_min (la - hb) && Z.leb (ha - lb) i32_max
                              | IRU32 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u32_max
                              | IRI64 => Z.leb i64_min (la - hb) && Z.leb (ha - lb) i64_max
                              | IRU64 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u64_max
                              end in
                            if exact_ok then mk_rel_bundle (PRSubDef dst ir a ir b ir 0 :: rb_rels base) (rb_cstrs base) (rb_cbnds base) (rb_cals base) (rb_cps base) (rb_bias base) (rb_dbs base) else base
                        | _, _ => base
                        end
                      else base
                  | _ => base
                  end
              | _, _ => base
              end
          | None => base
          end
      | _ => base
      end
  end.

(* ========================================================================= *)
(* 4. Branch, Load, Store, and Alloc relational transfer functions           *)
(* ========================================================================= *)

(* Resolve PRDecOf n x ir when `x > 0` (i.e. `x` just refined nonzero):
   `n = x - 1`, so any `PRRemGe p c x ir b` (c >= 0) yields `PRRemGe p c n ir (b + c)`. *)
Definition resolve_dec_of_rels (ae : abs_env) (rels : list ptr_rel) : list ptr_rel :=
  flat_map (fun r1 =>
    match r1 with
    | PRDecOf n o ir =>
        match av_bounds_for_repr ir (ae_get ae o) with
        | Some (lo, _) =>
            if Z.ltb 0 lo then
              flat_map (fun r2 =>
                match r2 with
                | PRRemGe p c v vir b =>
                    if Z.eqb v o && int_repr_eqb vir ir && Z.leb 0 c then
                      [PRRemGe p c n ir (b + c)]
                    else nil
                | _ => nil
                end) rels
            else nil
        | None => nil
        end
    | _ => nil
    end) rels.

(* Promote any copy_prefix_ext to `cstr` when `lo(idx) + extra >= len` and `(src, bnd) in cbnds` with `bnd <= len` *)
Definition promote_copy_cstrs (ae : abs_env) (rb : rel_bundle) : list Z :=
  flat_map (fun cp =>
    match av_bounds_for_repr (cpe_ir cp) (ae_get ae (cpe_idx cp)) with
    | Some (lo, _) =>
        if Z.leb (cpe_len cp) (lo + cpe_extra cp) &&
           existsb (fun '(p, bnd) => Z.eqb p (cpe_src cp) && Z.leb bnd (cpe_len cp)) (rb_cbnds rb)
        then [cpe_dst cp]
        else nil
    | None => nil
    end) (rb_cps rb).

Definition btype_wide_int_repr (t : btype) : option int_repr :=
  match t with
  | BTint BI32 BSigned false => Some IRI32
  | BTint BI32 BUnsigned false => Some IRU32
  | BTlong BSigned false => Some IRI64
  | BTlong BUnsigned false => Some IRU64
  | _ => None
  end.

Definition rel_transfer_branch_cmp (ae_post : abs_env) (rb : rel_bundle)
  (op : bbinop) (lhs rhs : clight_expr) : rel_bundle :=
  let rels0 := rb_rels rb in
  let new_cmp_rels :=
    match lhs, rhs with
    | KETemp x tx, KETemp y ty =>
        if Z.gtb x 0 && Z.gtb y 0 && btype_eqb tx ty then
          match btype_wide_int_repr tx with
          | Some ir =>
              match op with
              | BLt => [PRDiffLe x ir y ir (-1)]
              | BLe => [PRDiffLe x ir y ir 0]
              | BGt => [PRDiffLe y ir x ir (-1)]
              | BGe => [PRDiffLe y ir x ir 0]
              | BEq => [PRDiffLe x ir y ir 0; PRDiffLe y ir x ir 0]
              | _ => nil
              end
          | None => nil
          end
        else nil
    | KECast (KETemp x (BTint BI8 sg1 false)) (BTint BI32 BSigned false),
      KECast (KETemp y (BTint BI8 sg2 false)) (BTint BI32 BSigned false) =>
        if Z.gtb x 0 && Z.gtb y 0 && bsignedness_eqb sg1 sg2 &&
           match op with BEq => true | _ => false end then
          let ir := match sg1 with BSigned => IRI32 | BUnsigned => IRU32 end in
          [PRDiffLe x ir y ir 0; PRDiffLe y ir x ir 0]
        else nil
    | KEBinop BSub (KETemp a (BTint BI32 BSigned false))
                   (KETemp b (BTint BI32 BSigned false)) (BTint BI32 BSigned false), _ =>
        match const_int_of_expr rhs,
              av_bounds_for_repr IRI32 (ae_get ae_post a),
              av_bounds_for_repr IRI32 (ae_get ae_post b) with
        | Some (IRI32, k), Some (loa, hia), Some (lob, hib) =>
            if Z.gtb a 0 && Z.gtb b 0 &&
               Z.leb i32_min (loa - hib) && Z.leb (hia - lob) i32_max then
              match op with
              | BGe => [PRDiffLe b IRI32 a IRI32 (-k)]
              | BGt => [PRDiffLe b IRI32 a IRI32 (-k - 1)]
              | BLe => [PRDiffLe a IRI32 b IRI32 k]
              | BLt => [PRDiffLe a IRI32 b IRI32 (k - 1)]
              | _ => nil
              end
            else nil
        | _, _, _ => nil
        end
    | KETemp t ty_t, _ =>
        match btype_wide_int_repr ty_t, const_int_of_expr rhs with
        | Some tir, Some (kir, k) =>
            if Z.gtb t 0 && int_repr_eqb tir kir then
              flat_map (fun r =>
                match r with
                | PRSubDef d dir a air b bir c =>
                    if Z.eqb d t && int_repr_eqb dir tir then
                      match op with
                      | BGe => [PRDiffLe b bir a air (c - k)]
                      | BGt => [PRDiffLe b bir a air (c - k - 1)]
                      | BLe => [PRDiffLe a air b bir (k - c)]
                      | BLt => [PRDiffLe a air b bir (k - c - 1)]
                      | _ => nil
                      end
                    else nil
                | _ => nil
                end) rels0
            else nil
        | _, _ => nil
        end
    | _, _ => nil
    end in
  let dec_rels := resolve_dec_of_rels ae_post rels0 in
  let prom_cstrs := promote_copy_cstrs ae_post rb in
  mk_rel_bundle
    (new_cmp_rels ++ dec_rels ++ rels0)
    (prom_cstrs ++ rb_cstrs rb)
    (rb_cbnds rb) (rb_cals rb) (rb_cps rb) (rb_bias rb) (rb_dbs rb).

Definition rel_transfer_branch_bool (ae_post : abs_env) (rb : rel_bundle) : rel_bundle :=
  let dec_rels := resolve_dec_of_rels ae_post (rb_rels rb) in
  let prom_cstrs := promote_copy_cstrs ae_post rb in
  mk_rel_bundle
    (dec_rels ++ rb_rels rb)
    (prom_cstrs ++ rb_cstrs rb)
    (rb_cbnds rb) (rb_cals rb) (rb_cps rb) (rb_bias rb) (rb_dbs rb).

(* Load transfer: record byte aliases (`*p` for C-strings, `src[i]` for copy loops) *)
Definition rel_transfer_load (ae : abs_env) (rb : rel_bundle)
  (dst : Z) (ptr : clight_expr) (elem_ty : btype) : rel_bundle :=
  let base := kill_rel_bundle dst rb in
  match elem_ty with
  | BTint BI8 sg false =>
      let ir := match sg with BSigned => IRI32 | BUnsigned => IRU32 end in
      let new_cals :=
        match strip_ptr_casts_var ptr with
        | Some pid =>
            if negb (Z.eqb pid dst) then [mk_cstr_byte_alias dst pid ir false] else nil
        | None => nil
        end in
      let new_bias :=
        match ptr with
        | KEBinop BAdd p idx (BTpointer et false) =>
            if btype_eqb (clight_typeof p) (BTpointer et false) && Z.eqb (btype_elem_size et) 1 then
              match strip_ptr_casts_var p, unwrap_int_temp idx, expr_int_bounds ae idx with
              | Some sid, Some (iid, iir), Some (_, lo, _) =>
                  if Z.leb 0 lo && negb (Z.eqb sid dst) && negb (Z.eqb iid dst) &&
                     match ae_get ae sid with
                     | AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _ => true
                     | _ => false
                     end
                  then [mk_byte_idx_alias dst sid iid iir]
                  else nil
              | _, _, _ => nil
              end
            else nil
        | _ => nil
        end in
      mk_rel_bundle
        (rb_rels base) (rb_cstrs base) (rb_cbnds base)
        (new_cals ++ rb_cals base) (rb_cps base)
        (new_bias ++ rb_bias base) (rb_dbs base)
  | _ => base
  end.

(* Extract base pointer variable of a store pointer expression (`p` or `p + idx`) *)
Definition store_base_var (ptr : clight_expr) : option Z :=
  match strip_ptr_casts_var ptr with
  | Some pid => Some pid
  | None =>
      match ptr with
      | KEBinop BAdd p _ (BTpointer et false) =>
          if btype_eqb (clight_typeof p) (BTpointer et false) then strip_ptr_casts_var p
          else None
      | _ => None
      end
  end.

Definition unwrap_byte_temp (e : clight_expr) : option Z :=
  match e with
  | KETemp tid (BTint BI8 _ false) | KECast (KETemp tid (BTint BI8 _ false)) (BTint BI8 _ false) => Some tid
  | _ => None
  end.

(* Store transfer: preserve disjoint C-strings/aliases/copies; step copy_prefix on `dst[i] = src[i]` *)
Definition rel_transfer_store (ae : abs_env) (rb : rel_bundle)
  (ptr rhs : clight_expr) (elem_ty : btype) : rel_bundle :=
  let dbs := rb_dbs rb in
  let sb_opt := store_base_var ptr in
  let block_disjoint (v : Z) : bool :=
    match sb_opt with
    | Some sb => pair_distinct dbs v sb
    | None => false
    end in
  let kept_cstrs := filter block_disjoint (rb_cstrs rb) in
  let kept_cbnds := filter (fun '(p, _) => block_disjoint p) (rb_cbnds rb) in
  let kept_cals := filter (fun a => block_disjoint (cba_ptr a)) (rb_cals rb) in
  let kept_bias := filter (fun a => block_disjoint (bia_src a)) (rb_bias rb) in
  let kept_cps := filter (fun cp => block_disjoint (cpe_dst cp) && block_disjoint (cpe_src cp)) (rb_cps rb) in
  (* Check if storing `dst_p[idx] = tmp` (or `(int8)tmp`) where `tmp` aliases `src_p[idx]` *)
  let stepped_cps :=
    match elem_ty, ptr, unwrap_byte_temp rhs with
    | BTint BI8 _ false, KEBinop BAdd p idx (BTpointer et false), Some tid =>
        if btype_eqb (clight_typeof p) (BTpointer et false) && Z.eqb (btype_elem_size et) 1 then
          match strip_ptr_casts_var p, unwrap_int_temp idx, expr_int_bounds ae idx with
          | Some did, Some (iid, iir), Some (_, lo, _) =>
              if Z.leb 0 lo &&
                 match ae_get ae did with
                 | AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _ => true
                 | _ => false
                 end then
                flat_map (fun cp =>
                  if Z.eqb (cpe_dst cp) did && Z.eqb (cpe_idx cp) iid &&
                     int_repr_eqb (cpe_ir cp) iir && Z.eqb (cpe_extra cp) 0 &&
                     existsb (fun a =>
                       Z.eqb (bia_tmp a) tid && Z.eqb (bia_src a) (cpe_src cp) &&
                       Z.eqb (bia_idx a) iid && int_repr_eqb (bia_ir a) iir) (rb_bias rb)
                  then [mk_copy_prefix_ext did (cpe_src cp) iid iir (cpe_len cp) 1]
                  else nil) (rb_cps rb)
              else nil
          | _, _, _ => nil
          end
        else nil
    | _, _, _ => nil
    end in
  mk_rel_bundle
    (rb_rels rb) kept_cstrs kept_cbnds kept_cals
    (stepped_cps ++ kept_cps) kept_bias dbs.

(* Alloc transfer: fresh block is distinct from every previously existing pointer var in ae *)
Definition ptr_vars_in_env (ae : abs_env) : list Z :=
  flat_map (fun '(id, av) =>
    if Z.gtb id 0 then
      match av with
      | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVPtrOpt _ _ _ _ => [id]
      | _ => nil
      end
    else nil) ae.

Definition rel_transfer_alloc (ae : abs_env) (rb : rel_bundle) (var_id : Z) : rel_bundle :=
  let base := kill_rel_bundle var_id rb in
  let new_dbs :=
    flat_map (fun pid =>
      if negb (Z.eqb pid var_id) then [(var_id, pid)] else nil)
      (ptr_vars_in_env ae) in
  mk_rel_bundle
    (rb_rels base) (rb_cstrs base) (rb_cbnds base) (rb_cals base)
    (rb_cps base) (rb_bias base) (new_dbs ++ rb_dbs base).

(* ========================================================================= *)
(* 5. Entailment check `rel_bundle_le`                                       *)
(* ========================================================================= *)

Definition ptr_rel_entailed (ae1 : abs_env) (rels1 : list ptr_rel) (r2 : ptr_rel) : bool :=
  existsb (ptr_rel_eqb r2) rels1 ||
  match r2 with
  | PRRemGe p2 c2 v2 ir2 b2 =>
      existsb (fun r1 =>
        match r1 with
        | PRRemGe p1 c1 v1 ir1 b1 =>
            Z.eqb p1 p2 && Z.eqb c1 c2 && Z.eqb v1 v2 && int_repr_eqb ir1 ir2 && Z.leb b2 b1
        | _ => false
        end) rels1 ||
      (* Vacuous on AVNull *)
      (Z.gtb p2 0 && Z.gtb v2 0 &&
       match ae_get ae1 p2, av_bounds_for_repr ir2 (ae_get ae1 v2) with
       | AVNull, Some _ => true
       | _, _ => false
       end) ||
      (* Static rem covers `c2 * v2 + b2` *)
      (Z.gtb p2 0 && Z.gtb v2 0 && av_is_nonnull_ptr (ae_get ae1 p2) &&
       match av_bounds_for_repr ir2 (ae_get ae1 v2) with
       | Some (lo, hi) =>
           let ub := if Z.leb 0 c2 then c2 * hi + b2 else c2 * lo + b2 in
           Z.leb ub (av_static_rem (ae_get ae1 p2))
       | None => false
       end)
  | PRDiffLe l2 lir2 r2_ rir2 b2 =>
      (match direct_diff_ub rels1 l2 lir2 r2_ rir2 with
       | Some d1 => Z.leb d1 b2
       | None =>
           match trans_diff_ub_aux rels1 rels1 l2 lir2 r2_ rir2 with
           | Some d1 => Z.leb d1 b2
           | None => false
           end
       end) ||
      (Z.gtb l2 0 && Z.gtb r2_ 0 &&
       match av_bounds_for_repr lir2 (ae_get ae1 l2), av_bounds_for_repr rir2 (ae_get ae1 r2_) with
       | Some (_, h1), Some (l2_, _) =>
           (Z.eqb l2 r2_ && int_repr_eqb lir2 rir2 && Z.leb 0 b2) || Z.leb (h1 - l2_) b2
       | _, _ => false
       end)
  | _ => false
  end.

Definition copy_prefix_entailed (ae1 : abs_env) (rb1 : rel_bundle) (cp : copy_prefix_ext) : bool :=
  existsb (cpe_eqb cp) (rb_cps rb1) ||
  (Z.gtb (cpe_dst cp) 0 && Z.gtb (cpe_src cp) 0 && Z.gtb (cpe_idx cp) 0 && Z.ltb 0 (cpe_len cp) &&
   pair_distinct (rb_dbs rb1) (cpe_dst cp) (cpe_src cp) &&
   match ae_get ae1 (cpe_dst cp), ae_get ae1 (cpe_src cp),
         av_bounds_for_repr (cpe_ir cp) (ae_get ae1 (cpe_idx cp)) with
   | AVPtr _ 0 0 szd, (AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _), Some (_, hi) =>
       Z.leb (cpe_len cp) szd && Z.leb (hi + cpe_extra cp) 0
   | AVPtrBound 0 0 remd al, (AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _), Some (_, hi) =>
       Z.ltb 0 al && Z.leb (cpe_len cp) remd && Z.leb (hi + cpe_extra cp) 0
   | _, _, _ => false
   end).

Definition rel_bundle_le (ae1 : abs_env) (rb1 rb2 : rel_bundle) : bool :=
  forallb (ptr_rel_entailed ae1 (rb_rels rb1)) (rb_rels rb2) &&
  forallb (fun p => existsb (Z.eqb p) (rb_cstrs rb1)) (rb_cstrs rb2) &&
  forallb (fun '(p, bnd) => existsb (fun '(p1, b1) => Z.eqb p p1 && Z.leb b1 bnd) (rb_cbnds rb1)) (rb_cbnds rb2) &&
  forallb (fun a => existsb (cba_eqb a) (rb_cals rb1)) (rb_cals rb2) &&
  forallb (copy_prefix_entailed ae1 rb1) (rb_cps rb2) &&
  forallb (fun a => existsb (bia_eqb a) (rb_bias rb1)) (rb_bias rb2) &&
  forallb (fun '(a, b) => pair_distinct (rb_dbs rb1) a b) (rb_dbs rb2).

(* ========================================================================= *)
(* 6. Soundness proofs for entailment and transfer functions                 *)
(* ========================================================================= *)

Lemma direct_diff_ub_witness : forall bs le rels x xir y yir d,
  gamma_ptr_rels bs le rels ->
  direct_diff_ub rels x xir y yir = Some d ->
  x > 0 /\ y > 0 /\
  exists vx vy zx zy,
    Maps.PTree.get (pos_of_z x) le = Some vx /\
    Maps.PTree.get (pos_of_z y) le = Some vy /\
    eval_int_repr xir vx zx /\ eval_int_repr yir vy zy /\ zx - zy <= d.
Proof.
  intros bs le rels x xir y yir d Hgr. revert d.
  induction rels as [|r tl IH]; intros d Hdu; [simpl in Hdu; discriminate|].
  assert (Htl : gamma_ptr_rels bs le tl) by (intros r' Hin; apply Hgr; right; exact Hin).
  simpl in Hdu; destruct r as [|l lir r_ rir bnd | | |]; try (eapply IH; eassumption).
  destruct (Z.eqb l x && int_repr_eqb lir xir && Z.eqb r_ y && int_repr_eqb rir yir) eqn:Em;
    [|eapply IH; eassumption].
  repeat rewrite andb_true_iff in Em; destruct Em as [[[El Elir] Er] Erir].
  apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir;
  apply Z.eqb_eq in Er; apply int_repr_eqb_eq in Erir; subst.
  destruct (Hgr (PRDiffLe x xir y yir bnd) (or_introl eq_refl))
    as [Hx [Hy [vx [vy [zx [zy [Hpx [Hpy [Hex [Hey Hle]]]]]]]]]].
  destruct (direct_diff_ub tl x xir y yir) as [d0|] eqn:Etl; injection Hdu as <-.
  - pose proof (direct_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Htl Etl Hpx Hpy Hex Hey).
    repeat split; try assumption; exists vx, vy, zx, zy; repeat split; try assumption; lia.
  - repeat split; try assumption; exists vx, vy, zx, zy; repeat split; assumption.
Qed.

Lemma trans_diff_ub_witness : forall bs le all_rels scan x xir y yir d,
  gamma_ptr_rels bs le all_rels ->
  (forall r, In r scan -> In r all_rels) ->
  trans_diff_ub_aux all_rels scan x xir y yir = Some d ->
  x > 0 /\ y > 0 /\
  exists vx vy zx zy,
    Maps.PTree.get (pos_of_z x) le = Some vx /\
    Maps.PTree.get (pos_of_z y) le = Some vy /\
    eval_int_repr xir vx zx /\ eval_int_repr yir vy zy /\ zx - zy <= d.
Proof.
  intros bs le all_rels scan x xir y yir d Hgr. revert d.
  induction scan as [|r tl IH]; intros d Hsub Htu; [simpl in Htu; discriminate|].
  assert (Hsub_tl : forall r', In r' tl -> In r' all_rels) by (intros r' Hin; apply Hsub; right; exact Hin).
  simpl in Htu; destruct r as [|l lir m mir d1 | | |]; try (eapply IH; eassumption).
  destruct (Z.eqb l x && int_repr_eqb lir xir) eqn:Em; [|eapply IH; eassumption].
  apply andb_true_iff in Em; destruct Em as [El Elir].
  apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir; subst.
  destruct (direct_diff_ub all_rels m mir y yir) as [d2|] eqn:Ed2; [|eapply IH; eassumption].
  destruct (Hgr (PRDiffLe x xir m mir d1) (Hsub _ (or_introl eq_refl)))
    as [Hx [_ [vx [vm [zx [zm [Hpx [Hpm [Hex [Hem Hle1]]]]]]]]]].
  destruct (direct_diff_ub_witness bs le all_rels m mir y yir d2 Hgr Ed2)
    as [_ [Hy [vm' [vy [zm' [zy [Hpm' [Hpy [Hem' [Hey Hle2]]]]]]]]]].
  rewrite Hpm in Hpm'; injection Hpm' as <-.
  assert (zm = zm') by (eapply eval_int_repr_det; eassumption); subst zm'.
  destruct (trans_diff_ub_aux all_rels tl x xir y yir) as [d0|] eqn:Etl; injection Htu as <-.
  - pose proof (trans_diff_ub_aux_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Hgr Hsub_tl Etl Hpx Hpy Hex Hey).
    repeat split; try assumption; exists vx, vy, zx, zy; repeat split; try assumption; lia.
  - repeat split; try assumption; exists vx, vy, zx, zy; repeat split; try assumption; lia.
Qed.

Theorem ptr_rel_entailed_sound : forall mb bs ae1 rels1 le r2,
  gamma_env mb bs ae1 le ->
  gamma_ptr_rels bs le rels1 ->
  ptr_rel_entailed ae1 rels1 r2 = true ->
  gamma_ptr_rel bs le r2.
Proof.
  intros mb bs ae1 rels1 le r2 Hge Hgr Hent.
  unfold ptr_rel_entailed in Hent.
  apply orb_true_iff in Hent; destruct Hent as [Hex | Hcase].
  - apply existsb_exists in Hex; destruct Hex as [r1 [Hin Heq]].
    apply ptr_rel_eqb_eq in Heq; subst r1; exact (Hgr r2 Hin).
  - destruct r2 as [p2 c2 v2 ir2 b2 | l2 lir2 r2_ rir2 b2 | | |]; try discriminate.
    + apply orb_true_iff in Hcase; destruct Hcase as [H12 | H3].
      * apply orb_true_iff in H12; destruct H12 as [H1 | H2].
        -- apply existsb_exists in H1; destruct H1 as [r1 [Hin Hc]].
           destruct r1 as [p1 c1 v1 ir1 b1 | | | |]; try discriminate.
           repeat rewrite andb_true_iff in Hc; destruct Hc as [[[[Ep Ec] Ev] Eir] Eb].
           apply Z.eqb_eq in Ep; apply Z.eqb_eq in Ec; apply Z.eqb_eq in Ev;
           apply int_repr_eqb_eq in Eir; apply Z.leb_le in Eb; subst.
           destruct (Hgr _ Hin) as [Hp [Hv [vp [vv [zv [Hptp [Hptv [Hev Hdisj]]]]]]]].
           repeat split; try assumption; exists vp, vv, zv; repeat split; try assumption.
           destruct Hdisj as [-> | [b [ofs [-> [Hle Hrem]]]]]; [left; reflexivity|].
           right; exists b, ofs; repeat split; lia.
        -- repeat rewrite andb_true_iff in H2; destruct H2 as [[Hp Hv] Hmat].
           apply Z.gtb_gt in Hp; apply Z.gtb_gt in Hv.
           destruct (ae_get ae1 p2) eqn:Eap; try discriminate.
           destruct (av_bounds_for_repr ir2 (ae_get ae1 v2)) as [[lo hi]|] eqn:Ebv; try discriminate.
           destruct (Hge p2 Hp ltac:(rewrite Eap; discriminate)) as [vp [Hptp Hgvp]]; rewrite Eap in Hgvp; simpl in Hgvp.
           assert (Hntv : ae_get ae1 v2 <> AVTop) by (intro Ht; rewrite Ht in Ebv; destruct ir2; discriminate).
           destruct (Hge v2 Hv Hntv) as [vv [Hptv Hgvv]].
           destruct (av_bounds_for_repr_sound mb bs ir2 _ vv lo hi Ebv Hgvv) as [zv [Hev _]].
           repeat split; try assumption; exists vp, vv, zv; repeat split; try assumption; left; exact Hgvp.
      * repeat rewrite andb_true_iff in H3; destruct H3 as [[[Hp Hv] Hnn] Hmat].
        apply Z.gtb_gt in Hp; apply Z.gtb_gt in Hv.
        destruct (av_bounds_for_repr ir2 (ae_get ae1 v2)) as [[lo hi]|] eqn:Ebv; [|discriminate].
        apply Z.leb_le in Hmat.
        assert (Hntp : ae_get ae1 p2 <> AVTop) by (intro Ht; rewrite Ht in Hnn; discriminate).
        assert (Hntv : ae_get ae1 v2 <> AVTop) by (intro Ht; rewrite Ht in Ebv; destruct ir2; discriminate).
        destruct (Hge p2 Hp Hntp) as [vp [Hptp Hgvp]].
        destruct (Hge v2 Hv Hntv) as [vv [Hptv Hgvv]].
        destruct (av_is_nonnull_ptr_sound mb bs _ vp Hnn Hgvp) as [b [ofs [Hvpeq [H0 [Hle _]]]]]; subst vp.
        destruct (av_bounds_for_repr_sound mb bs ir2 _ vv lo hi Ebv Hgvv) as [zv [Hev Hrng]].
        assert (Hsrem : Ptrofs.unsigned ofs + av_static_rem (ae_get ae1 p2) <= bs b).
        { destruct (Z.gtb (av_static_rem (ae_get ae1 p2)) 0) eqn:Hpos.
          - apply Z.gtb_gt in Hpos; eapply av_static_rem_pos_sound; eassumption.
          - rewrite Z.gtb_ltb in Hpos; apply Z.ltb_ge in Hpos.
            assert (0 <= av_static_rem (ae_get ae1 p2)).
            { destruct (ae_get ae1 p2); simpl in *; try lia;
              repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; try lia;
              repeat rewrite andb_true_iff in *;
              repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end; lia. }
            lia. }
        repeat split; try assumption; exists (Vptr b ofs), vv, zv; repeat split; try assumption.
        right; exists b, ofs; repeat split; try assumption.
        destruct (Z.leb 0 c2) eqn:Ec; [apply Z.leb_le in Ec | apply Z.leb_gt in Ec]; nia.
    + apply orb_true_iff in Hcase; destruct Hcase as [Hd | Hitv].
      * destruct (direct_diff_ub rels1 l2 lir2 r2_ rir2) as [d1|] eqn:E1.
        -- apply Z.leb_le in Hd.
           destruct (direct_diff_ub_witness bs le rels1 l2 lir2 r2_ rir2 d1 Hgr E1)
             as [Hl [Hr [vx [vy [zx [zy [Hp1 [Hp2 [He1 [He2 Hle]]]]]]]]]].
           repeat split; try assumption; exists vx, vy, zx, zy; repeat split; try assumption; lia.
        -- destruct (trans_diff_ub_aux rels1 rels1 l2 lir2 r2_ rir2) as [d1|] eqn:E2; [|discriminate].
           apply Z.leb_le in Hd.
           destruct (trans_diff_ub_witness bs le rels1 rels1 l2 lir2 r2_ rir2 d1 Hgr (fun _ h => h) E2)
             as [Hl [Hr [vx [vy [zx [zy [Hp1 [Hp2 [He1 [He2 Hle]]]]]]]]]].
           repeat split; try assumption; exists vx, vy, zx, zy; repeat split; try assumption; lia.
      * repeat rewrite andb_true_iff in Hitv; destruct Hitv as [[Hl Hr] Hmat].
        apply Z.gtb_gt in Hl; apply Z.gtb_gt in Hr.
        destruct (av_bounds_for_repr lir2 (ae_get ae1 l2)) as [[l1 h1]|] eqn:Eb1; [|discriminate].
        destruct (av_bounds_for_repr rir2 (ae_get ae1 r2_)) as [[l2_ h2_]|] eqn:Eb2; [|discriminate].
        assert (Hnt1 : ae_get ae1 l2 <> AVTop) by (intro Ht; rewrite Ht in Eb1; destruct lir2; discriminate).
        assert (Hnt2 : ae_get ae1 r2_ <> AVTop) by (intro Ht; rewrite Ht in Eb2; destruct rir2; discriminate).
        destruct (Hge l2 Hl Hnt1) as [v1 [Hp1 Hg1]].
        destruct (Hge r2_ Hr Hnt2) as [v2 [Hp2 Hg2]].
        destruct (av_bounds_for_repr_sound mb bs lir2 _ v1 l1 h1 Eb1 Hg1) as [z1 [He1 Hr1]].
        destruct (av_bounds_for_repr_sound mb bs rir2 _ v2 l2_ h2_ Eb2 Hg2) as [z2 [He2 Hr2]].
        apply orb_true_iff in Hmat; destruct Hmat as [Heqv | Hle].
        -- repeat rewrite andb_true_iff in Heqv; destruct Heqv as [[El Eir] Hb0].
           apply Z.eqb_eq in El; apply int_repr_eqb_eq in Eir; apply Z.leb_le in Hb0; subst.
           rewrite Hp1 in Hp2; injection Hp2 as <-.
           assert (z1 = z2) by (eapply eval_int_repr_det; eassumption); subst z2.
           repeat split; try assumption; exists v1, v1, z1, z1; repeat split; try assumption; lia.
        -- apply Z.leb_le in Hle.
           repeat split; try assumption; exists v1, v2, z1, z2; repeat split; try assumption; lia.
Qed.

Theorem rel_bundle_le_sound : forall mb bs ae1 rb1 rb2 le m,
  gamma_env mb bs ae1 le ->
  gamma_rel_bundle bs le m rb1 ->
  rel_bundle_le ae1 rb1 rb2 = true ->
  gamma_rel_bundle bs le m rb2.
Proof.
  intros mb bs ae1 rb1 rb2 le m Hge [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]] Hle.
  unfold rel_bundle_le in Hle.
  repeat rewrite andb_true_iff in Hle.
  destruct Hle as [[[[[[H1 H2] H3] H4] H5] H6] H7].
  rewrite forallb_forall in H1, H2, H3, H4, H5, H6, H7.
  unfold gamma_rel_bundle. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros r Hin; eapply ptr_rel_entailed_sound; [exact Hge | exact Hr | exact (H1 r Hin)].
  - intros p Hin; specialize (H2 p Hin); apply existsb_exists in H2;
    destruct H2 as [p1 [Hin1 Heq]]; apply Z.eqb_eq in Heq; subst p1; exact (Hc p Hin1).
  - intros p bnd Hin; specialize (H3 (p, bnd) Hin); apply existsb_exists in H3;
    destruct H3 as [[p1 b1] [Hin1 Hc1]]; apply andb_true_iff in Hc1; destruct Hc1 as [Ep Hb].
    apply Z.eqb_eq in Ep; apply Z.leb_le in Hb; subst p1.
    destruct (Hcb p b1 Hin1) as [Hp [Hb1 [b [Hpt [Hbm [k [Hk [Hkb Hld]]]]]]]].
    repeat split; try lia; exists b; repeat split; try assumption; exists k; repeat split; try lia; assumption.
  - intros a Hin; specialize (H4 a Hin); apply existsb_exists in H4;
    destruct H4 as [a1 [Hin1 Heq]]; apply cba_eqb_eq in Heq; subst a1; exact (Hca a Hin1).
  - intros cp Hin; specialize (H5 cp Hin); unfold copy_prefix_entailed in H5.
    apply orb_true_iff in H5; destruct H5 as [Hex | Hvac].
    + apply existsb_exists in Hex; destruct Hex as [cp1 [Hin1 Heq]];
      apply cpe_eqb_eq in Heq; subst cp1; exact (Hcp cp Hin1).
    + repeat rewrite andb_true_iff in Hvac; destruct Hvac as [[[[[Hd Hs] Hi] Hl] Hpd] Hmat].
      apply Z.gtb_gt in Hd; apply Z.gtb_gt in Hs; apply Z.gtb_gt in Hi; apply Z.ltb_lt in Hl.
      destruct (ae_get ae1 (cpe_dst cp)) eqn:Ead; try discriminate;
        try (destruct off_lo; try discriminate; destruct off_hi; try discriminate);
        destruct (ae_get ae1 (cpe_src cp)) eqn:Eas; try discriminate;
        try (destruct off_lo; try discriminate; destruct off_hi; try discriminate);
        destruct (av_bounds_for_repr (cpe_ir cp) (ae_get ae1 (cpe_idx cp))) as [[lo hi]|] eqn:Ebi; try discriminate;
        repeat rewrite andb_true_iff in Hmat;
        repeat match goal with H : _ /\ _ |- _ => destruct H end;
        repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
        repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end;
        assert (Hnti : ae_get ae1 (cpe_idx cp) <> AVTop) by (intro Ht; rewrite Ht in Ebi; destruct (cpe_ir cp); discriminate);
        destruct (Hge (cpe_dst cp) Hd ltac:(rewrite Ead; discriminate)) as [vd [Hptd Hgvd]]; rewrite Ead in Hgvd;
        destruct (Hge (cpe_src cp) Hs ltac:(rewrite Eas; discriminate)) as [vs [Hpts Hgvs]]; rewrite Eas in Hgvs;
        destruct (Hge (cpe_idx cp) Hi Hnti) as [vi [Hpti Hgvi]];
        destruct (av_bounds_for_repr_sound mb bs (cpe_ir cp) _ vi lo hi Ebi Hgvi) as [zi [Hevi Hrngi]];
        cbn [gamma_val] in Hgvd, Hgvs;
        (repeat match goal with
         | H : exists _, _ |- _ => destruct H
         | H : _ /\ _ |- _ => destruct H
         end); subst;
        lazymatch goal with
        | Hptd0 : Maps.PTree.get (pos_of_z (cpe_dst cp)) le = Some (Vptr ?bd ?o1),
          Hpts0 : Maps.PTree.get (pos_of_z (cpe_src cp)) le = Some (Vptr ?bsrc ?o2) |- _ =>
            assert (Eo1 : o1 = Ptrofs.zero) by (rewrite <- (Ptrofs.repr_unsigned o1); replace (Ptrofs.unsigned o1) with 0 by lia; reflexivity);
            assert (Eo2 : o2 = Ptrofs.zero) by (rewrite <- (Ptrofs.repr_unsigned o2); replace (Ptrofs.unsigned o2) with 0 by lia; reflexivity);
            subst o1 o2;
            pose proof (pair_distinct_sound le (rb_dbs rb1) (cpe_dst cp) (cpe_src cp) _ _ _ _ Hdb Hpd Hptd0 Hpts0) as Hneq;
            unfold gamma_copy_prefix_ext; repeat split; try lia; exists bd, bsrc, vi, zi; repeat split; try assumption; try (change (Ptrofs.unsigned Ptrofs.zero) with 0 in *; lia); intros j Hj; lia
        end.
  - intros a Hin; specialize (H6 a Hin); apply existsb_exists in H6;
    destruct H6 as [a1 [Hin1 Heq]]; apply bia_eqb_eq in Heq; subst a1; exact (Hbi a Hin1).
  - intros p1 p2 Hin; specialize (H7 (p1, p2) Hin).
    unfold pair_distinct in H7; apply existsb_exists in H7; destruct H7 as [[a b] [Hin1 Hc1]].
    destruct (Hdb a b Hin1) as [Ha [Hb Hneq]].
    apply orb_true_iff in Hc1; destruct Hc1 as [Hc1 | Hc1];
      apply andb_true_iff in Hc1; destruct Hc1 as [Ea Eb];
      apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; subst;
      repeat split; try assumption; intros b1 o1 b2 o2 Hpt1 Hpt2;
      intro Heq; subst; eapply Hneq; eauto.
Qed.

Lemma const_int_of_expr_sound : forall ge e le m expr ir k v,
  const_int_of_expr expr = Some (ir, k) ->
  Clight.eval_expr ge e le m (to_clight_expr expr) v ->
  eval_int_repr ir v k.
Proof.
  intros ge e le m expr ir k v Hc Hev.
  destruct expr; simpl in Hc; try discriminate;
    destruct ty as [|sz sg vol|sg vol| | | | | |]; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
    destruct (_ && _) eqn:Hrg; try discriminate;
    apply andb_true_iff in Hrg; destruct Hrg as [H1 H2];
    apply Z.leb_le in H1; apply Z.leb_le in H2;
    injection Hc as <- <-;
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
    unfold eval_int_repr;
    first [ rewrite Int.signed_repr | rewrite Int.unsigned_repr | rewrite Int64.signed_repr | rewrite Int64.unsigned_repr ];
    try reflexivity;
    unfold i32_min, i32_max, u32_max, i64_min, i64_max, u64_max,
           Int.min_signed, Int.max_signed, Int.max_unsigned, Int.half_modulus, Int.modulus,
           Int64.min_signed, Int64.max_signed, Int64.max_unsigned, Int64.half_modulus, Int64.modulus,
           two_power_nat in *; simpl in *; lia.
Qed.

Lemma eval_binop_int_exact : forall ge op ty ir v1 v2 z1 z2 v m,
  btype_int_repr ty = Some ir ->
  (op = BAdd \/ op = BSub) ->
  eval_int_repr ir v1 z1 ->
  eval_int_repr ir v2 z2 ->
  (match ir with
   | IRI32 => i32_min <= (match op with BAdd => z1 + z2 | _ => z1 - z2 end) <= i32_max
   | IRU32 => 0 <= (match op with BAdd => z1 + z2 | _ => z1 - z2 end) <= u32_max
   | IRI64 => i64_min <= (match op with BAdd => z1 + z2 | _ => z1 - z2 end) <= i64_max
   | IRU64 => 0 <= (match op with BAdd => z1 + z2 | _ => z1 - z2 end) <= u64_max
   end) ->
  Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype ty) v2 (to_ctype ty) m = Some v ->
  eval_int_repr ir v (match op with BAdd => z1 + z2 | _ => z1 - z2 end).
Proof.
  intros ge op ty ir v1 v2 z1 z2 v m Hbt Hop He1 He2 Hrng Hsem.
  destruct Hop as [-> | ->];
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in Hbt; try discriminate;
    [ destruct sz, sg, vol; try discriminate; injection Hbt as <-;
      destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in He1, He2; try contradiction; subst z1 z2;
      cbn [to_clight_binop to_ctype to_intsize to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.sem_sub Cop.classify_add Cop.classify_sub
           Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
      injection Hsem as <-; simpl;
      first [ rewrite Int.add_signed, Int.signed_repr
            | unfold Int.add; rewrite Int.unsigned_repr ];
      try reflexivity;
      unfold i32_min, i32_max, u32_max, Int.min_signed, Int.max_signed, Int.max_unsigned,
             Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia
    | destruct sg, vol; try discriminate; injection Hbt as <-;
      destruct v1 as [| |n1| | |]; destruct v2 as [| |n2| | |]; simpl in He1, He2; try contradiction; subst z1 z2;
      cbn [to_clight_binop to_ctype to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.sem_sub Cop.classify_add Cop.classify_sub
           Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
      injection Hsem as <-; simpl;
      first [ rewrite Int64.add_signed, Int64.signed_repr
            | unfold Int64.add; rewrite Int64.unsigned_repr ];
      try reflexivity;
      unfold i64_min, i64_max, u64_max, Int64.min_signed, Int64.max_signed, Int64.max_unsigned,
             Int64.half_modulus, Int64.modulus, two_power_nat in *; simpl in *; lia
    | destruct sz, sg, vol; try discriminate; injection Hbt as <-;
      destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in He1, He2; try contradiction; subst z1 z2;
      cbn [to_clight_binop to_ctype to_intsize to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.sem_sub Cop.classify_add Cop.classify_sub
           Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
      injection Hsem as <-; simpl;
      first [ rewrite Int.sub_signed, Int.signed_repr
            | unfold Int.sub; rewrite Int.unsigned_repr ];
      try reflexivity;
      unfold i32_min, i32_max, u32_max, Int.min_signed, Int.max_signed, Int.max_unsigned,
             Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia
    | destruct sg, vol; try discriminate; injection Hbt as <-;
      destruct v1 as [| |n1| | |]; destruct v2 as [| |n2| | |]; simpl in He1, He2; try contradiction; subst z1 z2;
      cbn [to_clight_binop to_ctype to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_add Cop.sem_sub Cop.classify_add Cop.classify_sub
           Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast
           Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
      injection Hsem as <-; simpl;
      first [ rewrite Int64.sub_signed, Int64.signed_repr
            | unfold Int64.sub; rewrite Int64.unsigned_repr ];
      try reflexivity;
      unfold i64_min, i64_max, u64_max, Int64.min_signed, Int64.max_signed, Int64.max_unsigned,
             Int64.half_modulus, Int64.modulus, two_power_nat in *; simpl in *; lia ].
Qed.

Lemma eval_sub_u_dec1 : forall ge ty ir v1 v2 v m,
  btype_int_repr ty = Some ir ->
  (ir = IRU32 \/ ir = IRU64) ->
  eval_int_repr ir v2 1 ->
  (exists z1, eval_int_repr ir v1 z1) ->
  Cop.sem_binary_operation ge Cop.Osub v1 (to_ctype ty) v2 (to_ctype ty) m = Some v ->
  exists z1 z', eval_int_repr ir v1 z1 /\ eval_int_repr ir v z' /\ (z1 > 0 -> z' = z1 - 1).
Proof.
  intros ge ty ir v1 v2 v m Hbt Hir He2 [z1 He1] Hsem.
  destruct Hir as [-> | ->].
  - destruct ty as [|sz sg vol|sg0 vol0| | | | | |]; simpl in Hbt; try discriminate; try (destruct sg0, vol0; discriminate);
      destruct sz, sg, vol; try discriminate; destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in He1, He2; try contradiction;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem; injection Hsem as <-;
      (exists (Int.unsigned n1), (Int.unsigned (Int.sub n1 n2)); split; [reflexivity | split; [reflexivity |
        intro Hgt; unfold Int.sub; rewrite <- He2, Int.unsigned_repr by (pose proof (Int.unsigned_range n1); unfold Int.max_unsigned, Int.modulus, two_power_nat in *; simpl in *; lia); reflexivity]]).
  - destruct ty as [|sz0 sg0 vol0|sg vol| | | | | |]; simpl in Hbt; try discriminate; try (destruct sg0, vol0; discriminate);
      destruct sg, vol; try discriminate; destruct v1 as [| |n1| | |]; destruct v2 as [| |n2| | |]; simpl in He1, He2; try contradiction;
      cbn [to_ctype to_signedness to_attr] in Hsem;
      cbv [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
      change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem; injection Hsem as <-;
      (exists (Int64.unsigned n1), (Int64.unsigned (Int64.sub n1 n2)); split; [reflexivity | split; [reflexivity |
        intro Hgt; unfold Int64.sub; rewrite <- He2, Int64.unsigned_repr by (pose proof (Int64.unsigned_range n1); unfold Int64.max_unsigned, Int64.modulus, two_power_nat in *; simpl in *; lia); reflexivity]]).
Qed.

(* Helper: soundness of copy_rels_for_var & copy_dbs_for_var *)
Lemma copy_rels_for_var_sound : forall bs le rels dst src v,
  dst > 0 -> src > 0 -> dst <> src ->
  Maps.PTree.get (pos_of_z src) le = Some v ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) v le) rels ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) v le) (copy_rels_for_var dst src rels).
Proof.
  intros bs le rels dst src v Hdst Hsrc Hneq Hpts Hgr r Hin.
  unfold copy_rels_for_var in Hin; apply in_flat_map in Hin; destruct Hin as [r0 [Hin0 Hinr]].
  assert (Hget_dst : Maps.PTree.get (pos_of_z dst) (Maps.PTree.set (pos_of_z dst) v le) = Some v)
    by apply Maps.PTree.gss.
  assert (Hget_src : Maps.PTree.get (pos_of_z src) (Maps.PTree.set (pos_of_z dst) v le) = Some v)
    by (rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpts).
  specialize (Hgr r0 Hin0).
  destruct r0; simpl in Hinr, Hgr; try contradiction.
  - apply in_app_iff in Hinr; destruct Hinr as [H1 | H2].
    + destruct (Z.eqb ptr_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst ptr_id.
      destruct H1 as [<- | []]; destruct Hgr as [_ [Hv [vp [vv [zv [Hp1 [Hp2 [Hev Hd]]]]]]]].
      rewrite Hget_src in Hp1; injection Hp1 as <-.
      repeat split; try assumption; exists v, vv, zv; repeat split; assumption.
    + destruct (Z.eqb var_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst var_id.
      destruct H2 as [<- | []]; destruct Hgr as [Hp [_ [vp [vv [zv [Hp1 [Hp2 [Hev Hd]]]]]]]].
      rewrite Hget_src in Hp2; injection Hp2 as <-.
      repeat split; try assumption; exists vp, v, zv; repeat split; assumption.
  - apply in_app_iff in Hinr; destruct Hinr as [H1 | H2].
    + destruct (Z.eqb lhs_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst lhs_id.
      destruct H1 as [<- | []]; destruct Hgr as [_ [Hr [vl [vr [zl [zr [Hp1 [Hp2 [He1 [He2 Hle]]]]]]]]]].
      rewrite Hget_src in Hp1; injection Hp1 as <-.
      repeat split; try assumption; exists v, vr, zl, zr; repeat split; assumption.
    + destruct (Z.eqb rhs_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst rhs_id.
      destruct H2 as [<- | []]; destruct Hgr as [Hl [_ [vl [vr [zl [zr [Hp1 [Hp2 [He1 [He2 Hle]]]]]]]]]].
      rewrite Hget_src in Hp2; injection Hp2 as <-.
      repeat split; try assumption; exists vl, v, zl, zr; repeat split; assumption.
  - destruct (Z.eqb dst_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst dst_id.
    destruct Hinr as [<- | []]; destruct Hgr as [_ [Ha [Hb [vd [va [vb [zd [za [zb [Hp1 [Hp2 [Hp3 [He1 [He2 [He3 Heq]]]]]]]]]]]]]]].
    rewrite Hget_src in Hp1; injection Hp1 as <-.
    repeat split; try assumption; exists v, va, vb, zd, za, zb; repeat split; assumption.
  - destruct (Z.eqb dst_id src) eqn:E; [|contradiction]; apply Z.eqb_eq in E; subst dst_id.
    destruct Hinr as [<- | []]; destruct Hgr as [_ [Ha [Hb [vd [va [vb [zd [za [zb [Hp1 [Hp2 [Hp3 [He1 [He2 [He3 Heq]]]]]]]]]]]]]]].
    rewrite Hget_src in Hp1; injection Hp1 as <-.
    repeat split; try assumption; exists v, va, vb, zd, za, zb; repeat split; assumption.
Qed.

Lemma copy_dbs_same_block_sound : forall le dbs dst src b o1 o2,
  dst > 0 -> src > 0 ->
  Maps.PTree.get (pos_of_z src) le = Some (Vptr b o1) ->
  gamma_distinct_bases (Maps.PTree.set (pos_of_z dst) (Vptr b o2) le) dbs ->
  (forall a b_, In (a, b_) dbs -> a <> dst /\ b_ <> dst) ->
  gamma_distinct_bases (Maps.PTree.set (pos_of_z dst) (Vptr b o2) le) (copy_dbs_for_var dst src dbs).
Proof.
  intros le dbs dst src b o1 o2 Hdst Hsrc Hpts Hdb Hnd p1 p2 Hin.
  unfold copy_dbs_for_var in Hin; apply in_flat_map in Hin; destruct Hin as [[a b_] [Hin0 Hc]].
  destruct (Hdb a b_ Hin0) as [Ha [Hb Hneq]].
  destruct (Hnd a b_ Hin0) as [Hna Hnb].
  destruct (Z.eqb a src) eqn:Ea.
  - apply Z.eqb_eq in Ea; subst a. destruct Hc as [Heq | []]; injection Heq as <- <-.
    repeat split; try assumption; intros b1 oo1 b2 oo2 Hp1 Hp2.
    rewrite Maps.PTree.gss in Hp1; injection Hp1 as <- _.
    assert (Hps : Maps.PTree.get (pos_of_z src) (Maps.PTree.set (pos_of_z dst) (Vptr b o2) le) = Some (Vptr b o1)).
    { rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpts. }
    eapply Hneq; [exact Hps | exact Hp2].
  - destruct (Z.eqb b_ src) eqn:Eb; [|contradiction].
    apply Z.eqb_eq in Eb; subst b_. destruct Hc as [Heq | []]; injection Heq as <- <-.
    repeat split; try assumption; intros b1 oo1 b2 oo2 Hp1 Hp2.
    rewrite Maps.PTree.gss in Hp2; injection Hp2 as <- _.
    assert (Hps : Maps.PTree.get (pos_of_z src) (Maps.PTree.set (pos_of_z dst) (Vptr b o2) le) = Some (Vptr b o1)).
    { rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpts. }
    eapply Hneq; [exact Hp1 | exact Hps].
Qed.

Lemma rel_transfer_branch_bool_sound : forall mb bs ae_post rb le m,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae_post le ->
  gamma_rel_bundle bs le m rb ->
  gamma_rel_bundle bs le m (rel_transfer_branch_bool ae_post rb).
Proof.
  intros mb bs ae_post rb le m Hmok Hge [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
  unfold rel_transfer_branch_bool, gamma_rel_bundle;
  split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
  - intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hdec | Hold]; [|exact (Hr r Hold)].
    unfold resolve_dec_of_rels in Hdec; apply in_flat_map in Hdec; destruct Hdec as [r1 [Hin1 Hrest]].
    destruct r1 as [| | | |n o ir]; try contradiction.
    destruct (av_bounds_for_repr ir (ae_get ae_post o)) as [[lo hi]|] eqn:Ebo; [|contradiction].
    destruct (Z.ltb 0 lo) eqn:Hlo; [|contradiction]; apply Z.ltb_lt in Hlo.
    apply in_flat_map in Hrest; destruct Hrest as [r2 [Hin2 Hemit]].
    destruct r2 as [p c v vir b | | | |]; try contradiction.
    destruct (Z.eqb v o && int_repr_eqb vir ir && Z.leb 0 c) eqn:Em; [|contradiction].
    repeat rewrite andb_true_iff in Em; destruct Em as [[Ev Eir] Hc0].
    apply Z.eqb_eq in Ev; apply int_repr_eqb_eq in Eir; apply Z.leb_le in Hc0; subst v vir.
    destruct Hemit as [<- | []].
    destruct (Hr _ Hin1) as [Hn [Ho [_ [vn [vo [zn [zo [Hpn [Hpo [Hen [Heo Himp]]]]]]]]]]].
    destruct (Hr _ Hin2) as [Hp [_ [vp [vo' [zo' [Hpp [Hpo' [Heo' Hdisj]]]]]]]].
    rewrite Hpo in Hpo'; injection Hpo' as <-.
    assert (zo = zo') by (eapply eval_int_repr_det; eassumption); subst zo'.
    assert (Hnto : ae_get ae_post o <> AVTop) by (intro Ht; rewrite Ht in Ebo; destruct ir; discriminate).
    destruct (Hge o Ho Hnto) as [vo'' [Hpo'' Hgvo]].
    rewrite Hpo in Hpo''; injection Hpo'' as <-.
    destruct (av_bounds_for_repr_sound mb bs ir _ vo lo hi Ebo Hgvo) as [zo'' [Heo'' Hrng]].
    assert (zo = zo'') by (eapply eval_int_repr_det; eassumption); subst zo''.
    assert (Hzn : zn = zo - 1) by (apply Himp; lia).
    repeat split; try assumption; exists vp, vn, zn; repeat split; try assumption.
    destruct Hdisj as [-> | [bl [ofs [-> [Hle Hrem]]]]]; [left; reflexivity|].
    right; exists bl, ofs; repeat split; [exact Hle | nia].
  - intros pid Hin; apply in_app_iff in Hin; destruct Hin as [Hprom | Hold]; [|exact (Hc pid Hold)].
    unfold promote_copy_cstrs in Hprom; apply in_flat_map in Hprom; destruct Hprom as [cp [Hincp Hemit]].
    destruct (av_bounds_for_repr (cpe_ir cp) (ae_get ae_post (cpe_idx cp))) as [[lo hi]|] eqn:Ebi; [|contradiction].
    destruct (Z.leb (cpe_len cp) (lo + cpe_extra cp) &&
              existsb (fun '(p, bnd) => Z.eqb p (cpe_src cp) && Z.leb bnd (cpe_len cp)) (rb_cbnds rb)) eqn:Em;
      [|contradiction].
    apply andb_true_iff in Em; destruct Em as [Hlen Hex].
    apply Z.leb_le in Hlen; apply existsb_exists in Hex; destruct Hex as [[ps bnd] [Hinb Hc1]].
    apply andb_true_iff in Hc1; destruct Hc1 as [Eps Hbnd]; apply Z.eqb_eq in Eps; apply Z.leb_le in Hbnd; subst ps.
    destruct Hemit as [<- | []].
    destruct (Hcp cp Hincp) as [Hd [Hs [Hi [Hl [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [_ [Hdl Hcopy]]]]]]]]]]]]]].
    destruct (Hcb _ _ Hinb) as [_ [_ [bsrc' [Hps' [_ [k [Hk [Hkb Hld]]]]]]]].
    rewrite Hps in Hps'; injection Hps' as <-.
    assert (Hnti : ae_get ae_post (cpe_idx cp) <> AVTop) by (intro Ht; rewrite Ht in Ebi; destruct (cpe_ir cp); discriminate).
    destruct (Hge (cpe_idx cp) Hi Hnti) as [vi' [Hpi' Hgvi]].
    rewrite Hpi in Hpi'; injection Hpi' as <-.
    destruct (av_bounds_for_repr_sound mb bs (cpe_ir cp) _ vi lo hi Ebi Hgvi) as [zi' [Hevi' Hrng]].
    assert (zi = zi') by (eapply eval_int_repr_det; eassumption); subst zi'.
    split; [exact Hd|]; exists bd, Ptrofs.zero; split; [exact Hpd|].
    change (Ptrofs.unsigned Ptrofs.zero) with 0.
    destruct Hmok as [Hbsmax Hperm].
    unfold cstr_nul_terminated; repeat split; try lia; try apply Hbsmax.
    exists k; split; [lia | split].
    + intros j0 Hj0; split; [|apply Z.divide_1_l].
      intros o Ho; simpl in Ho; eapply Mem.perm_implies; [apply Hperm; lia | constructor].
    + rewrite Hcopy by lia; exact Hld.
Qed.

Theorem rel_transfer_branch_cmp_sound : forall ge e le m mb bs ae_post rb op lhs rhs v1 v2 vb,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae_post le ->
  gamma_rel_bundle bs le m rb ->
  is_cmp_binop op = true ->
  Clight.eval_expr ge e le m (to_clight_expr lhs) v1 ->
  Clight.eval_expr ge e le m (to_clight_expr rhs) v2 ->
  Cop.sem_binary_operation ge (to_clight_binop op)
    v1 (to_ctype (clight_typeof lhs)) v2 (to_ctype (clight_typeof rhs)) m = Some vb ->
  Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) m = Some true ->
  gamma_rel_bundle bs le m (rel_transfer_branch_cmp ae_post rb op lhs rhs).
Proof.
  intros ge e le m mb bs ae_post rb op lhs rhs v1 v2 vb Hmok Hge Hrb Hop Hev1 Hev2 Hsem Hbv.
  pose proof (rel_transfer_branch_bool_sound mb bs ae_post rb le m Hmok Hge Hrb)
    as [Hr' [Hc' [Hcb' [Hca' [Hcp' [Hbi' Hdb']]]]]].
  unfold rel_transfer_branch_cmp, gamma_rel_bundle;
  split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
  intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hrest]; [|exact (Hr' r Hrest)].
  assert (Hci_bt : forall e0 ir0 k0, const_int_of_expr e0 = Some (ir0, k0) -> btype_wide_int_repr (clight_typeof e0) = Some ir0).
  { intros e0 ir0 k0 E0; destruct e0; simpl in E0; try discriminate;
      destruct ty as [|sz0 sg0 vol0|sg0 vol0| | | | | |]; try discriminate;
      try (destruct sz0, sg0, vol0; try discriminate); try (destruct sg0, vol0; try discriminate);
      destruct (_ && _); try discriminate; injection E0 as <- _; reflexivity. }
  assert (Hcmp_wide : forall ty1 ty2 ir v1' v2' z1 z2,
    btype_wide_int_repr ty1 = Some ir -> btype_wide_int_repr ty2 = Some ir ->
    eval_int_repr ir v1' z1 -> eval_int_repr ir v2' z2 ->
    Cop.sem_binary_operation ge (to_clight_binop op) v1' (to_ctype ty1) v2' (to_ctype ty2) m = Some vb ->
    match op with
    | BLt => z1 < z2 | BLe => z1 <= z2 | BGt => z1 > z2 | BGe => z1 >= z2 | BEq => z1 = z2 | _ => True
    end).
  { intros ty1 ty2 ir v1' v2' z1 z2 Eir1 Eir2 He1 He2 Hsem'.
    destruct ty1 as [|sz1 sg1 vol1|sg1 vol1| | | | | |]; simpl in Eir1; try discriminate;
    try (destruct sz1, sg1, vol1; try discriminate); try (destruct sg1, vol1; try discriminate);
    destruct ty2 as [|sz2 sg2 vol2|sg2 vol2| | | | | |]; simpl in Eir2; try discriminate;
    try (destruct sz2, sg2, vol2; try discriminate); try (destruct sg2, vol2; try discriminate);
    injection Eir1 as <-; try (congruence || (injection Eir2 as Heqir; discriminate));
    destruct v1' as [|n1|n1| | |]; destruct v2' as [|n2|n2| | |]; simpl in He1, He2; try contradiction;
    destruct op; try exact I;
    cbn [to_clight_binop to_ctype to_intsize to_signedness to_attr] in Hsem', Hbv;
    cbv [Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp Cop.sem_binarith
         Cop.binarith_type Cop.sem_cast Cop.classify_cast Cop.bool_val Cop.classify_bool
         Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes
         Val.of_bool Vtrue Vfalse] in Hsem', Hbv;
    change Archi.ptr64 with true in Hsem', Hbv; cbv beta iota in Hsem', Hbv;
    injection Hsem' as <-;
    match goal with H : context [if ?c then _ else _] |- _ =>
      destruct c eqn:Ec; simpl in H;
      change (Int.eq Int.one Int.zero) with false in H;
      change (Int.eq Int.zero Int.zero) with true in H;
      cbv beta iota in H; try discriminate
    end;
    unfold Int.lt, Int.ltu, Int.eq, Int64.lt, Int64.ltu, Int64.eq in Ec;
    repeat match goal with H : context [zlt ?a ?b] |- _ => destruct (zlt a b); try discriminate end;
    repeat match goal with H : context [zeq ?a ?b] |- _ => destruct (zeq a b); try discriminate end;
    subst; try lia;
    first [ assert (n1 = n2) by (rewrite <- (Int.repr_unsigned n1), <- (Int.repr_unsigned n2); congruence); subst; reflexivity
          | assert (n1 = n2) by (rewrite <- (Int64.repr_unsigned n1), <- (Int64.repr_unsigned n2); congruence); subst; reflexivity ]. }
  destruct lhs; cbv beta iota in Hnew; try contradiction.
  - (* KETemp *)
    destruct (btype_wide_int_repr ty) as [ir|] eqn:Eir;
      [|destruct rhs; simpl in Hnew; repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end; contradiction].
    assert (Hev1_pt : Maps.PTree.get (pos_of_z tid) le = Some v1).
    { inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption. }
    destruct rhs;
      try (cbn [const_int_of_expr] in Hnew; contradiction);
      try (destruct (const_int_of_expr _) as [[kir k]|] eqn:Eci; [|contradiction];
           destruct (Z.gtb tid 0 && int_repr_eqb ir kir) eqn:Egd; [|contradiction];
           apply andb_true_iff in Egd; destruct Egd as [Ht Eeqir]; apply Z.gtb_gt in Ht; apply int_repr_eqb_eq in Eeqir; subst kir;
           apply in_flat_map in Hnew; destruct Hnew as [r0 [Hin0 Hemit]]; destruct r0 as [| |d dir a air b bir c | |]; try contradiction;
           destruct (Z.eqb d tid && int_repr_eqb dir ir) eqn:Em; [|contradiction];
           apply andb_true_iff in Em; destruct Em as [Ed Edir]; apply Z.eqb_eq in Ed; apply int_repr_eqb_eq in Edir; subst d dir;
           destruct (proj1 Hrb _ Hin0) as [_ [Ha [Hb [vd [va [vb0 [zd [za [zb [Hpd [Hpa [Hpb [Hed [Hea [Heb Heq]]]]]]]]]]]]]]];
           rewrite Hev1_pt in Hpd; injection Hpd as <-;
           pose proof (const_int_of_expr_sound ge e le m _ ir k v2 Eci Hev2) as Hev2k;
           pose proof (Hci_bt _ _ _ Eci) as Eir2; simpl in Eir2;
           pose proof (Hcmp_wide ty ty0 ir v1 v2 zd k Eir Eir2 Hed Hev2k Hsem) as Hcmp;
           destruct op; simpl in Hemit; try contradiction; destruct Hemit as [<- | []];
             repeat split; try assumption; first [ exists vb0, va, zb, za; repeat split; try assumption; lia | exists va, vb0, za, zb; repeat split; try assumption; lia ]).
    destruct (Z.gtb tid 0 && Z.gtb tid0 0 && btype_eqb ty ty0) eqn:Egd; [|contradiction].
      repeat rewrite andb_true_iff in Egd; destruct Egd as [[Ht1 Ht2] Ety];
        apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; apply btype_eqb_eq in Ety; subst ty0.
      assert (Hev2_pt : Maps.PTree.get (pos_of_z tid0) le = Some v2)
        by (inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption).
      assert (Hvals : exists z1 z2, eval_int_repr ir v1 z1 /\ eval_int_repr ir v2 z2).
      { destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in Eir; try discriminate;
        try (destruct sz, sg, vol; try discriminate); try (destruct sg, vol; try discriminate);
        injection Eir as <-; destruct op; simpl in Hnew; try contradiction;
        cbn [clight_typeof to_clight_binop to_ctype to_intsize to_signedness to_attr] in Hsem;
        cbv [Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
        change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
        destruct v1; destruct v2; try discriminate; eexists; eexists; split; reflexivity. }
      destruct Hvals as [z1 [z2 [He1 He2]]]; pose proof (Hcmp_wide ty ty ir v1 v2 z1 z2 Eir Eir He1 He2 Hsem) as Hcmp.
      destruct op; simpl in Hnew, Hcmp; try contradiction;
        repeat match goal with H : _ \/ _ |- _ => destruct H end; try contradiction; subst r;
        cbn [gamma_ptr_rel]; (split; [exact Ht1 || exact Ht2 | split; [exact Ht1 || exact Ht2 |]]);
        first [ exists v1, v2, z1, z2; repeat split; try assumption; lia | exists v2, v1, z2, z1; repeat split; try assumption; lia ].
  - (* KEBinop BSub *)
    destruct op0; try contradiction; destruct lhs1; try contradiction; destruct lhs2; try contradiction;
      destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try contradiction; destruct sz1, sg1, vol1; try contradiction;
      destruct ty1 as [|sz2 sg2 vol2| | | | | | |]; try contradiction; destruct sz2, sg2, vol2; try contradiction;
      destruct ty as [|sz3 sg3 vol3| | | | | | |]; try contradiction; destruct sz3, sg3, vol3; try contradiction.
    cbv beta iota in Hnew.
    destruct (const_int_of_expr rhs) as [[kir k]|] eqn:Eci; [|contradiction]; destruct kir; try contradiction.
    destruct (av_bounds_for_repr IRI32 (ae_get ae_post tid)) as [[loa hia]|] eqn:Ea; [|contradiction].
    destruct (av_bounds_for_repr IRI32 (ae_get ae_post tid0)) as [[lob hib]|] eqn:Eb; [|contradiction].
    destruct (Z.gtb tid 0 && Z.gtb tid0 0 && Z.leb i32_min (loa - hib) && Z.leb (hia - lob) i32_max) eqn:Egd; [|contradiction].
    repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Ha Hb] Hlo] Hhi].
    apply Z.gtb_gt in Ha; apply Z.gtb_gt in Hb; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Heva : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?va,
      Hevb : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?vb0,
      Hsub : Cop.sem_binary_operation _ Cop.Osub _ _ _ _ _ = Some v1 |- _ =>
        assert (Hpa : Maps.PTree.get (pos_of_z tid) le = Some va) by (inversion Heva; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
        assert (Hpb : Maps.PTree.get (pos_of_z tid0) le = Some vb0) by (inversion Hevb; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
        assert (Hnta : ae_get ae_post tid <> AVTop) by (intro Ht; rewrite Ht in Ea; discriminate);
        assert (Hntb : ae_get ae_post tid0 <> AVTop) by (intro Ht; rewrite Ht in Eb; discriminate);
        destruct (Hge tid Ha Hnta) as [va' [Hpa' Hgva]]; rewrite Hpa in Hpa'; injection Hpa' as <-;
        destruct (Hge tid0 Hb Hntb) as [vb' [Hpb' Hgvb]]; rewrite Hpb in Hpb'; injection Hpb' as <-;
        destruct (av_bounds_for_repr_sound mb bs IRI32 _ va loa hia Ea Hgva) as [za [Hea Hra]];
        destruct (av_bounds_for_repr_sound mb bs IRI32 _ vb0 lob hib Eb Hgvb) as [zb [Heb Hrb0]];
        destruct va as [|na| | | |]; simpl in Hea; try contradiction;
        destruct vb0 as [|nb| | | |]; simpl in Heb; try contradiction;
        cbn [to_ctype to_intsize to_signedness to_attr] in Hsub;
        cbv [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsub;
        change Archi.ptr64 with true in Hsub; cbv beta iota in Hsub; injection Hsub as <-;
        assert (Hsub_ex : eval_int_repr IRI32 (Vint (Int.sub na nb)) (za - zb))
          by (simpl; rewrite Int.sub_signed, Int.signed_repr;
              [lia | unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia]);
        pose proof (const_int_of_expr_sound ge e le m _ IRI32 k v2 Eci Hev2) as Hev2k;
        pose proof (Hci_bt _ _ _ Eci) as Eir2;
        pose proof (Hcmp_wide (BTint BI32 BSigned false) (clight_typeof rhs) IRI32 _ v2 (za - zb) k eq_refl Eir2 Hsub_ex Hev2k Hsem) as Hcmp;
        destruct op; simpl in Hnew, Hcmp; try contradiction; destruct Hnew as [<- | []];
          cbn [gamma_ptr_rel]; (split; [exact Ha || exact Hb | split; [exact Ha || exact Hb |]]);
          first [ exists (Vint nb), (Vint na), zb, za; repeat split; try assumption; lia
                | exists (Vint na), (Vint nb), za, zb; repeat split; try assumption; lia ]
    end.
  - (* KECast BI8 -> BI32 equality *)
    destruct lhs; try contradiction; destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try contradiction;
      destruct sz1, vol1; try contradiction; destruct ty as [|sz3 sg3 vol3| | | | | | |]; try contradiction;
      destruct sz3, sg3, vol3; try contradiction; destruct rhs; try contradiction; destruct rhs; try contradiction;
      destruct ty0 as [|sz2 sg2 vol2| | | | | | |]; try contradiction; destruct sz2, vol2; try contradiction;
      destruct ty as [|sz4 sg4 vol4| | | | | | |]; try contradiction; destruct sz4, sg4, vol4; try contradiction.
    destruct (Z.gtb tid 0 && Z.gtb tid0 0 && bsignedness_eqb sg1 sg2 && match op with BEq => true | _ => false end) eqn:Egd; [|contradiction].
    repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Ht1 Ht2] Esg] Eop].
    apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; destruct op; try discriminate;
      destruct sg1, sg2; simpl in Esg; try discriminate;
      inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
      inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
      lazymatch goal with
      | H1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?vx,
        Hc1 : Cop.sem_cast ?vx _ _ _ = Some v1,
        H2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?vy,
        Hc2 : Cop.sem_cast ?vy _ _ _ = Some v2 |- _ =>
          assert (Hpx : Maps.PTree.get (pos_of_z tid) le = Some vx) by (inversion H1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
          assert (Hpy : Maps.PTree.get (pos_of_z tid0) le = Some vy) by (inversion H2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
          cbn [to_ctype to_intsize to_signedness to_attr] in Hc1, Hc2;
          cbv [Cop.sem_cast Cop.classify_cast Cop.cast_int_int] in Hc1, Hc2;
          destruct vx as [|nx| | | |]; try discriminate; destruct vy as [|ny| | | |]; try discriminate;
          injection Hc1 as <-; injection Hc2 as <-;
          pose proof (Hcmp_wide (BTint BI32 BSigned false) (BTint BI32 BSigned false) IRI32 (Vint nx) (Vint ny) (Int.signed nx) (Int.signed ny) eq_refl eq_refl eq_refl eq_refl Hsem) as Heq_s;
          assert (Heq_n : nx = ny) by (rewrite <- (Int.repr_signed nx), <- (Int.repr_signed ny), Heq_s; reflexivity); subst ny;
          destruct Hnew as [<- | [<- | []]]; cbn [gamma_ptr_rel];
            (split; [exact Ht1 || exact Ht2 | split; [exact Ht1 || exact Ht2 |]]);
            eexists (Vint nx), (Vint nx), _, _; repeat split; try assumption; try reflexivity; lia
      end.
Qed.

