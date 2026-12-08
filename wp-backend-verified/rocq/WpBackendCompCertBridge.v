(* WpBackendCompCertBridge: WpBackend_core against upstream CompCert 3.18.

   Direct imports of coq-compcert.3.18 (Integers, Values, Memory, Cop,
   Clight, ClightBigstep, Smallstep); no mirror.
   - Section 1: the arithmetic of the integer tacticals (WbTacticsInt:
     TacBitwised, TacShift, TacModMask, TacBittest) against Int.and,
     Int.shru, Int.shl, Int.modu (Int.modu_and), Int.testbit and Cop.sem_and.
   - Section 2: the array-update semantics of WbSequent.aeval (TacArray)
     against Mem.store / Mem.load on finite bounded arrays (inhabited by
     Mem.alloc + Mem.store).
   - Section 3: goto and silent divergence (WbCfg, #309) against the Clight
     small-step semantics: `L: goto L;` takes a step_goto to itself
     silently forever (Smallstep.forever_silent).
   - Section 4: a syntactic loop diverges in ClightBigstep.execinf_stmt,
     which is why the upstream check counts loops (and only loops). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert Require Import Coqlib Maps Integers AST Values Memdata Memory Globalenvs Events Smallstep.
From compcert Require Import Ctypes Cop Clight ClightBigstep.
From WpBackendVerified Require WbSequent WbTacticsInt WbCfg.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Section 1: integer tacticals                                         *)
(* ------------------------------------------------------------------ *)

Definition in_uint (z : Z) : Prop := 0 <= z <= Int.max_unsigned.

Theorem bridge_and : forall x y,
  Int.unsigned (Int.and x y) = Z.land (Int.unsigned x) (Int.unsigned y).
Proof.
  intros x y. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
  change (Z.testbit (Int.unsigned (Int.and x y)) n) with (Int.testbit (Int.and x y) n).
  change (Z.testbit (Int.unsigned x) n) with (Int.testbit x n).
  change (Z.testbit (Int.unsigned y) n) with (Int.testbit y n).
  destruct (zlt n Int.zwordsize).
  - apply Int.bits_and. lia.
  - rewrite !Int.bits_above by lia. reflexivity.
Qed.

(* TLand on 32-bit unsigned values is Int.and. *)
Theorem bridge_teval_land : forall m a b,
  in_uint (WbSequent.teval m a) -> in_uint (WbSequent.teval m b) ->
  Int.unsigned (Int.and (Int.repr (WbSequent.teval m a)) (Int.repr (WbSequent.teval m b)))
  = WbSequent.teval m (WbSequent.TLand a b).
Proof.
  intros m a b Ha Hb. rewrite bridge_and, !Int.unsigned_repr by assumption. reflexivity.
Qed.

Lemma pow2_le_31 : forall k, 0 <= k < 32 -> 0 < 2 ^ k <= 2 ^ 31.
Proof.
  intros k Hk. split; [apply Z.pow_pos_nonneg; lia|apply Z.pow_le_mono_r; lia].
Qed.

(* TacShift: x >> n is x / 2^n on unsigned machine integers. *)
Theorem bridge_shru : forall x n, 0 <= n < 32 ->
  Int.unsigned (Int.shru x (Int.repr n)) = Z.quot (Int.unsigned x) (2 ^ n).
Proof.
  intros x n Hn. pose proof (Int.unsigned_range_2 x) as Hx.
  unfold Int.shru. rewrite (Int.unsigned_repr n)
    by (change Int.max_unsigned with 4294967295; lia).
  rewrite Z.quot_div_nonneg by (try apply Z.pow_pos_nonneg; lia).
  rewrite <- Z.shiftr_div_pow2 by lia. apply Int.unsigned_repr. split.
  - apply Z.shiftr_nonneg. lia.
  - rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (Int.unsigned x); [|lia].
    apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    pose proof (pow2_le_31 n Hn). nia.
Qed.

(* The TacShift rewrite of TLsr agrees with Int.shru. *)
Theorem bridge_tac_shift_lsr : forall m a n,
  in_uint (WbSequent.teval m a) -> 0 <= n < 32 ->
  Int.unsigned (Int.shru (Int.repr (WbSequent.teval m a)) (Int.repr n))
  = WbSequent.teval m (WbSequent.TQuot a (WbSequent.TCst (2 ^ n))) /\
  WbSequent.teval m (WbSequent.TLsr a (WbSequent.TCst n))
  = WbSequent.teval m (WbSequent.TQuot a (WbSequent.TCst (2 ^ n))).
Proof.
  intros m a n Ha Hn. simpl. split.
  - rewrite bridge_shru by assumption. rewrite Int.unsigned_repr by assumption. reflexivity.
  - rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.quot_div_nonneg by (try apply Z.pow_pos_nonneg; unfold in_uint in Ha; lia).
    reflexivity.
Qed.

(* The TacShift rewrite of TLsl agrees with Int.shl when the shifted value
   fits in 32-bit unsigned range. *)
Theorem bridge_tac_shift_lsl : forall m a n,
  0 <= WbSequent.teval m a -> 0 <= n < 32 ->
  in_uint (WbSequent.teval m a * 2 ^ n) ->
  Int.unsigned (Int.shl (Int.repr (WbSequent.teval m a)) (Int.repr n))
  = WbSequent.teval m (WbSequent.TMul a (WbSequent.TCst (2 ^ n))) /\
  WbSequent.teval m (WbSequent.TLsl a (WbSequent.TCst n))
  = WbSequent.teval m (WbSequent.TMul a (WbSequent.TCst (2 ^ n))).
Proof.
  intros m a n Ha Hn Hfit. simpl.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hau : in_uint (WbSequent.teval m a)).
  { unfold in_uint in *. nia. }
  split.
  - unfold Int.shl.
    rewrite (Int.unsigned_repr (WbSequent.teval m a)) by exact Hau.
    rewrite (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
    rewrite Z.shiftl_mul_pow2 by lia.
    apply Int.unsigned_repr. exact Hfit.
  - rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(* TacModMask: x % 2^k is x & (2^k - 1) (Int.modu_and), for all 0 <= k < 32,
   and both agree with the Z.rem that TacModMask rewrites. *)
Theorem bridge_modu_pow2 : forall x k, 0 <= k < 32 ->
  Int.unsigned (Int.modu x (Int.repr (2 ^ k))) = Z.land (Int.unsigned x) (2 ^ k - 1) /\
  Z.land (Int.unsigned x) (2 ^ k - 1) = Z.rem (Int.unsigned x) (2 ^ k).
Proof.
  intros x k Hk. pose proof (pow2_le_31 k Hk) as Hp.
  pose proof (Int.unsigned_range_2 x) as Hx. split.
  - rewrite (Int.modu_and x (Int.repr (2 ^ k)) (Int.repr k)).
    + rewrite bridge_and. f_equal. unfold Int.sub.
      rewrite Int.unsigned_one.
      rewrite (Int.unsigned_repr (2 ^ k)) by (change Int.max_unsigned with 4294967295; lia).
      apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. lia.
    + rewrite <- two_p_equiv. apply Int.is_power2_two_p.
      change Int.zwordsize with 32. lia.
  - symmetry. apply WbTacticsInt.rem_pow2_land; [lia|].
    unfold WbTacticsInt.is_pow2. rewrite Z.log2_pow2 by lia.
    rewrite Z.eqb_refl, andb_true_r. apply Z.ltb_lt. lia.
Qed.

(* TacBittest: the bit k of a machine integer is the bit of its value. *)
Theorem bridge_testbit : forall z k, 0 <= k < 32 ->
  Int.testbit (Int.repr z) k = Z.testbit z k.
Proof. intros z k Hk. apply Int.testbit_repr. change Int.zwordsize with 32. lia. Qed.

Theorem bridge_feval_bit : forall dom m a k, 0 <= k < 32 ->
  Int.testbit (Int.repr (WbSequent.teval m a)) k
  = WbSequent.feval dom m (WbSequent.FBit a k).
Proof. intros dom m a k Hk. simpl. apply bridge_testbit. assumption. Qed.

(* The C operator & on unsigned int operands (Cop.sem_and) agrees with
   WbSequent.teval on TLand. *)
Definition c_uint : type := Tint I32 Unsigned noattr.

Theorem bridge_sem_and_teval : forall md a b m,
  in_uint (WbSequent.teval md a) -> in_uint (WbSequent.teval md b) ->
  Cop.sem_and (Vint (Int.repr (WbSequent.teval md a))) c_uint
              (Vint (Int.repr (WbSequent.teval md b))) c_uint m
  = Some (Vint (Int.repr (WbSequent.teval md (WbSequent.TLand a b)))).
Proof.
  intros md a b m Ha Hb.
  rewrite <- (bridge_teval_land md a b Ha Hb), Int.repr_unsigned.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 2: bounded array update (TacArray)                           *)
(* ------------------------------------------------------------------ *)

(* A finite int array of length len at block b: cell j (0 <= j < len) is
   the 32-bit word at byte offset 4 * j. *)
Definition array_at (len : Z) (m : mem) (b : block) (cells : Z -> Z) : Prop :=
  forall j, 0 <= j < len -> Mem.load Mint32 m b (4 * j) = Some (Vint (Int.repr (cells j))).

(* array_at is genuinely inhabited by a CompCert Mem.alloc + Mem.store block. *)
Theorem bridge_array_at_inhabited : forall v,
  exists m b, array_at 1 m b (fun _ => v).
Proof.
  intros v.
  destruct (Mem.alloc Mem.empty 0 4) as [m1 b] eqn:Hall.
  assert (Hvr : Mem.valid_access m1 Mint32 b 0 Writable).
  { split.
    - intros ofs Hofs. change (size_chunk Mint32) with 4 in Hofs.
      eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto; lia|constructor].
    - change (align_chunk Mint32) with 4. exists 0. lia. }
  destruct (Mem.valid_access_store m1 Mint32 b 0 (Vint (Int.repr v)) Hvr) as [m2 Hst].
  exists m2, b. intros j Hj. assert (j = 0) by lia. subst j.
  change (4 * 0) with 0. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity.
Qed.

(* Storing v at cell i (0 <= i < len) yields the array (ASet a i v) of WbSequent. *)
Theorem bridge_array_store : forall len md n m m' b i v,
  0 <= i < len ->
  array_at len m b (WbSequent.ma md n) ->
  Mem.store Mint32 m b (4 * i) (Vint (Int.repr v)) = Some m' ->
  array_at len m' b (WbSequent.aeval md
                       (WbSequent.ASet (WbSequent.AVar n) (WbSequent.TCst i) (WbSequent.TCst v))).
Proof.
  intros len md n m m' b i v Hi Ha Hs j Hj. cbn [WbSequent.aeval WbSequent.teval].
  destruct (Z.eqb_spec j i) as [->|Hne].
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Hs). reflexivity.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hs).
    + apply Ha. exact Hj.
    + right. change (size_chunk Mint32) with 4. destruct (Z.lt_ge_cases j i); [left|right]; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3: goto in the Clight small-step semantics (#309)            *)
(* ------------------------------------------------------------------ *)

Definition lbl_L : ident := 1%positive.

(* void f(void) { L: goto L; } *)
Definition f_spin : function :=
  mkfunction Tvoid cc_default [] [] [] (Slabel lbl_L (Sgoto lbl_L)).

Lemma f_spin_find_label :
  find_label lbl_L (fn_body f_spin) (call_cont Kstop) = Some (Sgoto lbl_L, Kstop).
Proof. reflexivity. Qed.

(* The CFG edge of the goto is the Clight step_goto transition. *)
Theorem bridge_goto_step : forall ge e le m,
  step1 ge (State f_spin (Sgoto lbl_L) Kstop e le m) E0
           (State f_spin (Sgoto lbl_L) Kstop e le m).
Proof. intros. apply step_goto. exact f_spin_find_label. Qed.

(* `L: goto L;` diverges silently forever in CompCert Clight (forever_silent),
   while upstream WP's trivial-termination check accepts g_spin and our
   fixed check rejects it. *)
Theorem bridge_goto_spin_forever : forall ge e le m,
  forever_silent step1 ge (State f_spin (Sgoto lbl_L) Kstop e le m) /\
  WbCfg.terminates_upstream WbCfg.g_spin = true /\
  WbCfg.terminates_fixed WbCfg.g_spin 0 = false /\
  (forall k, WbCfg.pathn (WbCfg.succ_fixed WbCfg.g_spin) k 0 0).
Proof.
  intros ge e le m. split.
  - cofix CH. eapply forever_silent_intro; [apply bridge_goto_step|apply CH].
  - split; [reflexivity|split; [reflexivity|exact WbCfg.g_spin_diverges]].
Qed.

(* ------------------------------------------------------------------ *)
(* Section 4: a loop statement diverges in ClightBigstep                *)
(* ------------------------------------------------------------------ *)

(* while (1) ; diverges in ClightBigstep (for any T, as E0 *** T = T in
   CompCert's traceinf). *)
Theorem bridge_loop_execinf : forall fe ge e le m T,
  execinf_stmt fe ge e le m (Sloop Sskip Sskip) T.
Proof.
  intros fe ge e le m. cofix CH. intros T.
  change (execinf_stmt fe ge e le m (Sloop Sskip Sskip) (E0 *** E0 *** T)).
  eapply execinf_Sloop_loop.
  - apply exec_Sskip.
  - apply Out_normal_or_continue_N.
  - apply exec_Sskip.
  - apply CH.
Qed.
