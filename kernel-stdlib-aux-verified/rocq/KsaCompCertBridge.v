From Stdlib Require Import ZArith Reals Bool List Lia Lra.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.Bits.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memdata Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From KernelStdlibAuxVerified Require Import
  KsaBase KsaVariadic KsaAnalysisCore KsaAnalysis
  KsaPrintingCore KsaPrinting KsaLibcCore KsaLibcMath KsaLibcPosix.
Import ListNotations.

Open Scope Z_scope.

(** * KsaCompCertBridge: Direct CompCert 3.18 & Flocq 4.2.2 Semantic Bridge (Stage 47)

    Links all three pillars of KernelStdlibAux_core directly to upstream
    CompCert 3.18 (Integers, Floats, Values, Memdata, Memory, Ctypes, Cop,
    Clight, ClightBigstep) and Flocq 4.2.2 (IEEE754.Binary, IEEE754.Bits)
    with zero manual CompCert mirrors:

      Pillar 1 (Variadic & Type Promotions over Ctypes / Cop):
        - c_int_size / c_int_promote <-> Ctypes.sizeof / Ctypes.typeconv
        - default_arg_promote <-> Cop.sem_cast (float->double, narrow ints)
        - %zd / %tu signedness <-> Tlong Signed/Unsigned & Int64.signed/unsigned

      Pillar 2 (Analysis & Printing over Clight / ClightBigstep / Integers / Floats):
        - undefined_sequence order-independence <-> Mem.store / Mem.load / Clight.eval_expr
        - logic_deps non-interference <-> Mem.store / Mem.unchanged_on / Mem.load
        - bit_utils align_up & struct_size_aligned <-> Ctypes.alignof / Mem.valid_access
        - Printing integer literals, C-string bytes, IEEE-754 bit round-trip
        - Dangling-else control-flow divergence over ClightBigstep.exec_stmt

      Pillar 3 (Libc Core, Math & POSIX over Memory / Memdata / Floats / Flocq):
        - memset / memchr / memcpy / memmove <-> Mem.store / Mem.load / Mem.loadbytes
        - imaxdiv overflow boundary <-> Int64.divs / Int64.mods / Cop.sem_div
        - frexp / sqrt / __finite <-> Float.sqrt / Float32.sqrt / Float.to_bits / cmp
        - atomic_load & be_cas <-> Int.signed / Int64.unsigned / Memdata.encode_val / decode_val
        - msgrcv / ctime_r / strftime frame soundness <-> Mem.unchanged_on
        - __builtin_add_overflow (32-bit & 64-bit) <-> Int.signed / Int64.signed & c_int_in_range
*)

Local Transparent
  Archi.ptr64 Archi.big_endian
  Float.to_bits Float.of_bits Float.cmp Float.compare Float.abs Float.of_single
  Float32.to_bits Float32.of_bits Float32.cmp Float32.compare.

(* ========================================================================= *)
(* Pillar 1: Variadic & Type Promotions over CompCert Ctypes / Cop           *)
(* ========================================================================= *)

Definition cik_to_cc (k : c_int_kind) : option Ctypes.type :=
  match k with
  | CIKBool => Some (Tint IBool Unsigned noattr)
  | CIKChar | CIKSChar => Some (Tint I8 Signed noattr)
  | CIKUChar => Some (Tint I8 Unsigned noattr)
  | CIKShort => Some (Tint I16 Signed noattr)
  | CIKUShort => Some (Tint I16 Unsigned noattr)
  | CIKInt => Some (Tint I32 Signed noattr)
  | CIKUInt => Some (Tint I32 Unsigned noattr)
  | CIKLong | CIKLongLong => Some (Tlong Signed noattr)
  | CIKULong | CIKULongLong => Some (Tlong Unsigned noattr)
  | CIKInt128 | CIKUInt128 => None
  end.

Definition cfk_to_cc (fk : c_float_kind) : option Ctypes.type :=
  match fk with
  | CFKFloat => Some (Tfloat F32 noattr)
  | CFKDouble => Some (Tfloat F64 noattr)
  | CFKLongDouble => None
  end.

Fixpoint vtype_to_cc (t : var_ctype) : option Ctypes.type :=
  match t with
  | VTInt k => cik_to_cc k
  | VTFloat fk => cfk_to_cc fk
  | VTPtr t' =>
      match vtype_to_cc t' with
      | Some ct => Some (Tpointer ct noattr)
      | None => Some (Tpointer Tvoid noattr)
      end
  | VTVoid => Some Tvoid
  end.

Theorem bridge_c_int_size_compcert_sizeof :
  forall (env : composite_env) (k : c_int_kind) (ct : Ctypes.type),
    cik_to_cc k = Some ct ->
    Ctypes.sizeof env ct = c_int_size k.
Proof.
  intros env k ct H.
  destruct k; simpl in H; inversion H; subst; reflexivity.
Qed.

Theorem bridge_var_ctype_size_compcert_sizeof :
  forall (env : composite_env) (t : var_ctype) (ct : Ctypes.type),
    t <> VTVoid ->
    vtype_to_cc t = Some ct ->
    Ctypes.sizeof env ct = var_ctype_size t.
Proof.
  intros env t ct Hnv H.
  destruct t as [k | fk | p |].
  - apply bridge_c_int_size_compcert_sizeof. exact H.
  - destruct fk; simpl in H; inversion H; subst; reflexivity.
  - simpl in H. destruct (vtype_to_cc p); inversion H; subst; reflexivity.
  - contradiction.
Qed.

Theorem bridge_c_int_promote_compcert_typeconv :
  forall (k : c_int_kind) (ct ct_p : Ctypes.type),
    cik_to_cc k = Some ct ->
    cik_to_cc (c_int_promote k) = Some ct_p ->
    Ctypes.typeconv ct = ct_p /\
    Cop.binarith_type (Cop.classify_binarith ct (Tint I32 Signed noattr)) = ct_p.
Proof.
  intros k ct ct_p H1 H2.
  destruct k; simpl in H1, H2; inversion H1; inversion H2; subst; split; reflexivity.
Qed.

Theorem bridge_default_arg_promote_sem_cast_float :
  forall (f : float32) (m : mem),
    vtype_to_cc (VTFloat CFKFloat) = Some (Tfloat F32 noattr) /\
    vtype_to_cc (default_arg_promote (VTFloat CFKFloat)) = Some (Tfloat F64 noattr) /\
    Cop.sem_cast (Vsingle f) (Tfloat F32 noattr) (Tfloat F64 noattr) m =
      Some (Val.floatofsingle (Vsingle f)) /\
    Cop.sem_cast (Vsingle f) (Tfloat F32 noattr) (Tfloat F64 noattr) m =
      Some (Vfloat (Float.of_single f)).
Proof.
  intros f m. repeat split; reflexivity.
Qed.

Theorem bridge_default_arg_promote_sem_cast_narrow_int :
  forall (n : int) (m : mem),
    Cop.sem_cast (Vint n) (Tint I32 Signed noattr) (Tint I8 Signed noattr) m =
      Some (Vint (Int.sign_ext 8 n)) /\
    Cop.sem_cast (Vint (Int.sign_ext 8 n)) (Tint I8 Signed noattr) (Tint I32 Signed noattr) m =
      Some (Vint (Int.sign_ext 8 n)) /\
    Cop.sem_cast (Vint n) (Tint I32 Signed noattr) (Tint I8 Unsigned noattr) m =
      Some (Vint (Int.zero_ext 8 n)) /\
    Cop.sem_cast (Vint (Int.zero_ext 8 n)) (Tint I8 Unsigned noattr) (Tint I32 Signed noattr) m =
      Some (Vint (Int.zero_ext 8 n)) /\
    Cop.sem_cast (Vint n) (Tint I32 Signed noattr) (Tint I16 Signed noattr) m =
      Some (Vint (Int.sign_ext 16 n)) /\
    Cop.sem_cast (Vint (Int.sign_ext 16 n)) (Tint I16 Signed noattr) (Tint I32 Signed noattr) m =
      Some (Vint (Int.sign_ext 16 n)) /\
    Cop.sem_cast (Vint n) (Tint I32 Signed noattr) (Tint I16 Unsigned noattr) m =
      Some (Vint (Int.zero_ext 16 n)) /\
    Cop.sem_cast (Vint (Int.zero_ext 16 n)) (Tint I16 Unsigned noattr) (Tint I32 Signed noattr) m =
      Some (Vint (Int.zero_ext 16 n)).
Proof.
  intros n m. repeat split; reflexivity.
Qed.

Theorem bridge_default_arg_promote_int_preserves_val :
  forall (k : c_int_kind) (ct ct_p : Ctypes.type) (n : int) (m : mem),
    cik_to_cc k = Some ct ->
    vtype_to_cc (default_arg_promote (VTInt k)) = Some ct_p ->
    c_int_size k <= 4 ->
    Cop.sem_cast (Vint n) ct ct_p m = Some (Vint n).
Proof.
  intros k ct ct_p n m H1 H2 Hsz.
  destruct k; simpl in H1, H2, Hsz; try lia;
    inversion H1; inversion H2; subst; reflexivity.
Qed.

Theorem bridge_variadic_zd_tu_signedness_int64 :
  forall (env : composite_env),
    type_int_lm LMz SC_d = Some CIKLong /\
    cik_to_cc CIKLong = Some (Tlong Signed noattr) /\
    Ctypes.sizeof env (Tlong Signed noattr) = 8 /\
    Int64.signed (Int64.repr (-1)) = -1 /\
    type_int_lm_upstream LMz SC_d = Some CIKULong /\
    cik_to_cc CIKULong = Some (Tlong Unsigned noattr) /\
    Int64.unsigned (Int64.repr (-1)) = Int64.max_unsigned /\
    Int64.unsigned (Int64.repr (-1)) <> Int64.signed (Int64.repr (-1)) /\
    type_int_lm LMt SC_u = Some CIKULong /\
    Int64.unsigned (Int64.repr (Z.pow 2 63)) = Z.pow 2 63 /\
    type_int_lm_upstream LMt SC_u = Some CIKLong /\
    Int64.signed (Int64.repr (Z.pow 2 63)) = Int64.min_signed /\
    Int64.signed (Int64.repr (Z.pow 2 63)) < 0.
Proof.
  intro env.
  repeat split; try reflexivity; vm_compute; discriminate.
Qed.

(* ========================================================================= *)
(* Pillar 2: Analysis & Printing over Clight / ClightBigstep / Integers      *)
(* ========================================================================= *)

(* 2.1 undefined_sequence order-independence over CompCert Memory & Clight *)

Lemma valid_access_same_access :
  forall m1 m2 chunk b ofs p,
    Mem.mem_access m1 = Mem.mem_access m2 ->
    Mem.valid_access m1 chunk b ofs p <-> Mem.valid_access m2 chunk b ofs p.
Proof.
  intros m1 m2 chunk b ofs p Hacc.
  unfold Mem.valid_access, Mem.range_perm, Mem.perm.
  rewrite Hacc. reflexivity.
Qed.

Lemma load_eq_of_same_access_contents :
  forall m1 m2 chunk b ofs,
    Mem.mem_access m1 = Mem.mem_access m2 ->
    (Mem.mem_contents m1) !! b = (Mem.mem_contents m2) !! b ->
    Mem.load chunk m1 b ofs = Mem.load chunk m2 b ofs.
Proof.
  intros m1 m2 chunk b ofs Hacc Hcnt.
  destruct (Mem.load chunk m1 b ofs) as [v1 |] eqn:Hl1.
  - pose proof (Mem.load_valid_access m1 chunk b ofs v1 Hl1) as Hva1.
    apply (valid_access_same_access m1 m2 chunk b ofs Readable Hacc) in Hva1.
    destruct (Mem.valid_access_load m2 chunk b ofs Hva1) as [v2 Hl2].
    assert (Hv : v1 = v2).
    { eapply Mem.load_rep; [| exact Hl1 | exact Hl2].
      intros z _. rewrite Hcnt. reflexivity. }
    subst v2. symmetry. exact Hl2.
  - destruct (Mem.load chunk m2 b ofs) as [v2 |] eqn:Hl2; [| reflexivity].
    pose proof (Mem.load_valid_access m2 chunk b ofs v2 Hl2) as Hva2.
    apply (valid_access_same_access m1 m2 chunk b ofs Readable Hacc) in Hva2.
    destruct (Mem.valid_access_load m1 chunk b ofs Hva2) as [v1 Hl1'].
    congruence.
Qed.

Theorem bridge_undef_seq_no_conflict_mem_commute :
  forall (addr : lval -> loc_id) (blk_of : loc_id -> block)
         (a1 a2 : mem_access) (m m1 m2 m_lr m_rl : mem) (v1 v2 : val)
         (chunk1 chunk2 : memory_chunk),
    valid_addr_env addr ->
    (forall l1 l2, blk_of l1 = blk_of l2 -> l1 = l2) ->
    has_unseq_conflict_verified a1 a2 = false ->
    ((ma_kind a1 = AWrite ->
      Mem.store chunk1 m (blk_of (addr (ma_lval a1))) 0 v1 = Some m1 ->
      Mem.load chunk2 m1 (blk_of (addr (ma_lval a2))) 0 =
        Mem.load chunk2 m (blk_of (addr (ma_lval a2))) 0) /\
     (ma_kind a1 = AWrite -> ma_kind a2 = AWrite ->
      Mem.store chunk1 m (blk_of (addr (ma_lval a1))) 0 v1 = Some m1 ->
      Mem.store chunk2 m1 (blk_of (addr (ma_lval a2))) 0 v2 = Some m_lr ->
      Mem.store chunk2 m (blk_of (addr (ma_lval a2))) 0 v2 = Some m2 ->
      Mem.store chunk1 m2 (blk_of (addr (ma_lval a1))) 0 v1 = Some m_rl ->
      forall chunk b ofs, Mem.load chunk m_lr b ofs = Mem.load chunk m_rl b ofs)).
Proof.
  intros addr blk_of a1 a2 m m1 m2 m_lr m_rl v1 v2 chunk1 chunk2 Henv Hinj Hnc.
  assert (Hneq_blk :
    (ma_kind a1 = AWrite \/ ma_kind a2 = AWrite) ->
    blk_of (addr (ma_lval a1)) <> blk_of (addr (ma_lval a2))).
  { intros Hw Heq.
    apply Hinj in Heq.
    pose proof (fixed_undef_seq_field_addrof_satisfies_spec addr _ _ Henv Heq) as Hov.
    unfold has_unseq_conflict_verified, has_unseq_conflict_fn in Hnc.
    rewrite Hov, andb_true_r in Hnc.
    destruct Hw as [H1 | H2]; [rewrite H1 in Hnc | rewrite H2 in Hnc];
      simpl in Hnc; try rewrite orb_true_r in Hnc; discriminate. }
  split.
  - intros Hw1 Hs1.
    eapply Mem.load_store_other; [exact Hs1 |].
    left. intro Hc. apply (Hneq_blk (or_introl Hw1)). symmetry. exact Hc.
  - intros Hw1 Hw2 Hs1 Hs_lr Hs2 Hs_rl chunk b ofs.
    assert (Hbneq : blk_of (addr (ma_lval a1)) <> blk_of (addr (ma_lval a2)))
      by (apply Hneq_blk; left; exact Hw1).
    apply load_eq_of_same_access_contents.
    + rewrite (Mem.store_access _ _ _ _ _ _ Hs_lr),
              (Mem.store_access _ _ _ _ _ _ Hs1),
              (Mem.store_access _ _ _ _ _ _ Hs_rl),
              (Mem.store_access _ _ _ _ _ _ Hs2).
      reflexivity.
    + rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hs_lr),
              (Mem.store_mem_contents _ _ _ _ _ _ Hs1),
              (Mem.store_mem_contents _ _ _ _ _ _ Hs_rl),
              (Mem.store_mem_contents _ _ _ _ _ _ Hs2).
      destruct (peq b (blk_of (addr (ma_lval a1)))) as [-> | Hne1].
      * rewrite PMap.gso by exact Hbneq.
        rewrite PMap.gss, PMap.gss.
        rewrite PMap.gso by exact Hbneq.
        reflexivity.
      * destruct (peq b (blk_of (addr (ma_lval a2)))) as [-> | Hne2].
        -- rewrite PMap.gss.
           rewrite !PMap.gso by (intro Hc; apply Hbneq; symmetry; exact Hc).
           rewrite PMap.gss.
           reflexivity.
        -- rewrite !PMap.gso by assumption. reflexivity.
Qed.

Theorem bridge_undef_seq_clight_eval_var_invariant :
  forall (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
         (addr : lval -> loc_id) (blk_of : loc_id -> block)
         (a1 a2 : mem_access) (id2 : ident) (ty2 : Ctypes.type)
         (chunk1 chunk2 : memory_chunk) (m m1 : mem) (v1 v2 : val),
    valid_addr_env addr ->
    (forall l1 l2, blk_of l1 = blk_of l2 -> l1 = l2) ->
    has_unseq_conflict_verified a1 a2 = false ->
    ma_kind a1 = AWrite ->
    e ! id2 = Some (blk_of (addr (ma_lval a2)), ty2) ->
    access_mode ty2 = By_value chunk2 ->
    Mem.store chunk1 m (blk_of (addr (ma_lval a1))) 0 v1 = Some m1 ->
    Mem.load chunk2 m (blk_of (addr (ma_lval a2))) 0 = Some v2 ->
    Clight.eval_expr ge e le m1 (Evar id2 ty2) v2.
Proof.
  intros ge e le addr blk_of a1 a2 id2 ty2 chunk1 chunk2 m m1 v1 v2
         Henv Hinj Hnc Hw1 He2 Hmode Hs1 Hld.
  destruct (bridge_undef_seq_no_conflict_mem_commute
              addr blk_of a1 a2 m m1 m m m v1 v2 chunk1 chunk2 Henv Hinj Hnc) as [Hframe _].
  specialize (Hframe Hw1 Hs1).
  eapply eval_Elvalue.
  - eapply eval_Evar_local. exact He2.
  - eapply deref_loc_value; [exact Hmode |].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_zero.
    destruct (zle (0 + size_chunk chunk2) Ptrofs.modulus) as [_ | Hgt].
    + rewrite Hframe. exact Hld.
    + exfalso. destruct chunk2; vm_compute in Hgt; discriminate.
Qed.

Theorem bridge_undef_seq_clight_bigstep_assign_frame :
  forall (fe : Clight.genv -> Clight.function -> list val ->
               mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
         (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
         (addr : lval -> loc_id) (blk_of : loc_id -> block)
         (a1 a2 : mem_access) (id1 : ident) (ty1 : Ctypes.type)
         (rhs : Clight.expr) (chunk1 chunk2 : memory_chunk)
         (m m1 : mem) (v1 v_rhs : val),
    valid_addr_env addr ->
    (forall l1 l2, blk_of l1 = blk_of l2 -> l1 = l2) ->
    has_unseq_conflict_verified a1 a2 = false ->
    ma_kind a1 = AWrite ->
    e ! id1 = Some (blk_of (addr (ma_lval a1)), ty1) ->
    access_mode ty1 = By_value chunk1 ->
    Clight.eval_expr ge e le m rhs v_rhs ->
    Cop.sem_cast v_rhs (typeof rhs) ty1 m = Some v1 ->
    Mem.store chunk1 m (blk_of (addr (ma_lval a1))) 0 v1 = Some m1 ->
    ClightBigstep.exec_stmt fe ge e le m (Sassign (Evar id1 ty1) rhs) E0 le m1 Out_normal /\
    Mem.load chunk2 m1 (blk_of (addr (ma_lval a2))) 0 =
      Mem.load chunk2 m (blk_of (addr (ma_lval a2))) 0.
Proof.
  intros fe ge e le addr blk_of a1 a2 id1 ty1 rhs chunk1 chunk2 m m1 v1 v_rhs
         Henv Hinj Hnc Hw1 He1 Hmode Hrhs Hcast Hs1.
  split.
  - eapply exec_Sassign with (loc := blk_of (addr (ma_lval a1)))
                             (ofs := Ptrofs.zero) (bf := Full) (v2 := v_rhs) (v := v1).
    + eapply eval_Evar_local. exact He1.
    + exact Hrhs.
    + exact Hcast.
    + eapply assign_loc_value; [exact Hmode |].
      unfold Mem.storev. rewrite Ptrofs.unsigned_zero.
      destruct (zle (0 + size_chunk chunk1) Ptrofs.modulus) as [_ | Hgt].
      * exact Hs1.
      * exfalso. destruct chunk1; vm_compute in Hgt; discriminate.
  - destruct (bridge_undef_seq_no_conflict_mem_commute
                addr blk_of a1 a2 m m1 m m m v1 v1 chunk1 chunk2 Henv Hinj Hnc) as [Hframe _].
    exact (Hframe Hw1 Hs1).
Qed.

(* 2.2 logic_deps non-interference over CompCert Memory *)

Definition cc_read_byte (m : mem) (b : block) (off : Z) : Z :=
  match Mem.load Mint8unsigned m b off with
  | Some (Vint v) => Int.unsigned v
  | _ => 0
  end.

Definition cc_mem_to_logic_state (blk_of : loc_id -> block) (m : mem) : logic_state :=
  mk_logic_state
    (fun l off => cc_read_byte m (blk_of l) off)
    (fun l => Pos.ltb (blk_of l) (Mem.nextblock m)).

Theorem bridge_logic_deps_mem_store_noninterference :
  forall (blk_of : loc_id -> block)
         (pure_fn : list Z -> Z) (mem_fn : logic_state -> list Z -> Z)
         (p : KsaAnalysis.acsl_pred) (chunk : memory_chunk) (m1 m2 : mem)
         (bw : block) (ofsw : Z) (vw : val),
    (forall s1 s2 xs,
      (forall b off, ls_mem s1 b off = ls_mem s2 b off) ->
      (forall b, ls_alloc s1 b = ls_alloc s2 b) ->
      mem_fn s1 xs = mem_fn s2 xs) ->
    Mem.store chunk m1 bw ofsw vw = Some m2 ->
    (forall b off,
      dep_mem b off (ds_zone (logic_deps_pred_verified p)) = true ->
      blk_of b <> bw \/ off + 1 <= ofsw \/ ofsw + size_chunk chunk <= off) ->
    eval_acsl_pred pure_fn mem_fn (cc_mem_to_logic_state blk_of m1) p =
      eval_acsl_pred pure_fn mem_fn (cc_mem_to_logic_state blk_of m2) p.
Proof.
  intros blk_of pure_fn mem_fn p chunk m1 m2 bw ofsw vw Hext Hstore Hdisj.
  apply (fixed_logic_deps_tapp_and_valid_satisfies_spec pure_fn mem_fn Hext).
  split.
  - intros b off Hdep. simpl. unfold cc_read_byte.
    specialize (Hdisj b off Hdep).
    rewrite (Mem.load_store_other chunk m1 bw ofsw vw m2 Hstore Mint8unsigned (blk_of b) off).
    + reflexivity.
    + change (size_chunk Mint8unsigned) with 1. exact Hdisj.
  - intros _ b. simpl.
    rewrite (Mem.nextblock_store _ _ _ _ _ _ Hstore). reflexivity.
Qed.

Theorem bridge_logic_deps_mem_unchanged_on :
  forall (blk_of : loc_id -> block) (p : KsaAnalysis.acsl_pred)
         (chunk : memory_chunk) (m1 m2 : mem) (bw : block) (ofsw : Z) (vw : val),
    Mem.store chunk m1 bw ofsw vw = Some m2 ->
    (forall b off,
      dep_mem b off (ds_zone (logic_deps_pred_verified p)) = true ->
      blk_of b <> bw \/ off + 1 <= ofsw \/ ofsw + size_chunk chunk <= off) ->
    Mem.unchanged_on
      (fun blk off => exists b, blk = blk_of b /\
        dep_mem b off (ds_zone (logic_deps_pred_verified p)) = true)
      m1 m2.
Proof.
  intros blk_of p chunk m1 m2 bw ofsw vw Hstore Hdisj.
  eapply Mem.store_unchanged_on; [exact Hstore |].
  intros i Hi [b [Hblk Hdep]].
  specialize (Hdisj b i Hdep).
  destruct Hdisj as [Hneq | [Hlo | Hhi]]; [congruence | lia | lia].
Qed.

(* 2.3 bit_utils align_up & struct_size_aligned over Ctypes.alignof & Mem.valid_access *)

Theorem bridge_align_up_compcert_alignof_valid_access :
  forall (m : mem) (chunk : memory_chunk) (b : block) (ofs : Z) (p : permission),
    let a := align_chunk chunk in
    let ofs' := align_up ofs a in
    0 < a /\
    ofs <= ofs' /\
    (a | ofs') /\
    (Mem.range_perm m b ofs' (ofs' + size_chunk chunk) Cur p ->
     Mem.valid_access m chunk b ofs' p).
Proof.
  intros m chunk b ofs p.
  set (a := align_chunk chunk).
  set (ofs' := align_up ofs a).
  assert (Ha : 0 < a).
  { unfold a. pose proof (align_chunk_pos chunk). lia. }
  assert (Hge : ofs <= ofs') by (apply align_up_ge; exact Ha).
  assert (Hdiv : (a | ofs')).
  { apply Z.mod_divide; [lia | apply align_up_divides; exact Ha]. }
  split; [exact Ha | split; [exact Hge | split; [exact Hdiv |]]].
  intro Hrp. split; [exact Hrp | exact Hdiv].
Qed.

Theorem bridge_c_int_alignof_and_struct_layout :
  forall (env : composite_env) (ts : list Ctypes.type),
    let fields := map (fun t => (Ctypes.sizeof env t, Ctypes.alignof env t)) ts in
    let '(sz, al) := struct_size_aligned fields in
    0 < al /\ 0 <= sz /\ (al | sz).
Proof.
  intros env ts.
  cbv zeta.
  set (fields := map (fun t => (Ctypes.sizeof env t, Ctypes.alignof env t)) ts).
  assert (Hnn : Forall (fun p => 0 <= fst p) fields).
  { unfold fields. rewrite Forall_map. apply Forall_forall.
    intros t _. simpl. pose proof (Ctypes.sizeof_pos env t). lia. }
  pose proof (struct_size_aligned_sound fields Hnn) as H.
  destruct (struct_size_aligned fields) as [sz al].
  destruct H as [Hal [Hsz Hmod]].
  split; [exact Hal | split; [exact Hsz | apply Z.mod_divide; [lia | exact Hmod]]].
Qed.

(* 2.4 Printing literal ranges, C-string byte encoding & IEEE-754 bit round-trip *)

Theorem bridge_printing_int_literal_compcert_repr :
  forall (k : c_int_kind) (v : Z),
    is_std_lit_kind k = true ->
    c_int_in_range k v = true ->
    parse_c_int_suffix (print_c_int_suffix k) = KOk k /\
    match k with
    | CIKInt => Int.signed (Int.repr v) = v
    | CIKUInt => Int.unsigned (Int.repr v) = v
    | CIKLong | CIKLongLong => Int64.signed (Int64.repr v) = v
    | CIKULong | CIKULongLong => Int64.unsigned (Int64.repr v) = v
    | _ => False
    end.
Proof.
  intros k v Hstd Hrng.
  destruct (c_int_literal_suffix_preserves_kind_and_range k v Hstd Hrng) as [Hsuf Hbounds].
  split; [exact Hsuf |].
  destruct k; simpl in Hstd; try discriminate.
  - apply Int.signed_repr.
    change Int.min_signed with (-2147483648).
    change Int.max_signed with 2147483647.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
  - apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
  - apply Int64.signed_repr.
    change Int64.min_signed with (-9223372036854775808).
    change Int64.max_signed with 9223372036854775807.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
  - apply Int64.unsigned_repr.
    change Int64.max_unsigned with 18446744073709551615.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
  - apply Int64.signed_repr.
    change Int64.min_signed with (-9223372036854775808).
    change Int64.max_signed with 9223372036854775807.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
  - apply Int64.unsigned_repr.
    change Int64.max_unsigned with 18446744073709551615.
    cbn [c_int_min c_int_max c_int_signed c_int_bits c_int_size] in Hbounds. lia.
Qed.

Theorem bridge_printing_c_string_byte_repr :
  forall (bs : list byte),
    let zs := map Byte.unsigned bs in
    decode_c_string (encode_c_string zs) = KOk zs /\
    map Byte.repr zs = bs.
Proof.
  intro bs. set (zs := map Byte.unsigned bs). split.
  - apply encode_c_string_roundtrip.
    unfold zs. rewrite Forall_map. apply Forall_forall.
    intros b _. pose proof (Byte.unsigned_range b) as Hr.
    change Byte.modulus with 256 in Hr. exact Hr.
  - unfold zs. rewrite map_map.
    induction bs as [| b rest IH]; simpl; [reflexivity |].
    rewrite Byte.repr_unsigned, IH. reflexivity.
Qed.

Theorem bridge_printing_float_bits_roundtrip :
  (forall f : float, Float.of_bits (Float.to_bits f) = f) /\
  (forall f32 : float32, Float32.of_bits (Float32.to_bits f32) = f32) /\
  Int64.unsigned (Float.to_bits b64_dbl_max) = F64_DBL_MAX /\
  Int.unsigned (Float32.to_bits b32_sqrt2_rne) = F32_SQRT2_RNE.
Proof.
  split; [apply Float.of_to_bits |].
  split; [apply Float32.of_to_bits |].
  split; vm_compute; reflexivity.
Qed.

(* 2.5 Dangling-else control-flow divergence over ClightBigstep.exec_stmt *)

Definition cl_id_a : ident := 1%positive.
Definition cl_id_b : ident := 2%positive.
Definition cl_id_d : ident := 3%positive.
Definition cl_id_x : ident := 4%positive.
Definition cl_tint : Ctypes.type := Tint I32 Signed noattr.

Definition clight_dangling_braced : Clight.statement :=
  Sifthenelse (Etempvar cl_id_a cl_tint)
    (Sloop
      (Sifthenelse (Etempvar cl_id_b cl_tint)
        (Sifthenelse (Etempvar cl_id_d cl_tint) Sbreak Sskip)
        Sbreak)
      Sskip)
    (Sset cl_id_x (Econst_int (Int.repr 2) cl_tint)).

Definition clight_dangling_unbraced : Clight.statement :=
  Sifthenelse (Etempvar cl_id_a cl_tint)
    (Sloop
      (Sifthenelse (Etempvar cl_id_b cl_tint)
        (Sifthenelse (Etempvar cl_id_d cl_tint)
          Sbreak
          (Sset cl_id_x (Econst_int (Int.repr 2) cl_tint)))
        Sbreak)
      Sskip)
    Sskip.

Definition clight_dangling_le0 : Clight.temp_env :=
  PTree.set cl_id_x (Vint Int.zero)
    (PTree.set cl_id_d (Vint Int.zero)
      (PTree.set cl_id_b (Vint Int.one)
        (PTree.set cl_id_a (Vint Int.zero) (PTree.empty val)))).

Theorem bridge_dangling_else_clight_bigstep :
  forall (fe : Clight.genv -> Clight.function -> list val ->
               mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
         (ge : Clight.genv) (e : Clight.env) (m : mem),
    exists le_braced le_unbraced,
      ClightBigstep.exec_stmt fe ge e clight_dangling_le0 m
        clight_dangling_braced E0 le_braced m Out_normal /\
      ClightBigstep.exec_stmt fe ge e clight_dangling_le0 m
        clight_dangling_unbraced E0 le_unbraced m Out_normal /\
      le_braced ! cl_id_x = Some (Vint (Int.repr 2)) /\
      le_unbraced ! cl_id_x = Some (Vint Int.zero) /\
      le_braced ! cl_id_x <> le_unbraced ! cl_id_x /\
      parse_c_stmt (print_c_stmt witness_dangling_else_loop) = KOk witness_dangling_else_loop /\
      parse_c_stmt (print_c_stmt_upstream witness_dangling_else_loop) <> KOk witness_dangling_else_loop.
Proof.
  intros fe ge e m.
  exists (PTree.set cl_id_x (Vint (Int.repr 2)) clight_dangling_le0).
  exists clight_dangling_le0.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
    + eapply eval_Etempvar. reflexivity.
    + reflexivity.
    + eapply exec_Sset. apply eval_Econst_int.
  - eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
    + eapply eval_Etempvar. reflexivity.
    + reflexivity.
    + apply exec_Sskip.
  - reflexivity.
  - reflexivity.
  - discriminate.
  - reflexivity.
  - discriminate.
Qed.

(* ========================================================================= *)
(* Pillar 3: Libc Core, Math & POSIX over Memory / Memdata / Floats / Flocq  *)
(* ========================================================================= *)

(* 3.1 memset / memchr / memcpy / memmove over CompCert Memory *)

Theorem bridge_memset_memchr_compcert_store_load :
  forall (m m_u m_s : mem) (b : block) (ofs c : Z),
    (Mem.store Mint8unsigned m b ofs (Vint (Int.repr c)) = Some m_u ->
     Mem.load Mint8unsigned m_u b ofs = Some (Vint (Int.repr (c99_uchar_of_int c)))) /\
    (Mem.store Mint8signed m b ofs (Vint (Int.repr c)) = Some m_s ->
     Mem.load Mint8signed m_s b ofs = Some (Vint (Int.repr (c99_schar_of_int c)))) /\
    (c99_schar_of_int 255 = -1 /\
     c99_uchar_of_int 255 = 255 /\
     c99_uchar_of_int (-1) = 255 /\
     memchr_idx_upstream [(-1); 0; 0; 0] 255 = None /\
     memchr_idx_verified [(-1); 0; 0; 0] 255 = Some 0%nat).
Proof.
  intros m m_u m_s b ofs c.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intro Hs.
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs).
    simpl. f_equal. f_equal.
    unfold c99_uchar_of_int.
    apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_zero_ext by lia.
    rewrite !Int.testbit_repr by lia.
    rewrite Byte.unsigned_repr_eq.
    change Byte.modulus with (Z.pow 2 8).
    destruct (zlt i 8).
    + rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    + rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  - intro Hs.
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs).
    simpl. f_equal. f_equal.
    unfold c99_schar_of_int.
    apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_sign_ext by exact Hi.
    destruct (zlt i 8) as [Hlt | Hge];
      rewrite !Int.testbit_repr by lia;
      rewrite Byte.bits_signed by lia;
      change Byte.zwordsize with 8;
      destruct (zlt i 8); try lia;
      rewrite Byte.testbit_repr by (change Byte.zwordsize with 8; lia); reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem bridge_memset_memcpy_memmove_loadbytes_frame :
  forall (m m_set m_cpy : mem) (b_dst b_src : block)
         (ofs_dst ofs_src : Z) (n : nat) (c : Z) (bs : list memval),
    (let fill := repeat (Byte (Byte.repr c)) n in
     Mem.storebytes m b_dst ofs_dst fill = Some m_set ->
     Mem.loadbytes m_set b_dst ofs_dst (Z.of_nat n) = Some fill /\
     Mem.unchanged_on
       (fun b' i => b' <> b_dst \/ i < ofs_dst \/ ofs_dst + Z.of_nat n <= i)
       m m_set /\
     (forall b' ofs' len,
       0 <= len ->
       b' <> b_dst \/ ofs' + len <= ofs_dst \/ ofs_dst + Z.of_nat n <= ofs' ->
       Mem.loadbytes m_set b' ofs' len = Mem.loadbytes m b' ofs' len)) /\
    (Mem.loadbytes m b_src ofs_src (Z.of_nat n) = Some bs ->
     length bs = n ->
     Mem.storebytes m b_dst ofs_dst bs = Some m_cpy ->
     Mem.loadbytes m_cpy b_dst ofs_dst (Z.of_nat n) = Some bs /\
     Mem.unchanged_on
       (fun b' i => b' <> b_dst \/ i < ofs_dst \/ ofs_dst + Z.of_nat n <= i)
       m m_cpy /\
     (forall b' ofs' len,
       0 <= len ->
       b' <> b_dst \/ ofs' + len <= ofs_dst \/ ofs_dst + Z.of_nat n <= ofs' ->
       Mem.loadbytes m_cpy b' ofs' len = Mem.loadbytes m b' ofs' len)).
Proof.
  intros m m_set m_cpy b_dst b_src ofs_dst ofs_src n c bs.
  split.
  - intros fill Hs.
    assert (Hlen : length fill = n) by (unfold fill; apply repeat_length).
    split; [| split].
    + rewrite <- Hlen. eapply Mem.loadbytes_storebytes_same. exact Hs.
    + eapply Mem.storebytes_unchanged_on; [exact Hs |].
      rewrite Hlen. intros i Hi [Hne | [Hlo | Hhi]]; [congruence | lia | lia].
    + intros b' ofs' len Hnn Hdisj.
      eapply Mem.loadbytes_storebytes_other; [exact Hs | lia |].
      rewrite Hlen. exact Hdisj.
  - intros Hlb Hlen Hs.
    split; [| split].
    + rewrite <- Hlen. eapply Mem.loadbytes_storebytes_same. exact Hs.
    + eapply Mem.storebytes_unchanged_on; [exact Hs |].
      rewrite Hlen. intros i Hi [Hne | [Hlo | Hhi]]; [congruence | lia | lia].
    + intros b' ofs' len Hnn Hdisj.
      eapply Mem.loadbytes_storebytes_other; [exact Hs | lia |].
      rewrite Hlen. exact Hdisj.
Qed.

(* 3.2 imaxdiv overflow boundary over Int64.divs / Int64.mods / Cop.sem_div *)

Lemma sem_cast_long_signed_id : forall x m,
  Cop.sem_cast (Vlong x) (Tlong Signed noattr) (Tlong Signed noattr) m = Some (Vlong x).
Proof. intros x m. reflexivity. Qed.

Theorem bridge_imaxdiv_compcert_int64_divs :
  forall (m : mem),
    (forall n d,
      Int64.min_signed <= n <= Int64.max_signed ->
      Int64.min_signed <= d <= Int64.max_signed ->
      imaxdiv_pre_verified n d = true ->
      imaxdiv_exec_verified n d =
        KOk (Int64.signed (Int64.divs (Int64.repr n) (Int64.repr d)),
             Int64.signed (Int64.mods (Int64.repr n) (Int64.repr d))) /\
      Cop.sem_div (Vlong (Int64.repr n)) (Tlong Signed noattr)
                  (Vlong (Int64.repr d)) (Tlong Signed noattr) m =
        Some (Vlong (Int64.divs (Int64.repr n) (Int64.repr d)))) /\
    (imaxdiv_pre_upstream 0 (-1) = false /\
     imaxdiv_pre_verified 0 (-1) = true /\
     Int64.signed (Int64.divs Int64.zero Int64.mone) = 0 /\
     Cop.sem_div (Vlong Int64.zero) (Tlong Signed noattr)
                 (Vlong Int64.mone) (Tlong Signed noattr) m = Some (Vlong Int64.zero)) /\
    (imaxdiv_pre_verified Int64.min_signed (-1) = false /\
     Cop.sem_div (Vlong (Int64.repr Int64.min_signed)) (Tlong Signed noattr)
                 (Vlong Int64.mone) (Tlong Signed noattr) m = None).
Proof.
  intro m. split; [intros n d Hn Hd Hpre; split | split; [split; [| split; [| split]] | split]].
  - destruct (proj1 fixed_imaxdiv_renameat_perror_satisfies_spec n d Hn Hd Hpre)
      as [q [r [Hexec [Hq [Hr Heq]]]]].
    unfold imaxdiv_exec_verified in *. rewrite Hpre in *.
    inversion Hexec; subst q r.
    unfold Int64.divs, Int64.mods.
    rewrite (Int64.signed_repr n Hn), (Int64.signed_repr d Hd).
    rewrite (Int64.signed_repr (Z.quot n d) Hq), (Int64.signed_repr (Z.rem n d) Hr).
    reflexivity.
  - unfold imaxdiv_pre_verified in Hpre.
    rewrite andb_true_iff, !negb_true_iff, Z.eqb_neq, andb_false_iff, !Z.eqb_neq in Hpre.
    destruct Hpre as [Hdz Hnoovf].
    unfold Cop.sem_div, Cop.sem_binarith.
    change (Cop.classify_binarith (Tlong Signed noattr) (Tlong Signed noattr))
      with (Cop.bin_case_l Signed).
    change (Cop.binarith_type (Cop.bin_case_l Signed)) with (Tlong Signed noattr).
    rewrite !sem_cast_long_signed_id.
    pose proof (Int64.eq_spec (Int64.repr d) Int64.zero) as Ez.
    destruct (Int64.eq (Int64.repr d) Int64.zero).
    + exfalso. apply Hdz. rewrite <- (Int64.signed_repr d Hd), Ez. reflexivity.
    + pose proof (Int64.eq_spec (Int64.repr n) (Int64.repr Int64.min_signed)) as En.
      destruct (Int64.eq (Int64.repr n) (Int64.repr Int64.min_signed)).
      * pose proof (Int64.eq_spec (Int64.repr d) Int64.mone) as Ed.
        destruct (Int64.eq (Int64.repr d) Int64.mone).
        -- exfalso.
           assert (Hnmin : n = Int64.min_signed).
           { rewrite <- (Int64.signed_repr n Hn), En. reflexivity. }
           assert (Hdm1 : d = -1).
           { rewrite <- (Int64.signed_repr d Hd), Ed. reflexivity. }
           destruct Hnoovf; contradiction.
        -- reflexivity.
      * reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold Cop.sem_div, Cop.sem_binarith.
    change (Cop.classify_binarith (Tlong Signed noattr) (Tlong Signed noattr))
      with (Cop.bin_case_l Signed).
    change (Cop.binarith_type (Cop.bin_case_l Signed)) with (Tlong Signed noattr).
    rewrite !sem_cast_long_signed_id.
    vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold Cop.sem_div, Cop.sem_binarith.
    change (Cop.classify_binarith (Tlong Signed noattr) (Tlong Signed noattr))
      with (Cop.bin_case_l Signed).
    change (Cop.binarith_type (Cop.bin_case_l Signed)) with (Tlong Signed noattr).
    rewrite !sem_cast_long_signed_id.
    vm_compute. reflexivity.
Qed.

(* 3.3 frexp / sqrt / __finite over CompCert Floats & Flocq *)

Theorem bridge_frexp_compcert_float_cmp :
  Int64.unsigned (Float.to_bits b64_neg_two) = F64_NEG_TWO /\
  Int64.unsigned (Float.to_bits b64_neg_half) = F64_NEG_HALF /\
  Float.cmp Clt b64_neg_half (Float.of_bits (Int64.repr F64_POS_HALF)) = true /\
  Float.cmp Ceq (Float.abs b64_neg_half) (Float.of_bits (Int64.repr F64_POS_HALF)) = true /\
  frexp_post_verified b64_neg_two b64_neg_half /\
  ~ frexp_post_upstream b64_neg_half.
Proof.
  destruct refute_frexp_post_upstream_b64 as [Hver [_ Href]].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [exact Hver | exact Href].
Qed.

Theorem bridge_sqrt_compcert_float_sqrt :
  Int.unsigned (Float32.to_bits (Float32.sqrt b32_pos_two)) = F32_SQRT2_RNE /\
  Float32.cmp Ceq (Float32.sqrt b32_pos_two) b32_sqrt2_rne = true /\
  ~ sqrt_post_upstream b32_pos_two (Float32.sqrt b32_pos_two) /\
  ~ sqrt_post_upstream b64_pos_two (Float.sqrt b64_pos_two) /\
  (forall x : float,
    match x with
    | B754_zero _ _ _ | B754_finite _ _ false _ _ _ => True
    | _ => False
    end ->
    is_finite 53 1024 (Float.sqrt x) = true /\
    B2R 53 1024 (Float.sqrt x) =
      round radix2 (SpecFloat.fexp 53 1024)
        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
        (R_sqrt.sqrt (B2R 53 1024 x))) /\
  (forall x : float32,
    match x with
    | B754_zero _ _ _ | B754_finite _ _ false _ _ _ => True
    | _ => False
    end ->
    is_finite 24 128 (Float32.sqrt x) = true /\
    B2R 24 128 (Float32.sqrt x) =
      round radix2 (SpecFloat.fexp 24 128)
        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
        (R_sqrt.sqrt (B2R 24 128 x))).
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply refute_sqrt_post_upstream_b32.
  - apply refute_sqrt_post_upstream_b64.
  - intros x Hnn. split.
    + unfold Float.sqrt.
      destruct (Bsqrt_correct 53 1024 eq_refl eq_refl Float.unop_nan BinarySingleNaN.mode_NE x)
        as [_ [Hfin _]].
      etransitivity; [exact Hfin |].
      destruct x as [s | s | s pl Hpl | s m e Hb];
        try contradiction; [reflexivity | destruct s; [contradiction | reflexivity]].
    + unfold Float.sqrt.
      destruct (Bsqrt_correct 53 1024 eq_refl eq_refl Float.unop_nan BinarySingleNaN.mode_NE x)
        as [Hval _].
      exact Hval.
  - intros x Hnn. split.
    + unfold Float32.sqrt.
      destruct (Bsqrt_correct 24 128 eq_refl eq_refl Float32.unop_nan BinarySingleNaN.mode_NE x)
        as [_ [Hfin _]].
      etransitivity; [exact Hfin |].
      destruct x as [s | s | s pl Hpl | s m e Hb];
        try contradiction; [reflexivity | destruct s; [contradiction | reflexivity]].
    + unfold Float32.sqrt.
      destruct (Bsqrt_correct 24 128 eq_refl eq_refl Float32.unop_nan BinarySingleNaN.mode_NE x)
        as [Hval _].
      exact Hval.
Qed.

Lemma bits_of_b64_in_u64_range : forall x : float,
  0 <= bits_of_b64 x <= Int64.max_unsigned.
Proof.
  intro x.
  pose proof (bits_of_binary_float_range 52 11 ltac:(lia) ltac:(lia) x) as Hr.
  change (bits_of_binary_float 52 11 x) with (bits_of_b64 x) in Hr.
  change Int64.max_unsigned with 18446744073709551615.
  change (Z.pow 2 (52 + 11 + 1)) with 18446744073709551616 in Hr.
  lia.
Qed.

Theorem bridge_finite_double_compcert_to_bits :
  (forall x : float,
    finite_double_verified (Int64.unsigned (Float.to_bits x)) = is_finite 53 1024 x) /\
  finite_double_verified (Int64.unsigned (Float.to_bits b64_dbl_max)) = true /\
  finite_double_upstream (Int64.unsigned (Float.to_bits b64_dbl_max)) = false /\
  Float.cmp Clt b64_dbl_max (Float.of_bits (Int64.repr F64_POS_INF)) = true.
Proof.
  split; [| split; [| split]].
  - intro x. unfold Float.to_bits.
    rewrite Int64.unsigned_repr by apply bits_of_b64_in_u64_range.
    apply finite_double_verified_iff_flocq.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* 3.4 atomic_load signedness & be_cas byte order over Int/Int64 & Memdata *)

Theorem bridge_atomic_load_compcert_int :
  (forall raw : Z,
    atomic_load_verified CIKInt raw = Int.signed (Int.repr raw) /\
    atomic_load_verified CIKUInt raw = Int.unsigned (Int.repr raw) /\
    atomic_load_verified CIKLong raw = Int64.signed (Int64.repr raw) /\
    atomic_load_verified CIKULong raw = Int64.unsigned (Int64.repr raw)) /\
  (atomic_load_verified CIKInt 4294967295 = Int.signed (Int.repr 4294967295) /\
   atomic_load_upstream CIKInt 4294967295 = Int.unsigned (Int.repr 4294967295) /\
   atomic_load_upstream CIKInt 4294967295 <> Int.signed (Int.repr 4294967295)).
Proof.
  split.
  - intro raw. split; [| split; [| split]].
    + unfold atomic_load_verified. cbv zeta.
      replace (c_int_bits CIKInt) with 32 by reflexivity.
      replace (c_int_signed CIKInt) with true by reflexivity.
      rewrite Int.signed_repr_eq.
      replace (Z.pow 2 32 - 1) with (Z.ones 32) by reflexivity.
      rewrite Z.land_ones by lia.
      change (Z.pow 2 32) with Int.modulus.
      change (Z.pow 2 (32 - 1)) with Int.half_modulus.
      destruct (zlt (raw mod Int.modulus) Int.half_modulus) as [Hlt | Hge];
      destruct (Z.leb Int.half_modulus (raw mod Int.modulus)) eqn:Hle.
      * apply Z.leb_le in Hle. lia.
      * reflexivity.
      * reflexivity.
      * apply Z.leb_gt in Hle. lia.
    + unfold atomic_load_verified. cbv zeta.
      replace (c_int_bits CIKUInt) with 32 by reflexivity.
      replace (c_int_signed CIKUInt) with false by reflexivity.
      rewrite Int.unsigned_repr_eq.
      replace (Z.pow 2 32 - 1) with (Z.ones 32) by reflexivity.
      rewrite Z.land_ones by lia.
      reflexivity.
    + unfold atomic_load_verified. cbv zeta.
      replace (c_int_bits CIKLong) with 64 by reflexivity.
      replace (c_int_signed CIKLong) with true by reflexivity.
      rewrite Int64.signed_repr_eq.
      replace (Z.pow 2 64 - 1) with (Z.ones 64) by reflexivity.
      rewrite Z.land_ones by lia.
      change (Z.pow 2 64) with Int64.modulus.
      change (Z.pow 2 (64 - 1)) with Int64.half_modulus.
      destruct (zlt (raw mod Int64.modulus) Int64.half_modulus) as [Hlt | Hge];
      destruct (Z.leb Int64.half_modulus (raw mod Int64.modulus)) eqn:Hle.
      * apply Z.leb_le in Hle. lia.
      * reflexivity.
      * reflexivity.
      * apply Z.leb_gt in Hle. lia.
    + unfold atomic_load_verified. cbv zeta.
      replace (c_int_bits CIKULong) with 64 by reflexivity.
      replace (c_int_signed CIKULong) with false by reflexivity.
      rewrite Int64.unsigned_repr_eq.
      replace (Z.pow 2 64 - 1) with (Z.ones 64) by reflexivity.
      rewrite Z.land_ones by lia.
      reflexivity.
  - split; [vm_compute; reflexivity | split; [vm_compute; reflexivity | vm_compute; discriminate]].
Qed.

Lemma u64_byte_eq_mod : forall v k,
  0 <= k ->
  u64_byte v (8 * k) = (v / Z.pow 2 (8 * k)) mod 256.
Proof.
  intros v k Hk. unfold u64_byte.
  rewrite Z.shiftr_div_pow2 by lia.
  change 255 with (Z.ones 8).
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

Lemma byte_repr_mod256 : forall x,
  Byte.repr (x mod 256) = Byte.repr x.
Proof.
  intro x. apply Byte.eqm_samerepr.
  unfold Byte.eqm. change Byte.modulus with 256.
  unfold Zbits.eqmod. exists (-(x / 256)).
  pose proof (Z.div_mod x 256 ltac:(lia)). lia.
Qed.

Theorem bridge_be_cas_compcert_memdata :
  (forall v : Z,
    0 <= v < Z.pow 2 32 ->
    map Byte.repr (be_cas_desired_bytes_verified v 4%nat) =
      rev (Memdata.bytes_of_int 4%nat v) /\
    Memdata.encode_val Mint32 (Vint (Int.repr v)) =
      Memdata.inj_bytes (rev (map Byte.repr (be_cas_desired_bytes_verified v 4%nat))) /\
    Memdata.decode_val Mint32
      (Memdata.inj_bytes (rev (map Byte.repr (be_cas_desired_bytes_verified v 4%nat)))) =
      Vint (Int.repr v)) /\
  (Memdata.decode_val Mint32
     (Memdata.inj_bytes (rev (map Byte.repr (be_cas_desired_bytes_upstream 2 4%nat)))) =
     Vint Int.zero /\
   Memdata.decode_val Mint32
     (Memdata.inj_bytes (rev (map Byte.repr (be_cas_desired_bytes_verified 2 4%nat)))) =
     Vint (Int.repr 2) /\
   Vint Int.zero <> Vint (Int.repr 2)).
Proof.
  split.
  - intros v Hv.
    assert (Hbe :
      map Byte.repr (be_cas_desired_bytes_verified v 4%nat) =
        rev (Memdata.bytes_of_int 4%nat v)).
    { unfold be_cas_desired_bytes_verified, u64_to_be_bytes.
      cbn [skipn Nat.sub map Memdata.bytes_of_int rev app].
      assert (H0 : u64_byte v 0 = v mod 256).
      { change 0 with (8 * 0). rewrite u64_byte_eq_mod by lia.
        change (2 ^ (8 * 0)) with 1. rewrite Z.div_1_r. reflexivity. }
      assert (H8 : u64_byte v 8 = (v / 256) mod 256) by (exact (u64_byte_eq_mod v 1 ltac:(lia))).
      assert (H16 : u64_byte v 16 = (v / 65536) mod 256) by (exact (u64_byte_eq_mod v 2 ltac:(lia))).
      assert (H24 : u64_byte v 24 = (v / 16777216) mod 256) by (exact (u64_byte_eq_mod v 3 ltac:(lia))).
      rewrite H0, H8, H16, H24, !byte_repr_mod256.
      rewrite !Z.div_div by lia.
      change (256 * 256) with 65536.
      change (65536 * 256) with 16777216.
      reflexivity. }
    assert (Henc :
      Memdata.encode_val Mint32 (Vint (Int.repr v)) =
        Memdata.inj_bytes (rev (map Byte.repr (be_cas_desired_bytes_verified v 4%nat)))).
    { rewrite Hbe, rev_involutive.
      unfold Memdata.encode_val, Memdata.encode_int, Memdata.rev_if_be.
      change Archi.big_endian with false.
      change (size_chunk_nat Mint32) with 4%nat.
      rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; change (Z.pow 2 32) with 4294967296 in Hv; lia).
      reflexivity. }
    split; [exact Hbe | split; [exact Henc |]].
    rewrite <- Henc.
    pose proof (Memdata.decode_encode_val_general (Vint (Int.repr v)) Mint32 Mint32) as Hdec.
    simpl in Hdec. exact Hdec.
  - split; [vm_compute; reflexivity | split; [vm_compute; reflexivity | discriminate]].
Qed.

(* 3.5 POSIX msgrcv / ctime_r / strftime frame soundness over Mem.unchanged_on *)

Definition outside_zone (blk_of : loc_id -> block) (z : zone) : block -> Z -> Prop :=
  fun blk ofs => forall b, blk = blk_of b -> zone_mem b ofs z = false.

Lemma bridge_zone_storebytes_unchanged_on :
  forall (blk_of : loc_id -> block) (z : zone) (b : loc_id)
         (ofs : Z) (bytes : list memval) (m m' : mem),
    (forall b1 b2, blk_of b1 = blk_of b2 -> b1 = b2) ->
    Mem.storebytes m (blk_of b) ofs bytes = Some m' ->
    zone_sub [mk_byte_range b ofs (ofs + Z.of_nat (length bytes))] z ->
    Mem.unchanged_on (outside_zone blk_of z) m m'.
Proof.
  intros blk_of z b ofs bytes m m' Hinj Hs Hsub.
  eapply Mem.storebytes_unchanged_on; [exact Hs |].
  intros i Hi Hout.
  specialize (Hout b eq_refl).
  assert (Hin : zone_mem b i [mk_byte_range b ofs (ofs + Z.of_nat (length bytes))] = true).
  { simpl. rewrite orb_false_r. unfold in_byte_range. simpl.
    rewrite Z.eqb_refl, andb_true_l, andb_true_iff, Z.leb_le, Z.ltb_lt.
    lia. }
  specialize (Hsub b i Hin).
  congruence.
Qed.

Theorem bridge_posix_msgrcv_ctime_r_strftime_mem_unchanged_on :
  forall (blk_of : loc_id -> block),
    (forall b1 b2, blk_of b1 = blk_of b2 -> b1 = b2) ->
    (forall msgp_loc msgsz bytes m m',
      0 <= msgsz ->
      Z.of_nat (length bytes) <= c_int_size CIKLong + msgsz ->
      Mem.storebytes m (blk_of msgp_loc) 0 bytes = Some m' ->
      Mem.unchanged_on (outside_zone blk_of (msgrcv_assigns_verified msgp_loc msgsz)) m m' /\
      (0 < msgsz ->
       outside_zone blk_of (msgrcv_assigns_upstream msgp_loc msgsz)
         (blk_of msgp_loc) (c_int_size CIKLong + msgsz - 1))) /\
    (forall buf bytes m m',
      Z.of_nat (length bytes) <= 26 ->
      Mem.storebytes m (blk_of buf) 0 bytes = Some m' ->
      Mem.unchanged_on (outside_zone blk_of (ctime_r_assigns_verified buf)) m m' /\
      outside_zone blk_of (ctime_r_assigns_upstream buf) (blk_of buf) 1) /\
    (forall buf max bytes m m',
      0 <= max ->
      Z.of_nat (length bytes) <= max ->
      Mem.storebytes m (blk_of buf) 0 bytes = Some m' ->
      Mem.unchanged_on (outside_zone blk_of (strftime_assigns_verified buf max)) m m').
Proof.
  intros blk_of Hinj. split; [| split].
  - intros msgp_loc msgsz bytes m m' Hsz Hlen Hs.
    split.
    + eapply bridge_zone_storebytes_unchanged_on; [exact Hinj | exact Hs |].
      intros b' off' Hin.
      simpl in Hin. rewrite orb_false_r in Hin.
      unfold in_byte_range in Hin. simpl in Hin.
      rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hin.
      destruct Hin as [[-> Hlo] Hhi].
      apply msgrcv_verified_covers_mtype_and_mtext; lia.
    + intros Hpos b' Heq. apply Hinj in Heq. subst b'.
      exact (proj1 (msgrcv_upstream_unsound_mtext_offset msgp_loc msgsz Hpos)).
  - intros buf bytes m m' Hlen Hs.
    split.
    + eapply bridge_zone_storebytes_unchanged_on; [exact Hinj | exact Hs |].
      intros b' off' Hin.
      simpl in Hin. rewrite orb_false_r in Hin.
      unfold in_byte_range in Hin. simpl in Hin.
      rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hin.
      destruct Hin as [[-> Hlo] Hhi].
      apply ctime_r_verified_covers_26_bytes. lia.
    + intros b' Heq. apply Hinj in Heq. subst b'.
      exact (proj1 (ctime_r_upstream_unsound_byte1 buf)).
  - intros buf max bytes m m' Hmax Hlen Hs.
    eapply bridge_zone_storebytes_unchanged_on; [exact Hinj | exact Hs |].
    intros b' off' Hin.
    simpl in Hin. rewrite orb_false_r in Hin.
    unfold in_byte_range in Hin. simpl in Hin.
    rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hin.
    destruct Hin as [[-> Hlo] Hhi].
    unfold strftime_assigns_verified. simpl. rewrite orb_false_r.
    unfold in_byte_range. simpl.
    rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt.
    lia.
Qed.

(* 3.6 __builtin_add_overflow (signed 32-bit & 64-bit) over Int / Int64 & c_int_in_range *)

Definition builtin_sadd_overflow_i32 (a b : int) : bool * int :=
  (negb (c_int_in_range CIKInt (Int.signed a + Int.signed b)), Int.add a b).

Definition builtin_sadd_overflow_i64 (a b : int64) : bool * int64 :=
  (negb (c_int_in_range CIKLong (Int64.signed a + Int64.signed b)), Int64.add a b).

Theorem bridge_builtin_add_overflow_i32 :
  (forall a b : int,
    (fst (builtin_sadd_overflow_i32 a b) = false <->
     c_int_in_range CIKInt (Int.signed a + Int.signed b) = true) /\
    (fst (builtin_sadd_overflow_i32 a b) = false <->
     Int.signed (snd (builtin_sadd_overflow_i32 a b)) = Int.signed a + Int.signed b)) /\
  (fst (builtin_sadd_overflow_i32 (Int.repr Int.max_signed) Int.one) = true /\
   Int.signed (snd (builtin_sadd_overflow_i32 (Int.repr Int.max_signed) Int.one)) =
     Int.min_signed).
Proof.
  split.
  - intros a b. unfold builtin_sadd_overflow_i32. simpl. split.
    + rewrite negb_false_iff. reflexivity.
    + rewrite negb_false_iff, c_int_in_range_iff.
      change (c_int_min CIKInt) with Int.min_signed.
      change (c_int_max CIKInt) with Int.max_signed.
      split.
      * intro Hrng. rewrite Int.add_signed, Int.signed_repr by exact Hrng. reflexivity.
      * intro Heq. rewrite <- Heq. apply Int.signed_range.
  - vm_compute. split; reflexivity.
Qed.

Theorem bridge_builtin_add_overflow_i64 :
  (forall a b : int64,
    (fst (builtin_sadd_overflow_i64 a b) = false <->
     c_int_in_range CIKLong (Int64.signed a + Int64.signed b) = true) /\
    (fst (builtin_sadd_overflow_i64 a b) = false <->
     Int64.signed (snd (builtin_sadd_overflow_i64 a b)) = Int64.signed a + Int64.signed b)) /\
  (fst (builtin_sadd_overflow_i64 (Int64.repr Int64.max_signed) Int64.one) = true /\
   Int64.signed (snd (builtin_sadd_overflow_i64 (Int64.repr Int64.max_signed) Int64.one)) =
     Int64.min_signed).
Proof.
  split.
  - intros a b. unfold builtin_sadd_overflow_i64. simpl. split.
    + rewrite negb_false_iff. reflexivity.
    + rewrite negb_false_iff, c_int_in_range_iff.
      change (c_int_min CIKLong) with Int64.min_signed.
      change (c_int_max CIKLong) with Int64.max_signed.
      split.
      * intro Hrng. rewrite Int64.add_signed, Int64.signed_repr by exact Hrng. reflexivity.
      * intro Heq. rewrite <- Heq. apply Int64.signed_range.
  - vm_compute. split; reflexivity.
Qed.
