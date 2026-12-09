From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers.
From KernelStdlibAuxVerified Require Import KsaBase.
Import ListNotations.

Open Scope Z_scope.

(** * KsaLibcCore: Verified Core C99 share/libc Contracts and Stubs (Stage 47)

    Formal models, executable verified implementations, faithful upstream models,
    universally quantified soundness theorems, and concrete counterexample
    refutations for all 8 confirmed live defects in Frama-C share/libc core:
      - KSA-LIBC-CORE-01 (#396): memset / memchr unsigned-char byte conversion
      - KSA-LIBC-CORE-02 (#397): stdio.h ftell/fseek/fsetpos/ungetc/fgetpos
      - KSA-LIBC-CORE-03 (#398): strlen/strnlen non-negative nstring & stpncpy/strncat
      - KSA-LIBC-CORE-04 (#399): strto*/wcsto* errno frame & cannot_convert
      - KSA-LIBC-CORE-05 (#401): stdlib/string/stdio missing assigns & strerror aliasing
      - KSA-LIBC-CORE-06 (#403): wchar/argz missing out-parameter assigns
      - KSA-LIBC-CORE-07 (#405): C stub divergences (strcasecmp, isblank, __fc_v_scanf)
      - KSA-LIBC-CORE-08 (#407): imaxdiv, renameat, perror preconditions & stderr frame
*)

(** ** 0. Shared Constants, Memory Helpers, and Frame Lemmas *)

Definition ERRNO_OK : Z := 0.
Definition ERRNO_EPERM : Z := 1.
Definition ERRNO_ENOENT : Z := 2.
Definition ERRNO_EINTR : Z := 4.
Definition ERRNO_EIO : Z := 5.
Definition ERRNO_ENXIO : Z := 6.
Definition ERRNO_EBADF : Z := 9.
Definition ERRNO_EAGAIN : Z := 11.
Definition ERRNO_ENOMEM : Z := 12.
Definition ERRNO_EINVAL : Z := 22.
Definition ERRNO_EFBIG : Z := 27.
Definition ERRNO_ENOSPC : Z := 28.
Definition ERRNO_ESPIPE : Z := 29.
Definition ERRNO_EPIPE : Z := 32.
Definition ERRNO_ERANGE : Z := 34.
Definition ERRNO_EOVERFLOW : Z := 75.
Definition ERRNO_EILSEQ : Z := 84.

Definition EOF_VAL : Z := -1.
Definition AT_FDCWD : Z := -100.
Definition FC_MAX_OPEN_FILES : Z := 1024.

(* Additional abstract location IDs disjoint from KsaBase (1..7) *)
Definition LOC_RANDOM48_COUNTER : loc_id := 10.
Definition LOC_XSUBI : loc_id := 11.
Definition LOC_MEMPTR : loc_id := 12.
Definition LOC_STRINGP : loc_id := 13.
Definition LOC_STRINGP_BUF : loc_id := 14.
Definition LOC_FC_STRERROR : loc_id := 15.
Definition LOC_FC_STRSIGNAL : loc_id := 16.
Definition LOC_CTERMID_BUF : loc_id := 17.
Definition LOC_MBS_DST : loc_id := 18.
Definition LOC_MBS_SRC_PTR : loc_id := 19.
Definition LOC_WCSXFRM_DST : loc_id := 20.
Definition LOC_ARGZ_PTR : loc_id := 21.
Definition LOC_ARGZ_LEN : loc_id := 22.
Definition LOC_ARGZ_ARGV : loc_id := 23.
Definition LOC_ENDPTR : loc_id := 24.
Definition LOC_STDIO_STREAM : loc_id := 25.

Definition slot_range (loc : loc_id) : byte_range :=
  mk_byte_range loc 0 1.

Definition span_range (loc : loc_id) (n : Z) : byte_range :=
  mk_byte_range loc 0 n.

Definition mem_empty : mem_state :=
  fun _ _ => None.

Definition mem_write (s : mem_state) (b off v : Z) : mem_state :=
  fun b' off' =>
    if Z.eqb b' b && Z.eqb off' off then Some v else s b' off'.

Lemma mem_write_same : forall s b off v,
  mem_write s b off v b off = Some v.
Proof.
  intros s b off v. unfold mem_write.
  rewrite !Z.eqb_refl. reflexivity.
Qed.

Lemma mem_write_other : forall s b off v b' off',
  (b' <> b \/ off' <> off) ->
  mem_write s b off v b' off' = s b' off'.
Proof.
  intros s b off v b' off' Hneq. unfold mem_write.
  destruct (Z.eqb b' b) eqn:Hb; destruct (Z.eqb off' off) eqn:Ho; simpl; try reflexivity.
  apply Z.eqb_eq in Hb. apply Z.eqb_eq in Ho. lia.
Qed.

Lemma frame_sound_mem_write : forall s b off v z,
  zone_mem b off z = true ->
  frame_sound z s (mem_write s b off v).
Proof.
  intros s b off v z Hin b' off' Hnot.
  apply mem_write_other.
  destruct (Z.eq_dec b' b) as [-> | Hb]; [| left; exact Hb].
  destruct (Z.eq_dec off' off) as [-> | Ho]; [| right; exact Ho].
  congruence.
Qed.

Lemma frame_sound_mem_write_violated : forall s b off v z,
  zone_mem b off z = false ->
  s b off <> Some v ->
  ~ frame_sound z s (mem_write s b off v).
Proof.
  intros s b off v z Hout Hdiff Hframe.
  specialize (Hframe b off Hout).
  rewrite mem_write_same in Hframe.
  exact (Hdiff (eq_sym Hframe)).
Qed.

Lemma frame_sound_trans : forall z s1 s2 s3,
  frame_sound z s1 s2 ->
  frame_sound z s2 s3 ->
  frame_sound z s1 s3.
Proof.
  intros z s1 s2 s3 H12 H23 b off Hnot.
  rewrite (H23 b off Hnot). apply (H12 b off Hnot).
Qed.

Lemma frame_sound_refl : forall z s,
  frame_sound z s s.
Proof.
  intros z s b off _. reflexivity.
Qed.

Lemma in_byte_range_iff : forall b off r,
  in_byte_range b off r = true <->
  b = br_base r /\ br_lo r <= off < br_hi r.
Proof.
  intros b off [base lo hi]. unfold in_byte_range. simpl.
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt.
  tauto.
Qed.

Lemma in_span_range_iff : forall b off loc n,
  in_byte_range b off (span_range loc n) = true <->
  b = loc /\ 0 <= off < n.
Proof.
  intros b off loc n. apply in_byte_range_iff.
Qed.

Lemma in_slot_range_iff : forall b off loc,
  in_byte_range b off (slot_range loc) = true <->
  b = loc /\ off = 0.
Proof.
  intros b off loc. rewrite in_byte_range_iff. simpl. lia.
Qed.

(** ** 1. KSA-LIBC-CORE-01 (#396): memset / memchr Unsigned-Char Conversion *)

Definition c99_uchar_of_int (c : Z) : Z :=
  Byte.unsigned (Byte.repr c).

Definition c99_schar_of_int (c : Z) : Z :=
  Byte.signed (Byte.repr c).

Lemma c99_uchar_of_int_mod : forall c,
  c99_uchar_of_int c = c mod 256.
Proof.
  intro c. unfold c99_uchar_of_int.
  rewrite Byte.unsigned_repr_eq. reflexivity.
Qed.

Theorem c99_uchar_of_int_range : forall c,
  0 <= c99_uchar_of_int c <= 255.
Proof.
  intro c. rewrite c99_uchar_of_int_mod.
  pose proof (Z.mod_pos_bound c 256 ltac:(lia)). lia.
Qed.

Theorem c99_schar_of_int_range : forall c,
  -128 <= c99_schar_of_int c <= 127.
Proof.
  intro c. unfold c99_schar_of_int.
  pose proof (Byte.signed_range (Byte.repr c)).
  change Byte.min_signed with (-128) in H.
  change Byte.max_signed with 127 in H.
  exact H.
Qed.

Theorem c99_uchar_of_schar : forall c,
  c99_uchar_of_int (c99_schar_of_int c) = c99_uchar_of_int c.
Proof.
  intro c. unfold c99_uchar_of_int, c99_schar_of_int.
  rewrite Byte.repr_signed. reflexivity.
Qed.

Definition is_signed_char_byte (b : Z) : bool :=
  Z.leb (-128) b && Z.leb b 127.

Lemma is_signed_char_byte_iff : forall b,
  is_signed_char_byte b = true <-> -128 <= b <= 127.
Proof.
  intro b. unfold is_signed_char_byte.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition memset_verified (n : nat) (c : Z) : list Z :=
  repeat (c99_schar_of_int c) n.

(* Upstream __fc_string_axiomatic.h:54-57:
   memset(s,c,n) <==> forall 0 <= i < n, s[i] == c, where s[i] is signed char. *)
Definition memset_post_upstream (buf : list Z) (c : Z) : bool :=
  forallb (fun b => is_signed_char_byte b && Z.eqb b c) buf.

Definition memset_post_verified (buf : list Z) (c : Z) : bool :=
  forallb (fun b => is_signed_char_byte b && Z.eqb (c99_uchar_of_int b) (c99_uchar_of_int c)) buf.

(* Upstream __fc_string_axiomatic.h:43-46:
   memchr(s,c,n) <==> exists 0 <= i < n, s[i] == c (no unsigned char cast). *)
Fixpoint memchr_idx_upstream_aux (idx : nat) (buf : list Z) (c : Z) : option nat :=
  match buf with
  | [] => None
  | b :: rest =>
    if Z.eqb b c then Some idx
    else memchr_idx_upstream_aux (S idx) rest c
  end.

Definition memchr_idx_upstream (buf : list Z) (c : Z) : option nat :=
  memchr_idx_upstream_aux 0%nat buf c.

Fixpoint memchr_idx_verified_aux (idx : nat) (buf : list Z) (c : Z) : option nat :=
  match buf with
  | [] => None
  | b :: rest =>
    if Z.eqb (c99_uchar_of_int b) (c99_uchar_of_int c) then Some idx
    else memchr_idx_verified_aux (S idx) rest c
  end.

Definition memchr_idx_verified (buf : list Z) (c : Z) : option nat :=
  memchr_idx_verified_aux 0%nat buf c.

Lemma memchr_idx_verified_aux_some : forall buf c base i,
  memchr_idx_verified_aux base buf c = Some i ->
  (base <= i /\ i < base + length buf)%nat /\
  c99_uchar_of_int (nth (i - base) buf 0) = c99_uchar_of_int c /\
  (forall j, (j < i - base)%nat ->
    c99_uchar_of_int (nth j buf 0) <> c99_uchar_of_int c).
Proof.
  induction buf as [| b rest IH]; intros c base i H; simpl in H.
  - discriminate.
  - destruct (Z.eqb (c99_uchar_of_int b) (c99_uchar_of_int c)) eqn:Heq.
    + inversion H; subst i. apply Z.eqb_eq in Heq.
      replace (base - base)%nat with 0%nat by lia. simpl.
      repeat split; try lia; try exact Heq.
    + apply Z.eqb_neq in Heq.
      destruct (IH c (S base) i H) as [[Hlo Hhi] [Hmatch Hmin]].
      simpl. repeat split; try lia.
      * replace (i - base)%nat with (S (i - S base))%nat by lia.
        simpl. exact Hmatch.
      * intros [| j'] Hj'.
        -- simpl. exact Heq.
        -- simpl. apply Hmin. lia.
Qed.

Lemma memchr_idx_verified_aux_none : forall buf c base,
  memchr_idx_verified_aux base buf c = None ->
  forall j, (j < length buf)%nat ->
    c99_uchar_of_int (nth j buf 0) <> c99_uchar_of_int c.
Proof.
  induction buf as [| b rest IH]; intros c base H j Hj; simpl in *.
  - lia.
  - destruct (Z.eqb (c99_uchar_of_int b) (c99_uchar_of_int c)) eqn:Heq.
    + discriminate.
    + apply Z.eqb_neq in Heq.
      destruct j as [| j']; simpl.
      * exact Heq.
      * apply (IH c (S base) H j'). lia.
Qed.

Theorem refute_buggy_memset_memchr_uncast_c :
  (forall buf, buf <> [] -> memset_post_upstream buf 255 = false) /\
  memchr_idx_upstream [(-1); 0; 0; 0] 255 = None /\
  memchr_idx_verified [(-1); 0; 0; 0] 255 = Some 0%nat.
Proof.
  split; [| split].
  - intros [| b rest] Hne; [contradiction |].
    unfold memset_post_upstream. simpl.
    destruct (is_signed_char_byte b) eqn:Hsc; [| reflexivity].
    apply is_signed_char_byte_iff in Hsc.
    destruct (Z.eqb b 255) eqn:Heq; [| reflexivity].
    apply Z.eqb_eq in Heq. lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem fixed_memset_memchr_satisfies_spec :
  (forall n c,
    memset_post_verified (memset_verified n c) c = true /\
    length (memset_verified n c) = n) /\
  (forall n c,
    (0 < n)%nat ->
    memchr_idx_verified (memset_verified n c) c = Some 0%nat) /\
  (forall buf c i,
    memchr_idx_verified buf c = Some i ->
    (i < length buf)%nat /\
    c99_uchar_of_int (nth i buf 0) = c99_uchar_of_int c /\
    (forall j, (j < i)%nat ->
      c99_uchar_of_int (nth j buf 0) <> c99_uchar_of_int c)) /\
  (forall buf c,
    memchr_idx_verified buf c = None ->
    forall i, (i < length buf)%nat ->
      c99_uchar_of_int (nth i buf 0) <> c99_uchar_of_int c).
Proof.
  split; [| split; [| split]].
  - intros n c. unfold memset_verified, memset_post_verified.
    split; [| apply repeat_length].
    induction n as [| n' IH]; simpl; [reflexivity |].
    rewrite IH, andb_true_r, andb_true_iff.
    split.
    + apply is_signed_char_byte_iff. apply c99_schar_of_int_range.
    + apply Z.eqb_eq. apply c99_uchar_of_schar.
  - intros [| n'] c Hpos; [lia |].
    unfold memchr_idx_verified, memset_verified. simpl.
    rewrite c99_uchar_of_schar, Z.eqb_refl. reflexivity.
  - intros buf c i H.
    destruct (memchr_idx_verified_aux_some buf c 0%nat i H) as [[_ Hhi] [Hm Hmin]].
    rewrite Nat.sub_0_r in Hm, Hmin.
    repeat split; [lia | exact Hm | exact Hmin].
  - intros buf c H i Hi.
    exact (memchr_idx_verified_aux_none buf c 0%nat H i Hi).
Qed.

(** ** 2. KSA-LIBC-CORE-02 (#397): stdio.h ftell/fseek/fsetpos/ungetc/fgetpos *)

Definition ftell_errno_set : list Z :=
  [ERRNO_EBADF; ERRNO_EOVERFLOW; ERRNO_ESPIPE].

Definition fseek_errno_set : list Z :=
  [ERRNO_EAGAIN; ERRNO_EBADF; ERRNO_EFBIG; ERRNO_EINTR; ERRNO_EINVAL;
   ERRNO_EIO; ERRNO_ENOSPC; ERRNO_EOVERFLOW; ERRNO_EPIPE; ERRNO_ESPIPE;
   ERRNO_ENXIO].

(* Upstream stdio.h:448-451 (ftell) and 458-460 (ftello):
   unconditional errno_set contradicts success when errno_pre == 0. *)
Definition ftell_post_upstream (errno_pre res errno_post : Z) : bool :=
  (Z.eqb res (-1) || (Z.leb 0 res && Z.eqb errno_post errno_pre)) &&
  z_mem errno_post ftell_errno_set.

Definition ftell_post_verified (errno_pre res errno_post : Z) : bool :=
  (Z.eqb res (-1) && z_mem errno_post ftell_errno_set) ||
  (Z.leb 0 res && Z.eqb errno_post errno_pre).

Definition ftell_exec_verified (errno_pre : Z) (ok : bool) (pos err : Z) : Z * Z :=
  if ok then (pos, errno_pre) else (-1, err).

(* Upstream stdio.h:412-442 (fseek, fseeko, fsetpos):
   unconditional errno_set fails on success with errno == 0. *)
Definition fseek_post_upstream (errno_pre res errno_post : Z) : bool :=
  (Z.eqb res 0 || Z.eqb res (-1)) &&
  z_mem errno_post fseek_errno_set.

Definition fseek_post_verified (errno_pre res errno_post : Z) : bool :=
  (Z.eqb res 0 && Z.eqb errno_post errno_pre) ||
  (Z.eqb res (-1) && z_mem errno_post fseek_errno_set).

Definition fseek_exec_verified (errno_pre : Z) (ok : bool) (err : Z) : Z * Z :=
  if ok then (0, errno_pre) else (-1, err).

(* Upstream stdio.h:371-377 (ungetc):
   ensures \result == c || \result == EOF (missing (unsigned char) conversion). *)
Definition ungetc_ret_verified (c : Z) (ok : bool) : Z :=
  if ok then c99_uchar_of_int c else EOF_VAL.

Definition ungetc_post_upstream (c res : Z) : bool :=
  Z.eqb res c || Z.eqb res EOF_VAL.

Definition ungetc_post_verified (c res : Z) : bool :=
  Z.eqb res (c99_uchar_of_int c) || Z.eqb res EOF_VAL.

(* Upstream stdio.h:402-410 (fgetpos):
   unconditional \initialized(pos) fails when fgetpos returns nonzero error. *)
Definition fgetpos_post_upstream (res : Z) (pos_init : bool) : bool :=
  pos_init.

Definition fgetpos_post_verified (res : Z) (pos_init : bool) : bool :=
  negb (Z.eqb res 0) || pos_init.

Definition fgetpos_exec_verified (ok init_pre : bool) : Z * bool :=
  if ok then (0, true) else (-1, init_pre).

Theorem refute_buggy_stdio_ftell_ungetc_post :
  (forall res errno_post,
    ftell_post_upstream ERRNO_OK res errno_post = true -> res = -1) /\
  ftell_post_upstream ERRNO_OK 0 ERRNO_OK = false /\
  fseek_post_upstream ERRNO_OK 0 ERRNO_OK = false /\
  ungetc_post_upstream 321 (ungetc_ret_verified 321 true) = false /\
  fgetpos_post_upstream (-1) false = false.
Proof.
  split; [| split; [| split; [| split]]].
  - intros res errno_post H.
    unfold ftell_post_upstream in H.
    rewrite andb_true_iff, orb_true_iff in H.
    destruct H as [[Hneg | Hpos] Hmem].
    + apply Z.eqb_eq in Hneg. exact Hneg.
    + rewrite andb_true_iff, Z.eqb_eq in Hpos.
      destruct Hpos as [_ Heq]. subst errno_post.
      compute in Hmem. discriminate.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Theorem fixed_stdio_ftell_ungetc_satisfies_spec :
  (forall errno_pre pos err ok,
    (ok = true -> 0 <= pos) ->
    (ok = false -> In err ftell_errno_set) ->
    let '(res, epost) := ftell_exec_verified errno_pre ok pos err in
    ftell_post_verified errno_pre res epost = true) /\
  (forall errno_pre err ok,
    (ok = false -> In err fseek_errno_set) ->
    let '(res, epost) := fseek_exec_verified errno_pre ok err in
    fseek_post_verified errno_pre res epost = true) /\
  (forall c ok,
    ungetc_post_verified c (ungetc_ret_verified c ok) = true) /\
  (forall ok init_pre,
    let '(res, init_post) := fgetpos_exec_verified ok init_pre in
    fgetpos_post_verified res init_post = true).
Proof.
  split; [| split; [| split]].
  - intros errno_pre pos err [] Hpos Herr; simpl; unfold ftell_post_verified.
    + rewrite orb_true_iff. right.
      rewrite andb_true_iff, Z.leb_le, Z.eqb_eq.
      split; [apply Hpos; reflexivity | reflexivity].
    + rewrite orb_true_iff. left.
      rewrite andb_true_iff, Z.eqb_refl, z_mem_iff.
      split; [reflexivity | apply Herr; reflexivity].
  - intros errno_pre err [] Herr; simpl; unfold fseek_post_verified.
    + rewrite orb_true_iff. left. rewrite !Z.eqb_refl. reflexivity.
    + rewrite orb_true_iff. right.
      rewrite andb_true_iff, Z.eqb_refl, z_mem_iff.
      split; [reflexivity | apply Herr; reflexivity].
  - intros c []; unfold ungetc_post_verified, ungetc_ret_verified.
    + rewrite Z.eqb_refl. reflexivity.
    + rewrite Z.eqb_refl, orb_true_r. reflexivity.
  - intros [] init_pre; simpl; unfold fgetpos_post_verified; reflexivity.
Qed.

(** ** 3. KSA-LIBC-CORE-03 (#398): strlen/strnlen Negative Length & stpncpy/strncat *)

(* Upstream __fc_string_axiomatic.h:70-73, 304-305:
   strlen(s) < 0 when s has no NUL byte; strnlen(s, n) = min(strlen(s), n). *)
Definition strnlen_upstream (acsl_sl n : Z) : Z :=
  Z.min acsl_sl n.

Definition strnlen_verified (acsl_sl n : Z) : Z :=
  if Z.leb 0 acsl_sl then Z.min acsl_sl n else n.

Definition strncat_len_upstream (dst_len acsl_sl n : Z) : Z :=
  dst_len + strnlen_upstream acsl_sl n.

Definition strncat_len_verified (dst_len acsl_sl n : Z) : Z :=
  dst_len + strnlen_verified acsl_sl n.

(* State for stpncpy contract modeled via KsaBase.contract_spec *)
Record stpncpy_state : Type := mk_stpncpy_state {
  st_dest : Z;
  st_acsl_strlen : Z;
  st_n : Z;
}.

Definition stpncpy_ret_verified (s : stpncpy_state) : Z :=
  st_dest s + strnlen_verified (st_acsl_strlen s) (st_n s).

Definition stpncpy_step_c99 (s s' : stpncpy_state) (res : Z) : Prop :=
  s' = s /\ res = stpncpy_ret_verified s.

(* Upstream string.h:633-644:
   src_is_a_string assumes strlen(src) < n (without 0 <= strlen(src));
   src_too_long assumes no NUL in 0..n-1 (which holds whenever strlen(src) < 0). *)
Definition stpncpy_bhv_has_nul_upstream : behavior_spec stpncpy_state Z :=
  mk_behavior_spec
    (fun s => st_acsl_strlen s < st_n s)
    (fun s _ res => res = st_dest s + st_acsl_strlen s).

Definition stpncpy_bhv_no_nul_upstream : behavior_spec stpncpy_state Z :=
  mk_behavior_spec
    (fun s => st_acsl_strlen s < 0 \/ st_n s <= st_acsl_strlen s)
    (fun s _ res => res = st_dest s + st_n s).

Definition stpncpy_contract_upstream : contract_spec stpncpy_state Z :=
  mk_contract_spec
    (fun s => 0 <= st_n s)
    (fun _ => [])
    (fun _ _ _ => True)
    [stpncpy_bhv_has_nul_upstream; stpncpy_bhv_no_nul_upstream].

(* Verified contract guards src_is_a_string with 0 <= strlen(src) < n *)
Definition stpncpy_bhv_has_nul_verified : behavior_spec stpncpy_state Z :=
  mk_behavior_spec
    (fun s => 0 <= st_acsl_strlen s < st_n s)
    (fun s _ res => res = st_dest s + st_acsl_strlen s).

Definition stpncpy_bhv_no_nul_verified : behavior_spec stpncpy_state Z :=
  mk_behavior_spec
    (fun s => st_acsl_strlen s < 0 \/ st_n s <= st_acsl_strlen s)
    (fun s _ res => res = st_dest s + st_n s).

Definition stpncpy_contract_verified : contract_spec stpncpy_state Z :=
  mk_contract_spec
    (fun s => 0 <= st_n s)
    (fun _ => [])
    (fun s _ res => st_dest s <= res <= st_dest s + st_n s)
    [stpncpy_bhv_has_nul_verified; stpncpy_bhv_no_nul_verified].

Theorem refute_buggy_strnlen_neg_nstring :
  ~ contract_sound_rel stpncpy_step_c99 stpncpy_contract_upstream /\
  strnlen_upstream (-1) 4 < 0 /\
  strncat_len_upstream 2 (-1) 4 < 2.
Proof.
  split; [| split].
  - set (w := mk_stpncpy_state 100 (-1) 4).
    eapply (overlapping_contradictory_behaviors_unsound
              stpncpy_state Z stpncpy_step_c99 stpncpy_contract_upstream
              stpncpy_bhv_has_nul_upstream stpncpy_bhv_no_nul_upstream
              w w (stpncpy_ret_verified w)).
    + simpl. left. reflexivity.
    + simpl. right. left. reflexivity.
    + simpl. lia.
    + split; reflexivity.
    + simpl. lia.
    + simpl. left. lia.
    + simpl. lia.
  - unfold strnlen_upstream. lia.
  - unfold strncat_len_upstream, strnlen_upstream. lia.
Qed.

Theorem fixed_strnlen_nstring_satisfies_spec :
  (forall sl n, 0 <= n -> 0 <= strnlen_verified sl n <= n) /\
  contract_sound_rel stpncpy_step_c99 stpncpy_contract_verified /\
  (forall s,
    ~(bhv_assumes stpncpy_bhv_has_nul_verified s /\
      bhv_assumes stpncpy_bhv_no_nul_verified s)) /\
  (forall dst_len sl n,
    0 <= dst_len -> 0 <= n ->
    dst_len <= strncat_len_verified dst_len sl n <= dst_len + n).
Proof.
  split; [| split; [| split]].
  - intros sl n Hn. unfold strnlen_verified.
    destruct (Z.leb 0 sl) eqn:Hsl.
    + apply Z.leb_le in Hsl. lia.
    + lia.
  - intros s s' res Hreq [-> ->].
    unfold stpncpy_contract_verified, stpncpy_bhv_has_nul_verified,
           stpncpy_bhv_no_nul_verified, stpncpy_ret_verified, strnlen_verified in *.
    simpl in *.
    split.
    + destruct (Z.leb 0 (st_acsl_strlen s)) eqn:Hsl.
      * apply Z.leb_le in Hsl. lia.
      * lia.
    + unfold behaviors_sound. constructor.
      * simpl. intros [Hlo Hhi].
        destruct (Z.leb 0 (st_acsl_strlen s)) eqn:Hsl; [| apply Z.leb_gt in Hsl; lia].
        lia.
      * constructor; [| constructor].
        simpl. intros [Hneg | Hge].
        -- destruct (Z.leb 0 (st_acsl_strlen s)) eqn:Hsl; [apply Z.leb_le in Hsl; lia | reflexivity].
        -- destruct (Z.leb 0 (st_acsl_strlen s)) eqn:Hsl; [lia | reflexivity].
  - intros s [[Hlo Hhi] [Hneg | Hge]]; simpl in *; lia.
  - intros dst_len sl n Hd Hn.
    unfold strncat_len_verified, strnlen_verified.
    destruct (Z.leb 0 sl) eqn:Hsl; [apply Z.leb_le in Hsl |]; lia.
Qed.

(** ** 4. KSA-LIBC-CORE-04 (#399): strto* / wcsto* errno Frame & cannot_convert *)

Inductive strto_outcome : Type :=
| ConvNoConv
| ConvInRange
| ConvOutOfRange.

(* Upstream stdlib.h:83-152, wchar.h:745-778: strto{d,f,ld}/wcsto{d,f,ld} omit errno *)
Definition strtod_assigns_upstream (has_endptr : bool) : zone :=
  if has_endptr then [slot_range LOC_ENDPTR] else [].

Definition strtod_assigns_verified (has_endptr : bool) : zone :=
  if has_endptr then [slot_range LOC_ENDPTR; slot_range LOC_ERRNO]
  else [slot_range LOC_ERRNO].

Definition strtod_written_c99 (has_endptr : bool) (out : strto_outcome) : zone :=
  (if has_endptr then [slot_range LOC_ENDPTR] else []) ++
  (match out with ConvOutOfRange => [slot_range LOC_ERRNO] | _ => [] end).

Definition strtod_step_c99
  (s : mem_state) (has_endptr : bool) (out : strto_outcome) (end_val : Z) : mem_state :=
  let s1 := if has_endptr then mem_write s LOC_ENDPTR 0 end_val else s in
  match out with
  | ConvOutOfRange => mem_write s1 LOC_ERRNO 0 ERRNO_ERANGE
  | _ => s1
  end.

(* Upstream stdlib.h:165-172 (and 11 copies):
   cannot_convert omits *endptr from assigns and forces errno == EINVAL. *)
Definition strtol_cannot_convert_assigns_upstream : zone :=
  [slot_range LOC_ERRNO].

Definition strtol_cannot_convert_assigns_verified (has_endptr : bool) : zone :=
  if has_endptr then [slot_range LOC_ENDPTR; slot_range LOC_ERRNO]
  else [slot_range LOC_ERRNO].

Definition strtol_cannot_convert_post_upstream
  (errno_pre res errno_post : Z) : bool :=
  Z.eqb res 0 && Z.eqb errno_post ERRNO_EINVAL.

Definition strtol_cannot_convert_post_verified
  (errno_pre res errno_post : Z) (has_endptr : bool) (endptr_post nptr : Z) : bool :=
  Z.eqb res 0 &&
  (Z.eqb errno_post errno_pre || Z.eqb errno_post ERRNO_EINVAL) &&
  (negb has_endptr || Z.eqb endptr_post nptr).

Definition strtol_cannot_convert_step_c99
  (s : mem_state) (has_endptr : bool) (nptr errno_pre : Z) (set_einval : bool)
  : mem_state * Z * Z :=
  let s1 := if has_endptr then mem_write s LOC_ENDPTR 0 nptr else s in
  let epost := if set_einval then ERRNO_EINVAL else errno_pre in
  let s2 := if set_einval then mem_write s1 LOC_ERRNO 0 ERRNO_EINVAL else s1 in
  (s2, 0, epost).

Lemma strtod_step_c99_frame : forall s has_endptr out end_val,
  frame_sound (strtod_written_c99 has_endptr out) s
              (strtod_step_c99 s has_endptr out end_val).
Proof.
  intros s has_endptr out end_val.
  unfold strtod_step_c99, strtod_written_c99.
  assert (H1 : frame_sound
    ((if has_endptr then [slot_range LOC_ENDPTR] else []) ++
     (match out with ConvOutOfRange => [slot_range LOC_ERRNO] | _ => [] end))
    s (if has_endptr then mem_write s LOC_ENDPTR 0 end_val else s)).
  { destruct has_endptr.
    - apply frame_sound_mem_write. reflexivity.
    - apply frame_sound_refl. }
  destruct out; try exact H1.
  eapply frame_sound_trans; [exact H1 |].
  apply frame_sound_mem_write.
  rewrite zone_mem_app. rewrite orb_true_iff. right. reflexivity.
Qed.

Theorem refute_buggy_strto_errno_endptr :
  ~ frame_sound (strtod_assigns_upstream true) mem_empty
      (strtod_step_c99 mem_empty true ConvOutOfRange 4096) /\
  (let '(s', res, epost) :=
     strtol_cannot_convert_step_c99 mem_empty true 4096 ERRNO_OK false in
   ~ frame_sound strtol_cannot_convert_assigns_upstream mem_empty s' /\
   strtol_cannot_convert_post_upstream ERRNO_OK res epost = false).
Proof.
  split.
  - intro Hframe.
    specialize (Hframe LOC_ERRNO 0 eq_refl).
    compute in Hframe. discriminate.
  - simpl. split.
    + eapply frame_sound_mem_write_violated.
      * reflexivity.
      * unfold mem_empty. discriminate.
    + reflexivity.
Qed.

Theorem fixed_strto_errno_endptr_satisfies_spec :
  (forall s has_endptr out end_val,
    frame_sound (strtod_assigns_verified has_endptr) s
                (strtod_step_c99 s has_endptr out end_val)) /\
  (forall s has_endptr nptr errno_pre set_einval,
    let '(s', res, epost) :=
      strtol_cannot_convert_step_c99 s has_endptr nptr errno_pre set_einval in
    frame_sound (strtol_cannot_convert_assigns_verified has_endptr) s s' /\
    strtol_cannot_convert_post_verified errno_pre res epost has_endptr nptr nptr = true).
Proof.
  split.
  - intros s has_endptr out end_val.
    eapply frame_sound_mono; [| apply strtod_step_c99_frame].
    unfold zone_sub, strtod_written_c99, strtod_assigns_verified.
    intros b off H.
    destruct has_endptr, out; simpl in *;
      try exact H; try discriminate;
      rewrite orb_false_r in H; rewrite H;
      try reflexivity; rewrite orb_true_r; reflexivity.
  - intros s has_endptr nptr errno_pre set_einval.
    unfold strtol_cannot_convert_step_c99.
    split.
    + assert (H1 : frame_sound (strtol_cannot_convert_assigns_verified has_endptr) s
                     (if has_endptr then mem_write s LOC_ENDPTR 0 nptr else s)).
      { destruct has_endptr.
        - apply frame_sound_mem_write. reflexivity.
        - apply frame_sound_refl. }
      destruct set_einval; [| exact H1].
      eapply frame_sound_trans; [exact H1 |].
      apply frame_sound_mem_write.
      destruct has_endptr; reflexivity.
    + unfold strtol_cannot_convert_post_verified.
      destruct has_endptr, set_einval; simpl;
        repeat rewrite Z.eqb_refl; try rewrite orb_true_r; reflexivity.
Qed.

(** ** 5. KSA-LIBC-CORE-05 (#401): stdlib/string/stdio Missing Assigns & strerror Aliasing *)

Inductive libc5_fn : Type :=
| FnRand48
| FnPosixMemalign
| FnUnsetenv
| FnMkstemp
| FnStrsep
| FnCtermid
| FnStrerror
| FnStrsignal.

(* Faithful upstream assigns frames from stdlib.h, string.h, stdio.h *)
Definition libc5_assigns_upstream (f : libc5_fn) (n : Z) : zone :=
  match f with
  | FnRand48 => [span_range LOC_RANDOM48_COUNTER 3]
  | FnPosixMemalign => []
  | FnUnsetenv => []
  | FnMkstemp => []
  | FnStrsep => [span_range LOC_STRINGP_BUF n]
  | FnCtermid => []
  | FnStrerror => []
  | FnStrsignal => []
  end.

Definition libc5_assigns_verified (f : libc5_fn) (n : Z) : zone :=
  match f with
  | FnRand48 => [span_range LOC_RANDOM48_COUNTER 3; span_range LOC_XSUBI 3]
  | FnPosixMemalign => [slot_range LOC_MEMPTR; slot_range LOC_GLOBAL_HEAP]
  | FnUnsetenv => [slot_range LOC_ERRNO]
  | FnMkstemp => [slot_range LOC_ERRNO]
  | FnStrsep => [slot_range LOC_STRINGP; span_range LOC_STRINGP_BUF n]
  | FnCtermid => [span_range LOC_CTERMID_BUF n]
  | FnStrerror => [slot_range LOC_FC_STRERROR]
  | FnStrsignal => [slot_range LOC_FC_STRSIGNAL]
  end.

Definition libc5_written_c99 (f : libc5_fn) (n : Z) : zone :=
  match f with
  | FnRand48 => [span_range LOC_XSUBI 3]
  | FnPosixMemalign => [slot_range LOC_MEMPTR]
  | FnUnsetenv => [slot_range LOC_ERRNO]
  | FnMkstemp => [slot_range LOC_ERRNO]
  | FnStrsep => [slot_range LOC_STRINGP; span_range LOC_STRINGP_BUF n]
  | FnCtermid => [span_range LOC_CTERMID_BUF n]
  | FnStrerror => [slot_range LOC_FC_STRERROR]
  | FnStrsignal => [slot_range LOC_FC_STRSIGNAL]
  end.

(* Concrete witness location written by C99 execution of each function *)
Definition libc5_witness_loc (f : libc5_fn) : loc_id :=
  match f with
  | FnRand48 => LOC_XSUBI
  | FnPosixMemalign => LOC_MEMPTR
  | FnUnsetenv => LOC_ERRNO
  | FnMkstemp => LOC_ERRNO
  | FnStrsep => LOC_STRINGP
  | FnCtermid => LOC_CTERMID_BUF
  | FnStrerror => LOC_FC_STRERROR
  | FnStrsignal => LOC_FC_STRSIGNAL
  end.

(* strerror aliasing model:
   Upstream string.h:425-429 returns &__fc_strerror[0] without assigning
   __fc_strerror, so calling strerror(ENOENT) then strerror(EINVAL) leaves
   both pointers equal and buffer unchanged -> equal strings! *)
Definition strerror_call_upstream (s : mem_state) (_errnum : Z) : mem_state * loc_id :=
  (s, LOC_FC_STRERROR).

Definition strerror_msg_verified (errnum : Z) : bstring :=
  if Z.eqb errnum ERRNO_ENOENT then [78; 111; 32; 102; 105; 108; 101]
  else if Z.eqb errnum ERRNO_EINVAL then [73; 110; 118; 97; 108; 105; 100]
  else if Z.eqb errnum ERRNO_ENOMEM then [78; 111; 32; 109; 101; 109]
  else [69; 114; 114; errnum].

Definition strerror_call_verified (s : mem_state) (errnum : Z) : mem_state * loc_id :=
  (mem_write s LOC_FC_STRERROR 0 errnum, LOC_FC_STRERROR).

Theorem refute_buggy_stdlib_string_stdio_missing_assigns :
  (forall f n,
    0 < n ->
    ~ frame_sound (libc5_assigns_upstream f n) mem_empty
        (mem_write mem_empty (libc5_witness_loc f) 0 42)) /\
  (let '(s1, p1) := strerror_call_upstream mem_empty ERRNO_ENOENT in
   let '(s2, p2) := strerror_call_upstream s1 ERRNO_EINVAL in
   p1 = p2 /\ s1 p1 0 = s2 p2 0) /\
  strerror_msg_verified ERRNO_ENOENT <> strerror_msg_verified ERRNO_EINVAL.
Proof.
  split; [| split].
  - intros f n Hn.
    eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    destruct f; simpl; unfold in_byte_range; simpl; reflexivity.
  - split; reflexivity.
  - intro H. discriminate.
Qed.

Theorem fixed_stdlib_string_stdio_assigns_satisfies_spec :
  (forall f n,
    0 < n ->
    zone_sub (libc5_written_c99 f n) (libc5_assigns_verified f n)) /\
  (forall f n s1 s2,
    0 < n ->
    frame_sound (libc5_written_c99 f n) s1 s2 ->
    frame_sound (libc5_assigns_verified f n) s1 s2) /\
  (forall s errnum,
    let '(s', _) := strerror_call_verified s errnum in
    frame_sound (libc5_assigns_verified FnStrerror 1) s s' /\
    s' LOC_FC_STRERROR 0 = Some errnum).
Proof.
  assert (Hsub : forall f n, 0 < n ->
    zone_sub (libc5_written_c99 f n) (libc5_assigns_verified f n)).
  { intros f n Hn b off H.
    destruct f; simpl in *; try exact H.
    - rewrite orb_false_r in H. rewrite H, orb_true_r. reflexivity.
    - rewrite orb_false_r in H. rewrite H. reflexivity. }
  split; [| split].
  - exact Hsub.
  - intros f n s1 s2 Hn Hframe.
    eapply frame_sound_mono; [apply Hsub; exact Hn | exact Hframe].
  - intros s errnum. simpl. split.
    + apply frame_sound_mem_write. reflexivity.
    + apply mem_write_same.
Qed.

(** ** 6. KSA-LIBC-CORE-06 (#403): wchar.h & argz.h Missing Out-Parameter Assigns *)

Inductive libc6_fn : Type :=
| FnMbsrtowcs
| FnWcsrtombs
| FnWcsxfrm
| FnArgzMutate
| FnArgzExtract.

(* Faithful upstream assigns frames from wchar.h and argz.h *)
Definition libc6_assigns_upstream (f : libc6_fn) (n : Z) : zone :=
  match f with
  | FnMbsrtowcs => [span_range LOC_MBS_DST n]
  | FnWcsrtombs => [span_range LOC_MBS_DST n]
  | FnWcsxfrm => [span_range LOC_WCSXFRM_DST 1]
  | FnArgzMutate => [slot_range LOC_ARGZ_LEN]
  | FnArgzExtract => []
  end.

Definition libc6_assigns_verified (f : libc6_fn) (n : Z) : zone :=
  match f with
  | FnMbsrtowcs => [span_range LOC_MBS_DST n; slot_range LOC_MBS_SRC_PTR; slot_range LOC_ERRNO]
  | FnWcsrtombs => [span_range LOC_MBS_DST n; slot_range LOC_MBS_SRC_PTR; slot_range LOC_ERRNO]
  | FnWcsxfrm => [span_range LOC_WCSXFRM_DST n]
  | FnArgzMutate => [slot_range LOC_ARGZ_PTR; slot_range LOC_ARGZ_LEN; slot_range LOC_GLOBAL_HEAP]
  | FnArgzExtract => [span_range LOC_ARGZ_ARGV n]
  end.

Definition libc6_written_c99 (f : libc6_fn) (n : Z) : zone :=
  match f with
  | FnMbsrtowcs => [span_range LOC_MBS_DST n; slot_range LOC_MBS_SRC_PTR; slot_range LOC_ERRNO]
  | FnWcsrtombs => [span_range LOC_MBS_DST n; slot_range LOC_MBS_SRC_PTR; slot_range LOC_ERRNO]
  | FnWcsxfrm => [span_range LOC_WCSXFRM_DST n]
  | FnArgzMutate => [slot_range LOC_ARGZ_PTR; slot_range LOC_ARGZ_LEN]
  | FnArgzExtract => [span_range LOC_ARGZ_ARGV n]
  end.

(* Concrete (loc, offset) written by C99 execution and missed by upstream *)
Definition libc6_witness_addr (f : libc6_fn) : loc_id * Z :=
  match f with
  | FnMbsrtowcs => (LOC_MBS_SRC_PTR, 0)
  | FnWcsrtombs => (LOC_ERRNO, 0)
  | FnWcsxfrm => (LOC_WCSXFRM_DST, 1)
  | FnArgzMutate => (LOC_ARGZ_PTR, 0)
  | FnArgzExtract => (LOC_ARGZ_ARGV, 0)
  end.

Theorem refute_buggy_wchar_argz_missing_assigns :
  forall f n,
    2 <= n ->
    let '(loc, off) := libc6_witness_addr f in
    zone_mem loc off (libc6_written_c99 f n) = true /\
    ~ frame_sound (libc6_assigns_upstream f n) mem_empty
        (mem_write mem_empty loc off 7).
Proof.
  intros f n Hn.
  destruct f; simpl; split.
  - unfold in_byte_range. simpl. reflexivity.
  - eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    simpl. unfold in_byte_range. simpl. reflexivity.
  - unfold in_byte_range. simpl. reflexivity.
  - eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    simpl. unfold in_byte_range. simpl. reflexivity.
  - unfold in_byte_range. simpl.
    destruct (1 <? n) eqn:Hlt; [reflexivity | apply Z.ltb_ge in Hlt; lia].
  - eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    simpl. unfold in_byte_range. simpl. reflexivity.
  - unfold in_byte_range. simpl. reflexivity.
  - eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    simpl. unfold in_byte_range. simpl. reflexivity.
  - unfold in_byte_range. simpl.
    destruct (0 <? n) eqn:Hlt; [reflexivity | apply Z.ltb_ge in Hlt; lia].
  - eapply frame_sound_mem_write_violated; [| unfold mem_empty; discriminate].
    simpl. reflexivity.
Qed.

Theorem fixed_wchar_argz_assigns_satisfies_spec :
  (forall f n,
    1 <= n ->
    zone_sub (libc6_written_c99 f n) (libc6_assigns_verified f n)) /\
  (forall f n s1 s2,
    1 <= n ->
    frame_sound (libc6_written_c99 f n) s1 s2 ->
    frame_sound (libc6_assigns_verified f n) s1 s2).
Proof.
  assert (Hsub : forall f n, 1 <= n ->
    zone_sub (libc6_written_c99 f n) (libc6_assigns_verified f n)).
  { intros f n Hn b off H.
    destruct f; simpl in *; try exact H.
    rewrite orb_false_r in H.
    destruct (in_byte_range b off (slot_range LOC_ARGZ_PTR)); simpl in *.
    - reflexivity.
    - rewrite H. reflexivity. }
  split; [exact Hsub |].
  intros f n s1 s2 Hn Hframe.
  eapply frame_sound_mono; [apply Hsub; exact Hn | exact Hframe].
Qed.

(** ** 7. KSA-LIBC-CORE-07 (#405): C Stub Divergences (strcasecmp, isblank, __fc_v_scanf) *)

(* 7.1 strcasecmp: share/libc/string.c:164-170 *)
Definition ascii_tolower (c : Z) : Z :=
  let u := c99_uchar_of_int c in
  if Z.leb 65 u && Z.leb u 90 then u + 32 else u.

(* Upstream string.c:169: return (int)((unsigned char)c2 - (unsigned char)c1); *)
Fixpoint strcasecmp_upstream (s1 s2 : bstring) : Z :=
  match s1, s2 with
  | [], [] => 0
  | [], c2 :: _ => ascii_tolower c2
  | c1 :: _, [] => - ascii_tolower c1
  | c1 :: t1, c2 :: t2 =>
    let d := ascii_tolower c2 - ascii_tolower c1 in
    if Z.eqb d 0 then strcasecmp_upstream t1 t2 else d
  end.

Fixpoint strcasecmp_verified (s1 s2 : bstring) : Z :=
  match s1, s2 with
  | [], [] => 0
  | [], c2 :: _ => - ascii_tolower c2
  | c1 :: _, [] => ascii_tolower c1
  | c1 :: t1, c2 :: t2 =>
    let d := ascii_tolower c1 - ascii_tolower c2 in
    if Z.eqb d 0 then strcasecmp_verified t1 t2 else d
  end.

Lemma strcasecmp_verified_refl : forall s,
  strcasecmp_verified s s = 0.
Proof.
  induction s as [| c t IH]; simpl; [reflexivity |].
  rewrite Z.sub_diag. simpl. exact IH.
Qed.

Lemma strcasecmp_verified_antisym : forall s1 s2,
  strcasecmp_verified s2 s1 = - strcasecmp_verified s1 s2.
Proof.
  induction s1 as [| c1 t1 IH]; intros [| c2 t2]; simpl; try lia.
  destruct (Z.eqb (ascii_tolower c2 - ascii_tolower c1) 0) eqn:H21;
  destruct (Z.eqb (ascii_tolower c1 - ascii_tolower c2) 0) eqn:H12.
  - apply IH.
  - apply Z.eqb_eq in H21. apply Z.eqb_neq in H12. lia.
  - apply Z.eqb_neq in H21. apply Z.eqb_eq in H12. lia.
  - lia.
Qed.

(* 7.2 isblank: share/libc/ctype.c:62-64 *)
Definition isspace_c99 (c : Z) : bool :=
  Z.eqb c 32 || Z.eqb c 9 || Z.eqb c 10 || Z.eqb c 11 || Z.eqb c 12 || Z.eqb c 13.

(* Upstream ctype.c:63: return (ISBLANK(c) || ISSPACE(c)); *)
Definition isblank_upstream (c : Z) : Z :=
  if Z.eqb c 32 || Z.eqb c 9 || isspace_c99 c then 1 else 0.

Definition isblank_verified (c : Z) : Z :=
  if Z.eqb c 32 || Z.eqb c 9 then 1 else 0.

(* 7.3 __fc_v_scanf: share/libc/stdio.c:238-462 & wchar.c:108-332 *)
Inductive scanf_arg_type : Type :=
| SATIntPtr
| SATFloatPtr
| SATDoublePtr.

Inductive scanf_spec : Type :=
| SSpecPercent
| SSpecInt (suppress : bool)
| SSpecFloat (suppress : bool)
| SSpecDouble (suppress : bool).

Inductive scanf_outcome : Type :=
| ScanfOk (assigned : Z) (args_consumed : nat) (written_sizes : list Z)
| ScanfUB (err : ksa_err).

(* Upstream __fc_v_scanf:
   - breaks out of loop on '%%' (stdio.c:238-240)
   - consumes a vararg for '*' suppression (stdio.c:246-249, 288-293)
   - writes 8-byte double* for '%f' (stdio.c:376-380)
   - ignores partial input match limit and returns full conversion_counter (stdio.c:458-462) *)
Fixpoint scanf_exec_upstream_aux
  (fmt : list scanf_spec) (args : list scanf_arg_type)
  (assigned : Z) (consumed : nat) (written : list Z) : scanf_outcome :=
  match fmt with
  | [] => ScanfOk assigned consumed (rev written)
  | SSpecPercent :: _ =>
    ScanfOk assigned consumed (rev written)
  | SSpecInt true :: rest
  | SSpecFloat true :: rest
  | SSpecDouble true :: rest =>
    match args with
    | [] => ScanfUB KErrOutOfBounds
    | _ :: args' =>
      scanf_exec_upstream_aux rest args' assigned (S consumed) written
    end
  | SSpecInt false :: rest =>
    match args with
    | SATIntPtr :: args' =>
      scanf_exec_upstream_aux rest args' (assigned + 1) (S consumed)
        (c_int_size CIKInt :: written)
    | [] => ScanfUB KErrOutOfBounds
    | _ => ScanfUB KErrTypeMismatch
    end
  | SSpecFloat false :: rest
  | SSpecDouble false :: rest =>
    match args with
    | SATDoublePtr :: args' =>
      scanf_exec_upstream_aux rest args' (assigned + 1) (S consumed)
        (c_float_size CFKDouble :: written)
    | [] => ScanfUB KErrOutOfBounds
    | _ => ScanfUB KErrTypeMismatch
    end
  end.

Definition scanf_exec_upstream
  (fmt : list scanf_spec) (args : list scanf_arg_type) (_max_ok : nat) : scanf_outcome :=
  scanf_exec_upstream_aux fmt args 0 0%nat [].

(* Verified C99 __fc_v_scanf:
   - '%%' matches literal '%' and continues
   - '%*...' suppresses assignment without consuming varargs
   - '%f' writes 4-byte float*; '%lf' writes 8-byte double*
   - stops at matching failure (max_ok) and returns partial assigned count *)
Fixpoint scanf_exec_verified_aux
  (fmt : list scanf_spec) (args : list scanf_arg_type) (max_ok : nat)
  (assigned : Z) (consumed : nat) (written : list Z) : scanf_outcome :=
  match fmt with
  | [] => ScanfOk assigned consumed (rev written)
  | SSpecPercent :: rest =>
    scanf_exec_verified_aux rest args max_ok assigned consumed written
  | SSpecInt true :: rest
  | SSpecFloat true :: rest
  | SSpecDouble true :: rest =>
    match max_ok with
    | O => ScanfOk assigned consumed (rev written)
    | S m' => scanf_exec_verified_aux rest args m' assigned consumed written
    end
  | SSpecInt false :: rest =>
    match max_ok with
    | O => ScanfOk assigned consumed (rev written)
    | S m' =>
      match args with
      | SATIntPtr :: args' =>
        scanf_exec_verified_aux rest args' m' (assigned + 1) (S consumed)
          (c_int_size CIKInt :: written)
      | [] => ScanfUB KErrOutOfBounds
      | _ => ScanfUB KErrTypeMismatch
      end
    end
  | SSpecFloat false :: rest =>
    match max_ok with
    | O => ScanfOk assigned consumed (rev written)
    | S m' =>
      match args with
      | SATFloatPtr :: args' =>
        scanf_exec_verified_aux rest args' m' (assigned + 1) (S consumed)
          (c_float_size CFKFloat :: written)
      | [] => ScanfUB KErrOutOfBounds
      | _ => ScanfUB KErrTypeMismatch
      end
    end
  | SSpecDouble false :: rest =>
    match max_ok with
    | O => ScanfOk assigned consumed (rev written)
    | S m' =>
      match args with
      | SATDoublePtr :: args' =>
        scanf_exec_verified_aux rest args' m' (assigned + 1) (S consumed)
          (c_float_size CFKDouble :: written)
      | [] => ScanfUB KErrOutOfBounds
      | _ => ScanfUB KErrTypeMismatch
      end
    end
  end.

Definition scanf_exec_verified
  (fmt : list scanf_spec) (args : list scanf_arg_type) (max_ok : nat) : scanf_outcome :=
  scanf_exec_verified_aux fmt args max_ok 0 0%nat [].

Lemma scanf_exec_verified_aux_inv : forall fmt args max_ok a c w a' c' w',
  a = Z.of_nat c ->
  c = length w ->
  scanf_exec_verified_aux fmt args max_ok a c w = ScanfOk a' c' w' ->
  a' = Z.of_nat c' /\
  c' = length w' /\
  a' <= a + Z.of_nat max_ok.
Proof.
  induction fmt as [| sp rest IH]; intros args max_ok a c w a' c' w' Ha Hw H; simpl in H.
  - inversion H; subst. rewrite length_rev. lia.
  - destruct sp as [| sup | sup | sup].
    + exact (IH args max_ok a c w a' c' w' Ha Hw H).
    + destruct sup.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct (IH args m' a c w a' c' w' Ha Hw H) as [H1 [H2 H3]]. lia.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct args as [| [] args']; try discriminate.
           destruct (IH args' m' (a + 1) (S c) (4 :: w) a' c' w' ltac:(lia) ltac:(simpl; lia) H)
             as [H1 [H2 H3]]. lia.
    + destruct sup.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct (IH args m' a c w a' c' w' Ha Hw H) as [H1 [H2 H3]]. lia.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct args as [| [] args']; try discriminate.
           destruct (IH args' m' (a + 1) (S c) (4 :: w) a' c' w' ltac:(lia) ltac:(simpl; lia) H)
             as [H1 [H2 H3]]. lia.
    + destruct sup.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct (IH args m' a c w a' c' w' Ha Hw H) as [H1 [H2 H3]]. lia.
      * destruct max_ok as [| m'].
        -- inversion H; subst. rewrite length_rev. lia.
        -- destruct args as [| [] args']; try discriminate.
           destruct (IH args' m' (a + 1) (S c) (8 :: w) a' c' w' ltac:(lia) ltac:(simpl; lia) H)
             as [H1 [H2 H3]]. lia.
Qed.

Theorem refute_buggy_libc_c_stubs :
  strcasecmp_upstream [97] [98] > 0 /\
  isblank_upstream 10 = 1 /\
  scanf_exec_upstream [SSpecPercent; SSpecInt false] [SATIntPtr] 1%nat =
    ScanfOk 0 0%nat [] /\
  scanf_exec_upstream [SSpecInt true; SSpecInt false] [SATIntPtr] 2%nat =
    ScanfUB KErrOutOfBounds /\
  scanf_exec_upstream [SSpecFloat false] [SATFloatPtr] 1%nat =
    ScanfUB KErrTypeMismatch /\
  scanf_exec_upstream [SSpecInt false; SSpecInt false] [SATIntPtr; SATIntPtr] 1%nat =
    ScanfOk 2 2%nat [4; 4].
Proof.
  repeat split; vm_compute; try reflexivity; lia.
Qed.

Theorem fixed_libc_c_stubs_satisfies_spec :
  (forall s, strcasecmp_verified s s = 0) /\
  (forall s1 s2, strcasecmp_verified s2 s1 = - strcasecmp_verified s1 s2) /\
  (forall c1 c2,
    ascii_tolower c1 < ascii_tolower c2 ->
    strcasecmp_verified [c1] [c2] < 0) /\
  (forall c, isblank_verified c <> 0 <-> (c = 32 \/ c = 9)) /\
  (forall fmt args max_ok a c w,
    scanf_exec_verified fmt args max_ok = ScanfOk a c w ->
    a = Z.of_nat c /\ c = length w /\ a <= Z.of_nat max_ok) /\
  scanf_exec_verified [SSpecPercent; SSpecInt false] [SATIntPtr] 1%nat =
    ScanfOk 1 1%nat [4] /\
  scanf_exec_verified [SSpecInt true; SSpecInt false] [SATIntPtr] 2%nat =
    ScanfOk 1 1%nat [4] /\
  scanf_exec_verified [SSpecFloat false] [SATFloatPtr] 1%nat =
    ScanfOk 1 1%nat [c_float_size CFKFloat] /\
  scanf_exec_verified [SSpecInt false; SSpecInt false] [SATIntPtr; SATIntPtr] 1%nat =
    ScanfOk 1 1%nat [4].
Proof.
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - exact strcasecmp_verified_refl.
  - exact strcasecmp_verified_antisym.
  - intros c1 c2 Hlt. simpl.
    destruct (Z.eqb (ascii_tolower c1 - ascii_tolower c2) 0) eqn:Heq.
    + apply Z.eqb_eq in Heq. lia.
    + lia.
  - intro c. unfold isblank_verified.
    destruct (Z.eqb c 32) eqn:H32; destruct (Z.eqb c 9) eqn:H9; simpl.
    + apply Z.eqb_eq in H32. split; [intros _; left; exact H32 | intros _; lia].
    + apply Z.eqb_eq in H32. split; [intros _; left; exact H32 | intros _; lia].
    + apply Z.eqb_eq in H9. split; [intros _; right; exact H9 | intros _; lia].
    + apply Z.eqb_neq in H32. apply Z.eqb_neq in H9.
      split; [intro H; exfalso; exact (H eq_refl) | intros [H | H]; congruence].
  - intros fmt args max_ok a c w H.
    pose proof (scanf_exec_verified_aux_inv fmt args max_ok 0 0%nat [] a c w eq_refl eq_refl H).
    lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** ** 8. KSA-LIBC-CORE-08 (#407): imaxdiv, renameat, perror Preconditions & stderr Frame *)

(* 8.1 imaxdiv: share/libc/inttypes.h:250-257 *)
(* Upstream: requires denom != -1 || (intmax_t)(-numer) != numer; *)
Definition imaxdiv_pre_upstream (numer denom : Z) : bool :=
  negb (Z.eqb denom 0) &&
  (negb (Z.eqb denom (-1)) ||
   negb (Z.eqb (Int64.signed (Int64.neg (Int64.repr numer))) numer)).

Definition imaxdiv_pre_verified (numer denom : Z) : bool :=
  negb (Z.eqb denom 0) &&
  negb (Z.eqb numer Int64.min_signed && Z.eqb denom (-1)).

Definition imaxdiv_exec_verified (numer denom : Z) : ksa_res (Z * Z) :=
  if imaxdiv_pre_verified numer denom then
    KOk (Z.quot numer denom, Z.rem numer denom)
  else
    KErr KErrDomain.

(* 8.2 renameat: share/libc/stdio.h:87-118 *)
Definition valid_dirfd (fd : Z) : bool :=
  Z.eqb fd AT_FDCWD || (Z.leb 0 fd && Z.ltb fd FC_MAX_OPEN_FILES).

(* Upstream stdio.h:89-90: valid_newdirfd checks olddirfd == AT_FDCWD instead of newdirfd *)
Definition renameat_pre_upstream (oldfd newfd : Z) : bool :=
  valid_dirfd oldfd &&
  (Z.eqb oldfd AT_FDCWD || (Z.leb 0 newfd && Z.ltb newfd FC_MAX_OPEN_FILES)).

Definition renameat_pre_verified (oldfd newfd : Z) : bool :=
  valid_dirfd oldfd && valid_dirfd newfd.

(* 8.3 perror: share/libc/stdio.h:512-516 *)
(* Upstream rejects NULL and assigns *__fc_stdout instead of *__fc_stderr *)
Definition perror_pre_upstream (s : option bstring) : bool :=
  match s with
  | Some _ => true
  | None => false
  end.

Definition perror_pre_verified (_s : option bstring) : bool :=
  true.

Definition perror_assigns_upstream : zone :=
  [slot_range LOC_STDOUT].

Definition perror_assigns_verified : zone :=
  [slot_range LOC_STDERR].

Definition perror_step_c99 (s : mem_state) (errnum : Z) : mem_state :=
  mem_write s LOC_STDERR 0 errnum.

Lemma imaxdiv_quot_rem_in_range : forall n d,
  Int64.min_signed <= n <= Int64.max_signed ->
  Int64.min_signed <= d <= Int64.max_signed ->
  d <> 0 ->
  ~(n = Int64.min_signed /\ d = -1) ->
  Int64.min_signed <= Z.quot n d <= Int64.max_signed /\
  Int64.min_signed <= Z.rem n d <= Int64.max_signed /\
  n = d * Z.quot n d + Z.rem n d.
Proof.
  intros n d Hn Hd Hdz Hnoovf.
  assert (Heq : n = d * Z.quot n d + Z.rem n d) by (apply Z.quot_rem; exact Hdz).
  assert (Hmin : Int64.min_signed = -9223372036854775808) by reflexivity.
  assert (Hmax : Int64.max_signed = 9223372036854775807) by reflexivity.
  split; [| split; [| exact Heq]].
  - destruct (Z.eq_dec d 1) as [-> | Hd1].
    + rewrite Z.quot_1_r. lia.
    + destruct (Z.eq_dec d (-1)) as [-> | Hdm1].
      * replace (Z.quot n (-1)) with (- n).
        -- lia.
        -- change (-1) with (Z.opp 1).
           rewrite Z.quot_opp_r, Z.quot_1_r by lia. reflexivity.
      * assert (Habs : Z.abs d >= 2) by lia.
        assert (Hqabs : Z.abs (Z.quot n d) = Z.abs n / Z.abs d).
        { rewrite <- Z.quot_abs by exact Hdz.
          apply Z.quot_div_nonneg; lia. }
        assert (Hdiv : Z.abs n / Z.abs d <= Z.abs n / 2).
        { apply Z.div_le_compat_l; lia. }
        assert (Hnabs : Z.abs n <= 9223372036854775808) by lia.
        assert (Hhalf : Z.abs n / 2 <= 4611686018427387904).
        { change 4611686018427387904 with (9223372036854775808 / 2).
          apply Z.div_le_mono; lia. }
        lia.
  - assert (Hrabs : Z.abs (Z.rem n d) < Z.abs d).
    { apply Z.rem_bound_abs. exact Hdz. }
    assert (Hdabs : Z.abs d <= 9223372036854775808) by lia.
    lia.
Qed.

Theorem refute_buggy_imaxdiv_renameat_perror_pre :
  imaxdiv_pre_upstream 0 (-1) = false /\
  imaxdiv_pre_verified 0 (-1) = true /\
  renameat_pre_upstream 3 AT_FDCWD = false /\
  renameat_pre_upstream AT_FDCWD (-5) = true /\
  perror_pre_upstream None = false /\
  ~ frame_sound perror_assigns_upstream mem_empty
      (perror_step_c99 mem_empty ERRNO_ENOENT).
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - unfold perror_step_c99.
    eapply frame_sound_mem_write_violated; [reflexivity | unfold mem_empty; discriminate].
Qed.

Theorem fixed_imaxdiv_renameat_perror_satisfies_spec :
  (forall n d,
    Int64.min_signed <= n <= Int64.max_signed ->
    Int64.min_signed <= d <= Int64.max_signed ->
    imaxdiv_pre_verified n d = true ->
    exists q r,
      imaxdiv_exec_verified n d = KOk (q, r) /\
      Int64.min_signed <= q <= Int64.max_signed /\
      Int64.min_signed <= r <= Int64.max_signed /\
      n = d * q + r) /\
  (forall oldfd newfd,
    renameat_pre_verified oldfd newfd = true <->
    (oldfd = AT_FDCWD \/ 0 <= oldfd < FC_MAX_OPEN_FILES) /\
    (newfd = AT_FDCWD \/ 0 <= newfd < FC_MAX_OPEN_FILES)) /\
  (forall s, perror_pre_verified s = true) /\
  (forall s errnum,
    frame_sound perror_assigns_verified s (perror_step_c99 s errnum)).
Proof.
  split; [| split; [| split]].
  - intros n d Hn Hd Hpre.
    unfold imaxdiv_exec_verified. rewrite Hpre.
    exists (Z.quot n d), (Z.rem n d).
    unfold imaxdiv_pre_verified in Hpre.
    rewrite andb_true_iff, !negb_true_iff, Z.eqb_neq, andb_false_iff, !Z.eqb_neq in Hpre.
    destruct Hpre as [Hdz Hnoovf].
    assert (Hno : ~(n = Int64.min_signed /\ d = -1)).
    { intros [-> ->]. destruct Hnoovf; contradiction. }
    destruct (imaxdiv_quot_rem_in_range n d Hn Hd Hdz Hno) as [Hq [Hr Heq]].
    split; [reflexivity | split; [exact Hq | split; [exact Hr | exact Heq]]].
  - intros oldfd newfd. unfold renameat_pre_verified, valid_dirfd.
    rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le, !Z.ltb_lt.
    tauto.
  - intro s. reflexivity.
  - intros s errnum. unfold perror_step_c99.
    eapply frame_sound_mono; [apply zone_sub_refl |].
    apply frame_sound_mem_write. reflexivity.
Qed.

(** ** 9. Master Summary Theorem Across All 8 Confirmed Defects *)

Theorem ksa_libc_core_all_8_defects_refuted_and_verified :
  (* KSA-LIBC-CORE-01 *)
  (memchr_idx_upstream [(-1); 0; 0; 0] 255 = None /\
   memchr_idx_verified [(-1); 0; 0; 0] 255 = Some 0%nat) /\
  (* KSA-LIBC-CORE-02 *)
  (ftell_post_upstream ERRNO_OK 0 ERRNO_OK = false /\
   ftell_post_verified ERRNO_OK 0 ERRNO_OK = true) /\
  (* KSA-LIBC-CORE-03 *)
  (~ contract_sound_rel stpncpy_step_c99 stpncpy_contract_upstream /\
   contract_sound_rel stpncpy_step_c99 stpncpy_contract_verified) /\
  (* KSA-LIBC-CORE-04 *)
  (~ frame_sound (strtod_assigns_upstream true) mem_empty
       (strtod_step_c99 mem_empty true ConvOutOfRange 4096) /\
   frame_sound (strtod_assigns_verified true) mem_empty
       (strtod_step_c99 mem_empty true ConvOutOfRange 4096)) /\
  (* KSA-LIBC-CORE-05 *)
  (forall f,
    ~ frame_sound (libc5_assigns_upstream f 4) mem_empty
        (mem_write mem_empty (libc5_witness_loc f) 0 42) /\
    zone_sub (libc5_written_c99 f 4) (libc5_assigns_verified f 4)) /\
  (* KSA-LIBC-CORE-06 *)
  (forall f,
    let '(loc, off) := libc6_witness_addr f in
    ~ frame_sound (libc6_assigns_upstream f 4) mem_empty
        (mem_write mem_empty loc off 7) /\
    zone_sub (libc6_written_c99 f 4) (libc6_assigns_verified f 4)) /\
  (* KSA-LIBC-CORE-07 *)
  (strcasecmp_upstream [97] [98] > 0 /\
   strcasecmp_verified [97] [98] < 0) /\
  (* KSA-LIBC-CORE-08 *)
  (imaxdiv_pre_upstream 0 (-1) = false /\
   imaxdiv_pre_verified 0 (-1) = true).
Proof.
  destruct refute_buggy_memset_memchr_uncast_c as [_ [H1u H1v]].
  destruct refute_buggy_stdio_ftell_ungetc_post as [_ [H2u _]].
  destruct refute_buggy_strnlen_neg_nstring as [H3u _].
  destruct fixed_strnlen_nstring_satisfies_spec as [_ [H3v _]].
  destruct refute_buggy_strto_errno_endptr as [H4u _].
  destruct fixed_strto_errno_endptr_satisfies_spec as [H4v _].
  destruct refute_buggy_stdlib_string_stdio_missing_assigns as [H5u _].
  destruct fixed_stdlib_string_stdio_assigns_satisfies_spec as [H5v _].
  destruct fixed_wchar_argz_assigns_satisfies_spec as [H6v _].
  destruct refute_buggy_libc_c_stubs as [H7u _].
  destruct refute_buggy_imaxdiv_renameat_perror_pre as [H8u [H8v _]].
  split; [split; [exact H1u | exact H1v] |].
  split; [split; [exact H2u | vm_compute; reflexivity] |].
  split; [split; [exact H3u | exact H3v] |].
  split; [split; [exact H4u | apply H4v] |].
  split.
  - intro f. split; [apply H5u; lia | apply H5v; lia].
  - split.
    + intro f.
      pose proof (refute_buggy_wchar_argz_missing_assigns f 4 ltac:(lia)) as H6u.
      destruct (libc6_witness_addr f) as [loc off].
      destruct H6u as [_ H6u'].
      split; [exact H6u' | apply H6v; lia].
    + split; [split; [exact H7u | vm_compute; reflexivity] | split; [exact H8u | exact H8v]].
Qed.
