From Stdlib Require Import ZArith Bool List Lia.
From KernelStdlibAuxVerified Require Import KsaBase.
Import ListNotations.

Open Scope Z_scope.

(** * KsaLibcPosix: Verified POSIX Libc Contracts for Stage 47 (KernelStdlibAux_core)

    Formalizes verified executable contracts, faithful upstream Frama-C models,
    universally quantified soundness and frame-soundness theorems, and concrete
    negative-witness refutations across all 5 POSIX share/libc defect clusters:
      - KSA-POSIX-01 (#385): time.h, sys/time.h
      - KSA-POSIX-02 (#386): sys/socket.h, netdb.h, netdb.c
      - KSA-POSIX-03 (#387): unistd.h, unistd.c, getopt.h
      - KSA-POSIX-04 (#388): pthread.h, signal.h
      - KSA-POSIX-05 (#389): sys/{msg,stat,wait,sendfile,resource}.h, __fc_select.h
*)

(** ** 1. Shared POSIX Constants, Qualifiers, and Zone / Frame Helpers *)

Definition EPERM : Z := 1.
Definition ENOENT : Z := 2.
Definition EBADF : Z := 9.
Definition EAGAIN : Z := 11.
Definition EFAULT : Z := 14.
Definition EINVAL : Z := 22.
Definition EDEADLK : Z := 35.
Definition EOVERFLOW : Z := 75.
Definition EOWNERDEAD : Z := 130.
Definition ENOTRECOVERABLE : Z := 131.

Definition CLOCK_REALTIME : Z := 0.
Definition CLOCK_MONOTONIC : Z := 1.
Definition CLOCK_PROCESS_CPUTIME_ID : Z := 2.
Definition CLOCK_THREAD_CPUTIME_ID : Z := 3.
Definition CLOCK_MONOTONIC_RAW : Z := 4.
Definition CLOCK_REALTIME_COARSE : Z := 5.
Definition CLOCK_MONOTONIC_COARSE : Z := 6.
Definition CLOCK_BOOTTIME : Z := 7.

Definition MSG_TRUNC : Z := 32.

Definition EAI_BADFLAGS : Z := -1.
Definition EAI_NONAME : Z := -2.
Definition EAI_AGAIN : Z := -3.
Definition EAI_FAIL : Z := -4.
Definition EAI_FAMILY : Z := -6.
Definition EAI_SOCKTYPE : Z := -7.
Definition EAI_SERVICE : Z := -8.
Definition EAI_MEMORY : Z := -10.
Definition EAI_SYSTEM : Z := -11.
Definition EAI_OVERFLOW : Z := -12.

Definition FC_MAX_OPEN_FILES : Z := 1024.

Definition LOC_TZNAME : loc_id := 20.
Definition LOC_DAYLIGHT : loc_id := 21.
Definition LOC_OPTARG_DEREF : loc_id := 22.
Definition LOC_OPTIND : loc_id := 23.
Definition LOC_OPTERR : loc_id := 24.
Definition LOC_OPTOPT : loc_id := 25.

Definition const_qual : c_qual := mk_c_qual true false.
Definition mut_qual : c_qual := mk_c_qual false false.

Definition has_flag (flags mask : Z) : bool :=
  negb (Z.eqb (Z.land flags mask) 0).

Definition mem_update (s : mem_state) (b off val : Z) : mem_state :=
  fun b' off' =>
    if Z.eqb b' b && Z.eqb off' off then Some val else s b' off'.

Lemma in_byte_range_iff : forall b off base lo hi,
  in_byte_range b off (mk_byte_range base lo hi) = true <->
  b = base /\ lo <= off < hi.
Proof.
  intros b off base lo hi.
  unfold in_byte_range; simpl.
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt.
  split; [intros [[H1 H2] H3]; auto | intros [H1 [H2 H3]]; auto].
Qed.

Lemma in_byte_range_false_iff : forall b off base lo hi,
  in_byte_range b off (mk_byte_range base lo hi) = false <->
  b <> base \/ off < lo \/ hi <= off.
Proof.
  intros b off base lo hi.
  destruct (in_byte_range b off (mk_byte_range base lo hi)) eqn:Heq.
  - apply in_byte_range_iff in Heq. split; [discriminate | lia].
  - split; [intros _ | intros _; reflexivity].
    destruct (Z.eq_dec b base) as [-> | Hneq]; [| left; exact Hneq].
    right.
    assert (Hnot : ~ (base = base /\ lo <= off < hi)).
    { intro H. apply in_byte_range_iff in H. congruence. }
    lia.
Qed.

Lemma zone_mem_cons_iff : forall b off r rs,
  zone_mem b off (r :: rs) = true <->
  in_byte_range b off r = true \/ zone_mem b off rs = true.
Proof.
  intros b off r rs. simpl. apply orb_true_iff.
Qed.

Lemma zone_sub_single_range : forall b lo1 hi1 lo2 hi2,
  lo2 <= lo1 ->
  hi1 <= hi2 ->
  zone_sub [mk_byte_range b lo1 hi1] [mk_byte_range b lo2 hi2].
Proof.
  intros b lo1 hi1 lo2 hi2 Hlo Hhi b' off Hmem.
  simpl in Hmem. rewrite orb_false_r in Hmem.
  apply in_byte_range_iff in Hmem.
  simpl. rewrite orb_false_r.
  apply in_byte_range_iff. lia.
Qed.

Lemma frame_sound_refute_at : forall z b off s1 s2,
  zone_mem b off z = false ->
  s2 b off <> s1 b off ->
  ~ frame_sound z s1 s2.
Proof.
  intros z b off s1 s2 Hout Hdiff Hfs.
  apply Hdiff. exact (Hfs b off Hout).
Qed.

Lemma frame_sound_refute_witness : forall z b off,
  zone_mem b off z = false ->
  exists s1 s2 : mem_state, s2 b off <> s1 b off /\ ~ frame_sound z s1 s2.
Proof.
  intros z b off Hout.
  exists (fun _ _ => Some 0), (mem_update (fun _ _ => Some 0) b off 1).
  assert (Hdiff : mem_update (fun _ _ => Some 0) b off 1 b off <> Some 0).
  { unfold mem_update. rewrite !Z.eqb_refl. simpl. discriminate. }
  split; [exact Hdiff | apply (frame_sound_refute_at z b off); assumption].
Qed.

Lemma frame_sound_preserves_unassigned : forall z b off s1 s2,
  frame_sound z s1 s2 ->
  zone_mem b off z = false ->
  s2 b off = s1 b off.
Proof.
  intros z b off s1 s2 Hfs Hout.
  exact (Hfs b off Hout).
Qed.

(** ** 2. KSA-POSIX-01 (#385): time.h and sys/time.h *)

(** *** T1: strftime zero-max bound (time.h:168-181) *)

Definition strftime_post_upstream (max res : Z) : bool :=
  Z.leb 0 res && Z.ltb res max.

Definition strftime_post_verified (max res : Z) : bool :=
  if Z.eqb max 0 then Z.eqb res 0 else Z.leb 0 res && Z.ltb res max.

Definition strftime_assigns_verified (buf : loc_id) (max : Z) : zone :=
  [mk_byte_range buf 0 max].

Definition posix_strftime_step (max : Z) (_ _ : unit) (res : Z) : Prop :=
  (max = 0 /\ res = 0) \/ (0 < max /\ 0 <= res < max).

Definition strftime_contract_verified (max : Z) : contract_spec unit Z :=
  mk_contract_spec
    (fun _ => 0 <= max)
    (fun _ => [])
    (fun _ _ res => strftime_post_verified max res = true)
    [].

Theorem strftime_upstream_unsound_zero_max :
  ~ (exists res : Z, 0 <= res /\ strftime_post_upstream 0 res = true).
Proof.
  intros [res [Hnn Hpost]].
  unfold strftime_post_upstream in Hpost.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hpost.
  lia.
Qed.

Theorem strftime_verified_zero_max_ok :
  strftime_post_verified 0 0 = true /\
  forall buf off, zone_mem buf off (strftime_assigns_verified buf 0) = false.
Proof.
  split; [reflexivity |].
  intros buf off. simpl. rewrite orb_false_r.
  apply in_byte_range_false_iff. lia.
Qed.

Theorem strftime_verified_sound : forall max,
  contract_sound_rel (posix_strftime_step max) (strftime_contract_verified max).
Proof.
  intros max s s' res Hreq Hstep.
  split; [| constructor].
  simpl. unfold strftime_post_verified.
  destruct Hstep as [[-> ->] | [Hpos Hrng]].
  - reflexivity.
  - destruct (Z.eqb max 0) eqn:Hz; [apply Z.eqb_eq in Hz; lia |].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. exact Hrng.
Qed.

Theorem strftime_verified_frame_sound : forall buf max actual s1 s2,
  zone_sub actual (strftime_assigns_verified buf max) ->
  frame_sound actual s1 s2 ->
  frame_sound (strftime_assigns_verified buf max) s1 s2.
Proof.
  intros buf max actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (strftime_assigns_verified buf max) s1 s2 Hsub Hfs).
Qed.

(** *** T2: clock_gettime error return -1, POSIX clocks, and *tp assigns (time.h:196-221) *)

Definition clock_supported_upstream (clk : Z) : bool :=
  Z.eqb clk CLOCK_REALTIME || Z.eqb clk CLOCK_MONOTONIC.

Definition clock_supported_verified (clk : Z) : bool :=
  z_mem clk [CLOCK_REALTIME; CLOCK_MONOTONIC; CLOCK_PROCESS_CPUTIME_ID;
             CLOCK_THREAD_CPUTIME_ID; CLOCK_MONOTONIC_RAW;
             CLOCK_REALTIME_COARSE; CLOCK_MONOTONIC_COARSE; CLOCK_BOOTTIME].

Definition clock_gettime_post_upstream (clk res : Z) : bool :=
  if clock_supported_upstream clk then Z.eqb res 0 else Z.eqb res EINVAL.

Definition clock_gettime_post_verified (clk res err : Z) : bool :=
  if clock_supported_verified clk then
    Z.eqb res 0 || (Z.eqb res (-1) && Z.eqb err EINVAL)
  else
    Z.eqb res (-1) && Z.eqb err EINVAL.

Definition clock_gettime_assigns_upstream (clk : Z) (tp : loc_id) : zone :=
  if clock_supported_upstream clk then [mk_byte_range tp 0 16] else [].

Definition clock_gettime_assigns_verified (tp : loc_id) : zone :=
  [mk_byte_range tp 0 16; mk_byte_range LOC_ERRNO 0 4].

Definition posix_clock_gettime_step (clk res err : Z) : Prop :=
  (clock_supported_verified clk = true /\ res = 0) \/
  (res = -1 /\ err = EINVAL).

Theorem clock_gettime_upstream_unsound_error_return :
  posix_clock_gettime_step 9999 (-1) EINVAL /\
  clock_gettime_post_upstream 9999 (-1) = false /\
  clock_gettime_post_verified 9999 (-1) EINVAL = true.
Proof.
  repeat apply conj.
  - right; auto.
  - reflexivity.
  - reflexivity.
Qed.

Theorem clock_gettime_upstream_unsound_cputime_clock : forall tp,
  posix_clock_gettime_step CLOCK_PROCESS_CPUTIME_ID 0 0 /\
  clock_gettime_post_upstream CLOCK_PROCESS_CPUTIME_ID 0 = false /\
  clock_gettime_post_verified CLOCK_PROCESS_CPUTIME_ID 0 0 = true /\
  zone_mem tp 0 (clock_gettime_assigns_upstream CLOCK_PROCESS_CPUTIME_ID tp) = false /\
  zone_mem tp 0 (clock_gettime_assigns_verified tp) = true.
Proof.
  intro tp. repeat apply conj.
  - left. split; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl. rewrite orb_true_iff. left. apply in_byte_range_iff. lia.
Qed.

Theorem clock_gettime_verified_sound : forall clk res err,
  posix_clock_gettime_step clk res err ->
  clock_gettime_post_verified clk res err = true /\
  res <> EINVAL.
Proof.
  intros clk res err Hstep.
  unfold clock_gettime_post_verified.
  destruct Hstep as [[Hsup ->] | [-> ->]].
  - rewrite Hsup. split; [reflexivity | discriminate].
  - destruct (clock_supported_verified clk); split; try reflexivity; discriminate.
Qed.

Theorem clock_gettime_verified_frame_sound : forall tp actual s1 s2,
  zone_sub actual (clock_gettime_assigns_verified tp) ->
  frame_sound actual s1 s2 ->
  frame_sound (clock_gettime_assigns_verified tp) s1 s2.
Proof.
  intros tp actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (clock_gettime_assigns_verified tp) s1 s2 Hsub Hfs).
Qed.

(** *** T3: timegm pre-1970 negative timestamps and errno assigns (time.h:150-166) *)

Definition timegm_post_upstream (res : Z) : bool :=
  Z.eqb res (-1) || Z.leb 0 res.

Definition timegm_post_verified (res : Z) : bool :=
  c_int_in_range CIKLong res.

Definition timegm_assigns_upstream (tm_loc : loc_id) : zone :=
  [mk_byte_range tm_loc 0 56].

Definition timegm_assigns_verified (tm_loc : loc_id) : zone :=
  [mk_byte_range tm_loc 0 56; mk_byte_range LOC_ERRNO 0 4].

Definition localtime_assigns_upstream (fc_tm_loc : loc_id) : zone :=
  [mk_byte_range fc_tm_loc 0 56].

Definition localtime_assigns_verified (fc_tm_loc : loc_id) : zone :=
  [mk_byte_range fc_tm_loc 0 56; mk_byte_range LOC_ERRNO 0 4].

Theorem timegm_upstream_unsound_pre1970 :
  timegm_post_upstream (-86400) = false /\
  timegm_post_verified (-86400) = true.
Proof.
  split; reflexivity.
Qed.

Theorem timegm_localtime_upstream_unsound_errno_frame : forall tm_loc,
  tm_loc <> LOC_ERRNO ->
  zone_mem LOC_ERRNO 0 (timegm_assigns_upstream tm_loc) = false /\
  zone_mem LOC_ERRNO 0 (localtime_assigns_upstream tm_loc) = false /\
  zone_mem LOC_ERRNO 0 (timegm_assigns_verified tm_loc) = true /\
  zone_mem LOC_ERRNO 0 (localtime_assigns_verified tm_loc) = true.
Proof.
  intros tm_loc Hneq.
  repeat apply conj.
  - simpl. rewrite orb_false_r. apply in_byte_range_false_iff. lia.
  - simpl. rewrite orb_false_r. apply in_byte_range_false_iff. lia.
  - unfold timegm_assigns_verified; cbn [zone_mem]; rewrite orb_true_iff; right; reflexivity.
  - unfold localtime_assigns_verified; cbn [zone_mem]; rewrite orb_true_iff; right; reflexivity.
Qed.

Theorem timegm_verified_sound : forall res,
  c_int_min CIKLong <= res <= c_int_max CIKLong ->
  timegm_post_verified res = true.
Proof.
  intros res Hrng.
  unfold timegm_post_verified. apply c_int_in_range_iff. exact Hrng.
Qed.

Theorem timegm_verified_frame_sound : forall tm_loc actual s1 s2,
  zone_sub actual (timegm_assigns_verified tm_loc) ->
  frame_sound actual s1 s2 ->
  frame_sound (timegm_assigns_verified tm_loc) s1 s2.
Proof.
  intros tm_loc actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (timegm_assigns_verified tm_loc) s1 s2 Hsub Hfs).
Qed.

(** *** T4: ctime_r 26-byte assigns (time.h:294-298) *)

Definition ctime_r_assigns_upstream (buf : loc_id) : zone :=
  [mk_byte_range buf 0 1].

Definition ctime_r_assigns_verified (buf : loc_id) : zone :=
  [mk_byte_range buf 0 26].

Theorem ctime_r_upstream_unsound_byte1 : forall buf,
  zone_mem buf 1 (ctime_r_assigns_upstream buf) = false /\
  (exists s1 s2, s2 buf 1 <> s1 buf 1 /\ ~ frame_sound (ctime_r_assigns_upstream buf) s1 s2) /\
  zone_mem buf 1 (ctime_r_assigns_verified buf) = true.
Proof.
  intro buf.
  assert (Hout : zone_mem buf 1 (ctime_r_assigns_upstream buf) = false).
  { simpl. rewrite orb_false_r. apply in_byte_range_false_iff. lia. }
  repeat apply conj.
  - exact Hout.
  - apply frame_sound_refute_witness. exact Hout.
  - simpl. rewrite orb_false_r. apply in_byte_range_iff. lia.
Qed.

Theorem ctime_r_verified_covers_26_bytes : forall buf off,
  0 <= off < 26 ->
  zone_mem buf off (ctime_r_assigns_verified buf) = true.
Proof.
  intros buf off Hrng.
  simpl. rewrite orb_false_r. apply in_byte_range_iff. auto.
Qed.

Theorem ctime_r_verified_frame_sound : forall buf n actual s1 s2,
  0 <= n <= 26 ->
  zone_sub actual [mk_byte_range buf 0 n] ->
  frame_sound actual s1 s2 ->
  frame_sound (ctime_r_assigns_verified buf) s1 s2.
Proof.
  intros buf n actual s1 s2 Hn Hsub Hfs.
  apply (frame_sound_mono actual (ctime_r_assigns_verified buf) s1 s2); [| exact Hfs].
  apply (zone_sub_trans actual [mk_byte_range buf 0 n] (ctime_r_assigns_verified buf)); [exact Hsub |].
  apply zone_sub_single_range; lia.
Qed.

(** *** T5: tzset global assigns (time.h:397-402) *)

Definition tzset_assigns_upstream : zone :=
  [mk_byte_range LOC_TZNAME 0 16].

Definition tzset_assigns_verified : zone :=
  [mk_byte_range LOC_TZNAME 0 16;
   mk_byte_range LOC_TIMEZONE 0 8;
   mk_byte_range LOC_DAYLIGHT 0 4].

Theorem tzset_upstream_unsound_missing_globals :
  zone_mem LOC_TIMEZONE 0 tzset_assigns_upstream = false /\
  zone_mem LOC_DAYLIGHT 0 tzset_assigns_upstream = false /\
  zone_mem LOC_TIMEZONE 0 tzset_assigns_verified = true /\
  zone_mem LOC_DAYLIGHT 0 tzset_assigns_verified = true.
Proof.
  repeat split; reflexivity.
Qed.

Theorem tzset_verified_frame_sound : forall actual s1 s2,
  zone_sub actual tzset_assigns_verified ->
  frame_sound actual s1 s2 ->
  frame_sound tzset_assigns_verified s1 s2.
Proof.
  intros actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual tzset_assigns_verified s1 s2 Hsub Hfs).
Qed.

(** *** T6: setitimer NULL-guarded old_value (sys/time.h:159-199) *)

Definition setitimer_post_upstream (old_is_null old_init : bool) : bool :=
  old_init.

Definition setitimer_post_verified (old_is_null old_init : bool) : bool :=
  if old_is_null then true else old_init.

Definition setitimer_assigns_upstream (itimer_loc old_loc : loc_id) : zone :=
  [mk_byte_range itimer_loc 0 32; mk_byte_range old_loc 0 32].

Definition setitimer_assigns_verified (itimer_loc old_loc : loc_id) (old_is_null : bool) : zone :=
  if old_is_null then [mk_byte_range itimer_loc 0 32]
  else [mk_byte_range itimer_loc 0 32; mk_byte_range old_loc 0 32].

Definition posix_setitimer_step (old_is_null old_init : bool) : Prop :=
  old_is_null = true \/ old_init = true.

Theorem setitimer_upstream_unsound_null_old_value :
  posix_setitimer_step true false /\
  setitimer_post_upstream true false = false /\
  setitimer_post_verified true false = true.
Proof.
  repeat apply conj.
  - left; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem setitimer_verified_sound : forall old_is_null old_init,
  posix_setitimer_step old_is_null old_init ->
  setitimer_post_verified old_is_null old_init = true.
Proof.
  intros [] old_init Hstep; simpl; [reflexivity |].
  destruct Hstep as [H | H]; [discriminate | exact H].
Qed.

Theorem setitimer_verified_frame_sound : forall itimer_loc old_loc old_is_null actual s1 s2,
  zone_sub actual (setitimer_assigns_verified itimer_loc old_loc old_is_null) ->
  frame_sound actual s1 s2 ->
  frame_sound (setitimer_assigns_verified itimer_loc old_loc old_is_null) s1 s2.
Proof.
  intros itimer_loc old_loc old_is_null actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (setitimer_assigns_verified itimer_loc old_loc old_is_null) s1 s2 Hsub Hfs).
Qed.

(** ** 3. KSA-POSIX-02 (#386): sys/socket.h, netdb.h, netdb.c *)

(** *** S1: recvmsg total iovec byte sum bound (sys/socket.h:478-498) *)

Fixpoint iov_total_bytes (iovlens : list Z) : Z :=
  match iovlens with
  | [] => 0
  | n :: ns => n + iov_total_bytes ns
  end.

Lemma iov_total_bytes_nonneg : forall iovlens,
  Forall (fun n => 0 <= n) iovlens ->
  0 <= iov_total_bytes iovlens.
Proof.
  intros iovlens Hall. induction Hall; simpl; lia.
Qed.

Definition recvmsg_post_upstream (iovlens : list Z) (res : Z) : bool :=
  Z.eqb res (-1) || (Z.leb 0 res && Z.leb res (Z.of_nat (length iovlens))).

Definition recvmsg_post_verified (iovlens : list Z) (msg_trunc : bool) (res : Z) : bool :=
  Z.eqb res (-1) ||
  (if msg_trunc then Z.leb 0 res
   else Z.leb 0 res && Z.leb res (iov_total_bytes iovlens)).

Definition posix_recvmsg_step (iovlens : list Z) (msg_trunc : bool) (res : Z) : Prop :=
  res = -1 \/
  (msg_trunc = true /\ 0 <= res) \/
  (msg_trunc = false /\ 0 <= res <= iov_total_bytes iovlens).

Theorem recvmsg_upstream_unsound_iovlen_bound :
  posix_recvmsg_step [10] false 10 /\
  recvmsg_post_upstream [10] 10 = false /\
  recvmsg_post_verified [10] false 10 = true.
Proof.
  repeat apply conj.
  - right; right; simpl; lia.
  - reflexivity.
  - reflexivity.
Qed.

Theorem recvmsg_verified_sound : forall iovlens msg_trunc res,
  posix_recvmsg_step iovlens msg_trunc res ->
  recvmsg_post_verified iovlens msg_trunc res = true.
Proof.
  intros iovlens msg_trunc res Hstep.
  unfold recvmsg_post_verified.
  destruct Hstep as [-> | [[-> Hnn] | [-> Hrng]]].
  - reflexivity.
  - rewrite orb_true_iff; right; apply Z.leb_le; exact Hnn.
  - rewrite orb_true_iff; right; rewrite andb_true_iff, !Z.leb_le; exact Hrng.
Qed.

(** *** S2: accept *addrlen assigns (sys/socket.h:302-320) *)

Definition accept_assigns_upstream (sock_loc addr_loc : loc_id) (addr_len : Z) : zone :=
  [mk_byte_range sock_loc 0 4; mk_byte_range addr_loc 0 addr_len].

Definition accept_assigns_verified (sock_loc addr_loc addrlen_loc : loc_id)
  (addr_len : Z) (addr_is_null : bool) : zone :=
  if addr_is_null then
    [mk_byte_range sock_loc 0 4; mk_byte_range LOC_ERRNO 0 4]
  else
    [mk_byte_range sock_loc 0 4;
     mk_byte_range addr_loc 0 addr_len;
     mk_byte_range addrlen_loc 0 4;
     mk_byte_range LOC_ERRNO 0 4].

Theorem accept_upstream_unsound_missing_addrlen : forall sock_loc addr_loc addrlen_loc addr_len,
  addrlen_loc <> sock_loc ->
  addrlen_loc <> addr_loc ->
  zone_mem addrlen_loc 0 (accept_assigns_upstream sock_loc addr_loc addr_len) = false /\
  zone_mem addrlen_loc 0 (accept_assigns_verified sock_loc addr_loc addrlen_loc addr_len false) = true.
Proof.
  intros sock_loc addr_loc addrlen_loc addr_len Hns Hna.
  assert (H1 : Z.eqb addrlen_loc sock_loc = false) by (apply Z.eqb_neq; exact Hns).
  assert (H2 : Z.eqb addrlen_loc addr_loc = false) by (apply Z.eqb_neq; exact Hna).
  split; unfold accept_assigns_upstream, accept_assigns_verified; simpl;
    unfold in_byte_range; simpl; rewrite H1, H2; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl. reflexivity.
Qed.

Theorem accept_verified_frame_sound : forall sock_loc addr_loc addrlen_loc addr_len addr_is_null actual s1 s2,
  zone_sub actual (accept_assigns_verified sock_loc addr_loc addrlen_loc addr_len addr_is_null) ->
  frame_sound actual s1 s2 ->
  frame_sound (accept_assigns_verified sock_loc addr_loc addrlen_loc addr_len addr_is_null) s1 s2.
Proof.
  intros sock_loc addr_loc addrlen_loc addr_len addr_is_null actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual _ s1 s2 Hsub Hfs).
Qed.

(** *** S3: getsockname truncation: *address_len may exceed old *address_len (sys/socket.h:356-370) *)

Definition getsockname_post_upstream (old_len new_len : Z) : bool :=
  Z.leb new_len old_len.

Definition getsockname_post_verified (old_len new_len written_bytes : Z) : bool :=
  Z.leb 0 new_len && Z.eqb written_bytes (Z.min old_len new_len).

Definition posix_getsockname_step (old_len actual_len written_bytes : Z) : Prop :=
  0 <= old_len /\ 0 <= actual_len /\ written_bytes = Z.min old_len actual_len.

Theorem getsockname_upstream_unsound_truncation :
  posix_getsockname_step 4 16 4 /\
  getsockname_post_upstream 4 16 = false /\
  getsockname_post_verified 4 16 4 = true.
Proof.
  repeat split; try lia; reflexivity.
Qed.

Theorem getsockname_verified_sound : forall old_len actual_len written_bytes,
  posix_getsockname_step old_len actual_len written_bytes ->
  getsockname_post_verified old_len actual_len written_bytes = true /\
  0 <= written_bytes <= old_len.
Proof.
  intros old_len actual_len written_bytes [Ho [Ha Hw]].
  split.
  - unfold getsockname_post_verified.
    rewrite andb_true_iff, Z.leb_le, Z.eqb_eq. auto.
  - lia.
Qed.

(** *** S4: recv and recvfrom MSG_TRUNC return bound (sys/socket.h:444-476) *)

Definition recv_post_upstream (len flags res init_bytes : Z) : bool :=
  Z.eqb res (-1) || (Z.leb 0 res && Z.leb res len && Z.eqb init_bytes res).

Definition recv_post_verified (len flags res init_bytes : Z) : bool :=
  Z.eqb res (-1) ||
  (Z.leb 0 res &&
   (if has_flag flags MSG_TRUNC then Z.eqb init_bytes (Z.min res len)
    else Z.leb res len && Z.eqb init_bytes res)).

Definition posix_recv_step (len flags res init_bytes : Z) : Prop :=
  0 <= len /\
  (res = -1 \/
   (has_flag flags MSG_TRUNC = true /\ 0 <= res /\ init_bytes = Z.min res len) \/
   (has_flag flags MSG_TRUNC = false /\ 0 <= res <= len /\ init_bytes = res)).

Theorem recv_upstream_unsound_msg_trunc :
  posix_recv_step 4 MSG_TRUNC 20 4 /\
  recv_post_upstream 4 MSG_TRUNC 20 4 = false /\
  recv_post_verified 4 MSG_TRUNC 20 4 = true.
Proof.
  repeat apply conj.
  - lia.
  - right; left; repeat apply conj; [reflexivity | lia | reflexivity].
  - reflexivity.
  - reflexivity.
Qed.

Theorem recv_verified_sound : forall len flags res init_bytes,
  posix_recv_step len flags res init_bytes ->
  recv_post_verified len flags res init_bytes = true /\
  (res <> -1 -> 0 <= init_bytes <= len).
Proof.
  intros len flags res init_bytes [Hlen Hcases].
  unfold recv_post_verified.
  destruct Hcases as [-> | [[Htr [Hnn Hinit]] | [Hntr [Hrng Hinit]]]].
  - split; [reflexivity | intro H; contradiction].
  - rewrite Htr. split.
    + rewrite orb_true_iff; right; rewrite andb_true_iff, Z.leb_le, Z.eqb_eq; lia.
    + intros _. lia.
  - rewrite Hntr. split.
    + rewrite orb_true_iff; right; rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq; lia.
    + intros _. lia.
Qed.

(** *** S5: getaddrinfo EAI_NONAME return set (netdb.h:166-179, netdb.c:23-68) *)

Definition getaddrinfo_errors_upstream : list Z :=
  [0; EAI_AGAIN; EAI_BADFLAGS; EAI_FAIL; EAI_FAMILY;
   EAI_MEMORY; EAI_SERVICE; EAI_SOCKTYPE; EAI_SYSTEM].

Definition getaddrinfo_errors_verified : list Z :=
  [0; EAI_AGAIN; EAI_BADFLAGS; EAI_FAIL; EAI_FAMILY;
   EAI_MEMORY; EAI_NONAME; EAI_OVERFLOW; EAI_SERVICE; EAI_SOCKTYPE; EAI_SYSTEM].

Definition getaddrinfo_post_upstream (res : Z) : bool :=
  z_mem res getaddrinfo_errors_upstream.

Definition getaddrinfo_post_verified (res : Z) : bool :=
  z_mem res getaddrinfo_errors_verified.

Theorem getaddrinfo_upstream_unsound_eai_noname :
  getaddrinfo_post_upstream EAI_NONAME = false /\
  getaddrinfo_post_verified EAI_NONAME = true.
Proof.
  split; reflexivity.
Qed.

Theorem getaddrinfo_verified_superset :
  z_subset getaddrinfo_errors_upstream getaddrinfo_errors_verified = true.
Proof.
  reflexivity.
Qed.

Theorem getaddrinfo_verified_sound : forall res,
  In res getaddrinfo_errors_verified ->
  getaddrinfo_post_verified res = true.
Proof.
  intros res Hin. unfold getaddrinfo_post_verified.
  apply z_mem_iff. exact Hin.
Qed.

(** ** 4. KSA-POSIX-03 (#387): unistd.h, unistd.c, getopt.h *)

(** *** U1: dup lowest-available-fd bound (unistd.h:818-825) *)

Definition dup_post_upstream (fildes res : Z) : bool :=
  Z.eqb res (-1) || (Z.leb fildes res && Z.ltb res FC_MAX_OPEN_FILES).

Definition dup_post_verified (res : Z) : bool :=
  Z.eqb res (-1) || (Z.leb 0 res && Z.ltb res FC_MAX_OPEN_FILES).

Definition dup_assigns_upstream (fds_loc : loc_id) (fildes : Z) : zone :=
  [mk_byte_range fds_loc fildes FC_MAX_OPEN_FILES].

Definition dup_assigns_verified (fds_loc : loc_id) : zone :=
  [mk_byte_range fds_loc 0 FC_MAX_OPEN_FILES; mk_byte_range LOC_ERRNO 0 4].

Definition posix_dup_step (res : Z) : Prop :=
  res = -1 \/ (0 <= res < FC_MAX_OPEN_FILES).

Theorem dup_upstream_unsound_lower_fd : forall fds_loc,
  posix_dup_step 3 /\
  dup_post_upstream 4 3 = false /\
  dup_post_verified 3 = true /\
  zone_mem fds_loc 3 (dup_assigns_upstream fds_loc 4) = false /\
  zone_mem fds_loc 3 (dup_assigns_verified fds_loc) = true.
Proof.
  intro fds_loc. repeat apply conj.
  - right. unfold FC_MAX_OPEN_FILES. lia.
  - reflexivity.
  - reflexivity.
  - simpl. rewrite orb_false_r. apply in_byte_range_false_iff. lia.
  - simpl. rewrite orb_true_iff. left. apply in_byte_range_iff.
    unfold FC_MAX_OPEN_FILES. lia.
Qed.

Theorem dup_verified_sound : forall res,
  posix_dup_step res ->
  dup_post_verified res = true.
Proof.
  intros res [-> | Hrng]; unfold dup_post_verified.
  - reflexivity.
  - rewrite orb_true_iff; right; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; exact Hrng.
Qed.

Theorem dup_verified_frame_sound : forall fds_loc new_fd actual s1 s2,
  0 <= new_fd < FC_MAX_OPEN_FILES ->
  zone_sub actual [mk_byte_range fds_loc new_fd (new_fd + 1); mk_byte_range LOC_ERRNO 0 4] ->
  frame_sound actual s1 s2 ->
  frame_sound (dup_assigns_verified fds_loc) s1 s2.
Proof.
  intros fds_loc new_fd actual s1 s2 Hfd Hsub Hfs.
  apply (frame_sound_mono actual (dup_assigns_verified fds_loc) s1 s2); [| exact Hfs].
  intros b off Hmem.
  specialize (Hsub b off Hmem).
  simpl in Hsub. rewrite orb_false_r in Hsub.
  apply orb_true_iff in Hsub.
  simpl. rewrite orb_false_r, orb_true_iff.
  destruct Hsub as [H1 | H2].
  - left. apply in_byte_range_iff in H1. apply in_byte_range_iff. lia.
  - right. exact H2.
Qed.

(** *** U2: getgroups grouplist[0..n-1] assigns (unistd.h:953-956) *)

Definition getgroups_assigns_upstream : zone := [].

Definition getgroups_assigns_verified (grouplist_loc : loc_id) (gidsetsize : Z) : zone :=
  if Z.ltb 0 gidsetsize then
    [mk_byte_range grouplist_loc 0 (4 * gidsetsize); mk_byte_range LOC_ERRNO 0 4]
  else
    [mk_byte_range LOC_ERRNO 0 4].

Theorem getgroups_upstream_unsound_missing_grouplist : forall grouplist_loc,
  zone_mem grouplist_loc 0 getgroups_assigns_upstream = false /\
  (exists s1 s2, s2 grouplist_loc 0 <> s1 grouplist_loc 0 /\
                 ~ frame_sound getgroups_assigns_upstream s1 s2) /\
  zone_mem grouplist_loc 0 (getgroups_assigns_verified grouplist_loc 1) = true.
Proof.
  intro grouplist_loc. repeat apply conj.
  - reflexivity.
  - apply frame_sound_refute_witness. reflexivity.
  - simpl. rewrite orb_true_iff. left. apply in_byte_range_iff. lia.
Qed.

Theorem getgroups_verified_covers_elements : forall grouplist_loc gidsetsize i,
  0 <= i < gidsetsize ->
  zone_mem grouplist_loc (4 * i) (getgroups_assigns_verified grouplist_loc gidsetsize) = true.
Proof.
  intros grouplist_loc gidsetsize i Hi.
  unfold getgroups_assigns_verified.
  destruct (Z.ltb 0 gidsetsize) eqn:Hpos; [| apply Z.ltb_ge in Hpos; lia].
  cbn [zone_mem]. rewrite orb_true_iff. left. apply in_byte_range_iff. lia.
Qed.

Theorem getgroups_verified_frame_sound : forall grouplist_loc gidsetsize actual s1 s2,
  zone_sub actual (getgroups_assigns_verified grouplist_loc gidsetsize) ->
  frame_sound actual s1 s2 ->
  frame_sound (getgroups_assigns_verified grouplist_loc gidsetsize) s1 s2.
Proof.
  intros grouplist_loc gidsetsize actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (getgroups_assigns_verified grouplist_loc gidsetsize) s1 s2 Hsub Hfs).
Qed.

(** *** U3: getopt assigns optarg instead of *optarg (unistd.h:1375-1379) *)

Definition getopt_assigns_upstream : zone :=
  [mk_byte_range LOC_OPTARG_DEREF 0 1;
   mk_byte_range LOC_OPTIND 0 4;
   mk_byte_range LOC_OPTERR 0 4;
   mk_byte_range LOC_OPTOPT 0 4].

Definition getopt_assigns_verified : zone :=
  [mk_byte_range LOC_OPTARG 0 8;
   mk_byte_range LOC_OPTIND 0 4;
   mk_byte_range LOC_OPTERR 0 4;
   mk_byte_range LOC_OPTOPT 0 4].

Theorem getopt_upstream_unsound_optarg_vs_deref :
  zone_mem LOC_OPTARG 0 getopt_assigns_upstream = false /\
  zone_mem LOC_OPTARG_DEREF 0 getopt_assigns_upstream = true /\
  zone_mem LOC_OPTARG 0 getopt_assigns_verified = true /\
  zone_mem LOC_OPTARG_DEREF 0 getopt_assigns_verified = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem getopt_verified_frame_sound : forall actual s1 s2,
  zone_sub actual getopt_assigns_verified ->
  frame_sound actual s1 s2 ->
  frame_sound getopt_assigns_verified s1 s2 /\
  s2 LOC_OPTARG_DEREF 0 = s1 LOC_OPTARG_DEREF 0.
Proof.
  intros actual s1 s2 Hsub Hfs.
  assert (Hspec : frame_sound getopt_assigns_verified s1 s2).
  { exact (frame_sound_mono actual getopt_assigns_verified s1 s2 Hsub Hfs). }
  split; [exact Hspec | apply Hspec; reflexivity].
Qed.

(** *** U4: getopt_long *longind assigns and \valid_read on const longopts (getopt.h:40-91, unistd.c:67-110) *)

Definition getopt_long_assigns_upstream (flag_loc : loc_id) : zone :=
  [mk_byte_range LOC_OPTARG 0 8;
   mk_byte_range LOC_OPTIND 0 4;
   mk_byte_range LOC_OPTOPT 0 4;
   mk_byte_range flag_loc 0 4].

Definition getopt_long_assigns_verified (flag_loc longind_loc : loc_id) (longind_is_null : bool) : zone :=
  if longind_is_null then
    [mk_byte_range LOC_OPTARG 0 8;
     mk_byte_range LOC_OPTIND 0 4;
     mk_byte_range LOC_OPTOPT 0 4;
     mk_byte_range flag_loc 0 4]
  else
    [mk_byte_range LOC_OPTARG 0 8;
     mk_byte_range LOC_OPTIND 0 4;
     mk_byte_range LOC_OPTOPT 0 4;
     mk_byte_range flag_loc 0 4;
     mk_byte_range longind_loc 0 4].

Definition getopt_long_longopts_pre_upstream (q : c_qual) (readable : bool) : bool :=
  readable && negb (cq_const q).

Definition getopt_long_longopts_pre_verified (q : c_qual) (readable : bool) : bool :=
  readable.

Theorem getopt_long_upstream_unsound_missing_longind : forall flag_loc longind_loc,
  longind_loc <> LOC_OPTARG ->
  longind_loc <> LOC_OPTIND ->
  longind_loc <> LOC_OPTOPT ->
  longind_loc <> flag_loc ->
  zone_mem longind_loc 0 (getopt_long_assigns_upstream flag_loc) = false /\
  zone_mem longind_loc 0 (getopt_long_assigns_verified flag_loc longind_loc false) = true.
Proof.
  intros flag_loc longind_loc H1 H2 H3 H4.
  split.
  - unfold getopt_long_assigns_upstream; cbn [zone_mem]; rewrite !orb_false_iff.
    repeat apply conj; try reflexivity; apply in_byte_range_false_iff; lia.
  - unfold getopt_long_assigns_verified; cbn [zone_mem]; rewrite !orb_true_iff.
    right; right; right; right; left. apply in_byte_range_iff. lia.
Qed.

Theorem getopt_long_upstream_unsound_const_longopts :
  getopt_long_longopts_pre_upstream const_qual true = false /\
  getopt_long_longopts_pre_verified const_qual true = true.
Proof.
  split; reflexivity.
Qed.

Theorem getopt_long_verified_sound : forall q readable flag_loc longind_loc longind_is_null actual s1 s2,
  readable = true ->
  zone_sub actual (getopt_long_assigns_verified flag_loc longind_loc longind_is_null) ->
  frame_sound actual s1 s2 ->
  getopt_long_longopts_pre_verified q readable = true /\
  frame_sound (getopt_long_assigns_verified flag_loc longind_loc longind_is_null) s1 s2.
Proof.
  intros q readable flag_loc longind_loc longind_is_null actual s1 s2 Hread Hsub Hfs.
  split; [exact Hread | exact (frame_sound_mono actual _ s1 s2 Hsub Hfs)].
Qed.

(** ** 5. KSA-POSIX-04 (#388): pthread.h and signal.h *)

(** *** P1: pthread_cond_wait error codes and *cond, *mutex assigns (pthread.h:309-317) *)

Definition pthread_cond_wait_post_upstream (res : Z) : bool :=
  Z.eqb res 0.

Definition pthread_cond_wait_errors_verified : list Z :=
  [0; EINVAL; EPERM].

Definition pthread_cond_wait_post_verified (res : Z) : bool :=
  z_mem res pthread_cond_wait_errors_verified.

Definition pthread_cond_wait_assigns_upstream : zone := [].

Definition pthread_cond_wait_assigns_verified (cond_loc mutex_loc : loc_id) : zone :=
  [mk_byte_range cond_loc 0 48; mk_byte_range mutex_loc 0 40].

Theorem pthread_cond_wait_upstream_unsound_eperm :
  pthread_cond_wait_post_upstream EPERM = false /\
  pthread_cond_wait_post_verified EPERM = true.
Proof.
  split; reflexivity.
Qed.

Theorem pthread_cond_wait_upstream_unsound_missing_assigns : forall cond_loc mutex_loc,
  zone_mem cond_loc 0 pthread_cond_wait_assigns_upstream = false /\
  zone_mem mutex_loc 0 pthread_cond_wait_assigns_upstream = false /\
  zone_mem cond_loc 0 (pthread_cond_wait_assigns_verified cond_loc mutex_loc) = true /\
  zone_mem mutex_loc 0 (pthread_cond_wait_assigns_verified cond_loc mutex_loc) = true.
Proof.
  intros cond_loc mutex_loc. repeat apply conj.
  - reflexivity.
  - reflexivity.
  - simpl. rewrite orb_true_iff. left. apply in_byte_range_iff. lia.
  - simpl. rewrite orb_true_iff. right. rewrite orb_false_r. apply in_byte_range_iff. lia.
Qed.

Theorem pthread_cond_wait_verified_sound : forall res cond_loc mutex_loc actual s1 s2,
  In res pthread_cond_wait_errors_verified ->
  zone_sub actual (pthread_cond_wait_assigns_verified cond_loc mutex_loc) ->
  frame_sound actual s1 s2 ->
  pthread_cond_wait_post_verified res = true /\
  frame_sound (pthread_cond_wait_assigns_verified cond_loc mutex_loc) s1 s2.
Proof.
  intros res cond_loc mutex_loc actual s1 s2 Hin Hsub Hfs.
  split.
  - unfold pthread_cond_wait_post_verified. apply z_mem_iff. exact Hin.
  - exact (frame_sound_mono actual _ s1 s2 Hsub Hfs).
Qed.

(** *** P2: pthread_mutex_lock EOWNERDEAD for robust mutexes (pthread.h:464-476) *)

Definition pthread_mutex_lock_errors_upstream : list Z :=
  [0; EAGAIN; EINVAL; EDEADLK].

Definition pthread_mutex_lock_errors_verified : list Z :=
  [0; EAGAIN; EINVAL; EDEADLK; EOWNERDEAD; ENOTRECOVERABLE].

Definition pthread_mutex_lock_post_upstream (res : Z) : bool :=
  z_mem res pthread_mutex_lock_errors_upstream.

Definition pthread_mutex_lock_post_verified (res : Z) : bool :=
  z_mem res pthread_mutex_lock_errors_verified.

Theorem pthread_mutex_lock_upstream_unsound_eownerdead :
  pthread_mutex_lock_post_upstream EOWNERDEAD = false /\
  pthread_mutex_lock_post_verified EOWNERDEAD = true.
Proof.
  split; reflexivity.
Qed.

Theorem pthread_mutex_lock_verified_superset :
  z_subset pthread_mutex_lock_errors_upstream pthread_mutex_lock_errors_verified = true.
Proof.
  reflexivity.
Qed.

Theorem pthread_mutex_lock_verified_sound : forall res,
  In res pthread_mutex_lock_errors_verified ->
  pthread_mutex_lock_post_verified res = true.
Proof.
  intros res Hin. unfold pthread_mutex_lock_post_verified.
  apply z_mem_iff. exact Hin.
Qed.

(** *** P3: pthread_once callback side-effect assigns (pthread.h:580-584) *)

Definition pthread_once_assigns_upstream (once_loc : loc_id) : zone :=
  [mk_byte_range once_loc 0 4].

Definition pthread_once_assigns_verified (once_loc : loc_id) (cb_footprint : zone) : zone :=
  mk_byte_range once_loc 0 4 :: cb_footprint.

Theorem pthread_once_upstream_unsound_callback_effects : forall once_loc g_loc,
  g_loc <> once_loc ->
  zone_mem g_loc 0 (pthread_once_assigns_upstream once_loc) = false /\
  zone_mem g_loc 0 (pthread_once_assigns_verified once_loc [mk_byte_range g_loc 0 4]) = true.
Proof.
  intros once_loc g_loc Hneq.
  assert (E1 : Z.eqb g_loc once_loc = false) by (apply Z.eqb_neq; exact Hneq).
  split; unfold pthread_once_assigns_upstream, pthread_once_assigns_verified; simpl;
    unfold in_byte_range; simpl; rewrite E1; simpl.
  - reflexivity.
  - rewrite Z.eqb_refl. reflexivity.
Qed.

Theorem pthread_once_verified_frame_sound : forall once_loc cb_footprint actual s1 s2,
  zone_sub actual (pthread_once_assigns_verified once_loc cb_footprint) ->
  frame_sound actual s1 s2 ->
  frame_sound (pthread_once_assigns_verified once_loc cb_footprint) s1 s2.
Proof.
  intros once_loc cb_footprint actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual _ s1 s2 Hsub Hfs).
Qed.

(** *** P4: pthread_sigmask non-negative errno return (signal.h:275-289)

    POSIX.1-2017 and POSIX.1-2024 ([pthread_sigmask]): on success the
    function returns 0, otherwise the corresponding error number; the only
    error listed is [EINVAL] ("shall fail if" [how] is not one of the defined
    values). [EFAULT] is a Linux system-call error that POSIX does not list,
    and the contract's [requires] clauses already rule out an invalid [set] or
    [oldset] address. Frama-C's libc names [EFAULT] as [__FC_EFAULT], which
    not every machdep defines, so a contract that mentions it does not type
    under such a machdep. *)

Definition pthread_sigmask_post_upstream (res : Z) : bool :=
  Z.eqb res 0 || Z.eqb res (-1).

Definition pthread_sigmask_errors_verified : list Z :=
  [0; EINVAL].

Definition pthread_sigmask_post_verified (res : Z) : bool :=
  z_mem res pthread_sigmask_errors_verified.

Theorem pthread_sigmask_upstream_unsound_einval :
  pthread_sigmask_post_upstream EINVAL = false /\
  pthread_sigmask_post_verified EINVAL = true /\
  pthread_sigmask_post_verified (-1) = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem pthread_sigmask_verified_nonneg : forall res,
  pthread_sigmask_post_verified res = true ->
  0 <= res /\ res <> -1.
Proof.
  intros res H.
  unfold pthread_sigmask_post_verified, pthread_sigmask_errors_verified in H.
  apply z_mem_iff in H.
  unfold EINVAL in H.
  destruct H as [<- | [<- | []]]; lia.
Qed.

Theorem pthread_sigmask_verified_sound : forall res,
  In res pthread_sigmask_errors_verified ->
  pthread_sigmask_post_verified res = true.
Proof.
  intros res Hin. unfold pthread_sigmask_post_verified.
  apply z_mem_iff. exact Hin.
Qed.

(** The verified post-condition admits exactly the POSIX results: 0 and
    [EINVAL]. In particular it does not admit [EFAULT]. *)
Theorem pthread_sigmask_verified_posix_only :
  (forall res, pthread_sigmask_post_verified res = true <-> res = 0 \/ res = EINVAL) /\
  pthread_sigmask_post_verified EFAULT = false.
Proof.
  split; [| reflexivity].
  intro res. unfold pthread_sigmask_post_verified, pthread_sigmask_errors_verified.
  rewrite z_mem_iff. simpl. split.
  - intros [<- | [<- | []]]; auto.
  - intros [-> | ->]; auto.
Qed.

(** ** 6. KSA-POSIX-05 (#389): sys/{msg,stat,wait,sendfile,resource}.h and __fc_select.h *)

(** *** Y1: msgrcv sizeof(long) + msgsz assigns including leading mtype (sys/msg.h:47-52) *)

Definition msgrcv_assigns_upstream (msgp_loc : loc_id) (msgsz : Z) : zone :=
  [mk_byte_range msgp_loc 0 msgsz].

Definition msgrcv_assigns_verified (msgp_loc : loc_id) (msgsz : Z) : zone :=
  [mk_byte_range msgp_loc 0 (c_int_size CIKLong + msgsz);
   mk_byte_range LOC_ERRNO 0 4].

Theorem msgrcv_upstream_unsound_mtext_offset : forall msgp_loc msgsz,
  0 < msgsz ->
  zone_mem msgp_loc (c_int_size CIKLong + msgsz - 1) (msgrcv_assigns_upstream msgp_loc msgsz) = false /\
  zone_mem msgp_loc (c_int_size CIKLong + msgsz - 1) (msgrcv_assigns_verified msgp_loc msgsz) = true.
Proof.
  intros msgp_loc msgsz Hpos.
  split; unfold msgrcv_assigns_upstream, msgrcv_assigns_verified; cbn [zone_mem c_int_size].
  - rewrite orb_false_r. apply in_byte_range_false_iff. lia.
  - rewrite orb_true_iff. left. apply in_byte_range_iff. lia.
Qed.

Theorem msgrcv_verified_covers_mtype_and_mtext : forall msgp_loc msgsz off,
  0 <= msgsz ->
  0 <= off < c_int_size CIKLong + msgsz ->
  zone_mem msgp_loc off (msgrcv_assigns_verified msgp_loc msgsz) = true.
Proof.
  intros msgp_loc msgsz off Hsz Hoff.
  unfold msgrcv_assigns_verified. cbn [zone_mem].
  rewrite orb_true_iff. left. apply in_byte_range_iff. auto.
Qed.

Theorem msgrcv_verified_frame_sound : forall msgp_loc msgsz actual s1 s2,
  zone_sub actual (msgrcv_assigns_verified msgp_loc msgsz) ->
  frame_sound actual s1 s2 ->
  frame_sound (msgrcv_assigns_verified msgp_loc msgsz) s1 s2.
Proof.
  intros msgp_loc msgsz actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual (msgrcv_assigns_verified msgp_loc msgsz) s1 s2 Hsub Hfs).
Qed.

(** *** Y2: utimensat and futimens errno assigns (sys/stat.h:166-198) *)

Definition utimensat_assigns_upstream (fs_loc : loc_id) : zone :=
  [mk_byte_range fs_loc 0 1].

Definition utimensat_assigns_verified (fs_loc : loc_id) : zone :=
  [mk_byte_range fs_loc 0 1; mk_byte_range LOC_ERRNO 0 4].

Definition futimens_assigns_upstream (fd_loc : loc_id) : zone :=
  [mk_byte_range fd_loc 0 1].

Definition futimens_assigns_verified (fd_loc : loc_id) : zone :=
  [mk_byte_range fd_loc 0 1; mk_byte_range LOC_ERRNO 0 4].

Theorem utimensat_futimens_upstream_unsound_errno : forall fs_loc fd_loc,
  fs_loc <> LOC_ERRNO ->
  fd_loc <> LOC_ERRNO ->
  zone_mem LOC_ERRNO 0 (utimensat_assigns_upstream fs_loc) = false /\
  zone_mem LOC_ERRNO 0 (futimens_assigns_upstream fd_loc) = false /\
  zone_mem LOC_ERRNO 0 (utimensat_assigns_verified fs_loc) = true /\
  zone_mem LOC_ERRNO 0 (futimens_assigns_verified fd_loc) = true.
Proof.
  intros fs_loc fd_loc Hfs Hfd.
  repeat apply conj.
  - unfold utimensat_assigns_upstream; cbn [zone_mem]; rewrite orb_false_r; apply in_byte_range_false_iff; lia.
  - unfold futimens_assigns_upstream; cbn [zone_mem]; rewrite orb_false_r; apply in_byte_range_false_iff; lia.
  - unfold utimensat_assigns_verified; cbn [zone_mem]; rewrite orb_true_iff; right; reflexivity.
  - unfold futimens_assigns_verified; cbn [zone_mem]; rewrite orb_true_iff; right; reflexivity.
Qed.

Theorem utimensat_futimens_verified_frame_sound : forall fs_loc fd_loc a1 a2 s1 s2 s3 s4,
  zone_sub a1 (utimensat_assigns_verified fs_loc) ->
  frame_sound a1 s1 s2 ->
  zone_sub a2 (futimens_assigns_verified fd_loc) ->
  frame_sound a2 s3 s4 ->
  frame_sound (utimensat_assigns_verified fs_loc) s1 s2 /\
  frame_sound (futimens_assigns_verified fd_loc) s3 s4.
Proof.
  intros fs_loc fd_loc a1 a2 s1 s2 s3 s4 Hs1 Hf1 Hs2 Hf2.
  split.
  - exact (frame_sound_mono a1 _ s1 s2 Hs1 Hf1).
  - exact (frame_sound_mono a2 _ s3 s4 Hs2 Hf2).
Qed.

(** *** Y3: waitpid res > 0 guard on \initialized(stat_loc) (sys/wait.h:77-78) *)

Definition waitpid_post_upstream (res : Z) (stat_is_null stat_init : bool) : bool :=
  if Z.leb 0 res && negb stat_is_null then stat_init else true.

Definition waitpid_post_verified (res : Z) (stat_is_null stat_init : bool) : bool :=
  if Z.ltb 0 res && negb stat_is_null then stat_init else true.

Definition posix_waitpid_step (stat_is_null : bool) (_ _ : unit) (out : Z * bool) : Prop :=
  let (res, stat_init) := out in
  res = -1 \/
  res = 0 \/
  (0 < res /\ (stat_is_null = true \/ stat_init = true)).

Definition waitpid_contract_verified (stat_is_null : bool) : contract_spec unit (Z * bool) :=
  mk_contract_spec
    (fun _ => True)
    (fun _ => [])
    (fun _ _ out => waitpid_post_verified (fst out) stat_is_null (snd out) = true)
    [].

Theorem waitpid_upstream_unsound_wnohang_zero :
  posix_waitpid_step false tt tt (0, false) /\
  waitpid_post_upstream 0 false false = false /\
  waitpid_post_verified 0 false false = true.
Proof.
  repeat apply conj.
  - right; left; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem waitpid_verified_sound : forall stat_is_null,
  contract_sound_rel (posix_waitpid_step stat_is_null)
                     (waitpid_contract_verified stat_is_null).
Proof.
  intros stat_is_null s s' [res stat_init] _ Hstep.
  split; [| constructor].
  simpl. unfold waitpid_post_verified.
  destruct Hstep as [-> | [-> | [Hpos Hinit]]].
  - reflexivity.
  - reflexivity.
  - assert (Hlt : Z.ltb 0 res = true) by (apply Z.ltb_lt; exact Hpos).
    rewrite Hlt. destruct stat_is_null; simpl.
    + reflexivity.
    + destruct Hinit as [H | H]; [discriminate | exact H].
Qed.

(** *** Y4: sendfile NULL-guarded \initialized(offset) and assigns (sys/sendfile.h:29, 36) *)

Definition sendfile_post_upstream (off_is_null off_init : bool) : bool :=
  off_init.

Definition sendfile_post_verified (off_is_null off_init : bool) : bool :=
  if off_is_null then true else off_init.

Definition sendfile_assigns_upstream (out_fd_loc off_loc : loc_id) : zone :=
  [mk_byte_range out_fd_loc 0 4; mk_byte_range off_loc 0 8].

Definition sendfile_assigns_verified (out_fd_loc off_loc : loc_id) (off_is_null : bool) : zone :=
  if off_is_null then
    [mk_byte_range out_fd_loc 0 4; mk_byte_range LOC_ERRNO 0 4]
  else
    [mk_byte_range out_fd_loc 0 4; mk_byte_range off_loc 0 8; mk_byte_range LOC_ERRNO 0 4].

Definition posix_sendfile_step (off_is_null off_init : bool) : Prop :=
  off_is_null = true \/ off_init = true.

Theorem sendfile_upstream_unsound_null_offset :
  posix_sendfile_step true false /\
  sendfile_post_upstream true false = false /\
  sendfile_post_verified true false = true.
Proof.
  repeat apply conj.
  - left; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem sendfile_verified_sound : forall off_is_null off_init,
  posix_sendfile_step off_is_null off_init ->
  sendfile_post_verified off_is_null off_init = true.
Proof.
  intros [] off_init Hstep; simpl; [reflexivity |].
  destruct Hstep as [H | H]; [discriminate | exact H].
Qed.

Theorem sendfile_verified_frame_sound : forall out_fd_loc off_loc off_is_null actual s1 s2,
  zone_sub actual (sendfile_assigns_verified out_fd_loc off_loc off_is_null) ->
  frame_sound actual s1 s2 ->
  frame_sound (sendfile_assigns_verified out_fd_loc off_loc off_is_null) s1 s2.
Proof.
  intros out_fd_loc off_loc off_is_null actual s1 s2 Hsub Hfs.
  exact (frame_sound_mono actual _ s1 s2 Hsub Hfs).
Qed.

(** *** Y5: pselect \valid_read and no *sigmask assigns on const (__fc_select.h:29-32) *)

Definition pselect_const_pre_upstream (timeout_q sigmask_q : c_qual)
  (timeout_readable sigmask_readable : bool) : bool :=
  timeout_readable && negb (cq_const timeout_q) &&
  sigmask_readable && negb (cq_const sigmask_q).

Definition pselect_const_pre_verified (timeout_q sigmask_q : c_qual)
  (timeout_readable sigmask_readable : bool) : bool :=
  timeout_readable && sigmask_readable.

Definition pselect_assigns_upstream (fds_loc sigmask_loc : loc_id) : zone :=
  [mk_byte_range fds_loc 0 128; mk_byte_range sigmask_loc 0 128].

Definition pselect_assigns_verified (fds_loc : loc_id) : zone :=
  [mk_byte_range fds_loc 0 128; mk_byte_range LOC_ERRNO 0 4].

Theorem pselect_upstream_unsound_const_valid :
  pselect_const_pre_upstream const_qual const_qual true true = false /\
  pselect_const_pre_verified const_qual const_qual true true = true.
Proof.
  split; reflexivity.
Qed.

Theorem pselect_upstream_unsound_sigmask_assigns : forall fds_loc sigmask_loc,
  sigmask_loc <> fds_loc ->
  sigmask_loc <> LOC_ERRNO ->
  zone_mem sigmask_loc 0 (pselect_assigns_upstream fds_loc sigmask_loc) = true /\
  zone_mem sigmask_loc 0 (pselect_assigns_verified fds_loc) = false.
Proof.
  intros fds_loc sigmask_loc Hnf Hne.
  split.
  - unfold pselect_assigns_upstream; cbn [zone_mem]; rewrite !orb_true_iff.
    right; left. apply in_byte_range_iff. lia.
  - unfold pselect_assigns_verified; cbn [zone_mem]; rewrite !orb_false_iff.
    repeat apply conj; try reflexivity; apply in_byte_range_false_iff; lia.
Qed.

Theorem pselect_verified_sound : forall timeout_q sigmask_q fds_loc sigmask_loc off actual s1 s2,
  sigmask_loc <> fds_loc ->
  sigmask_loc <> LOC_ERRNO ->
  zone_sub actual (pselect_assigns_verified fds_loc) ->
  frame_sound actual s1 s2 ->
  pselect_const_pre_verified timeout_q sigmask_q true true = true /\
  frame_sound (pselect_assigns_verified fds_loc) s1 s2 /\
  s2 sigmask_loc off = s1 sigmask_loc off.
Proof.
  intros timeout_q sigmask_q fds_loc sigmask_loc off actual s1 s2 Hnf Hne Hsub Hfs.
  assert (Hspec : frame_sound (pselect_assigns_verified fds_loc) s1 s2).
  { exact (frame_sound_mono actual _ s1 s2 Hsub Hfs). }
  repeat apply conj.
  - reflexivity.
  - exact Hspec.
  - apply (frame_sound_preserves_unassigned (pselect_assigns_verified fds_loc) sigmask_loc off);
      [exact Hspec |].
    unfold pselect_assigns_verified; cbn [zone_mem]; rewrite !orb_false_iff.
    repeat apply conj; try reflexivity; apply in_byte_range_false_iff; lia.
Qed.

(** *** Y6: setrlimit no *rlp assigns on const (sys/resource.h:70) *)

Definition setrlimit_assigns_upstream (rlim_state_loc rlp_loc : loc_id) : zone :=
  [mk_byte_range rlim_state_loc 0 16; mk_byte_range rlp_loc 0 16].

Definition setrlimit_assigns_verified (rlim_state_loc : loc_id) : zone :=
  [mk_byte_range rlim_state_loc 0 16; mk_byte_range LOC_ERRNO 0 4].

Theorem setrlimit_upstream_unsound_const_rlp_assigns : forall rlim_state_loc rlp_loc,
  rlp_loc <> rlim_state_loc ->
  rlp_loc <> LOC_ERRNO ->
  zone_mem rlp_loc 0 (setrlimit_assigns_upstream rlim_state_loc rlp_loc) = true /\
  zone_mem rlp_loc 0 (setrlimit_assigns_verified rlim_state_loc) = false.
Proof.
  intros rlim_state_loc rlp_loc Hnr Hne.
  split.
  - unfold setrlimit_assigns_upstream; cbn [zone_mem]; rewrite !orb_true_iff.
    right; left. apply in_byte_range_iff. lia.
  - unfold setrlimit_assigns_verified; cbn [zone_mem]; rewrite !orb_false_iff.
    repeat apply conj; try reflexivity; apply in_byte_range_false_iff; lia.
Qed.

Theorem setrlimit_verified_frame_sound : forall rlim_state_loc rlp_loc off actual s1 s2,
  rlp_loc <> rlim_state_loc ->
  rlp_loc <> LOC_ERRNO ->
  zone_sub actual (setrlimit_assigns_verified rlim_state_loc) ->
  frame_sound actual s1 s2 ->
  frame_sound (setrlimit_assigns_verified rlim_state_loc) s1 s2 /\
  s2 rlp_loc off = s1 rlp_loc off.
Proof.
  intros rlim_state_loc rlp_loc off actual s1 s2 Hnr Hne Hsub Hfs.
  assert (Hspec : frame_sound (setrlimit_assigns_verified rlim_state_loc) s1 s2).
  { exact (frame_sound_mono actual _ s1 s2 Hsub Hfs). }
  split; [exact Hspec |].
  apply (frame_sound_preserves_unassigned (setrlimit_assigns_verified rlim_state_loc) rlp_loc off);
    [exact Hspec |].
  unfold setrlimit_assigns_verified; cbn [zone_mem]; rewrite !orb_false_iff.
  repeat apply conj; try reflexivity; apply in_byte_range_false_iff; lia.
Qed.

(** ** 7. Unified Stage 47 POSIX Cluster Witness Summary *)

Theorem ksa_libc_posix_all_clusters_refute_upstream :
  (~ (exists res, 0 <= res /\ strftime_post_upstream 0 res = true)) /\
  clock_gettime_post_upstream 9999 (-1) = false /\
  timegm_post_upstream (-86400) = false /\
  recvmsg_post_upstream [10] 10 = false /\
  getsockname_post_upstream 4 16 = false /\
  recv_post_upstream 4 MSG_TRUNC 20 4 = false /\
  getaddrinfo_post_upstream EAI_NONAME = false /\
  dup_post_upstream 4 3 = false /\
  getopt_long_longopts_pre_upstream const_qual true = false /\
  pthread_cond_wait_post_upstream EPERM = false /\
  pthread_mutex_lock_post_upstream EOWNERDEAD = false /\
  pthread_sigmask_post_upstream EINVAL = false /\
  waitpid_post_upstream 0 false false = false /\
  sendfile_post_upstream true false = false /\
  pselect_const_pre_upstream const_qual const_qual true true = false.
Proof.
  split; [exact strftime_upstream_unsound_zero_max |].
  repeat split; reflexivity.
Qed.
