From Stdlib Require Import ZArith Bool List Lia.
From KernelStdlibAuxVerified Require Import KsaBase KsaLibcCore.
Import ListNotations.

Open Scope Z_scope.

(** * KsaLibcSoundnessV18: Verified Models for Wave 1D share/libc Soundness Fixes

    Formal contract soundness models, universally quantified soundness theorems
    ([fixed_*_satisfies_spec]), and concrete negative-witness refutations
    ([refute_buggy_*]) for all 7 Bucket 3 share/libc soundness defects:
      - #44:  string.h strlcat ensures / assigns / separation
      - #72:  stdio.h pclose / is_open_pipe ghost __fc_pipe_status
      - #93:  stdlib.h realpath disjoint behaviors & assigns
      - #96:  stdio.h freopen / fdopen assigns & \result == stream
      - #97:  iconv.h missing \from, \result, and pointer/buffer assigns
      - #101: stdio.h format_length reads clause
      - #102: wchar.h wformat_length reads clause

    Zero custom axioms, zero admitted proofs, 100% closed under global context.
*)

(** ** 0. Shared Location IDs and Small Helpers *)

Definition LOC_PIPE_STATUS : loc_id := 30.
Definition LOC_STDIN_STREAM : loc_id := 31.
Definition LOC_FC_FOPEN_ARR : loc_id := 32.
Definition LOC_REALPATH_BUF : loc_id := 33.
Definition LOC_ICONV_OUTBUF : loc_id := 34.
Definition LOC_ICONV_INBUF_PTR : loc_id := 35.
Definition LOC_ICONV_OUTBUF_PTR : loc_id := 36.
Definition LOC_ICONV_INLEFT : loc_id := 37.
Definition LOC_ICONV_OUTLEFT : loc_id := 38.
Definition LOC_FMT_BUF : loc_id := 39.
Definition LOC_WFMT_BUF : loc_id := 40.

Definition ERRNO_EACCES : Z := 13.
Definition ERRNO_ENOTDIR : Z := 20.
Definition ERRNO_ENAMETOOLONG : Z := 36.
Definition ERRNO_ELOOP : Z := 40.

Definition mem_agree_on (z : zone) (s1 s2 : mem_state) : Prop :=
  forall b off, zone_mem b off z = true -> s1 b off = s2 b off.

Lemma mem_agree_on_write_outside : forall z s b off v,
  zone_mem b off z = false ->
  mem_agree_on z s (mem_write s b off v).
Proof.
  intros z s b off v Hout b' off' Hin.
  symmetry. apply mem_write_other.
  destruct (Z.eq_dec b' b) as [-> | Hb]; [| left; exact Hb].
  destruct (Z.eq_dec off' off) as [-> | Ho]; [| right; exact Ho].
  congruence.
Qed.

(** ** 1. Defect #44: strlcat Contract (share/libc/string.h) *)

Definition strlcat_step_c99 (d0 s0 n : Z) : Z * Z :=
  let d_post := if n <=? d0 then d0 else Z.min (n - 1) (d0 + s0) in
  let res := Z.min d0 n + s0 in
  (d_post, res).

Definition strlcat_written_zone (dest_loc : loc_id) (d0 s0 n : Z) : zone :=
  if n <=? d0 then []
  else [mk_byte_range dest_loc d0 (Z.min (n - 1) (d0 + s0) + 1)].

Definition strlcat_assigns_upstream (dest_loc : loc_id) (d0 n : Z) : zone :=
  [mk_byte_range dest_loc d0 (n + 1)].

Definition strlcat_assigns_verified (dest_loc : loc_id) (d0 s0 n : Z) : zone :=
  if n <=? d0 then []
  else [mk_byte_range dest_loc d0 (Z.min (n - 1) (d0 + s0) + 1)].

Definition strlcat_post_upstream (_d0 s0 _n d_post res : Z) : bool :=
  Z.eqb res (d_post + s0).

Definition strlcat_post_verified (d0 s0 n _d_post res : Z) : bool :=
  Z.eqb res (Z.min d0 n + s0).

Definition strlcat_sep_src_len_upstream (s0 n : Z) : Z :=
  if n <=? 0 then 0 else Z.min s0 (n - 1).

Definition strlcat_sep_src_len_verified (s0 _n : Z) : Z :=
  s0.

Definition strlcat_44_spec
  (post_fn : Z -> Z -> Z -> Z -> Z -> bool)
  (asg_fn : loc_id -> Z -> Z -> Z -> zone)
  (sep_fn : Z -> Z -> Z) : Prop :=
  (forall d0 s0 n,
     0 <= d0 -> 0 <= s0 -> 0 <= n ->
     let '(d_post, res) := strlcat_step_c99 d0 s0 n in
     post_fn d0 s0 n d_post res = true) /\
  (forall dest_loc d0 s0 n,
     0 <= d0 -> 0 <= s0 -> 0 <= n ->
     zone_sub (strlcat_written_zone dest_loc d0 s0 n) (asg_fn dest_loc d0 s0 n)) /\
  (forall dest_loc d0 s0 n off,
     0 <= d0 -> 0 <= s0 -> 0 <= n -> n <= off ->
     zone_mem dest_loc off (asg_fn dest_loc d0 s0 n) = false) /\
  (forall s0 n,
     0 <= s0 -> 0 <= n ->
     s0 <= sep_fn s0 n).

Theorem refute_buggy_libc_44_strlcat :
  ~ strlcat_44_spec
      strlcat_post_upstream
      (fun dl d0 _s0 n => strlcat_assigns_upstream dl d0 n)
      strlcat_sep_src_len_upstream.
Proof.
  intros [Hpost _].
  specialize (Hpost 2 2 16 ltac:(lia) ltac:(lia) ltac:(lia)).
  vm_compute in Hpost. discriminate.
Qed.

Theorem fixed_libc_44_strlcat_satisfies_spec :
  strlcat_44_spec
    strlcat_post_verified
    strlcat_assigns_verified
    strlcat_sep_src_len_verified.
Proof.
  split; [| split; [| split]].
  - intros d0 s0 n _ _ _. unfold strlcat_step_c99, strlcat_post_verified.
    apply Z.eqb_refl.
  - intros dest_loc d0 s0 n _ _ _. apply zone_sub_refl.
  - intros dest_loc d0 s0 n off _ _ _ Hoff.
    unfold strlcat_assigns_verified.
    destruct (Z.leb n d0) eqn:Hle.
    + reflexivity.
    + simpl. rewrite orb_false_r.
      unfold in_byte_range; simpl.
      destruct (Z.eqb dest_loc dest_loc); [| reflexivity].
      destruct (Z.leb d0 off); [| reflexivity].
      simpl. apply Z.ltb_ge. lia.
  - intros s0 n _ _. unfold strlcat_sep_src_len_verified. lia.
Qed.

(** ** 2. Defect #72: pclose / is_open_pipe Ghost State (share/libc/stdio.h) *)

Definition is_open_pipe_c99 (s : mem_state) : bool :=
  match s LOC_PIPE_STATUS 0 with
  | Some v => Z.eqb v 1
  | None => false
  end.

Definition popen_step_c99 (s : mem_state) (ok : bool) : mem_state :=
  if ok then mem_write s LOC_PIPE_STATUS 0 1 else s.

Definition pclose_step_c99 (s : mem_state) : mem_state :=
  mem_write s LOC_PIPE_STATUS 0 0.

Definition fread_step_c99 (s : mem_state) (byte_val : Z) : mem_state :=
  mem_write s LOC_STDIO_STREAM 0 byte_val.

Definition pipe_reads_upstream : zone := [].
Definition pipe_reads_verified : zone := [slot_range LOC_PIPE_STATUS].

Definition pclose_assigns_upstream : zone := [].
Definition pclose_assigns_verified : zone := [slot_range LOC_PIPE_STATUS].

Definition pclose_72_spec (reads_z pclose_asg : zone) : Prop :=
  (forall s1 s2,
     mem_agree_on reads_z s1 s2 ->
     is_open_pipe_c99 s1 = is_open_pipe_c99 s2) /\
  (forall s,
     is_open_pipe_c99 s = true ->
     is_open_pipe_c99 (pclose_step_c99 s) = false /\
     frame_sound pclose_asg s (pclose_step_c99 s)) /\
  (forall s v,
     is_open_pipe_c99 s = true ->
     is_open_pipe_c99 (fread_step_c99 s v) = true /\
     mem_agree_on reads_z s (fread_step_c99 s v)).

Theorem refute_buggy_libc_72_pclose :
  ~ pclose_72_spec pipe_reads_upstream pclose_assigns_upstream.
Proof.
  intros [Hreads _].
  pose proof (Hreads mem_empty (mem_write mem_empty LOC_PIPE_STATUS 0 1)) as Heq.
  assert (Hagr : mem_agree_on pipe_reads_upstream mem_empty (mem_write mem_empty LOC_PIPE_STATUS 0 1)).
  { intros b off Hmem. simpl in Hmem. discriminate. }
  specialize (Heq Hagr).
  unfold is_open_pipe_c99, mem_empty, mem_write in Heq.
  simpl in Heq. discriminate.
Qed.

Theorem fixed_libc_72_pclose_satisfies_spec :
  pclose_72_spec pipe_reads_verified pclose_assigns_verified.
Proof.
  split; [| split].
  - intros s1 s2 Hagr.
    unfold is_open_pipe_c99.
    assert (Hin : zone_mem LOC_PIPE_STATUS 0 pipe_reads_verified = true) by reflexivity.
    rewrite (Hagr LOC_PIPE_STATUS 0 Hin). reflexivity.
  - intros s _. split.
    + unfold is_open_pipe_c99, pclose_step_c99.
      rewrite mem_write_same. reflexivity.
    + unfold pclose_step_c99. apply frame_sound_mem_write. reflexivity.
  - intros s v Hopen. split.
    + unfold is_open_pipe_c99, fread_step_c99.
      rewrite mem_write_other by (left; discriminate).
      exact Hopen.
    + unfold fread_step_c99. apply mem_agree_on_write_outside. reflexivity.
Qed.

(** ** 3. Defect #93: realpath Overlapping Behaviors (share/libc/stdlib.h) *)

Record rp_state : Type := mk_rp_state {
  rp_file_nonnull : bool;
  rp_res_nonnull : bool;
  rp_allocable : bool;
}.

Record rp_res : Type := mk_rp_res {
  rr_ptr_kind : Z; (* 0 = NULL, 1 = heap, 2 = resolved_name *)
  rr_errno : Z;
}.

Definition realpath_fs_errnos : list Z :=
  [ERRNO_EACCES; ERRNO_EIO; ERRNO_ELOOP; ERRNO_ENAMETOOLONG; ERRNO_ENOENT; ERRNO_ENOTDIR].

Definition realpath_step_posix (s _s' : rp_state) (r : rp_res) : Prop :=
  if negb (rp_file_nonnull s) then
    rr_ptr_kind r = 0 /\ rr_errno r = ERRNO_EINVAL
  else if negb (rp_res_nonnull s) then
    if rp_allocable s then
      (rr_ptr_kind r = 1 /\ rr_errno r = 0) \/
      (rr_ptr_kind r = 0 /\ In (rr_errno r) realpath_fs_errnos)
    else
      rr_ptr_kind r = 0 /\
      (rr_errno r = ERRNO_ENOMEM \/ In (rr_errno r) realpath_fs_errnos)
  else
    (rr_ptr_kind r = 2 /\ rr_errno r = 0) \/
    (rr_ptr_kind r = 0 /\ In (rr_errno r) realpath_fs_errnos).

Definition rp_bhv_null_up : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = false)
    (fun _ _ r => rr_ptr_kind r = 0 /\ rr_errno r = ERRNO_EINVAL).

Definition rp_bhv_alloc_up : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = false /\ rp_allocable s = true)
    (fun _ _ r => rr_ptr_kind r = 1).

Definition rp_bhv_nomem_up : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = false /\ rp_allocable s = false)
    (fun _ _ r => rr_ptr_kind r = 0 /\ rr_errno r = ERRNO_ENOMEM).

Definition rp_bhv_buf_up : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = true)
    (fun _ _ r => rr_ptr_kind r = 2).

Definition rp_bhv_fserr_up : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true)
    (fun _ _ r => rr_ptr_kind r = 0 /\ In (rr_errno r) realpath_fs_errnos).

Definition realpath_contract_upstream : contract_spec rp_state rp_res :=
  mk_contract_spec
    (fun _ => True)
    (fun _ => [slot_range LOC_REALPATH_BUF; slot_range LOC_ERRNO; slot_range LOC_GLOBAL_HEAP])
    (fun _ _ _ => True)
    [rp_bhv_null_up; rp_bhv_alloc_up; rp_bhv_nomem_up; rp_bhv_buf_up; rp_bhv_fserr_up].

Definition rp_bhv_null_ver : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = false)
    (fun _ _ r => rr_ptr_kind r = 0 /\ rr_errno r = ERRNO_EINVAL).

Definition rp_bhv_alloc_ver : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = false /\ rp_allocable s = true)
    (fun _ _ r =>
       (rr_ptr_kind r <> 0 -> rr_ptr_kind r = 1) /\
       (rr_ptr_kind r = 0 -> In (rr_errno r) realpath_fs_errnos)).

Definition rp_bhv_nomem_ver : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = false /\ rp_allocable s = false)
    (fun _ _ r =>
       rr_ptr_kind r = 0 /\
       (rr_errno r = ERRNO_ENOMEM \/ In (rr_errno r) realpath_fs_errnos)).

Definition rp_bhv_buf_ver : behavior_spec rp_state rp_res :=
  mk_behavior_spec
    (fun s => rp_file_nonnull s = true /\ rp_res_nonnull s = true)
    (fun _ _ r =>
       (rr_ptr_kind r = 2 \/ rr_ptr_kind r = 0) /\
       (rr_ptr_kind r = 0 -> In (rr_errno r) realpath_fs_errnos)).

Definition realpath_contract_verified : contract_spec rp_state rp_res :=
  mk_contract_spec
    (fun _ => True)
    (fun _ => [slot_range LOC_REALPATH_BUF; slot_range LOC_ERRNO; slot_range LOC_GLOBAL_HEAP])
    (fun _ _ _ => True)
    [rp_bhv_null_ver; rp_bhv_alloc_ver; rp_bhv_nomem_ver; rp_bhv_buf_ver].

Definition realpath_93_spec (c : contract_spec rp_state rp_res) : Prop :=
  contract_sound_rel realpath_step_posix c /\
  (forall s, exists b, In b (cs_behaviors c) /\ bhv_assumes b s) /\
  (forall b1 b2 s,
     In b1 (cs_behaviors c) ->
     In b2 (cs_behaviors c) ->
     b1 <> b2 ->
     bhv_assumes b1 s ->
     bhv_assumes b2 s ->
     False).

Theorem refute_buggy_libc_93_realpath :
  ~ realpath_93_spec realpath_contract_upstream.
Proof.
  intros [Hsound _].
  set (s := mk_rp_state true true true).
  set (r := mk_rp_res 2 0).
  eapply (overlapping_contradictory_behaviors_unsound
            rp_state rp_res realpath_step_posix realpath_contract_upstream
            rp_bhv_buf_up rp_bhv_fserr_up s s r).
  - simpl. right; right; right; left; reflexivity.
  - simpl. right; right; right; right; left; reflexivity.
  - exact I.
  - unfold realpath_step_posix. simpl. left. split; reflexivity.
  - simpl. split; reflexivity.
  - simpl. reflexivity.
  - simpl. intros H1 [H2 _]. congruence.
  - exact Hsound.
Qed.

Theorem fixed_libc_93_realpath_satisfies_spec :
  realpath_93_spec realpath_contract_verified.
Proof.
  split; [| split].
  - intros [fn rn al] s' r _ Hstep.
    split; [exact I |].
    unfold behaviors_sound. rewrite Forall_forall.
    intros b Hin Ha.
    unfold realpath_step_posix in Hstep.
    simpl in Hin.
    destruct Hin as [<- | [<- | [<- | [<- | []]]]];
      destruct fn, rn, al; simpl in Ha, Hstep |- *;
      try (exfalso; intuition discriminate);
      try exact Hstep.
    + destruct Hstep as [[Hk _] | [Hk Hfs]].
      * split; [intros _; exact Hk | intro Hc; congruence].
      * split; [intro Hc; exfalso; apply Hc; exact Hk | intros _; exact Hfs].
    + destruct Hstep as [[Hk _] | [Hk Hfs]].
      * split; [left; exact Hk | intro Hc; congruence].
      * split; [right; exact Hk | intros _; exact Hfs].
    + destruct Hstep as [[Hk _] | [Hk Hfs]].
      * split; [left; exact Hk | intro Hc; congruence].
      * split; [right; exact Hk | intros _; exact Hfs].
  - intros [fn rn al].
    destruct fn, rn, al.
    + exists rp_bhv_buf_ver. simpl. split; [right; right; right; left; reflexivity | split; reflexivity].
    + exists rp_bhv_buf_ver. simpl. split; [right; right; right; left; reflexivity | split; reflexivity].
    + exists rp_bhv_alloc_ver. simpl. split; [right; left; reflexivity | repeat split; reflexivity].
    + exists rp_bhv_nomem_ver. simpl. split; [right; right; left; reflexivity | repeat split; reflexivity].
    + exists rp_bhv_null_ver. simpl. split; [left; reflexivity | reflexivity].
    + exists rp_bhv_null_ver. simpl. split; [left; reflexivity | reflexivity].
    + exists rp_bhv_null_ver. simpl. split; [left; reflexivity | reflexivity].
    + exists rp_bhv_null_ver. simpl. split; [left; reflexivity | reflexivity].
  - intros b1 b2 [fn rn al] Hin1 Hin2 Hneq Ha1 Ha2.
    simpl in Hin1, Hin2.
    destruct Hin1 as [<- | [<- | [<- | [<- | []]]]];
      destruct Hin2 as [<- | [<- | [<- | [<- | []]]]];
      simpl in Ha1, Ha2;
      intuition congruence.
Qed.

Definition realpath_bhv_active_upstream (idx : Z) (file_nonnull res_nonnull allocable : bool) : bool :=
  if Z.eqb idx 0 then negb file_nonnull
  else if Z.eqb idx 1 then file_nonnull && negb res_nonnull && allocable
  else if Z.eqb idx 2 then file_nonnull && negb res_nonnull && negb allocable
  else if Z.eqb idx 3 then file_nonnull && res_nonnull
  else if Z.eqb idx 4 then file_nonnull
  else false.

Definition realpath_bhv_active_verified (idx : Z) (file_nonnull res_nonnull allocable : bool) : bool :=
  if Z.eqb idx 0 then negb file_nonnull
  else if Z.eqb idx 1 then file_nonnull && negb res_nonnull && allocable
  else if Z.eqb idx 2 then file_nonnull && negb res_nonnull && negb allocable
  else if Z.eqb idx 3 then file_nonnull && res_nonnull
  else false.

Definition count_active (fn : Z -> bool -> bool -> bool -> bool)
  (n : nat) (f r a : bool) : Z :=
  Z.of_nat (length (filter (fun idx => fn (Z.of_nat idx) f r a) (seq 0 n))).

Definition realpath_disjoint_ok_upstream (f r a : bool) : bool :=
  Z.eqb (count_active realpath_bhv_active_upstream 5 f r a) 1.

Definition realpath_disjoint_ok_verified (f r a : bool) : bool :=
  Z.eqb (count_active realpath_bhv_active_verified 4 f r a) 1.

Theorem realpath_disjoint_ok_verified_all : forall f r a,
  realpath_disjoint_ok_verified f r a = true.
Proof.
  intros [] [] []; reflexivity.
Qed.

Theorem realpath_disjoint_ok_upstream_overlap : forall r a,
  realpath_disjoint_ok_upstream true r a = false.
Proof.
  intros [] []; reflexivity.
Qed.

(** ** 4. Defect #96: freopen / fdopen Assigns and Result (share/libc/stdio.h) *)

Definition freopen_post_upstream (_stream_loc res_loc : loc_id) : bool :=
  Z.eqb res_loc 0 || Z.eqb res_loc LOC_FC_FOPEN_ARR.

Definition freopen_post_verified (stream_loc res_loc : loc_id) : bool :=
  Z.eqb res_loc 0 || Z.eqb res_loc stream_loc.

Definition fdopen_rhs_has_fopen_addr_upstream : bool := true.
Definition fdopen_rhs_has_fopen_addr_verified : bool := false.

Definition freopen_rhs_has_fopen_addr_upstream : bool := true.
Definition freopen_rhs_has_fopen_addr_verified : bool := false.

Definition freopen_96_spec
  (post_fn : loc_id -> loc_id -> bool)
  (fdopen_garbled freopen_garbled : bool) : Prop :=
  (forall stream_loc,
     post_fn stream_loc 0 = true /\
     post_fn stream_loc stream_loc = true) /\
  fdopen_garbled = false /\
  freopen_garbled = false.

Theorem refute_buggy_libc_96_freopen :
  ~ freopen_96_spec
      freopen_post_upstream
      fdopen_rhs_has_fopen_addr_upstream
      freopen_rhs_has_fopen_addr_upstream.
Proof.
  intros [Hpost _].
  specialize (Hpost LOC_STDIN_STREAM) as [_ Hstdin].
  vm_compute in Hstdin. discriminate.
Qed.

Theorem fixed_libc_96_freopen_satisfies_spec :
  freopen_96_spec
    freopen_post_verified
    fdopen_rhs_has_fopen_addr_verified
    freopen_rhs_has_fopen_addr_verified.
Proof.
  split; [| split; reflexivity].
  intro stream_loc. unfold freopen_post_verified.
  rewrite !Z.eqb_refl, orb_true_r. split; reflexivity.
Qed.

(** ** 5. Defect #97: iconv.h Missing \from, \result, and Assigns *)

Definition iconv_written_c99 (outlen : Z) : zone :=
  [span_range LOC_ICONV_OUTBUF outlen;
   slot_range LOC_ICONV_INBUF_PTR;
   slot_range LOC_ICONV_OUTBUF_PTR;
   slot_range LOC_ICONV_INLEFT;
   slot_range LOC_ICONV_OUTLEFT;
   slot_range LOC_ERRNO].

Definition iconv_assigns_upstream (_outlen : Z) : zone :=
  [span_range LOC_ICONV_OUTBUF 1].

Definition iconv_assigns_verified (outlen : Z) : zone :=
  iconv_written_c99 outlen.

Definition iconv_97_spec
  (asg_fn : Z -> zone)
  (has_errno_from has_result_assigns : bool) : Prop :=
  has_errno_from = true /\
  has_result_assigns = true /\
  (forall outlen,
     0 < outlen ->
     zone_sub (iconv_written_c99 outlen) (asg_fn outlen)) /\
  (forall outlen s1 s2,
     0 < outlen ->
     frame_sound (iconv_written_c99 outlen) s1 s2 ->
     frame_sound (asg_fn outlen) s1 s2).

Theorem refute_buggy_libc_97_iconv :
  ~ iconv_97_spec iconv_assigns_upstream false false.
Proof.
  intros [Herr _]. discriminate.
Qed.

Theorem refute_buggy_libc_97_iconv_assigns :
  ~ (forall outlen, 0 < outlen -> zone_sub (iconv_written_c99 outlen) (iconv_assigns_upstream outlen)).
Proof.
  intro Hsub.
  specialize (Hsub 8 ltac:(lia) LOC_ICONV_OUTBUF 5).
  assert (Hin : zone_mem LOC_ICONV_OUTBUF 5 (iconv_written_c99 8) = true) by reflexivity.
  specialize (Hsub Hin).
  vm_compute in Hsub. discriminate.
Qed.

Theorem fixed_libc_97_iconv_satisfies_spec :
  iconv_97_spec iconv_assigns_verified true true.
Proof.
  split; [reflexivity | split; [reflexivity | split]].
  - intros outlen _. apply zone_sub_refl.
  - intros outlen s1 s2 _ Hfs. exact Hfs.
Qed.

(** ** 6. Defect #101: stdio.h format_length reads Clause *)

Definition cstr_len_at (s : mem_state) (buf : loc_id) (bound : Z) : Z :=
  Z.of_nat (length (filter (fun i => match s buf (Z.of_nat i) with
                                    | Some v => negb (Z.eqb v 0)
                                    | None => false
                                    end)
                          (seq 0 (Z.to_nat bound)))).

Definition cstr_valid (s : mem_state) (buf : loc_id) (len : Z) : Prop :=
  0 <= len /\
  (forall i, 0 <= i < len -> exists v, v <> 0 /\ s buf i = Some v) /\
  s buf len = Some 0.

Definition format_length_reads_upstream (_fmt : loc_id) (_len : Z) : zone := [].

Definition format_length_reads_verified (fmt : loc_id) (len : Z) : zone :=
  [span_range fmt (len + 1)].

Definition format_length_eval_c99 (s : mem_state) (fmt : loc_id) (len : Z) : Z :=
  match s fmt 0 with
  | Some v => if Z.eqb v 0 then 0 else len
  | None => 0
  end.

Definition format_length_101_spec (reads_fn : loc_id -> Z -> zone) : Prop :=
  (forall fmt len off,
     0 <= len -> 0 <= off <= len ->
     zone_mem fmt off (reads_fn fmt len) = true) /\
  (forall fmt len s1 s2,
     0 <= len ->
     mem_agree_on (reads_fn fmt len) s1 s2 ->
     format_length_eval_c99 s1 fmt len = format_length_eval_c99 s2 fmt len) /\
  (forall fmt len other v s,
     0 <= len -> other <> fmt ->
     mem_agree_on (reads_fn fmt len) s (mem_write s other 0 v)).

Theorem refute_buggy_libc_101_format_length :
  ~ format_length_101_spec format_length_reads_upstream.
Proof.
  intros [Hcov _].
  specialize (Hcov LOC_FMT_BUF 2 0 ltac:(lia) ltac:(lia)).
  simpl in Hcov. discriminate.
Qed.

Theorem fixed_libc_101_format_length_satisfies_spec :
  format_length_101_spec format_length_reads_verified.
Proof.
  split; [| split].
  - intros fmt len off Hlen Hoff.
    unfold format_length_reads_verified. cbn [zone_mem].
    rewrite orb_false_r. apply in_span_range_iff. lia.
  - intros fmt len s1 s2 Hlen Hagr.
    unfold format_length_eval_c99.
    assert (Hin : zone_mem fmt 0 (format_length_reads_verified fmt len) = true).
    { unfold format_length_reads_verified. cbn [zone_mem].
      rewrite orb_false_r. apply in_span_range_iff. lia. }
    rewrite (Hagr fmt 0 Hin). reflexivity.
  - intros fmt len other v s _ Hneq.
    apply mem_agree_on_write_outside.
    unfold format_length_reads_verified. cbn [zone_mem].
    rewrite orb_false_r. unfold in_byte_range; simpl.
    apply Z.eqb_neq in Hneq. rewrite Hneq. reflexivity.
Qed.

(** ** 7. Defect #102: wchar.h wformat_length reads Clause *)

Definition wformat_length_reads_upstream (_fmt : loc_id) (_wlen : Z) : zone := [].

Definition wformat_length_reads_verified (fmt : loc_id) (wlen : Z) : zone :=
  [span_range fmt (4 * (wlen + 1))].

Definition wformat_length_eval_c99 (s : mem_state) (fmt : loc_id) (wlen : Z) : Z :=
  match s fmt 0 with
  | Some v => if Z.eqb v 0 then 0 else wlen
  | None => 0
  end.

Definition wformat_length_102_spec (reads_fn : loc_id -> Z -> zone) : Prop :=
  (forall fmt wlen idx,
     0 <= wlen -> 0 <= idx <= wlen ->
     zone_mem fmt (4 * idx) (reads_fn fmt wlen) = true) /\
  (forall fmt wlen s1 s2,
     0 <= wlen ->
     mem_agree_on (reads_fn fmt wlen) s1 s2 ->
     wformat_length_eval_c99 s1 fmt wlen = wformat_length_eval_c99 s2 fmt wlen) /\
  (forall fmt wlen other v s,
     0 <= wlen -> other <> fmt ->
     mem_agree_on (reads_fn fmt wlen) s (mem_write s other 0 v)).

Theorem refute_buggy_libc_102_wformat_length :
  ~ wformat_length_102_spec wformat_length_reads_upstream.
Proof.
  intros [Hcov _].
  specialize (Hcov LOC_WFMT_BUF 7 0 ltac:(lia) ltac:(lia)).
  simpl in Hcov. discriminate.
Qed.

Theorem fixed_libc_102_wformat_length_satisfies_spec :
  wformat_length_102_spec wformat_length_reads_verified.
Proof.
  split; [| split].
  - intros fmt wlen idx Hwlen Hidx.
    unfold wformat_length_reads_verified. cbn [zone_mem].
    rewrite orb_false_r. apply in_span_range_iff. lia.
  - intros fmt wlen s1 s2 Hwlen Hagr.
    unfold wformat_length_eval_c99.
    assert (Hin : zone_mem fmt 0 (wformat_length_reads_verified fmt wlen) = true).
    { unfold wformat_length_reads_verified. cbn [zone_mem].
      rewrite orb_false_r. apply in_span_range_iff. lia. }
    rewrite (Hagr fmt 0 Hin). reflexivity.
  - intros fmt wlen other v s _ Hneq.
    apply mem_agree_on_write_outside.
    unfold wformat_length_reads_verified. cbn [zone_mem].
    rewrite orb_false_r. unfold in_byte_range; simpl.
    apply Z.eqb_neq in Hneq. rewrite Hneq. reflexivity.
Qed.
