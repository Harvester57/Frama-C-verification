(** * LogicCompCertBridge: LogicEval_core against CompCert 3.18.

    The concrete semantics of [LogicTypes] is stated on an abstract memory
    [cmem].  This file instantiates it on the CompCert memory model
    ([Memory.Mem.mem]) and on terminating Clight executions
    ([ClightBigstep.exec_stmt]), with no mirror of any CompCert definition:

    - Section 1: the view of a CompCert memory as a [cmem] (aligned 32-bit
      integer cells of the blocks that exist at a given point);
    - Section 2: [\valid], [\valid_read], [\separated], [\offset],
      [\base_addr], [\block_length] and [\initialized] against
      [Mem.range_perm], [Mem.store] and [Mem.load];
    - Section 3: integer arithmetic, casts and the bitwise complement
      against [Integers.Int];
    - Section 4: annotations and contracts against [exec_stmt], with a
      Clight statement proved to satisfy a contract. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes MemPredicates EvalTerms SpecTransfer.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert memories as concrete memories                         *)
(** ========================================================================= *)

Definition blk (b : base_id) : block := Z.to_pos b.

Definition aligned4 (o : Z) : bool := o mod 4 =? 0.

(** The cell [(b, o)] holds the 32-bit integer stored at offset [o] of the
    block of [b], when [o] is aligned and the block is older than [nb]. *)
Definition mem_view (nb : block) (M : Mem.mem) : cmem :=
  fun b o =>
    if (0 <? b) && aligned4 o && Pos.ltb (blk b) nb then
      match Mem.load Mint32 M (blk b) o with
      | Some (Vint i) => Some (VInt (Int.signed i))
      | _ => None
      end
    else None.

Definition cenv_of (env : model_env) (nb : block) (M Mold : Mem.mem) (vars : list Z) : cenv :=
  mk_cenv env (mem_view nb M) (mem_view nb Mold) vars.

(** Permissions of the memory agree with the validity of the bases. *)
Definition match_validity (env : model_env) (M : Mem.mem) : Prop :=
  forall b o n w,
    0 < b -> range_valid env w b o n = true ->
    Mem.range_perm M (blk b) o (o + n) Cur (if w then Writable else Readable).

Lemma blk_inj : forall b b', 0 < b -> 0 < b' -> blk b = blk b' -> b = b'.
Proof. intros b b' Hb Hb' H. apply Z2Pos.inj; assumption. Qed.

Lemma aligned4_divide : forall o, aligned4 o = true -> (4 | o).
Proof.
  intros o H. apply Z.eqb_eq in H. apply Z.mod_divide; [lia | exact H].
Qed.

Theorem bridge_view_load : forall nb M b o v,
  mem_view nb M b o = Some v ->
  0 < b /\ aligned4 o = true /\ Plt (blk b) nb /\
  exists i, Mem.load Mint32 M (blk b) o = Some (Vint i) /\ v = VInt (Int.signed i).
Proof.
  intros nb M b o v H. unfold mem_view in H.
  destruct ((0 <? b) && aligned4 o && Pos.ltb (blk b) nb) eqn:Eg; [|discriminate].
  apply andb_true_iff in Eg. destruct Eg as [Eg Hlt].
  apply andb_true_iff in Eg. destruct Eg as [Hb Ha].
  apply Z.ltb_lt in Hb. apply Pos.ltb_lt in Hlt.
  destruct (Mem.load Mint32 M (blk b) o) as [[| i | | | |]|] eqn:El; try discriminate.
  inversion H; subst. repeat split; try assumption. exists i. split; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: memory predicates                                              *)
(** ========================================================================= *)

(** A [\valid] or [\valid_read] predicate that holds gives the CompCert
    permission on every byte of the range. *)
Theorem bridge_valid_range_perm : forall env M E w es p lo hi b o l h,
  match_validity (ce_env E) M ->
  peval E (PValid w es p lo hi) = Some true ->
  ceval E p = Some (VPtr b o) -> ceval E lo = Some (VInt l) -> ceval E hi = Some (VInt h) ->
  env = ce_env E -> 0 < b -> l <= h ->
  Mem.range_perm M (blk b) (o + l * es) (o + l * es + (h - l + 1) * es) Cur
    (if w then Writable else Readable).
Proof.
  intros env M E w es p lo hi b o l h Hm Hp Ep El Eh _ Hb Hlh.
  simpl in Hp. rewrite Ep, El, Eh in Hp. inversion Hp as [Hv]. unfold c_valid in Hv.
  destruct (h <? l) eqn:Ehl; [apply Z.ltb_lt in Ehl; lia|].
  apply Hm; assumption.
Qed.

(** The same from the abstract status. *)
Theorem bridge_valid_status_range_perm : forall M A E w es p lo hi b o l h,
  match_validity (ce_env E) M -> wf_aenv A -> gamma_env A E ->
  apred false A (PValid w es p lo hi) = STrue ->
  ceval E p = Some (VPtr b o) -> ceval E lo = Some (VInt l) -> ceval E hi = Some (VInt h) ->
  0 < b -> l <= h ->
  Mem.range_perm M (blk b) (o + l * es) (o + l * es + (h - l + 1) * es) Cur
    (if w then Writable else Readable).
Proof.
  intros M A E w es p lo hi b o l h Hm W G Hs Ep El Eh Hb Hlh.
  apply (bridge_valid_range_perm (ce_env E) M E w es p lo hi b o l h); try assumption.
  - apply (apred_true_holds _ A E W G Hs).
  - reflexivity.
Qed.

(** [\valid(p)] on an aligned [int *]: the store succeeds. *)
Theorem bridge_valid_int_store : forall M E p b o v,
  match_validity (ce_env E) M ->
  peval E (PValid true 4 p (TConst 0) (TConst 0)) = Some true ->
  ceval E p = Some (VPtr b o) -> 0 < b -> aligned4 o = true ->
  exists M', Mem.store Mint32 M (blk b) o v = Some M'.
Proof.
  intros M E p b o v Hm Hp Ep Hb Ha.
  pose proof (bridge_valid_range_perm (ce_env E) M E true 4 p (TConst 0) (TConst 0)
                b o 0 0 Hm Hp Ep eq_refl eq_refl eq_refl Hb ltac:(lia)) as Hr.
  destruct (Mem.valid_access_store M Mint32 (blk b) o v) as [M' HM'].
  - split; [|apply aligned4_divide; exact Ha].
    intros i Hi. apply Hr. simpl in Hi. lia.
  - exists M'. exact HM'.
Qed.

(** [\valid_read(p)] on an aligned [int *]: the load succeeds. *)
Theorem bridge_valid_read_int_load : forall M E p b o,
  match_validity (ce_env E) M ->
  peval E (PValid false 4 p (TConst 0) (TConst 0)) = Some true ->
  ceval E p = Some (VPtr b o) -> 0 < b -> aligned4 o = true ->
  exists v, Mem.load Mint32 M (blk b) o = Some v.
Proof.
  intros M E p b o Hm Hp Ep Hb Ha.
  pose proof (bridge_valid_range_perm (ce_env E) M E false 4 p (TConst 0) (TConst 0)
                b o 0 0 Hm Hp Ep eq_refl eq_refl eq_refl Hb ltac:(lia)) as Hr.
  apply Mem.valid_access_load. split; [|apply aligned4_divide; exact Ha].
  intros i Hi. apply Hr. simpl in Hi. lia.
Qed.

(** [\separated(p1, p2)] on two [int *]: a store through one does not
    change what is read through the other. *)
Theorem bridge_separated_store_load : forall M M' E p1 p2 b1 o1 b2 o2 v,
  peval E (PSeparated 4 p1 (TConst 0) (TConst 0) 4 p2 (TConst 0) (TConst 0)) = Some true ->
  ceval E p1 = Some (VPtr b1 o1) -> ceval E p2 = Some (VPtr b2 o2) ->
  0 < b1 -> 0 < b2 ->
  Mem.store Mint32 M (blk b1) o1 v = Some M' ->
  Mem.load Mint32 M' (blk b2) o2 = Mem.load Mint32 M (blk b2) o2.
Proof.
  intros M M' E p1 p2 b1 o1 b2 o2 v Hp E1 E2 Hb1 Hb2 Hst.
  simpl in Hp. rewrite E1, E2 in Hp. inversion Hp as [Hs]. clear Hp.
  unfold c_separated in Hs. simpl in Hs.
  apply (Mem.load_store_other _ _ _ _ _ _ Hst).
  destruct (b1 =? b2) eqn:Eb; simpl in Hs.
  - right. unfold bytes_disjoint in Hs. apply orb_true_iff in Hs.
    simpl. destruct Hs as [Hs|Hs]; apply Z.leb_le in Hs; lia.
  - left. apply Z.eqb_neq in Eb. intro Heq. apply Eb. symmetry.
    apply blk_inj; assumption.
Qed.

Definition val_of (v : lval) : val :=
  match v with
  | VInt z => Vint (Int.repr z)
  | VPtr b o => Vptr (blk b) (Ptrofs.repr o)
  end.

(** [\offset] and [\base_addr] of a pointer and its CompCert value. *)
Theorem bridge_offset_base_addr : forall E p b o,
  ceval E p = Some (VPtr b o) -> 0 <= o <= Ptrofs.max_unsigned ->
  exists ofs,
    val_of (VPtr b o) = Vptr (blk b) ofs /\
    ceval E (TOffset p) = Some (VInt (Ptrofs.unsigned ofs)) /\
    option_map val_of (ceval E (TBaseAddr p)) = Some (Vptr (blk b) Ptrofs.zero).
Proof.
  intros E p b o Ep Ho. exists (Ptrofs.repr o). split; [reflexivity|]. split.
  - simpl. rewrite Ep. rewrite Ptrofs.unsigned_repr by exact Ho. reflexivity.
  - simpl. rewrite Ep. reflexivity.
Qed.

(** A valid range lies below [\block_length]. *)
Theorem bridge_block_length_bound : forall env w b o k n,
  range_valid env w b o k = true -> block_length env b = Some n -> o + k <= n.
Proof.
  intros env w b o k n Hv Hn. unfold range_valid in Hv. unfold block_length in Hn.
  apply andb_true_iff in Hv. destruct Hv as [Hv _].
  apply andb_true_iff in Hv. destruct Hv as [Hk Hv]. apply Z.ltb_lt in Hk.
  unfold TrOffset.validity_bounds in Hv. unfold TrOffset.size_from_validity in Hn.
  destruct (env_validity env b) as [| |lo hi|lo kh mh|wk mn mx];
    cbv beta iota in Hv, Hn; try discriminate.
  - destruct (lo <=? hi); [|discriminate]. destruct (0 <=? hi + 1); [|discriminate].
    inversion Hn; subst. apply andb_true_iff in Hv. destruct Hv as [_ H2].
    apply Z.leb_le in H2. apply Z.div_le_lower_bound; lia.
  - destruct (lo <=? mh); [|discriminate]. destruct (0 <=? mh + 1); [|discriminate].
    inversion Hn; subst. apply andb_true_iff in Hv. destruct Hv as [_ H2].
    apply Z.leb_le in H2. apply Z.div_le_lower_bound; lia.
  - destruct (0 <=? mx); [|discriminate]. destruct (0 <=? mx + 1); [|discriminate].
    inversion Hn; subst. apply andb_true_iff in Hv. destruct Hv as [_ H2].
    apply Z.leb_le in H2. apply Z.div_le_lower_bound; lia.
Qed.

(** [\initialized(p)] in the view: the cell holds a defined integer. *)
Theorem bridge_initialized_load : forall env nb M Mold vars p b o,
  peval (cenv_of env nb M Mold vars) (PInitialized p) = Some true ->
  ceval (cenv_of env nb M Mold vars) p = Some (VPtr b o) ->
  exists i, Mem.load Mint32 M (blk b) o = Some (Vint i).
Proof.
  intros env nb M Mold vars p b o Hp Ep. simpl in Hp. rewrite Ep in Hp.
  change (ce_here (cenv_of env nb M Mold vars) b o) with (mem_view nb M b o) in Hp.
  destruct (mem_view nb M b o) as [v|] eqn:Ev; [|discriminate].
  destruct (bridge_view_load nb M b o v Ev) as [_ [_ [_ [i [Hi _]]]]].
  exists i. exact Hi.
Qed.

(** ========================================================================= *)
(** Section 3: arithmetic, casts and complement                               *)
(** ========================================================================= *)

Theorem bridge_cast_unsigned : forall z,
  IvalSpec.z_cast 32 false z = Int.unsigned (Int.repr z).
Proof. intro z. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_cast_signed : forall z,
  IvalSpec.z_cast 32 true z = Int.signed (Int.repr z).
Proof.
  intro z. rewrite Int.signed_repr_eq. unfold IvalSpec.z_cast.
  change Int.modulus with 4294967296. change Int.half_modulus with 2147483648.
  change (2 ^ 32) with 4294967296. change (2 ^ (32 - 1)) with 2147483648.
  rewrite <- (Z.add_mod_idemp_l z 2147483648 4294967296) by lia.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)) as Hr.
  set (r := z mod 4294967296) in *.
  destruct (zlt r 2147483648) as [Hlt|Hge].
  - rewrite Z.mod_small by lia. lia.
  - replace (r + 2147483648) with (r - 2147483648 + 1 * 4294967296) by ring.
    rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

Lemma int_add_repr : forall x y, Int.add (Int.repr x) (Int.repr y) = Int.repr (x + y).
Proof.
  intros x y. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
Qed.

Lemma int_sub_repr : forall x y, Int.sub (Int.repr x) (Int.repr y) = Int.repr (x - y).
Proof.
  intros x y. unfold Int.sub. apply Int.eqm_samerepr.
  apply Int.eqm_sub; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
Qed.

Lemma int_mul_repr : forall x y, Int.mul (Int.repr x) (Int.repr y) = Int.repr (x * y).
Proof.
  intros x y. unfold Int.mul. apply Int.eqm_samerepr.
  apply Int.eqm_mult; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
Qed.

Definition int_binop (op : binop) : option (int -> int -> int) :=
  match op with
  | BAdd => Some Int.add
  | BSub => Some Int.sub
  | BMul => Some Int.mul
  | BDiv | BMod => None
  end.

(** The C operation on [int] is the mathematical operation of the logic
    followed by the cast to [int]: the two agree exactly when the
    mathematical result fits. *)
Theorem bridge_binop_wraps : forall op f x y z,
  int_binop op = Some f -> c_binop op x y = Some z ->
  Int.signed (f (Int.repr x) (Int.repr y)) = IvalSpec.z_cast 32 true z.
Proof.
  intros op f x y z Hf Hz. rewrite bridge_cast_signed.
  destruct op; simpl in Hf, Hz; inversion Hf; inversion Hz; subst.
  - rewrite int_add_repr. reflexivity.
  - rewrite int_sub_repr. reflexivity.
  - rewrite int_mul_repr. reflexivity.
Qed.

Theorem bridge_binop_exact : forall op f x y z,
  int_binop op = Some f -> c_binop op x y = Some z ->
  Int.min_signed <= z <= Int.max_signed ->
  Int.signed (f (Int.repr x) (Int.repr y)) = z.
Proof.
  intros op f x y z Hf Hz Hr.
  rewrite (bridge_binop_wraps op f x y z Hf Hz). rewrite bridge_cast_signed.
  apply Int.signed_repr. exact Hr.
Qed.

Lemma int_not_repr : forall x, Int.not (Int.repr x) = Int.repr (Z.lnot x).
Proof.
  intro x. rewrite Int.not_neg. rewrite Int.neg_repr.
  change Int.mone with (Int.repr (-1)). rewrite int_add_repr.
  f_equal; unfold Z.lnot; lia.
Qed.

(** On a signed [int] the C complement is the complement of the logic. *)
Theorem bridge_bnot_signed : forall x,
  Int.min_signed <= x <= Int.max_signed ->
  Int.signed (Int.not (Int.repr x)) = Z.lnot x.
Proof.
  intros x Hx. rewrite int_not_repr. apply Int.signed_repr.
  unfold Z.lnot. unfold Int.min_signed, Int.max_signed in *.
  change Int.half_modulus with 2147483648 in *. lia.
Qed.

(** On an [unsigned int] the C complement is the cast of the complement of
    the logic, and the two differ for every value: the logic one is
    negative.  This is the gap of [bnot_unsigned_etype]. *)
Theorem bridge_bnot_unsigned_wraps : forall u,
  0 <= u <= Int.max_unsigned ->
  Int.unsigned (Int.not (Int.repr u)) = IvalSpec.z_cast 32 false (Z.lnot u)
  /\ Z.lnot u < 0 <= Int.unsigned (Int.not (Int.repr u)).
Proof.
  intros u Hu. split.
  - rewrite int_not_repr. rewrite bridge_cast_unsigned. reflexivity.
  - split; [unfold Z.lnot; lia|]. apply (Int.unsigned_range (Int.not (Int.repr u))).
Qed.

(** ========================================================================= *)
(** Section 4: annotations and contracts over ClightBigstep                   *)
(** ========================================================================= *)

(** An annotation after a terminating statement: the reduction keeps the
    final memory whenever the annotated predicate holds in it. *)
Theorem bridge_annot_after_stmt : forall fe ge e le M s t le' M' out env nb Mold vars A k p,
  exec_stmt fe ge e le M s t le' M' out ->
  wf_aenv A -> gamma_env A (cenv_of env nb M' Mold vars) ->
  status_sound (fst (annot_transfer k A p)) (peval (cenv_of env nb M' Mold vars) p) /\
  (peval (cenv_of env nb M' Mold vars) p = Some true ->
   exists A', snd (annot_transfer k A p) = Some A' /\ wf_aenv A' /\
              gamma_env A' (cenv_of env nb M' Mold vars)).
Proof.
  intros fe ge e le M s t le' M' out env nb Mold vars A k p _ W G. split.
  - apply annot_status_sound; assumption.
  - intro H. apply annot_transfer_sound; assumption.
Qed.

(** Bytes outside the cells named by an [assigns] clause. *)
Definition assigns_frame (E : cenv) (ts : list term) (b' : block) (ofs : Z) : Prop :=
  forall b o, assigned E ts b o -> ~ (b' = blk b /\ o <= ofs < o + 4).

(** A statement satisfies a contract: from a state that satisfies [pre]
    and the [requires], every terminating execution leaves the bytes
    outside the [assigns] cells unchanged and establishes the [ensures] of
    every behavior whose [assumes] held. *)
Definition stmt_satisfies
    (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    (ge : genv) (e : env) (pre : temp_env -> Prop) (s : statement) (c : contract)
    (env : model_env) (nb : block) (vars : list Z) : Prop :=
  forall le M Mold t le' M' out,
    pre le ->
    exec_stmt fe ge e le M s t le' M' out ->
    peval (cenv_of env nb M Mold vars) (ct_requires c) = Some true ->
    Mem.unchanged_on (assigns_frame (cenv_of env nb M Mold vars) (ct_assigns c)) M M' /\
    (forall bh, In bh (ct_behaviors c) ->
       peval (cenv_of env nb M Mold vars) (bh_assumes bh) = Some true ->
       peval (post_cenv (cenv_of env nb M Mold vars) (mem_view nb M')) (bh_ensures bh)
       = Some true).

Lemma aligned4_cells_disjoint : forall o o0 i,
  aligned4 o = true -> aligned4 o0 = true ->
  o <= i < o + 4 -> o0 <= i < o0 + 4 -> o = o0.
Proof.
  intros o o0 i Ha Ha0 Hi Hi0.
  apply aligned4_divide in Ha. apply aligned4_divide in Ha0.
  destruct Ha as [k Hk]. destruct Ha0 as [k0 Hk0]. lia.
Qed.

(** The state computed by [call_transfer] from the contract contains the
    memory after every terminating execution of a statement that
    satisfies the contract. *)
Theorem bridge_contract_transfer :
  forall fe ge e pre s c env nb vars A le M Mold t le' M' out,
    stmt_satisfies fe ge e pre s c env nb vars ->
    (forall b o, assigned (cenv_of env nb M Mold vars) (ct_assigns c) b o ->
       0 < b /\ aligned4 o = true) ->
    Ple nb (Mem.nextblock M) ->
    wf_aenv A -> gamma_env A (cenv_of env nb M Mold vars) ->
    pre le ->
    peval (cenv_of env nb M Mold vars) (ct_requires c) = Some true ->
    exec_stmt fe ge e le M s t le' M' out ->
    exists A', call_transfer A c = Some A' /\ wf_aenv A' /\
               gamma_env A' (post_cenv (cenv_of env nb M Mold vars) (mem_view nb M')).
Proof.
  intros fe ge e pre s c env nb vars A le M Mold t le' M' out
         Hsat Hal Hnb W G Hpre Hreq Hex.
  destruct (Hsat le M Mold t le' M' out Hpre Hex Hreq) as [Hun Hens].
  apply call_transfer_sound; try assumption. split; [|exact Hens].
  intros b o Hna.
  change (ce_here (cenv_of env nb M Mold vars) b o) with (mem_view nb M b o).
  unfold mem_view.
  destruct ((0 <? b) && aligned4 o && Pos.ltb (blk b) nb) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg. destruct Eg as [Eg Hlt].
  apply andb_true_iff in Eg. destruct Eg as [Hb Ha].
  apply Z.ltb_lt in Hb. apply Pos.ltb_lt in Hlt.
  rewrite (Mem.load_unchanged_on_1 _ _ _ Mint32 (blk b) o Hun); [reflexivity| |].
  - unfold Mem.valid_block. unfold Plt, Ple in *. lia.
  - intros i Hi b0 o0 Has [Hbe Hr]. simpl in Hi.
    destruct (Hal b0 o0 Has) as [Hb0 Ha0].
    apply blk_inj in Hbe; try assumption. subst b0.
    assert (o = o0) by (eapply aligned4_cells_disjoint; eassumption). subst o0.
    apply Hna. exact Has.
Qed.

(** *** A Clight statement that satisfies a contract: [*p = 7]. *)

Definition ex_tint : type := Tint I32 Signed noattr.
Definition ex_p : ident := 1%positive.

Definition ex_store7 : statement :=
  Sassign (Ederef (Etempvar ex_p (Tpointer ex_tint noattr)) ex_tint)
          (Econst_int (Int.repr 7) ex_tint).

(** [assigns *p; ensures *p == 7], with [p] the address [(b, o)]. *)
Definition ex_contract (b o : Z) : contract :=
  mk_contract PTrue [TAddr b o]
    [mk_behavior PTrue (PRel REq (TLoad int_ty (TAddr b o)) (TConst 7))].

Theorem bridge_example_store_satisfies : forall fe ge e env nb vars b o,
  0 < b -> aligned4 o = true -> 0 <= o <= Ptrofs.max_unsigned -> Plt (blk b) nb ->
  stmt_satisfies fe ge e
    (fun le => le ! ex_p = Some (Vptr (blk b) (Ptrofs.repr o)))
    ex_store7 (ex_contract b o) env nb vars.
Proof.
  intros fe ge e env nb vars b o Hb Ha Ho Hlt le M Mold t le' M' out Hp Hex _.
  inversion Hex as [ | e0 le0 m0 a1 a2 loc0 ofs0 bf0 v20 v0 m'0
                       Hlv0 Hrhs0 Hcast0 Hass0 | | | | | | | | | | | | | | ]; subst.
  (* the address *)
  assert (Hloc : loc0 = blk b /\ ofs0 = Ptrofs.repr o /\ bf0 = Full).
  { inversion Hlv0; subst.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inversion H; subst end;
      [ split; [congruence | split; [congruence | reflexivity]]
      | match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ =>
          inversion H end ]. }
  destruct Hloc as [-> [-> ->]].
  (* the value *)
  assert (Hv2 : v20 = Vint (Int.repr 7)).
  { inversion Hrhs0; subst; [reflexivity|].
    match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ =>
      inversion H end. }
  subst v20.
  assert (Hv : v0 = Vint (Int.repr 7)).
  { unfold ex_tint in Hcast0. simpl in Hcast0. unfold Cop.sem_cast in Hcast0.
    simpl in Hcast0. destruct Archi.ptr64; inversion Hcast0; reflexivity. }
  subst v0.
  (* the store *)
  assert (Hst : Mem.store Mint32 M (blk b) o (Vint (Int.repr 7)) = Some M').
  { inversion Hass0 as [v_s chunk_s m'_s Hmode_s Hstv | | ]; subst;
      try (match goal with H : access_mode _ = By_copy |- _ =>
                 simpl in H; discriminate H end).
    simpl in Hmode_s. inversion Hmode_s; subst chunk_s.
    unfold Mem.storev in Hstv. rewrite Ptrofs.unsigned_repr in Hstv by exact Ho.
    destruct (zle (o + size_chunk Mint32) Ptrofs.modulus); [exact Hstv | discriminate]. }
  split.
  - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Hst).
    intros i Hi Hframe. simpl in Hi.
    apply (Hframe b o).
    + exists (TAddr b o). split; [left; reflexivity | reflexivity].
    + split; [reflexivity | lia].
  - intros bh [<-|[]] _. simpl.
    change (mem_view nb M' b o) with
      (if (0 <? b) && aligned4 o && Pos.ltb (blk b) nb then
         match Mem.load Mint32 M' (blk b) o with
         | Some (Vint i) => Some (VInt (Int.signed i))
         | _ => None
         end
       else None).
    assert (Hg : (0 <? b) && aligned4 o && Pos.ltb (blk b) nb = true).
    { apply andb_true_iff. split; [apply andb_true_iff; split|].
      - apply Z.ltb_lt. exact Hb.
      - exact Ha.
      - apply Pos.ltb_lt. exact Hlt. }
    rewrite Hg. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). simpl.
    rewrite Int.signed_repr by (cbv; split; discriminate). reflexivity.
Qed.

(** The contract transfer applied to [*p = 7]: the abstract state after
    the statement contains the final CompCert memory. *)
Theorem bridge_example_store_transfer :
  forall fe ge e env nb vars b o A le M Mold t le' M' out,
    0 < b -> aligned4 o = true -> 0 <= o <= Ptrofs.max_unsigned -> Plt (blk b) nb ->
    Ple nb (Mem.nextblock M) ->
    wf_aenv A -> gamma_env A (cenv_of env nb M Mold vars) ->
    le ! ex_p = Some (Vptr (blk b) (Ptrofs.repr o)) ->
    exec_stmt fe ge e le M ex_store7 t le' M' out ->
    exists A', call_transfer A (ex_contract b o) = Some A' /\ wf_aenv A' /\
               gamma_env A' (post_cenv (cenv_of env nb M Mold vars) (mem_view nb M')).
Proof.
  intros fe ge e env nb vars b o A le M Mold t le' M' out Hb Ha Ho Hlt Hnb W G Hp Hex.
  apply (bridge_contract_transfer fe ge e
           (fun le => le ! ex_p = Some (Vptr (blk b) (Ptrofs.repr o)))
           ex_store7 (ex_contract b o) env nb vars A le M Mold t le' M' out);
    try assumption.
  - apply bridge_example_store_satisfies; assumption.
  - intros b0 o0 [t0 [[<-|[]] Hc]]. simpl in Hc. inversion Hc; subst.
    split; assumption.
  - reflexivity.
Qed.
