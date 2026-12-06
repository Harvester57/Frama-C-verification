(** * RichModel: the multi-block rich memory model.

    Block-level operations of [RichEngine_core] over the typed offsetmaps
    of [RichOffsetmap]: loads through abstract pointers ([rm_load]),
    strong and weak stores ([rm_store]), range invalidation ([rm_kill],
    [rm_havoc]), allocation of a frame block ([rm_alloc]), release of a
    callee frame with escaping-address marking ([rm_free]), and the model
    lattice ([rm_join], [rm_widen], [rm_incl]).

    Every operation is proved sound against the unmodified CompCert 3.18
    memory model ([Mem.load], [Mem.store], [Mem.storebytes], [Mem.alloc],
    [Mem.free_list]). *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge
  CvalOffsetmapBridge.
From EngineVerified Require Import EngineTypes.
From EngineVerified Require EvalExprs.
From RichEngineVerified Require Import RichMemTypes RichOffsetmap.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation cvou := CvalOffsetmapBridge.cval_or_uninit.
Local Abbreviation mk_cvou := CvalOffsetmapBridge.mk_cvou.
Local Abbreviation cvou_flags := CvalOffsetmapBridge.cvou_flags.
Local Abbreviation cvou_val := CvalOffsetmapBridge.cvou_val.

(** ========================================================================= *)
(** Section 1: Pointers as (base, offset range)                               *)
(** ========================================================================= *)

Definition iv_range (iv : CvalTypes.ival) : option (Z * Z) :=
  match IvalSpec.min (CvalSpec.ival_to_itv_over iv),
        IvalSpec.max (CvalSpec.ival_to_itv_over iv) with
  | Some a, Some b => Some (a, b)
  | _, _ => None
  end.

Lemma iv_range_sound : forall iv lo hi z,
  CvalTypes.wf_ival engine_sc iv -> iv_range iv = Some (lo, hi) ->
  CvalTypes.gamma_ival iv (CvalTypes.CSInt z) -> lo <= z <= hi.
Proof.
  intros iv lo hi z W H G. unfold iv_range in H.
  destruct (CvalSpec.ival_to_itv_over_sound engine_sc iv z W G) as (A & B & _).
  destruct (IvalSpec.min (CvalSpec.ival_to_itv_over iv)) as [a|]; [|discriminate H].
  destruct (IvalSpec.max (CvalSpec.ival_to_itv_over iv)) as [b|]; [|discriminate H].
  injection H as <- <-. cbn in A, B. lia.
Qed.

Lemma ptr_lookup : forall m b z,
  wfc (CvalTypes.CVMap m) -> gcv (CvalTypes.CVMap m) (CvalTypes.CCPtr b z) ->
  exists iv, CvalTypes.map_lookup b m = Some iv /\
             CvalTypes.wf_ival engine_sc iv /\
             CvalTypes.gamma_ival iv (CvalTypes.CSInt z).
Proof.
  intros m b z [_ F] G. cbn [CvalTypes.gamma_cval] in G. destruct G as [_ G].
  destruct (CvalTypes.map_lookup b m) as [iv|] eqn:L; [|contradiction].
  exists iv. split; [reflexivity|]. split; [|exact G].
  rewrite Forall_forall in F.
  destruct (F _ (EvalExprs.map_lookup_in _ _ _ L)) as (_ & W & _). exact W.
Qed.

Definition one_base (m : list (Z * CvalTypes.ival)) : bool :=
  match m with
  | [_] => true
  | _ => false
  end.

Lemma one_base_same : forall m b1 b2 i1 i2,
  one_base m = true ->
  CvalTypes.map_lookup b1 m = Some i1 -> CvalTypes.map_lookup b2 m = Some i2 ->
  b1 = b2.
Proof.
  intros m b1 b2 i1 i2 H L1 L2. destruct m as [| [k v] [| e r]]; try discriminate H.
  cbn [CvalTypes.map_lookup] in L1, L2.
  destruct (Z.eqb_spec k b1) as [E1 | E1];
    [|destruct (b1 <? k); discriminate L1].
  destruct (Z.eqb_spec k b2) as [E2 | E2];
    [|destruct (b2 <? k); discriminate L2].
  congruence.
Qed.

(** ========================================================================= *)
(** Section 2: Frames of memory changes                                       *)
(** ========================================================================= *)

Definition mem_frame (M M' : mem) : Prop :=
  Mem.nextblock M' = Mem.nextblock M /\
  forall b o k p, Mem.perm M b o k p -> Mem.perm M' b o k p.

Lemma mem_frame_store : forall chunk M b o v M',
  Mem.store chunk M b o v = Some M' -> mem_frame M M'.
Proof.
  intros chunk M b o v M' H. split.
  - eapply Mem.nextblock_store; eauto.
  - intros b' o' k p Hp. eapply Mem.perm_store_1; eauto.
Qed.

Lemma mem_frame_storebytes : forall M b o bytes M',
  Mem.storebytes M b o bytes = Some M' -> mem_frame M M'.
Proof.
  intros M b o bytes M' H. split.
  - eapply Mem.nextblock_storebytes; eauto.
  - intros b' o' k p Hp. eapply Mem.perm_storebytes_1; eauto.
Qed.

Lemma gamma_rom_ext : forall dead M M' blk m,
  (forall chunk o v, Mem.load chunk M' blk o = Some v -> Mem.load chunk M blk o = Some v) ->
  gamma_rom dead M blk m -> gamma_rom dead M' blk m.
Proof.
  intros dead M M' blk m H G. unfold gamma_rom in *.
  rewrite Forall_forall in *. intros s Hs.
  eapply gamma_slice_ext; [|exact (G s Hs)]. intros k v _ Hl. apply H. exact Hl.
Qed.

Lemma gamma_rom_dead_mono : forall dead dead' M blk m,
  (forall b, In b dead' -> In b dead) ->
  gamma_rom dead M blk m -> gamma_rom dead' M blk m.
Proof.
  intros dead dead' M blk m H G. unfold gamma_rom in *.
  rewrite Forall_forall in *. intros s Hs.
  eapply gamma_slice_dead_mono; [exact H | exact (G s Hs)].
Qed.

Definition bl_map (f : Z -> rich_block -> rich_block) (bl : list (Z * rich_block))
    : list (Z * rich_block) :=
  map (fun kb => (fst kb, f (fst kb) (snd kb))) bl.

Lemma gamma_rm_bl_map : forall f nb bl dead M M',
  mem_frame M M' ->
  (forall b rb, In (b, rb) bl -> 0 < b ->
     gamma_rom dead M (Z.to_pos b) (rb_map rb) ->
     rb_size (f b rb) = rb_size rb /\
     gamma_rom dead M' (Z.to_pos b) (rb_map (f b rb))) ->
  gamma_rm (RMMap nb bl dead) M -> gamma_rm (RMMap nb (bl_map f bl) dead) M'.
Proof.
  intros f nb bl dead M M' [Fn Fp] H [Hn Hb]. split; [congruence|].
  intros b rb' Hin. unfold bl_map in Hin. apply in_map_iff in Hin.
  destruct Hin as ([b0 rb] & E & Hin). cbn [fst snd] in E. injection E as <- <-.
  destruct (Hb _ _ Hin) as (Pb & Pl & Pr & Pg).
  destruct (H _ _ Hin Pb Pg) as [Es Gs].
  split; [exact Pb|]. split; [exact Pl|]. split; [|exact Gs].
  rewrite Es. intros o Ho. apply Fp. apply Pr. exact Ho.
Qed.

Lemma wf_rm_bl_map : forall f nb bl dead,
  (forall b rb, wf_rom (rb_map rb) -> wf_rom (rb_map (f b rb))) ->
  wf_rm (RMMap nb bl dead) -> wf_rm (RMMap nb (bl_map f bl) dead).
Proof.
  intros f nb bl dead H W. cbn [wf_rm] in *. unfold bl_map.
  rewrite Forall_forall in *. intros kb Hin. apply in_map_iff in Hin.
  destruct Hin as ([b rb] & <- & Hin). cbn [fst snd]. apply H.
  exact (W _ Hin).
Qed.

Lemma wf_rm_in : forall nb bl dead b rb,
  wf_rm (RMMap nb bl dead) -> In (b, rb) bl -> wf_rom (rb_map rb).
Proof.
  intros nb bl dead b rb W H. cbn [wf_rm] in W. rewrite Forall_forall in W.
  exact (W _ H).
Qed.

Definition rb_clear (rb : rich_block) : rich_block := mk_rb (rb_size rb) [].

Definition rm_dead (st : rich_model) : list Z :=
  match st with
  | RMMap _ _ d => d
  | _ => []
  end.

(** Every described block forgets its contents. *)
Definition rm_havoc (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead => RMMap nb (bl_map (fun _ rb => rb_clear rb) bl) dead
  | _ => st
  end.

Theorem rm_havoc_wf : forall st, wf_rm st -> wf_rm (rm_havoc st).
Proof.
  intros [| | nb bl dead] W; try exact W. cbn [rm_havoc].
  apply wf_rm_bl_map; [|exact W]. intros b rb _. constructor.
Qed.

Theorem rm_havoc_sound : forall st M M',
  mem_frame M M' -> gamma_rm st M -> gamma_rm (rm_havoc st) M'.
Proof.
  intros [| | nb bl dead] M M' F G; try exact G. cbn [rm_havoc].
  eapply gamma_rm_bl_map; [exact F | | exact G].
  intros b rb _ _ _. split; [reflexivity | constructor].
Qed.

(** ========================================================================= *)
(** Section 3: Loads                                                          *)
(** ========================================================================= *)

Definition rm_read (chunk : memory_chunk) (sg : bool) (st : rich_model)
    (b lo hi : Z) : cvou :=
  match st with
  | RMMap _ bl _ =>
      match bl_find b bl with
      | Some rb =>
          match rom_find chunk sg lo hi (rb_map rb) with
          | Some x => x
          | None => cvou_top
          end
      | None => cvou_top
      end
  | _ => cvou_top
  end.

Lemma rm_read_wf : forall chunk sg st b lo hi,
  wf_rm st -> wf_cvou (rm_read chunk sg st b lo hi).
Proof.
  intros chunk sg st b lo hi W. destruct st as [| | nb bl dead]; try apply cvou_top_wf.
  cbn [rm_read]. destruct (bl_find b bl) as [rb|] eqn:E; [|apply cvou_top_wf].
  destruct (rom_find chunk sg lo hi (rb_map rb)) as [x|] eqn:F; [|apply cvou_top_wf].
  eapply rom_find_wf; [|exact F]. eapply wf_rm_find; eauto.
Qed.

Lemma rm_read_sound : forall chunk sg st M blk lo hi o v,
  wf_rm st -> gamma_rm st M ->
  Mem.load chunk M blk o = Some v -> lo <= o <= hi ->
  gamma_cvou (rm_dead st) sg (rm_read chunk sg st (Z.pos blk) lo hi) v.
Proof.
  intros chunk sg st M blk lo hi o v W G L Ho.
  destruct st as [| | nb bl dead]; try apply gamma_cvou_top.
  cbn [rm_read rm_dead]. destruct (bl_find (Z.pos blk) bl) as [rb|] eqn:E;
    [|apply gamma_cvou_top].
  destruct (rom_find chunk sg lo hi (rb_map rb)) as [x|] eqn:F; [|apply gamma_cvou_top].
  destruct G as [_ Hb]. destruct (Hb _ _ (bl_find_in _ _ _ E)) as (_ & _ & _ & Gr).
  eapply rom_find_sound; [eapply wf_rm_find; eauto | exact Gr | exact F | exact Ho | exact L].
Qed.

Definition rm_read1 (chunk : memory_chunk) (sg : bool) (st : rich_model)
    (kv : Z * CvalTypes.ival) : cvou :=
  if fst kv =? 0 then cvou_bot
  else
    match iv_range (snd kv) with
    | Some (lo, hi) => rm_read chunk sg st (fst kv) lo hi
    | None => cvou_top
    end.

Lemma rm_read1_wf : forall chunk sg st kv, wf_rm st -> wf_cvou (rm_read1 chunk sg st kv).
Proof.
  intros chunk sg st kv W. unfold rm_read1.
  destruct (fst kv =? 0); [apply cvou_bot_wf|].
  destruct (iv_range (snd kv)) as [[lo hi]|]; [apply rm_read_wf; exact W | apply cvou_top_wf].
Qed.

(** Value read through the abstract pointer [p]. *)
Definition rm_load (chunk : memory_chunk) (sg : bool) (p : acv) (st : rich_model) : cvou :=
  match p with
  | CvalTypes.CVTop _ _ => cvou_top
  | CvalTypes.CVMap m =>
      fold_right (fun kv acc => cvou_join (rm_read1 chunk sg st kv) acc) cvou_bot m
  end.

Theorem rm_load_wf : forall chunk sg p st, wf_rm st -> wf_cvou (rm_load chunk sg p st).
Proof.
  intros chunk sg p st W. destruct p as [bs o | m]; [apply cvou_top_wf|].
  cbn [rm_load]. induction m as [| kv m IH]; cbn [fold_right].
  - apply cvou_bot_wf.
  - apply cvou_join_wf; [apply rm_read1_wf; exact W | exact IH].
Qed.

Theorem rm_load_sound : forall chunk sg p st M blk o v,
  wfc p -> wf_rm st -> gamma_rm st M ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  Mem.load chunk M blk o = Some v ->
  gamma_cvou (rm_dead st) sg (rm_load chunk sg p st) v.
Proof.
  intros chunk sg p st M blk o v Wp W G Gp L.
  destruct p as [bs ob | m]; [apply gamma_cvou_top|].
  destruct (ptr_lookup m _ _ Wp Gp) as (iv & Lk & Wi & Gi).
  apply EvalExprs.map_lookup_in in Lk. cbn [rm_load].
  assert (A : forall l, wf_cvou
            (fold_right (fun kv acc => cvou_join (rm_read1 chunk sg st kv) acc) cvou_bot l)).
  { induction l as [| kv l IH]; cbn [fold_right];
      [apply cvou_bot_wf | apply cvou_join_wf; [apply rm_read1_wf; exact W | exact IH]]. }
  clear Wp Gp. induction m as [| kv m IH]; [contradiction Lk|].
  cbn [fold_right]. destruct Lk as [-> | Lk].
  - apply gamma_cvou_join_l; [apply rm_read1_wf; exact W | apply A |].
    unfold rm_read1. cbn [fst snd].
    destruct (iv_range iv) as [[lo hi]|] eqn:R; [|apply gamma_cvou_top].
    eapply rm_read_sound; eauto. eapply iv_range_sound; eauto.
  - apply gamma_cvou_join_r; [apply rm_read1_wf; exact W | apply A | exact (IH Lk)].
Qed.

(** ========================================================================= *)
(** Section 4: Stores                                                         *)
(** ========================================================================= *)

Lemma gamma_cvou_mark0 : forall dead sg x v,
  gamma_cvou [] sg x v -> gamma_cvou dead sg (cvou_mark dead x) v.
Proof.
  intros dead sg x v G. eapply gamma_cvou_dead_mono; [|apply gamma_cvou_mark; exact G].
  intros b Hb. apply in_or_app. left. exact Hb.
Qed.

Lemma rom_update_weak_nostore : forall dead M M' blk chunk sg lo hi x m,
  wf_cvou x -> wf_rom m ->
  (forall c o, Mem.load c M' blk o = Mem.load c M blk o) ->
  gamma_rom dead M blk m ->
  gamma_rom dead M' blk (rom_update_weak chunk sg lo hi x m).
Proof.
  intros dead M M' blk chunk sg lo hi x m Wx Wm H G. unfold rom_update_weak, gamma_rom.
  apply Forall_flat_map_intro. intros s Hs.
  unfold gamma_rom in G. rewrite Forall_forall in G. pose proof (G s Hs) as Gs.
  unfold wf_rom in Wm. rewrite Forall_forall in Wm. destruct (Wm s Hs) as [Ws1 Ws2].
  unfold rs_weak.
  destruct (chunk_eqb (rs_chunk s) chunk && (rs_ofs s mod size_chunk chunk =? 0)
            && chunk_ok chunk) eqn:C.
  - constructor; [|constructor]. intros k v Hk Hl. cbn [with_val rs_count rs_chunk rs_ofs rs_sg rs_val] in *.
    rewrite H in Hl. apply gamma_cvou_join_l; [exact Ws2 | apply cvou_reread_wf; exact Wx |].
    exact (Gs k v Hk Hl).
  - eapply rs_kill_sound; [|exact Gs]. intros c o _. apply H.
Qed.

Definition store_block (chunk : memory_chunk) (sg : bool)
    (m : list (Z * CvalTypes.ival)) (x : cvou) (b : Z) (rb : rich_block) : rich_block :=
  match CvalTypes.map_lookup b m with
  | None => rb
  | Some iv =>
      match iv_range iv with
      | Some (lo, hi) =>
          if chunk_ok chunk then
            if one_base m && (lo =? hi)
            then mk_rb (rb_size rb) (rom_update_strong chunk sg lo x (rb_map rb))
            else mk_rb (rb_size rb) (rom_update_weak chunk sg lo hi x (rb_map rb))
          else rb_clear rb
      | None => rb_clear rb
      end
  end.

Definition rm_store (chunk : memory_chunk) (sg : bool) (p : acv) (x : cvou)
    (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead =>
      match p with
      | CvalTypes.CVTop _ _ => rm_havoc st
      | CvalTypes.CVMap m =>
          RMMap nb (bl_map (store_block chunk sg m (cvou_mark dead x)) bl) dead
      end
  | _ => st
  end.

Theorem rm_store_wf : forall chunk sg p x st,
  wf_cvou x -> wf_rm st -> wf_rm (rm_store chunk sg p x st).
Proof.
  intros chunk sg p x st Wx W. destruct st as [| | nb bl dead]; try exact W.
  cbn [rm_store]. destruct p as [bs o | m]; [apply rm_havoc_wf; exact W|].
  apply wf_rm_bl_map; [|exact W]. intros b rb Wr. unfold store_block.
  destruct (CvalTypes.map_lookup b m) as [iv|]; [|exact Wr].
  destruct (iv_range iv) as [[lo hi]|]; [|constructor].
  destruct (chunk_ok chunk) eqn:C; [|constructor].
  destruct (one_base m && (lo =? hi)); cbn [rb_map].
  - apply rom_update_strong_wf; [exact C | apply cvou_mark_wf; exact Wx | exact Wr].
  - apply rom_update_weak_wf; [apply cvou_mark_wf; exact Wx | exact Wr].
Qed.

Theorem rm_store_sound : forall chunk sg p x st M blk o v M',
  wfc p -> wf_cvou x -> wf_rm st -> gamma_rm st M ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  Mem.store chunk M blk o v = Some M' ->
  gamma_cvou [] sg x (Val.load_result chunk v) ->
  gamma_rm (rm_store chunk sg p x st) M'.
Proof.
  intros chunk sg p x st M blk o v M' Wp Wx W G Gp St Gx.
  pose proof (mem_frame_store _ _ _ _ _ _ St) as Fr.
  destruct st as [| | nb bl dead]; try exact G.
  cbn [rm_store]. destruct p as [bs ob | m]; [eapply rm_havoc_sound; eauto|].
  destruct (ptr_lookup m _ _ Wp Gp) as (iv0 & Lk0 & Wi0 & Gi0).
  eapply gamma_rm_bl_map; [exact Fr | | exact G].
  intros b rb Hin Pb Gr. pose proof (wf_rm_in _ _ _ _ _ W Hin) as Wr.
  pose proof (cvou_mark_wf dead x Wx) as Wx'.
  pose proof (gamma_cvou_mark0 dead sg x _ Gx) as Gx'.
  assert (Other : b <> Z.pos blk ->
            forall c o', Mem.load c M' (Z.to_pos b) o' = Mem.load c M (Z.to_pos b) o').
  { intros Hne c o'. eapply Mem.load_store_other; [exact St|]. left.
    intro E. apply Hne. rewrite <- E. symmetry. apply Z2Pos.id. exact Pb. }
  unfold store_block.
  destruct (CvalTypes.map_lookup b m) as [iv|] eqn:Lk.
  - destruct (iv_range iv) as [[lo hi]|] eqn:R; [|split; [reflexivity | constructor]].
    destruct (chunk_ok chunk) eqn:C; [|split; [reflexivity | constructor]].
    destruct (Z.eq_dec b (Z.pos blk)) as [E | E].
    + subst b. rewrite Lk0 in Lk. injection Lk as <-.
      pose proof (iv_range_sound _ _ _ _ Wi0 R Gi0) as Ho.
      destruct (one_base m && (lo =? hi)) eqn:S; cbn [rb_size rb_map]; (split; [reflexivity|]).
      * apply andb_prop in S. destruct S as [_ S]. apply Z.eqb_eq in S.
        assert (E1 : lo = o) by lia. rewrite E1.
        eapply rom_update_strong_sound; [exact Gr | exact St | exact Gx'].
      * eapply rom_update_weak_sound; [exact Wx' | exact Wr | exact Gr | exact St | exact Ho | exact Gx'].
    + destruct (one_base m && (lo =? hi)) eqn:S; cbn [rb_size rb_map]; (split; [reflexivity|]).
      * apply andb_prop in S. destruct S as [S _].
        exfalso. apply E. eapply one_base_same; eauto.
      * apply rom_update_weak_nostore with (M := M); [exact Wx' | exact Wr | exact (Other E) | exact Gr].
  - split; [reflexivity|]. apply gamma_rom_ext with (M := M); [|exact Gr].
    intros c o' v' Hl. rewrite <- Other; [exact Hl|]. intro E. subst b. congruence.
Qed.

(** Invalidation of [len] bytes at the abstract pointer [p] (struct copy). *)
Definition kill_block (m : list (Z * CvalTypes.ival)) (len : Z) (b : Z)
    (rb : rich_block) : rich_block :=
  match CvalTypes.map_lookup b m with
  | None => rb
  | Some iv =>
      match iv_range iv with
      | Some (lo, hi) => mk_rb (rb_size rb) (rom_kill lo (hi + len) (rb_map rb))
      | None => rb_clear rb
      end
  end.

Definition rm_kill (p : acv) (len : Z) (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead =>
      match p with
      | CvalTypes.CVTop _ _ => rm_havoc st
      | CvalTypes.CVMap m => RMMap nb (bl_map (kill_block m len) bl) dead
      end
  | _ => st
  end.

Theorem rm_kill_wf : forall p len st, wf_rm st -> wf_rm (rm_kill p len st).
Proof.
  intros p len st W. destruct st as [| | nb bl dead]; try exact W.
  cbn [rm_kill]. destruct p as [bs o | m]; [apply rm_havoc_wf; exact W|].
  apply wf_rm_bl_map; [|exact W]. intros b rb Wr. unfold kill_block.
  destruct (CvalTypes.map_lookup b m) as [iv|]; [|exact Wr].
  destruct (iv_range iv) as [[lo hi]|]; [|constructor].
  cbn [rb_map]. apply rom_kill_wf. exact Wr.
Qed.

Theorem rm_kill_sound : forall p len st M M' blk o,
  wfc p -> gamma_rm st M ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  mem_frame M M' ->
  (forall chunk b' o', b' <> blk \/ o' + size_chunk chunk <= o \/ o + len <= o' ->
     Mem.load chunk M' b' o' = Mem.load chunk M b' o') ->
  gamma_rm (rm_kill p len st) M'.
Proof.
  intros p len st M M' blk o Wp G Gp Fr H.
  destruct st as [| | nb bl dead]; try exact G.
  cbn [rm_kill]. destruct p as [bs ob | m]; [eapply rm_havoc_sound; eauto|].
  destruct (ptr_lookup m _ _ Wp Gp) as (iv0 & Lk0 & Wi0 & Gi0).
  eapply gamma_rm_bl_map; [exact Fr | | exact G].
  intros b rb Hin Pb Gr. unfold kill_block.
  destruct (CvalTypes.map_lookup b m) as [iv|] eqn:Lk.
  - destruct (iv_range iv) as [[lo hi]|] eqn:R; [|split; [reflexivity | constructor]].
    cbn [rb_size rb_map]. split; [reflexivity|].
    eapply rom_kill_sound; [|exact Gr]. intros c o' Ho'.
    destruct (Z.eq_dec b (Z.pos blk)) as [E | E].
    + subst b. rewrite Lk0 in Lk. injection Lk as <-.
      pose proof (iv_range_sound _ _ _ _ Wi0 R Gi0) as Ho.
      apply H. right. lia.
    + apply H. left. intro E'. apply E. rewrite <- E'. symmetry. apply Z2Pos.id. exact Pb.
  - split; [reflexivity|]. apply gamma_rom_ext with (M := M); [|exact Gr].
    intros c o' v' Hl. rewrite <- H; [exact Hl|]. left. intro E.
    assert (b = Z.pos blk) by (rewrite <- E; symmetry; apply Z2Pos.id; exact Pb).
    subst b. congruence.
Qed.

(** Singleton-location extraction: [Some (base, offset)] when [p] denotes
    exactly one base and one exact offset. *)
Definition ptr_singleton (p : acv) : option (Z * Z) :=
  match p with
  | CvalTypes.CVMap [(b, iv)] =>
      match iv_range iv with
      | Some (lo, hi) => if lo =? hi then Some (b, lo) else None
      | None => None
      end
  | _ => None
  end.

Lemma ptr_singleton_sound : forall p b o blk ofs,
  wfc p -> gcv p (CvalTypes.CCPtr (Z.pos blk) ofs) ->
  ptr_singleton p = Some (b, o) -> b = Z.pos blk /\ o = ofs.
Proof.
  intros p b o blk ofs Wp Gp H. destruct p as [bs ob | [| [k iv] [| e r]]]; try discriminate H.
  cbn [ptr_singleton] in H.
  destruct (iv_range iv) as [[lo hi]|] eqn:R; [|discriminate H].
  destruct (Z.eqb_spec lo hi) as [E | E]; [|discriminate H].
  injection H as <- <-.
  destruct (ptr_lookup [(k, iv)] _ _ Wp Gp) as (iv0 & Lk & Wi & Gi).
  cbn [CvalTypes.map_lookup] in Lk.
  destruct (Z.eqb_spec k (Z.pos blk)) as [Eb | Eb];
    [|destruct (Z.pos blk <? k); discriminate Lk].
  injection Lk as <-.
  pose proof (iv_range_sound _ _ _ _ Wi R Gi) as Ho.
  split; [exact Eb | lia].
Qed.

(** Slice-preserving composite copy: when both [src_p] and [dst_p] are
    non-overlapping singletons in described blocks, copy aligned typed
    slices from [src_p] to [dst_p] via [rom_copy_slice]; otherwise fall
    back to [rm_kill dst_p sz st]. *)
Definition rm_copy_slice (src_p dst_p : acv) (sz : Z) (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead =>
      match ptr_singleton src_p, ptr_singleton dst_p with
      | Some (sb, so), Some (db, do_) =>
          if (0 <=? sz) &&
             (negb (sb =? db) || (so + sz <=? do_) || (do_ + sz <=? so)) then
            match bl_find sb bl, bl_find db bl with
            | Some srb, Some _ =>
                RMMap nb
                  (bl_map (fun b rb =>
                             if b =? db then
                               mk_rb (rb_size rb)
                                 (rom_copy_slice so do_ sz (rb_map srb) (rb_map rb))
                             else rb) bl) dead
            | _, _ => rm_kill dst_p sz st
            end
          else rm_kill dst_p sz st
      | _, _ => rm_kill dst_p sz st
      end
  | _ => st
  end.

Theorem rm_copy_slice_wf : forall src_p dst_p sz st,
  wf_rm st -> wf_rm (rm_copy_slice src_p dst_p sz st).
Proof.
  intros src_p dst_p sz st W.
  assert (Wk : wf_rm (rm_kill dst_p sz st)) by (apply rm_kill_wf; exact W).
  destruct st as [| | nb bl dead]; try exact W.
  cbn [rm_copy_slice].
  destruct (ptr_singleton src_p) as [[sb so]|]; [|exact Wk].
  destruct (ptr_singleton dst_p) as [[db do_]|]; [|exact Wk].
  destruct ((0 <=? sz) && _); [|exact Wk].
  destruct (bl_find sb bl) as [srb|] eqn:Fs; [|exact Wk].
  destruct (bl_find db bl) as [drb|] eqn:Fd; [|exact Wk].
  apply wf_rm_bl_map; [|exact W]. intros b rb Wr.
  destruct (b =? db); [|exact Wr]. cbn [rb_map].
  apply rom_copy_slice_wf; [eapply wf_rm_find; eauto | exact Wr].
Qed.

Theorem rm_copy_slice_sound : forall src_p dst_p sz st M M' src_blk src_ofs dst_blk dst_ofs bytes,
  wfc src_p -> wfc dst_p -> wf_rm st -> gamma_rm st M ->
  gcv src_p (CvalTypes.CCPtr (Z.pos src_blk) src_ofs) ->
  gcv dst_p (CvalTypes.CCPtr (Z.pos dst_blk) dst_ofs) ->
  0 <= sz ->
  Mem.loadbytes M src_blk src_ofs sz = Some bytes ->
  Mem.storebytes M dst_blk dst_ofs bytes = Some M' ->
  gamma_rm (rm_copy_slice src_p dst_p sz st) M'.
Proof.
  intros src_p dst_p sz st M M' src_blk src_ofs dst_blk dst_ofs bytes
    Ws Wd W G Gs Gd Hsz Lb Sb.
  pose proof (mem_frame_storebytes _ _ _ _ _ Sb) as Fr.
  assert (Hk : gamma_rm (rm_kill dst_p sz st) M').
  { eapply rm_kill_sound; [exact Wd | exact G | exact Gd | exact Fr|].
    intros chunk b' o' Hd. eapply Mem.load_storebytes_other; [exact Sb|].
    rewrite (Mem.loadbytes_length _ _ _ _ _ Lb).
    rewrite Z2Nat.id by exact Hsz.
    destruct Hd as [Hd | [Hd | Hd]]; auto. }
  destruct st as [| | nb bl dead]; try exact G.
  cbn [rm_copy_slice].
  destruct (ptr_singleton src_p) as [[sb so]|] eqn:Ps; [|exact Hk].
  destruct (ptr_singleton dst_p) as [[db do_]|] eqn:Pd; [|exact Hk].
  destruct ((0 <=? sz) && _); [|exact Hk].
  destruct (bl_find sb bl) as [srb|] eqn:Fs; [|exact Hk].
  destruct (bl_find db bl) as [drb|] eqn:Fd; [|exact Hk].
  destruct (ptr_singleton_sound _ _ _ _ _ Ws Gs Ps) as [Esb Eso].
  destruct (ptr_singleton_sound _ _ _ _ _ Wd Gd Pd) as [Edb Edo].
  subst sb so db do_.
  pose proof (wf_rm_find nb bl dead (Z.pos src_blk) srb W Fs) as Wsrb.
  destruct G as [Gn Gb].
  assert (Gsrb : gamma_rom dead M src_blk (rb_map srb)).
  { destruct (Gb _ _ (bl_find_in _ _ _ Fs)) as (_ & _ & _ & Gr). exact Gr. }
  eapply gamma_rm_bl_map; [exact Fr | | split; [exact Gn | exact Gb]].
  intros b rb Hin Pb Gr.
  destruct (Z.eqb_spec b (Z.pos dst_blk)) as [Eb | Eb].
  - subst b. cbn [rb_size rb_map Z.to_pos]. split; [reflexivity|].
    eapply rom_copy_slice_sound; [exact Wsrb | exact Gsrb | exact Gr | exact Lb | exact Sb].
  - split; [reflexivity|]. apply gamma_rom_ext with (M := M); [|exact Gr].
    intros c o' v' Hl. rewrite <- Hl. symmetry.
    eapply Mem.load_storebytes_other; [exact Sb|].
    left. intro E. apply Eb. rewrite <- E. symmetry. apply Z2Pos.id. exact Pb.
Qed.

(** The access of [sz] bytes through [p] is surely within a described
    (hence writable) block. *)
Definition access_ok1 (sz : Z) (bl : list (Z * rich_block)) (kv : Z * CvalTypes.ival)
    : bool :=
  match bl_find (fst kv) bl, iv_range (snd kv) with
  | Some rb, Some (lo, hi) => (0 <=? lo) && (hi + sz <=? rb_size rb)
  | _, _ => false
  end.

Definition rm_access_ok (sz : Z) (p : acv) (st : rich_model) : bool :=
  match st, p with
  | RMMap _ bl _, CvalTypes.CVMap m => forallb (access_ok1 sz bl) m
  | _, _ => false
  end.

Theorem rm_access_ok_sound : forall sz p st M blk o,
  wfc p -> gamma_rm st M ->
  gcv p (CvalTypes.CCPtr (Z.pos blk) o) ->
  rm_access_ok sz p st = true ->
  Mem.range_perm M blk o (o + sz) Cur Writable.
Proof.
  intros sz p st M blk o Wp G Gp H.
  destruct st as [| | nb bl dead]; try discriminate H.
  destruct p as [bs ob | m]; [discriminate H|]. cbn [rm_access_ok] in H.
  destruct (ptr_lookup m _ _ Wp Gp) as (iv & Lk & Wi & Gi).
  rewrite forallb_forall in H.
  pose proof (H _ (EvalExprs.map_lookup_in _ _ _ Lk)) as A. unfold access_ok1 in A.
  cbn [fst snd] in A.
  destruct (bl_find (Z.pos blk) bl) as [rb|] eqn:F; [|discriminate A].
  destruct (iv_range iv) as [[lo hi]|] eqn:R; [|discriminate A].
  apply andb_prop in A. destruct A as [A1 A2]. apply Z.leb_le in A1. apply Z.leb_le in A2.
  pose proof (iv_range_sound _ _ _ _ Wi R Gi) as Ho.
  destruct G as [_ Hb]. destruct (Hb _ _ (bl_find_in _ _ _ F)) as (_ & _ & Pr & _).
  intros q Hq. apply Pr. lia.
Qed.

(** ========================================================================= *)
(** Section 5: Allocation and release of frames                               *)
(** ========================================================================= *)

Definition rm_alloc (sz : Z) (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead => RMMap (Pos.succ nb) ((Z.pos nb, mk_rb sz []) :: bl) dead
  | _ => st
  end.

Theorem rm_alloc_wf : forall sz st, wf_rm st -> wf_rm (rm_alloc sz st).
Proof.
  intros sz [| | nb bl dead] W; try exact W. cbn [rm_alloc wf_rm] in *.
  constructor; [constructor | exact W].
Qed.

Theorem rm_alloc_sound : forall sz st M M' b,
  gamma_rm st M -> Mem.alloc M 0 sz = (M', b) -> gamma_rm (rm_alloc sz st) M'.
Proof.
  intros sz st M M' b G A. destruct st as [| | nb bl dead]; try exact G.
  destruct G as [Hn Hb]. cbn [rm_alloc].
  pose proof (Mem.alloc_result _ _ _ _ _ A) as Eb.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ A) as En.
  split; [congruence|]. intros k rb [E | Hin].
  - injection E as <- <-. cbn [Z.to_pos]. split; [lia|]. split; [apply Plt_succ|].
    split; [|constructor]. cbn [rb_size]. intros o Ho.
    apply Mem.perm_implies with Freeable; [|constructor].
    rewrite <- Hn, <- Eb. eapply Mem.perm_alloc_2; eauto.
  - destruct (Hb _ _ Hin) as (Pb & Pl & Pr & Pg).
    split; [exact Pb|]. split; [apply Plt_trans_succ; exact Pl|]. split.
    + intros o Ho. eapply Mem.perm_alloc_1; [exact A|]. apply Pr. exact Ho.
    + apply gamma_rom_ext with (M := M); [|exact Pg]. intros c o v Hl.
      rewrite <- Hl. symmetry. eapply Mem.load_alloc_unchanged; [exact A|].
      unfold Mem.valid_block. rewrite Hn. exact Pl.
Qed.

Lemma free_list_facts : forall l M M',
  Mem.free_list M l = Some M' ->
  Mem.nextblock M' = Mem.nextblock M /\
  (forall b o k p, ~ In b (map (fun x => fst (fst x)) l) ->
     Mem.perm M b o k p -> Mem.perm M' b o k p) /\
  (forall chunk b o v, Mem.load chunk M' b o = Some v -> Mem.load chunk M b o = Some v).
Proof.
  induction l as [| [[bf lo] hi] l IH]; intros M M' H; cbn [Mem.free_list] in H.
  - injection H as <-. auto.
  - destruct (Mem.free M bf lo hi) as [M1|] eqn:F; [|discriminate H].
    destruct (IH _ _ H) as (A & B & C). split; [|split].
    + rewrite A. eapply Mem.nextblock_free; eauto.
    + intros b o k p Hn Hp. apply B.
      * intro Hin. apply Hn. right. exact Hin.
      * eapply Mem.perm_free_1; [exact F | | exact Hp]. left. intro E. apply Hn.
        left. cbn [fst]. congruence.
    + intros chunk b o v Hl. eapply Mem.load_free_2; [exact F|]. apply C. exact Hl.
Qed.

Definition rm_free (bs : list Z) (st : rich_model) : rich_model :=
  match st with
  | RMMap nb bl dead =>
      RMMap nb
        (bl_map (fun _ rb => mk_rb (rb_size rb) (rom_mark_esc bs (rb_map rb)))
           (filter (fun kb => negb (existsb (Z.eqb (fst kb)) bs)) bl))
        (bs ++ dead)
  | _ => st
  end.

Theorem rm_free_wf : forall bs st, wf_rm st -> wf_rm (rm_free bs st).
Proof.
  intros bs [| | nb bl dead] W; try exact W. cbn [rm_free].
  apply (wf_rm_bl_map _ nb _ (bs ++ dead)).
  - intros b rb Wr. cbn [rb_map]. apply rom_mark_esc_wf. exact Wr.
  - cbn [wf_rm] in *. rewrite Forall_forall in *. intros kb Hin.
    apply filter_In in Hin. exact (W _ (proj1 Hin)).
Qed.

Theorem rm_free_sound : forall bs st M M',
  gamma_rm st M -> Mem.nextblock M' = Mem.nextblock M ->
  (forall b o k p, ~ In (Z.pos b) bs -> Mem.perm M b o k p -> Mem.perm M' b o k p) ->
  (forall chunk b o v, Mem.load chunk M' b o = Some v -> Mem.load chunk M b o = Some v) ->
  gamma_rm (rm_free bs st) M'.
Proof.
  intros bs st M M' G Hn Hp Hl. destruct st as [| | nb bl dead]; try exact G.
  destruct G as [Gn Gb]. cbn [rm_free]. split; [congruence|].
  intros b rb' Hin. unfold bl_map in Hin. apply in_map_iff in Hin.
  destruct Hin as ([b0 rb] & E & Hin). cbn [fst snd] in E. injection E as <- <-.
  apply filter_In in Hin. destruct Hin as [Hin Hf]. cbn [fst] in Hf.
  destruct (Gb _ _ Hin) as (Pb & Pl & Pr & Pg).
  split; [exact Pb|]. split; [exact Pl|]. split; cbn [rb_size rb_map].
  - intros o Ho. apply Hp; [|apply Pr; exact Ho].
    rewrite Z2Pos.id by exact Pb. intro Hi.
    apply negb_true_iff in Hf. rewrite <- not_true_iff_false in Hf. apply Hf.
    apply existsb_exists. exists b0. split; [exact Hi | apply Z.eqb_refl].
  - eapply rom_mark_esc_sound; [|exact Pg]. intros c o v. apply Hl.
Qed.

(** ========================================================================= *)
(** Section 6: The model lattice                                              *)
(** ========================================================================= *)

Fixpoint zl_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Z.eqb x y && zl_eqb a' b'
  | _, _ => false
  end.

Lemma zl_eqb_eq : forall a b, zl_eqb a b = true -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] H; try discriminate H; [reflexivity|].
  cbn [zl_eqb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply Z.eqb_eq in H1. rewrite (IH _ H2), H1. reflexivity.
Qed.

Definition dead_meet (d1 d2 : list Z) : list Z := if zl_eqb d1 d2 then d1 else [].

Lemma dead_meet_l : forall d1 d2 b, In b (dead_meet d1 d2) -> In b d1.
Proof. intros d1 d2 b H. unfold dead_meet in H. destruct (zl_eqb d1 d2); [exact H | contradiction]. Qed.

Lemma dead_meet_r : forall d1 d2 b, In b (dead_meet d1 d2) -> In b d2.
Proof.
  intros d1 d2 b H. unfold dead_meet in H. destruct (zl_eqb d1 d2) eqn:E; [|contradiction].
  rewrite <- (zl_eqb_eq _ _ E). exact H.
Qed.

Definition bl_merge1 (f : rich_offsetmap -> rich_offsetmap -> rich_offsetmap)
    (b2 : list (Z * rich_block)) (kb : Z * rich_block) : list (Z * rich_block) :=
  match bl_find (fst kb) b2 with
  | Some rb2 =>
      if rb_size (snd kb) =? rb_size rb2
      then [(fst kb, mk_rb (rb_size (snd kb)) (f (rb_map (snd kb)) (rb_map rb2)))]
      else []
  | None => []
  end.

Definition bl_merge (f : rich_offsetmap -> rich_offsetmap -> rich_offsetmap)
    (b1 b2 : list (Z * rich_block)) : list (Z * rich_block) :=
  flat_map (bl_merge1 f b2) b1.

Definition rm_merge (f : rich_offsetmap -> rich_offsetmap -> rich_offsetmap)
    (a b : rich_model) : rich_model :=
  match a, b with
  | RMBottom, _ => b
  | _, RMBottom => a
  | RMTop, _ => RMTop
  | _, RMTop => RMTop
  | RMMap n1 b1 d1, RMMap n2 b2 d2 =>
      if Pos.eqb n1 n2 then RMMap n1 (bl_merge f b1 b2) (dead_meet d1 d2) else RMTop
  end.

Lemma rm_merge_wf : forall f a b,
  (forall m1 m2, wf_rom m1 -> wf_rom m2 -> wf_rom (f m1 m2)) ->
  wf_rm a -> wf_rm b -> wf_rm (rm_merge f a b).
Proof.
  intros f a b Hf Wa Wb.
  destruct a as [| | n1 b1 d1], b as [| | n2 b2 d2]; cbn [rm_merge]; try exact I;
    try assumption.
  destruct (Pos.eqb n1 n2); [|exact I]. cbn [wf_rm]. unfold bl_merge.
  apply Forall_flat_map_intro. intros [k rb1] Hin. unfold bl_merge1. cbn [fst snd].
  destruct (bl_find k b2) as [rb2|] eqn:E; [|constructor].
  destruct (rb_size rb1 =? rb_size rb2); [|constructor].
  constructor; [|constructor]. cbn [snd rb_map]. apply Hf.
  - exact (wf_rm_in n1 b1 d1 k rb1 Wa Hin).
  - exact (wf_rm_find n2 b2 d2 k rb2 Wb E).
Qed.

Lemma rm_merge_sound_l : forall f a b M,
  (forall dead M0 blk m1 m2, wf_rom m1 -> wf_rom m2 ->
     gamma_rom dead M0 blk m1 -> gamma_rom dead M0 blk (f m1 m2)) ->
  wf_rm a -> wf_rm b -> gamma_rm a M -> gamma_rm (rm_merge f a b) M.
Proof.
  intros f a b M Hf Wa Wb G.
  destruct a as [| | n1 b1 d1], b as [| | n2 b2 d2]; cbn [rm_merge]; try exact I;
    try contradiction; try assumption.
  destruct (Pos.eqb n1 n2); [|exact I].
  destruct G as [Gn Gb]. split; [exact Gn|]. intros k rb Hin.
  unfold bl_merge in Hin. apply in_flat_map in Hin.
  destruct Hin as ([k1 rb1] & Hin1 & Hin). unfold bl_merge1 in Hin. cbn [fst snd] in Hin.
  destruct (bl_find k1 b2) as [rb2|] eqn:E; [|contradiction].
  destruct (rb_size rb1 =? rb_size rb2); [|contradiction].
  destruct Hin as [Hin | []]. injection Hin as <- <-.
  destruct (Gb _ _ Hin1) as (Pb & Pl & Pr & Pg).
  split; [exact Pb|]. split; [exact Pl|]. split; [exact Pr|]. cbn [rb_map].
  apply gamma_rom_dead_mono with (dead := d1); [apply dead_meet_l|].
  apply Hf; [exact (wf_rm_in n1 b1 d1 k1 rb1 Wa Hin1) | exact (wf_rm_find n2 b2 d2 k1 rb2 Wb E) | exact Pg].
Qed.

Lemma rm_merge_sound_r : forall f a b M,
  (forall dead M0 blk m1 m2, wf_rom m1 -> wf_rom m2 ->
     gamma_rom dead M0 blk m2 -> gamma_rom dead M0 blk (f m1 m2)) ->
  wf_rm a -> wf_rm b -> gamma_rm b M -> gamma_rm (rm_merge f a b) M.
Proof.
  intros f a b M Hf Wa Wb G.
  destruct a as [| | n1 b1 d1], b as [| | n2 b2 d2]; cbn [rm_merge]; try exact I;
    try contradiction; try assumption.
  destruct (Pos.eqb_spec n1 n2) as [En | En]; [|exact I]. subst n2.
  destruct G as [Gn Gb]. split; [exact Gn|]. intros k rb Hin.
  unfold bl_merge in Hin. apply in_flat_map in Hin.
  destruct Hin as ([k1 rb1] & Hin1 & Hin). unfold bl_merge1 in Hin. cbn [fst snd] in Hin.
  destruct (bl_find k1 b2) as [rb2|] eqn:E; [|contradiction].
  destruct (Z.eqb_spec (rb_size rb1) (rb_size rb2)) as [Es | Es]; [|contradiction].
  destruct Hin as [Hin | []]. injection Hin as <- <-.
  destruct (Gb _ _ (bl_find_in _ _ _ E)) as (Pb & Pl & Pr & Pg).
  split; [exact Pb|]. split; [exact Pl|]. cbn [rb_size rb_map]. rewrite Es.
  split; [exact Pr|].
  apply gamma_rom_dead_mono with (dead := d2); [apply dead_meet_r|].
  apply Hf; [exact (wf_rm_in n1 b1 d1 k1 rb1 Wa Hin1) | exact (wf_rm_find n1 b2 d2 k1 rb2 Wb E) | exact Pg].
Qed.

Definition rm_join (a b : rich_model) : rich_model := rm_merge rom_join a b.

Definition rm_widen (hints : list Z) (a b : rich_model) : rich_model :=
  rm_merge (rom_widen hints) a b.

Theorem rm_join_wf : forall a b, wf_rm a -> wf_rm b -> wf_rm (rm_join a b).
Proof. intros a b. apply rm_merge_wf. exact rom_join_wf. Qed.

Theorem rm_widen_wf : forall h a b, wf_rm a -> wf_rm b -> wf_rm (rm_widen h a b).
Proof. intros h a b. apply rm_merge_wf. exact (rom_widen_wf h). Qed.

Theorem rm_join_sound_l : forall a b M,
  wf_rm a -> wf_rm b -> gamma_rm a M -> gamma_rm (rm_join a b) M.
Proof.
  intros a b M. apply rm_merge_sound_l. intros dead M0 blk m1 m2.
  apply rom_join_sound_l.
Qed.

Theorem rm_join_sound_r : forall a b M,
  wf_rm a -> wf_rm b -> gamma_rm b M -> gamma_rm (rm_join a b) M.
Proof.
  intros a b M. apply rm_merge_sound_r. intros dead M0 blk m1 m2.
  apply rom_join_sound_r.
Qed.

Theorem rm_widen_sound_l : forall h a b M,
  wf_rm a -> wf_rm b -> gamma_rm a M -> gamma_rm (rm_widen h a b) M.
Proof.
  intros h a b M. apply rm_merge_sound_l. intros dead M0 blk m1 m2.
  apply rom_widen_sound_l.
Qed.

Theorem rm_widen_sound_r : forall h a b M,
  wf_rm a -> wf_rm b -> gamma_rm b M -> gamma_rm (rm_widen h a b) M.
Proof.
  intros h a b M. apply rm_merge_sound_r. intros dead M0 blk m1 m2.
  apply rom_widen_sound_r.
Qed.

Definition bl_narrow1 (b2 : list (Z * rich_block)) (kb : Z * rich_block)
    : Z * rich_block :=
  match bl_find (fst kb) b2 with
  | Some rb2 =>
      if rb_size (snd kb) =? rb_size rb2
      then (fst kb, mk_rb (rb_size (snd kb)) (rom_narrow (rb_map (snd kb)) (rb_map rb2)))
      else kb
  | None => kb
  end.

Definition bl_narrow (b1 b2 : list (Z * rich_block)) : list (Z * rich_block) :=
  map (bl_narrow1 b2) b1.

Definition rm_narrow (a b : rich_model) : rich_model :=
  match a, b with
  | RMBottom, _ => RMBottom
  | _, RMBottom => RMBottom
  | RMTop, _ => b
  | _, RMTop => a
  | RMMap n1 b1 d1, RMMap n2 b2 d2 =>
      if Pos.eqb n1 n2 then
        if zl_eqb d1 d2 then RMMap n1 (bl_narrow b1 b2) d1
        else a
      else RMBottom
  end.

Theorem rm_narrow_wf : forall a b, wf_rm a -> wf_rm b -> wf_rm (rm_narrow a b).
Proof.
  intros [| | n1 b1 d1] [| | n2 b2 d2] Wa Wb; cbn [rm_narrow]; try exact I; try assumption.
  destruct (Pos.eqb n1 n2); [|exact I].
  destruct (zl_eqb d1 d2); [|exact Wa].
  cbn [wf_rm]. unfold bl_narrow. rewrite Forall_forall.
  intros kb Hin. apply in_map_iff in Hin. destruct Hin as ([k rb1] & <- & Hin).
  unfold bl_narrow1. cbn [fst snd].
  destruct (bl_find k b2) as [rb2|] eqn:E; [|exact (wf_rm_in n1 b1 d1 k rb1 Wa Hin)].
  destruct (rb_size rb1 =? rb_size rb2); [|exact (wf_rm_in n1 b1 d1 k rb1 Wa Hin)].
  cbn [snd rb_map]. apply rom_narrow_wf.
  - exact (wf_rm_in n1 b1 d1 k rb1 Wa Hin).
  - exact (wf_rm_find n2 b2 d2 k rb2 Wb E).
Qed.

Theorem rm_narrow_sound : forall a b M,
  wf_rm a -> wf_rm b -> gamma_rm a M -> gamma_rm b M -> gamma_rm (rm_narrow a b) M.
Proof.
  intros [| | n1 b1 d1] [| | n2 b2 d2] M Wa Wb Ga Gb; cbn [rm_narrow];
    try contradiction; try assumption.
  destruct (Pos.eqb_spec n1 n2) as [<- | Hne].
  - destruct (zl_eqb d1 d2) eqn:Ed; [|exact Ga].
    apply zl_eqb_eq in Ed. subst d2.
    destruct Ga as [Gn1 Gb1], Gb as [_ Gb2]. split; [exact Gn1|].
    intros k rb Hin. unfold bl_narrow in Hin. apply in_map_iff in Hin.
    destruct Hin as ([k1 rb1] & E & Hin1). unfold bl_narrow1 in E. cbn [fst snd] in E.
    destruct (bl_find k1 b2) as [rb2|] eqn:F2.
    + destruct (Z.eqb_spec (rb_size rb1) (rb_size rb2)) as [Es | Es].
      * injection E as <- <-.
        destruct (Gb1 _ _ Hin1) as (Pb & Pl & Pr & Pg1).
        destruct (Gb2 _ _ (bl_find_in _ _ _ F2)) as (_ & _ & _ & Pg2).
        split; [exact Pb|]. split; [exact Pl|]. split; [exact Pr|]. cbn [rb_map].
        apply rom_narrow_sound;
          [exact (wf_rm_in n1 b1 d1 k1 rb1 Wa Hin1)
          | exact (wf_rm_find n1 b2 d1 k1 rb2 Wb F2)
          | exact Pg1 | exact Pg2].
      * injection E as <- <-. exact (Gb1 _ _ Hin1).
    + injection E as <- <-. exact (Gb1 _ _ Hin1).
  - destruct Ga as [Gn1 _], Gb as [Gn2 _]. congruence.
Qed.

Definition bl_incl1 (b1 : list (Z * rich_block)) (kb : Z * rich_block) : bool :=
  match bl_find (fst kb) b1 with
  | Some rb1 =>
      (rb_size rb1 =? rb_size (snd kb)) && rom_incl (rb_map rb1) (rb_map (snd kb))
  | None => false
  end.

Definition rm_incl (a b : rich_model) : bool :=
  match a, b with
  | RMBottom, _ => true
  | _, RMTop => true
  | RMMap n1 b1 d1, RMMap n2 b2 d2 =>
      Pos.eqb n1 n2 && forallb (fun z => existsb (Z.eqb z) d1) d2 &&
      forallb (bl_incl1 b1) b2
  | _, _ => false
  end.

Theorem rm_incl_sound : forall a b M,
  wf_rm a -> wf_rm b -> rm_incl a b = true -> gamma_rm a M -> gamma_rm b M.
Proof.
  intros a b M Wa Wb H G.
  destruct a as [| | n1 b1 d1], b as [| | n2 b2 d2]; cbn [rm_incl] in H;
    try discriminate H; try exact I; try contradiction.
  apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2].
  apply Pos.eqb_eq in H1. subst n2. destruct G as [Gn Gb]. split; [exact Gn|].
  intros k rb2 Hin. rewrite forallb_forall in H3. pose proof (H3 _ Hin) as A.
  unfold bl_incl1 in A. cbn [fst snd] in A.
  destruct (bl_find k b1) as [rb1|] eqn:E; [|discriminate A].
  apply andb_prop in A. destruct A as [A1 A2]. apply Z.eqb_eq in A1.
  destruct (Gb _ _ (bl_find_in _ _ _ E)) as (Pb & Pl & Pr & Pg).
  split; [exact Pb|]. split; [exact Pl|].
  split; [intros q Hq; apply Pr; rewrite A1; exact Hq|].
  apply gamma_rom_dead_mono with (dead := d1).
  - intros z Hz. rewrite forallb_forall in H2. pose proof (H2 _ Hz) as B.
    apply existsb_exists in B. destruct B as (y & Hy & Ey). apply Z.eqb_eq in Ey.
    subst y. exact Hy.
  - eapply rom_incl_sound; [exact (wf_rm_find n1 b1 d1 k rb1 Wa E) | exact (wf_rm_in n1 b2 d2 k rb2 Wb Hin) | exact A2 | exact Pg].
Qed.
