(** * InitScopingApi: exported [INIT_SCOPING_CORE] OCaml-facing API and observables.

    Provides the clean, non-dependent executable entry points and observable
    queries consumed by [diff/diff_probe.ml] (Part E) and [verify.sh] (Gate 5).
    All API theorems are [Closed under the global context]. *)

From Stdlib Require Import ZArith List Bool Lia.
From FvalVerified Require Import FvalFloat.
From FvalVerified Require FvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalOffsetmapBridge.
From InitScopingVerified Require Import InitScopingTypes GlobalInit LibEntryInit LocalsScoping.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Configuration, cell constructors, and byte helpers             *)
(** ========================================================================= *)

Definition api_default_cfg : init_cfg := default_init_cfg.
Definition api_empty_state : init_state := empty_init_state.
Definition api_encode_int_bytes (le : bool) (sz : Z) (v : Z) : list Z :=
  encode_int_bytes le sz v.
Definition api_cell_byte (n : Z) : abs_cell := cell_byte n.
Definition api_cell_zero : abs_cell := cell_zero.
Definition api_cell_uninit : abs_cell := cell_uninit.
Definition api_cell_top_byte : abs_cell := cell_top_byte.
Definition api_cell_ptr (b : base_id) (ofs : Z) : abs_cell := cell_ptr b ofs.
Definition api_cell_garbled (bs : base_set) : abs_cell := cell_garbled bs.
Definition api_bs_singleton (b : base_id) : base_set := bs_singleton b.
Definition api_bs_of_list (l : list base_id) : base_set := bs_of_list l.

(** ========================================================================= *)
(** Section 2: Global & compound initialization                               *)
(** ========================================================================= *)

Definition api_init_global (cfg : init_cfg) (gd : glob_decl) (st : init_state) : init_state :=
  init_global cfg gd st.

Definition api_init_program (cfg : init_cfg) (gds : list glob_decl) : init_state :=
  init_program cfg gds.

(** ========================================================================= *)
(** Section 3: [-lib-entry] state construction & special floats               *)
(** ========================================================================= *)

Definition api_lib_entry_global (cfg : init_cfg) (gd : glob_decl) (st : init_state) : init_state :=
  lib_entry_init_global cfg gd st.

Definition api_lib_entry_program (cfg : init_cfg) (gds : list glob_decl) (fds : list formal_decl)
  : init_state :=
  lib_entry_program cfg gds fds.

Definition api_lib_entry_float64 (sf : special_float_mode) : FvalSpec.fval 53 1024 :=
  lib_entry_fval64 sf.

Definition api_lib_entry_float32 (sf : special_float_mode) : FvalSpec.fval 24 128 :=
  lib_entry_fval32 sf.

Definition api_float64_allows_nan (fv : FvalSpec.fval 53 1024) : bool :=
  match fv with
  | FvalSpec.FNaN => true
  | FvalSpec.FItv _ _ has_nan => has_nan
  end.

Definition api_float64_allows_inf (fv : FvalSpec.fval 53 1024) : bool :=
  match fv with
  | FvalSpec.FNaN => false
  | FvalSpec.FItv lo hi _ => flt_is_inf 53 1024 lo || flt_is_inf 53 1024 hi
  end.

(** ========================================================================= *)
(** Section 4: Local scoping, writes, [memset], [copy], and recursion         *)
(** ========================================================================= *)

Definition api_enter_block (cfg : init_cfg) (sizes : list Z) (st : init_state)
  : list (base_id * Z) * init_state :=
  enter_block_scope cfg sizes st.

Definition api_leave_block (st : init_state) : init_state :=
  leave_block_scope st.

Definition api_unwind_blocks (n : nat) (st : init_state) : init_state :=
  unwind_blocks n st.

Definition api_enter_call (cfg : init_cfg) (fid : Z) (formal_sizes : list Z) (st : init_state)
  : list (base_id * Z) * init_state :=
  enter_call_frame cfg fid formal_sizes st.

Definition api_leave_call (st : init_state) : init_state :=
  leave_call_frame st.

Definition api_write_byte_strong (b_dst : base_id) (q : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  write_byte_strong b_dst q c st.

Definition api_write_byte_weak (dst_bs : base_set) (q : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  write_byte_weak dst_bs q c st.

Definition api_write_range_strong (b_dst : base_id) (ofs sz : Z) (c : abs_cell) (st : init_state)
  : init_state :=
  write_range_strong b_dst ofs sz c st.

Definition api_memset_bytes (dst_bs : base_set) (ofs sz : Z) (fill_cell : abs_cell)
  (strong : bool) (st : init_state) : init_state :=
  memset_bytes dst_bs ofs sz fill_cell strong st.

Definition api_copy_bytes (src_b : base_id) (src_ofs : Z) (dst_bs : base_set)
  (dst_ofs sz : Z) (strong : bool) (st : init_state) : init_state :=
  copy_bytes src_b src_ofs dst_bs dst_ofs sz strong st.

Definition api_top_addresses_of_locals (rm : list base_id) (st : init_state) : init_state :=
  top_addresses_of_locals rm st.

Definition api_finalize_recursive_call (subst : list (base_id * base_id))
  (caller_clob : base_set) (st : init_state) : init_state :=
  finalize_recursive_call subst caller_clob st.

(** ========================================================================= *)
(** Section 5: Observables                                                    *)
(** ========================================================================= *)

Definition api_read_byte (st : init_state) (b : base_id) (q : Z) : abs_cell :=
  state_read_byte st b q.

Definition api_read_raw (st : init_state) (b : base_id) (q : Z) : abs_cell :=
  state_read_raw st b q.

Definition api_is_bottom (st : init_state) : bool :=
  st_bottom st.

Definition api_block_is_live (st : init_state) (b : base_id) : bool :=
  match state_find_block b st with
  | Some bm => bm_live bm
  | None => false
  end.

Definition api_block_is_readonly (st : init_state) (b : base_id) : bool :=
  match state_find_block b st with
  | Some bm => bm_readonly bm
  | None => false
  end.

Definition api_block_is_volatile (st : init_state) (b : base_id) : bool :=
  match state_find_block b st with
  | Some bm => bm_volatile bm
  | None => false
  end.

Definition api_is_clobbered (st : init_state) (b : base_id) : bool :=
  bs_mem_b b (st_clob st).

Definition api_cell_is_init (c : abs_cell) : bool :=
  v_init (CvalOffsetmapBridge.cvou_flags c).

Definition api_cell_is_escaping (c : abs_cell) : bool :=
  v_esc (CvalOffsetmapBridge.cvou_flags c).

Definition api_cell_mentions_base (b : base_id) (c : abs_cell) : bool :=
  cell_mentions_base b c.

Definition api_cell_singleton_byte (c : abs_cell) : option Z :=
  match CvalOffsetmapBridge.cvou_val c with
  | CvalTypes.CVMap [(b0, CvalTypes.ISet [n])] =>
      if Z.eqb b0 base_null then Some n else None
  | _ => None
  end.

Definition api_cell_is_top_byte (c : abs_cell) : bool :=
  CvalOffsetmapBridge.cvou_is_included cell_top_byte c.

(** Exact count of [INIT_SCOPING_CORE] exported API operations (excluding itself). *)
Definition init_scoping_exported_ops : Z := 43.

(** ========================================================================= *)
(** Section 6: Top-level API soundness & observable theorems                  *)
(** ========================================================================= *)

Theorem api_init_program_wf : forall cfg gds,
  Forall wf_glob_decl gds -> wf_init_state (api_init_program cfg gds).
Proof. intros cfg gds Hgds. apply init_program_wf. exact Hgds. Qed.

Theorem api_lib_entry_program_wf : forall cfg gds fds,
  Forall wf_glob_decl gds -> Forall wf_formal_decl fds ->
  wf_init_state (api_lib_entry_program cfg gds fds).
Proof. intros cfg gds fds Hgds Hfds. apply lib_entry_program_wf; assumption. Qed.

Theorem api_float64_special_modes_sound :
  api_float64_allows_nan (api_lib_entry_float64 SFAll) = true /\
  api_float64_allows_inf (api_lib_entry_float64 SFAll) = true /\
  api_float64_allows_nan (api_lib_entry_float64 SFNoNan) = false /\
  api_float64_allows_inf (api_lib_entry_float64 SFNoNan) = true /\
  api_float64_allows_nan (api_lib_entry_float64 SFFinite) = false /\
  api_float64_allows_inf (api_lib_entry_float64 SFFinite) = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem api_cell_is_top_byte_sound : forall live c n,
  cell_wf c ->
  api_cell_is_top_byte c = true ->
  0 <= n < 256 ->
  gamma_cell live c (CBVal n).
Proof.
  intros live c n Hwf Hinc Hn.
  pose proof (CvalOffsetmapBridge.cvou_is_included_sound init_sc cell_top_byte c
                (CvalOffsetmapBridge.CVOU_val (CvalTypes.CCInt n))
                cell_top_byte_wf Hwf Hinc) as Hg.
  split; [exact Hn |]. apply Hg.
  exact (proj2 (gamma_cell_top_byte live n Hn)).
Qed.
