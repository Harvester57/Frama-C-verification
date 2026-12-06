(** * MultidimApi: the non-dependent extraction interface of Multidim_core

    Plain wrappers ([api_<name>]) over the verified operations.  No wrapper
    takes or returns a proof: the extracted OCaml has the same signatures.
    The generic operations of [Segmentation] and [AbstractStructure] are
    instantiated at the memory type [mem] of [TypedMemory].

    Conventions of the extracted interface:
    - an [oracle] is a function from variables to intervals of
      [IvalVerified.IvalSpec]; a [bioracle] gives one oracle per side;
    - a [cfg] holds the option [-eva-multidim-disjunctive-invariants], the
      segment limit ([-eva-multidim-segment-limit]) and the key fields of
      each structure;
    - the updates return [None] exactly when the function applied at the
      leaves returns [None] or the offset cannot be followed. *)

From Stdlib Require Import ZArith Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation AbstractStructure
  TypedMemory.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Bits, values and types                                                 *)
(** ------------------------------------------------------------------------- *)

Definition api_bit_join : bit -> bit -> bit := bit_join.
Definition api_bit_is_included : bit -> bit -> bool := bit_is_included.
Definition api_bit_eqb : bit -> bit -> bool := bit_eqb.

Definition api_mv_top : mval := mv_top.
Definition api_mv_of_int : Z -> mval := mv_of_int.
Definition api_mv_of_itv : IvalSpec.itv -> mval := mv_of_itv.
Definition api_mv_of_bit : bit -> mval := mv_of_bit.
Definition api_mv_to_bit : mval -> bit := mv_to_bit.
Definition api_mv_to_integer : mval -> option Z := mv_to_integer.
Definition api_mv_is_initialized : mval -> bool := mv_is_initialized.
Definition api_mv_join : mval -> mval -> mval := mv_join.
Definition api_mv_widen : list Z -> mval -> mval -> mval := mv_widen.
Definition api_mv_is_included : mval -> mval -> bool := mv_is_included.
Definition api_mv_narrow : mval -> mval -> option mval := mv_narrow.

Definition api_typ_eqb : mtyp -> mtyp -> bool := typ_eqb.
Definition api_typ_size : mtyp -> option Z := typ_size.
Definition api_are_typ_compatible : mtyp -> mtyp -> bool := are_typ_compatible.

(** ------------------------------------------------------------------------- *)
(** 2. Abstract offsets                                                       *)
(** ------------------------------------------------------------------------- *)

Definition api_ao_eqb : aoffset -> aoffset -> bool := ao_eqb.
Definition api_ao_append : aoffset -> aoffset -> aoffset := ao_append.
Definition api_ao_add_index : oracle -> aoffset -> mbound -> option aoffset := ao_add_index.
Definition api_ao_is_singleton : oracle -> aoffset -> bool := ao_is_singleton.
Definition api_ao_references : aoffset -> list var_id := ao_references.
Definition api_ao_of_var_address : mtyp -> aoffset := ao_of_var_address.
Definition api_ao_of_ival : comp_env -> mtyp -> mtyp -> IvalSpec.itv -> option aoffset :=
  ao_of_ival.
Definition api_path_bit_offset : comp_env -> mtyp -> list pstep -> option Z := path_bit_offset.

(** ------------------------------------------------------------------------- *)
(** 3. Bounds                                                                 *)
(** ------------------------------------------------------------------------- *)

Definition api_b_cmp : oracle -> mbound -> mbound -> bcmp := b_cmp.
Definition api_b_lt : oracle -> mbound -> mbound -> bool := b_lt.
Definition api_b_le : oracle -> mbound -> mbound -> bool := b_le.
Definition api_b_eq : oracle -> mbound -> mbound -> bool := b_eq.
Definition api_b_to_integer : oracle -> mbound -> option Z := b_to_integer.
Definition api_b_lower_bound : bioracle -> mbound -> mbound -> option mbound := b_lower_bound.
Definition api_b_upper_bound : bioracle -> mbound -> mbound -> option mbound := b_upper_bound.
Definition api_mb_succ : mbound -> mbound := mb_succ.
Definition api_mb_pred : mbound -> mbound := mb_pred.
Definition api_mb_incr : var_id -> option Z -> mbound -> option mbound := mb_incr.

(** ------------------------------------------------------------------------- *)
(** 4. Segmentations and structures of memories                               *)
(** ------------------------------------------------------------------------- *)

Definition api_seg_single : bit -> mbound -> mbound -> mem -> sgm mem := @seg_single mem.
Definition api_seg_raw : sgm mem -> bit := @seg_raw mem raw.
Definition api_seg_hull : oracle -> sgm mem -> option (Z * Z) := @seg_hull mem.
Definition api_seg_remove_empty : oracle -> sgm mem -> sgm mem := @seg_remove_empty mem.
Definition api_seg_aging : sgm mem -> sgm mem := @seg_aging mem.
Definition api_st_read : strc mem -> field_id -> mem := @st_read mem MRaw.
Definition api_st_raw : strc mem -> bit := @st_raw mem raw.

(** ------------------------------------------------------------------------- *)
(** 5. Typed memories                                                         *)
(** ------------------------------------------------------------------------- *)

Definition api_mk_cfg : bool -> nat -> (comp_id -> list field_id) -> cfg := mk_cfg.

Definition api_raw : mem -> bit := raw.
Definition api_of_raw : bit -> mem := of_raw.
Definition api_of_value : mtyp -> mval -> mem := of_value.
Definition api_to_value : mtyp -> mem -> mval := to_value.

Definition api_top : mem := tm_top.
Definition api_zero : mem := tm_zero.
Definition api_is_top : mem -> bool := tm_is_top.

Definition api_get : oracle -> mem -> aoffset -> mval := tm_get.
Definition api_extract : cfg -> oracle -> mem -> aoffset -> mem := tm_extract.

Definition api_weak_erase : bit -> mem -> mem := tm_weak_erase.
Definition api_erase : cfg -> oracle -> bool -> mem -> aoffset -> bit -> option mem := tm_erase.
Definition api_set : cfg -> oracle -> bool -> mem -> aoffset -> mval -> option mem := tm_set.
Definition api_overwrite : cfg -> oracle -> bool -> mem -> aoffset -> mem -> option mem :=
  tm_overwrite.
Definition api_reinforce : cfg -> oracle -> (mval -> option mval) -> mem -> aoffset -> option mem :=
  tm_reinforce.

Definition api_is_included : mem -> mem -> bool := tm_is_included.
Definition api_join : cfg -> bioracle -> mem -> mem -> mem := tm_join.
Definition api_widen : cfg -> bioracle -> list Z -> mem -> mem -> mem := tm_widen.
Definition api_smash : cfg -> oracle -> mem -> mem -> mem := tm_smash.

Definition api_incr_bound : cfg -> oracle -> var_id -> option Z -> mem -> mem := tm_incr_bound.
Definition api_segmentation_hint : cfg -> oracle -> mem -> aoffset -> list mbound -> option mem :=
  tm_segmentation_hint.
