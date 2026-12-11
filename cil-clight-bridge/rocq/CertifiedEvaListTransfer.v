From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState
  CertifiedEvaListPool.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 5. Pointer-offset decoding and pure transfer functions                    *)
(* ========================================================================= *)

Fixpoint ptr_var_const_offset (e : clight_expr) : option (Z * Z) :=
  match e with
  | KETemp tid (BTpointer _ false) =>
      if Z.gtb tid 0 then Some (tid, 0) else None
  | KECast e1 (BTpointer _ false) =>
      ptr_var_const_offset e1
  | KEBinop BAdd e1 (KEConstInt k (BTint BI32 BSigned false)) (BTpointer et false) =>
      let esz := btype_elem_size et in
      if btype_eqb (clight_typeof e1) (BTpointer et false) &&
         Z.leb 0 k && Z.leb k i32_max && Z.ltb 0 esz && Z.leb esz u64_max then
        match ptr_var_const_offset e1 with
        | Some (v, o) =>
            let o' := o + k * esz in
            if Z.leb 0 o' && Z.leb o' u64_max then Some (v, o') else None
        | None => None
        end
      else None
  | _ => None
  end.

Definition find_dle_at (v off : Z) (ls : list dl_list_entry) : option (dl_list_entry * Z) :=
  match find (fun e => Z.eqb (dle_var e) v && Z.leb (dle_off e) off &&
                       Z.ltb off (dle_off e + list_hdr_size)) ls with
  | Some e => Some (e, off - dle_off e)
  | None => None
  end.

Definition find_dre_at (v off : Z) (rs : list dl_raw_entry) : option (dl_raw_entry * Z) :=
  match find (fun r => Z.eqb (dre_var r) v && Z.leb (dre_off r) off &&
                       Z.ltb off (dre_off r + list_hdr_size)) rs with
  | Some r => Some (r, off - dre_off r)
  | None => None
  end.

Definition find_dfe_at (v off : Z) (fs : list dl_free_entry) : option (dl_free_entry * Z) :=
  match find (fun f => Z.eqb (dfe_var f) v && Z.leb (dfe_off f) off &&
                       Z.ltb off (dfe_off f + list_item_size)) fs with
  | Some f => Some (f, off - dfe_off f)
  | None => None
  end.

Definition find_dla (v : Z) (al : list dl_list_alias) : option dl_list_alias :=
  find (fun a => Z.eqb (dla_var a) v) al.

Definition find_dnv (v : Z) (ns : list dl_node_var) : option dl_node_var :=
  find (fun n => Z.eqb (dnv_var n) v) ns.

Definition list_field_valid (foff : Z) (ty : btype) : bool :=
  match ty with
  | BTint BI32 BUnsigned false =>
      Z.eqb foff 0 || Z.eqb foff 16 || Z.eqb foff 40
  | BTpointer _ false =>
      Z.eqb foff 8 || Z.eqb foff 24 || Z.eqb foff 32
  | _ => false
  end.

Definition item_field_valid (foff : Z) (ty : btype) : bool :=
  match ty with
  | BTint BI32 BUnsigned false => Z.eqb foff 0 || Z.eqb foff 24
  | BTpointer _ false => Z.eqb foff 8 || Z.eqb foff 16
  | _ => false
  end.

Definition z_in_list (x : Z) (xs : list Z) : bool :=
  existsb (Z.eqb x) xs.

Definition dlist_ptr_valid_access (dls : dlist_state) (ptr : clight_expr) (elem_ty : btype) : bool :=
  match ptr_var_const_offset ptr with
  | None => false
  | Some (v, off) =>
      match find_dle_at v off (dl_lists dls) with
      | Some (_, foff) => list_field_valid foff elem_ty
      | None =>
          match find_dre_at v off (dl_raws dls) with
          | Some (_, foff) => list_field_valid foff elem_ty
          | None =>
              match find_dfe_at v off (dl_frees dls) with
              | Some (_, foff) => item_field_valid foff elem_ty
              | None =>
                  match find_dla v (dl_aliases dls) with
                  | Some _ => list_field_valid off elem_ty
                  | None =>
                      match find_dnv v (dl_nodes dls) with
                      | Some _ => item_field_valid off elem_ty
                      | None =>
                          let is_phase_node :=
                            match dl_phase dls with
                            | DPInsert _ _ pvs nvs _ _ _ _ _ => z_in_list v pvs || z_in_list v nvs
                            | DPRemove _ ivs pvs nvs _ _ _ _ _ =>
                                z_in_list v ivs || z_in_list v pvs || z_in_list v nvs
                            | _ => false
                            end in
                          if is_phase_node then item_field_valid off elem_ty else false
                      end
                  end
              end
          end
      end
  end.

Definition dlist_load_u32_bounds (dls : dlist_state) (ptr : clight_expr) (elem_ty : btype)
  : option (Z * Z) :=
  match elem_ty, ptr_var_const_offset ptr with
  | BTint BI32 BUnsigned false, Some (v, off) =>
      match find_dle_at v off (dl_lists dls) with
      | Some (e, 0) =>
          match dl_phase dls with
          | DPRemove lid _ _ _ _ _ _ _ false =>
              if Z.eqb lid (dle_id e) then Some (1, dle_hi e) else Some (0, dle_hi e)
          | DPInsert lid _ _ _ _ _ _ _ true =>
              if Z.eqb lid (dle_id e) then Some (0, u32_max) else Some (0, dle_hi e)
          | _ => Some (0, dle_hi e)
          end
      | _ => None
      end
  | _, _ => None
  end.

Definition kill_dlist_var (dst : Z) (dls : dlist_state) : dlist_state :=
  let ne := fun x => negb (Z.eqb x dst) in
  let ph' :=
    match dl_phase dls with
    | DPNone => DPNone
    | DPInit r a b c d => DPInit r a b c d
    | DPInsert l f pvs nvs a b c d e =>
        DPInsert l f (filter ne pvs) (filter ne nvs) a b c d e
    | DPRemove l ivs pvs nvs a b c d e =>
        DPRemove l (filter ne ivs) (filter ne pvs) (filter ne nvs) a b c d e
    end in
  mk_dlist_state
    (filter (fun e => ne (dle_var e)) (dl_lists dls))
    (filter (fun a => ne (dla_var a)) (dl_aliases dls))
    (filter (fun r => ne (dre_var r)) (dl_raws dls))
    (filter (fun f => ne (dfe_var f)) (dl_frees dls))
    (filter (fun n => ne (dnv_var n) && ne (dnv_alias_var n)) (dl_nodes dls))
    (filter (fun '(_, p, n) => ne p && ne n) (dl_adj dls))
    (filter (fun '(v, _) => ne v) (dl_idx_vars dls))
    (filter (fun '(v, _, _) => ne v) (dl_num_vars dls))
    (filter (fun '(v, av) => ne v && ne av) (dl_num_alias dls))
    (filter (fun '(v, _, _) => ne v) (dl_frames dls))
    ph'.

Definition dlist_transfer_set (dls : dlist_state) (dst : Z) (rhs : clight_expr) : dlist_state :=
  let base := kill_dlist_var dst dls in
  if Z.leb dst 0 then base
  else
    (* 1. Pointer copy / offset: dst = v + off *)
    match ptr_var_const_offset rhs with
    | Some (v, off) =>
        if Z.eqb v dst then base
        else
          let new_lists :=
            match find_dle_at v off (dl_lists dls) with
            | Some (e, 0) => [mk_dl_list_entry (dle_id e) dst 0 (dle_hi e) (dle_nonempty e)]
            | _ => nil
            end in
          let new_aliases :=
            match find_dle_at v off (dl_lists dls) with
            | Some (e, 0) => [mk_dl_list_alias dst [dle_id e] (dle_nonempty e)]
            | _ =>
                if Z.eqb off 0 then
                  match find_dla v (dl_aliases dls) with
                  | Some a => [mk_dl_list_alias dst (dla_lids a) (dla_nonempty a)]
                  | None => nil
                  end
                else nil
            end in
          let new_raws :=
            match find_dre_at v off (dl_raws dls) with
            | Some (r, 0) => [mk_dl_raw_entry (dre_id r) dst 0]
            | _ => nil
            end in
          let new_frees :=
            match find_dfe_at v off (dl_frees dls) with
            | Some (f, 0) => [mk_dl_free_entry (dfe_id f) dst 0]
            | _ => nil
            end in
          let new_nodes :=
            match find_dle_at v off (dl_lists dls) with
            | Some (e, 16) => [mk_dl_node_var dst [dle_id e] false 0]
            | _ =>
                if Z.eqb off 16 then
                  match find_dla v (dl_aliases dls) with
                  | Some a => [mk_dl_node_var dst (dla_lids a) false (dla_var a)]
                  | None => nil
                  end
                else if Z.eqb off 0 then
                  match find_dnv v (dl_nodes dls) with
                  | Some n => [mk_dl_node_var dst (dnv_lids n) (dnv_non_sent n)
                                 (if Z.eqb (dnv_alias_var n) dst then 0 else dnv_alias_var n)]
                  | None => nil
                  end
                else nil
            end in
          let new_adj :=
            if Z.eqb off 0 then
              flat_map (fun '(lid, pv, nv) =>
                (if Z.eqb pv v && negb (Z.eqb nv dst) then [(lid, dst, nv)] else nil) ++
                (if Z.eqb nv v && negb (Z.eqb pv dst) then [(lid, pv, dst)] else nil))
                (dl_adj dls)
            else nil in
          let new_ph :=
            if Z.eqb off 0 then
              match dl_phase base with
              | DPInsert l f pvs nvs a b c d e =>
                  DPInsert l f
                    (if z_in_list v pvs then dst :: pvs else pvs)
                    (if z_in_list v nvs then dst :: nvs else nvs) a b c d e
              | DPRemove l ivs pvs nvs a b c d e =>
                  DPRemove l
                    (if z_in_list v ivs then dst :: ivs else ivs)
                    (if z_in_list v pvs then dst :: pvs else pvs)
                    (if z_in_list v nvs then dst :: nvs else nvs) a b c d e
              | ph0 => ph0
              end
            else dl_phase base in
          mk_dlist_state
            (new_lists ++ dl_lists base)
            (new_aliases ++ dl_aliases base)
            (new_raws ++ dl_raws base)
            (new_frees ++ dl_frees base)
            (new_nodes ++ dl_nodes base)
            (new_adj ++ dl_adj base)
            (dl_idx_vars base)
            (dl_num_vars base)
            (dl_num_alias base)
            (dl_frames base)
            new_ph
    | None =>
        (* 2. Unsigned 32-bit num_items +/- 1 tracking *)
        let new_nums :=
          match rhs with
          | KEBinop BAdd (KETemp sv (BTint BI32 BUnsigned false))
                         (KEConstInt 1 (BTint BI32 BUnsigned false))
                         (BTint BI32 BUnsigned false) =>
              flat_map (fun '(nv, lid, delta) =>
                if Z.eqb nv sv && Z.eqb delta 0 &&
                   match dl_phase dls with DPInsert il _ _ _ _ _ _ _ true => negb (Z.eqb il lid) | _ => true end &&
                   existsb (fun e => Z.eqb (dle_id e) lid && Z.ltb (dle_hi e) u32_max) (dl_lists dls)
                then [(dst, lid, 1)] else nil) (dl_num_vars dls)
          | KEBinop BSub (KETemp sv (BTint BI32 BUnsigned false))
                         (KEConstInt 1 (BTint BI32 BUnsigned false))
                         (BTint BI32 BUnsigned false) =>
              flat_map (fun '(nv, lid, delta) =>
                if Z.eqb nv sv && Z.eqb delta 0 &&
                   match dl_phase dls with
                   | DPRemove rlid _ _ _ _ _ _ _ false => Z.eqb rlid lid
                   | _ => false
                   end
                then [(dst, lid, -1)] else nil) (dl_num_vars dls)
          | _ => nil
          end in
        mk_dlist_state
          (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
          (dl_nodes base) (dl_adj base) (dl_idx_vars base)
          (new_nums ++ dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
    end.

Definition dlist_transfer_load (dls : dlist_state) (dst : Z) (ptr : clight_expr) (elem_ty : btype)
  : dlist_state :=
  let base := kill_dlist_var dst dls in
  if Z.leb dst 0 then base
  else
    match ptr_var_const_offset ptr with
    | None => base
    | Some (v, off) =>
        match elem_ty with
        | BTpointer _ false =>
            (* A. Loading list->index (off=8), end_marker.next (off=24), end_marker.prev (off=32) *)
            match find_dle_at v off (dl_lists dls) with
            | Some (e, foff) =>
                if Z.eqb foff 8 then
                  mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                    (mk_dl_node_var dst [dle_id e] false 0 :: dl_nodes base)
                    (dl_adj base) ((dst, dle_id e) :: dl_idx_vars base)
                    (dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
                else if (Z.eqb foff 24 || Z.eqb foff 32) &&
                        match dl_phase dls with DPNone => true | _ => false end then
                  let ns := if Z.eqb foff 24 then dle_nonempty e else false in
                  mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                    (mk_dl_node_var dst [dle_id e] ns 0 :: dl_nodes base)
                    (dl_adj base) (dl_idx_vars base)
                    (dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
                else base
            | None =>
            match find_dla v (dl_aliases dls) with
            | Some a =>
                if Z.eqb off 8 && match dl_phase dls with DPNone => true | _ => false end then
                  mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                    (mk_dl_node_var dst (dla_lids a) false (if Z.eqb (dla_var a) dst then 0 else dla_var a) :: dl_nodes base)
                    (dl_adj base) (dl_idx_vars base)
                    (dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
                else if (Z.eqb off 24 || Z.eqb off 32) &&
                        match dl_phase dls with DPNone => true | _ => false end then
                  let ns := if Z.eqb off 24 then dla_nonempty a else false in
                  mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                    (mk_dl_node_var dst (dla_lids a) ns (if Z.eqb (dla_var a) dst then 0 else dla_var a) :: dl_nodes base)
                    (dl_adj base) (dl_idx_vars base)
                    (dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
                else base
            | None =>
                (* B. Phase-specific pointer loads: DPInsert / DPRemove *)
                match dl_phase dls with
                | DPInsert lid fid pvs nvs wnxt wprv wnprv wpnxt wnum =>
                    let pvs' :=
                      if Z.eqb off 16 && negb wnprv && z_in_list v nvs then
                        dst :: filter (fun x => negb (Z.eqb x dst)) pvs
                      else filter (fun x => negb (Z.eqb x dst)) pvs in
                    let nvs' :=
                      let is_new := match find_dfe_at v off (dl_frees dls) with
                                    | Some (f, 8) => Z.eqb (dfe_id f) fid && wnxt
                                    | _ => false end in
                      if is_new then dst :: filter (fun x => negb (Z.eqb x dst)) nvs
                      else filter (fun x => negb (Z.eqb x dst)) nvs in
                    mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                      (dl_nodes base) (dl_adj base) (dl_idx_vars base)
                      (dl_num_vars base) (dl_num_alias base) (dl_frames base)
                      (DPInsert lid fid pvs' nvs' wnxt wprv wnprv wpnxt wnum)
                | DPRemove lid ivs pvs nvs wnprv wpnxt isafe iclr wnum =>
                    let pvs' :=
                      if Z.eqb off 16 && negb iclr && z_in_list v ivs then
                        dst :: filter (fun x => negb (Z.eqb x dst)) pvs
                      else filter (fun x => negb (Z.eqb x dst)) pvs in
                    let nvs' :=
                      if Z.eqb off 8 && negb iclr && z_in_list v ivs then
                        dst :: filter (fun x => negb (Z.eqb x dst)) nvs
                      else filter (fun x => negb (Z.eqb x dst)) nvs in
                    mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                      (dl_nodes base) (dl_adj base) (dl_idx_vars base)
                      (dl_num_vars base) (dl_num_alias base) (dl_frames base)
                      (DPRemove lid (filter (fun x => negb (Z.eqb x dst)) ivs)
                                pvs' nvs' wnprv wpnxt isafe iclr wnum)
                | DPNone =>
                    (* C. Steady-state node->next (off=8) or node->prev (off=16) *)
                    match find_dnv v (dl_nodes dls) with
                    | Some n =>
                        if Z.eqb off 8 || Z.eqb off 16 then
                          let av' := if Z.eqb (dnv_alias_var n) dst then 0 else dnv_alias_var n in
                          let adj_new :=
                            match dnv_lids n with
                            | [lid] =>
                                if negb (Z.eqb v dst) then
                                  if Z.eqb off 8 then [(lid, v, dst)] else [(lid, dst, v)]
                                else nil
                            | _ => nil
                            end in
                          mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
                            (mk_dl_node_var dst (dnv_lids n) false av' :: dl_nodes base)
                            (adj_new ++ dl_adj base) (dl_idx_vars base)
                            (dl_num_vars base) (dl_num_alias base) (dl_frames base) (dl_phase base)
                        else base
                    | None => base
                    end
                | DPInit _ _ _ _ _ => base
                end
            end
            end
        | BTint BI32 BUnsigned false =>
            (* D. Loading list->num_items (off=0) *)
            let num_e :=
              match find_dle_at v off (dl_lists dls) with
              | Some (e, 0) => [(dst, dle_id e, 0)]
              | _ => nil
              end in
            let num_a :=
              if Z.eqb off 0 then
                match find_dla v (dl_aliases dls) with
                | Some a => if negb (Z.eqb (dla_var a) dst) then [(dst, dla_var a)] else nil
                | None => nil
                end
              else nil in
            mk_dlist_state (dl_lists base) (dl_aliases base) (dl_raws base) (dl_frees base)
              (dl_nodes base) (dl_adj base) (dl_idx_vars base)
              (num_e ++ dl_num_vars base) (num_a ++ dl_num_alias base)
              (dl_frames base) (dl_phase base)
        | _ => base
        end
    end.

Definition expr_is_zero_u32 (e : clight_expr) : bool :=
  match e with
  | KEConstInt 0 (BTint BI32 BUnsigned false) => true
  | KEConstInt 0 (BTint BI32 BSigned false) => true
  | _ => false
  end.

Definition expr_is_null_ptr (e : clight_expr) : bool :=
  match e with
  | KEConstLong 0 (BTpointer _ false) => true
  | KECast (KEConstInt 0 _) (BTpointer _ false) => true
  | KECast (KEConstLong 0 _) (BTpointer _ false) => true
  | _ => false
  end.

Definition is_scalar_or_ptr_btype (ty : btype) : bool :=
  match ty with
  | BTint _ _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.

Definition store_in_frame (dls : dlist_state) (ptr : clight_expr) (elem_ty : btype) : bool :=
  let sz := btype_elem_size elem_ty in
  if negb (is_scalar_or_ptr_btype elem_ty) then false
  else
    match ptr_var_const_offset ptr with
    | Some (v, off) =>
        Z.ltb 0 sz &&
        existsb (fun '(fv, lo, hi) => Z.eqb fv v && Z.leb lo off && Z.leb (off + sz) hi) (dl_frames dls)
    | None => false
    end.

Definition dlist_store_in_frame_base (dls : dlist_state) (base_v : Z) (off_lo off_hi : Z) : bool :=
  existsb (fun '(fv, lo, hi) => Z.eqb fv base_v && Z.leb lo off_lo && Z.leb off_hi hi) (dl_frames dls).

Definition dlist_is_raw_only (dls : dlist_state) : bool :=
  match dl_lists dls, dl_aliases dls, dl_frees dls, dl_nodes dls,
        dl_adj dls, dl_idx_vars dls, dl_num_vars dls, dl_num_alias dls,
        dl_frames dls, dl_phase dls with
  | nil, nil, nil, nil, nil, nil, nil, nil, nil, DPNone =>
      match dl_raws dls with nil => false | _ => true end
  | _, _, _, _, _, _, _, _, _, _ => false
  end.

Definition rhs_is_num_delta (dls : dlist_state) (lid : Z) (rhs : clight_expr) (delta : Z) : bool :=
  match rhs with
  | KETemp rv (BTint BI32 BUnsigned false) =>
      existsb (fun '(nv, nl, d) => Z.eqb nv rv && Z.eqb nl lid && Z.eqb d delta) (dl_num_vars dls)
  | KEBinop BAdd (KETemp sv (BTint BI32 BUnsigned false))
                 (KEConstInt 1 (BTint BI32 BUnsigned false)) (BTint BI32 BUnsigned false) =>
      Z.eqb delta 1 &&
      existsb (fun '(nv, nl, d) => Z.eqb nv sv && Z.eqb nl lid && Z.eqb d 0) (dl_num_vars dls)
  | KEBinop BSub (KETemp sv (BTint BI32 BUnsigned false))
                 (KEConstInt 1 (BTint BI32 BUnsigned false)) (BTint BI32 BUnsigned false) =>
      Z.eqb delta (-1) &&
      existsb (fun '(nv, nl, d) => Z.eqb nv sv && Z.eqb nl lid && Z.eqb d 0) (dl_num_vars dls)
  | _ => false
  end.

(* Check whether a store preserves/advances dlist_state; returns Some dls' on success *)
Definition dlist_transfer_store (dls : dlist_state) (ptr rhs : clight_expr) (elem_ty : btype)
  : option dlist_state :=
  if store_in_frame dls ptr elem_ty then Some dls
  else if dlist_is_raw_only dls &&
          negb (match ptr_var_const_offset ptr with
                | Some (v, off) =>
                    match find_dre_at v off (dl_raws dls) with
                    | Some _ => true
                    | None => false
                    end
                | None => false
                end) then Some dls
  else
    match ptr_var_const_offset ptr with
    | None => None
    | Some (v, off) =>
        (* Case 1: Store to a raw list header -> DPInit *)
        match find_dre_at v off (dl_raws dls) with
        | Some (r, foff) =>
            let rid := dre_id r in
            let '(ok_ph, bi, bn, bp, bnum) :=
              match dl_phase dls with
              | DPNone => (true, false, false, false, false)
              | DPInit r0 a b c d => (Z.eqb r0 rid, a, b, c, d)
              | _ => (false, false, false, false, false)
              end in
            if negb ok_ph then None
            else if negb (list_field_valid foff elem_ty) then None
            else
              let is_sent_rhs :=
                match ptr_var_const_offset rhs with
                | Some (rv, roff) =>
                    match find_dre_at rv roff (dl_raws dls) with
                    | Some (r2, 16) => Z.eqb (dre_id r2) rid
                    | _ => false
                    end
                | None => false
                end in
              let '(bi', bn', bp', bnum') :=
                if Z.eqb foff 8 then (is_sent_rhs, bn, bp, bnum)
                else if Z.eqb foff 24 then (bi, is_sent_rhs, bp, bnum)
                else if Z.eqb foff 32 then (bi, bn, is_sent_rhs, bnum)
                else if Z.eqb foff 0 then (bi, bn, bp, expr_is_zero_u32 rhs)
                else (bi, bn, bp, bnum) (* foff = 16 or 40: item_value / owner_id *)
              in
              if bi' && bn' && bp' && bnum' then
                (* Promote raw list rid to valid_dlist with hi = 0! *)
                let raws' := filter (fun x => negb (Z.eqb (dre_id x) rid)) (dl_raws dls) in
                let new_es :=
                  flat_map (fun x =>
                    if Z.eqb (dre_id x) rid then [mk_dl_list_entry rid (dre_var x) (dre_off x) 0 false]
                    else nil) (dl_raws dls) in
                Some (mk_dlist_state (new_es ++ dl_lists dls) (dl_aliases dls) raws'
                        (dl_frees dls) (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls)
                        (dl_num_vars dls) (dl_num_alias dls) (dl_frames dls) DPNone)
              else
                Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls)
                        (dl_frees dls) (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls)
                        (dl_num_vars dls) (dl_num_alias dls) (dl_frames dls)
                        (DPInit rid bi' bn' bp' bnum'))
        | None =>
        (* Case 2: Store to a free item -> either harmless init in DPNone or DPInsert step *)
        match find_dfe_at v off (dl_frees dls) with
        | Some (f, foff) =>
            if negb (item_field_valid foff elem_ty) then None
            else
              let fid := dfe_id f in
              match dl_phase dls with
              | DPNone =>
                  if Z.eqb foff 8 then
                    match ptr_var_const_offset rhs with
                    | Some (rv, 0) =>
                        match find_dnv rv (dl_nodes dls) with
                        | Some n =>
                            match dnv_lids n with
                            | [lid] =>
                                if existsb (fun e => Z.eqb (dle_id e) lid && Z.ltb (dle_hi e) u32_max) (dl_lists dls) then
                                  let pvs :=
                                    flat_map (fun '(al, pv, nv) =>
                                      if Z.eqb al lid && Z.eqb nv rv then [pv] else nil) (dl_adj dls) in
                                  Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls)
                                          (dl_frees dls) (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls)
                                          (dl_num_vars dls) (dl_num_alias dls) (dl_frames dls)
                                          (DPInsert lid fid pvs [rv] true false false false false))
                                else Some dls
                            | _ => Some dls
                            end
                        | None => Some dls
                        end
                    | _ => Some dls
                    end
                  else Some dls
              | DPInsert lid fid0 pvs nvs wnxt wprv wnprv wpnxt wnum =>
                  if negb (Z.eqb fid fid0) then Some dls
                  else if Z.eqb foff 16 then
                    match ptr_var_const_offset rhs with
                    | Some (rv, 0) =>
                        if z_in_list rv pvs then
                          let wprv' := true in
                          if wnxt && wprv' && wnprv && wpnxt && wnum then
                            let lists' := map (fun e => if Z.eqb (dle_id e) lid
                               then mk_dl_list_entry (dle_id e) (dle_var e) (dle_off e) (Z.min (dle_hi e + 1) u32_max) true else e) (dl_lists dls) in
                            let frees' := filter (fun x => negb (Z.eqb (dfe_id x) fid0)) (dl_frees dls) in
                            Some (mk_dlist_state lists' (dl_aliases dls) (dl_raws dls) frees'
                                    (dl_nodes dls) nil (dl_idx_vars dls) nil nil (dl_frames dls) DPNone)
                          else
                            Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                                    (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
                                    (dl_num_alias dls) (dl_frames dls)
                                    (DPInsert lid fid0 pvs nvs wnxt wprv' wnprv wpnxt wnum))
                        else None
                    | _ => None
                    end
                  else if Z.eqb foff 0 || Z.eqb foff 24 then Some dls
                  else None
              | _ => Some dls
              end
        | None =>
        (* Case 3: Store to a list header (list->num_items or list->index) *)
        match find_dle_at v off (dl_lists dls) with
        | Some (e, foff) =>
            let lid := dle_id e in
            match dl_phase dls with
            | DPInsert lid0 fid0 pvs nvs wnxt wprv wnprv wpnxt wnum =>
                if Z.eqb lid lid0 && Z.eqb foff 0 && negb wnum &&
                   match elem_ty with BTint BI32 BUnsigned false => true | _ => false end &&
                   rhs_is_num_delta dls lid rhs 1 then
                  if wnxt && wprv && wnprv && wpnxt then
                    let lists' := map (fun x => if Z.eqb (dle_id x) lid
                       then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (Z.min (dle_hi x + 1) u32_max) true else x) (dl_lists dls) in
                    let frees' := filter (fun x => negb (Z.eqb (dfe_id x) fid0)) (dl_frees dls) in
                    Some (mk_dlist_state lists' (dl_aliases dls) (dl_raws dls) frees'
                            (dl_nodes dls) nil (dl_idx_vars dls) nil nil (dl_frames dls) DPNone)
                  else
                    Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                            (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) nil nil (dl_frames dls)
                            (DPInsert lid0 fid0 pvs nvs wnxt wprv wnprv wpnxt true))
                else None
            | DPRemove lid0 ivs pvs nvs wnprv wpnxt isafe iclr wnum =>
                if Z.eqb lid lid0 && Z.eqb foff 8 &&
                   match elem_ty with BTpointer _ false => true | _ => false end then
                  match ptr_var_const_offset rhs with
                  | Some (rv, 0) =>
                      if z_in_list rv pvs then
                        if wnprv && wpnxt && wnum then
                          let lists' := map (fun x => if Z.eqb (dle_id x) lid
                             then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (dle_hi x) false else x) (dl_lists dls) in
                          let aliases' := map (fun a => if z_in_list lid (dla_lids a)
                             then mk_dl_list_alias (dla_var a) (dla_lids a) false else a) (dl_aliases dls) in
                          Some (mk_dlist_state lists' aliases' (dl_raws dls) (dl_frees dls)
                                  nil nil nil nil nil (dl_frames dls) DPNone)
                        else
                          Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                                  (dl_nodes dls) (dl_adj dls)
                                  (filter (fun '(_, il) => negb (Z.eqb il lid)) (dl_idx_vars dls))
                                  (dl_num_vars dls) (dl_num_alias dls) (dl_frames dls)
                                  (DPRemove lid0 ivs pvs nvs wnprv wpnxt true iclr wnum))
                      else None
                  | _ => None
                  end
                else if Z.eqb lid lid0 && Z.eqb foff 0 && negb wnum &&
                        match elem_ty with BTint BI32 BUnsigned false => true | _ => false end &&
                        rhs_is_num_delta dls lid rhs (-1) then
                  if wnprv && wpnxt && isafe then
                    let lists' := map (fun x => if Z.eqb (dle_id x) lid
                       then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (dle_hi x) false else x) (dl_lists dls) in
                    let aliases' := map (fun a => if z_in_list lid (dla_lids a)
                       then mk_dl_list_alias (dla_var a) (dla_lids a) false else a) (dl_aliases dls) in
                    Some (mk_dlist_state lists' aliases' (dl_raws dls) (dl_frees dls)
                            nil nil nil nil nil (dl_frames dls) DPNone)
                  else
                    Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                            (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) nil nil (dl_frames dls)
                            (DPRemove lid0 ivs pvs nvs wnprv wpnxt isafe iclr true))
                else None
            | _ => None
            end
        | None =>
        (* Case 4: Store to a ring node -> DPInsert (p->next/n->prev) or DPRemove (start/step) *)
        match elem_ty with
        | BTpointer _ false =>
        match dl_phase dls with
        | DPInsert lid fid pvs nvs wnxt wprv wnprv wpnxt wnum =>
            let is_new_rhs :=
              match ptr_var_const_offset rhs with
              | Some (rv, roff) =>
                  match find_dfe_at rv roff (dl_frees dls) with
                  | Some (f2, 0) => Z.eqb (dfe_id f2) fid
                  | _ => false
                  end
              | None => false
              end in
            if negb is_new_rhs then None
            else if Z.eqb off 8 && z_in_list v pvs then
              if wnxt && wprv && wnprv && wnum then
                let lists' := map (fun x => if Z.eqb (dle_id x) lid
                   then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (Z.min (dle_hi x + 1) u32_max) true else x) (dl_lists dls) in
                let frees' := filter (fun x => negb (Z.eqb (dfe_id x) fid)) (dl_frees dls) in
                Some (mk_dlist_state lists' (dl_aliases dls) (dl_raws dls) frees'
                        (dl_nodes dls) nil (dl_idx_vars dls) nil nil (dl_frames dls) DPNone)
              else
                Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                        (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                        (dl_num_alias dls) (dl_frames dls)
                        (DPInsert lid fid pvs nvs wnxt wprv wnprv true wnum))
            else if Z.eqb off 16 && z_in_list v nvs then
              if wnxt && wprv && wpnxt && wnum then
                let lists' := map (fun x => if Z.eqb (dle_id x) lid
                   then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (Z.min (dle_hi x + 1) u32_max) true else x) (dl_lists dls) in
                let frees' := filter (fun x => negb (Z.eqb (dfe_id x) fid)) (dl_frees dls) in
                Some (mk_dlist_state lists' (dl_aliases dls) (dl_raws dls) frees'
                        (dl_nodes dls) nil (dl_idx_vars dls) nil nil (dl_frames dls) DPNone)
              else
                Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                        (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                        (dl_num_alias dls) (dl_frames dls)
                        (DPInsert lid fid pvs nvs wnxt wprv true wpnxt wnum))
            else None
        | DPRemove lid ivs pvs nvs wnprv wpnxt isafe iclr wnum =>
            if Z.eqb off 8 && z_in_list v pvs then
              match ptr_var_const_offset rhs with
              | Some (rv, 0) =>
                  if z_in_list rv nvs then
                    if wnprv && isafe && wnum then
                      let lists' := map (fun x => if Z.eqb (dle_id x) lid
                         then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (dle_hi x) false else x) (dl_lists dls) in
                      let aliases' := map (fun a => if z_in_list lid (dla_lids a)
                         then mk_dl_list_alias (dla_var a) (dla_lids a) false else a) (dl_aliases dls) in
                      Some (mk_dlist_state lists' aliases' (dl_raws dls) (dl_frees dls)
                              nil nil nil nil nil (dl_frames dls) DPNone)
                    else
                      Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                              (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                              (dl_num_alias dls) (dl_frames dls)
                              (DPRemove lid ivs pvs nvs wnprv true isafe iclr wnum))
                  else None
              | _ => None
              end
            else if Z.eqb off 16 && z_in_list v nvs then
              match ptr_var_const_offset rhs with
              | Some (rv, 0) =>
                  if z_in_list rv pvs then
                    if wpnxt && isafe && wnum then
                      let lists' := map (fun x => if Z.eqb (dle_id x) lid
                         then mk_dl_list_entry (dle_id x) (dle_var x) (dle_off x) (dle_hi x) false else x) (dl_lists dls) in
                      let aliases' := map (fun a => if z_in_list lid (dla_lids a)
                         then mk_dl_list_alias (dla_var a) (dla_lids a) false else a) (dl_aliases dls) in
                      Some (mk_dlist_state lists' aliases' (dl_raws dls) (dl_frees dls)
                              nil nil nil nil nil (dl_frames dls) DPNone)
                    else
                      Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                              (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                              (dl_num_alias dls) (dl_frames dls)
                              (DPRemove lid ivs pvs nvs true wpnxt isafe iclr wnum))
                  else None
              | _ => None
              end
            else if (Z.eqb off 8 || Z.eqb off 16) && z_in_list v ivs &&
                    wnprv && wpnxt && isafe && expr_is_null_ptr rhs then
              Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                      (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                      (dl_num_alias dls) (dl_frames dls)
                      (DPRemove lid ivs pvs nvs wnprv wpnxt isafe true wnum))
            else None
        | DPNone =>
            (* Start DPRemove on n_var->prev = p_var where (lid, item, n_var) & (lid, p_var, item) & non_sent item *)
            if Z.eqb off 16 then
              match ptr_var_const_offset rhs with
              | Some (rv, 0) =>
                  match find (fun '(lid, iv, nv) =>
                          Z.eqb nv v &&
                          existsb (fun '(l2, pv, iv2) => Z.eqb l2 lid && Z.eqb pv rv && Z.eqb iv2 iv) (dl_adj dls) &&
                          existsb (fun dn => Z.eqb (dnv_var dn) iv && dnv_non_sent dn &&
                                             match dnv_lids dn with [l3] => Z.eqb l3 lid | _ => false end) (dl_nodes dls))
                        (dl_adj dls) with
                  | Some (lid, iv, _) =>
                      Some (mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
                              (dl_nodes dls) nil (dl_idx_vars dls) (dl_num_vars dls)
                              (dl_num_alias dls) (dl_frames dls)
                              (DPRemove lid [iv] [rv] [v] true false false false false))
                  | None => None
                  end
              | _ => None
              end
            else None
        | DPInit _ _ _ _ _ => None
        end
        | _ => None
        end
        end
        end
        end
    end.

Definition dlist_transfer_branch_cmp (dls : dlist_state) (op : bbinop) (e1 e2 : clight_expr)
  (take_true : bool) : dlist_state :=
  let eff_op := if take_true then op else negate_cmp_op op in
  (* 1. In DPRemove: list->index != item sets idx_safe := true *)
  let ph' :=
    match dl_phase dls, eff_op with
    | DPRemove lid ivs pvs nvs wnprv wpnxt false iclr wnum, BNe =>
        match ptr_var_const_offset e1, ptr_var_const_offset e2 with
        | Some (v1, 0), Some (v2, 0) =>
            let is_idx_vs_item :=
              (existsb (fun '(iv, il) => Z.eqb iv v1 && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v2 ivs) ||
              (existsb (fun '(iv, il) => Z.eqb iv v2 && Z.eqb il lid) (dl_idx_vars dls) && z_in_list v1 ivs) in
            if is_idx_vs_item then DPRemove lid ivs pvs nvs wnprv wpnxt true iclr wnum
            else dl_phase dls
        | _, _ => dl_phase dls
        end
    | _, _ => dl_phase dls
    end in
  (* 2. num_items != 0U (or num_items > 0U) marks list / alias nonempty = true *)
  let nonempty_var :=
    match dl_phase dls, eff_op, e1, e2 with
    | DPNone, BNe, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
    | DPNone, BNe, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
    | DPNone, BGt, KETemp v (BTint BI32 BUnsigned false), KEConstInt 0 (BTint BI32 BUnsigned false) => Some v
    | DPNone, BLt, KEConstInt 0 (BTint BI32 BUnsigned false), KETemp v (BTint BI32 BUnsigned false) => Some v
    | _, _, _, _ => None
    end in
  match nonempty_var with
  | None =>
      mk_dlist_state (dl_lists dls) (dl_aliases dls) (dl_raws dls) (dl_frees dls)
        (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
        (dl_num_alias dls) (dl_frames dls) ph'
  | Some nv =>
      let lists' :=
        map (fun e =>
          if existsb (fun '(v0, lid0, d0) => Z.eqb v0 nv && Z.eqb lid0 (dle_id e) && Z.eqb d0 0) (dl_num_vars dls)
          then mk_dl_list_entry (dle_id e) (dle_var e) (dle_off e) (dle_hi e) true
          else e) (dl_lists dls) in
      let aliases' :=
        map (fun a =>
          if existsb (fun '(v0, av0) => Z.eqb v0 nv && Z.eqb av0 (dla_var a)) (dl_num_alias dls)
          then mk_dl_list_alias (dla_var a) (dla_lids a) true
          else a) (dl_aliases dls) in
      mk_dlist_state lists' aliases' (dl_raws dls) (dl_frees dls)
        (dl_nodes dls) (dl_adj dls) (dl_idx_vars dls) (dl_num_vars dls)
        (dl_num_alias dls) (dl_frames dls) ph'
  end.

(* Allocation splitting for fresh CIAlloc blocks *)
Inductive dlist_alloc_part : Type :=
  | DAPFrame
  | DAPRawList (rid : Z)
  | DAPFreeItem (fid : Z).

Definition all_lids (dls : dlist_state) : list Z :=
  map dle_id (dl_lists dls) ++
  flat_map dla_lids (dl_aliases dls) ++
  flat_map dnv_lids (dl_nodes dls) ++
  map (fun '(l, _, _) => l) (dl_adj dls) ++
  map snd (dl_idx_vars dls) ++
  map (fun '(_, l, _) => l) (dl_num_vars dls) ++
  match dl_phase dls with
  | DPInsert l _ _ _ _ _ _ _ _ | DPRemove l _ _ _ _ _ _ _ _ => [l]
  | _ => nil
  end.

Definition all_rids (dls : dlist_state) : list Z :=
  map dre_id (dl_raws dls) ++
  match dl_phase dls with DPInit r _ _ _ _ => [r] | _ => nil end.

Definition all_fids (dls : dlist_state) : list Z :=
  map dfe_id (dl_frees dls) ++
  match dl_phase dls with DPInsert _ f _ _ _ _ _ _ _ => [f] | _ => nil end.

Definition dlist_alloc_plan_ok (dls : dlist_state) (byte_size : Z)
  (parts : list (Z * Z * dlist_alloc_part)) : bool :=
  let used_rids := all_rids dls ++ all_lids dls in
  let used_fids := all_fids dls in
  let fix check_list (prev_end : Z) (seen_r seen_f : list Z) (ps : list (Z * Z * dlist_alloc_part)) : bool :=
    match ps with
    | nil => true
    | (lo, hi, kind) :: rest =>
        Z.leb prev_end lo && Z.leb lo hi && Z.leb hi byte_size &&
        match kind with
        | DAPFrame => check_list hi seen_r seen_f rest
        | DAPRawList rid =>
            Z.eqb (hi - lo) list_hdr_size && Z.eqb (Z.modulo lo 8) 0 &&
            negb (z_in_list rid used_rids) && negb (z_in_list rid seen_r) &&
            check_list hi (rid :: seen_r) seen_f rest
        | DAPFreeItem fid =>
            Z.eqb (hi - lo) list_item_size && Z.eqb (Z.modulo lo 8) 0 &&
            negb (z_in_list fid used_fids) && negb (z_in_list fid seen_f) &&
            check_list hi seen_r (fid :: seen_f) rest
        end
    end in
  match dl_num_alias dls with nil => check_list 0 nil nil parts | _ => false end.

Definition dlist_transfer_alloc (dls : dlist_state) (var_id byte_size : Z)
  (parts : list (Z * Z * dlist_alloc_part)) : dlist_state :=
  let base := kill_dlist_var var_id dls in
  if Z.leb var_id 0 || negb (dlist_alloc_plan_ok base byte_size parts) then base
  else
    let new_raws :=
      flat_map (fun '(lo, _, k) =>
        match k with DAPRawList rid => [mk_dl_raw_entry rid var_id lo] | _ => nil end) parts in
    let new_frees :=
      flat_map (fun '(lo, _, k) =>
        match k with DAPFreeItem fid => [mk_dl_free_entry fid var_id lo] | _ => nil end) parts in
    let new_frames :=
      flat_map (fun '(lo, hi, k) =>
        match k with DAPFrame => [(var_id, lo, hi)] | _ => nil end) parts in
    mk_dlist_state (dl_lists base) (dl_aliases base) (new_raws ++ dl_raws base)
      (new_frees ++ dl_frees base) (dl_nodes base) (dl_adj base) (dl_idx_vars base)
      (dl_num_vars base) (dl_num_alias base) (new_frames ++ dl_frames base) (dl_phase base).

(* Entailment / lattice join ordering: dls1 <= dls2 *)
Definition subset_z (l1 l2 : list Z) : bool :=
  forallb (fun x => z_in_list x l2) l1.

Definition dlist_phase_le (p1 p2 : dlist_phase) : bool :=
  match p1, p2 with
  | DPNone, DPNone => true
  | DPInit r1 a1 b1 c1 d1, DPInit r2 a2 b2 c2 d2 =>
      Z.eqb r1 r2 && implb a2 a1 && implb b2 b1 && implb c2 c1 && implb d2 d1
  | DPInsert l1 f1 pv1 nv1 a1 b1 c1 d1 e1, DPInsert l2 f2 pv2 nv2 a2 b2 c2 d2 e2 =>
      Z.eqb l1 l2 && Z.eqb f1 f2 &&
      subset_z pv2 pv1 && subset_z nv2 nv1 &&
      implb a2 a1 && implb b2 b1 && Bool.eqb c1 c2 && Bool.eqb d1 d2 && Bool.eqb e1 e2
  | DPRemove l1 iv1 pv1 nv1 a1 b1 c1 d1 e1, DPRemove l2 iv2 pv2 nv2 a2 b2 c2 d2 e2 =>
      Z.eqb l1 l2 &&
      subset_z iv2 iv1 && subset_z pv2 pv1 && subset_z nv2 nv1 &&
      Bool.eqb a1 a2 && Bool.eqb b1 b2 && implb c2 c1 && implb d1 d2 && Bool.eqb e1 e2
  | _, _ => false
  end.

Definition dlist_state_le (d1 d2 : dlist_state) : bool :=
  dlist_phase_le (dl_phase d1) (dl_phase d2) &&
  forallb (fun e2 =>
    existsb (fun e1 =>
      Z.eqb (dle_id e1) (dle_id e2) && Z.eqb (dle_var e1) (dle_var e2) &&
      Z.eqb (dle_off e1) (dle_off e2) && Z.leb (dle_hi e1) (dle_hi e2) &&
      Z.leb (dle_hi e2) u32_max && implb (dle_nonempty e2) (dle_nonempty e1)) (dl_lists d1))
    (dl_lists d2) &&
  forallb (fun a2 =>
    existsb (fun a1 =>
      Z.eqb (dla_var a1) (dla_var a2) && subset_z (dla_lids a1) (dla_lids a2) &&
      implb (dla_nonempty a2) (dla_nonempty a1)) (dl_aliases d1))
    (dl_aliases d2) &&
  forallb (fun r2 =>
    existsb (fun r1 =>
      Z.eqb (dre_id r1) (dre_id r2) && Z.eqb (dre_var r1) (dre_var r2) &&
      Z.eqb (dre_off r1) (dre_off r2)) (dl_raws d1))
    (dl_raws d2) &&
  forallb (fun f2 =>
    existsb (fun f1 =>
      Z.eqb (dfe_id f1) (dfe_id f2) && Z.eqb (dfe_var f1) (dfe_var f2) &&
      Z.eqb (dfe_off f1) (dfe_off f2)) (dl_frees d1))
    (dl_frees d2) &&
  forallb (fun n2 =>
    existsb (fun n1 =>
      Z.eqb (dnv_var n1) (dnv_var n2) && subset_z (dnv_lids n1) (dnv_lids n2) &&
      implb (dnv_non_sent n2) (dnv_non_sent n1) &&
      (Z.eqb (dnv_alias_var n2) 0 || Z.eqb (dnv_alias_var n1) (dnv_alias_var n2))) (dl_nodes d1))
    (dl_nodes d2) &&
  forallb (fun '(l2, p2, n2) =>
    existsb (fun '(l1, p1, n1) => Z.eqb l1 l2 && Z.eqb p1 p2 && Z.eqb n1 n2) (dl_adj d1))
    (dl_adj d2) &&
  forallb (fun '(v2, l2) =>
    existsb (fun '(v1, l1) => Z.eqb v1 v2 && Z.eqb l1 l2) (dl_idx_vars d1))
    (dl_idx_vars d2) &&
  forallb (fun '(v2, l2, d_2) =>
    existsb (fun '(v1, l1, d_1) => Z.eqb v1 v2 && Z.eqb l1 l2 && Z.eqb d_1 d_2) (dl_num_vars d1))
    (dl_num_vars d2) &&
  forallb (fun '(v2, a2) =>
    existsb (fun '(v1, a1) => Z.eqb v1 v2 && Z.eqb a1 a2) (dl_num_alias d1))
    (dl_num_alias d2) &&
  forallb (fun '(v2, lo2, hi2) =>
    existsb (fun '(v1, lo1, hi1) => Z.eqb v1 v2 && Z.leb lo1 lo2 && Z.leb hi2 hi1 && Z.leb lo2 hi2) (dl_frames d1))
    (dl_frames d2).
