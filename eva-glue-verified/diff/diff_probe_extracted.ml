(* Native harness over the extracted EvaGlue_core (eva_glue_core_rocq.ml).

   Mode "partd": the Part D enumeration of diff_probe_upstream.ml, run on the
   extracted Alarmset model (same alarms, same sets, same order, same output
   format). Alarm ids: pd_x = 1, pd_y = 2. combine is reported as "X" when
   the merge it performs is inconsistent (merge true status_inter = None),
   the case where upstream Alarmset.combine raises a fatal error; the model's
   api_combine then answers all (documented precondition: both maps come from
   the same state).

   Mode "replay" (Part E): every api_* value of eva_glue_core_rocq.mli is
   called on hand-computed cases whose expected results were derived from the
   Rocq definitions and from the upstream OCaml they model (alarmset.ml,
   evaluation.ml, equality_domain.ml, domain_product.ml, parameters.ml,
   kernel.ml, the drop-in adapters), never from running the extracted code.
   Each check records the api_* names it exercises; the driver compares that
   list with the .mli. Exit code 0 iff every check holds; the intentional
   mutants (diff_driver.py mutants) must make this mode fail. *)

module BigZ = Z
open Eva_glue_core_rocq

let z = BigZ.of_int
let st = function STrue -> "T" | SFalse -> "F" | SUnknown -> "U"

(* ------------------------------------------------------------------ *)
(* Part D, model side                                                  *)
(* ------------------------------------------------------------------ *)

let partd out =
  let alarms = [| api_dangling (z 1); api_uninit (z 1); api_dangling (z 2); api_uninit (z 2) |] in
  let statuses = [| STrue; SFalse; SUnknown |] in
  let sets = ref [] in
  List.iter
    (fun base ->
      for c0 = 0 to 3 do
        for c1 = 0 to 3 do
          for c2 = 0 to 3 do
            let s = ref base in
            List.iteri (fun k c -> if c > 0 then s := api_set alarms.(k) statuses.(c - 1) !s) [ c0; c1; c2 ];
            sets := !s :: !sets
          done
        done
      done)
    [ api_none; api_all ];
  Array.iter (fun a -> Array.iter (fun s -> sets := api_singleton s a :: !sets) statuses) alarms;
  let sets = Array.of_list (List.rev !sets) in
  let show s =
    String.concat "" (Array.to_list (Array.map (fun a -> st (api_find a s)) alarms))
    ^ " " ^ if api_is_empty s then "1" else "0"
  in
  let oc = open_out out in
  let w = api_kernel_defaults in
  List.iter
    (fun (n, b) -> Printf.fprintf oc "K %s %b\n" n b)
    [ "signed_overflow", w.w_signed_overflow; "unsigned_overflow", w.w_unsigned_overflow;
      "signed_downcast", w.w_signed_downcast; "unsigned_downcast", w.w_unsigned_downcast;
      "pointer_downcast", w.w_pointer_downcast; "left_shift_negative", w.w_left_shift_negative;
      "right_shift_negative", w.w_right_shift_negative; "invalid_pointer", w.w_invalid_pointer;
      "invalid_bool", w.w_invalid_bool ];
  Printf.fprintf oc "K special_float %s\n" (BigZ.to_string w.w_special_float);
  Array.iter
    (fun x ->
      Array.iter
        (fun y ->
          Printf.fprintf oc "J %s%s %s\n" (st x) (st y) (st (api_status_join x y));
          Printf.fprintf oc "N %s%s %s\n" (st x) (st y)
            (match api_status_inter x y with Some v -> st v | None -> "X"))
        statuses)
    statuses;
  let n = Array.length sets in
  Array.iteri (fun i s -> Printf.fprintf oc "S %d %s\n" i (show s)) sets;
  let combine_model = Buffer.create 4096 in
  for i = 0 to n - 1 do
    for j = 0 to n - 1 do
      let s1 = sets.(i) and s2 = sets.(j) in
      Printf.fprintf oc "U %d %d %s\n" i j (show (api_union s1 s2));
      Printf.fprintf oc "I %d %d %s\n" i j (match api_inter s1 s2 with Some r -> show r | None -> "X");
      (match merge true status_inter s1 s2 with
       | Some _ -> Printf.fprintf oc "C %d %d %s\n" i j (show (api_combine s1 s2))
       | None ->
         Printf.fprintf oc "C %d %d X\n" i j;
         Buffer.add_string combine_model (Printf.sprintf "%d %d %s\n" i j (show (api_combine s1 s2))))
    done
  done;
  close_out oc;
  let oc3 = open_out (out ^ ".precision") in
  let dname (d : domset) =
    String.concat ","
      (List.filter_map (fun (b, n) -> if b then Some n else None)
         [ d.d_cvalue, "cvalue"; d.d_symlocs, "symbolic-locations"; d.d_equality, "equality";
           d.d_gauges, "gauges"; d.d_octagon, "octagon" ]) in
  for p = 0 to 11 do
    Printf.fprintf oc3 "P %d %s %s\n" p (BigZ.to_string (api_slevel_of_precision (z p)))
      (dname (api_precision_domains (z p)))
  done;
  close_out oc3;
  let oc2 = open_out (out ^ ".combine_inconsistent") in
  Buffer.output_buffer oc2 combine_model;
  close_out oc2;
  Printf.printf "[diff-D] extracted Alarmset probed: %d sets, %d pairs\n" n (n * n)

(* ------------------------------------------------------------------ *)
(* Part E: replay                                                      *)
(* ------------------------------------------------------------------ *)

let checks = ref 0
let failures = ref []
let used = Hashtbl.create 64

let check names label b =
  incr checks;
  List.iter (fun n -> Hashtbl.replace used n ()) names;
  if not b then failures := label :: !failures

let zeq a b = BigZ.equal a b
let ( =~ ) a b = a = b

let replay () =
  let d2 = api_dangling (z 2) and u2 = api_uninit (z 2) and d3 = api_dangling (z 3) in
  let f a s = api_find a s in
  let a_ = [ "api_find" ] in
  (* Alarm constructors (alarms.mli: Dangling / Uninitialized of lval). *)
  check [ "api_dangling"; "api_uninit" ] "alarm constructors"
    (d2 =~ { a_kind = KDangling; a_id = z 2 } && u2 =~ { a_kind = KUninit; a_id = z 2 });
  (* none = Just M.empty, all = AllBut M.empty (alarmset.ml:62-63). *)
  check ("api_none" :: "api_all" :: "api_is_empty" :: a_) "none/all"
    (f d2 api_none = STrue && f d2 api_all = SUnknown && api_is_empty api_none && not (api_is_empty api_all));
  (* set: Just drops True, AllBut drops Unknown (alarmset.ml:73-81). *)
  let s1 = api_set d2 SUnknown api_none in
  check ("api_set" :: "api_is_empty" :: a_) "set Unknown on none"
    (f d2 s1 = SUnknown && f u2 s1 = STrue && f d3 s1 = STrue && not (api_is_empty s1));
  check [ "api_set"; "api_is_empty" ] "set True on none is none" (api_is_empty (api_set d2 STrue api_none));
  let t2 = api_set d2 STrue api_all in
  check ("api_set" :: a_) "set True on all" (f d2 t2 = STrue && f d3 t2 = SUnknown && not (api_is_empty t2));
  check [ "api_set"; "api_all" ] "set Unknown on all is all" (api_set d2 SUnknown api_all =~ api_all);
  (* singleton ?status (alarmset.ml:70-71): True gives none. *)
  check [ "api_singleton"; "api_is_empty" ] "singleton True" (api_is_empty (api_singleton STrue d2));
  check ("api_singleton" :: a_) "singleton False/Unknown"
    (f d2 (api_singleton SFalse d2) = SFalse && f d2 (api_singleton SUnknown d2) = SUnknown
     && f d3 (api_singleton SUnknown d2) = STrue);
  (* Status.join / Status.inter (alarmset.ml:32-44), all nine pairs. *)
  let all3 = [ STrue; SFalse; SUnknown ] in
  let join_exp a b = match a, b with
    | STrue, STrue -> STrue | SFalse, SFalse -> SFalse | _ -> SUnknown in
  let inter_exp a b = match a, b with
    | SUnknown, y -> Some y | x, SUnknown -> Some x
    | STrue, STrue -> Some STrue | SFalse, SFalse -> Some SFalse | _ -> None in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          check [ "api_status_join" ] ("join " ^ st a ^ st b) (api_status_join a b = join_exp a b);
          check [ "api_status_inter" ] ("inter " ^ st a ^ st b) (api_status_inter a b = inter_exp a b))
        all3)
    all3;
  (* union (merge ~combine:false Status.join). *)
  check ("api_union" :: a_) "union s1 none" (f d2 (api_union s1 api_none) = SUnknown);
  let fd2 = api_singleton SFalse d2 in
  check ("api_union" :: a_) "union F F" (f d2 (api_union fd2 fd2) = SFalse);
  check ("api_union" :: "api_is_empty" :: a_) "union none all"
    (f d2 (api_union api_none api_all) = SUnknown && not (api_is_empty (api_union api_none api_all)));
  let ab_f = api_set d2 SFalse api_all in
  check ("api_union" :: a_) "union Just F / AllBut F"
    (f d2 (api_union fd2 ab_f) = SFalse && f d3 (api_union fd2 ab_f) = SUnknown);
  (* inter (merge ~combine:false intersect, Inconsistent). *)
  check ("api_inter" :: "api_is_empty" :: a_) "inter s1 none"
    (match api_inter s1 api_none with Some r -> f d2 r = STrue && api_is_empty r | None -> false);
  check ("api_inter" :: a_) "inter s1 all"
    (match api_inter s1 api_all with Some r -> f d2 r = SUnknown | None -> false);
  check [ "api_inter" ] "inter F none inconsistent" (api_inter fd2 api_none = None);
  check [ "api_inter" ] "inter AllBut T / Just F inconsistent" (api_inter t2 fd2 = None);
  check ("api_inter" :: a_) "inter all all"
    (match api_inter api_all api_all with Some r -> f d2 r = SUnknown | None -> false);
  (* combine (merge ~combine:true): one-sided entries kept verbatim. *)
  check ("api_combine" :: "api_is_empty" :: a_) "combine none all"
    (let r = api_combine api_none api_all in f d2 r = STrue && api_is_empty r);
  let t3 = api_set d3 STrue api_all in
  check ("api_combine" :: "api_is_empty" :: a_) "combine keeps one-sided True verbatim"
    (let r = api_combine fd2 t3 in
     f d2 r = SFalse && f d3 r = STrue && f u2 r = STrue && not (api_is_empty r));
  check ("api_combine" :: a_) "combine none / AllBut F (no default used)"
    (let r = api_combine api_none ab_f in f d2 r = SFalse && f d3 r = STrue);
  check ("api_combine" :: a_) "combine inconsistent answers all"
    (let r = api_combine fd2 t2 in f d2 r = SUnknown && f d3 r = SUnknown);
  (* domain_product.ml:59-61. *)
  check ("api_product_alarms" :: a_) "product consistent"
    (match api_product_alarms s1 api_all with (true, r) -> f d2 r = SUnknown | _ -> false);
  check [ "api_product_alarms"; "api_is_empty" ] "product inconsistent is (Bottom, none)"
    (match api_product_alarms fd2 api_none with (false, r) -> api_is_empty r | _ -> false);
  (* evaluation.ml close_dereference_alarms: keep only Dangling/Uninit of lv, closed. *)
  check ("api_close_deref" :: a_) "close_deref all"
    (let r = api_close_deref (z 2) api_all in f d2 r = SUnknown && f u2 r = SUnknown && f d3 r = STrue);
  check ("api_close_deref" :: a_) "close_deref AllBut [d2:T]"
    (let r = api_close_deref (z 2) t2 in f d2 r = STrue && f u2 r = SUnknown && f d3 r = STrue);
  (* indeterminate_copy: flags from the statuses, both alarms set to True. *)
  check ("api_copy_flags" :: a_) "copy flags on all"
    (match api_copy_flags (z 2) api_all with
     | (false, true), r -> f d2 r = STrue && f u2 r = STrue && f d3 r = SUnknown
     | _ -> false);
  check [ "api_copy_flags"; "api_is_empty" ] "copy flags on none"
    (match api_copy_flags (z 2) api_none with (true, false), r -> api_is_empty r | _ -> false);
  (* Eval monad emission. *)
  check ("api_emitted_expr" :: a_) "emitted_expr none absorbs"
    (match api_emitted_expr s1 [ api_all; api_none ] with (true, r) -> f d2 r = STrue | _ -> false);
  check [ "api_emitted_expr" ] "emitted_expr inconsistent"
    (match api_emitted_expr s1 [ fd2; api_none ] with (false, _) -> true | _ -> false);
  check ("api_emitted_expr" :: a_) "emitted_expr F kept"
    (match api_emitted_expr fd2 [ api_all ] with (true, r) -> f d2 r = SFalse | _ -> false);
  check ("api_emitted_lval" :: a_) "emitted_lval"
    (match api_emitted_lval (z 2) api_none [ s1; api_all ] with (true, r) -> f d2 r = SUnknown | _ -> false);
  check [ "api_emitted_lval" ] "emitted_lval inconsistent"
    (match api_emitted_lval (z 2) api_none [ fd2; api_none ] with (false, _) -> true | _ -> false);
  (* Concrete model (EvaEqualityCoop.v), witness 1 shape. *)
  let s0 = [ { cvars = []; clive = [ z 100; z 200 ] } ] in
  check [ "api_exec_c" ] "exec SAddr"
    (api_exec_c (SAddr (z 1, z 100)) s0 =~ [ { cvars = [ (z 1, CPtr (z 100)) ]; clive = [ z 100; z 200 ] } ]);
  let prog = [ SNondetAddr (z 1, z 200, z 100); SCopy (z 2, z 1); SFreeUnless (z 1, z 100) ] in
  let sts = api_run_c prog s0 in
  let st1 = { cvars = [ (z 2, CPtr (z 200)); (z 1, CPtr (z 200)) ]; clive = [ z 100 ] } in
  let st2 = { cvars = [ (z 2, CPtr (z 100)); (z 1, CPtr (z 100)) ]; clive = [ z 100; z 200 ] } in
  check [ "api_run_c" ] "run_c witness 1" (sts =~ [ st1; st2 ]);
  check [ "api_exec_c" ] "exec SFreeMaybe"
    (api_exec_c (SFreeMaybe (z 1)) [ st2 ]
     =~ [ st2; { st2 with clive = [ z 200 ] } ]);
  check [ "api_exec_c" ] "exec SLeave"
    (api_exec_c (SLeave (z 20)) [ { cvars = [ (z 1, CPtr (z 20)) ]; clive = [ z 20; z 10 ] } ]
     =~ [ { cvars = [ (z 1, CPtr (z 20)) ]; clive = [ z 10 ] } ]
     && api_exec_c (SLeave (z 1)) [ { cvars = [ (z 1, CPtr (z 20)) ]; clive = [ z 20 ] } ]
        =~ [ { cvars = []; clive = [ z 20 ] } ]);
  check [ "api_dangb" ] "dangb"
    (api_dangb st1 (z 2) && not (api_dangb st2 (z 2)) && not (api_dangb st1 (z 7))
     && not (api_dangb { cvars = [ (z 5, CInt (z 3)) ]; clive = [] } (z 5)));
  check [ "api_cv_status" ] "cv_status"
    (api_cv_status sts (z 2) = SUnknown && api_cv_status [ st2 ] (z 2) = STrue
     && api_cv_status [ st1 ] (z 2) = SFalse);
  let eq = api_run_eq prog [] in
  check [ "api_run_eq" ] "run_eq witness 1" (eq =~ [ (z 2, z 1) ]);
  check [ "api_run_eq" ] "run_eq kills overwritten"
    (api_run_eq [ SCopy (z 2, z 1); SAddr (z 1, z 5) ] [] = []
     && api_run_eq [ SCopy (z 3, z 3) ] [] = []
     && api_run_eq [ SCopy (z 2, z 1); SCopy (z 2, z 3) ] [] =~ [ (z 2, z 3) ]);
  check [ "api_in_class"; "api_run_eq" ] "in_class"
    (api_in_class eq (z 2) && api_in_class eq (z 1) && not (api_in_class eq (z 3))
     && not (api_in_class (api_run_eq [ SCopy (z 2, z 1); SCopy (z 2, z 3) ] []) (z 1)));
  check [ "api_eq_coop"; "api_eq_coop_upstream" ] "coop_eval"
    (api_eq_coop eq (z 2) =~ api_all && api_eq_coop_upstream eq (z 2) =~ api_none
     && api_eq_coop_upstream eq (z 3) =~ api_all && api_eq_coop [] (z 3) =~ api_all);
  check ("api_read_alarms" :: a_) "#198 verified keeps Unknown"
    (match api_read_alarms sts eq (z 2) with (true, r) -> f d2 r = SUnknown | _ -> false);
  check ("api_read_alarms_upstream" :: a_) "#198 upstream erases"
    (match api_read_alarms_upstream sts eq (z 2) with (true, r) -> f d2 r = STrue | _ -> false);
  check [ "api_read_alarms_upstream" ] "always dangling: upstream silent Bottom"
    (match api_read_alarms_upstream [ st1 ] eq (z 2) with (false, _) -> true | _ -> false);
  check ("api_read_alarms" :: a_) "always dangling: verified False"
    (match api_read_alarms [ st1 ] eq (z 2) with (true, r) -> f d2 r = SFalse | _ -> false);
  check ("api_read_alarms" :: a_) "not in class: no alarm on a live pointer"
    (match api_read_alarms [ st2 ] [] (z 2) with (true, r) -> f d2 r = STrue | _ -> false);
  (* Kernel -warn-* defaults (kernel.ml) and kind_enabled. *)
  let w = api_kernel_defaults in
  check [ "api_kernel_defaults" ] "kernel defaults"
    (w.w_signed_overflow && not w.w_unsigned_overflow && not w.w_signed_downcast
     && not w.w_unsigned_downcast && w.w_pointer_downcast && w.w_left_shift_negative
     && not w.w_right_shift_negative && not w.w_invalid_pointer && w.w_invalid_bool
     && zeq w.w_special_float (z 2));
  let en = api_kind_enabled w in
  check [ "api_kind_enabled" ] "kind_enabled defaults"
    (en KSignedOverflow && not (en KUnsignedOverflow) && not (en KSignedDowncast)
     && not (en KUnsignedDowncast) && en KPtrDowncast && en KSpecialFloat && not (en KInvalidPointer)
     && en KInvalidBool && en KDangling && en KUninit && en KShift && en KDivZero);
  check [ "api_kind_enabled" ] "special float none"
    (not (api_kind_enabled { w with w_special_float = z 0 } KSpecialFloat)
     && api_kind_enabled { w with w_unsigned_overflow = true } KUnsignedOverflow);
  (* parameters.ml:1404-1410 (domains n) and the slevel_power literal. *)
  List.iter
    (fun n ->
      let d = api_precision_domains (z n) in
      check [ "api_precision_domains" ] (Printf.sprintf "domains %d" n)
        (d.d_cvalue && d.d_symlocs = (n >= 1) && d.d_equality = (n >= 2) && d.d_gauges = (n >= 3)
         && d.d_octagon = (n >= 5)))
    [ -1; 0; 1; 2; 3; 4; 5; 6; 11 ];
  let slevel = [| 0; 10; 20; 35; 60; 100; 160; 250; 500; 1000; 2000; 5000 |] in
  Array.iteri
    (fun n v ->
      check [ "api_slevel_of_precision" ] (Printf.sprintf "slevel %d" n)
        (zeq (api_slevel_of_precision (z n)) (z v)))
    slevel;
  check [ "api_slevel_of_precision" ] "slevel out of range"
    (zeq (api_slevel_of_precision (z (-1))) (z 0) && zeq (api_slevel_of_precision (z 12)) (z 0));
  (* #216: parameters.ml:1369-1392 (set / is_unchanged). *)
  let o0 = { o_val = z 0; o_is_set = false; o_prev = None } in
  let o1 = api_prec_set_upstream false (z 10) o0 in
  check [ "api_prec_set_upstream" ] "upstream precision sets"
    (o1 =~ { o_val = z 10; o_is_set = true; o_prev = Some (z 10) });
  let o2 = api_user_set_upstream (z 10) o1 in
  check [ "api_user_set_upstream" ] "upstream user set keeps prev"
    (o2 =~ { o_val = z 10; o_is_set = true; o_prev = Some (z 10) });
  check [ "api_prec_set_upstream" ] "#216 upstream overrides the user's 10"
    (zeq (api_prec_set_upstream false (z 35) o2).o_val (z 35));
  check [ "api_prec_set_upstream"; "api_user_set_upstream" ] "#216 upstream control (user 12 kept)"
    (zeq (api_prec_set_upstream false (z 35) (api_user_set_upstream (z 12) o1)).o_val (z 12));
  check [ "api_prec_set_upstream" ] "upstream clear"
    (api_prec_set_upstream true (z 35) o0 =~ { o_val = z 0; o_is_set = false; o_prev = None });
  let v0 = { v_val = z 0; v_is_set = false; v_owned = false } in
  let v1 = api_prec_set false (z 10) v0 in
  check [ "api_prec_set" ] "verified precision sets and owns" (v1 =~ { v_val = z 10; v_is_set = true; v_owned = true });
  let v2 = api_user_set (z 10) v1 in
  check [ "api_user_set" ] "verified user set disowns" (v2 =~ { v_val = z 10; v_is_set = true; v_owned = false });
  check [ "api_prec_set" ] "#216 verified keeps the user's 10" (api_prec_set false (z 35) v2 =~ v2);
  check [ "api_prec_set" ] "verified overrides its own value"
    (api_prec_set false (z 35) v1 =~ { v_val = z 35; v_is_set = true; v_owned = true }
     && api_prec_set true (z 35) v1 =~ { v_val = z 0; v_is_set = false; v_owned = false });
  (* #217: alarmset.ml:296-297. *)
  check [ "api_lhs_shift_msg"; "api_lhs_shift_msg_upstream" ] "#217"
    (api_lhs_shift_msg ShRight = Some ShRight && api_lhs_shift_msg ShLeft = Some ShLeft
     && api_lhs_shift_msg_upstream ShRight = Some ShLeft && api_lhs_shift_msg_upstream ShLeft = Some ShLeft);
  (* #218: parameters.ml:210-211. *)
  check [ "api_help_refers"; "api_help_refers_upstream"; "api_registered" ] "#218"
    (api_help_refers OEqualityThroughCallsFunction = [ OEqualityThroughCalls ]
     && api_help_refers OEqualityThroughCalls = [] && api_help_refers OEqualityCall = []
     && api_help_refers_upstream OEqualityThroughCallsFunction = [ OEqualityCall ]
     && api_registered OEqualityThroughCalls && api_registered OEqualityThroughCallsFunction
     && not (api_registered OEqualityCall));
  (* Drop-in adapter boundary (DropinAdapters.v). *)
  check [ "api_view_of_bits" ] "view_of_bits"
    (api_view_of_bits BTopAll = VTopAll
     && api_view_of_bits (BTopSet [ z 1; z 2 ]) =~ VTopBases [ z 1; z 2 ]
     && api_view_of_bits (BMap [ (z 7, OItv (z 0, z 31)); (z 8, OSet [ z 0; z 32 ]); (z 9, OTop) ])
        =~ VMap [ (z 7, None); (z 8, Some [ z 0; z 32 ]); (z 9, None) ]);
  check [ "api_empty_itab" ] "empty itab" (api_empty_itab =~ { it_map = []; it_next = z 1 });
  let i1, t1 = api_intern (z 5) api_empty_itab in
  let i2, t2' = api_intern (z 9) t1 in
  let i3, t3' = api_intern (z 5) t2' in
  let i0, t0' = api_intern (z 0) t2' in
  check [ "api_intern" ] "intern"
    (zeq i1 (z 1) && t1 =~ { it_map = [ (z 5, z 1) ]; it_next = z 2 } && zeq i2 (z 2)
     && zeq i3 (z 1) && t3' =~ t2' && zeq i0 (z 0) && t0' =~ t2');
  check [ "api_byte_itv" ] "byte_itv floor"
    (api_byte_itv (z 3) (z 17) =~ (z 0, z 2) && api_byte_itv (z (-1)) (z 7) =~ (z (-1), z 0)
     && api_byte_itv (z 8) (z 15) =~ (z 1, z 1) && api_byte_itv (z (-9)) (z (-1)) =~ (z (-2), z (-1)));
  check [ "api_over"; "api_under" ] "over/under"
    (api_over None = ZTop && api_over (Some ZBot) = ZBot && api_under None = ZBot
     && api_under (Some ZTop) = ZTop);
  let vi = { vi_size = z 32; vi_typ = z 4; vi_tracked = true; vi_volatile = false } in
  let env v b = if BigZ.equal b (z 1) then Some v else None in
  let cb = api_covers_base in
  check [ "api_covers_base" ] "covers_base"
    (cb (env vi) (z 1) (z 4) (Some [ z 0 ]) (z 32)
     && not (cb (env vi) (z 1) (z 4) None (z 32))
     && not (cb (env vi) (z 1) (z 4) (Some [ z 0; z 8 ]) (z 32))
     && not (cb (env vi) (z 1) (z 4) (Some [ z 8 ]) (z 32))
     && not (cb (env vi) (z 1) (z 4) (Some []) (z 32))
     && not (cb (env { vi with vi_volatile = true }) (z 1) (z 4) (Some [ z 0 ]) (z 32))
     && not (cb (env { vi with vi_tracked = false }) (z 1) (z 4) (Some [ z 0 ]) (z 32))
     && not (cb (env vi) (z 1) (z 5) (Some [ z 0 ]) (z 32))
     && not (cb (env vi) (z 1) (z 4) (Some [ z 0 ]) (z 16))
     && not (cb (env vi) (z 2) (z 4) (Some [ z 0 ]) (z 32)));
  check [ "api_hull" ] "hull"
    (api_hull [] = None && api_hull [ z 3 ] =~ Some (z 3, z 3) && api_hull [ z (-6); z 6 ] =~ Some (z (-6), z 6)
     && api_hull [ z 5; z (-2); z 9; z 0 ] =~ Some (z (-2), z 9));
  let ni = { n_min = Some (z 1); n_max = None; n_rem = z 3; n_modu = z 8 } in
  check [ "api_int_itv_to_core"; "api_int_itv_of_core" ] "int_itv"
    (api_int_itv_to_core ni =~ { c_min = Some (z 1); c_max = None; c_rem = z 3; c_modu = z 8 }
     && api_int_itv_of_core (api_int_itv_to_core ni) =~ ni);
  check [ "api_fval_to"; "api_fval_of" ] "fval"
    (api_fval_to (NItv (z 1, z 2, true)) =~ FItv (z 1, z 2, true) && api_fval_to NNaN = FNaN
     && api_fval_of (FItv (z (-4), z 7, false)) =~ NItv (z (-4), z 7, false) && api_fval_of FNaN = NNaN);
  check [ "api_stub_mode" ] "stub restores the caller's mode"
    (api_stub_mode RUP RNE = RNE && api_stub_mode RTZ RDN = RDN && api_stub_mode RNE RUP = RUP);
  let names = Hashtbl.fold (fun k () acc -> k :: acc) used [] |> List.sort compare in
  List.iter (fun n -> Printf.printf "[diff-E] USED %s\n" n) names;
  List.iter (fun l -> Printf.printf "[diff-E] FAIL %s\n" l) (List.rev !failures);
  Printf.printf "[diff-E] checks=%d failures=%d\n" !checks (List.length !failures);
  if !failures <> [] then exit 1

let () =
  match Sys.argv with
  | [| _; "partd"; out |] -> partd out
  | [| _; "replay" |] -> replay ()
  | _ -> prerr_endline "usage: diff_probe_extracted (partd <out> | replay)"; exit 2
