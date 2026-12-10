(* Part D: direct OCaml API probe against live Frama-C 35.0~~dev kernel and Eva
   libraries (Int_set, Ival, Base, Cvalue.V, Eva__Alarmset).
   Compiled as a .cmxs against frama-c.kernel and frama-c-eva.core and loaded via:
     frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe_upstream.cmxs
   Environment: DIFF_UPSTREAM_OUT (output JSON path). *)

open Frama_c_kernel

let run () =
  let out_path =
    try Sys.getenv "DIFF_UPSTREAM_OUT"
    with Not_found -> "partd_upstream.json"
  in
  let checks = ref 0 in
  let failures = ref [] in
  let check name cond =
    incr checks;
    if not cond then failures := name :: !failures
  in

  (* 1. Int_set algebraic & conversion probes (Area 1a) *)
  let s_a = Int_set.inject_list [ Z.of_int (-4); Z.zero; Z.of_int 8 ] in
  let s_b = Int_set.inject_list [ Z.zero; Z.of_int 4; Z.of_int 8 ] in
  (match Int_set.join s_a s_b with
   | `Set s_u ->
     check "int_set_join_subset_l" (Int_set.is_included s_a s_u);
     check "int_set_join_subset_r" (Int_set.is_included s_b s_u);
     check "int_set_join_card" (Int_set.cardinal s_u = 4)
   | `Top (mn, mx, _modu) ->
     check "int_set_join_top_min" (Z.leq mn (Int_set.min s_a));
     check "int_set_join_top_max" (Z.geq mx (Int_set.max s_b));
     check "int_set_join_card" true);
  (match Int_set.narrow s_a s_b with
   | `Value s_i ->
     check "int_set_narrow_subset_l" (Int_set.is_included s_i s_a);
     check "int_set_narrow_subset_r" (Int_set.is_included s_i s_b);
     check "int_set_mem_zero" (Int_set.mem Z.zero s_i);
     check "int_set_not_mem_4" (not (Int_set.mem (Z.of_int 4) s_i))
   | `Bottom ->
     check "int_set_narrow_non_bottom" false);
  check "int_set_min_a" (Z.equal (Int_set.min s_a) (Z.of_int (-4)));
  check "int_set_max_a" (Z.equal (Int_set.max s_a) (Z.of_int 8));

  (* 2. Ival & Cvalue.V garbled-mix / pointer / absolute-address probes (Area 1a) *)
  let iv_0_8 = Ival.inject_range (Some Z.zero) (Some (Z.of_int 8)) in
  let iv_4_12 = Ival.inject_range (Some (Z.of_int 4)) (Some (Z.of_int 12)) in
  let iv_j = Ival.join iv_0_8 iv_4_12 in
  let iv_n = Ival.narrow iv_0_8 iv_4_12 in
  check "ival_join_sound_l" (Ival.is_included iv_0_8 iv_j);
  check "ival_join_sound_r" (Ival.is_included iv_4_12 iv_j);
  check "ival_narrow_sound_l" (Ival.is_included iv_n iv_0_8);
  check "ival_narrow_sound_r" (Ival.is_included iv_n iv_4_12);

  let vi_x = Cil.makeGlobalVar "evagap_probe_x" Cil_const.intType in
  let vi_y = Cil.makeGlobalVar "evagap_probe_y" Cil_const.intType in
  let bx = Base.of_varinfo vi_x in
  let by = Base.of_varinfo vi_y in
  let px = Cvalue.V.inject bx iv_0_8 in
  let py = Cvalue.V.inject by iv_4_12 in
  let pjoin = Cvalue.V.join px py in
  check "cvalue_ptr_join_l" (Cvalue.V.is_included px pjoin);
  check "cvalue_ptr_join_r" (Cvalue.V.is_included py pjoin);
  let gm = Cvalue.V.inject_top_origin Origin.unknown (Base.Hptset.of_list [ bx; by ]) in
  check "cvalue_gm_is_gm" (match gm with Cvalue.V.Top _ -> true | Cvalue.V.Map _ -> false);
  check "cvalue_gm_contains_px" (Cvalue.V.is_included px gm);
  check "cvalue_gm_contains_py" (Cvalue.V.is_included py gm);
  check "cvalue_top_contains_gm" (Cvalue.V.is_included gm Cvalue.V.top);

  (* 3. Bitwise operator soundness probes on Ival (Area 1a) *)
  let b1 = Ival.inject_singleton (Z.of_int 0x35) in
  let b2 = Ival.inject_singleton (Z.of_int 0x0f) in
  let band = Ival.bitwise_and b1 b2 in
  let bor = Ival.bitwise_or b1 b2 in
  let bxor = Ival.bitwise_xor b1 b2 in
  check "ival_band_exact" (Ival.equal band (Ival.inject_singleton (Z.of_int 0x05)));
  check "ival_bor_exact" (Ival.equal bor (Ival.inject_singleton (Z.of_int 0x3f)));
  check "ival_bxor_exact" (Ival.equal bxor (Ival.inject_singleton (Z.of_int 0x3a)));

  (* 4. Alarmset none/all soundness probes (Area 4b adapter invariant) *)
  let lx = Cil.var vi_x in
  let a_dang = Alarms.Dangling lx in
  let s_none = Eva__Alarmset.none in
  let s_all = Eva__Alarmset.all in
  check "alarmset_none_true" (Eva__Alarmset.find a_dang s_none = Eva__Alarmset.True);
  check "alarmset_all_unknown" (Eva__Alarmset.find a_dang s_all = Eva__Alarmset.Unknown);
  let s_u = Eva__Alarmset.union s_none s_all in
  check "alarmset_union_unknown" (Eva__Alarmset.find a_dang s_u = Eva__Alarmset.Unknown);

  let fails = List.rev !failures in
  let passed = fails = [] in
  let fc_ver =
    try Sys.getenv "DIFF_FRAMAC_VERSION"
    with Not_found -> "35.0~~dev (Bromine)"
  in
  let json =
    `Assoc
      [ ("passed", `Bool passed)
      ; ("checks", `Int !checks)
      ; ("failures", `List (List.map (fun s -> `String s) fails))
      ; ("framac_version", `String fc_ver)
      ]
  in
  Yojson.Safe.to_file out_path json;
  Printf.printf "[diff-D] direct Frama-C Eva/Abstract_interp probe: %d checks, %d failures.\n%!"
    !checks (List.length fails)

let () = Boot.Main.extend run
