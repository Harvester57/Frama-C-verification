(* Smoke test of the extracted WP_BACKEND_CORE interface (verify.sh gate 5):
   every defect #299-#310 on its reproducer (upstream against fixed), all 47
   exported api_* operations, and adversarial edge-case regressions. *)
module BigZ = Z
open Wp_backend_core_rocq

let z = BigZ.of_int
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let am_of vars preds = { am_vars = vars; am_funs = []; am_preds = preds; am_arrays = [] }

let () =
  (* 1. #299 nested step: rewrite / absurd / contrapose *)
  let c = FLt (TCst (z 0), TVar 0) in
  let sq_rw =
    (SCons (SBranch (c, SCons (SHave (FEq (TVar 1, TVar 2)), SNil), SNil), SNil),
     FEq (TVar 1, TVar 2)) in
  let am = am_of [ (1, z 6); (2, z 7) ] [] in
  check "refutes" (api_refutes [] am sq_rw);
  check "rewrite fixed refuses nested" (api_tac_rewrite true 1 sq_rw = None);
  check "rewrite upstream unsound"
    (not (api_local_check [] am sq_rw (api_tac_rewrite_upstream true 1 sq_rw)));
  let sq_top = (SCons (SHave (FEq (TVar 1, TVar 2)), SNil), FEq (TVar 1, TVar 2)) in
  check "rewrite fixed top" (api_tac_rewrite true 0 sq_top <> None);
  check "rewrite agrees top" (api_tac_rewrite true 0 sq_top = api_tac_rewrite_upstream true 0 sq_top);
  let hs_ab n =
    SCons (SHave (FLt (TCst (z 5), TVar 1)), SCons (SBranch (c, SCons (n, SNil), SNil), SNil)) in
  let sq_ab = (hs_ab (SHave (FLe (TVar 1, TCst (z 5)))), FFalse) in
  check "absurd fixed refuses" (api_tac_absurd 2 sq_ab = None);
  check "absurd upstream unsound" (not (api_local_check [] am sq_ab (api_tac_absurd_upstream 2 sq_ab)));
  check "contrapose fixed refuses" (api_tac_contrapose 2 sq_ab = None);
  check "contrapose upstream unsound"
    (not (api_local_check [] am sq_ab (api_tac_contrapose_upstream 2 sq_ab)));
  (* 2. #300 split on forall x. (c ? p : q) *)
  let sp_c = FLt (TVar 0, TCst (z 0)) in
  let sq_split =
    (SCons (SHave (FAll (0, FIf (sp_c, FTrue, FPred (0, TVar 0)))), SNil), FPred (0, TCst (z 1))) in
  let dom = [ z (-1); z 1 ] in
  let am0 = am_of [] [] in
  check "split upstream loses"
    (match api_tac_split_forall_if_upstream 0 sq_split with
     | Some [ s ] -> api_refutes dom am0 s && not (api_refutes dom am0 sq_split)
     | _ -> false);
  check "split fixed keeps"
    (match api_tac_split_forall_if 0 sq_split with
     | Some [ s ] -> not (api_refutes dom am0 s)
     | _ -> false);
  (* 3. #301 overloads + unregistered symbol regression *)
  let db = [ ("f", 0); ("f", 1); ("f_1_", 2) ] in
  check "overload upstream collides" (api_why3_name_upstream db "f" 0 = api_why3_name_upstream db "f_1_" 2);
  check "overload fixed distinct" (api_why3_name db "f" 0 <> api_why3_name db "f_1_" 2);
  check "overload unregistered distinct" (api_why3_name db "f" 99 <> api_why3_name db "f" 1);
  check "export_call fixed" (api_export_call db "f" 0 (z 5) = Some (z 5));
  check "export_call upstream" (api_export_call_upstream db "f" 0 (z 5) = Some (z 2005));
  check "export_call unregistered none" (api_export_call db "f" 99 (z 5) = None);
  check "api_defs" (BigZ.equal (api_defs { lname = "f"; luid = 2 } (z 5)) (z 2005));
  (* 4. #302 builtin theories (same basename clash vs distinct basename ok) *)
  let mm = [ ("int.MinMax", [ "max"; "min"; "Max_is_ge"; "Antisymm" ]);
             ("real.MinMax", [ "max"; "min"; "Max_is_ge"; "Antisymm" ]) ] in
  let ma = [ ("int.MinMax", [ "max"; "min"; "Max_is_ge"; "Antisymm" ]);
             ("int.Abs", [ "abs"; "Abs_le" ]) ] in
  check "import upstream clash" (not (api_import_upstream mm));
  check "import upstream distinct basenames ok" (api_import_upstream ma);
  check "import fixed" (api_import mm && api_import ma);
  (* 5. #303 / #304 triggers *)
  let tset = TgSet (TgVar 0, TgVar 1, TgVar 2) in
  check "trigger set upstream" (api_export_triggers_upstream [] [ 0; 1; 2 ] [ tset ] = None);
  check "trigger set fixed"
    (api_export_triggers [] [ 0; 1; 2 ] [ tset ] = Some [ WApp3 ("map.Map.set", WVar 0, WVar 1, WVar 2) ]);
  let tun = TgFun ("P", TgVar 1) in
  check "trigger unbound upstream" (api_export_triggers_upstream [ "P" ] [ 0 ] [ tun ] = None);
  check "trigger unbound fixed" (api_export_triggers [ "P" ] [ 0 ] [ tun ] = Some []);
  (* 6. #305 hexadecimal float literal + malformed & huge-exponent regressions *)
  check "hex upstream" (api_parse_literal_upstream "0x1.8p1f" = Some (z 0, z 1));
  check "hex fixed" (api_parse_literal "0x1.8p1f" = Some (z 24, z 8));
  check "hex empty int part" (api_parse_literal "0x.8p1" = Some (z 8, z 8));
  check "decimal fixed" (api_parse_literal "1.5e1" = Some (z 15, z 1));
  check "decimal agrees" (api_parse_literal "1.5e1" = api_parse_literal_upstream "1.5e1");
  check "decimal rejects garbage"
    (api_parse_literal "1.5garbagef" = None
     && api_parse_literal "0z1.8p1f" = None
     && api_parse_literal "1.5ff" = None
     && api_parse_literal "1e+2xyzl" = None);
  check "literal huge exp safe"
    (api_parse_literal "0x1p99999999999999999999" = None
     && api_parse_literal "1e99999999999999999999" = None);
  (* 7. #306 multi-behavior status *)
  check "status upstream" (api_status_upstream 0 [ 0; 1 ] [ ((0, 0), true) ]);
  check "status fixed" (not (api_status 0 [ 0; 1 ] [ ((0, 0), true) ]));
  check "status fixed both" (api_status 0 [ 0; 1 ] [ ((0, 0), true); ((0, 1), true) ]);
  check "status fixed empty bhvs false" (not (api_status 0 [] []));
  (* 8. #307 session scripts + RFC 8259 JSON features *)
  check "script upstream crash" (api_load_script_upstream (Some "{ garbage") = 0);
  check "script fixed fallback" (api_load_script (Some "{ garbage") = 2);
  check "script control" (api_load_script_upstream (Some "{}") = 2);
  check "script array" (api_load_script (Some "[ {\"prover\": \"alt-ergo\"} ]") = 1);
  check "json basic" (api_parse_json "{\"a\": [1, true, null]}" && not (api_parse_json "{ garbage"));
  check "json floats escapes neg"
    (api_parse_json "{\"time\": 0.01, \"delta\": -1e-3, \"msg\": \"a\\\"b\\\\c\\n\"}"
     && not (api_parse_json "01")
     && not (api_parse_json "[1,]"));
  (* 9. #308 asm goto, #309 goto cycle, #310 constructors *)
  let g_asm = [ (KAsmGoto [ 2 ], [ 1 ]); (KReturn, []); (KPlain, [ 1 ]) ] in
  check "asm upstream dead" (api_dead_upstream g_asm 0 2);
  check "asm fixed live" (not (api_dead g_asm 0 2));
  let g_dead = [ (KReturn, []); (KPlain, [ 0 ]) ] in
  check "dead fixed true on unreachable" (api_dead g_dead 0 1);
  let g_spin = [ (KPlain, [ 0 ]) ] in
  check "spin upstream" (api_terminates_upstream g_spin 0);
  check "spin fixed" (not (api_terminates g_spin 0));
  check "line fixed" (api_terminates [ (KPlain, [ 1 ]); (KPlain, [ 2 ]); (KReturn, []) ] 0);
  check "empty cfg terminates" (api_terminates [] 0);
  check "out-of-bounds terminal terminates" (api_terminates [ (KPlain, [ 1 ]) ] 0);
  check "loop upstream" (not (api_terminates_upstream [ (KLoop, [ 0 ]) ] 0));
  check "ctor upstream" (api_init_hyp_upstream [ 0; 1 ] [ [ (0, z 1) ] ] = [ 0; 1 ]);
  check "ctor fixed" (api_init_hyp [ 0; 1 ] [ [ (0, z 1) ] ] = [ 1 ]);
  check "ctor run" (BigZ.equal (api_run_ctors [ (0, z 0) ] [ [ (0, z 1) ] ] 0) (z 1));
  (* 10. all remaining sound tacticals *)
  check "absurd_goal" (api_local_check [] am sq_rw (api_tac_absurd_goal sq_rw));
  check "cut" (api_local_check [] am sq_rw (api_tac_cut (FLe (TVar 1, TVar 2)) 0 sq_rw));
  check "split_branch" (api_local_check [] am sq_rw (api_tac_split_branch 0 sq_rw));
  check "clear" (api_local_check [] am sq_ab (api_tac_clear 0 sq_ab));
  let sq_or = (SNil, FOr (FEq (TVar 1, TVar 2), FFalse)) in
  check "choice" (api_local_check [] am sq_or (api_tac_choice true sq_or));
  let sq_sh = (SNil, FEq (TLsr (TCst (z 12), TCst (z 2)), TCst (z 9))) in
  check "shift" (api_local_check [] am0 sq_sh (api_tac_shift (TLsr (TCst (z 12), TCst (z 2))) sq_sh));
  let sq_mm = (SNil, FEq (TRem (TCst (z 13), TCst (z 4)), TCst (z 9))) in
  check "modmask" (api_local_check [] am0 sq_mm (api_tac_modmask (TRem (TCst (z 13), TCst (z 4))) sq_mm));
  let sq_bt = (SNil, FBit (TCst (z 4), z 1)) in
  check "bittest" (api_local_check [] am0 sq_bt (api_tac_bittest (TCst (z 4)) (z 1) 0 sq_bt));
  let sq_bw = (SNil, FEq (TLand (TVar 1, TCst (z 3)), TCst (z 9))) in
  check "bitwised" (api_local_check [] am sq_bw (api_tac_bitwised (z 4) sq_bw));
  check "bitwised upstream" (api_local_check [] am sq_bw (api_tac_bitwised_upstream (z 63) sq_bw));
  let ae = TGet (ASet (AVar 0, TVar 1, TVar 2), TVar 0) in
  let sq_ar = (SNil, FEq (ae, TCst (z 9))) in
  check "array" (api_local_check [] am sq_ar (api_tac_array 0 ae sq_ar));
  (* 11. pipeline: cache reuse rules and assigns frame *)
  let e_valid = { c_verdict = VValid; c_time = z 2; c_steps = z 0 } in
  let e_tout = { c_verdict = VTimeout; c_time = z 5; c_steps = z 0 } in
  let cdb = [ ((1, 7), e_valid); ((1, 8), e_tout) ] in
  check "cache hit" (api_cache_get 1 cdb 1 7 (z 10) (z 100) VUnknown = VValid);
  check "cache other prover" (api_cache_get 1 cdb 2 7 (z 10) (z 100) VUnknown = VUnknown);
  check "cache valid too slow" (api_cache_get 1 cdb 1 7 (z 1) (z 100) VUnknown = VTimeout);
  check "cache timeout retried" (api_cache_get 1 cdb 1 8 (z 10) (z 100) VValid = VValid);
  check "cache timeout kept" (api_cache_get 1 cdb 1 8 (z 5) (z 100) VValid = VTimeout);
  check "cache none" (api_cache_get 0 cdb 1 7 (z 10) (z 100) VUnknown = VUnknown);
  check "cache offline" (api_cache_get 4 cdb 1 7 (z 1) (z 100) VUnknown = VValid);
  let ws = [ (1, z 5); (2, z 6) ] in
  check "assigns ok" (api_assigns_ok [ 1; 2 ] ws && not (api_assigns_ok [ 1 ] ws));
  check "frame" (BigZ.equal (api_exec_writes [ (3, z 9) ] ws 3) (z 9));
  check "write" (BigZ.equal (api_exec_writes [ (3, z 9) ] ws 2) (z 6));
  (* 12. extraction safety regressions: negative and large nat values *)
  check "neg nat rewrite safe" (api_tac_rewrite true (-1) sq_rw = None);
  check "neg nat dead safe" (not (api_dead g_asm (-1) 0) || api_dead g_asm (-1) 0);
  check "neg nat why3_name safe" (String.length (api_why3_name db "f" (-1)) > 0);
  check "large nat export_call safe" (api_export_call db "f" 300000 (z 1) = None);
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml WP_BACKEND_CORE interface + smoke checks passed."
