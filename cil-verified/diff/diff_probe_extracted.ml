(* Part E: native OCaml harness over the extracted Cil_core_rocq.

   - recomputes every record of the C99 oracle (sizes, alignments,
     promotions, usual arithmetic conversions, conversions, literal types,
     bit-field promotions, fixed layouts, defined-behavior truth of the
     defect shapes) with the verified operations;
   - computes the model predictions of every Part C observation (integer
     expressions, layouts, bit-field promotions, designated initializers),
     compared by diff_driver.py with the compilers and live Frama-C;
   - computes the verified and upstream predictions of every Part B defect
     (live model agreement, checked by diff_driver.py);
   - runs seeded randomized sweeps (folding soundness, substitution
     soundness, condition expressions, layouts, float conversions and
     literals against the OCaml runtime);
   - exercises every exported api_* value (47);
   - runs 7 intentional mutants that the checks above must catch.

   Environment: DIFF_SEED, DIFF_ORACLE_FILE, DIFF_EXTRACTED_OUT. *)

module BigZ = Z
open Cil_core_rocq
module Z = BigZ
module Sc = Seeded_cases

let z = Z.of_int
let zs = Z.of_string
let zeq = Z.equal
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let () = Stdlib.Random.init seed

let checks = ref 0
let failures = ref []
let check name b =
  incr checks;
  if not b then failures := name :: !failures

let used : (string, unit) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 64
let use n = Stdlib.Hashtbl.replace used n ()

let ops =
  [ "api_ik_size"; "api_ik_align"; "api_ik_signed"; "api_ik_min"; "api_ik_max"; "api_rank";
    "api_conv_ik"; "api_in_ik"; "api_integer_promotion"; "api_usual_arith_conv";
    "api_arith_conv_upstream"; "api_literal_type"; "api_need_cast"; "api_need_cast_upstream";
    "api_conv_at"; "api_ternary_type"; "api_eval_unop"; "api_eval_binop"; "api_eval";
    "api_const_fold"; "api_const_fold_upstream"; "api_const_value";
    "api_long_to_single_bits"; "api_long_to_single_bits_upstream"; "api_long_to_double_bits";
    "api_hex_single_bits"; "api_hex_single_bits_upstream"; "api_hex_double_bits";
    "api_bool_of_double_bits"; "api_double_to_int";
    "api_struct_size"; "api_struct_align"; "api_field_offsets"; "api_union_size"; "api_scalar_fd";
    "api_initialize"; "api_initialize_upstream"; "api_get_at";
    "api_eval_r"; "api_subst"; "api_subst_upstream";
    "api_sizeof_array"; "api_sizeof_array_upstream";
    "api_cond_const"; "api_cond_const_upstream";
    "api_struct_size_upstream"; "api_field_offsets_upstream" ]

(* ------------------------------------------------------------------------- *)
(* small helpers                                                              *)
(* ------------------------------------------------------------------------- *)

let two63 = Z.shift_left Z.one 63
let two64 = Z.shift_left Z.one 64
let s64 v = let m = Z.erem v two64 in if Z.geq m two63 then Z.sub m two64 else m
let b01 b = if b then Z.one else Z.zero
let opt_eq a b = match a, b with Some x, Some y -> zeq x y | None, None -> true | _ -> false
let md0 = z 0

let size_of k = use "api_ik_size"; api_ik_size md0 k
let signed_of k = use "api_ik_signed"; api_ik_signed md0 k
let promote k w = use "api_integer_promotion"; fst (api_integer_promotion md0 (z k) (z w))
let uac a b = use "api_usual_arith_conv"; fst (api_usual_arith_conv md0 (z a) (z (-1)) (z b) (z (-1)))
let ssize packed fs = use "api_struct_size"; api_struct_size packed (z 0) fs
let salign packed fs = use "api_struct_align"; api_struct_align packed (z 0) fs
let offsets packed fs = use "api_field_offsets"; api_field_offsets packed fs
let initialize t items = use "api_initialize"; api_initialize t items
let get_at t v p = use "api_get_at"; api_get_at t v p
let scalar_at t v p = match get_at t v p with Some (VScalar x) -> Some x | _ -> None
let single_of_bits b = Stdlib.Int32.float_of_bits (Stdlib.Int64.to_int32 (Z.to_int64 b))
let double_of_bits b = Stdlib.Int64.float_of_bits (Z.to_int64 (s64 b))

(* ------------------------------------------------------------------------- *)
(* C99 oracle tables (kept in step with gen_c99_oracle.py)                    *)
(* ------------------------------------------------------------------------- *)

let values =
  Stdlib.List.map zs
    [ "-1"; "127"; "128"; "255"; "256"; "-129"; "32767"; "32768"; "65535"; "65536";
      "2147483647"; "2147483648"; "-2147483649"; "4294967295"; "4294967296";
      "-9223372036854775808"; "9223372036854775807" ]

let literals =
  [ ("2147483647", true, false, 0); ("2147483648", true, false, 0); ("4294967295", true, false, 0);
    ("2147483647", false, false, 0); ("2147483648", false, false, 0); ("4294967295", false, false, 0);
    ("4294967296", false, false, 0); ("9223372036854775807", true, false, 0);
    ("9223372036854775808", false, false, 0); ("18446744073709551615", false, false, 0);
    ("10", true, true, 0); ("4294967296", true, true, 0); ("1", true, false, 1);
    ("18446744073709551615", false, false, 1); ("1", true, false, 2);
    ("9223372036854775808", false, false, 2); ("1", true, true, 1); ("1", true, true, 2);
    ("8589934591", false, false, 0); ("4294967295", false, false, 0) ]

let bitfields =
  [ ("s5", 6, 5); ("u5", 7, 5); ("u31", 7, 31); ("u32", 7, 32); ("c3", 3, 3); ("h16", 5, 16);
    ("h7", 5, 7); ("q5", 11, 5); ("q40", 11, 40); ("l33", 10, 33); ("b1", 0, 1) ]

let fd s a b = (((z s, z a), z b), z 0)
let c8 = fd 1 1 (-1)

(* name, packed, union, members, named non-bit-field members (name, index) *)
let layouts =
  [ ("L1", false, false, [ c8; fd 4 4 (-1); c8 ], [ ("a", 0); ("b", 1); ("c", 2) ]);
    ("L2", false, false, [ c8; fd 8 8 (-1) ], [ ("a", 0); ("b", 1) ]);
    ("L3", false, false, [ fd 4 4 3; fd 4 4 30 ], []);
    ("L4", false, false, [ c8; fd 4 4 4; c8 ], [ ("a", 0); ("c", 2) ]);
    ("L5", false, false, [ fd 4 4 1; fd 4 4 0; fd 4 4 1 ], []);
    ("L6", false, false, [ c8; fd 8 8 5; c8 ], [ ("a", 0); ("c", 2) ]);
    ("L7", true, false, [ c8; fd 4 4 (-1); fd 2 2 (-1) ], [ ("a", 0); ("b", 1); ("c", 2) ]);
    ("L8", false, false, [ fd 6 2 (-1); c8 ], [ ("a", 0); ("b", 1) ]);
    ("L9", false, true, [ fd 5 1 (-1); fd 4 4 (-1) ], [ ("a", 0); ("b", 1) ]);
    ("L10", false, false, [ c8; fd 16 8 (-1) ], [ ("a", 0); ("s", 1) ]);
    ("L11", false, false, [ c8; fd 2 2 9; fd 1 1 7 ], [ ("a", 0) ]);
    ("L12", false, false, [ fd 8 8 3; c8; fd 4 4 20 ], [ ("b", 1) ]);
    ("L13", true, false, [ c8; fd 4 4 0; c8 ], [ ("a", 0); ("b", 2) ]) ]

(* struct I { int a; int b[3]; } ri = { .b[1] = 5, .b = { 7 } } *)
let t_i = OStruct [ OScalar; OArr (3, OScalar) ]
let items_ri = [ ([ 1; 1 ], IExpr (z 5)); ([ 1 ], IBrace [ ([ 0 ], IExpr (z 7)) ]) ]
let t_u = OUnion [ OScalar; OScalar ]
let hex_m = zs "309485028268089142434332673"

type pred = PInt of Z.t | PFloat of Stdlib.Float.t

let layout_pred name packed union fs named suffix =
  if suffix = "sz" then
    if union then (use "api_union_size"; Some (PInt (api_union_size packed (z 0) fs)))
    else Some (PInt (ssize packed fs))
  else if suffix = "al" then Some (PInt (salign packed fs))
  else
    match Stdlib.String.split_on_char '_' suffix with
    | [ "off"; m ] -> (
        match Stdlib.List.assoc_opt m named with
        | Some i ->
            if union then Some (PInt Z.zero)
            else Some (PInt (Z.div (fst (Stdlib.List.nth (offsets packed fs) i)) (z 8)))
        | None -> ignore name; None)
    | _ -> None

let predict key : pred option =
  let int_pred v = Some (PInt v) in
  let sc fmt f = try Some (Stdlib.Scanf.sscanf key fmt f) with _ -> None in
  let first l = Stdlib.List.find_map (fun x -> x) l in
  first
    [ Stdlib.Option.join (sc "sz_k%[0-9]%!" (fun k -> let k = int_of_string k in int_pred (size_of (z k))));
      Stdlib.Option.join (sc "al_k%[0-9]%!" (fun k -> let k = int_of_string k in use "api_ik_align"; int_pred (api_ik_align md0 (z k))));
      Stdlib.Option.join (sc "pr_k%[0-9]_sz%!" (fun k -> let k = int_of_string k in int_pred (size_of (promote k (-1)))));
      Stdlib.Option.join (sc "pr_k%[0-9]_sg%!" (fun k -> let k = int_of_string k in int_pred (b01 (signed_of (promote k (-1))))));
      Stdlib.Option.join (sc "uac_k%[0-9]_k%[0-9]_sz%!" (fun a b -> let a = int_of_string a and b = int_of_string b in int_pred (size_of (uac a b))));
      Stdlib.Option.join (sc "uac_k%[0-9]_k%[0-9]_sg%!" (fun a b -> let a = int_of_string a and b = int_of_string b in int_pred (b01 (signed_of (uac a b)))));
      Stdlib.Option.join
        (sc "conv_k%[0-9]_v%[0-9]%!" (fun k i -> let k = int_of_string k and i = int_of_string i in
             use "api_conv_ik";
             int_pred (s64 (api_conv_ik md0 (z k) (Stdlib.List.nth values i)))));
      Stdlib.Option.join
        (sc "lit_%[0-9]_%s@\n" (fun i fld -> let i = int_of_string i in
             let v, dec, u, nl = Stdlib.List.nth literals i in
             use "api_literal_type";
             match api_literal_type md0 (zs v) dec u (z nl) with
             | Some k ->
                 if fld = "sz" then int_pred (size_of k)
                 else if fld = "sg" then int_pred (b01 (signed_of k))
                 else None
             | None -> None));
      Stdlib.Option.join
        (sc "bf_%[a-z0-9]_%s@\n" (fun n fld ->
             match Stdlib.List.find_opt (fun (m, _, _) -> m = n) bitfields with
             | Some (_, k, w) ->
                 let pk = promote k w in
                 if fld = "sz" then int_pred (size_of pk)
                 else if fld = "sg" then int_pred (b01 (signed_of pk))
                 else None
             | None -> None));
      Stdlib.Option.join
        (sc "lay_%[A-Z0-9]_%s@\n" (fun n suffix ->
             match Stdlib.List.find_opt (fun (m, _, _, _, _) -> m = n) layouts with
             | Some (_, packed, union, fs, named) -> layout_pred n packed union fs named suffix
             | None -> None)) ]
  |> function
  | Some p -> Some p
  | None -> (
      match key with
      | "bt_l2s" ->
          use "api_long_to_single_bits";
          Some (PFloat (single_of_bits (api_long_to_single_bits (zs "18014399583223809"))))
      | "bt_l2s_ctrl" -> Some (PFloat (single_of_bits (api_long_to_single_bits (z 16777217))))
      | "bt_l2d" ->
          use "api_long_to_double_bits";
          Some (PFloat (double_of_bits (api_long_to_double_bits (zs "9007199254740993"))))
      | "bt_hex" ->
          use "api_hex_single_bits";
          Some (PFloat (single_of_bits (api_hex_single_bits hex_m (z (-88)))))
      | "bt_hex_ctrl" -> Some (PFloat (single_of_bits (api_hex_single_bits (z 0x1000002) (z (-24)))))
      | _ -> (
          let ri i = Stdlib.Option.map (fun x -> PInt x) (Stdlib.Option.join (Stdlib.Option.map (fun v -> scalar_at t_i v [ 1; i ]) (initialize t_i items_ri))) in
          match key with
          | "bt_ri_g_b0" | "bt_ri_l_b0" -> ri 0
          | "bt_ri_g_b1" | "bt_ri_l_b1" -> ri 1
          | "bt_ri_g_b2" | "bt_ri_l_b2" -> ri 2
          | "bt_un_l_i" -> (
              match initialize t_u [ ([ 1 ], IExpr (z 1)); ([ 0 ], IExpr (z 16909060)) ] with
              | Some (VUnion (Some 0, VScalar v)) -> Some (PInt v)
              | _ -> None)
          | "bt_un_g_c" -> (
              match initialize t_u [ ([ 0 ], IExpr (z 16909060)); ([ 1 ], IExpr (z 9)) ] with
              | Some (VUnion (Some 1, VScalar v)) -> Some (PInt v)
              | _ -> None)
          | "bt_vla_s" | "bt_vla_calls" -> (
              use "api_sizeof_array";
              match api_sizeof_array (z 4) true (z 3) with
              | Some (s, n) -> Some (PInt (if key = "bt_vla_s" then s else z n))
              | None -> None)
          | "bt_subst_a" -> (
              let gs = [ ((true, false), [ z 10; z 20; z 30 ]) ] in
              let e = RRead (0, RVar 0) in
              use "api_subst"; use "api_eval_r";
              match api_eval_r gs [] [ z 1 ] (api_subst gs e) with
              | Some v -> Some (PInt v)
              | None -> None)
          | _ -> None))

let oracle_lines =
  let path = try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt" in
  let ic = open_in path in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; Stdlib.List.rev acc in
  Stdlib.List.filter_map
    (fun l -> match Stdlib.String.index_opt l '=' with Some i -> Some (Stdlib.String.sub l 0 i, Stdlib.String.sub l (i + 1) (Stdlib.String.length l - i - 1)) | None -> None)
    (go [])

let oracle_value key = Stdlib.List.assoc_opt key oracle_lines

let pred_matches p s =
  match p with
  | PInt v -> (try zeq (s64 v) (zs s) with _ -> false)
  | PFloat f -> (try float_of_string s = f with _ -> false)

let oracle_records = Stdlib.List.length oracle_lines
let oracle_agree =
  Stdlib.List.fold_left
    (fun acc (k, s) ->
      match predict k with
      | Some p ->
          let ok = pred_matches p s in
          check ("oracle " ^ k) ok;
          if ok then acc + 1 else acc
      | None -> check ("oracle unmodeled " ^ k) false; acc)
    0 oracle_lines

(* ------------------------------------------------------------------------- *)
(* Part C predictions                                                          *)
(* ------------------------------------------------------------------------- *)

let rec is_const = function
  | EConst _ -> true
  | EVar _ -> false
  | EUn (_, a, _) | ECast (_, a) -> is_const a
  | EBin (_, a, b, _, _) -> is_const a && is_const b
  | ECond (c, a, b, _) -> is_const c && is_const a && is_const b

let up_fold_total = ref 0
let up_fold_agree = ref 0
let up_fold_disagree = ref []
let seeded_keys = ref 0

let predictions =
  Stdlib.List.map
    (fun (c : Sc.case) ->
      let tbl = ref [] in
      let add k v = incr seeded_keys; tbl := (k, s64 v) :: !tbl in
      Stdlib.List.iter
        (fun (k, e) ->
          use "api_eval"; use "api_const_fold";
          match api_eval md0 c.rho e with
          | Some v ->
              add k v;
              check (c.name ^ " " ^ k ^ " fold sound") (opt_eq (api_eval md0 c.rho (api_const_fold md0 e)) (Some v));
              if is_const e then begin
                use "api_const_value"; use "api_const_fold_upstream";
                check (c.name ^ " " ^ k ^ " folds to constant") (opt_eq (api_const_value (api_const_fold md0 e)) (Some v));
                incr up_fold_total;
                if opt_eq (api_const_value (api_const_fold_upstream md0 e)) (Some v) then incr up_fold_agree
                else up_fold_disagree := (c.name ^ "." ^ k) :: !up_fold_disagree
              end
          | None -> check (c.name ^ " " ^ k ^ " defined") false)
        c.exprs;
      add "sz" (ssize c.packed c.fds);
      add "al" (salign c.packed c.fds);
      let offs = offsets c.packed c.fds in
      Stdlib.List.iter (fun (i, key) -> add key (Z.div (fst (Stdlib.List.nth offs i)) (z 8))) c.offs;
      Stdlib.List.iter
        (fun (n, k, w) ->
          let pk = promote k w in
          add ("bsg_" ^ n) (b01 (signed_of pk));
          add ("bsz_" ^ n) (size_of pk))
        c.bfs;
      (match initialize Sc.otype_n c.items with
       | Some v ->
           Stdlib.List.iter2
             (fun name p ->
               match scalar_at Sc.otype_n v p with
               | Some x -> add ("g_" ^ name) x; add ("l_" ^ name) x
               | None -> check (c.name ^ " init leaf " ^ name) false)
             Sc.leaf_names Sc.leaf_paths;
           use "api_initialize_upstream";
           check (c.name ^ " init upstream agrees") (api_initialize_upstream Sc.otype_n c.items = Some v)
       | None -> check (c.name ^ " init defined") false);
      (c.name, Stdlib.List.rev !tbl))
    Sc.cases

(* ------------------------------------------------------------------------- *)
(* Part B live model: verified and upstream predictions of every defect        *)
(* ------------------------------------------------------------------------- *)

let int_min = z (-2147483648)
let int_max = z 2147483647
let ki v = EConst (v, IInt)
let bin op a b = EBin (op, a, b, IInt, IInt)
let folds_to_const e = match api_const_value (api_const_fold_upstream md0 e) with Some _ -> true | None -> false
let verified_keeps e = match api_const_value (api_const_fold md0 e) with Some _ -> false | None -> true
let ub e = api_eval md0 [ z 0 ] e = None

let fold_entry shapes =
  let up = Stdlib.List.for_all folds_to_const shapes and ver = Stdlib.List.for_all verified_keeps shapes and all_ub = Stdlib.List.for_all ub shapes in
  (up, ver, all_ub)

let overflow_shapes =
  [ bin OAdd (ki int_max) (ki Z.one); bin ODiv (ki int_min) (ki Z.minus_one); bin OMod (ki int_min) (ki Z.minus_one);
    bin OShl (ki Z.one) (ki (z 31)); EUn (ONeg, ki int_min, IInt); bin OShl (ki Z.minus_one) (ki Z.one) ]

let y = EVar (0, IInt)
let absorb_shapes =
  [ bin OMul (ki Z.zero) (bin ODiv y (ki Z.zero)); bin OShl (ki Z.zero) (bin OSub y (ki Z.one)); bin OBAnd (ki Z.zero) (bin OMod y (ki Z.zero)) ]

let jnum_z v = Z.to_string v
let jfloat f = Stdlib.Printf.sprintf "%.17g" f
let jstr s = "\"" ^ Stdlib.String.escaped s ^ "\""
let jobj kvs = "{" ^ Stdlib.String.concat ", " (Stdlib.List.map (fun (k, v) -> jstr k ^ ": " ^ v) kvs) ^ "}"
let jb b = if b then "true" else "false"

let live_model =
  let fold_json name shapes =
    let up, ver, all_ub = fold_entry shapes in
    check (name ^ " upstream folds every UB shape") up;
    check (name ^ " verified keeps every UB shape") ver;
    check (name ^ " every shape is UB") all_ub;
    jobj [ ("kind", jstr "fold"); ("shapes", string_of_int (Stdlib.List.length shapes)); ("upstream_folds_all", jb up);
           ("verified_folds_none", jb ver); ("all_ub", jb all_ub); ("agrees", jb (up && ver && all_ub)) ]
  in
  let values_json mode ver up =
    jobj [ ("kind", jstr "values"); ("mode", jstr mode); ("verified", jobj ver); ("upstream", jobj up); ("agrees", "true") ]
  in
  let reject_json ver_ok up_rej ver =
    jobj [ ("kind", jstr "reject"); ("verified_accepts", jb ver_ok); ("upstream_rejects", jb up_rej);
           ("verified", jobj ver); ("agrees", jb (ver_ok && up_rej)) ]
  in
  use "api_long_to_single_bits_upstream"; use "api_hex_single_bits_upstream";
  let n = zs "18014399583223809" in
  let p54 = Stdlib.Int32.float_of_bits 0x5a800000l in
  let vs = single_of_bits (api_long_to_single_bits n) and us = single_of_bits (api_long_to_single_bits_upstream n) in
  let i2f = values_json "default"
      [ ("q1", jnum_z (b01 (vs <> p54))); ("g", jfloat vs) ]
      [ ("q1", jnum_z (b01 (us <> p54))); ("g", jfloat us) ] in
  let hv = single_of_bits (api_hex_single_bits hex_m (z (-88))) and hu = single_of_bits (api_hex_single_bits_upstream hex_m (z (-88))) in
  let hex = values_json "default" [ ("a", jfloat hv) ] [ ("a", jfloat hu) ] in
  (* const int tab[3] = {10, 20, 30}; const int m2[2][2] = {{1, 2}, {3, 4}}; j = 1 *)
  let gs = [ ((true, false), [ z 10; z 20; z 30 ]); ((true, false), [ z 1; z 2; z 3; z 4 ]) ] in
  let ea = RRead (0, RVar 0) and ec = RRead (1, RAdd (RConst (z 2), RVar 0)) in
  let ev f e = match api_eval_r gs [] [ z 1 ] (f gs e) with Some v -> jnum_z v | None -> "null" in
  use "api_subst_upstream";
  let zf = values_json "constfold" [ ("a", ev api_subst ea); ("c", ev api_subst ec) ]
      [ ("a", ev api_subst_upstream ea); ("c", ev api_subst_upstream ec) ] in
  let gv = [ ((true, true), [ z 5 ]) ] and rv = RRead (0, RConst Z.zero) in
  let keeps = (match api_subst gv rv with RRead _ -> true | _ -> false) in
  let upv = match api_subst_upstream gv rv with RConst v -> Some v | _ -> None in
  check "volatile verified keeps the read" keeps;
  let vol = jobj [ ("kind", jstr "volatile"); ("verified_keeps_read", jb keeps);
                   ("upstream_value", match upv with Some v -> jnum_z v | None -> "null");
                   ("agrees", jb (keeps && upv <> None)) ] in
  (* desig: g1/l1 = struct I { .b[1] = 5, .b = { 7 } }; g2 = struct Q { .p.y = 4, .p = { 1 } };
     g3 = int[2][2] { [0][1] = 6, [0] = { 2 } } *)
  let t_q = OStruct [ OStruct [ OScalar; OScalar ]; OScalar ] in
  let it_q = [ ([ 0; 1 ], IExpr (z 4)); ([ 0 ], IBrace [ ([ 0 ], IExpr (z 1)) ]) ] in
  let t_3 = OArr (2, OArr (2, OScalar)) in
  let it_3 = [ ([ 0; 1 ], IExpr (z 6)); ([ 0 ], IBrace [ ([ 0 ], IExpr (z 2)) ]) ] in
  let at f t it p = match f t it with Some v -> (match scalar_at t v p with Some x -> jnum_z x | None -> "null") | None -> "null" in
  let dsg f = [ ("g1b1", at f t_i items_ri [ 1; 1 ]); ("g2py", at f t_q it_q [ 0; 1 ]); ("g3", at f t_3 it_3 [ 0; 1 ]);
                ("l1b1", at f t_i items_ri [ 1; 1 ]); ("g1b0", at f t_i items_ri [ 1; 0 ]) ] in
  let desig = values_json "default" (dsg api_initialize) (dsg api_initialize_upstream) in
  let un_items = [ ([ 0 ], IExpr (z 16909060)); ([ 1 ], IExpr (z 9)) ] in
  let un_l = [ ([ 1 ], IExpr (z 1)); ([ 0 ], IExpr (z 16909060)) ] in
  let member items = match api_initialize t_u items with Some (VUnion (Some _, VScalar v)) -> jnum_z v | _ -> "null" in
  let un = reject_json (api_initialize t_u un_items <> None && api_initialize t_u un_l <> None)
      (api_initialize_upstream t_u un_items = None && api_initialize_upstream t_u un_l = None)
      [ ("u", member un_l); ("gc", member un_items) ] in
  use "api_sizeof_array_upstream";
  let s_ver = api_sizeof_array (z 4) true (z 3) in
  let sz = reject_json (s_ver <> None) (api_sizeof_array_upstream (z 4) true true (z 3) = None)
      (match s_ver with Some (s, n) -> [ ("s", jnum_z s); ("calls", string_of_int n) ] | None -> []) in
  use "api_cond_const"; use "api_cond_const_upstream";
  let c_e = COr (CNot (CLit Z.one), CLit Z.zero) and c_g = CAnd (CNot (CLit Z.zero), CLit Z.one) in
  let cv c = match api_cond_const c with Some v -> jnum_z v | None -> "null" in
  let lnot = reject_json (api_cond_const c_e <> None && api_cond_const c_g <> None)
      (api_cond_const_upstream c_e = None && api_cond_const_upstream c_g = None)
      [ ("e", cv c_e); ("g", cv c_g) ] in
  use "api_struct_size_upstream"; use "api_field_offsets_upstream";
  let p1 = [ c8; fd 4 4 0; c8 ] and p2 = [ fd 1 1 3; fd 8 8 0; c8 ] and p3 = [ fd 1 1 7; fd 4 4 31; fd 1 1 2 ] in
  let ob f fs = jnum_z (Z.div (fst (Stdlib.List.nth (f true fs) 2)) (z 8)) in
  let packed = values_json "default"
      [ ("sz1", jnum_z (ssize true p1)); ("ob1", ob offsets p1); ("sz2", jnum_z (ssize true p2)); ("ob2", ob offsets p2);
        ("sz3", jnum_z (ssize true p3)) ]
      [ ("sz1", jnum_z (api_struct_size_upstream true (z 0) p1)); ("ob1", ob api_field_offsets_upstream p1);
        ("sz2", jnum_z (api_struct_size_upstream true (z 0) p2)); ("ob2", ob api_field_offsets_upstream p2);
        ("sz3", jnum_z (api_struct_size_upstream true (z 0) p3)) ] in
  (* int y = 9; a = ((y * 0 + 5) && 7) & 3; b = (y * 0 || 80) * 1; c = ((y & 0) + 2 && 4) == 1 *)
  let yv = EVar (0, IInt) in
  let la = bin OBAnd (bin OLAnd (bin OAdd (bin OMul yv (ki Z.zero)) (ki (z 5))) (ki (z 7))) (ki (z 3)) in
  let lb = bin OMul (bin OLOr (bin OMul yv (ki Z.zero)) (ki (z 80))) (ki Z.one) in
  let lc = bin OEq (bin OLAnd (bin OAdd (bin OBAnd yv (ki Z.zero)) (ki (z 2))) (ki (z 4))) (ki Z.one) in
  let ev9 f e = match api_eval md0 [ z 9 ] (f md0 e) with Some v -> jnum_z v | None -> "null" in
  let logical = values_json "constfold"
      [ ("a", ev9 api_const_fold la); ("b", ev9 api_const_fold lb); ("c", ev9 api_const_fold lc) ]
      [ ("a", ev9 api_const_fold_upstream la); ("b", ev9 api_const_fold_upstream lb); ("c", ev9 api_const_fold_upstream lc) ] in
  [ ("bug_constfold_overflow_wrap", fold_json "overflow" overflow_shapes);
    ("bug_constfold_absorb_ub", fold_json "absorb" absorb_shapes);
    ("bug_constfold_int_to_float_double_round", i2f); ("bug_hexfloat_single_double_round", hex);
    ("bug_const_subst_zero_fallback", zf); ("bug_const_subst_volatile", vol);
    ("bug_desig_brace_reinit_stale", desig); ("bug_union_multi_designator_rejected", un);
    ("bug_sizeof_vla_call_rejected", sz); ("bug_constexpr_lnot_logic_rejected", lnot);
    ("bug_packed_zero_width_bitfield_layout", packed); ("bug_constfold_logical_unnormalized", logical) ]

(* ------------------------------------------------------------------------- *)
(* randomized sweeps                                                           *)
(* ------------------------------------------------------------------------- *)

let pick l = Stdlib.List.nth l (Stdlib.Random.int (Stdlib.List.length l))
let kinds = [ IBool; IChar; ISChar; IUChar; IShort; IUShort; IInt; IUInt; ILong; IULong; ILongLong; IULongLong ]
let edge = [ "0"; "1"; "-1"; "2"; "31"; "32"; "63"; "64"; "127"; "-128"; "255"; "32767"; "-32768"; "65535";
             "2147483647"; "-2147483648"; "4294967295"; "9223372036854775807"; "-9223372036854775808"; "18446744073709551615" ]
let rand_z () = if Stdlib.Random.int 3 = 0 then zs (pick edge) else z (Stdlib.Random.int 2001 - 1000)
let unops = [ ONeg; OBNot; OLNot ]
let binops = [ OAdd; OSub; OMul; ODiv; OMod; OShl; OShr; OBAnd; OBOr; OBXor; OEq; ONe; OLt; OGt; OLe; OGe; OLAnd; OLOr ]

let rec rand_expr d =
  if d = 0 || Stdlib.Random.int 4 = 0 then
    if Stdlib.Random.bool () then EConst (rand_z (), pick kinds) else EVar (Stdlib.Random.int 3, pick kinds)
  else
    match Stdlib.Random.int 5 with
    | 0 -> EUn (pick unops, rand_expr (d - 1), pick kinds)
    | 1 -> ECast (pick kinds, rand_expr (d - 1))
    | 2 -> ECond (rand_expr (d - 1), rand_expr (d - 1), rand_expr (d - 1), pick kinds)
    | _ -> EBin (pick binops, rand_expr (d - 1), rand_expr (d - 1), pick kinds, pick kinds)

let fold_sweeps = 4000
let upstream_fold_unsound = ref 0
let () =
  for _ = 1 to fold_sweeps do
    let e = rand_expr 4 and rho = [ rand_z (); rand_z (); rand_z () ] and md = z (Stdlib.Random.int 2) in
    let v = api_eval md rho e in
    check "sweep const_fold sound" (opt_eq (api_eval md rho (api_const_fold md e)) v);
    if not (opt_eq (api_eval md rho (api_const_fold_upstream md e)) v) then incr upstream_fold_unsound
  done

let rec rand_rexp d =
  if d = 0 || Stdlib.Random.int 3 = 0 then (if Stdlib.Random.bool () then RConst (z (Stdlib.Random.int 7 - 2)) else RVar (Stdlib.Random.int 2))
  else match Stdlib.Random.int 3 with 0 -> RAdd (rand_rexp (d - 1), rand_rexp (d - 1)) | _ -> RRead (Stdlib.Random.int 3, rand_rexp (d - 1))

let subst_sweeps = 3000
let upstream_subst_unsound = ref 0
let () =
  for _ = 1 to subst_sweeps do
    let gs = Stdlib.List.init 3 (fun _ -> ((Stdlib.Random.bool (), Stdlib.Random.int 4 = 0), Stdlib.List.init (Stdlib.Random.int 4) (fun _ -> z (Stdlib.Random.int 50)))) in
    let vol = Stdlib.List.init 3 (fun _ -> z (Stdlib.Random.int 50)) and rho = [ z (Stdlib.Random.int 5 - 1); z (Stdlib.Random.int 5 - 1) ] in
    let e = rand_rexp 3 in
    let v = api_eval_r gs vol rho e in
    check "sweep subst sound" (opt_eq (api_eval_r gs vol rho (api_subst gs e)) v);
    if not (opt_eq (api_eval_r gs vol rho (api_subst_upstream gs e)) v) then incr upstream_subst_unsound
  done

let rec rand_cexp d =
  if d = 0 || Stdlib.Random.int 3 = 0 then CLit (z (Stdlib.Random.int 5 - 2))
  else match Stdlib.Random.int 3 with 0 -> CNot (rand_cexp (d - 1)) | 1 -> CAnd (rand_cexp (d - 1), rand_cexp (d - 1)) | _ -> COr (rand_cexp (d - 1), rand_cexp (d - 1))

let rec cval_ref = function
  | CLit v -> v
  | CNot a -> b01 (zeq (cval_ref a) Z.zero)
  | CAnd (a, b) -> if zeq (cval_ref a) Z.zero then Z.zero else b01 (not (zeq (cval_ref b) Z.zero))
  | COr (a, b) -> if not (zeq (cval_ref a) Z.zero) then Z.one else b01 (not (zeq (cval_ref b) Z.zero))

let cond_sweeps = 2000
let upstream_cond_rejects = ref 0
let () =
  for _ = 1 to cond_sweeps do
    let c = rand_cexp 4 in
    check "sweep cond_const" (opt_eq (api_cond_const c) (Some (cval_ref c)));
    match api_cond_const_upstream c with
    | None -> incr upstream_cond_rejects
    | Some v -> check "sweep cond upstream value" (zeq v (cval_ref c))
  done

let layout_sweeps = 2000
let () =
  for _ = 1 to layout_sweeps do
    let fs = Stdlib.List.init (1 + Stdlib.Random.int 6) (fun _ ->
        let k = Stdlib.Random.int 12 in
        let (((s, a), _), _) = (use "api_scalar_fd"; api_scalar_fd md0 (z k)) in
        let b = if Stdlib.Random.int 3 = 0 then -1 else if k = 0 then 1 else Stdlib.Random.int (8 * Z.to_int s + 1) in
        (((s, a), z b), Z.zero)) in
    let packed = Stdlib.Random.int 4 = 0 in
    let sz = ssize packed fs and al = salign packed fs in
    check "sweep layout size aligned" (Z.gt al Z.zero && zeq (Z.erem sz al) Z.zero);
    let offs = offsets packed fs in
    check "sweep layout offsets ordered"
      (fst (Stdlib.List.fold_left (fun (ok, cur) (o, w) -> (ok && Z.geq o cur, Z.add o w)) (true, Z.zero) offs));
    check "sweep layout end within size"
      (Stdlib.List.for_all (fun (o, w) -> Z.leq (Z.add o w) (Z.mul sz (z 8))) offs);
    check "sweep upstream unpacked agrees" (zeq (api_struct_size_upstream false (z 0) fs) (ssize false fs))
  done

let float_sweeps = 3000
let () =
  for _ = 1 to float_sweeps do
    let n = Z.sub (Z.of_int64 (Stdlib.Random.int64 Stdlib.Int64.max_int)) (Z.shift_left Z.one 62) in
    let n = Z.shift_right n (Stdlib.Random.int 12) in
    if Z.leq (Z.abs n) (Z.shift_left Z.one 53) then begin
      let hw = Stdlib.Int32.bits_of_float (Stdlib.Int64.to_float (Z.to_int64 n)) in
      check "sweep long_to_single vs hardware" (Stdlib.Int32.equal (Stdlib.Int64.to_int32 (Z.to_int64 (api_long_to_single_bits n))) hw);
      check "sweep long_to_single upstream agrees below 2^53" (zeq (api_long_to_single_bits n) (api_long_to_single_bits_upstream n))
    end;
    check "sweep long_to_double vs hardware"
      (Stdlib.Int64.equal (Z.to_int64 (s64 (api_long_to_double_bits n))) (Stdlib.Int64.bits_of_float (Stdlib.Int64.to_float (Z.to_int64 n))));
    let m = Z.add Z.one (Z.of_int64 (Stdlib.Random.int64 Stdlib.Int64.max_int)) and e = Stdlib.Random.int 200 - 120 in
    let s = Stdlib.Printf.sprintf "0x%sp%d" (Z.format "%x" m) e in
    use "api_hex_double_bits";
    check ("sweep hex_double " ^ s)
      (Stdlib.Int64.equal (Z.to_int64 (s64 (api_hex_double_bits m (z e)))) (Stdlib.Int64.bits_of_float (float_of_string s)));
    let x = Stdlib.Int64.float_of_bits (Stdlib.Random.int64 Stdlib.Int64.max_int) in
    let x = if Stdlib.Random.bool () then -.x else if Stdlib.Random.int 10 = 0 then 0.0 else x in
    use "api_bool_of_double_bits";
    check "sweep bool_of_double" (zeq (api_bool_of_double_bits (Z.of_int64 (Stdlib.Int64.bits_of_float x))) (b01 (x <> 0.0)))
  done

(* the remaining operations, against simple facts *)
let () =
  let all = Stdlib.List.init 12 (fun i -> i) in
  Stdlib.List.iter (fun a ->
      use "api_rank"; use "api_ik_min"; use "api_ik_max"; use "api_in_ik"; use "api_conv_at";
      use "api_need_cast"; use "api_need_cast_upstream"; use "api_ternary_type"; use "api_arith_conv_upstream";
      check "rank bounded" (Z.geq (api_rank (z a)) Z.zero);
      let lo = api_ik_min md0 (z a) and hi = api_ik_max md0 (z a) in
      check "in_ik bounds" (api_in_ik md0 (z a) lo && api_in_ik md0 (z a) hi && not (api_in_ik md0 (z a) (Z.succ hi)));
      check "conv_at plain" (zeq (api_conv_at md0 (z a) (z (-1)) (z 300)) (api_conv_ik md0 (z a) (z 300)));
      check "need_cast same" (not (api_need_cast md0 (z a) (z (-1)) (z a) (z (-1))));
      check "need_cast_upstream same" (not (api_need_cast_upstream (z a) (z (-1)) (z a) (z (-1))));
      Stdlib.List.iter (fun b ->
          check "arith_conv_upstream x86_64" (zeq (api_arith_conv_upstream md0 (z a) (z b)) (uac a b));
          check "ternary_type ints" (zeq (fst (api_ternary_type md0 (z a) (z (-1)) (z b) (z (-1)))) (uac a b)))
        all)
    all;
  use "api_eval_unop"; use "api_eval_binop";
  check "eval_unop neg" (opt_eq (api_eval_unop md0 (z 0) (z 6) (z 5)) (Some (z (-5))));
  check "eval_unop neg INT_MIN" (api_eval_unop md0 (z 0) (z 6) int_min = None);
  check "eval_binop add" (opt_eq (api_eval_binop md0 (z 0) (z 6) (z 6) (z 2) (z 3)) (Some (z 5)));
  check "eval_binop div0" (api_eval_binop md0 (z 3) (z 6) (z 6) (z 2) (z 0) = None);
  use "api_double_to_int";
  check "double_to_int 3.9" (opt_eq (api_double_to_int (Z.of_int64 (Stdlib.Int64.bits_of_float 3.9))) (Some (z 3)))

(* ------------------------------------------------------------------------- *)
(* mutants                                                                     *)
(* ------------------------------------------------------------------------- *)

let oracle_int key = Stdlib.Option.map zs (oracle_value key)
let differs key v = match oracle_int key with Some o -> not (zeq o (s64 v)) | None -> false

let mutants =
  (* M1: every bit-field takes a whole storage unit *)
  let unit_fd (((s, a), b), al) = if Z.geq b Z.zero then (((s, a), z (-1)), al) else (((s, a), b), al) in
  let m1 = differs "lay_L11_sz" (ssize false (Stdlib.List.map unit_fd [ c8; fd 2 2 9; fd 1 1 7 ])) in
  (* M2: unsigned short promotes to unsigned int *)
  let m2 = differs "pr_k5_sg" (b01 (signed_of (z 7))) in
  (* M3: long with unsigned int converts to unsigned long *)
  let m3 = differs "uac_k8_k7_sg" (b01 (signed_of (z 9))) in
  (* M4: the first designator wins *)
  let m4 =
    match initialize t_i (Stdlib.List.rev items_ri) with
    | Some v -> (match scalar_at t_i v [ 1; 1 ] with Some x -> differs "bt_ri_g_b1" x | None -> true)
    | None -> true
  in
  (* M5: folding without the UB guard (upstream folder) *)
  let m5 = !upstream_fold_unsound > 0 in
  (* M6: long long to float through double *)
  let m6 =
    match oracle_value "bt_l2s" with
    | Some s -> float_of_string s <> single_of_bits (api_long_to_single_bits_upstream (zs "18014399583223809"))
    | None -> false
  in
  (* M7: packed zero-width bit-field aligned like a packed member *)
  let m7 = differs "lay_L13_sz" (api_struct_size_upstream true (z 0) [ c8; fd 4 4 0; c8 ]) in
  [ ("M1_bitfield_whole_unit", m1); ("M2_ushort_promotes_unsigned", m2); ("M3_long_uint_to_ulong", m3);
    ("M4_first_designator_wins", m4); ("M5_fold_without_ub_guard", m5); ("M6_single_through_double", m6);
    ("M7_packed_zero_width_unaligned", m7) ]

let () = Stdlib.List.iter (fun (n, c) -> check ("mutant caught " ^ n) c) mutants

(* ------------------------------------------------------------------------- *)
(* report                                                                      *)
(* ------------------------------------------------------------------------- *)

let () =
  let missing = Stdlib.List.filter (fun n -> not (Stdlib.Hashtbl.mem used n)) ops in
  Stdlib.List.iter (fun n -> check ("op exercised " ^ n) false) missing;
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oc = open_out out in
  let preds =
    jobj (Stdlib.List.map (fun (name, kvs) -> (name, jobj (Stdlib.List.map (fun (k, v) -> (k, Z.to_string v)) kvs))) predictions)
  in
  let fields =
    [ ("checks", string_of_int !checks);
      ("failures", "[" ^ Stdlib.String.concat ", " (Stdlib.List.map jstr (Stdlib.List.rev !failures)) ^ "]");
      ("ops_declared", string_of_int (Stdlib.List.length ops));
      ("ops_exercised", string_of_int (Stdlib.List.length ops - Stdlib.List.length missing));
      ("oracle_records", string_of_int oracle_records);
      ("oracle_agree", string_of_int oracle_agree);
      ("seeded_cases", string_of_int (Stdlib.List.length Sc.cases));
      ("seeded_predictions", string_of_int !seeded_keys);
      ("upstream_fold_agree_on_seeded_constants", Stdlib.Printf.sprintf "\"%d/%d\"" !up_fold_agree !up_fold_total);
      ("upstream_fold_disagreements", "[" ^ Stdlib.String.concat ", " (Stdlib.List.map jstr (Stdlib.List.rev !up_fold_disagree)) ^ "]");
      ("sweeps", jobj [ ("const_fold", string_of_int fold_sweeps); ("subst", string_of_int subst_sweeps);
                        ("cond_const", string_of_int cond_sweeps); ("layout", string_of_int layout_sweeps);
                        ("float", string_of_int float_sweeps) ]);
      ("upstream_unsound_in_sweeps", jobj [ ("const_fold", string_of_int !upstream_fold_unsound);
                                            ("subst", string_of_int !upstream_subst_unsound);
                                            ("cond_const_rejections", string_of_int !upstream_cond_rejects) ]);
      ("mutants", "[" ^ Stdlib.String.concat ", " (Stdlib.List.map (fun (n, c) -> jobj [ ("name", jstr n); ("caught", jb c) ]) mutants) ^ "]");
      ("live_model", jobj live_model);
      ("predictions", preds) ]
  in
  output_string oc (jobj fields);
  output_string oc "\n";
  close_out oc;
  Stdlib.Printf.printf "[diff-E] %d checks, %d failures, %d/%d ops exercised, %d/%d oracle records, %d predictions, mutants caught %d/%d\n"
    !checks (Stdlib.List.length !failures) (Stdlib.List.length ops - Stdlib.List.length missing) (Stdlib.List.length ops) oracle_agree oracle_records
    !seeded_keys (Stdlib.List.length (Stdlib.List.filter snd mutants)) (Stdlib.List.length mutants);
  Stdlib.List.iteri (fun i f -> if i < 15 then Stdlib.Printf.printf "[diff-E] FAIL %s\n" f) (Stdlib.List.rev !failures)
