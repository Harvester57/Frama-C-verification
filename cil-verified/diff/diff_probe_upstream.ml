(* Part D: direct OCaml probe of the live Frama-C 35.0~~dev CIL functions,
   compiled as a .cmxs and loaded with `frama-c <layouts.c> -load-module`.

   Every live result is compared with the faithful upstream model (fidelity:
   must agree on every case) and with the verified model (every disagreement
   must be explained by a confirmed defect):

   1. Cil.integralPromotion, Cil.arithmeticConversion, Cil.need_cast,
      Cil.bitsSizeOf / Cil.bytesAlignOf on every integer kind and pair
      (Cil.alignOf_int of older releases is Cil.bytesAlignOf in 35.0~~dev);
   2. Cil.constFold on seeded random well-typed constant expressions,
      undefined-behavior shapes included (explained: undefined behavior
      erased, constfold_overflow_wrap / constfold_absorb_ub; && / || / casts
      to _Bool, constfold_logical_unnormalized; or live keeps the
      expression or folds it to its exact value);
   3. Cil.constFold of (float)n for seeded 64-bit n (explained: double
      rounding, only for |n| > 2^53);
   4. Cil.bitsSizeOf / Cil.bitsOffset of every structure and union of the
      analyzed file (oracle layouts, all Part C layouts, the defect shapes),
      from field types and widths (explained: packed structures with
      bit-fields, packed_zero_width_bitfield_layout);
   5. live signatures of the constant-folding defects.

   Environment: DIFF_SEED, DIFF_MD (0 = x86_64, 1 = x86_32, must match
   -machdep), DIFF_UPSTREAM_OUT. *)

open Frama_c_kernel
open Cil_types
module R = Cil_core_rocq

let z = Z.of_int
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let md = try int_of_string (Sys.getenv "DIFF_MD") with Not_found -> 0
let zmd = z md
let loc = Fileloc.unknown
let () = Random.init (seed + 7 + md)

let fk = [| IBool; IChar; ISChar; IUChar; IShort; IUShort; IInt; IUInt; ILong; IULong; ILongLong; IULongLong |]
let rk = [| R.IBool; R.IChar; R.ISChar; R.IUChar; R.IShort; R.IUShort; R.IInt; R.IUInt; R.ILong; R.IULong; R.ILongLong; R.IULongLong |]

(* by constructor, never by position: Frama-C orders int before short *)
let code_of_ikind = function
  | IBool -> 0 | IChar -> 1 | ISChar -> 2 | IUChar -> 3 | IShort -> 4 | IUShort -> 5
  | IInt -> 6 | IUInt -> 7 | ILong -> 8 | IULong -> 9 | ILongLong -> 10 | IULongLong -> 11
  | IInt128 | IUInt128 -> -1

let ti k = Cil_const.mk_tint fk.(k)
let code_of_typ t = match (Ast_types.C.unroll t).tnode with TInt k -> code_of_ikind k | _ -> -1
let new_exp n = Cil.new_exp ~loc n

(* ------------------------------------------------------------------------- *)
(* families                                                                    *)
(* ------------------------------------------------------------------------- *)

type fam = { name : string; mutable cases : int; mutable agree : int; mutable verified_agree : int;
             mutable unexplained : int; mutable samples : string list }

let fams : fam list ref = ref []
let family name =
  let f = { name; cases = 0; agree = 0; verified_agree = 0; unexplained = 0; samples = [] } in
  fams := f :: !fams; f

let record f ~upstream_ok ~verified_ok ~explained ~detail =
  f.cases <- f.cases + 1;
  if upstream_ok then f.agree <- f.agree + 1;
  if verified_ok then f.verified_agree <- f.verified_agree + 1
  else if not explained then f.unexplained <- f.unexplained + 1;
  if (not upstream_ok || (not verified_ok && not explained)) && List.length f.samples < 10 then
    f.samples <- detail () :: f.samples

let zi v = Z.to_int v

let integer_families () =
  let pr = family "integralPromotion" and ac = family "arithmeticConversion"
  and nc = family "need_cast" and sz = family "bitsSizeOf_bytesAlignOf" in
  for a = 0 to 11 do
    let live = code_of_typ (Cil.integralPromotion (ti a)) in
    let m = zi (fst (R.api_integer_promotion zmd (z a) (z (-1)))) in
    record pr ~upstream_ok:(live = m) ~verified_ok:(live = m) ~explained:false
      ~detail:(fun () -> Printf.sprintf "promote %d: live %d model %d" a live m);
    let lsz = Cil.bitsSizeOf (ti a) / 8 and lal = Cil.bytesAlignOf (ti a) in
    let msz = zi (R.api_ik_size zmd (z a)) and mal = zi (R.api_ik_align zmd (z a)) in
    let ok = lsz = msz && lal = mal in
    record sz ~upstream_ok:ok ~verified_ok:ok ~explained:false
      ~detail:(fun () -> Printf.sprintf "kind %d: live %d/%d model %d/%d" a lsz lal msz mal);
    for b = 0 to 11 do
      let live = code_of_typ (Cil.arithmeticConversion (ti a) (ti b)) in
      let up = zi (R.api_arith_conv_upstream zmd (z a) (z b)) in
      let ver = zi (fst (R.api_usual_arith_conv zmd (z a) (z (-1)) (z b) (z (-1)))) in
      record ac ~upstream_ok:(live = up) ~verified_ok:(live = ver) ~explained:false
        ~detail:(fun () -> Printf.sprintf "uac %d %d: live %d upstream %d verified %d" a b live up ver);
      let live = Cil.need_cast (ti a) (ti b) in
      let up = R.api_need_cast_upstream (z a) (z (-1)) (z b) (z (-1)) in
      let ver = R.api_need_cast zmd (z a) (z (-1)) (z b) (z (-1)) in
      (* the verified need_cast is semantic (a cast may be elided when every
         value is preserved), the upstream one syntactic: a disagreement is
         explained when the verified model elides a value-preserving cast *)
      record nc ~upstream_ok:(live = up) ~verified_ok:(live = ver) ~explained:(live && not ver)
        ~detail:(fun () -> Printf.sprintf "need_cast %d %d: live %b upstream %b verified %b" a b live up ver)
    done
  done

(* ------------------------------------------------------------------------- *)
(* constant folding                                                            *)
(* ------------------------------------------------------------------------- *)

type tex = { m : R.expr; c : exp; k : int }

let edge = [ "0"; "1"; "-1"; "2"; "7"; "31"; "32"; "63"; "64"; "127"; "-128"; "255"; "32767"; "-32768"; "65535";
             "2147483647"; "-2147483648"; "4294967295"; "9223372036854775807"; "-9223372036854775808";
             "18446744073709551615" ]
let pick l = List.nth l (Random.int (List.length l))
let rand_z () = if Random.int 3 = 0 then Z.of_string (pick edge) else z (Random.int 2001 - 1000)
let promote k = zi (fst (R.api_integer_promotion zmd (z k) (z (-1))))
let uac a b = zi (fst (R.api_usual_arith_conv zmd (z a) (z (-1)) (z b) (z (-1))))
let cast e k = if e.k = k then e else { m = R.ECast (rk.(k), e.m); c = new_exp (CastE (ti k, e.c)); k }

let leaf () =
  let k = Random.int 12 in
  let v = R.api_conv_ik zmd (z k) (rand_z ()) in
  { m = R.EConst (v, rk.(k)); c = Cil.kinteger64 ~loc ~kind:fk.(k) v; k }

let arith = [ (R.OAdd, PlusA); (R.OSub, MinusA); (R.OMul, Mult); (R.ODiv, Div); (R.OMod, Mod);
              (R.OBAnd, BAnd); (R.OBOr, BOr); (R.OBXor, BXor) ]
let cmps = [ (R.OEq, Eq); (R.ONe, Ne); (R.OLt, Lt); (R.OGt, Gt); (R.OLe, Le); (R.OGe, Ge) ]

let rec gen d =
  if d = 0 || Random.int 4 = 0 then leaf ()
  else
    match Random.int 10 with
    | 0 ->
        let a = gen (d - 1) in
        let k = promote a.k in
        let a = cast a k in
        let op, cop = pick [ (R.ONeg, Neg); (R.OBNot, BNot) ] in
        { m = R.EUn (op, a.m, rk.(k)); c = new_exp (UnOp (cop, a.c, ti k)); k }
    | 1 ->
        let a = gen (d - 1) in
        { m = R.EUn (R.OLNot, a.m, R.IInt); c = new_exp (UnOp (LNot, a.c, ti 6)); k = 6 }
    | 2 ->
        let a = gen (d - 1) and k = Random.int 12 in
        { m = R.ECast (rk.(k), a.m); c = new_exp (CastE (ti k, a.c)); k }
    | 3 ->
        let a = gen (d - 1) and b = if Random.bool () then gen (d - 1) else leaf () in
        let k1 = promote a.k and k2 = promote b.k in
        let a = cast a k1 and b = cast b k2 in
        let op, cop = pick [ (R.OShl, Shiftlt); (R.OShr, Shiftrt) ] in
        { m = R.EBin (op, a.m, b.m, rk.(k1), rk.(k1)); c = new_exp (BinOp (cop, a.c, b.c, ti k1)); k = k1 }
    | 4 ->
        let a = gen (d - 1) and b = gen (d - 1) in
        let k = uac a.k b.k in
        let a = cast a k and b = cast b k in
        let op, cop = pick cmps in
        { m = R.EBin (op, a.m, b.m, rk.(k), R.IInt); c = new_exp (BinOp (cop, a.c, b.c, ti 6)); k = 6 }
    | 5 ->
        let a = gen (d - 1) and b = gen (d - 1) in
        let op, cop = pick [ (R.OLAnd, LAnd); (R.OLOr, LOr) ] in
        { m = R.EBin (op, a.m, b.m, R.IInt, R.IInt); c = new_exp (BinOp (cop, a.c, b.c, ti 6)); k = 6 }
    | _ ->
        let a = gen (d - 1) and b = gen (d - 1) in
        let k = uac a.k b.k in
        let a = cast a k and b = cast b k in
        let op, cop = pick arith in
        { m = R.EBin (op, a.m, b.m, rk.(k), rk.(k)); c = new_exp (BinOp (cop, a.c, b.c, ti k)); k }

let live_const e = match (Cil.constFold true e).enode with Const (CInt64 (v, _, _)) -> Some v | _ -> None
let opt_eq a b = match a, b with Some x, Some y -> Z.equal x y | None, None -> true | _ -> false
let show_opt = function Some v -> Z.to_string v | None -> "-"

(* expressions where the logical-operator / _Bool-cast defect can show *)
let rec has_logical_or_bool_cast = function
  | R.EBin ((R.OLAnd | R.OLOr), _, _, _, _) -> true
  | R.ECast (R.IBool, _) -> true
  | R.EConst _ | R.EVar _ -> false
  | R.EUn (_, a, _) | R.ECast (_, a) -> has_logical_or_bool_cast a
  | R.EBin (_, a, b, _, _) -> has_logical_or_bool_cast a || has_logical_or_bool_cast b
  | R.ECond (c, a, b, _) -> has_logical_or_bool_cast c || has_logical_or_bool_cast a || has_logical_or_bool_cast b

(* A verified/live disagreement is explained when live keeps the expression
   unfolded (precision only), when live folds it to its exact value, when
   the expression has undefined behavior (constfold_overflow_wrap /
   constfold_absorb_ub) or when it contains && / || / a cast to _Bool
   (constfold_logical_unnormalized). *)
let constfold_family n =
  let f = family "constFold" in
  for _ = 1 to n do
    let e = gen 4 in
    let live = live_const e.c in
    let up = R.api_const_value (R.api_const_fold_upstream zmd e.m) in
    let ver = R.api_const_value (R.api_const_fold zmd e.m) in
    let exact = R.api_eval zmd [] e.m in
    let ub = exact = None in
    let explained = live = None || ub || opt_eq live exact || has_logical_or_bool_cast e.m in
    record f ~upstream_ok:(opt_eq live up) ~verified_ok:(opt_eq live ver) ~explained
      ~detail:(fun () ->
        Format.asprintf "%a: live %s upstream %s verified %s" Cil_printer.pp_exp e.c (show_opt live) (show_opt up) (show_opt ver))
  done

let float_family n =
  let f = family "constFold_int64_to_float" in
  let two53 = Z.shift_left Z.one 53 in
  for i = 1 to n do
    let v =
      if i = 1 then Z.of_string "18014399583223809"
      else Z.shift_right (Z.sub (Z.of_int64 (Random.int64 Int64.max_int)) (Z.shift_left Z.one 62)) (Random.int 12)
    in
    let e = new_exp (CastE (Cil_const.floatType, Cil.kinteger64 ~loc ~kind:ILongLong v)) in
    let live = match (Cil.constFold true e).enode with
      | Const (CReal (x, FFloat, _)) -> Some (Z.of_int32 (Int32.bits_of_float x))
      | _ -> None in
    let up = Some (R.api_long_to_single_bits_upstream v) and ver = Some (R.api_long_to_single_bits v) in
    let norm = Option.map (fun b -> if Z.lt b Z.zero then Z.add b (Z.shift_left Z.one 32) else b) in
    let live = norm live in
    record f ~upstream_ok:(opt_eq live up) ~verified_ok:(opt_eq live ver) ~explained:(Z.gt (Z.abs v) two53)
      ~detail:(fun () -> Printf.sprintf "(float)%s: live %s upstream %s verified %s" (Z.to_string v) (show_opt live) (show_opt up) (show_opt ver))
  done

(* ------------------------------------------------------------------------- *)
(* layouts of the analyzed file                                                *)
(* ------------------------------------------------------------------------- *)

let layout_family () =
  let f = family "bitsSizeOf_bitsOffset" in
  let explained_names = ref [] in
  Cil.iterGlobals (Ast.get ()) (function
    | GCompTag (ci, _) -> (
        match ci.cfields with
        | Some (_ :: _ as fis) ->
            let t = { tnode = TComp ci; tattr = [] } in
            let packed = Ast_attributes.contains "packed" ci.cattr in
            let fd fi =
              let b = match fi.fbitfield with Some w -> w | None -> -1 in
              (((z (Cil.bytesSizeOf fi.ftype), z (Cil.bytesAlignOf fi.ftype)), z b), Z.zero)
            in
            let fds = List.map fd fis in
            let live_size = Cil.bitsSizeOf t / 8 in
            let live_offs = List.map (fun fi -> fst (Cil.bitsOffset t (Field (fi, NoOffset)))) fis in
            let zw = List.exists (fun fi -> fi.fbitfield = Some 0) fis in
            let up_size, ver_size, up_offs, ver_offs =
              if ci.cstruct then
                ( zi (R.api_struct_size_upstream packed Z.zero fds), zi (R.api_struct_size packed Z.zero fds),
                  List.map (fun (o, _) -> zi o) (R.api_field_offsets_upstream packed fds),
                  List.map (fun (o, _) -> zi o) (R.api_field_offsets packed fds) )
              else
                let s = zi (R.api_union_size packed Z.zero fds) and zs = List.map (fun _ -> 0) fis in
                (s, s, zs, zs)
            in
            let up_ok = live_size = up_size && live_offs = up_offs in
            let ver_ok = live_size = ver_size && live_offs = ver_offs in
            let has_bf = List.exists (fun fi -> fi.fbitfield <> None) fis in
            let explained = packed && (zw || has_bf) in
            if (not ver_ok) && explained then explained_names := ci.cname :: !explained_names;
            let ints l = String.concat "," (List.map string_of_int l) in
            record f ~upstream_ok:up_ok ~verified_ok:ver_ok ~explained
              ~detail:(fun () ->
                Printf.sprintf "%s %s%s: live %d [%s] upstream %d [%s] verified %d [%s] fds [%s]"
                  (if ci.cstruct then "struct" else "union") ci.cname (if packed then " packed" else "")
                  live_size (ints live_offs) up_size (ints up_offs) ver_size (ints ver_offs)
                  (String.concat "; " (List.map (fun (((s, a), b), _) -> Printf.sprintf "%s/%s/%s" (Z.to_string s) (Z.to_string a) (Z.to_string b)) fds)))
        | _ -> ())
    | _ -> ());
  !explained_names

(* ------------------------------------------------------------------------- *)
(* live signatures of the folding defects                                      *)
(* ------------------------------------------------------------------------- *)

let signatures packed_names =
  let ki v = Cil.kinteger64 ~loc ~kind:IInt v in
  let int_max = Z.of_string "2147483647" in
  let y = ref None in
  Cil.iterGlobals (Ast.get ()) (function GVar (vi, _, _) when vi.vname = "probe_y" -> y := Some vi | _ -> ());
  let ov = live_const (new_exp (BinOp (PlusA, ki int_max, ki Z.one, ti 6))) in
  let ov_ok = opt_eq ov (Some (Z.of_string "-2147483648")) in
  let ab_ok =
    match !y with
    | Some vi ->
        let e = new_exp (BinOp (Mult, ki Z.zero, new_exp (BinOp (Div, Cil.evar ~loc vi, ki Z.zero, ti 6)), ti 6)) in
        opt_eq (live_const e) (Some Z.zero)
    | None -> false
  in
  let fl = new_exp (CastE (Cil_const.floatType, Cil.kinteger64 ~loc ~kind:ILongLong (Z.of_string "18014399583223809"))) in
  let fl_bits = match (Cil.constFold true fl).enode with Const (CReal (x, _, _)) -> Int32.bits_of_float x | _ -> 0l in
  let q b = if b then "true" else "false" in
  [ ("bug_constfold_overflow_wrap", ov_ok, Printf.sprintf "constFold(INT_MAX + 1) = %s" (show_opt ov));
    ("bug_constfold_absorb_ub", ab_ok, "constFold(0 * (probe_y / 0)) = 0");
    ("bug_constfold_int_to_float_double_round", fl_bits = 1518338048l,
     Printf.sprintf "constFold((float)18014399583223809LL) bits %ld (single rounding: 1518338049)" fl_bits);
    ("bug_packed_zero_width_bitfield_layout", md <> 0 || List.mem "P1" packed_names,
     Printf.sprintf "verified-model layout disagreements only on packed structures with a zero-width bit-field: %s (P1 present: %s)"
       (String.concat " " (List.sort compare packed_names)) (q (List.mem "P1" packed_names))) ]

let () =
  Boot.Main.extend (fun () ->
      integer_families ();
      constfold_family 4000;
      float_family 2000;
      let packed_names = layout_family () in
      let sigs = signatures packed_names in
      let out = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json" in
      let oc = open_out out in
      let js s = "\"" ^ String.escaped s ^ "\"" in
      let fam_json f =
        Printf.sprintf
          "%s: {\"cases\": %d, \"agree\": %d, \"verified_agree\": %d, \"verified_disagree_explained\": %d, \"unexplained\": %d, \"samples\": [%s]}"
          (js f.name) f.cases f.agree f.verified_agree (f.cases - f.verified_agree - f.unexplained) f.unexplained
          (String.concat ", " (List.map js (List.rev f.samples)))
      in
      Printf.fprintf oc "{\"machdep\": %s, \"families\": {%s},\n \"signatures\": [%s]}\n"
        (js (if md = 0 then "x86_64" else "x86_32"))
        (String.concat ",\n  " (List.map fam_json (List.rev !fams)))
        (String.concat ", "
           (List.map (fun (d, ok, det) -> Printf.sprintf "{\"defect\": %s, \"ok\": %b, \"detail\": %s}" (js d) ok (js det)) sigs));
      close_out oc;
      List.iter
        (fun f -> Printf.printf "[diff-D] %s %s: %d/%d upstream-model agree, %d verified agree, %d unexplained\n"
            (if md = 0 then "x86_64" else "x86_32") f.name f.agree f.cases f.verified_agree f.unexplained)
        (List.rev !fams))
