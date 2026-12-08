(* Part D: direct OCaml probe of the REAL upstream Eva Alarmset (Frama-C
   35.0~~dev, plugins/eva/src/alarmset.ml), compiled as a .cmxs against
   frama-c-eva.core and loaded with
     frama-c -load-module diff_probe_upstream.cmxs

   Alarms: Alarms.Dangling and Alarms.Uninitialized of two lvalues pd_x and
   pd_y (a0 = Dangling pd_x, a1 = Uninitialized pd_x, a2 = Dangling pd_y,
   a3 = Uninitialized pd_y). Alarm sets: base none or all, then Alarmset.set
   applied to a0, a1, a2 in this order with one of {unset, True, False,
   Unknown} (2 * 4^3 = 128 sets), plus Alarmset.singleton ~status of each
   alarm and status (12 sets). For every set: find a0..a3 and is_empty; for
   every ordered pair: union, inter (or Inconsistent) and combine (or the
   fatal error Alarmset.combine raises on inconsistent maps), each with
   find a0..a3 and is_empty. The same enumeration, in the same order, is run
   on the extracted model by diff_probe_extracted.ml (mode partd); the driver
   compares both outputs line by line.

   Also printed: the kernel's -warn-* defaults (EvaParameters.kernel_defaults)
   and the status algebra (Status.join / Status.inter on all 9 pairs).

   Environment: DIFF_UPSTREAM_OUT (output file). *)

open Frama_c_kernel
module A = Eva__Alarmset

let st = function A.True -> "T" | A.False -> "F" | A.Unknown -> "U"

let run () =
  let mk n = Cil.var (Cil.makeGlobalVar n (Cil_const.mk_tptr Cil_const.intType)) in
  let lx = mk "pd_x" and ly = mk "pd_y" in
  let alarms = [| Alarms.Dangling lx; Alarms.Uninitialized lx; Alarms.Dangling ly; Alarms.Uninitialized ly |] in
  let statuses = [| A.True; A.False; A.Unknown |] in
  let sets = ref [] in
  List.iter
    (fun base ->
      for c0 = 0 to 3 do
        for c1 = 0 to 3 do
          for c2 = 0 to 3 do
            let s = ref base in
            List.iteri
              (fun k c -> if c > 0 then s := A.set alarms.(k) statuses.(c - 1) !s)
              [ c0; c1; c2 ];
            sets := !s :: !sets
          done
        done
      done)
    [ A.none; A.all ];
  Array.iter
    (fun a -> Array.iter (fun status -> sets := A.singleton ~status a :: !sets) statuses)
    alarms;
  let sets = Array.of_list (List.rev !sets) in
  let show s =
    String.concat "" (Array.to_list (Array.map (fun a -> st (A.find a s)) alarms))
    ^ " " ^ if A.is_empty s then "1" else "0"
  in
  let out = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d_upstream.txt" in
  let oc = open_out out in
  let k = Kernel.(
      [ "signed_overflow", SignedOverflow.get (); "unsigned_overflow", UnsignedOverflow.get ();
        "signed_downcast", SignedDowncast.get (); "unsigned_downcast", UnsignedDowncast.get ();
        "pointer_downcast", PointerDowncast.get (); "left_shift_negative", LeftShiftNegative.get ();
        "right_shift_negative", RightShiftNegative.get (); "invalid_pointer", InvalidPointer.get ();
        "invalid_bool", InvalidBool.get () ]) in
  List.iter (fun (n, b) -> Printf.fprintf oc "K %s %b\n" n b) k;
  let sf = match Kernel.SpecialFloat.get () with "none" -> 0 | "nan" -> 1 | "non-finite" -> 2 | _ -> -1 in
  Printf.fprintf oc "K special_float %d\n" sf;
  Array.iter
    (fun x ->
      Array.iter
        (fun y ->
          Printf.fprintf oc "J %s%s %s\n" (st x) (st y) (st (A.Status.join x y));
          Printf.fprintf oc "N %s%s %s\n" (st x) (st y)
            (match A.Status.inter x y with `Value v -> st v | `Inconsistent -> "X"))
        statuses)
    statuses;
  let n = Array.length sets in
  Array.iteri (fun i s -> Printf.fprintf oc "S %d %s\n" i (show s)) sets;
  for i = 0 to n - 1 do
    for j = 0 to n - 1 do
      let s1 = sets.(i) and s2 = sets.(j) in
      Printf.fprintf oc "U %d %d %s\n" i j (show (A.union s1 s2));
      Printf.fprintf oc "I %d %d %s\n" i j
        (match A.inter s1 s2 with `Value r -> show r | `Inconsistent -> "X");
      Printf.fprintf oc "C %d %d %s\n" i j
        (match A.combine s1 s2 with r -> show r | exception Log.AbortFatal _ -> "X")
    done
  done;
  close_out oc;
  Printf.printf "[diff-D] upstream Alarmset probed: %d sets, %d pairs\n" n (n * n)

let () = Boot.Main.extend run
