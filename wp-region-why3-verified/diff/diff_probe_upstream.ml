(* Part D: in-process probe of the live Frama-C Alias plug-in
   (frama-c-alias.core), loaded with -load-module. On the current file it
   runs Alias.Analysis.compute (), then queries the Alias API at the end of
   main:
   - Alias.API.Function.alias_sets_lvals: the may-alias sets, printed with
     Printer.pp_lval (compared by diff_driver.py partd with the sets printed
     by the CLI in Part C, with the run-time targets and with the extracted
     model);
   - Alias.API.Function.are_aliased on every pair of pointer-typed locals.
   Writes one JSON line to $DIFF_D_OUT, named $DIFF_D_NAME; an exception of
   the analysis is recorded as "error". *)

open Frama_c_kernel
open Cil_types

let out_file = try Sys.getenv "DIFF_D_OUT" with Not_found -> "probe_d.jsonl"
let name = try Sys.getenv "DIFF_D_NAME" with Not_found -> "unknown"

let esc s =
  let b = Buffer.create (String.length s) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' | '\r' | '\t' -> Buffer.add_char b ' '
      | c -> Buffer.add_char b c)
    s;
  "\"" ^ Buffer.contents b ^ "\""

let write line =
  let oc = open_out_gen [ Open_wronly; Open_creat; Open_append ] 0o644 out_file in
  output_string oc (line ^ "\n");
  close_out oc

let probe () =
  Alias.Analysis.compute ();
  let kf = Globals.Functions.find_by_name "main" in
  let sets = Alias.API.Function.alias_sets_lvals ~kf in
  let show lv = Format.asprintf "%a" Printer.pp_lval lv in
  let sets_json =
    List.map
      (fun s -> "[" ^ String.concat "," (List.map (fun lv -> esc (show lv)) (Alias.API.LSet.elements s)) ^ "]")
      sets
  in
  let fd = Kernel_function.get_definition kf in
  let ptrs = List.filter (fun v -> Ast_types.C.is_ptr v.vtype) fd.slocals in
  let rec pairs = function [] -> [] | v :: tl -> List.map (fun w -> (v, w)) tl @ pairs tl in
  let aa =
    List.map
      (fun (v, w) ->
        Printf.sprintf "[%s,%s,%b]" (esc v.vname) (esc w.vname)
          (Alias.API.Function.are_aliased ~kf (Cil.var v) (Cil.var w)))
      (pairs ptrs)
  in
  Printf.sprintf "{\"name\":%s,\"sets\":[%s],\"are_aliased\":[%s]}" (esc name) (String.concat "," sets_json)
    (String.concat "," aa)

let () =
  Boot.Main.extend (fun () ->
      let line =
        try probe () with e -> Printf.sprintf "{\"name\":%s,\"error\":%s}" (esc name) (esc (Printexc.to_string e))
      in
      write line;
      Printf.printf "[diff-D] in-process Alias probe of %s written to %s\n" name out_file)
