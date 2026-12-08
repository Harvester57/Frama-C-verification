(* Part D: direct OCaml probe of the live Frama-C 35.0~~dev RTE plug-in,
   compiled as a .cmxs and loaded with
     frama-c -machdep gcc_x86_64 probe_cases.c -load-module diff_probe_upstream.cmxs

   For every function pc_* of probe_cases.c, the statement assigning the
   local r is passed to RteGen.Visit.iter_stmt (default flags, as -rte):
   the probe records the name and the invalid status of every alarm, the
   printed Alarms.create_predicate of every float_to_int alarm, and whether
   the generator raised (Z.Overflow, issue #197). The extracted harness
   computes the model's answer on the same statements (probe_e.json); the
   driver compares both.

   Environment: DIFF_UPSTREAM_OUT. *)

open Frama_c_kernel
open Cil_types

let q s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b " "
      | c when Char.code c < 32 || Char.code c > 126 -> Buffer.add_char b '?'
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let target_stmts kf =
  let acc = ref [] in
  let vis =
    object
      inherit Visitor.frama_c_inplace

      method! vstmt_aux s =
        (match s.skind with
         | Instr (Set ((Var vi, NoOffset), _, _)) when vi.vname = "r" -> acc := s :: !acc
         | _ -> ());
        Cil.DoChildren
    end
  in
  ignore (Visitor.visitFramacKf vis kf);
  List.rev !acc

let probe kf =
  let name = Kernel_function.get_name kf in
  match target_stmts kf with
  | [ s ] ->
    let alarms = ref [] and preds = ref [] in
    let crash =
      try
        RteGen.Visit.iter_stmt
          (fun _ _ ~invalid a ->
            alarms := (Alarms.get_name a, invalid) :: !alarms;
            if Alarms.get_name a = "float_to_int" then
              preds := Format.asprintf "%a" Printer.pp_predicate (Alarms.create_predicate a) :: !preds)
          kf s s;
        None
      with e -> Some (Printexc.to_string e)
    in
    Some
      (Printf.sprintf "{\"case\": %s, \"alarms\": [%s], \"f2i_predicates\": [%s], \"crash\": %s}" (q name)
         (String.concat ", "
            (List.map (fun (n, i) -> Printf.sprintf "[%s, %b]" (q n) i) (List.rev !alarms)))
         (String.concat ", " (List.map q (List.rev !preds)))
         (match crash with None -> "null" | Some m -> q m))
  | _ -> None

let run () =
  Ast.compute ();
  let out = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json" in
  let cases = ref [] in
  Globals.Functions.iter (fun kf ->
      let n = Kernel_function.get_name kf in
      if String.length n > 3 && String.sub n 0 3 = "pc_" && Kernel_function.is_definition kf then
        match probe kf with Some j -> cases := (n, j) :: !cases | None -> ());
  let cases = List.sort compare !cases in
  let oc = open_out out in
  Printf.fprintf oc "{\n  \"cases\": [\n    %s\n  ]\n}\n"
    (String.concat ",\n    " (List.map snd cases));
  close_out oc;
  Printf.printf "[diff-D] probed %d live RTE cases\n" (List.length cases)

let () = Boot.Main.extend run
