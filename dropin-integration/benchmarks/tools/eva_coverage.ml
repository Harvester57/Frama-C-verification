(* Frama-C module for verify_corpus.sh: after Eva has run, prints one line
   "COVERAGE <function> <reached statements> <total statements>" for every
   defined function, so that statement coverage of main can be gated on
   independently of the whole-program summary. *)
open Frama_c_kernel

let () =
  Boot.Main.extend (fun () ->
      if Eva.Analysis.is_computed () then
        Globals.Functions.iter (fun kf ->
            if Kernel_function.is_definition kf then begin
              let fd = Kernel_function.get_definition kf in
              let stmts = fd.Cil_types.sallstmts in
              let reached = List.filter Eva.Results.is_reachable stmts in
              Format.printf "COVERAGE %s %d %d@."
                (Kernel_function.get_name kf)
                (List.length reached) (List.length stmts);
              List.iter
                (fun s ->
                  if not (Eva.Results.is_reachable s) then
                    Format.printf "UNREACHED %s line %d@."
                      (Kernel_function.get_name kf)
                      (Fclib.Fileloc.line (Cil_datatype.Stmt.loc s)))
                stmts
            end))
