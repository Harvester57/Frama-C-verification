(* Part C model side: the verification condition [WpVcApi.vc_at] of every
   seeded program at each of the 909 entry memories of its domain.
   An input is a model violation when the VC is false there; [vc_at_spec]
   makes that exactly "the body run from this input breaks the contract".
   Prints one JSON line per program. *)

module BigZ = Z
open Wp_vc_core_rocq

let z = BigZ.of_int

let () =
  let fe = api_fenv_of_list [] in
  List.iter
    (fun (name, fd) ->
      let viol = Buffer.create 256 and undecided = ref 0 and first = ref true in
      for a = -50 to 50 do
        for b = 1 to 9 do
          let m = api_mem_of_list [ ((0, BigZ.zero), z a); ((1, BigZ.zero), z b) ] in
          match api_vc_at fe fd m with
          | Some true -> ()
          | Some false ->
              if not !first then Buffer.add_char viol ',';
              first := false;
              Buffer.add_string viol (Printf.sprintf "[%d,%d]" a b)
          | None -> incr undecided
        done
      done;
      Printf.printf "{\"name\":\"%s\",\"viol\":[%s],\"undecided\":%d}\n" name (Buffer.contents viol) !undecided)
    Partc_corpus.progs
