(* Lightweight profiling hook, loaded with -load-module in BOTH the native and
   the verified runs so that the measurement itself is symmetric.

   At process exit it writes the OCaml GC counters of [Gc.quick_stat] as one
   JSON object to the file named by DROPIN_GC_OUT (nothing is written when the
   variable is unset). It reads no analysis state and changes nothing. *)

let write_stats path =
  let s = Gc.quick_stat () in
  let oc = open_out path in
  Printf.fprintf oc
    "{\"minor_words\": %.0f, \"promoted_words\": %.0f, \"major_words\": %.0f, \
     \"minor_collections\": %d, \"major_collections\": %d, \
     \"compactions\": %d, \"heap_words\": %d, \"top_heap_words\": %d}\n"
    s.Gc.minor_words s.Gc.promoted_words s.Gc.major_words
    s.Gc.minor_collections s.Gc.major_collections s.Gc.compactions
    s.Gc.heap_words s.Gc.top_heap_words;
  close_out oc

let () =
  match Sys.getenv_opt "DROPIN_GC_OUT" with
  | None | Some "" -> ()
  | Some path -> at_exit (fun () -> try write_stats path with Sys_error _ -> ())
