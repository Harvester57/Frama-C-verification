(* Lightweight profiling hook, loaded with -load-module in BOTH the native and
   the verified runs so that the measurement itself is symmetric.

   Zero runtime overhead when neither DROPIN_GC_OUT nor DROPIN_PROFILE_OUT is
   set: no signal handlers, no GC alarms, and no Memprof hooks are installed.

   Environment variables:
   - DROPIN_GC_OUT=<path>
       At process exit writes Gc.quick_stat counters as one JSON object
       (backward-compatible with realworld-benchmark/analyze_bench.py).
   - DROPIN_PROFILE_OUT=<path>
       Enables statistical CPU sampling (via SIGPROF when launched under an
       ITIMER_PROF wrapper), Gc.Memprof minor/major/promotion allocation
       profiling with OCaml callstacks, major-GC time-series snapshots, and
       SIGTERM flushing (so timed-out runs still emit complete profiles).
   - DROPIN_PROFILE_ALLOC_RATE=<float>  (default 1e-5; 0 disables Memprof)
   - DROPIN_PROFILE_DEPTH=<int>         (default 24)
   - DROPIN_PROFILE_TOP=<int>           (default 80)
   - DROPIN_PROFILE_CPU_SIG=<0|1>       (default 1)
   - DROPIN_PROFILE_GC_ALARM=<0|1>      (default 1)

   Pure OCaml standard library (no external packages required) so it compiles
   under both standalone ocamlopt -shared and -package frama-c.kernel. *)

let start_cpu = Sys.time ()

let getenv_nonempty name =
  match Sys.getenv_opt name with
  | None | Some "" -> None
  | Some v -> Some v

let gc_out_path = getenv_nonempty "DROPIN_GC_OUT"
let profile_out_path = getenv_nonempty "DROPIN_PROFILE_OUT"

let enabled = Option.is_some profile_out_path

let parse_int_env name default =
  match getenv_nonempty name with
  | None -> default
  | Some s -> (try int_of_string s with Failure _ -> default)

let parse_float_env name default =
  match getenv_nonempty name with
  | None -> default
  | Some s -> (try float_of_string s with Failure _ -> default)

let parse_bool_env name default =
  match getenv_nonempty name with
  | None -> default
  | Some ("0" | "false" | "FALSE" | "no") -> false
  | Some _ -> true

(* ------------------------------------------------------------------------- *)
(* JSON serialization helpers                                                *)
(* ------------------------------------------------------------------------- *)

let json_escape s =
  let len = String.length s in
  let buf = Buffer.create (len + 8) in
  Buffer.add_char buf '"';
  for i = 0 to len - 1 do
    match String.unsafe_get s i with
    | '"' -> Buffer.add_string buf "\\\""
    | '\\' -> Buffer.add_string buf "\\\\"
    | '\b' -> Buffer.add_string buf "\\b"
    | '\012' -> Buffer.add_string buf "\\f"
    | '\n' -> Buffer.add_string buf "\\n"
    | '\r' -> Buffer.add_string buf "\\r"
    | '\t' -> Buffer.add_string buf "\\t"
    | c when Char.code c < 0x20 ->
      Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char buf c
  done;
  Buffer.add_char buf '"';
  Buffer.contents buf

let write_gc_stats path =
  let s = Gc.quick_stat () in
  let cpu_s = Sys.time () -. start_cpu in
  let oc = open_out path in
  Printf.fprintf oc
    "{\"minor_words\": %.0f, \"promoted_words\": %.0f, \"major_words\": %.0f, \
     \"minor_collections\": %d, \"major_collections\": %d, \
     \"compactions\": %d, \"heap_words\": %d, \"top_heap_words\": %d, \
     \"cpu_time_s\": %.6f}\n"
    s.Gc.minor_words s.Gc.promoted_words s.Gc.major_words
    s.Gc.minor_collections s.Gc.major_collections s.Gc.compactions
    s.Gc.heap_words s.Gc.top_heap_words cpu_s;
  close_out oc

(* ------------------------------------------------------------------------- *)
(* Programmatic spans & counters (zero overhead when [enabled = false])      *)
(* ------------------------------------------------------------------------- *)

type span_acc = {
  mutable calls : int;
  mutable total_s : float;
  mutable max_s : float;
}

let span_tbl : (string, span_acc) Hashtbl.t = Hashtbl.create 32
let counter_tbl : (string, int ref) Hashtbl.t = Hashtbl.create 32

let add_counter name delta =
  if enabled then
    match Hashtbl.find_opt counter_tbl name with
    | Some r -> r := !r + delta
    | None -> Hashtbl.add counter_tbl name (ref delta)

let incr_counter name = add_counter name 1

let record_span name dt =
  if enabled then
    match Hashtbl.find_opt span_tbl name with
    | Some a ->
      a.calls <- a.calls + 1;
      a.total_s <- a.total_s +. dt;
      if dt > a.max_s then a.max_s <- dt
    | None ->
      Hashtbl.add span_tbl name { calls = 1; total_s = dt; max_s = dt }

let time name f =
  if not enabled then f ()
  else
    let t0 = Sys.time () in
    Fun.protect
      ~finally:(fun () -> record_span name (Sys.time () -. t0))
      f

(* ------------------------------------------------------------------------- *)
(* Statistical CPU + Gc.Memprof + GC alarm profiler                          *)
(* ------------------------------------------------------------------------- *)

type alloc_acc = {
  mutable minor_samples : int;
  mutable minor_words : float;
  mutable major_samples : int;
  mutable major_words : float;
  mutable promoted_samples : int;
  mutable promoted_words : float;
}

let new_alloc_acc () = {
  minor_samples = 0;
  minor_words = 0.0;
  major_samples = 0;
  major_words = 0.0;
  promoted_samples = 0;
  promoted_words = 0.0;
}

let get_alloc_acc tbl key =
  match Hashtbl.find_opt tbl key with
  | Some a -> a
  | None ->
    let a = new_alloc_acc () in
    Hashtbl.add tbl key a;
    a

let add_int tbl key delta =
  match Hashtbl.find_opt tbl key with
  | Some r -> r := !r + delta
  | None -> Hashtbl.add tbl key (ref delta)

let slot_to_frame_and_file slot =
  let name =
    match Printexc.Slot.name slot with
    | Some n -> n
    | None -> "<unknown>"
  in
  match Printexc.Slot.location slot with
  | Some loc ->
    let frame = Printf.sprintf "%s@%s:%d" name loc.Printexc.filename loc.Printexc.line_number in
    (frame, loc.Printexc.filename)
  | None -> (name, "<unknown>")

let basename path =
  match String.rindex_opt path '/' with
  | Some i -> String.sub path (i + 1) (String.length path - i - 1)
  | None -> path

let is_self_frame frame file =
  let base = basename file in
  String.equal base "dropin_profile.ml"
  || (String.length frame >= 14 && String.sub frame 0 14 = "Dropin_profile")

let first_non_self_idx slots =
  let n = Array.length slots in
  let rec loop i =
    if i >= n then 0
    else
      let fr, fl = slot_to_frame_and_file slots.(i) in
      if is_self_frame fr fl then loop (i + 1) else i
  in
  loop 0

let format_chain_from slots start_idx max_frames =
  let len = Array.length slots - start_idx in
  let n = min len max_frames in
  if n <= 0 then "<empty>"
  else
    let parts = Array.init n (fun i ->
      let frame, _ = slot_to_frame_and_file slots.(start_idx + i) in
      frame)
    in
    String.concat " <- " (Array.to_list parts)

let format_chain slots max_frames = format_chain_from slots 0 max_frames

let cpu_self_frame : (string, int ref) Hashtbl.t = Hashtbl.create 512
let cpu_incl_frame : (string, int ref) Hashtbl.t = Hashtbl.create 512
let cpu_self_file : (string, int ref) Hashtbl.t = Hashtbl.create 128
let cpu_incl_file : (string, int ref) Hashtbl.t = Hashtbl.create 128
let cpu_chains : (string, int ref) Hashtbl.t = Hashtbl.create 1024
let cpu_total_samples = ref 0
let cpu_dropped_samples = ref 0

let alloc_self_frame : (string, alloc_acc) Hashtbl.t = Hashtbl.create 512
let alloc_incl_frame : (string, alloc_acc) Hashtbl.t = Hashtbl.create 512
let alloc_self_file : (string, alloc_acc) Hashtbl.t = Hashtbl.create 128
let alloc_incl_file : (string, alloc_acc) Hashtbl.t = Hashtbl.create 128
let alloc_chains : (string, alloc_acc) Hashtbl.t = Hashtbl.create 1024
let alloc_total_minor_samples = ref 0
let alloc_total_major_samples = ref 0
let alloc_total_promoted_samples = ref 0

type gc_snapshot = {
  snap_cpu_s : float;
  snap_minor_words : float;
  snap_promoted_words : float;
  snap_major_words : float;
  snap_minor_coll : int;
  snap_major_coll : int;
  snap_heap_words : int;
  snap_top_frame : string;
}

let gc_snapshots : gc_snapshot list ref = ref []
let gc_alarm_count = ref 0
let max_gc_snapshots = 256

let cpu_raw_buf : Printexc.raw_backtrace list ref = ref []
let cpu_raw_count = ref 0
let max_cpu_raw_buf = 200_000

let in_callback = ref false
let already_flushed = ref false
let memprof_active = ref false
let active_alloc_rate = ref 1e-5
let active_depth = ref 24
let active_top = ref 80

let record_cpu_backtrace bt =
  incr cpu_total_samples;
  match Printexc.backtrace_slots bt with
  | None -> ()
  | Some slots when Array.length slots = 0 -> ()
  | Some slots ->
    let start_i = first_non_self_idx slots in
    let top_frame, top_file = slot_to_frame_and_file slots.(start_i) in
    add_int cpu_self_frame top_frame 1;
    add_int cpu_self_file top_file 1;
    let chain = format_chain_from slots start_i 6 in
    add_int cpu_chains chain 1;
    let seen_frames = Hashtbl.create 16 in
    let seen_files = Hashtbl.create 8 in
    for i = start_i to Array.length slots - 1 do
      let fr, fl = slot_to_frame_and_file slots.(i) in
      if not (Hashtbl.mem seen_frames fr) then begin
        Hashtbl.add seen_frames fr ();
        add_int cpu_incl_frame fr 1
      end;
      if not (Hashtbl.mem seen_files fl) then begin
        Hashtbl.add seen_files fl ();
        add_int cpu_incl_file fl 1
      end
    done

let record_alloc ~is_major n_samples bt =
  let inv_rate =
    if !active_alloc_rate > 0.0 then 1.0 /. !active_alloc_rate else 0.0
  in
  let est_words = float_of_int n_samples *. inv_rate in
  if is_major then
    alloc_total_major_samples := !alloc_total_major_samples + n_samples
  else
    alloc_total_minor_samples := !alloc_total_minor_samples + n_samples;
  match Printexc.backtrace_slots bt with
  | None -> None
  | Some slots when Array.length slots = 0 -> None
  | Some slots ->
    let top_frame, top_file = slot_to_frame_and_file slots.(0) in
    let chain = format_chain slots 6 in
    let upd acc =
      if is_major then begin
        acc.major_samples <- acc.major_samples + n_samples;
        acc.major_words <- acc.major_words +. est_words
      end else begin
        acc.minor_samples <- acc.minor_samples + n_samples;
        acc.minor_words <- acc.minor_words +. est_words
      end
    in
    upd (get_alloc_acc alloc_self_frame top_frame);
    upd (get_alloc_acc alloc_self_file top_file);
    upd (get_alloc_acc alloc_chains chain);
    let seen_frames = Hashtbl.create 16 in
    let seen_files = Hashtbl.create 8 in
    Array.iter (fun s ->
      let fr, fl = slot_to_frame_and_file s in
      if not (Hashtbl.mem seen_frames fr) then begin
        Hashtbl.add seen_frames fr ();
        upd (get_alloc_acc alloc_incl_frame fr)
      end;
      if not (Hashtbl.mem seen_files fl) then begin
        Hashtbl.add seen_files fl ();
        upd (get_alloc_acc alloc_incl_file fl)
      end
    ) slots;
    if is_major then None
    else Some (top_frame, top_file, chain, n_samples)

let record_promote (top_frame, top_file, chain, n_samples) =
  let inv_rate =
    if !active_alloc_rate > 0.0 then 1.0 /. !active_alloc_rate else 0.0
  in
  let est_words = float_of_int n_samples *. inv_rate in
  alloc_total_promoted_samples := !alloc_total_promoted_samples + n_samples;
  let upd acc =
    acc.promoted_samples <- acc.promoted_samples + n_samples;
    acc.promoted_words <- acc.promoted_words +. est_words
  in
  upd (get_alloc_acc alloc_self_frame top_frame);
  upd (get_alloc_acc alloc_self_file top_file);
  upd (get_alloc_acc alloc_chains chain)

let top_n cmp n lst =
  let sorted = List.sort cmp lst in
  let rec take k acc = function
    | [] -> List.rev acc
    | _ when k <= 0 -> List.rev acc
    | x :: xs -> take (k - 1) (x :: acc) xs
  in
  take n [] sorted

let write_profile_report ~terminated_by path =
  (* Drain buffered CPU callstacks now that signals are disabled *)
  List.iter record_cpu_backtrace (List.rev !cpu_raw_buf);
  cpu_raw_buf := [];
  let s = Gc.quick_stat () in
  let cpu_s = Sys.time () -. start_cpu in
  let top_k = !active_top in
  let total_cpu = !cpu_total_samples in
  let inv_rate =
    if !active_alloc_rate > 0.0 then 1.0 /. !active_alloc_rate else 0.0
  in
  let oc = open_out path in
  let pr fmt = Printf.fprintf oc fmt in

  let emit_cpu_list field tbl =
    let items =
      Hashtbl.fold (fun k r acc -> (k, !r) :: acc) tbl []
      |> top_n (fun (_, a) (_, b) -> compare b a) top_k
    in
    pr "  %s: [\n" (json_escape field);
    List.iteri (fun i (k, v) ->
      let pct =
        if total_cpu > 0 then 100.0 *. float_of_int v /. float_of_int total_cpu
        else 0.0
      in
      let comma = if i + 1 < List.length items then "," else "" in
      pr "    {\"key\": %s, \"samples\": %d, \"pct\": %.2f}%s\n"
        (json_escape k) v pct comma
    ) items;
    pr "  ]"
  in

  let emit_alloc_list field tbl =
    let items =
      Hashtbl.fold (fun k a acc ->
        let tot = a.minor_words +. a.major_words in
        (k, a, tot) :: acc
      ) tbl []
      |> top_n (fun (_, _, a) (_, _, b) -> compare b a) top_k
    in
    let grand_minor = max 1.0 (float_of_int !alloc_total_minor_samples *. inv_rate) in
    let grand_major = max 1.0 (float_of_int !alloc_total_major_samples *. inv_rate) in
    let grand_prom = max 1.0 (float_of_int !alloc_total_promoted_samples *. inv_rate) in
    pr "  %s: [\n" (json_escape field);
    List.iteri (fun i (k, a, tot) ->
      let comma = if i + 1 < List.length items then "," else "" in
      pr
        "    {\"key\": %s, \"total_words\": %.0f, \"minor_words\": %.0f, \
         \"major_words\": %.0f, \"promoted_words\": %.0f, \
         \"minor_pct\": %.2f, \"major_pct\": %.2f, \"promoted_pct\": %.2f, \
         \"minor_samples\": %d, \"major_samples\": %d, \"promoted_samples\": %d}%s\n"
        (json_escape k) tot a.minor_words a.major_words a.promoted_words
        (100.0 *. a.minor_words /. grand_minor)
        (100.0 *. a.major_words /. grand_major)
        (100.0 *. a.promoted_words /. grand_prom)
        a.minor_samples a.major_samples a.promoted_samples comma
    ) items;
    pr "  ]"
  in

  pr "{\n";
  pr "  \"schema_version\": \"2.0\",\n";
  pr "  \"terminated_by\": %s,\n"
    (match terminated_by with None -> "null" | Some sig_name -> json_escape sig_name);
  pr "  \"cpu_time_s\": %.6f,\n" cpu_s;
  pr "  \"config\": {\"alloc_rate\": %.8g, \"depth\": %d, \"top\": %d},\n"
    !active_alloc_rate !active_depth top_k;
  pr "  \"gc\": {\n";
  pr "    \"minor_words\": %.0f,\n" s.Gc.minor_words;
  pr "    \"promoted_words\": %.0f,\n" s.Gc.promoted_words;
  pr "    \"major_words\": %.0f,\n" s.Gc.major_words;
  pr "    \"minor_collections\": %d,\n" s.Gc.minor_collections;
  pr "    \"major_collections\": %d,\n" s.Gc.major_collections;
  pr "    \"compactions\": %d,\n" s.Gc.compactions;
  pr "    \"heap_words\": %d,\n" s.Gc.heap_words;
  pr "    \"top_heap_words\": %d\n" s.Gc.top_heap_words;
  pr "  },\n";
  pr "  \"cpu_summary\": {\"total_samples\": %d, \"dropped_samples\": %d},\n"
    total_cpu !cpu_dropped_samples;
  pr "  \"alloc_summary\": {\n";
  pr "    \"minor_samples\": %d, \"est_minor_words\": %.0f,\n"
    !alloc_total_minor_samples (float_of_int !alloc_total_minor_samples *. inv_rate);
  pr "    \"major_samples\": %d, \"est_major_words\": %.0f,\n"
    !alloc_total_major_samples (float_of_int !alloc_total_major_samples *. inv_rate);
  pr "    \"promoted_samples\": %d, \"est_promoted_words\": %.0f\n"
    !alloc_total_promoted_samples (float_of_int !alloc_total_promoted_samples *. inv_rate);
  pr "  },\n";
  emit_cpu_list "cpu_self_by_frame" cpu_self_frame; pr ",\n";
  emit_cpu_list "cpu_incl_by_frame" cpu_incl_frame; pr ",\n";
  emit_cpu_list "cpu_self_by_file" cpu_self_file; pr ",\n";
  emit_cpu_list "cpu_incl_by_file" cpu_incl_file; pr ",\n";
  emit_cpu_list "cpu_top_chains" cpu_chains; pr ",\n";
  emit_alloc_list "alloc_self_by_frame" alloc_self_frame; pr ",\n";
  emit_alloc_list "alloc_incl_by_frame" alloc_incl_frame; pr ",\n";
  emit_alloc_list "alloc_self_by_file" alloc_self_file; pr ",\n";
  emit_alloc_list "alloc_incl_by_file" alloc_incl_file; pr ",\n";
  emit_alloc_list "alloc_top_chains" alloc_chains; pr ",\n";

  (* Programmatic spans *)
  let spans =
    Hashtbl.fold (fun k a acc -> (k, a) :: acc) span_tbl []
    |> List.sort (fun (_, a) (_, b) -> compare b.total_s a.total_s)
  in
  pr "  \"spans\": [\n";
  List.iteri (fun i (k, a) ->
    let comma = if i + 1 < List.length spans then "," else "" in
    pr "    {\"name\": %s, \"calls\": %d, \"total_s\": %.6f, \"max_s\": %.6f}%s\n"
      (json_escape k) a.calls a.total_s a.max_s comma
  ) spans;
  pr "  ],\n";

  (* Programmatic counters *)
  let counters =
    Hashtbl.fold (fun k r acc -> (k, !r) :: acc) counter_tbl []
    |> List.sort (fun (_, a) (_, b) -> compare b a)
  in
  pr "  \"counters\": {\n";
  List.iteri (fun i (k, v) ->
    let comma = if i + 1 < List.length counters then "," else "" in
    pr "    %s: %d%s\n" (json_escape k) v comma
  ) counters;
  pr "  },\n";

  (* Major-GC time-series snapshots *)
  let snaps = List.rev !gc_snapshots in
  pr "  \"gc_alarm_total\": %d,\n" !gc_alarm_count;
  pr "  \"gc_snapshots\": [\n";
  List.iteri (fun i sn ->
    let comma = if i + 1 < List.length snaps then "," else "" in
    pr
      "    {\"cpu_s\": %.4f, \"minor_words\": %.0f, \"promoted_words\": %.0f, \
       \"major_words\": %.0f, \"minor_collections\": %d, \"major_collections\": %d, \
       \"heap_words\": %d, \"top_frame\": %s}%s\n"
      sn.snap_cpu_s sn.snap_minor_words sn.snap_promoted_words
      sn.snap_major_words sn.snap_minor_coll sn.snap_major_coll
      sn.snap_heap_words (json_escape sn.snap_top_frame) comma
  ) snaps;
  pr "  ]\n";
  pr "}\n";
  close_out oc

let flush_all ~terminated_by =
  if not !already_flushed then begin
    already_flushed := true;
    in_callback := true;
    (try Sys.set_signal Sys.sigprof Sys.Signal_ignore with _ -> ());
    if !memprof_active then begin
      memprof_active := false;
      (try Gc.Memprof.stop () with _ -> ())
    end;
    (match gc_out_path with
     | Some path -> (try write_gc_stats path with Sys_error _ -> ())
     | None -> ());
    (match profile_out_path with
     | Some path -> (try write_profile_report ~terminated_by path with Sys_error _ -> ())
     | None -> ())
  end

let () =
  match profile_out_path, gc_out_path with
  | None, None ->
    (* Zero overhead when both env vars are unset. *)
    ()
  | None, Some path ->
    (* Lightweight GC-only mode (symmetric baseline benchmark). *)
    at_exit (fun () -> try write_gc_stats path with Sys_error _ -> ())
  | Some _, _ ->
    let alloc_rate = parse_float_env "DROPIN_PROFILE_ALLOC_RATE" 1e-5 in
    let depth = max 4 (min 64 (parse_int_env "DROPIN_PROFILE_DEPTH" 24)) in
    let top_k = max 10 (min 500 (parse_int_env "DROPIN_PROFILE_TOP" 80)) in
    let use_cpu_sig = parse_bool_env "DROPIN_PROFILE_CPU_SIG" true in
    let use_gc_alarm = parse_bool_env "DROPIN_PROFILE_GC_ALARM" true in
    active_alloc_rate := alloc_rate;
    active_depth := depth;
    active_top := top_k;
    if alloc_rate > 0.0 then begin
      let tracker :
        (string * string * string * int, unit) Gc.Memprof.tracker = {
        Gc.Memprof.alloc_minor = (fun info ->
          if !in_callback then None
          else begin
            in_callback := true;
            let res =
              try record_alloc ~is_major:false info.Gc.Memprof.n_samples info.Gc.Memprof.callstack
              with _ -> None
            in
            in_callback := false;
            res
          end);
        alloc_major = (fun info ->
          if !in_callback then None
          else begin
            in_callback := true;
            (try ignore (record_alloc ~is_major:true info.Gc.Memprof.n_samples info.Gc.Memprof.callstack)
             with _ -> ());
            in_callback := false;
            None
          end);
        promote = (fun data ->
          if !in_callback then None
          else begin
            in_callback := true;
            (try record_promote data with _ -> ());
            in_callback := false;
            None
          end);
        dealloc_minor = (fun _ -> ());
        dealloc_major = (fun _ -> ());
      } in
      ignore (Gc.Memprof.start ~sampling_rate:alloc_rate ~callstack_size:depth tracker);
      memprof_active := true
    end;
    if use_cpu_sig then begin
      Sys.set_signal Sys.sigprof (Sys.Signal_handle (fun _ ->
        if not !in_callback then begin
          if !cpu_raw_count < max_cpu_raw_buf then begin
            let bt = Printexc.get_callstack depth in
            cpu_raw_buf := bt :: !cpu_raw_buf;
            incr cpu_raw_count
          end else
            incr cpu_dropped_samples
        end))
    end;
    if use_gc_alarm then begin
      ignore (Gc.create_alarm (fun () ->
        if not !in_callback then begin
          in_callback := true;
          incr gc_alarm_count;
          if List.length !gc_snapshots < max_gc_snapshots then begin
            let s = Gc.quick_stat () in
            let bt = Printexc.get_callstack 8 in
            let top_fr =
              match Printexc.backtrace_slots bt with
              | Some slots when Array.length slots > 0 ->
                let i = first_non_self_idx slots in
                let fr, _ = slot_to_frame_and_file slots.(i) in
                fr
              | _ -> "<unknown>"
            in
            let snap = {
              snap_cpu_s = Sys.time () -. start_cpu;
              snap_minor_words = s.Gc.minor_words;
              snap_promoted_words = s.Gc.promoted_words;
              snap_major_words = s.Gc.major_words;
              snap_minor_coll = s.Gc.minor_collections;
              snap_major_coll = s.Gc.major_collections;
              snap_heap_words = s.Gc.heap_words;
              snap_top_frame = basename top_fr;
            } in
            gc_snapshots := snap :: !gc_snapshots
          end;
          in_callback := false
        end))
    end;
    Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ ->
      flush_all ~terminated_by:(Some "SIGTERM");
      exit 143));
    Sys.set_signal Sys.sigint (Sys.Signal_handle (fun _ ->
      flush_all ~terminated_by:(Some "SIGINT");
      exit 130));
    at_exit (fun () -> flush_all ~terminated_by:None)
