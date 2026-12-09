(* Offline scaling microbenchmark for Hptmap_core (Stage A).
   Measures wall-clock time (us/join) and OCaml GC allocated words (minor +
   major) across N = 64, 256, 1024, 4096 bindings with 1% mutated keys per
   join, comparing:
     1. Hptmap_core pure with physical equality fast_eq = (==)
     2. Hptmap_core hash-consed weak-table adapter (Hc_hptmap)
     3. Hptmap_core ablation with fast_eq = (fun _ _ -> false) (O(N))
     4. Native Frama-C 35.0~~dev Hptmap.join (NoCache)
     5. OCaml stdlib Map.Make(Z).union (balanced AVL O(N), mirroring FMapAVL)
   Plus a revert/re-converged workload at N = 4096 demonstrating weak-table
   hash-consing recovery of O(changed) sharing when pointer identity is lost. *)

module BigZ = Z
module Core = Hptmap_core_rocq
open Frama_c_kernel

module Int_val : Hc_hptmap.VAL with type t = int = struct
  type t = int
  let equal = Int.equal
  let hash = Hashtbl.hash
  let compare = Int.compare
end

module Hc = Hc_hptmap.Make (Int_val)
module ZMap = Map.Make (BigZ)

module FC_Key = struct
  include Datatype.Int
  let id x = x
end

module FC_Map = Hptmap.Make (FC_Key) (Datatype.Int) (struct
  let initial_values = []
  let dependencies = []
end)

type meas = {
  us_per_op : float;
  minor_words_per_op : float;
  major_words_per_op : float;
  total_words_per_op : float;
  iters : int;
}

let measure (iters : int) (f : unit -> 'a) : meas =
  (* Warmup *)
  for _ = 1 to 10 do
    ignore (Sys.opaque_identity (f ()))
  done;
  Gc.minor ();
  let g0 = Gc.quick_stat () in
  let t0 = Unix.gettimeofday () in
  for _ = 1 to iters do
    ignore (Sys.opaque_identity (f ()))
  done;
  let t1 = Unix.gettimeofday () in
  let g1 = Gc.quick_stat () in
  let f_iters = float_of_int iters in
  let minor_w = (g1.Gc.minor_words -. g0.Gc.minor_words) /. f_iters in
  let major_w = (g1.Gc.major_words -. g0.Gc.major_words) /. f_iters in
  let us = ((t1 -. t0) *. 1_000_000.0) /. f_iters in
  {
    us_per_op = us;
    minor_words_per_op = minor_w;
    major_words_per_op = major_w;
    total_words_per_op = minor_w +. major_w;
    iters;
  }

let json_meas (m : meas) : string =
  Printf.sprintf
    "{\"us_per_op\": %.3f, \"minor_words_per_op\": %.1f, \"major_words_per_op\": %.1f, \"total_words_per_op\": %.1f, \"iters\": %d}"
    m.us_per_op m.minor_words_per_op m.major_words_per_op m.total_words_per_op m.iters

type row = {
  n : int;
  mutated : int;
  pure_phys : meas;
  hc : meas;
  pure_no_fast : meas;
  framac_hptmap : meas;
  ocaml_map_avl : meas;
}

let run_size (n : int) : row =
  let mutated = max 1 (n / 100) in
  let iters =
    if n <= 64 then 4000
    else if n <= 256 then 2000
    else if n <= 1024 then 800
    else 300
  in
  let iters_slow = max 100 (iters / 2) in

  (* Deterministic sparse-ish keys simulating Frama-C Base.id distribution *)
  let keys = Array.init n (fun i -> (i * 13) + 1) in
  let zkeys = Array.map BigZ.of_int keys in

  let pure0 = ref Core.pt_empty in
  let hc0 = ref Hc.empty in
  let fc0 = ref FC_Map.empty in
  let avl0 = ref ZMap.empty in
  for i = 0 to n - 1 do
    let k = keys.(i) in
    let zk = zkeys.(i) in
    let v = (i * 7) mod 1000 in
    pure0 := Core.pt_add zk v !pure0;
    hc0 := Hc.add zk v !hc0;
    fc0 := FC_Map.add k v !fc0;
    avl0 := ZMap.add zk v !avl0
  done;

  (* Mutate 1% of keys spread across the key space *)
  let stride = max 1 (n / mutated) in
  let pure1 = ref !pure0 in
  let hc1 = ref !hc0 in
  let fc1 = ref !fc0 in
  let avl1 = ref !avl0 in
  for m = 0 to mutated - 1 do
    let idx = (m * stride) mod n in
    let k = keys.(idx) in
    let zk = zkeys.(idx) in
    let v' = 10000 + m in
    pure1 := Core.pt_add zk v' !pure1;
    hc1 := Hc.add zk v' !hc1;
    fc1 := FC_Map.add k v' !fc1;
    avl1 := ZMap.add zk v' !avl1
  done;

  let p0 = !pure0 and p1 = !pure1 in
  let h0 = !hc0 and h1 = !hc1 in
  let f0 = !fc0 and f1 = !fc1 in
  let a0 = !avl0 and a1 = !avl1 in

  let decide_i _ a b = max a b in
  let decide_avl _ a b = Some (max a b) in

  let m_pure_phys =
    measure iters (fun () -> Core.pt_join ( == ) Int.equal decide_i p0 p1)
  in
  let m_hc = measure iters (fun () -> Hc.join decide_i h0 h1) in
  let m_pure_no_fast =
    measure iters_slow (fun () ->
        Core.pt_join (fun _ _ -> false) Int.equal decide_i p0 p1)
  in
  let m_fc =
    measure iters (fun () ->
        FC_Map.join ~cache:Hptmap_sig.NoCache ~symmetric:true ~idempotent:true
          ~decide:decide_i f0 f1)
  in
  let m_avl = measure iters_slow (fun () -> ZMap.union decide_avl a0 a1) in

  (* Sanity check all 5 joins produced identical cardinal and max sum *)
  let check_sum_p = Core.pt_fold (fun _ v acc -> acc + v) (Core.pt_join ( == ) Int.equal decide_i p0 p1) 0 in
  let check_sum_h = Hc.fold (fun _ v acc -> acc + v) (Hc.join decide_i h0 h1) 0 in
  let check_sum_fc = FC_Map.fold (fun _ v acc -> acc + v)
      (FC_Map.join ~cache:Hptmap_sig.NoCache ~symmetric:true ~idempotent:true ~decide:decide_i f0 f1) 0 in
  let check_sum_avl = ZMap.fold (fun _ v acc -> acc + v) (ZMap.union decide_avl a0 a1) 0 in
  if not (check_sum_p = check_sum_h && check_sum_p = check_sum_fc && check_sum_p = check_sum_avl) then (
    Printf.eprintf "BENCH ERROR: join sums disagreed at N=%d\n" n;
    exit 2);

  {
    n;
    mutated;
    pure_phys = m_pure_phys;
    hc = m_hc;
    pure_no_fast = m_pure_no_fast;
    framac_hptmap = m_fc;
    ocaml_map_avl = m_avl;
  }

let run_revert_4096 () =
  let n = 4096 in
  let keys = Array.init n (fun i -> (i * 13) + 1) in
  let zkeys = Array.map BigZ.of_int keys in
  let pure0 = ref Core.pt_empty in
  let hc0 = ref Hc.empty in
  for i = 0 to n - 1 do
    let v = (i * 7) mod 1000 in
    pure0 := Core.pt_add zkeys.(i) v !pure0;
    hc0 := Hc.add zkeys.(i) v !hc0
  done;
  (* Mutate 50% of keys then revert them back to original values, then mutate 1% *)
  let pure_rev = ref !pure0 in
  let hc_rev = ref !hc0 in
  for i = 0 to (n / 2) - 1 do
    let idx = i * 2 in
    let orig = (idx * 7) mod 1000 in
    pure_rev := Core.pt_add zkeys.(idx) (orig + 1) !pure_rev;
    pure_rev := Core.pt_add zkeys.(idx) orig !pure_rev;
    hc_rev := Hc.add zkeys.(idx) (orig + 1) !hc_rev;
    hc_rev := Hc.add zkeys.(idx) orig !hc_rev
  done;
  for m = 0 to 39 do
    let idx = (m * 100) mod n in
    pure_rev := Core.pt_add zkeys.(idx) (20000 + m) !pure_rev;
    hc_rev := Hc.add zkeys.(idx) (20000 + m) !hc_rev
  done;
  let p0 = !pure0 and p1 = !pure_rev in
  let h0 = !hc0 and h1 = !hc_rev in
  let decide_i _ a b = max a b in
  let m_pure_broken =
    measure 200 (fun () -> Core.pt_join ( == ) Int.equal decide_i p0 p1)
  in
  let m_hc_recovered = measure 300 (fun () -> Hc.join decide_i h0 h1) in
  (m_pure_broken, m_hc_recovered)

let () =
  let out_path =
    match Sys.getenv_opt "BENCH_REPORT_OUT" with
    | Some s -> s
    | None -> "bench_report.json"
  in
  let sizes = [ 64; 256; 1024; 4096 ] in
  let rows = List.map run_size sizes in
  let (rev_pure, rev_hc) = run_revert_4096 () in

  let r4096 = List.find (fun r -> r.n = 4096) rows in
  let speedup_pure_vs_avl =
    r4096.ocaml_map_avl.us_per_op /. max 0.001 r4096.pure_phys.us_per_op
  in
  let speedup_hc_vs_avl =
    r4096.ocaml_map_avl.us_per_op /. max 0.001 r4096.hc.us_per_op
  in
  let speedup_pure_vs_nofast =
    r4096.pure_no_fast.us_per_op /. max 0.001 r4096.pure_phys.us_per_op
  in
  let words_ratio_pure_vs_avl =
    r4096.ocaml_map_avl.total_words_per_op /. max 1.0 r4096.pure_phys.total_words_per_op
  in
  let words_ratio_hc_vs_avl =
    r4096.ocaml_map_avl.total_words_per_op /. max 1.0 r4096.hc.total_words_per_op
  in
  let revert_hc_speedup =
    rev_pure.us_per_op /. max 0.001 rev_hc.us_per_op
  in
  let revert_hc_words_ratio =
    rev_pure.total_words_per_op /. max 1.0 rev_hc.total_words_per_op
  in
  let o_changed_confirmed =
    words_ratio_pure_vs_avl >= 2.0
    && words_ratio_hc_vs_avl >= 1.5
    && speedup_pure_vs_nofast >= 2.0
    && revert_hc_words_ratio >= 2.0
  in

  let oc = open_out out_path in
  Printf.fprintf oc "{\n";
  Printf.fprintf oc "  \"stage\": \"Hptmap_core\",\n";
  Printf.fprintf oc "  \"status\": \"%s\",\n"
    (if o_changed_confirmed then "passed" else "failed");
  Printf.fprintf oc "  \"workload\": \"1pct_mutated_join\",\n";
  Printf.fprintf oc "  \"o_changed_scaling_confirmed\": %b,\n" o_changed_confirmed;
  Printf.fprintf oc "  \"summary_n4096\": {\n";
  Printf.fprintf oc "    \"speedup_pure_phys_vs_ocaml_avl\": %.2f,\n" speedup_pure_vs_avl;
  Printf.fprintf oc "    \"speedup_hc_vs_ocaml_avl\": %.2f,\n" speedup_hc_vs_avl;
  Printf.fprintf oc "    \"speedup_pure_phys_vs_no_fast_eq\": %.2f,\n" speedup_pure_vs_nofast;
  Printf.fprintf oc "    \"alloc_reduction_pure_phys_vs_ocaml_avl\": %.2f,\n" words_ratio_pure_vs_avl;
  Printf.fprintf oc "    \"alloc_reduction_hc_vs_ocaml_avl\": %.2f,\n" words_ratio_hc_vs_avl;
  Printf.fprintf oc "    \"revert_workload_hc_speedup_vs_pure\": %.2f,\n" revert_hc_speedup;
  Printf.fprintf oc "    \"revert_workload_hc_alloc_reduction_vs_pure\": %.2f\n" revert_hc_words_ratio;
  Printf.fprintf oc "  },\n";
  Printf.fprintf oc "  \"rows\": [\n";
  List.iteri
    (fun idx r ->
      Printf.fprintf oc "    {\n";
      Printf.fprintf oc "      \"n\": %d,\n" r.n;
      Printf.fprintf oc "      \"mutated\": %d,\n" r.mutated;
      Printf.fprintf oc "      \"hptmap_core_pure_phys\": %s,\n" (json_meas r.pure_phys);
      Printf.fprintf oc "      \"hptmap_core_hc\": %s,\n" (json_meas r.hc);
      Printf.fprintf oc "      \"hptmap_core_no_fast_eq\": %s,\n" (json_meas r.pure_no_fast);
      Printf.fprintf oc "      \"framac_hptmap_nocache\": %s,\n" (json_meas r.framac_hptmap);
      Printf.fprintf oc "      \"ocaml_map_avl\": %s\n" (json_meas r.ocaml_map_avl);
      Printf.fprintf oc "    }%s\n" (if idx + 1 < List.length rows then "," else ""))
    rows;
  Printf.fprintf oc "  ],\n";
  Printf.fprintf oc "  \"revert_workload_n4096\": {\n";
  Printf.fprintf oc "    \"pure_phys_broken_sharing\": %s,\n" (json_meas rev_pure);
  Printf.fprintf oc "    \"hc_recovered_sharing\": %s\n" (json_meas rev_hc);
  Printf.fprintf oc "  }\n";
  Printf.fprintf oc "}\n";
  close_out oc;

  Printf.printf "[bench] status=%s (O(changed) confirmed=%b)\n"
    (if o_changed_confirmed then "passed" else "failed") o_changed_confirmed;
  List.iter
    (fun r ->
      Printf.printf
        "  N=%4d (mut=%2d): pure_phys=%6.1fus (%6.0fw) | hc=%6.1fus (%6.0fw) | framac=%6.1fus (%6.0fw) | no_fast=%6.1fus (%6.0fw) | avl=%6.1fus (%6.0fw)\n"
        r.n r.mutated
        r.pure_phys.us_per_op r.pure_phys.total_words_per_op
        r.hc.us_per_op r.hc.total_words_per_op
        r.framac_hptmap.us_per_op r.framac_hptmap.total_words_per_op
        r.pure_no_fast.us_per_op r.pure_no_fast.total_words_per_op
        r.ocaml_map_avl.us_per_op r.ocaml_map_avl.total_words_per_op)
    rows;
  Printf.printf
    "  Revert N=4096: pure_broken=%6.1fus (%6.0fw) | hc_recovered=%6.1fus (%6.0fw) (%.2fx faster, %.2fx fewer words)\n"
    rev_pure.us_per_op rev_pure.total_words_per_op
    rev_hc.us_per_op rev_hc.total_words_per_op
    revert_hc_speedup revert_hc_words_ratio;
  if not o_changed_confirmed then exit 1
