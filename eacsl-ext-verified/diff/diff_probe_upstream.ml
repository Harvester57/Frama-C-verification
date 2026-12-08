(* Part D direct OCaml probe loaded into live Frama-C 35.0~~dev.
 * Cross-checks Frama-C's live Ival kernel operations (Ival.c_rem, Ival.c_div,
 * Ival.add_int) against extracted Eacsl_ext_core_rocq (inductive division
 * witness check and logic function unsigned-wrap interval check). *)

open Frama_c_kernel
module E = Eacsl_ext_core_rocq

let env_or key default =
  match Sys.getenv_opt key with Some v when v <> "" -> v | _ -> default

let () =
  let seed = int_of_string (env_or "DIFF_SEED" "42") in
  let out_path = env_or "DIFF_UPSTREAM_OUT" "probe_d.json" in
  let rng = Random.State.make [| seed |] in

  (* 1. Compare Frama-C Ival.c_rem / Ival.c_div with Eacsl_ext_core_rocq
   *    api_half_odd_spec / api_half_odd_upstream over 500 values. *)
  let ind_total = ref 0 in
  let ind_agree = ref 0 in
  let ind_failures = ref [] in
  let iv2 = Ival.inject_singleton (Z.of_int 2) in
  for idx = 0 to 499 do
    let n =
      if idx < 10 then idx - 2
      else Random.State.int rng 10000 - 200
    in
    incr ind_total;
    let k = 2 * n + 1 in
    let ivk = Ival.inject_singleton (Z.of_int k) in
    let r_rem = Ival.min_and_max (Ival.c_rem ivk iv2) in
    let r_div = Ival.min_and_max (Ival.div ivk iv2) in
    let fc_exists_odd =
      n >= 0
      && (match r_rem with Some a, Some b -> Z.equal a Z.one && Z.equal b Z.one | _ -> false)
      && (match r_div with Some a, Some b -> Z.equal a (Z.of_int n) && Z.equal b (Z.of_int n) | _ -> false)
    in
    let rocq_spec = E.api_half_odd_spec (Z.of_int n) in
    let rocq_up = E.api_half_odd_upstream (Z.of_int n) in
    if fc_exists_odd = rocq_spec && not rocq_up then incr ind_agree
    else ind_failures := Printf.sprintf "n=%d fc=%b spec=%b up=%b" n fc_exists_odd rocq_spec rocq_up :: !ind_failures
  done;

  (* 2. Compare Frama-C Ival.add_int + 32-bit uint wrap against extracted
   *    api_logic_fn_eval / api_logic_fn_eval_upstream over 500 intervals. *)
  let wrap_total = ref 0 in
  let wrap_agree = ref 0 in
  let wrap_failures = ref [] in
  let mod32 = Z.of_string "4294967296" in
  let half_z = Z.of_string "2147483648" in
  let umax_z = Z.of_string "4294967295" in
  for idx = 0 to 499 do
    let x_str =
      if idx = 0 then "4294967295"
      else if idx < 20 then Int64.to_string (Int64.sub 4294967295L (Int64.of_int idx))
      else Int64.to_string (Int64.of_int (Random.State.int rng 1000000))
    in
    let k = if idx = 0 then 10 else Random.State.int rng 200 in
    incr wrap_total;
    let xz = Z.of_string x_str in
    let kz = Z.of_int k in
    let iv_exact = Ival.add_int (Ival.inject_singleton xz) (Ival.inject_singleton kz) in
    let exact_val =
      match Ival.min_and_max iv_exact with
      | Some mn, Some mx when Z.equal mn mx -> mn
      | _ -> failwith "unexpected non-singleton ival"
    in
    let fc_exact_lt = Z.lt exact_val (Z.of_int 100) in
    let fc_wrap_lt = Z.lt (Z.erem exact_val mod32) (Z.of_int 100) in
    let rocq_ver =
      E.api_logic_fn_eval
        Z.zero half_z half_z Z.zero Z.zero umax_z xz kz (Z.of_int 100)
    in
    let rocq_up =
      E.api_logic_fn_eval_upstream
        Z.zero half_z half_z Z.zero Z.zero umax_z xz kz (Z.of_int 100)
    in
    if rocq_ver = fc_exact_lt && rocq_up = fc_wrap_lt then incr wrap_agree
    else
      wrap_failures :=
        Printf.sprintf "x=%s k=%d fc_ex=%b ver=%b fc_wr=%b up=%b"
          x_str k fc_exact_lt rocq_ver fc_wrap_lt rocq_up
        :: !wrap_failures
  done;

  let json_list xs =
    "[" ^ String.concat ", " (List.map (fun s -> Printf.sprintf "%S" s) xs) ^ "]"
  in
  let oc = open_out out_path in
  Printf.fprintf oc
    "{\n  \"ind_total\": %d,\n  \"ind_agree\": %d,\n  \"ind_failures\": %s,\n  \"wrap_total\": %d,\n  \"wrap_agree\": %d,\n  \"wrap_failures\": %s\n}\n"
    !ind_total !ind_agree (json_list !ind_failures)
    !wrap_total !wrap_agree (json_list !wrap_failures);
  close_out oc;
  Printf.printf "[diff-D] direct probe: ind=%d/%d, wrap=%d/%d\n%!"
    !ind_agree !ind_total !wrap_agree !wrap_total
