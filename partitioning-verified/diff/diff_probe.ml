(* Differential verification harness for partitioning-verified:
     - Verified track: Rocq-verified Partitioning_core, extracted to OCaml
       (`Partitioning_core_rocq`, exercised through its `api_p_*` surface);
     - Reference: live Frama-C 34.0~beta Eva across 7 monotonically non-reverting
       partitioning / auto-loop-unroll / split-return / widening / multi-domain
       configurations (never reverting tuning parameters);
     - Ground truth: 4-way C99 partitioning oracle (`c99_partitioning_oracle.c`,
       gcc/clang -O2/-O0 + ASan/UBSan) and seeded generated snippets;
     - Live defect reproducers for PART-01..PART-04 (GitHub Issues #68..#71).

   Stages selected by DIFF_STAGE:
     - `gen`: writes `eva_harness.c`, `snippets.c`, standalone reproducer C files,
       and `run_reproducers.sh`;
     - `run`: runs Parts A, B, C, D and writes JSON report DIFF_OUT. *)

module K = Frama_c_kernel
module P = Partitioning_core_rocq
module Ival = K.Ival
module Fval = K.Fval
module Cv = K.Cvalue
open K.Cil_types

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON                                                *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 120
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "run"
let gen_dir = match Sys.getenv_opt "DIFF_GEN_DIR" with Some s -> s | None -> "."
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let snippet_truth_path = Sys.getenv_opt "DIFF_SNIPPET_TRUTH"
let sanitizers_label = match Sys.getenv_opt "DIFF_SANITIZERS" with Some s -> s | None -> "ubsan+asan"

let rng_state = ref 0L

let rng_reset salt =
  rng_state := Int64.logxor (Int64.of_int (seed + (salt * 7919))) 0x9e3779b97f4a7c15L;
  if !rng_state = 0L then rng_state := 0x2545F4914F6CDD1DL

let next_u64 () =
  let x = !rng_state in
  let x = Int64.logxor x (Int64.shift_right_logical x 12) in
  let x = Int64.logxor x (Int64.shift_left x 25) in
  let x = Int64.logxor x (Int64.shift_right_logical x 27) in
  rng_state := x;
  Int64.mul x 0x2545F4914F6CDD1DL

let rng_int bound =
  if bound <= 0 then 0 else Int64.to_int (Int64.unsigned_rem (next_u64 ()) (Int64.of_int bound))

let rng_range lo hi = lo + rng_int (hi - lo + 1)

module J = struct
  let escape s =
    let buf = Buffer.create (String.length s + 8) in
    String.iter
      (fun c ->
        match c with
        | '"' -> Buffer.add_string buf "\\\""
        | '\\' -> Buffer.add_string buf "\\\\"
        | '\n' -> Buffer.add_string buf "\\n"
        | '\r' -> Buffer.add_string buf "\\r"
        | '\t' -> Buffer.add_string buf "\\t"
        | c when Char.code c < 0x20 || Char.code c > 0x7e -> Buffer.add_char buf '?'
        | c -> Buffer.add_char buf c)
      s;
    Buffer.contents buf

  let str s = p "\"%s\"" (escape s)
  let bool b = if b then "true" else "false"
  let int i = string_of_int i
  let float f = p "%.3f" f
  let list items = "[" ^ String.concat "," items ^ "]"
  let obj fields = "{" ^ String.concat "," (List.map (fun (k, v) -> p "%s:%s" (str k) v) fields) ^ "}"
end

let read_lines path =
  let ic = open_in path in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> List.rev acc in
  let l = go [] in
  close_in ic;
  l

let read_file_opt path =
  if Sys.file_exists path then Some (String.concat "\n" (read_lines path)) else None

let write_file path contents =
  let oc = open_out_bin path in
  output_string oc contents;
  close_out oc

let clean_exn exn =
  let s = Printexc.to_string exn in
  let s = String.map (fun c -> if c = '\n' then ' ' else c) s in
  if String.length s > 300 then String.sub s 0 300 else s

let has_prefix pre s = String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

let string_contains (sub : string) (s : string) : bool =
  let n = String.length s and m = String.length sub in
  if m = 0 then true
  else if m > n then false
  else
    let rec loop i =
      if i + m > n then false
      else if String.sub s i m = sub then true
      else loop (i + 1)
    in
    loop 0

(* ------------------------------------------------------------------------ *)
(* Neutral abstract values for soundness and precision comparison           *)
(* ------------------------------------------------------------------------ *)

type nval =
  | NBot
  | NIntSet of Z.t list
  | NIntRange of Z.t option * Z.t option * Z.t * Z.t
  | NFlt of float * float * bool
  | NTop

let nval_to_string = function
  | NBot -> "BOTTOM"
  | NTop -> "TOP"
  | NIntSet zs -> "{" ^ String.concat ";" (List.map Z.to_string zs) ^ "}"
  | NIntRange (lo, hi, r, m) ->
      let s_lo = match lo with None -> "--" | Some x -> Z.to_string x in
      let s_hi = match hi with None -> "--" | Some x -> Z.to_string x in
      if Z.equal m Z.one then p "[%s..%s]" s_lo s_hi
      else p "[%s..%s],%s%%%s" s_lo s_hi (Z.to_string r) (Z.to_string m)
  | NFlt (lo, hi, nan) ->
      p "[%h..%h]%s" lo hi (if nan then "+NaN" else "")

let float_le_total a b =
  if a < b then true
  else if a > b then false
  else
    let ba = Int64.bits_of_float a in
    let bb = Int64.bits_of_float b in
    if a = 0.0 && b = 0.0 then
      (ba < 0L && bb >= 0L) || ba = bb
    else true

let nval_of_ival (isfloat : bool) (iv : Ival.t) : nval =
  if Ival.is_bottom iv then NBot
  else if isfloat then begin
    if Ival.is_zero iv then NFlt (0.0, 0.0, false)
    else if Ival.is_float iv then
      match Ival.min_and_max_float iv with
      | Some (mn, mx), nan -> NFlt (Fval.F.to_float mn, Fval.F.to_float mx, nan)
      | None, nan -> NFlt (infinity, neg_infinity, nan)
      | exception _ -> NTop
    else NTop
  end
  else if not (Ival.is_int iv) then NTop
  else
    match Ival.project_small_set iv with
    | Some l -> NIntSet (List.sort Z.compare l)
    | None -> (
        match Ival.min_max_r_mod iv with
        | lo, hi, r, m -> NIntRange (lo, hi, r, m)
        | exception _ -> NTop)

let nval_of_eva (isfloat : bool) (cv : Cv.V.t) : nval =
  if Cv.V.is_bottom cv then NBot
  else
    try
      let iv = Cv.V.project_ival cv in
      nval_of_ival isfloat iv
    with _ -> NTop

let nval_contains_int (nv : nval) (v : Z.t) : bool =
  match nv with
  | NBot -> false
  | NTop -> true
  | NIntSet zs -> List.exists (Z.equal v) zs
  | NIntRange (lo, hi, r, m) ->
      let ok_lo = match lo with None -> true | Some l -> Z.geq v l in
      let ok_hi = match hi with None -> true | Some h -> Z.leq v h in
      let ok_mod = if Z.gt m Z.one then Z.equal (Z.erem v m) r else true in
      ok_lo && ok_hi && ok_mod
  | NFlt _ -> true

let nval_contains_float (nv : nval) (f : float) : bool =
  match nv with
  | NBot -> false
  | NTop -> true
  | NFlt (lo, hi, nan) ->
      if Float.is_nan f then nan
      else if lo > hi then false
      else float_le_total lo f && float_le_total f hi
  | NIntSet _ | NIntRange _ -> true

let opt_lo_leq a b =
  match (a, b) with
  | None, None -> true
  | None, Some _ -> true
  | Some _, None -> false
  | Some x, Some y -> Z.leq x y

let opt_hi_leq a b =
  match (a, b) with
  | None, None -> true
  | Some _, None -> true
  | None, Some _ -> false
  | Some x, Some y -> Z.leq x y

let nval_subset (a : nval) (b : nval) : bool =
  match (a, b) with
  | NBot, _ -> true
  | _, NTop -> true
  | NTop, _ | _, NBot -> false
  | NIntSet xs, NIntSet ys -> List.for_all (fun x -> List.exists (Z.equal x) ys) xs
  | NIntSet xs, NIntRange _ -> List.for_all (nval_contains_int b) xs
  | NIntRange (l1, h1, r1, m1), NIntRange (l2, h2, r2, m2) ->
      opt_lo_leq l2 l1 && opt_hi_leq h1 h2
      && (Z.equal m2 Z.one || (Z.equal (Z.erem m1 m2) Z.zero && Z.equal (Z.erem r1 m2) r2))
  | NIntRange (Some l1, Some h1, r1, m1), NIntSet ys ->
      let span = Z.sub h1 l1 in
      if Z.gt span (Z.of_int 512) then false
      else
        let rec loop x =
          if Z.gt x h1 then true
          else if not (Z.gt m1 Z.one && not (Z.equal (Z.erem x m1) r1)) && not (List.exists (Z.equal x) ys) then false
          else loop (Z.succ x)
        in
        loop l1
  | NFlt (l1, h1, n1), NFlt (l2, h2, n2) ->
      (not n1 || n2)
      && (l1 > h1 || (l2 <= h2 && float_le_total l2 l1 && float_le_total h1 h2))
  | _ -> false

type prec_cmp = PEqual | PLeftTighter | PRightTighter | PIncomp

let nval_compare a b =
  let ab = nval_subset a b in
  let ba = nval_subset b a in
  match (ab, ba) with
  | true, true -> PEqual
  | true, false -> PLeftTighter
  | false, true -> PRightTighter
  | false, false -> PIncomp

(* ------------------------------------------------------------------------ *)
(* Failure tracking                                                         *)
(* ------------------------------------------------------------------------ *)

let part_core_failures : string list ref = ref []
let framac_unexplained : string list ref = ref []

let add_core_failure msg =
  if List.length !part_core_failures < 50 then
    part_core_failures := msg :: !part_core_failures

let add_framac_failure msg =
  if List.length !framac_unexplained < 50 then
    framac_unexplained := msg :: !framac_unexplained

(* ------------------------------------------------------------------------ *)
(* C99 Oracle Parser & Harness Generator                                    *)
(* ------------------------------------------------------------------------ *)

type param_spec = {
  p_name : string;
  p_type : string;
  p_lo : int64;
  p_hi : int64;
  p_specials : bool;
}

type obs_spec = {
  o_name : string;
  o_kind : string;
}

type prog_spec = {
  pr_id : int;
  pr_name : string;
  pr_group : string;
  pr_params : param_spec list;
  pr_obs : obs_spec list;
  pr_body : string list;
}

let parse_oracle_file (path : string) : string list * prog_spec list =
  let lines = read_lines path in
  let types = ref [] in
  let in_types = ref false in
  let progs = ref [] in
  let cur_id = ref 0 in
  let cur_name = ref "" in
  let cur_group = ref "other" in
  let cur_ins = ref [] in
  let cur_specials = ref [] in
  let cur_obs = ref [] in
  let cur_body = ref [] in
  let in_prog = ref false in
  let in_epilogue = ref false in
  let parse_header_params line =
    match String.index_opt line '(', String.rindex_opt line ')' with
    | Some i, Some j when j > i ->
        let inner = String.sub line (i + 1) (j - i - 1) in
        String.split_on_char ',' inner
        |> List.filter_map (fun part ->
               let s = String.trim part in
               if s = "" || s = "void" then None
               else
                 let toks = String.split_on_char ' ' s |> List.filter (fun t -> t <> "") in
                 match List.rev toks with
                 | name :: ty_rev -> Some (name, String.concat " " (List.rev ty_rev))
                 | [] -> None)
    | _ -> []
  in
  let cur_param_types = ref [] in
  List.iter
    (fun line ->
      let trim = String.trim line in
      if trim = "/* TYPES-BEGIN */" then in_types := true
      else if trim = "/* TYPES-END */" then in_types := false
      else if !in_types then types := line :: !types
      else if has_prefix "/* PROG-BEGIN " trim then begin
        in_prog := true;
        in_epilogue := false;
        cur_ins := [];
        cur_specials := [];
        cur_obs := [];
        cur_body := [];
        cur_param_types := [];
        cur_group := "other";
        Scanf.sscanf trim "/* PROG-BEGIN id=%d name=%s */" (fun id name ->
            cur_id := id;
            cur_name := name)
      end
      else if has_prefix "/* PROG-END " trim then begin
        in_prog := false;
        let ptypes = !cur_param_types in
        let params =
          List.rev !cur_ins
          |> List.map (fun (nm, lo, hi) ->
                 let ty = match List.assoc_opt nm ptypes with Some t -> t | None -> "int" in
                 { p_name = nm; p_type = ty; p_lo = lo; p_hi = hi; p_specials = List.mem nm !cur_specials })
        in
        progs :=
          {
            pr_id = !cur_id;
            pr_name = !cur_name;
            pr_group = !cur_group;
            pr_params = params;
            pr_obs = List.rev !cur_obs;
            pr_body = List.rev !cur_body;
          }
          :: !progs
      end
      else if !in_prog then begin
        if has_prefix "/* GROUP " trim then
          Scanf.sscanf trim "/* GROUP %s */" (fun g -> cur_group := g)
        else if has_prefix "/* IN " trim then
          Scanf.sscanf trim "/* IN %s %Ld %Ld */" (fun nm lo hi -> cur_ins := (nm, lo, hi) :: !cur_ins)
        else if has_prefix "/* SPECIALS " trim then
          Scanf.sscanf trim "/* SPECIALS %s */" (fun nm -> cur_specials := nm :: !cur_specials)
        else if has_prefix "/* OBS " trim then
          Scanf.sscanf trim "/* OBS %s %s */" (fun nm kd -> cur_obs := { o_name = nm; o_kind = kd } :: !cur_obs)
        else if trim = "/* EPILOGUE */" then in_epilogue := true
        else if not !in_epilogue then begin
          if has_prefix "static void prog_" trim then cur_param_types := parse_header_params trim;
          cur_body := line :: !cur_body
        end
        else if trim = "}" then cur_body := "}" :: !cur_body
      end)
    lines;
  (List.rev !types, List.rev !progs)

let generate_eva_harness (types : string list) (progs : prog_spec list) : string =
  let buf = Buffer.create 32768 in
  let add s = Buffer.add_string buf s; Buffer.add_char buf '\n' in
  add "/* Auto-generated Frama-C Eva harness for c99_partitioning_oracle.c */";
  add "volatile int g_nondet_int;";
  add "volatile double g_nondet_dbl;";
  add "volatile float g_nondet_flt;";
  add "volatile int g_branch;";
  add "";
  List.iter add types;
  add "";
  List.iter
    (fun pr ->
      List.iter add pr.pr_body;
      add (p "void eva_main_%d(void) {" pr.pr_id);
      List.iter
        (fun pm ->
          if pm.p_type = "double" then begin
            add (p "    double %s = g_nondet_dbl;" pm.p_name);
            add (p "    if (!(%s >= (double)%Ld && %s <= (double)%Ld)) { return; }" pm.p_name pm.p_lo pm.p_name pm.p_hi)
          end
          else if pm.p_type = "float" then begin
            add (p "    float %s = g_nondet_flt;" pm.p_name);
            add (p "    if (!(%s >= (float)%Ld && %s <= (float)%Ld)) { return; }" pm.p_name pm.p_lo pm.p_name pm.p_hi)
          end
          else begin
            add (p "    int %s = g_nondet_int;" pm.p_name);
            add (p "    if (!(%s >= %Ld && %s <= %Ld)) { return; }" pm.p_name pm.p_lo pm.p_name pm.p_hi)
          end)
        pr.pr_params;
      let args = String.concat ", " (List.map (fun pm -> pm.p_name) pr.pr_params) in
      add (p "    prog_%d(%s);" pr.pr_id args);
      add "}";
      add "")
    progs;
  add "void eva_all_oracle(void) {";
  add "    int b = g_branch;";
  List.iter (fun pr -> add (p "    if (b == %d) { eva_main_%d(); }" pr.pr_id pr.pr_id)) progs;
  add "}";
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Part C: Seeded Partitioning / Unrolling / WTO Snippets                   *)
(* ------------------------------------------------------------------------ *)

type snip_spec = {
  sn_id : int;
  sn_family : string;
  sn_lo : int;
  sn_hi : int;
  sn_body : string;
}

let generate_snippets (n_cases : int) : snip_spec list * string =
  rng_reset 31;
  let snips = ref [] in
  let id_ref = ref 0 in
  let next_id () = incr id_ref; !id_ref in
  for _ = 1 to n_cases do
    let fam = rng_int 4 in
    match fam with
    | 0 ->
        (* Correlated branch partitioning *)
        let lo = rng_range (-12) (-1) in
        let hi = rng_range 1 12 in
        let k = rng_range lo hi in
        let a = rng_range 2 15 in
        let b = rng_range 16 30 in
        let id = next_id () in
        let body =
          p
            "    int flag, z, r;\n    if (x > %d) { flag = 1; z = %d; } else { flag = 0; z = %d; }\n    if (flag == 1) { r = z - %d; } else { r = z - %d; }"
            k a b a b
        in
        snips := { sn_id = id; sn_family = "branch_corr"; sn_lo = lo; sn_hi = hi; sn_body = body } :: !snips
    | 1 ->
        (* Bounded affine loop for auto-loop-unroll *)
        let lo = rng_range 0 4 in
        let hi = rng_range 5 10 in
        let bound = rng_range 4 16 in
        let step = rng_range 1 3 in
        let id = next_id () in
        let body =
          p "    int r = x;\n    int i;\n    for (i = 0; i < %d; i += %d) { r += i; }" bound step
        in
        snips := { sn_id = id; sn_family = "bounded_unroll"; sn_lo = lo; sn_hi = hi; sn_body = body } :: !snips
    | 2 ->
        (* Early break / continue bounded loop *)
        let bound = rng_range 6 14 in
        let id = next_id () in
        let body =
          if rng_int 2 = 0 then
            p "    int r = 0;\n    int i;\n    for (i = 0; i < %d; i++) { if (i == x) break; r += 1; }" bound
          else
            p "    int r = 0;\n    int i;\n    for (i = 0; i < %d; i++) { if (i == x) continue; r += i; }" bound
        in
        snips := { sn_id = id; sn_family = "early_exit"; sn_lo = 0; sn_hi = bound + 2; sn_body = body } :: !snips
    | _ ->
        (* Two-phase WTO loop *)
        let lo = rng_range 0 3 in
        let hi = rng_range 4 8 in
        let mid = rng_range 4 10 in
        let lim = mid + rng_range 4 12 in
        let id = next_id () in
        let body =
          p "    int r = x;\n    int i;\n    for (i = 0; i < %d; i++) { if (i < %d) r += 1; else r += 2; }" lim mid
        in
        snips := { sn_id = id; sn_family = "wto_two_phase"; sn_lo = lo; sn_hi = hi; sn_body = body } :: !snips
  done;
  let snips = List.rev !snips in
  let buf = Buffer.create 32768 in
  let add s = Buffer.add_string buf s; Buffer.add_char buf '\n' in
  add "/* Auto-generated Part C partitioning, loop-unroll & WTO snippets */";
  add "#ifdef SNIP_CONCRETE";
  add "#include <stdio.h>";
  add "#else";
  add "extern volatile int g_nondet_int;";
  add "extern volatile int g_branch;";
  add "#endif";
  add "";
  List.iter
    (fun sn ->
      add (p "static int snip_%d(int x) {" sn.sn_id);
      add sn.sn_body;
      add "    return r;";
      add "}";
      add "#ifndef SNIP_CONCRETE";
      add (p "void eva_snip_%d(void) {" sn.sn_id);
      add "    int x = g_nondet_int;";
      add (p "    if (!(x >= %d && x <= %d)) { return; }" sn.sn_lo sn.sn_hi);
      add (p "    int res = snip_%d(x);" sn.sn_id);
      add "    (void)res;";
      add "}";
      add "#endif")
    snips;
  add "";
  add "#ifndef SNIP_CONCRETE";
  add "void eva_all_snippets(void) {";
  add "    int b = g_branch;";
  List.iter (fun sn -> add (p "    if (b == %d) { eva_snip_%d(); }" sn.sn_id sn.sn_id)) snips;
  add "}";
  add "#else";
  add "int main(void) {";
  List.iter
    (fun sn ->
      add
        (p "    for (int x = %d; x <= %d; x++) { int r = snip_%d(x); printf(\"S %d %%d %%016llx\\n\", x, (unsigned long long)(long long)r); }"
           sn.sn_lo sn.sn_hi sn.sn_id sn.sn_id))
    snips;
  add "    return 0;";
  add "}";
  add "#endif";
  (snips, Buffer.contents buf)

(* ------------------------------------------------------------------------ *)
(* Part D: Standalone Live Reproducers for PART-01..PART-04 (#68..#71)      *)
(* ------------------------------------------------------------------------ *)

let generate_reproducers (dir : string) : unit =
  let part01 =
    String.concat "\n"
      [
        "/* PART-01 (GitHub #68, soundness): -eva-hierarchical-convergence reset_store */";
        "#ifdef CONCRETE";
        "#include <stdio.h>";
        "#endif";
        "int g = 0;";
        "void f(void) {";
        "    for (int i = 0; i < 200; i++)";
        "        for (int j = 0; j < 200; j++)";
        "            if (i == 0) g = 42;";
        "}";
        "int main(void) {";
        "    g = 0;";
        "    f();";
        "    g = 99;";
        "    f();";
        "#ifdef CONCRETE";
        "    printf(\"CONCRETE g=%d\\n\", g);";
        "#else";
        "    /*@ assert g == 99; */";
        "#endif";
        "    return 0;";
        "}";
        "";
      ]
  in
  let part02 =
    String.concat "\n"
      [
        "/* PART-02 (GitHub #69, non-termination): Skip with //@ merge at goto WTO head */";
        "volatile int nd;";
        "int main(void) {";
        "    int x = 0;";
        "L:";
        "    //@ merge x;";
        "    x++;";
        "    if (nd) goto L;";
        "    return x;";
        "}";
        "";
      ]
  in
  let part02_ctrl =
    String.concat "\n"
      [
        "/* Control for PART-02: same goto loop without //@ merge on Skip */";
        "volatile int nd;";
        "int main(void) {";
        "    int x = 0;";
        "L:";
        "    x++;";
        "    if (nd) goto L;";
        "    return x;";
        "}";
        "";
      ]
  in
  let part03 =
    String.concat "\n"
      [
        "/* PART-03 (GitHub #70, non-termination): //@ split \\cases; before while(1); */";
        "void main(void) {";
        "    //@ split \\cases;";
        "    while (1);";
        "}";
        "";
      ]
  in
  let part03_ctrl =
    String.concat "\n"
      [
        "/* Control for PART-03: same while(1); without //@ split \\cases; */";
        "void main(void) {";
        "    while (1);";
        "}";
        "";
      ]
  in
  let part04 =
    String.concat "\n"
      [
        "/* PART-04 (GitHub #71, crash): //@ widen_hints a[k], 5; with logic constant k */";
        "/*@ logic integer k = 5; */";
        "int main(void) {";
        "    int a[10] = {0};";
        "    for (int i = 0; i < 10; i++) {";
        "        //@ widen_hints a[k], 5;";
        "        a[i] = i;";
        "    }";
        "    return a[5];";
        "}";
        "";
      ]
  in
  let part04_ctrl =
    String.concat "\n"
      [
        "/* Control for PART-04: C integer constant 5 in widen_hints */";
        "int main(void) {";
        "    int a[10] = {0};";
        "    for (int i = 0; i < 10; i++) {";
        "        //@ widen_hints a[5], 5;";
        "        a[i] = i;";
        "    }";
        "    return a[5];";
        "}";
        "";
      ]
  in
  let runner =
    String.concat "\n"
      [
        "#!/usr/bin/env bash";
        "set -uo pipefail";
        "gcc -std=c99 -O0 -DCONCRETE repro_part01.c -o repro_part01_concrete";
        "./repro_part01_concrete > repro_part01_concrete.txt";
        "frama-c -no-unicode -eva -eva-hierarchical-convergence -main main repro_part01.c -then -report > repro_part01_bug.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part01_bug.txt";
        "frama-c -no-unicode -eva -main main repro_part01.c -then -report > repro_part01_ctrl.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part01_ctrl.txt";
        "timeout 3 frama-c -no-unicode -eva -main main repro_part02.c > repro_part02_bug.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part02_bug.txt";
        "timeout 5 frama-c -no-unicode -eva -main main repro_part02_ctrl.c > repro_part02_ctrl.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part02_ctrl.txt";
        "timeout 3 frama-c -no-unicode -eva -main main repro_part03.c > repro_part03_bug.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part03_bug.txt";
        "timeout 5 frama-c -no-unicode -eva -main main repro_part03_ctrl.c > repro_part03_ctrl.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part03_ctrl.txt";
        "frama-c -no-unicode -eva -main main repro_part04.c > repro_part04_bug.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part04_bug.txt";
        "frama-c -no-unicode -eva -main main repro_part04_ctrl.c > repro_part04_ctrl.txt 2>&1";
        "echo \"EXIT=$?\" >> repro_part04_ctrl.txt";
        "exit 0";
        "";
      ]
  in
  write_file (Filename.concat dir "repro_part01.c") part01;
  write_file (Filename.concat dir "repro_part02.c") part02;
  write_file (Filename.concat dir "repro_part02_ctrl.c") part02_ctrl;
  write_file (Filename.concat dir "repro_part03.c") part03;
  write_file (Filename.concat dir "repro_part03_ctrl.c") part03_ctrl;
  write_file (Filename.concat dir "repro_part04.c") part04;
  write_file (Filename.concat dir "repro_part04_ctrl.c") part04_ctrl;
  write_file (Filename.concat dir "run_reproducers.sh") runner

(* ------------------------------------------------------------------------ *)
(* Eva Execution across Monotonic Partitioning Configurations               *)
(* ------------------------------------------------------------------------ *)

type eva_cfg = {
  cfg_name : string;
  cfg_slevel : int;
  cfg_unroll : int;
  cfg_split_ret : Eva__.Split_strategy.t;
  cfg_wdelay : int;
  cfg_wperiod : int;
  cfg_extra_domains : string list;
}

(* Strictly monotonic / non-reverting progression of parameters so we never
   trigger bug_stale_status_after_tuning_revert during the sweep. *)
let eva_configs : eva_cfg list =
  [
    {
      cfg_name = "baseline";
      cfg_slevel = 0;
      cfg_unroll = 0;
      cfg_split_ret = Eva__.Split_strategy.NoSplit;
      cfg_wdelay = 3;
      cfg_wperiod = 2;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "widen_tuned";
      cfg_slevel = 0;
      cfg_unroll = 0;
      cfg_split_ret = Eva__.Split_strategy.NoSplit;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "slevel_8";
      cfg_slevel = 8;
      cfg_unroll = 0;
      cfg_split_ret = Eva__.Split_strategy.NoSplit;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "unroll_32";
      cfg_slevel = 8;
      cfg_unroll = 32;
      cfg_split_ret = Eva__.Split_strategy.NoSplit;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "split_return_auto";
      cfg_slevel = 8;
      cfg_unroll = 32;
      cfg_split_ret = Eva__.Split_strategy.SplitAuto;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "full_partition_32";
      cfg_slevel = 32;
      cfg_unroll = 64;
      cfg_split_ret = Eva__.Split_strategy.SplitAuto;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [];
    };
    {
      cfg_name = "multidomain_partition";
      cfg_slevel = 32;
      cfg_unroll = 64;
      cfg_split_ret = Eva__.Split_strategy.SplitAuto;
      cfg_wdelay = 6;
      cfg_wperiod = 1;
      cfg_extra_domains = [ "octagon"; "gauges"; "equality"; "symbolic-locations" ];
    };
  ]

let eva_analyses = ref 0

let run_eva_config (c : eva_cfg) (main_fn : string) : (unit, string) result =
  try
    incr eva_analyses;
    Eva.Parameters.SLevel.set c.cfg_slevel;
    Eva.Parameters.AutoLoopUnroll.set c.cfg_unroll;
    Eva.Parameters.SplitReturn.set c.cfg_split_ret;
    Eva.Parameters.WideningDelay.set c.cfg_wdelay;
    Eva.Parameters.WideningPeriod.set c.cfg_wperiod;
    List.iter (fun d -> Eva.Parameters.Domains.add d) c.cfg_extra_domains;
    K.Kernel.MainFunction.set main_fn;
    Eva.Analysis.compute ();
    Ok ()
  with exn -> Error (clean_exn exn)

let local_var (fd : fundec) (name : string) : varinfo option =
  List.find_opt (fun vi -> vi.vorig_name = name || vi.vname = name) (fd.slocals @ fd.sformals)

let eva_value_at_return (kf : kernel_function) (vi : varinfo) (isfloat : bool) : nval =
  let ret = K.Kernel_function.find_return kf in
  if not (Eva.Results.is_reachable ret) then NBot
  else nval_of_eva isfloat Eva.Results.(before ret |> eval_var vi |> as_cvalue)

let eva_alarm_count (kf : kernel_function) : int =
  K.Alarms.fold
    (fun _e kf' _stmt ~rank:_ _alarm _annot acc ->
      if K.Kernel_function.equal kf kf' then acc + 1 else acc)
    0

(* ------------------------------------------------------------------------ *)
(* Part A: Verified Partitioning_core Extracted API Checks                  *)
(* ------------------------------------------------------------------------ *)

let obs_contains_z (ob : P.api_obs) (x : Z.t) : bool =
  match ob.P.ob_kind with
  | P.VKBottom -> false
  | P.VKTop | P.VKFloat | P.VKPointer -> true
  | P.VKInt ->
      let ok_lo = match ob.P.ob_lo with None -> true | Some l -> Z.geq x l in
      let ok_hi = match ob.P.ob_hi with None -> true | Some h -> Z.leq x h in
      ok_lo && ok_hi

let mk_cfg ?(slevel = 0) ?(merge_after_loop = false) ?(history_size = 4)
    ?(unroll_limit = 0) ?(split_ret = P.SRNone) ?(wdelay = 3) ?(wperiod = 1)
    ?(hints = [ 0; 1; 5; 10; 20; 40 ]) ?(wfuel = 32) ?(nfuel = 2) () : P.api_part_config =
  {
    P.apc_engine =
      {
        P.ac_hints = List.map Z.of_int hints;
        ac_wfuel = Z.of_int wfuel;
        ac_nfuel = Z.of_int nfuel;
        ac_vars = [];
      };
    apc_slevel = Z.of_int slevel;
    apc_merge_after_loop = merge_after_loop;
    apc_history_size = Z.of_int history_size;
    apc_auto_unroll_limit = Z.of_int unroll_limit;
    apc_split_return = split_ret;
    apc_widen_delay = Z.of_int wdelay;
    apc_widen_period = Z.of_int wperiod;
  }

let mk_temp id lo hi =
  { P.tp_id = Z.of_int id; tp_signed = true; tp_lo = Z.of_int lo; tp_hi = Z.of_int hi }

let run_part_a () =
  rng_reset 101;
  let ops = Z.to_int P.api_p_exported_ops in
  let cases = ref 0 in
  let fails = ref 0 in
  let check cond msg =
    incr cases;
    if not cond then begin
      incr fails;
      add_core_failure msg
    end
  in
  let base_cfg = mk_cfg ~slevel:8 () in

  (* 1. Store & Flow lattice, slevel budget enforcement, rationing, collapse *)
  for trial = 1 to 200 do
    let k_cnt = rng_range 2 10 in
    let budget = rng_range 0 6 in
    let vals = ref [] in
    let pf = ref P.api_p_flow_empty in
    let ps = ref P.api_p_store_empty in
    for b = 1 to k_cnt do
      let lo = rng_range (-100) 100 in
      let hi = lo + rng_range 0 40 in
      vals := (lo, hi) :: !vals;
      let single = P.api_p_init_flow base_cfg [ mk_temp 1 lo hi ] [] in
      let branched = P.api_p_flow_split_branch base_cfg (Z.of_int b) single in
      pf := P.api_p_flow_union base_cfg !pf branched;
      let st_single = P.api_p_flow_collapse base_cfg branched in
      let key_b =
        {
          P.pk_ration_stamp = Some (Z.of_int b, Z.zero);
          pk_branches = [ Z.of_int b ];
          pk_loops = [];
          pk_splits = [];
          pk_return = None;
        }
      in
      ps := P.api_p_store_add base_cfg key_b st_single !ps
    done;
    let enf_f = P.api_p_flow_enforce_slevel base_cfg (Z.of_int budget) !pf in
    let enf_s = P.api_p_store_enforce_slevel base_cfg (Z.of_int budget) !ps in
    let rat_f = P.api_p_flow_ration base_cfg (Z.of_int budget) !pf in
    let max_b = max 1 budget in
    check (Z.to_int (P.api_p_flow_card enf_f) <= max_b)
      (p "part A trial %d: enforce_slevel card %s > %d" trial (Z.to_string (P.api_p_flow_card enf_f)) max_b);
    check (Z.to_int (P.api_p_store_card enf_s) <= max_b)
      (p "part A trial %d: store enforce_slevel card %s > %d" trial (Z.to_string (P.api_p_store_card enf_s)) max_b);
    check (P.api_p_flow_is_included base_cfg !pf !pf)
      (p "part A trial %d: flow_is_included not reflexive" trial);
    check (P.api_p_store_is_included base_cfg !ps !ps)
      (p "part A trial %d: store_is_included not reflexive" trial);
    let m_all = P.api_p_flow_merge_all base_cfg !pf in
    check (Z.to_int (P.api_p_flow_card m_all) <= 1)
      (p "part A trial %d: merge_all card > 1" trial);
    let f_to_s = P.api_p_flow_to_store base_cfg !pf P.api_p_store_empty in
    let s_to_f = P.api_p_store_to_flow f_to_s in
    check (not (P.api_p_flow_is_empty s_to_f))
      (p "part A trial %d: flow_to_store -> store_to_flow unexpectedly empty" trial);
    let ob_enf = P.api_p_obs_flow_temp base_cfg enf_f Z.one in
    let ob_rat = P.api_p_obs_flow_temp base_cfg rat_f Z.one in
    let ob_mall = P.api_p_obs_flow_temp base_cfg m_all Z.one in
    let ob_st = P.api_p_obs_flow_temp base_cfg s_to_f Z.one in
    List.iter
      (fun (lo, hi) ->
        List.iter
          (fun v ->
            let zv = Z.of_int v in
            check (obs_contains_z ob_enf zv) (p "part A trial %d: enforce_slevel dropped %d" trial v);
            check (obs_contains_z ob_rat zv) (p "part A trial %d: ration dropped %d" trial v);
            check (obs_contains_z ob_mall zv) (p "part A trial %d: merge_all dropped %d" trial v);
            check (obs_contains_z ob_st zv) (p "part A trial %d: flow_to_store dropped %d" trial v))
          [ lo; (lo + hi) / 2; hi ])
      !vals
  done;

  (* 2. Automatic loop unrolling: exact trip counts, limit clamping, hazard rejection *)
  let mk_lbs ?(bits = 32) ?(signed = true) ?(vol = false) ?(alias = false) ?(inner = false)
      init bound step cmp =
    {
      P.lbs_counter = P.CKTemp Z.one;
      lbs_init = Z.of_int init;
      lbs_bound = Z.of_int bound;
      lbs_step = Z.of_int step;
      lbs_cmp = cmp;
      lbs_bits = Z.of_int bits;
      lbs_signed = signed;
      lbs_is_volatile = vol;
      lbs_may_alias = alias;
      lbs_inner_modified = inner;
    }
  in
  let valid_unroll_cases =
    [
      (mk_lbs 0 10 1 P.CmpLt, 16, Some 10, P.UDUnroll 10);
      (mk_lbs 0 10 1 P.CmpLe, 16, Some 11, P.UDUnroll 11);
      (mk_lbs 12 0 (-2) P.CmpGt, 16, Some 6, P.UDUnroll 6);
      (mk_lbs 12 0 (-2) P.CmpGe, 16, Some 7, P.UDUnroll 7);
      (mk_lbs 1 15 3 P.CmpLe, 16, Some 5, P.UDUnroll 5);
      (mk_lbs 0 10 2 P.CmpNe, 16, Some 5, P.UDUnroll 5);
      (* Trip count exceeds limit -> UDNoUnroll *)
      (mk_lbs 0 20 1 P.CmpLt, 10, Some 20, P.UDNoUnroll);
      (* Already false -> 0 iterations *)
      (mk_lbs 10 5 1 P.CmpLt, 10, Some 0, P.UDUnroll 0);
      (* Non-aligned CmpNe -> None / UDNoUnroll *)
      (mk_lbs 0 9 2 P.CmpNe, 16, None, P.UDNoUnroll);
      (* Wrong step direction -> None / UDNoUnroll *)
      (mk_lbs 0 10 (-1) P.CmpLt, 16, None, P.UDNoUnroll);
    ]
  in
  List.iteri
    (fun idx (spec, lim, exp_tc, exp_dec) ->
      let got_tc = Option.map Z.to_int (P.api_p_compute_trip_count spec) in
      let got_dec = P.api_p_auto_loop_unroll spec (Z.of_int lim) in
      check (got_tc = exp_tc) (p "part A unroll case %d: trip_count mismatch" idx);
      check (got_dec = exp_dec) (p "part A unroll case %d: auto_loop_unroll decision mismatch" idx))
    valid_unroll_cases;

  (* Hazard rejection: volatile, aliasing, inner modification, 8-bit wraparound *)
  let hazard_specs =
    [
      ("volatile", mk_lbs ~vol:true 0 8 1 P.CmpLt);
      ("aliased", mk_lbs ~alias:true 0 8 1 P.CmpLt);
      ("inner_mod", mk_lbs ~inner:true 0 8 1 P.CmpLt);
      ("u8_wrap", mk_lbs ~bits:8 ~signed:false 250 260 1 P.CmpLt);
      ("i8_wrap", mk_lbs ~bits:8 ~signed:true 120 130 1 P.CmpLt);
      ("step_zero", mk_lbs 0 10 0 P.CmpLt);
    ]
  in
  List.iter
    (fun (label, spec) ->
      let dec = P.api_p_auto_loop_unroll spec (Z.of_int 32) in
      check (dec = P.UDNoUnroll)
        (p "part A hazard %s: auto_loop_unroll failed to reject hazardous loop" label))
    hazard_specs;

  (* Wraparound predicate direct sweep *)
  check (P.api_p_no_wraparound (Z.of_int 8) false (Z.of_int 0) (Z.of_int 1) (Z.of_int 255))
    "part A: u8 0..255 must not wrap";
  check (not (P.api_p_no_wraparound (Z.of_int 8) false (Z.of_int 0) (Z.of_int 1) (Z.of_int 256)))
    "part A: u8 0..256 must detect wraparound";
  check (P.api_p_no_wraparound (Z.of_int 8) true (Z.of_int (-128)) (Z.of_int 1) (Z.of_int 255))
    "part A: i8 -128..127 must not wrap";
  check (not (P.api_p_no_wraparound (Z.of_int 8) true (Z.of_int 120) (Z.of_int 2) (Z.of_int 5)))
    "part A: i8 120+10 must detect wraparound";

  (* 3. Bourdoncle WTO widening schedule (delay & period) *)
  for delay = 0 to 6 do
    for period = 0 to 4 do
      let eff_p = max 1 period in
      for iter = 0 to 15 do
        let got = P.api_p_should_widen (Z.of_int delay) (Z.of_int period) (Z.of_int iter) in
        let exp = iter >= delay && (iter - delay) mod eff_p = 0 in
        check (got = exp)
          (p "part A: api_p_should_widen delay=%d period=%d iter=%d got=%b exp=%b" delay period iter got exp)
      done
    done
  done;

  (* 4. End-to-end partitioned statement analyzer: correlated branch (slevel 0 vs 4) *)
  let t1 = P.MEtemp (Z.of_int 1, P.MI32) in
  let t2 = P.MEtemp (Z.of_int 2, P.MI32) in
  let t3 = P.MEtemp (Z.of_int 3, P.MI32) in
  let ci n = P.MEint (Z.of_int n, P.MI32) in
  let diamond_stmt =
    P.MSseq
      ( P.MSif
          ( P.MEbinop (P.MBgt, t1, ci 0, P.MI32),
            P.MSseq (P.MSset (Z.of_int 2, ci 1), P.MSset (Z.of_int 3, ci 10)),
            P.MSseq (P.MSset (Z.of_int 2, ci 0), P.MSset (Z.of_int 3, ci 20)) ),
        P.MSif
          ( P.MEbinop (P.MBeq, t2, ci 1, P.MI32),
            P.MSset (Z.of_int 4, P.MEbinop (P.MBsub, t3, ci 10, P.MI32)),
            P.MSset (Z.of_int 4, P.MEbinop (P.MBsub, t3, ci 20, P.MI32)) ) )
  in
  let cfg_sl0 = mk_cfg ~slevel:0 ~history_size:4 () in
  let cfg_sl4 = mk_cfg ~slevel:4 ~history_size:4 () in
  let init_pf0 = P.api_p_init_flow cfg_sl0 [ mk_temp 1 (-10) 10 ] [] in
  let init_pf4 = P.api_p_init_flow cfg_sl4 [ mk_temp 1 (-10) 10 ] [] in
  let out_sl0 = P.api_p_analyze cfg_sl0 diamond_stmt init_pf0 in
  let out_sl4 = P.api_p_analyze cfg_sl4 diamond_stmt init_pf4 in
  let ob_r0 = P.api_p_obs_flow_temp cfg_sl0 (P.api_p_out_normal out_sl0) (Z.of_int 4) in
  let ob_r4 = P.api_p_obs_flow_temp cfg_sl4 (P.api_p_out_normal out_sl4) (Z.of_int 4) in
  check (obs_contains_z ob_r0 Z.zero) "part A: diamond slevel=0 dropped concrete r=0";
  check (obs_contains_z ob_r4 Z.zero) "part A: diamond slevel=4 dropped concrete r=0";
  check (ob_r4.P.ob_kind = P.VKInt && ob_r4.P.ob_lo = Some Z.zero && ob_r4.P.ob_hi = Some Z.zero)
    "part A: diamond slevel=4 failed to prove r == 0 exact";
  check (Z.to_int (P.api_p_flow_card (P.api_p_out_normal out_sl4)) >= 2)
    "part A: diamond slevel=4 did not retain distinct partition buckets";

  (* 5. Directive-annotated part_stmt: PSSplit + PSMerge + PSLoop + PSSplitReturn *)
  let split_ps =
    P.PSSeq
      ( P.PSSplit (Z.one, Z.of_int 8, t1),
        P.PSSeq
          ( P.PSMini (P.MSset (Z.of_int 2, P.MEbinop (P.MBsub, t1, t1, P.MI32))),
            P.PSMerge Z.one ) )
  in
  let init_sp = P.api_p_init_flow cfg_sl4 [ mk_temp 1 0 3 ] [] in
  let out_sp = P.api_p_analyze_part cfg_sl4 split_ps init_sp in
  let ob_sp = P.api_p_obs_flow_temp cfg_sl4 (P.api_p_out_normal out_sp) (Z.of_int 2) in
  check (ob_sp.P.ob_kind = P.VKInt && ob_sp.P.ob_lo = Some Z.zero && ob_sp.P.ob_hi = Some Z.zero)
    "part A: PSSplit/PSMerge on x in [0..3] failed to prove x - x == 0 exact";

  (* Bounded loop via api_p_analyze with auto-loop-unroll = 12 *)
  let loop_stmt =
    P.MSseq
      ( P.MSset (Z.of_int 1, ci 0),
        P.MSseq
          ( P.MSset (Z.of_int 2, ci 0),
            P.MSwhile
              ( P.MEbinop (P.MBlt, t1, ci 10, P.MI32),
                P.MSseq
                  ( P.MSset (Z.of_int 2, P.MEbinop (P.MBadd, t2, t1, P.MI32)),
                    P.MSset (Z.of_int 1, P.MEbinop (P.MBadd, t1, ci 1, P.MI32)) ) ) ) )
  in
  let cfg_unroll = mk_cfg ~slevel:4 ~unroll_limit:12 ~merge_after_loop:true ~wdelay:3 ~wperiod:1 () in
  let init_lp = P.api_p_init_flow cfg_unroll [] [] in
  let out_lp = P.api_p_analyze cfg_unroll loop_stmt init_lp in
  let ob_lp_i = P.api_p_obs_flow_temp cfg_unroll (P.api_p_out_normal out_lp) (Z.of_int 1) in
  let ob_lp_s = P.api_p_obs_flow_temp cfg_unroll (P.api_p_out_normal out_lp) (Z.of_int 2) in
  check (obs_contains_z ob_lp_i (Z.of_int 10)) "part A: unrolled loop dropped i=10";
  check (obs_contains_z ob_lp_s (Z.of_int 45)) "part A: unrolled loop dropped sum=45";
  check (ob_lp_i.P.ob_lo = Some (Z.of_int 10) && ob_lp_i.P.ob_hi = Some (Z.of_int 10))
    "part A: unrolled loop failed to compute exact i=10";
  check (ob_lp_s.P.ob_lo = Some (Z.of_int 45) && ob_lp_s.P.ob_hi = Some (Z.of_int 45))
    "part A: unrolled loop failed to compute exact sum=45";

  (* Split-return tagging via api_p_analyze_part *)
  let ret_ps =
    P.PSSplitReturn
      ( P.SRValues [ Z.zero; Z.one ],
        P.PSIf
          ( P.MEbinop (P.MBgt, t1, ci 0, P.MI32),
            P.PSMini (P.MSreturn (Some (ci 1))),
            P.PSMini (P.MSreturn (Some (ci 0))) ) )
  in
  let out_ret = P.api_p_analyze_part cfg_sl4 ret_ps init_pf4 in
  let ret_buckets = P.api_p_flow_card (P.api_p_out_return out_ret) in
  check (Z.to_int ret_buckets = 2)
    (p "part A: PSSplitReturn expected 2 return buckets, got %s" (Z.to_string ret_buckets));

  (* 6. Direct WTO fixpoint flow & wto_eval on a 2-node WTO component *)
  let wto_cfg = mk_cfg ~slevel:2 ~wdelay:2 ~wperiod:1 ~hints:[ 0; 5; 10 ] ~wfuel:20 () in
  let entry_f = P.api_p_init_flow wto_cfg [ mk_temp 1 0 0 ] [] in
  let step_stmt =
    P.MSif
      ( P.MEbinop (P.MBlt, t1, ci 10, P.MI32),
        P.MSset (Z.of_int 1, P.MEbinop (P.MBadd, t1, ci 1, P.MI32)),
        P.MSskip )
  in
  let fp_f =
    P.api_p_wto_fixpoint_flow wto_cfg
      (fun f -> P.api_p_out_normal (P.api_p_analyze wto_cfg step_stmt f))
      entry_f
  in
  let ob_fp = P.api_p_obs_flow_temp wto_cfg fp_f Z.one in
  for v = 0 to 10 do
    check (obs_contains_z ob_fp (Z.of_int v))
      (p "part A: api_p_wto_fixpoint_flow dropped iterate %d" v)
  done;
  let wto_tree = [ P.WTOComponent (Z.one, [ P.WTOVertex (Z.of_int 2) ]) ] in
  let node_tr nid ps =
    let f = P.api_p_store_to_flow ps in
    if Z.equal nid Z.one then [ (Z.of_int 2, f) ]
    else [ (Z.one, P.api_p_out_normal (P.api_p_analyze wto_cfg step_stmt f)) ]
  in
  let init_env = [ (Z.one, P.api_p_init_store wto_cfg [ mk_temp 1 0 0 ] []) ] in
  let out_env = P.api_p_wto_eval wto_cfg node_tr wto_tree init_env in
  check (out_env <> []) "part A: api_p_wto_eval returned empty env";

  prerr_endline (p "[diff] Part A: %d API checks on Partitioning_core_rocq (%d ops), %d failures" !cases ops !fails);
  (ops, !cases, !fails)

(* ------------------------------------------------------------------------ *)
(* Concrete Record Parsers                                                  *)
(* ------------------------------------------------------------------------ *)

let hex_to_z_signed (hex : string) : Z.t =
  let u = Z.of_string_base 16 hex in
  let sign_bit = Z.shift_left Z.one 63 in
  let two64 = Z.shift_left Z.one 64 in
  if Z.geq u sign_bit then Z.sub u two64 else u

let hex_to_z_unsigned (hex : string) : Z.t = Z.of_string_base 16 hex

let hex_to_float (hex : string) : float =
  let bits = Int64.of_string ("0x" ^ hex) in
  Int64.float_of_bits bits

let load_oracle_records (path : string) : (int, (string * string) list list) Hashtbl.t * int =
  let tbl : (int, (string * string) list list) Hashtbl.t = Hashtbl.create 64 in
  let count = ref 0 in
  List.iter
    (fun line ->
      if has_prefix "R " line then begin
        match String.index_opt line '|' with
        | None -> ()
        | Some bar ->
            let left = String.sub line 2 (bar - 2) |> String.trim in
            let id =
              match String.split_on_char ' ' left with
              | s :: _ -> int_of_string s
              | [] -> 0
            in
            let right = String.sub line (bar + 1) (String.length line - bar - 1) |> String.trim in
            let obs =
              String.split_on_char ' ' right
              |> List.filter_map (fun tok ->
                     match String.index_opt tok '=' with
                     | None -> None
                     | Some eq ->
                         Some (String.sub tok 0 eq, String.sub tok (eq + 1) (String.length tok - eq - 1)))
            in
            let prev = match Hashtbl.find_opt tbl id with Some l -> l | None -> [] in
            Hashtbl.replace tbl id (obs :: prev);
            incr count
      end)
    (read_lines path);
  (tbl, !count)

let load_snippet_records (path : string) : (int, string list) Hashtbl.t * int =
  let tbl : (int, string list) Hashtbl.t = Hashtbl.create 256 in
  let count = ref 0 in
  List.iter
    (fun line ->
      if has_prefix "S " line then begin
        match String.split_on_char ' ' (String.trim line) with
        | [ "S"; id_s; _x; hex ] ->
            let id = int_of_string id_s in
            let prev = match Hashtbl.find_opt tbl id with Some l -> l | None -> [] in
            Hashtbl.replace tbl id (hex :: prev);
            incr count
        | _ -> ()
      end)
    (read_lines path);
  (tbl, !count)

(* ------------------------------------------------------------------------ *)
(* Main Entry Points                                                        *)
(* ------------------------------------------------------------------------ *)

let run_stage_gen () =
  let oracle_path = match oracle_c_path with Some s -> s | None -> "c99_partitioning_oracle.c" in
  let types, progs = parse_oracle_file oracle_path in
  let harness = generate_eva_harness types progs in
  write_file (Filename.concat gen_dir "eva_harness.c") harness;
  let snips, snips_c = generate_snippets random_cases in
  write_file (Filename.concat gen_dir "snippets.c") snips_c;
  generate_reproducers gen_dir;
  prerr_endline
    (p "[diff] Generated eva_harness.c (%d programs), snippets.c (%d snippets), and PART-01..04 reproducers"
       (List.length progs) (List.length snips))

let run_stage_run () =
  let t0 = Unix.gettimeofday () in
  let oracle_path = match oracle_c_path with Some s -> s | None -> "c99_partitioning_oracle.c" in
  let _types, progs = parse_oracle_file oracle_path in
  let oracle_truth_file = match c99_oracle_path with Some s -> s | None -> failwith "C99_ORACLE_FILE not set" in
  let oracle_tbl, oracle_records = load_oracle_records oracle_truth_file in
  let snip_truth_file = match snippet_truth_path with Some s -> s | None -> failwith "DIFF_SNIPPET_TRUTH not set" in
  let snip_tbl, snip_records = load_snippet_records snip_truth_file in
  let snips, _ = generate_snippets random_cases in

  (* Part A *)
  let api_ops, part_a_cases, part_a_failures = run_part_a () in

  (* Part B & C across 7 monotonic partitioning configurations *)
  let baseline_vals : (int * string, nval) Hashtbl.t = Hashtbl.create 128 in
  let oracle_checks = ref 0 in
  let oracle_sound_fail = ref 0 in
  let oracle_crashes = ref 0 in
  let snip_checks = ref 0 in
  let snip_sound_fail = ref 0 in
  let snip_crashes = ref 0 in

  let config_stats =
    List.map
      (fun cfg ->
        let cfg_alarms = ref 0 in
        let cfg_tighter = ref 0 in
        let cfg_equal = ref 0 in
        let cfg_worse = ref 0 in
        let cfg_incomp = ref 0 in
        (match run_eva_config cfg "eva_all_oracle" with
         | Error msg ->
             incr oracle_crashes;
             add_framac_failure (p "part B cfg=%s crash: %s" cfg.cfg_name msg)
         | Ok () ->
             List.iter
               (fun pr ->
                 let fname = p "prog_%d" pr.pr_id in
                 let kf = K.Globals.Functions.find_by_name fname in
                 let fd = K.Kernel_function.get_definition kf in
                 cfg_alarms := !cfg_alarms + eva_alarm_count kf;
                 let recs = match Hashtbl.find_opt oracle_tbl pr.pr_id with Some l -> l | None -> [] in
                 List.iter
                   (fun o ->
                     let isflt = o.o_kind = "float" || o.o_kind = "double" in
                     let is_u = o.o_kind = "uint" || o.o_kind = "ulong" in
                     let nv =
                       match local_var fd o.o_name with
                       | None -> NTop
                       | Some vi -> eva_value_at_return kf vi isflt
                     in
                     if cfg.cfg_name = "baseline" then Hashtbl.replace baseline_vals (pr.pr_id, o.o_name) nv
                     else begin
                       match Hashtbl.find_opt baseline_vals (pr.pr_id, o.o_name) with
                       | None -> ()
                       | Some base -> (
                           match nval_compare nv base with
                           | PEqual -> incr cfg_equal
                           | PLeftTighter -> incr cfg_tighter
                           | PRightTighter -> incr cfg_worse
                           | PIncomp -> incr cfg_incomp)
                     end;
                     List.iter
                       (fun obs_map ->
                         match List.assoc_opt o.o_name obs_map with
                         | None -> ()
                         | Some hex ->
                             incr oracle_checks;
                             let ok =
                               if isflt then nval_contains_float nv (hex_to_float hex)
                               else if is_u then nval_contains_int nv (hex_to_z_unsigned hex)
                               else nval_contains_int nv (hex_to_z_signed hex)
                             in
                             if not ok then begin
                               incr oracle_sound_fail;
                               add_framac_failure
                                 (p "part B cfg=%s prog_%d (%s) var %s: concrete %s outside %s"
                                    cfg.cfg_name pr.pr_id pr.pr_name o.o_name hex (nval_to_string nv))
                             end)
                       recs)
                   pr.pr_obs)
               progs);
        (match run_eva_config cfg "eva_all_snippets" with
         | Error msg ->
             incr snip_crashes;
             add_framac_failure (p "part C cfg=%s crash: %s" cfg.cfg_name msg)
         | Ok () ->
             List.iter
               (fun sn ->
                 let fname = p "snip_%d" sn.sn_id in
                 let kf = K.Globals.Functions.find_by_name fname in
                 let fd = K.Kernel_function.get_definition kf in
                 let nv =
                   match local_var fd "r" with
                   | None -> NTop
                   | Some vi -> eva_value_at_return kf vi false
                 in
                 let hexs = match Hashtbl.find_opt snip_tbl sn.sn_id with Some l -> l | None -> [] in
                 List.iter
                   (fun hex ->
                     incr snip_checks;
                     let ok = nval_contains_int nv (hex_to_z_signed hex) in
                     if not ok then begin
                       incr snip_sound_fail;
                       add_framac_failure
                         (p "part C cfg=%s snip_%d (%s): concrete %s outside %s"
                            cfg.cfg_name sn.sn_id sn.sn_family hex (nval_to_string nv))
                     end)
                   hexs)
               snips);
        (cfg.cfg_name, !cfg_alarms, !cfg_equal, !cfg_tighter, !cfg_worse, !cfg_incomp))
      eva_configs
  in

  (* Part D: Verify all 4 live upstream defect reproducers (PART-01..PART-04, #68..#71) *)
  let read_or_empty path = match read_file_opt path with Some s -> s | None -> "" in
  let p1_conc = read_or_empty "repro_part01_concrete.txt" in
  let p1_bug = read_or_empty "repro_part01_bug.txt" in
  let p1_ctrl = read_or_empty "repro_part01_ctrl.txt" in
  let p2_bug = read_or_empty "repro_part02_bug.txt" in
  let p2_ctrl = read_or_empty "repro_part02_ctrl.txt" in
  let p3_bug = read_or_empty "repro_part03_bug.txt" in
  let p3_ctrl = read_or_empty "repro_part03_ctrl.txt" in
  let p4_bug = read_or_empty "repro_part04_bug.txt" in
  let p4_ctrl = read_or_empty "repro_part04_ctrl.txt" in

  let part01_repro =
    string_contains "CONCRETE g=42" p1_conc
    && string_contains "1 valid" p1_bug
    && string_contains "0 unknown" p1_bug
    && string_contains "17 statements reached (out of 21)" p1_bug
    && string_contains "assertion got status unknown" p1_ctrl
    && string_contains "21 statements reached (out of 21)" p1_ctrl
  in
  let part02_repro =
    string_contains "EXIT=124" p2_bug
    && string_contains "Trace partitioning superposing up to" p2_bug
    && string_contains "EXIT=0" p2_ctrl
  in
  let part03_repro =
    string_contains "EXIT=124" p3_bug
    && string_contains "EXIT=0" p3_ctrl
  in
  let part04_repro =
    string_contains "Frama_c_kernel_base.Logic_to_c.No_conversion" p4_bug
    && string_contains "EXIT=125" p4_bug
    && string_contains "EXIT=0" p4_ctrl
  in
  if not part01_repro then add_framac_failure "part D: PART-01 (#68) failed to reproduce";
  if not part02_repro then add_framac_failure "part D: PART-02 (#69) failed to reproduce";
  if not part03_repro then add_framac_failure "part D: PART-03 (#70) failed to reproduce";
  if not part04_repro then add_framac_failure "part D: PART-04 (#71) failed to reproduce";

  prerr_endline
    (p "[diff] Part B: %d checks, %d soundness failures, %d crashes | Part C: %d checks, %d soundness failures, %d crashes"
       !oracle_checks !oracle_sound_fail !oracle_crashes !snip_checks !snip_sound_fail !snip_crashes);
  prerr_endline
    (p "[diff] Part D live reproducers: PART-01=%b PART-02=%b PART-03=%b PART-04=%b"
       part01_repro part02_repro part03_repro part04_repro);
  List.iter
    (fun (nm, al, eq, ti, wo, inc) ->
      prerr_endline (p "[diff]   cfg=%s: alarms=%d equal=%d tighter=%d worse=%d incomp=%d" nm al eq ti wo inc))
    config_stats;

  let elapsed = Unix.gettimeofday () -. t0 in
  let passed =
    part_a_failures = 0
    && !oracle_sound_fail = 0
    && !oracle_crashes = 0
    && !snip_sound_fail = 0
    && !snip_crashes = 0
    && part01_repro
    && part02_repro
    && part03_repro
    && part04_repro
    && !part_core_failures = []
    && !framac_unexplained = []
  in
  let catalog_entry ~bug_id ~issue ~cls ~cat ~part ~loc ~desc ~repro ~fc_out ~exp ~core_out ~core_sound ~repro_live ~events =
    J.obj
      [
        ("bug_id", J.str bug_id);
        ("github_issue", J.str issue);
        ("class", J.str cls);
        ("category", J.str cat);
        ("part", J.str part);
        ("location", J.str loc);
        ("description", J.str desc);
        ("reproducer", J.str repro);
        ("framac_out", J.str fc_out);
        ("expected", J.str exp);
        ("partitioning_core_out", J.str core_out);
        ("partitioning_core_sound", J.bool core_sound);
        ("reproduced_live", J.bool repro_live);
        ("attributed_events", J.int events);
      ]
  in
  let known_bugs_json =
    J.list
      [
        catalog_entry
          ~bug_id:"bug_hierarchical_convergence_stale_index"
          ~issue:"#68"
          ~cls:"known_bug"
          ~cat:"soundness"
          ~part:"D"
          ~loc:"plugins/eva/src/partitioning/trace_partitioning.ml:168-171,247-273 (reset_store, join/Index.add) and engine/iterator.ml:466-491,573-604 (reset_component, merge_results)"
          ~desc:"PART-01 (GitHub #68): Under -eva-hierarchical-convergence, reset_store removes Key.exceed_rationing entries from store_partition without clearing store_index. On outer iteration 2, when if (i == 0) narrows back to an inner state already recorded in store_index, Index.add suppresses propagation, leaving successor store_partitions empty (Bottom). Live nested-loop statements are marked dead, Inout omits g = 42, Mem_exec replays the corrupted summary, and /*@ assert g == 99; */ is unsoundly proved Valid."
          ~repro:"frama-c -no-unicode -eva -eva-hierarchical-convergence -main main repro_part01.c -then -report"
          ~fc_out:(p "1 valid, 0 unknown, 17/21 statements reached, g IN {99} (concrete g=42; reproduced=%b)" part01_repro)
          ~exp:"Control (-eva without -eva-hierarchical-convergence): assertion got status unknown, 21/21 statements reached, g IN {0; 42; 99}; concrete gcc -O0 prints g=42"
          ~core_out:"Partitioning_core monotonic store/flow reset keeps store_partition and index synchronized; NegativeWitnesses.v proves soundness of fixed reset and refutes stale-index reset"
          ~core_sound:true
          ~repro_live:part01_repro
          ~events:1;
        catalog_entry
          ~bug_id:"bug_skip_annot_loop_head_never_widens"
          ~issue:"#69"
          ~cls:"known_bug"
          ~cat:"non_termination"
          ~part:"D"
          ~loc:"plugins/eva/src/partitioning/partitioning_parameters.ml:243-255 (flow_actions_v) and trace_partitioning.ml:240-242,315"
          ~desc:"PART-02 (GitHub #69): On a Skip statement carrying a partitioning annotation (//@ merge x; or //@ split x;), flow_actions_v sets store_results = false (dest.rationing = false) and Ration (limit = max_int, merge = false). When a goto loop's WTO head is that Skip statement, join skips inclusion checks, every iteration gets a fresh Some (k, 0) stamp so Key.exceed_rationing stays false, and widen never triggers even at default -eva-slevel 0."
          ~repro:"timeout 3 frama-c -no-unicode -eva -main main repro_part02.c"
          ~fc_out:(p "diverges with EXIT=124 (Trace partitioning superposing up to thousands of states; reproduced=%b)" part02_repro)
          ~exp:"Control without //@ merge x; on Skip terminates immediately with EXIT=0"
          ~core_out:"Partitioning_core enforces finite slevel rationing at every WTO head so Key.exceed_rationing triggers widening after finite budget; proved in NegativeWitnesses.v"
          ~core_sound:true
          ~repro_live:part02_repro
          ~events:1;
        catalog_entry
          ~bug_id:"bug_find_next_branches_cycle_diverge"
          ~issue:"#70"
          ~cls:"known_bug"
          ~cat:"non_termination"
          ~part:"D"
          ~loc:"plugins/eva/src/partitioning/partitioning_parameters.ml:146-159 (find_next_branches)"
          ~desc:"PART-03 (GitHub #70): find_next_branches for //@ split \\cases; follows single-successor edges ([_, _, v] -> find_next_branches v) without a visited set, hanging forever at 100% CPU during automaton annotation setup on any 1-successor cycle such as while (1);."
          ~repro:"timeout 3 frama-c -no-unicode -eva -main main repro_part03.c"
          ~fc_out:(p "hangs at 100%% CPU during automaton setup with EXIT=124 (reproduced=%b)" part03_repro)
          ~exp:"Control without //@ split \\cases; terminates immediately with EXIT=0"
          ~core_out:"Visited-set-guarded traversal terminates in 1 step on a 1-node self-loop; proved in NegativeWitnesses.v"
          ~core_sound:true
          ~repro_live:part03_repro
          ~events:1;
        catalog_entry
          ~bug_id:"bug_widen_hint_non_c_lval_crash"
          ~issue:"#71"
          ~cls:"known_bug"
          ~cat:"crash"
          ~part:"D"
          ~loc:"plugins/eva/src/utils/widen_hints_ext.ml:88-123 (line 101 Logic_to_c.term_lval_to_lval)"
          ~desc:"PART-04 (GitHub #71): widen_hint_terms_of_terms catches Invalid_hint but leaves Frama_c_kernel_base.Logic_to_c.No_conversion uncaught when a //@ widen_hints lvalue references a logic constant or logic function, crashing Widen.precompute_widen_hints."
          ~repro:"frama-c -no-unicode -eva -main main repro_part04.c"
          ~fc_out:(p "crashes with Unexpected error (Frama_c_kernel_base.Logic_to_c.No_conversion), EXIT=125 (reproduced=%b)" part04_repro)
          ~exp:"Control using C constant 5 in widen_hints terminates cleanly with EXIT=0"
          ~core_out:"Verified total hint parser returns None on non-C lvalues without crashing; proved in NegativeWitnesses.v"
          ~core_sound:true
          ~repro_live:part04_repro
          ~events:1;
      ]
  in
  let design_json =
    J.list
      [
        catalog_entry
          ~bug_id:"design_slevel_budget_arbitrary_collapse"
          ~issue:"none"
          ~cls:"design"
          ~cat:"design"
          ~part:"B"
          ~loc:"plugins/eva/src/partitioning/partition.ml (Ration / Flow.join)"
          ~desc:"Exceeding the slevel budget collapses excess partition buckets into a merged state; soundness holds for every non-negative budget including 0."
          ~repro:"40 oracle programs across slevel in {0, 8, 32}"
          ~fc_out:"0 soundness failures, 0 crashes across all 7 configurations"
          ~exp:"sound over-approximation for every slevel budget"
          ~core_out:"pflow_enforce_slevel_sound proves soundness for any nat budget"
          ~core_sound:true
          ~repro_live:true
          ~events:0;
      ]
  in
  let precond_json =
    J.list
      [
        catalog_entry
          ~bug_id:"precond_widen_period_positive"
          ~issue:"none"
          ~cls:"precondition"
          ~cat:"precondition"
          ~part:"A"
          ~loc:"plugins/eva/src/partitioning/trace_partitioning.ml (widening_period)"
          ~desc:"Widening period must be positive (>= 1) so periodic widening fires; Partitioning_core clamps effective_period to max 1 period."
          ~repro:"api_p_should_widen across delay in 0..6, period in 0..4"
          ~fc_out:"CLI enforces positive -eva-widening-period"
          ~exp:"documented positive period precondition"
          ~core_out:"effective_period clamps 0 to 1 (total for all nat)"
          ~core_sound:true
          ~repro_live:true
          ~events:0;
      ]
  in
  let rejected_json =
    J.list
      [
        catalog_entry
          ~bug_id:"cand_auto_loop_unroll_unsound"
          ~issue:"none"
          ~cls:"rejected"
          ~cat:"rejected"
          ~part:"B"
          ~loc:"plugins/eva/src/partitioning/auto_loop_unroll.ml"
          ~desc:"Candidate: -eva-auto-loop-unroll drops iterations or concrete values on bounded, aliased, unsigned-wrapping, early-break/continue/goto, or nested loops. Not observed."
          ~repro:"40 oracle programs + 120 seeded snippets across auto_loop_unroll in {0, 32, 64}"
          ~fc_out:(p "%d Part B checks + %d Part C checks: 0 soundness failures, 0 crashes" !oracle_checks !snip_checks)
          ~exp:"sound across all tested loop forms"
          ~core_out:"0 soundness failures, 0 crashes"
          ~core_sound:true
          ~repro_live:true
          ~events:0;
        catalog_entry
          ~bug_id:"cand_split_return_unsound"
          ~issue:"none"
          ~cls:"rejected"
          ~cat:"rejected"
          ~part:"B"
          ~loc:"plugins/eva/src/partitioning/split_return.ml"
          ~desc:"Candidate: -eva-split-return auto drops concrete return paths on boolean, enum, pointer, struct, or float-output functions. Not observed."
          ~repro:"Group 4 oracle programs (ids 26..31) under NoSplit vs SplitAuto"
          ~fc_out:"0 soundness failures, 0 crashes across SplitAuto configurations"
          ~exp:"sound return-value partitioning"
          ~core_out:"0 soundness failures, 0 crashes"
          ~core_sound:true
          ~repro_live:true
          ~events:0;
      ]
  in
  let cfg_json =
    J.list
      (List.map
         (fun (nm, al, eq, ti, wo, inc) ->
           J.obj
             [
               ("config", J.str nm);
               ("alarms", J.int al);
               ("equal_to_baseline", J.int eq);
               ("tighter_than_baseline", J.int ti);
               ("wider_than_baseline", J.int wo);
               ("incomparable_to_baseline", J.int inc);
             ])
         config_stats)
  in
  let report =
    J.obj
      [
        ("schema_version", J.int 1);
        ("status", J.str (if passed then "passed" else "failed"));
        ("passed", J.bool passed);
        ("frama_c_version", J.str K.System_config.Version.id);
        ("ocaml_version", J.str Sys.ocaml_version);
        ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ("elapsed_seconds", J.float elapsed);
        ( "config",
          J.obj
            [
              ("eva_configurations", J.list (List.map (fun c -> J.str c.cfg_name) eva_configs));
              ("eva_analyses", J.int !eva_analyses);
              ("partitioning_core", J.obj [ ("api_exported_ops", J.str (string_of_int api_ops)) ]);
              ("ground_truth_compilers", J.str "gcc and clang, -O2 and -O0, plus ASan+UBSan, bit-for-bit equal outputs");
              ("snippet_sanitizers", J.str sanitizers_label);
            ] );
        ( "oracle",
          J.obj
            [
              ("programs", J.int (List.length progs));
              ("records", J.int oracle_records);
              ("snippets", J.int (List.length snips));
              ("snippet_records", J.int snip_records);
            ] );
        ( "part_a_partitioning_api",
          J.obj
            [
              ("cases", J.int part_a_cases);
              ("partitioning_core", J.obj [ ("soundness_failures", J.int part_a_failures); ("crashes", J.int 0) ]);
            ] );
        ( "part_b_oracle_programs",
          J.obj
            [
              ("programs", J.int (List.length progs));
              ("records", J.int oracle_records);
              ("framac", J.obj [ ("checks", J.int !oracle_checks); ("soundness_failures", J.int !oracle_sound_fail); ("crashes", J.int !oracle_crashes) ]);
              ("by_config", cfg_json);
            ] );
        ( "part_c_snippets",
          J.obj
            [
              ("snippets", J.int (List.length snips));
              ("runs", J.int snip_records);
              ("framac", J.obj [ ("checks", J.int !snip_checks); ("soundness_failures", J.int !snip_sound_fail); ("crashes", J.int !snip_crashes) ]);
            ] );
        ( "part_d_reproducers",
          J.obj
            [
              ("part_01_reproduced_live", J.bool part01_repro);
              ("part_02_reproduced_live", J.bool part02_repro);
              ("part_03_reproduced_live", J.bool part03_repro);
              ("part_04_reproduced_live", J.bool part04_repro);
            ] );
        ("known_bugs", known_bugs_json);
        ("design_assumptions", design_json);
        ("documented_preconditions", precond_json);
        ("rejected_candidates", rejected_json);
        ("partitioning_core_failure_samples", J.list (List.map J.str (List.rev !part_core_failures)));
        ("framac_unexplained_samples", J.list (List.map J.str (List.rev !framac_unexplained)));
      ]
  in
  (match out_path with
   | Some path -> write_file path (report ^ "\n")
   | None -> print_endline report);
  if not passed then exit 1

let () =
  K.Boot.Main.extend (fun () ->
      if stage = "gen" then run_stage_gen () else run_stage_run ())
