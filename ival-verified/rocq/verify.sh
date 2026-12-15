#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

mkdir -p extracted

echo "[1/5] Checking for forbidden proof holes (Admitted, Axiom, Parameter, Conjecture)..."
ADMITTED_HITS="$(grep -En '(\bAdmitted\b|^[[:space:]]*(Axiom|Axioms|Parameter|Parameters|Conjecture|Variable)\b)' \
  IvalSpec.v IvalLattice.v IvalArith.v IvalBackward.v IvalBitwise.v IvalExtended.v IvalReduce.v NegativeWitnesses.v IvalCompCertBridge.v Extract.v ExtractDiff.v || true)"
if [ -n "$ADMITTED_HITS" ]; then
  echo "ERROR: Found forbidden proof hole or axiom declaration:"
  echo "$ADMITTED_HITS"
  exit 1
fi

echo "[2/5] Running clean Rocq 9.2 + CompCert 3.18 build and extraction via dune..."
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
cleanup() {
  rm -rf "$BUILD_DIR" "$BUILD_LOG" "${PARITY_JSON:-}"
}
trap cleanup EXIT

START_NS="$(date +%s%N)"
dune build --build-dir "$BUILD_DIR" 2>&1 | tee "$BUILD_LOG"
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"

echo "[3/5] Verifying Print Assumptions outputs..."
EXPECTED_CHECKS="$(grep -c '^Print Assumptions ' Extract.v)"
CLOSED_COUNT="$(grep -c '^Closed under the global context$' "$BUILD_LOG" || true)"
AXIOM_LINES="$(grep -En '^Axioms:' "$BUILD_LOG" || true)"

if [ -n "$AXIOM_LINES" ]; then
  echo "ERROR: Detected non-empty axiom dependencies:"
  echo "$AXIOM_LINES"
  exit 1
fi

if [ "$CLOSED_COUNT" -ne "$EXPECTED_CHECKS" ]; then
  echo "ERROR: Expected $EXPECTED_CHECKS 'Closed under the global context' lines, got $CLOSED_COUNT"
  exit 1
fi
echo "  Verified: $CLOSED_COUNT / $EXPECTED_CHECKS theorems are Closed under the global context."

echo "[4/5] Copying extracted OCaml files, checking Extract.v/ExtractDiff.v parity, native compilation + signatures..."
# Extract.v extracts what Frama-C links (ival_core_rocq); ExtractDiff.v extracts what the
# differential harness links (ival_diff_rocq): the same operations and those no Frama-C file calls.
for m in ival_core_rocq ival_diff_rocq; do
  for ext in ml mli; do
    if [ ! -f "$BUILD_DIR/default/$m.$ext" ]; then
      echo "ERROR: extraction did not produce $m.$ext" >&2
      exit 1
    fi
    cp -f "$BUILD_DIR/default/$m.$ext" "extracted/$m.$ext"
  done
done
EXTRA_EXTRACTED="$(ls extracted | grep -Ev '^ival_(core|diff)_rocq\.mli?$' || true)"
if [ -n "$EXTRA_EXTRACTED" ]; then
  echo "ERROR: unexpected files in extracted/: $EXTRA_EXTRACTED" >&2
  exit 1
fi
PARITY_JSON="$(mktemp)"
python3 - "$PARITY_JSON" <<'PARITY'
import json, pathlib, re, sys

def strip_coq_comments(text):
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

def directives(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", text)]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

for name in ("Extract.v", "ExtractDiff.v"):
    text = pathlib.Path(name).read_text(encoding="utf-8")
    if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", text, re.M):
        sys.exit(f"ERROR: {name} must not state theorems or lemmas")
if re.search(r"^\s*Print\s+Assumptions\b", pathlib.Path("ExtractDiff.v").read_text(encoding="utf-8"), re.M):
    sys.exit("ERROR: the axiom audit (Print Assumptions) belongs to Extract.v")
core_directives = directives("Extract.v")
if not core_directives or core_directives != directives("ExtractDiff.v"):
    sys.exit("ERROR: Extract.v and ExtractDiff.v state different extraction directives")

def blocks(text):
    return [b.strip("\n") for b in text.split("\n\n") if b.strip()]

shared = {}
for ext in ("ml", "mli"):
    core = blocks(pathlib.Path(f"extracted/ival_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(blocks(pathlib.Path(f"extracted/ival_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of ival_core_rocq.{ext} are not in ival_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    m = re.search(r'Extraction\s+"[^"]+"\s+([^.]+)\.', text)
    return m.group(1).split()

pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_operations": len(roots("Extract.v")),
    "diff_operations": len(roots("ExtractDiff.v")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of ival_core_rocq found verbatim in ival_diff_rocq.")
PARITY

TMP_COMPILE="$(mktemp -d)"
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
for m in ival_core_rocq ival_diff_rocq; do
  cp -f "extracted/$m.ml" "extracted/$m.mli" "$TMP_COMPILE/"
done

python3 - "$TMP_COMPILE/sig_check.ml" <<'PY'
import pathlib, sys
pathlib.Path(sys.argv[1]).write_text(
"""module type IVAL_CORE = sig
  type itv = { min : Z.t option; max : Z.t option; rem : Z.t; modu : Z.t }
  type 'a or_bottom = Bottom | Value of 'a
  val top : itv
  val inject_singleton : Z.t -> itv
  val inject_range : Z.t option -> Z.t option -> itv
  val mem : Z.t -> itv -> bool
  val is_included : itv -> itv -> bool
  val join : itv -> itv -> itv
  val narrow : itv -> itv -> itv or_bottom
  val widen : Z.t list -> itv -> itv -> itv
  val neg : itv -> itv
  val abs : itv -> itv
  val add_singleton_int : Z.t -> itv -> itv
  val add : itv -> itv -> itv
  val scale : Z.t -> itv -> itv
  val mul : itv -> itv -> itv
  val div : itv -> itv -> itv or_bottom
  val ediv : itv -> itv -> itv or_bottom
  val c_rem : itv -> itv -> itv or_bottom
  val complement_under : Z.t -> Z.t -> itv -> itv or_bottom
  val cast : Z.t -> bool -> itv -> itv
  val backward_mult_int_left : itv -> itv -> itv option or_bottom
  val diff_if_one : itv -> itv -> itv or_bottom
  val wf_bool : itv -> bool
  val make_or_bottom : Z.t option -> Z.t option -> Z.t -> Z.t -> itv or_bottom
  val cardinal : itv -> Z.t option
  val cardinal_zero_or_one : itv -> bool
  val intersects : itv -> itv -> bool
  val link : itv -> itv -> itv
  val add_under : itv -> itv -> itv or_bottom
  val scale_div : bool -> Z.t -> itv -> itv
  val scale_div_under : bool -> Z.t -> itv -> itv or_bottom
  val scale_rem : bool -> Z.t -> itv -> itv
  val subdivide : itv -> (itv * itv) option
  val reduce_sign : itv -> bool -> itv or_bottom
  val reduce_bit : Z.t -> itv -> bool -> itv or_bottom
end

module type IVAL_DIFF = sig
  type itv = { min : Z.t option; max : Z.t option; rem : Z.t; modu : Z.t }
  type 'a or_bottom = Bottom | Value of 'a
  type relation = Lt | Le | Gt | Ge | Eq | Ne
  type truth = True | False | Unknown
  val top : itv
  val inject_singleton : Z.t -> itv
  val inject_range : Z.t option -> Z.t option -> itv
  val make : Z.t option -> Z.t option -> Z.t -> Z.t -> itv or_bottom
  val mem : Z.t -> itv -> bool
  val is_included : itv -> itv -> bool
  val join : itv -> itv -> itv
  val narrow : itv -> itv -> itv or_bottom
  val widen : Z.t list -> itv -> itv -> itv
  val neg : itv -> itv
  val abs : itv -> itv
  val add_singleton_int : Z.t -> itv -> itv
  val add : itv -> itv -> itv
  val sub : itv -> itv -> itv
  val scale : Z.t -> itv -> itv
  val mul : itv -> itv -> itv
  val div : itv -> itv -> itv or_bottom
  val ediv : itv -> itv -> itv or_bottom
  val c_rem : itv -> itv -> itv or_bottom
  val complement_under : Z.t -> Z.t -> itv -> itv or_bottom
  val cast : Z.t -> bool -> itv -> itv
  val forward_comp : relation -> itv -> itv -> truth
  val backward_comp_left : relation -> itv -> itv -> itv or_bottom
  val backward_mult_int_left : itv -> itv -> itv option or_bottom
  val diff_if_one : itv -> itv -> itv or_bottom
  val bitwise_signed_not : itv -> itv
  val bitwise_unsigned_not : Z.t -> itv -> itv
  val bitwise_and : itv -> itv -> itv
  val bitwise_or : itv -> itv -> itv
  val bitwise_xor : itv -> itv -> itv
  val shift_left : itv -> itv -> itv or_bottom
  val shift_right : itv -> itv -> itv or_bottom
  val extract_bits : Z.t -> Z.t -> itv -> itv
  val wf_bool : itv -> bool
  val make_or_bottom : Z.t option -> Z.t option -> Z.t -> Z.t -> itv or_bottom
  val cardinal : itv -> Z.t option
  val cardinal_zero_or_one : itv -> bool
  val intersects : itv -> itv -> bool
  val link : itv -> itv -> itv
  val add_under : itv -> itv -> itv or_bottom
  val scale_div : bool -> Z.t -> itv -> itv
  val scale_div_under : bool -> Z.t -> itv -> itv or_bottom
  val scale_rem : bool -> Z.t -> itv -> itv
  val subdivide : itv -> (itv * itv) option
  val reduce_sign : itv -> bool -> itv or_bottom
  val reduce_bit : Z.t -> itv -> bool -> itv or_bottom
end

(* What Frama-C links: the 34 operations of Extract.v. *)
module Core_check : IVAL_CORE = Ival_core_rocq

(* What the differential harness links: those and the 12 no Frama-C file calls. *)
module Check : IVAL_DIFF = Ival_diff_rocq

let () =
  (* Smoke test the three fixed Frama-C 34.0~beta bug cases *)
  (match Check.complement_under Z.zero (Z.of_int 5)
           (Check.inject_range (Some (Z.of_int 10)) (Some (Z.of_int 20))) with
   | Check.Value r ->
     assert (Check.mem Z.zero r);
     assert (Check.mem (Z.of_int 5) r);
     assert (not (Check.mem (Z.of_int 6) r))
   | Check.Bottom -> assert false);
  (match Check.c_rem (Check.inject_singleton (Z.of_int 3))
           (Check.inject_range (Some (Z.of_int (-5))) (Some Z.zero)) with
   | Check.Value r -> assert (Check.mem Z.one r)
   | Check.Bottom -> assert false);
  (match Check.backward_mult_int_left
           (Check.inject_range (Some (Z.of_int (-2))) (Some (Z.of_int 2)))
           (Check.inject_singleton (Z.of_int 4)) with
   | Check.Value (Some r) -> assert (Check.mem (Z.of_int (-2)) r)
   | _ -> assert false);
  (* Smoke test Euclidean vs C99 division on negative divisors *)
  (match Check.ediv (Check.inject_singleton (Z.of_int (-7)))
           (Check.inject_singleton (Z.of_int (-2))) with
   | Check.Value r ->
     assert (Check.mem (Z.of_int 4) r);
     assert (not (Check.mem (Z.of_int 3) r))
   | Check.Bottom -> assert false);
  (match Check.div (Check.inject_singleton (Z.of_int (-7)))
           (Check.inject_singleton (Z.of_int (-2))) with
   | Check.Value r ->
     assert (Check.mem (Z.of_int 3) r);
     assert (not (Check.mem (Z.of_int 4) r))
   | Check.Bottom -> assert false);
  (* Milestone 2 smoke tests: bitwise ops, shifts, negative values, huge shift no-OOM *)
  let r_snot = Check.bitwise_signed_not (Check.inject_range (Some (Z.of_int (-5))) (Some (Z.of_int 3))) in
  assert (Check.mem (Z.of_int (-4)) r_snot);
  assert (Check.mem (Z.of_int 4) r_snot);
  let r_unot = Check.bitwise_unsigned_not (Z.of_int 8) (Check.inject_singleton Z.zero) in
  assert (Check.mem (Z.of_int 255) r_unot);
  let r_and = Check.bitwise_and
      (Check.inject_range (Some (Z.of_int (-10))) (Some (Z.of_int 15)))
      (Check.inject_singleton (Z.of_int 7)) in
  assert (Check.mem (Z.of_int 6) r_and);
  assert (not (Check.mem (Z.of_int 8) r_and));
  let r_or = Check.bitwise_or
      (Check.inject_singleton (Z.of_int 5))
      (Check.inject_singleton (Z.of_int (-3))) in
  assert (Check.mem (Z.of_int (-3)) r_or);
  let r_xor = Check.bitwise_xor
      (Check.inject_range (Some (Z.of_int 0)) (Some (Z.of_int 7)))
      (Check.inject_range (Some (Z.of_int 0)) (Some (Z.of_int 7))) in
  assert (Check.mem (Z.of_int 7) r_xor);
  assert (not (Check.mem (Z.of_int 8) r_xor));
  (match Check.shift_left (Check.inject_singleton (Z.of_int 3))
           (Check.inject_range (Some (Z.of_int (-5))) (Some (Z.of_int (-1)))) with
   | Check.Bottom -> ()
   | Check.Value _ -> assert false);
  (match Check.shift_left (Check.inject_range (Some Z.one) (Some (Z.of_int 5)))
           (Check.inject_singleton (Z.of_int 1_000_000_000)) with
   | Check.Value r -> assert (Check.mem Z.zero r)
   | Check.Bottom -> assert false);
  (match Check.shift_right (Check.inject_singleton (Z.of_int (-7)))
           (Check.inject_singleton Z.one) with
   | Check.Value r ->
     assert (Check.mem (Z.of_int (-4)) r);
     assert (not (Check.mem (Z.of_int (-3)) r))
   | Check.Bottom -> assert false);
  let r_ext = Check.extract_bits (Z.of_int 4) (Z.of_int 7) (Check.inject_singleton (Z.of_int 0xab)) in
  assert (Check.mem (Z.of_int 0xa) r_ext);
  assert (not (Check.mem (Z.of_int 0xb) r_ext));
  (* Wave 1 smoke tests: wf_bool, cardinal, intersects, link, add_under,
     scale_div, scale_div_under, scale_rem, subdivide, reduce_sign, reduce_bit *)
  let itv_1_10 = Check.inject_range (Some Z.one) (Some (Z.of_int 10)) in
  assert (Check.wf_bool itv_1_10);
  assert (not (Check.wf_bool { Check.min = Some (Z.of_int 10); max = Some Z.one; rem = Z.zero; modu = Z.one }));
  assert (Check.cardinal itv_1_10 = Some (Z.of_int 10));
  assert (Check.cardinal Check.top = None);
  assert (Check.cardinal_zero_or_one (Check.inject_singleton (Z.of_int 5)));
  assert (not (Check.cardinal_zero_or_one itv_1_10));
  assert (Check.intersects itv_1_10 (Check.inject_range (Some (Z.of_int 10)) (Some (Z.of_int 20))));
  assert (not (Check.intersects itv_1_10 (Check.inject_range (Some (Z.of_int 11)) (Some (Z.of_int 20)))));
  (* link bug witness: disjoint [0..10] and [20..30] must not bridge gap *)
  let lnk_gap = Check.link (Check.inject_range (Some Z.zero) (Some (Z.of_int 10)))
                           (Check.inject_range (Some (Z.of_int 20)) (Some (Z.of_int 30))) in
  assert (not (Check.mem (Z.of_int 15) lnk_gap));
  let lnk_adj = Check.link (Check.inject_range (Some Z.zero) (Some (Z.of_int 10)))
                           (Check.inject_range (Some (Z.of_int 11)) (Some (Z.of_int 20))) in
  assert (Check.mem (Z.of_int 15) lnk_adj);
  (match Check.add_under itv_1_10 itv_1_10 with
   | Check.Value r ->
     assert (Check.mem (Z.of_int 2) r);
     assert (Check.mem (Z.of_int 20) r);
     assert (not (Check.mem Z.one r))
   | Check.Bottom -> assert false);
  let sd_c99 = Check.scale_div false (Z.of_int 2) (Check.inject_range (Some (Z.of_int (-7))) (Some (Z.of_int (-1)))) in
  assert (Check.mem (Z.of_int (-3)) sd_c99);
  assert (Check.mem Z.zero sd_c99);
  let sd_eucl = Check.scale_div true (Z.of_int 2) (Check.inject_range (Some (Z.of_int (-7))) (Some (Z.of_int (-1)))) in
  assert (Check.mem (Z.of_int (-4)) sd_eucl);
  assert (not (Check.mem Z.zero sd_eucl));
  (match Check.make (Some (Z.of_int (-6))) (Some (Z.of_int 6)) Z.zero (Z.of_int 6) with
   | Check.Value even6 ->
     (match Check.scale_div_under false (Z.of_int 2) even6 with
      | Check.Value r ->
        assert (Check.mem (Z.of_int (-3)) r);
        assert (Check.mem Z.zero r);
        assert (Check.mem (Z.of_int 3) r);
        assert (not (Check.mem Z.one r))
      | Check.Bottom -> assert false)
   | Check.Bottom -> assert false);
  let sr = Check.scale_rem false (Z.of_int 4) (Check.inject_range (Some (Z.of_int (-5))) (Some (Z.of_int (-4)))) in
  assert (Check.mem (Z.of_int (-1)) sr);
  assert (Check.mem Z.zero sr);
  assert (Check.subdivide (Check.inject_singleton (Z.of_int 5)) = None);
  (match Check.subdivide itv_1_10 with
   | Some (a, b) ->
     assert (Check.wf_bool a && Check.wf_bool b);
     assert (Check.mem (Z.of_int 5) a && not (Check.mem (Z.of_int 6) a));
     assert (Check.mem (Z.of_int 6) b && not (Check.mem (Z.of_int 5) b))
   | None -> assert false);
  (* reduce_sign bug witnesses: [1..10] true -> Bottom, [-10..-1] false -> Bottom,
     [-10..0] false -> [0..0], [-10..-5] true -> [-10..-5] *)
  assert (Check.reduce_sign itv_1_10 true = Check.Bottom);
  assert (Check.reduce_sign (Check.inject_range (Some (Z.of_int (-10))) (Some (Z.of_int (-1)))) false = Check.Bottom);
  (match Check.reduce_sign (Check.inject_range (Some (Z.of_int (-10))) (Some Z.zero)) false with
   | Check.Value r ->
     assert (Check.mem Z.zero r);
     assert (not (Check.mem (Z.of_int (-1)) r))
   | Check.Bottom -> assert false);
  (match Check.reduce_sign (Check.inject_range (Some (Z.of_int (-10))) (Some (Z.of_int (-5)))) true with
   | Check.Value r ->
     assert (Check.mem (Z.of_int (-5)) r);
     assert (not (Check.mem (Z.of_int (-1)) r))
   | Check.Bottom -> assert false);
  (match Check.reduce_bit (Z.of_int 2) (Check.inject_range (Some Z.zero) (Some (Z.of_int 15))) true with
   | Check.Value r ->
     assert (Check.mem (Z.of_int 4) r);
     assert (not (Check.mem (Z.of_int 3) r));
     assert (Check.mem (Z.of_int 15) r)
   | Check.Bottom -> assert false);
  assert (Check.reduce_bit (Z.of_int 3) (Check.inject_range (Some Z.zero) (Some (Z.of_int 7))) true = Check.Bottom);
  ignore Core_check.top;
  print_endline "OCaml IVAL_CORE 34-op and IVAL_DIFF 46-op signatures + smoke check passed."
""",
    encoding="utf-8",
    newline=chr(10),
)
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml ival_core_rocq.mli ival_core_rocq.ml ival_diff_rocq.mli ival_diff_rocq.ml sig_check.ml \
    -o sig_check
  ./sig_check
)
rm -rf "$TMP_COMPILE"

echo "[5/5] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$CLOSED_COUNT" "$PARITY_JSON" <<'PY'
import json, pathlib, re, subprocess, sys

build_seconds = float(sys.argv[1])
assumptions_checked = int(sys.argv[2])
parity = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))

rocq_files = [
    "IvalSpec.v",
    "IvalLattice.v",
    "IvalArith.v",
    "IvalBackward.v",
    "IvalBitwise.v",
    "IvalExtended.v",
    "IvalReduce.v",
    "NegativeWitnesses.v",
    "IvalCompCertBridge.v",
    "Extract.v",
    "ExtractDiff.v",
]

loc_by_file = {}
theorems_by_file = {}
lemmas_by_file = {}
for fname in rocq_files:
    text = pathlib.Path(fname).read_text(encoding="utf-8")
    lines = text.splitlines()
    loc_by_file[fname] = len(lines)
    theorems_by_file[fname] = len(re.findall(r"^\s*Theorem\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_loc = {
    "zarith_shim.ml": len(pathlib.Path("zarith_shim.ml").read_text(encoding="utf-8").splitlines()),
    "extracted/ival_core_rocq.ml": len(pathlib.Path("extracted/ival_core_rocq.ml").read_text(encoding="utf-8").splitlines()),
    "extracted/ival_core_rocq.mli": len(pathlib.Path("extracted/ival_core_rocq.mli").read_text(encoding="utf-8").splitlines()),
    "extracted/ival_diff_rocq.ml": len(pathlib.Path("extracted/ival_diff_rocq.ml").read_text(encoding="utf-8").splitlines()),
    "extracted/ival_diff_rocq.mli": len(pathlib.Path("extracted/ival_diff_rocq.mli").read_text(encoding="utf-8").splitlines()),
}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": 0,
    "zero_axioms": True,
    "axiom_check_status": "closed_under_global_context",
    "assumptions_checked": assumptions_checked,
    "theorem_count": total_theorems,
    "lemma_count": total_lemmas,
    "total_proved_statements": total_theorems + total_lemmas,
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "rocq_loc_total": sum(loc_by_file.values()),
    "rocq_loc_by_file": loc_by_file,
    "ocaml_loc": ocaml_loc,
    "negative_witnesses": {
        "refute_buggy_complement_under": "refuted",
        "refute_buggy_c_rem": "refuted",
        "refute_buggy_backward_mult_int_left": "refuted",
        "refute_buggy_reduce_sign": "refuted",
        "refute_buggy_reduce_sign_neg_false": "refuted",
        "refute_buggy_reduce_sign_zero_false": "refuted",
        "refute_buggy_reduce_sign_expands": "refuted",
        "refute_buggy_link": "refuted",
        "refute_buggy_subdivide": "refuted",
    },
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_integers",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.Integers: Byte, Short := Make(Wordsize_16), Int, Int64)",
        "widths_covered": [8, 16, 32, 64],
        "bridge_theorem_count": theorems_by_file["IvalCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["IvalCompCertBridge.v"],
        "zero_axioms": True,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/ival_core_rocq.ml",
        "extracted/ival_core_rocq.mli",
        "extracted/ival_diff_rocq.ml",
        "extracted/ival_diff_rocq.mli",
        "zarith_shim.ml",
    ],
}

pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print(json.dumps(report, indent=2))
PY
