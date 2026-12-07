#!/usr/bin/env bash
# Offline verification of logic-eval-ext-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva extended ACSL evaluation (floating-point and real terms,
# lifetime and indeterminate-memory predicates, multi-label \at, loop
# annotations, behaviors, specification transfer, library fallback) proved
# against upstream CompCert 3.18 and Flocq 4.2.2, composed on IvalVerified
# and FvalVerified.  Six gates; any
# failure exits non-zero and leaves a rocq_report.json with
# "status": "failed".  The source tree is only written in rocq_report.json
# (gate 6); extracted/ is compared, never rewritten.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${LOGIC_EVAL_EXT_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  ExtCommon.v
  FloatReal.v
  Lifetime.v
  EvalOpUnder.v
  Labels.v
  SpecExt.v
  LogicEvalExtApi.v
  LogicExtCompCertBridge.v
  NegativeWitnesses.v
  Extract.v
)

GATE_NAMES=(
  source_hygiene
  clean_build
  assumption_audit
  extraction_hygiene
  ocaml_compile_and_smoke
  negative_witnesses_and_report
)

rm -f rocq_report.json

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
EXTRACT_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
CURRENT_GATE=0
finish() {
  rc=$?
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" \
    "$EXTRACT_JSON" "$SIG_OUT"
  if [ "$rc" -ne 0 ]; then
    name="setup"
    if [ "$CURRENT_GATE" -ge 1 ]; then
      name="${GATE_NAMES[$((CURRENT_GATE - 1))]}"
    fi
    {
      echo '{'
      echo '  "track": "B",'
      echo '  "tool": "rocq",'
      echo '  "status": "failed",'
      echo "  \"failed_gate\": ${CURRENT_GATE},"
      echo "  \"failed_gate_name\": \"${name}\""
      echo '}'
    } > "$SCRIPT_DIR/rocq_report.json"
    echo "VERIFY FAILED at gate ${CURRENT_GATE}/6 (${name})." >&2
  fi
  exit "$rc"
}
trap finish EXIT

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches, shim..."
python3 - "$HOLES_JSON" "$FVAL_ROCQ_DIR" "${ROCQ_FILES[@]}" <<'PY'
import hashlib, json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == chr(10):
                out.append(chr(10))
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
fval_dir = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from the audited list {sorted(files)}")

pat = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
    r"Hypothesis|Hypotheses|Context|Abort)\b"
)
hits = []
admitted = 0
for fname in files:
    raw = pathlib.Path(fname).read_bytes()
    if bytes([13]) in raw:
        hits.append(f"{fname}: CR line ending")
    if bytes([9]) in raw:
        hits.append(f"{fname}: TAB character")
    if any(c > 127 for c in raw):
        hits.append(f"{fname}: non-ASCII byte")
    if len(raw.splitlines()) > 1500:
        hits.append(f"{fname}: more than 1500 lines")
    text = strip_coq_comments(raw.decode("utf-8", errors="replace"))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
caches = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
)
for c in caches:
    hits.append(f"{c}: solver cache file in the source tree")
outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in the source tree")

SHIMS = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
shim_sha = {}
for name in SHIMS:
    mine = pathlib.Path(name)
    ref = fval_dir / name
    if not mine.is_file() or not ref.is_file():
        hits.append(f"{name} or {ref} is missing")
    elif mine.read_bytes() != ref.read_bytes():
        hits.append(f"{name} is not byte-identical to {ref}")
    else:
        shim_sha[name] = hashlib.sha256(mine.read_bytes()).hexdigest()
for script in ("verify.sh",):
    raw = pathlib.Path(script).read_bytes()
    if bytes([13]) in raw or any(c > 127 for c in raw):
        hits.append(f"{script}: CR line ending or non-ASCII byte")

if hits:
    print("ERROR: Found forbidden proof hole, declaration, encoding problem, cache or stray file:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
out_path.write_text(
    json.dumps({
        "admitted_count": admitted,
        "files": len(files),
        "shim_sha256": shim_sha,
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      "(ASCII, LF, no tabs, no solver cache, no build output, <= 1500 lines each); "
      "zarith_shim.ml, float_shim.ml and float_shim_stubs.c byte-identical to fval-verified.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/logicevalext"

copy_theory_no_extract() {
  local src="$1"
  local dst="$2"
  cp -f "$src/dune" "$dst/dune"
  for f in "$src"/*.v; do
    local base
    base="$(basename "$f")"
    if [ "$base" != "Extract.v" ]; then
      cp -f "$f" "$dst/$base"
    fi
  done
}

copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/logicevalext/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  dune build --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  cat "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"
CACHE_FILES="$(find . "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" \
  \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source trees:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

CURRENT_GATE=3
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem)..."
python3 - "$BUILD_LOG" "$ASSUMP_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == chr(10):
                out.append(chr(10))
            i += 1
    return "".join(out)

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")
if len(directives) != len(re.findall(r"\bPrint\s+Assumptions\b", extract_text)):
    sys.exit("ERROR: a Print Assumptions command of Extract.v is not in the audited one-per-line form")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

theorems = []
for fname in rocq_files:
    if fname == "Extract.v":
        continue
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    mod = fname[:-2]
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", text, re.M)]
if re.search(r"^\s*Theorem\s", extract_text, re.M):
    sys.exit("ERROR: Extract.v must not state theorems")
missing = sorted(set(theorems) - set(directives))
extra = sorted(set(directives) - set(theorems))
if missing or extra:
    print("ERROR: Print Assumptions directives do not match the Theorem set:")
    for t in missing:
        print(f"  missing directive: {t}")
    for t in extra:
        print(f"  directive without Theorem: {t}")
    sys.exit(1)

ALLOWED_REALS_AXIOMS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}
UPSTREAM_COMPCERT_PARAMETERS = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}
FILE_MAX_CLASS = {
    "ExtCommon": "closed",
    "FloatReal": "reals",
    "Lifetime": "closed",
    "EvalOpUnder": "closed",
    "Labels": "closed",
    "SpecExt": "closed",
    "LogicEvalExtApi": "closed",
    "NegativeWitnesses": "reals",
    "LogicExtCompCertBridge": "reals_compcert",
}
RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
for fname in rocq_files:
    if fname != "Extract.v" and fname[:-2] not in FILE_MAX_CLASS:
        sys.exit(f"ERROR: no assumption class declared for {fname}")

name_pat = re.compile(r"^([A-Za-z_][A-Za-z0-9_.']*)(\s*:.*)?$")
enders = ("File ", "Warning:", "Error:", "[", "(cd ", "Entering ", "Leaving ")
blocks = []
i = 0
n = len(log_lines)
while i < n:
    line = log_lines[i]
    if line == "Closed under the global context":
        blocks.append([])
        i += 1
    elif line == "Axioms:":
        axioms = []
        i += 1
        while i < n:
            cur = log_lines[i]
            if cur in ("Closed under the global context", "Axioms:"):
                break
            if cur == "" or cur[0].isspace():
                i += 1
                continue
            if cur.startswith(enders):
                break
            m = name_pat.match(cur)
            if not m:
                sys.exit(f"ERROR: unparsable line inside a Print Assumptions block (log line {i + 1}): {cur!r}")
            axioms.append(m.group(1))
            i += 1
        if not axioms:
            sys.exit(f"ERROR: empty Axioms block before log line {i + 1}")
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

classes = {"closed": [], "reals": [], "reals_compcert": []}
unexpected = []
violations = []
for thm, axioms in zip(directives, blocks):
    axs = set(axioms)
    bad = sorted(axs - ALLOWED_REALS_AXIOMS - UPSTREAM_COMPCERT_PARAMETERS)
    if bad:
        unexpected.append({"theorem": thm, "axioms": bad})
        continue
    if not axs:
        cls = "closed"
    elif axs & UPSTREAM_COMPCERT_PARAMETERS:
        cls = "reals_compcert"
    else:
        cls = "reals"
    classes[cls].append(thm)
    mod = thm.split(".", 1)[0]
    if RANK[cls] > RANK[FILE_MAX_CLASS[mod]]:
        violations.append((thm, cls, FILE_MAX_CLASS[mod], sorted(axs)))

if unexpected:
    print("ERROR: Unexpected axioms detected (outside the Stdlib.Reals allowlist and the CompCert parameters):")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)
if violations:
    print("ERROR: Theorems depend on assumptions above the class allowed for their file:")
    for thm, cls, allowed, axs in violations:
        print(f"  {thm}: class {cls}, file allows at most {allowed}: {axs}")
    sys.exit(1)

by_file = {}
for cls, names in classes.items():
    for thm in names:
        mod = thm.split(".", 1)[0]
        by_file.setdefault(mod + ".v", {"closed": 0, "reals": 0, "reals_compcert": 0})[cls] += 1

core_not_closed = [t for t in classes["reals_compcert"]
                   if not t.startswith("LogicExtCompCertBridge.")]

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": len(classes["closed"]),
    "stdlib_reals_only_count": len(classes["reals"]),
    "stdlib_reals_and_compcert_count": len(classes["reals_compcert"]),
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "upstream_compcert_parameters": sorted(UPSTREAM_COMPCERT_PARAMETERS),
    "file_max_class": {k + ".v": v for k, v in FILE_MAX_CLASS.items()},
    "classes": classes,
    "class_counts_by_file": by_file,
    "zero_compcert_parameters_core": not core_not_closed,
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every extended logic-evaluation file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "no CompCert parameter outside LogicExtCompCertBridge.v, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name logic_eval_ext_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce logic_eval_ext_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/logic_eval_ext_core_rocq.ml"),
    (sys.argv[3], "extracted/logic_eval_ext_core_rocq.mli"),
]:
    fresh = pathlib.Path(src_s).read_bytes()
    dst = pathlib.Path(dst_s)
    if not dst.is_file():
        sys.exit(f"ERROR: committed file {dst_s} is missing")
    committed = dst.read_bytes()
    if bytes([13]) in fresh or bytes([13]) in committed:
        sys.exit(f"ERROR: CR byte in {dst_s} (fresh or committed)")
    if fresh != committed:
        sys.exit(f"ERROR: the fresh extraction differs from the committed {dst_s} "
                 f"({len(fresh)} bytes against {len(committed)})")
    if any(c > 127 for c in fresh):
        sys.exit(f"ERROR: non-ASCII byte in {dst_s}")
    text = fresh.decode("utf-8")
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir()
                if p.name not in ("logic_eval_ext_core_rocq.ml", "logic_eval_ext_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh "
      "extraction byte-identical to extracted/logic_eval_ext_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling the Zarith and float shims + extracted OCaml + LOGIC_EVAL_EXT_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/logic_eval_ext_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/logic_eval_ext_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/logic_eval_ext_core_rocq.mli" LogicEvalExtApi.v <<'PY'
import pathlib, re, sys

LOGIC_EVAL_EXT_CORE = """
api_is_finite api_is_infinite api_is_nan api_is_plus_infinity
api_is_minus_infinity api_reduce_is_finite api_reduce_is_nan api_q
api_r_range api_r_mem api_r_add api_r_sub
api_r_neg api_r_scale api_r_divc api_r_min
api_r_max api_r_abs api_r_cmp api_qmin
api_qmax api_qabs api_qle api_qeq
api_ceval api_aeval api_extremum api_extremum_upstream
api_cmax api_itv_single api_itv_range api_itv_mem
api_freeable api_freeable_upstream api_allocable api_fresh
api_initialized api_dangling api_reduce_initialized api_reduce_dangling
api_apply_frees api_under api_under_upstream api_aeval_at
api_ceval_at api_le_at api_havoc api_active_behaviors
api_behavior_clause api_per_behavior_upstream api_for_behavior api_for_behavior_upstream
api_use_spec_post api_use_spec_post_upstream api_check_from api_check_from_upstream
api_result_after_from api_st_implies api_st_not
""".split()

SMOKE = r"""
module BigZ = Z

open Logic_eval_ext_core_rocq

let z = BigZ.of_int
let q n d = api_q (z n) (z d)
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. Floating-point classification and reduction (double) *)
  let fin a b = FItv (a, b, false) in
  check "is_finite on [0, 1]" (api_is_finite (fin 0.0 1.0) = STrue);
  check "is_finite on +inf" (api_is_finite (fin infinity infinity) = SFalse);
  check "is_finite with NaN unknown" (api_is_finite (FItv (0.0, 1.0, true)) = SUnknown);
  check "is_nan on NaN" (api_is_nan FNaN = STrue);
  check "is_nan on [-0., 0.]" (api_is_nan (fin (-0.0) 0.0) = SFalse);
  check "is_plus_infinity on +inf" (api_is_plus_infinity (fin infinity infinity) = STrue);
  check "is_plus_infinity on [-0., 0.]" (api_is_plus_infinity (fin (-0.0) 0.0) = SFalse);
  check "is_minus_infinity on -inf" (api_is_minus_infinity (fin neg_infinity neg_infinity) = STrue);
  check "is_infinite on [1, +inf]" (api_is_infinite (fin 1.0 infinity) = SUnknown);
  check "reduce is_finite keeps finite part"
    (match api_reduce_is_finite true (FItv (1.0, infinity, true)) with
     | Value (FItv (lo, hi, nan)) -> lo = 1.0 && hi < infinity && not nan
     | _ -> false);
  check "reduce !is_nan removes NaN"
    (match api_reduce_is_nan false (FItv (0.0, 1.0, true)) with
     | Value (FItv (_, _, nan)) -> not nan
     | _ -> false);

  (* 2. Reals *)
  let r a b c d = api_r_range (Some (q a b)) (Some (q c d)) in
  check "real addition" (api_r_mem (api_r_add (r 1 2 1 2) (r 1 4 1 4)) (q 3 4));
  check "real scale by -2" (api_r_mem (api_r_scale (q (-2) 1) (r 0 1 1 1)) (q (-2) 1));
  check "real division by 2" (api_r_mem (api_r_divc (r 19 1 19 1) (q 2 1)) (q 19 2));
  check "abs of [-3, 1] contains 3" (api_r_mem (api_r_abs (r (-3) 1 1 1)) (q 3 1));
  check "max of reals" (api_r_mem (api_r_max (r 0 1 1 1) (r 2 1 3 1)) (q 3 1));
  check "min of reals" (api_r_mem (api_r_min (r 0 1 1 1) (r 2 1 3 1)) (q 0 1));
  check "real lt true" (api_r_cmp QLt (r 0 1 1 1) (r 2 1 3 1) = STrue);
  check "real eq of the two zeros" (api_r_cmp QEq (r 0 1 0 1) (r 0 1 0 1) = STrue);
  check "real ge false" (api_r_cmp QGe (r 0 1 1 1) (r 2 1 3 1) = SFalse);

  (* 3. Extremum *)
  let half = EDivC (EVar, q 2 1) in
  check "extremum_real_empty_range_crash: upstream aborts" (api_extremum_upstream (z 0) (z 19) half = None);
  check "extremum_real_empty_range_crash: fixed contains 19/2"
    (match api_extremum (z 0) (z 19) half with
     | Some (NReal rr) -> api_r_mem rr (q 19 2)
     | _ -> false);
  check "cmax is 19/2" (match api_cmax half (z 0) (z 19) with Some m -> api_qeq m (q 19 2) | None -> false);

  (* 4. Lifetime *)
  let st alive dead = { a_kind = (fun _ -> KHeap); a_life = (fun _ -> { may_alive = alive; may_dead = dead }); a_alloc = [ z 1 ] } in
  let p0 = [ (z 1, api_itv_single (z 0)) ] in
  check "freeable on a live block" (api_freeable (st true false) p0 = STrue);
  check "freeable_ignores_free: upstream valid" (api_freeable_upstream (st false true) p0 = STrue);
  check "freeable_ignores_free: fixed invalid" (api_freeable (st false true) p0 = SFalse);
  check "allocable on a freed block" (api_allocable (st false true) [ z 1 ] = STrue);
  check "fresh between free and malloc" (api_fresh (st false true) (st true false) (z 1) = STrue);
  let b v u e = { ab_val = v; ab_uninit = u; ab_esc = e } in
  check "initialized" (api_initialized [ b true false false; b true false false ] = STrue);
  check "uninitialized padding byte" (api_initialized [ b true false false; b false true false ] = SFalse);
  check "dangling" (api_dangling [ b false false true ] = STrue);
  check "not dangling" (api_dangling [ b true false false ] = SFalse);
  check "reduce initialized drops the flag"
    (match api_reduce_initialized [ b true true false ] with Some [ x ] -> not x.ab_uninit | _ -> false);
  check "reduce initialized on an uninitialized byte is bottom" (api_reduce_initialized [ b false true false ] = None);

  (* 5. Under-approximation *)
  let bd s e v vs vo = { b_start = z s; b_stop = z e; b_value = z v; b_vsize = z vs; b_voffset = z vo } in
  let om = [ bd 0 47 7 32 0; bd 48 55 1 8 0; bd 56 63 7 32 24; bd 64 511 0 32 0 ] in
  check "offsm_under_interval_misaligned: upstream adds 7"
    (List.exists (BigZ.equal (z 7)) (api_under_upstream om (z 32) (z 288) (z 32) (z 32)));
  check "offsm_under_interval_misaligned: fixed drops 7"
    (not (List.exists (BigZ.equal (z 7)) (api_under om (z 32) (z 288) (z 32) (z 32))));
  check "under keeps 0" (List.exists (BigZ.equal (z 0)) (api_under om (z 32) (z 288) (z 32) (z 32)));

  (* 6. Labels *)
  let mem_of k = (fun _ -> api_itv_single (z k)) in
  let env : aenv = function LPre | LOld -> Some (mem_of 3) | LHere -> Some (mem_of 5) | _ -> None in
  check "at Pre <= Here" (api_le_at env (TAt (LPre, TCell (z 0))) (TCell (z 0)) = STrue);
  check "missing LoopEntry is top" (api_aeval_at env LHere (TAt (LLoopEntry, TCell (z 0))) = None);
  check "havoc forgets a cell" (api_itv_mem (z 1000) ((api_havoc (mem_of 3) [ z 0 ]) (z 0)));

  (* 7. Behaviors and specifications *)
  check "per_behavior_unknown_assumes_active: upstream invalid" (api_per_behavior_upstream SUnknown SFalse = SFalse);
  check "per_behavior_unknown_assumes_active: fixed unknown" (api_behavior_clause SUnknown SFalse = SUnknown);
  check "for_behavior_annot_raw_status: upstream invalid" (api_for_behavior_upstream SUnknown SFalse = SFalse);
  check "for_behavior_annot_raw_status: fixed unknown" (api_for_behavior SUnknown SFalse = SUnknown);
  check "use_spec_post_valid_without_hyps: upstream valid" (api_use_spec_post_upstream STrue false = CValid);
  check "use_spec_post_valid_without_hyps: fixed not valid" (api_use_spec_post STrue false = CUnknown);
  let deps w = if BigZ.equal w (z 1) || BigZ.equal w (z 2) then [ z 3 ] else [] in
  check "from_verify_under_assigns_zone: upstream valid" (api_check_from_upstream [] [ z 1; z 2 ] [] deps = STrue);
  check "from_verify_under_assigns_zone: fixed unknown" (api_check_from [] [ z 1; z 2 ] [] deps = SUnknown);
  check "active behaviors" (api_active_behaviors [ STrue; SFalse; SUnknown ] = [ true; false; true ]);
  check "result of a pointer function" (List.exists (BigZ.equal (z 0)) (api_result_after_from RPtr []).rv_bases);
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline "OCaml LOGIC_EVAL_EXT_CORE interface + smoke checks passed."
"""

sig_names = LOGIC_EVAL_EXT_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in LOGIC_EVAL_EXT_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: LOGIC_EVAL_EXT_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of LogicEvalExtApi.v differ from LOGIC_EVAL_EXT_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
code = SMOKE.replace("__API_VALS__", str(len(mli_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  LOGIC_EVAL_EXT_CORE declares {len(sig_names)} api_* values (= LogicEvalExtApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml logic_eval_ext_core_rocq.mli logic_eval_ext_core_rocq.ml sig_check.ml \
    float_shim_stubs.o -cclib -lm -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking the negative-witness catalogue against diff_report.json and writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$SIG_OUT" "$DIFF_REPORT" \
  "$BUILD_LOG" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, subprocess, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == chr(10):
                out.append(chr(10))
            i += 1
    return "".join(out)

build_seconds = float(sys.argv[1])
holes = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
extract_sha = json.loads(pathlib.Path(sys.argv[4]).read_text(encoding="utf-8"))
sig_out = pathlib.Path(sys.argv[5]).read_text(encoding="utf-8")
diff_path = pathlib.Path(sys.argv[6])
build_log = pathlib.Path(sys.argv[7]).read_text(encoding="utf-8", errors="replace")
rocq_files = sys.argv[8:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report the exported operations and a passed smoke test")
exported_ops = int(m.group(1))

loc_by_file = {}
theorems_by_file = {}
lemmas_by_file = {}
stripped = {}
for fname in rocq_files:
    raw = pathlib.Path(fname).read_text(encoding="utf-8")
    loc_by_file[fname] = len(raw.splitlines())
    text = strip_coq_comments(raw)
    stripped[fname] = text
    theorems_by_file[fname] = len(re.findall(r"^\s*Theorem\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_files = [
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
    "extracted/logic_eval_ext_core_rocq.ml",
    "extracted/logic_eval_ext_core_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

CLASSES = {
    "bug": "defect confirmed on live Frama-C by the differential probe",
    "design": "design assumption or latent defect, proved on the model only, not shown reachable",
    "precond": "documented precondition (guard of the source), total answer of the model",
    "cand": "rejected candidate",
}
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
if len(entries) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
stems = [e[0] for e in entries]
if not stems or len(set(stems)) != len(stems):
    sys.exit(f"ERROR: missing or duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
for stem, cls, _lines, _diff in entries:
    if cls not in CLASSES:
        sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls}")

nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
closed = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_closed}")

def owner(name):
    best = None
    for stem in stems:
        for kind, prefix, suffix in (("refutations", "refute_buggy_", ""),
                                     ("fixed_theorems", "fixed_", "_satisfies_spec"),
                                     ("companions", "companion_", "")):
            full = prefix + stem
            ok = name.endswith(suffix) and (
                name == full + suffix or name.startswith(full + "_"))
            if kind == "companions" and name == full:
                ok = False
            if ok and (best is None or len(stem) > len(best[0])):
                best = (stem, kind)
    return best

details = {stem: {"refutations": [], "fixed_theorems": [], "companions": []} for stem in stems}
for t in nw_thms:
    o = owner(t)
    if o is None:
        sys.exit(f"ERROR: NegativeWitnesses theorem {t} belongs to no WITNESS entry")
    details[o[0]][o[1]].append(t)

def statement(name):
    st = re.search(r"^\s*Theorem\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
                   nw_text, re.M | re.S)
    return st.group(1).strip() if st else None

for stem, cls, _lines, _diff in entries:
    d = details[stem]
    if cls == "cand":
        if not (d["refutations"] or d["fixed_theorems"] or d["companions"]):
            sys.exit(f"ERROR: {cls}_{stem} has no theorem")
    elif not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {cls}_{stem} needs at least one refute_buggy_* and one fixed_*_satisfies_spec Theorem")
    for t in d["refutations"]:
        st = statement(t)
        if st is None or not st.startswith("~"):
            sys.exit(f"ERROR: {t} is not stated as the negation of a specification")
    for t in d["fixed_theorems"]:
        st = statement(t)
        if st is None or st.startswith("~"):
            sys.exit(f"ERROR: {t} is stated as a negation")

diff_summary = {"present": False, "path": str(diff_path)}
confirmed_live = set()
notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    for d_item in diff.get("live_defects", []):
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_on_live_frama_c") is True:
            confirmed_live.add(d_item["id"])
    replayed = {
        w.get("id") for w in diff.get("part_e_extracted_core", {}).get("witness_replays", [])
        if isinstance(w, dict) and w.get("upstream_model_reproduces") is True
        and w.get("verified_function_fixed") is True
    }
    confirmed_live &= replayed
    if diff.get("status") != "passed":
        sys.exit("ERROR: diff_report.json does not have status passed")
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "status": diff.get("status"),
        "oracle_programs": diff.get("oracle_programs"),
        "confirmed_live_ids": sorted(confirmed_live),
    }
else:
    notes.append(f"differential report not found: {diff_path}")

witnesses = []
unbacked = []
for stem, cls, lines, diff_id in entries:
    d = details[stem]
    if not diff_path.is_file():
        live = "not_checked_no_diff_report"
    elif diff_id == "none":
        live = "no_diff_report_entry"
    elif diff_id in confirmed_live:
        live = "confirmed_live"
    else:
        live = "diff_id_not_found"
    if cls == "bug" and live != "confirmed_live":
        unbacked.append(f"bug_{stem} (diff={diff_id}: {live})")
    witnesses.append({
        "id": f"{cls}_{stem}",
        "stem": stem,
        "classification": cls,
        "upstream_lines": lines,
        "diff_report_id": None if diff_id == "none" else diff_id,
        "live_status": live,
        "refutations": d["refutations"],
        "fixed_theorems": d["fixed_theorems"],
        "companions": d["companions"],
    })
for u in unbacked:
    notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")
for n_ in notes:
    print("  NOTE: " + n_)
if diff_path.is_file() and unbacked:
    sys.exit("ERROR: a witness classified as a live defect is not confirmed by diff_report.json")

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
float_theorems = []
memory_theorems = []
loop_call_theorems = []
for name, st in statements("LogicExtCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("LogicExtCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("LogicExtCompCertBridge." + name)
    if re.search(r"\bFloat\.|\bFloat32\.|\bfloat32?\b", st):
        float_theorems.append("LogicExtCompCertBridge." + name)
    if re.search(r"\bMem\.(alloc|free|valid_block)\b", st):
        memory_theorems.append("LogicExtCompCertBridge." + name)
    if re.search(r"\bSloop\b|\bScall\b|\beval_funcall\b", st):
        loop_call_theorems.append("LogicExtCompCertBridge." + name)
if not float_theorems or not memory_theorems or not loop_call_theorems:
    sys.exit("ERROR: the CompCert bridge must name Floats, Mem.alloc/free/valid_block and Sloop/Scall")
bridge_counts = assump["class_counts_by_file"].get(
    "LogicExtCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./logicevalext/') and log_lines[i + 1].startswith("Warning:")
)

report = {
    "track": "B",
    "tool": "rocq",
    "status": "passed",
    "gates": ["source_hygiene", "clean_build", "assumption_audit", "extraction_hygiene",
              "ocaml_compile_and_smoke", "negative_witnesses_and_report"],
    "gates_passed": 6,
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "logic_eval_ext_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "shim_identical_to_fval": True,
    "floating_point_shims_extracted": True,
    "shim_sha256": holes["shim_sha256"],
    "extraction_identical_to_committed": True,
    "extracted_sha256": extract_sha,
    "exported_operations_count": exported_ops,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "stdlib_reals_and_compcert_count": assump["stdlib_reals_and_compcert_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "upstream_compcert_parameters": assump["upstream_compcert_parameters"],
    "unexpected_axioms": assump["unexpected_axioms"],
    "assumption_file_max_class": assump["file_max_class"],
    "assumption_class_counts_by_file": assump["class_counts_by_file"],
    "closed_under_global_context_theorems": assump["classes"]["closed"],
    "stdlib_reals_only_theorems": assump["classes"]["reals"],
    "stdlib_reals_and_compcert_theorems": assump["classes"]["reals_compcert"],
    "theorem_count": total_theorems,
    "lemma_count": total_lemmas,
    "total_proved_statements": total_theorems + total_lemmas,
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "rocq_loc_total": sum(loc_by_file.values()),
    "rocq_loc_by_file": loc_by_file,
    "ocaml_loc": ocaml_loc,
    "negative_witness_classes": CLASSES,
    "negative_witness_count": len(witnesses),
    "negative_witness_ids_by_class": by_class,
    "negative_witnesses": witnesses,
    "diff_report": diff_summary,
    "notes": notes,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_flocq_4_2_2",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.Floats, compcert.common.Memory, "
                              "compcert.cfrontend.{Clight,ClightBigstep}) and coq-flocq 4.2.2 (IEEE754.Binary, "
                              "IEEE754.BinarySingleNaN)",
        "bridge_theorem_count": theorems_by_file["LogicExtCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["LogicExtCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("LogicExtCompCertBridge.")],
        "theorems_naming_exec_stmt_in_statement": exec_stmt_theorems,
        "theorems_naming_eval_expr_in_statement_count": len(eval_expr_theorems),
        "theorems_naming_floats": float_theorems,
        "theorems_naming_memory_lifetime": memory_theorems,
        "theorems_naming_loop_or_call": loop_call_theorems,
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "smoke_test_ok": True,
    "extracted_files": [
        "extracted/logic_eval_ext_core_rocq.ml",
        "extracted/logic_eval_ext_core_rocq.mli",
        "zarith_shim.ml",
        "float_shim.ml",
        "float_shim_stubs.c",
    ],
}

pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print(json.dumps(report, indent=2))
PY
echo "VERIFY PASSED: 6/6 gates."
