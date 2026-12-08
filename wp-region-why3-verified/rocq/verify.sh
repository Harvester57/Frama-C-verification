#!/usr/bin/env bash
# Offline verification of wp-region-why3-verified (Rocq 9.2, Track B): Frama-C
# 35.0~~dev (Bromine) WP Why3 standard theories (cint, cdiv, cbits, cmath,
# memaddr, memory, membytes_le/be, vlist, vset), Region analysis
# (-wp-model region, -region) and Alias analysis (-alias), proved against
# upstream CompCert 3.18 (Integers, Memdata, Memory) in the Flocq 4.2.2 /
# CompCert 3.18 stack.
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${WRW_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  WrwWhy3Int.v
  WrwWhy3Mem.v
  WrwWhy3Coll.v
  WrwPointsTo.v
  WrwRegion.v
  WrwAlias.v
  NegativeWitnesses.v
  WrwApi.v
  WrwCompCertBridge.v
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

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches, shims..."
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

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b")
# Section variables and hypotheses are discharged at End (they become
# ordinary binders of every lemma of the section) and are allowed only
# inside a Section; at the top level they would be axioms.
sec_pat = re.compile(r"\b(Variable|Variables|Hypothesis|Hypotheses|Context)\b")
sec_open = re.compile(r"^\s*Section\s+([A-Za-z0-9_']+)\s*\.")
sec_close = re.compile(r"^\s*End\s+([A-Za-z0-9_']+)\s*\.")
section_decls = 0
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
    lines = raw.decode("utf-8", errors="replace").splitlines()
    if len(lines) > 1500:
        hits.append(f"{fname}: exceeds 1,500 lines ({len(lines)})")
    text = strip_coq_comments("\n".join(lines))
    stack = []
    for lineno, line in enumerate(text.splitlines(), 1):
        mo = sec_open.match(line)
        if mo:
            stack.append(mo.group(1))
        mc = sec_close.match(line)
        if mc:
            if not stack or stack[-1] != mc.group(1):
                hits.append(f"{fname}:{lineno}: End {mc.group(1)} closes no open Section")
            else:
                stack.pop()
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
        for m in sec_pat.finditer(line):
            if stack:
                section_decls += 1
            else:
                hits.append(f"{fname}:{lineno}: top-level {m.group(1)}: {line.strip()}")
    if stack:
        hits.append(f"{fname}: unclosed Section {stack}")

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

SHIMS = ("zarith_shim.ml",)
shim_sha = {}
shim_ref_checked = fval_dir.is_dir()
for name in SHIMS:
    mine = pathlib.Path(name)
    if not mine.is_file():
        hits.append(f"{name} is missing")
        continue
    raw = mine.read_bytes()
    if bytes([13]) in raw:
        hits.append(f"{name}: CR line ending")
    if any(c > 127 for c in raw):
        hits.append(f"{name}: non-ASCII byte")
    if name.endswith(".ml"):
        txt = raw.decode("utf-8", errors="replace")
        if "Obj.magic" in txt:
            hits.append(f"{name}: contains Obj.magic")
        if "==" in txt:
            hits.append(f"{name}: contains physical equality (==)")
        if re.search(r"\bref\b|:=|\bmutable\b", txt):
            hits.append(f"{name}: contains mutable state")
    if shim_ref_checked:
        ref = fval_dir / name
        if not ref.is_file():
            hits.append(f"reference shim {ref} is missing")
        elif raw != ref.read_bytes():
            hits.append(f"{name} is not byte-identical to {ref}")
    shim_sha[name] = hashlib.sha256(raw).hexdigest()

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
        "section_scoped_declarations": section_decls,
        "files": len(files),
        "shim_sha256": shim_sha,
        "shim_identical_to_fval": shim_ref_checked,
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
ref_note = "shims byte-identical to fval-verified" if shim_ref_checked else "shims audited locally"
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      f"({section_decls} Section-scoped Variable/Hypothesis lines, none at top level; "
      f"<=1500 LoC each, ASCII, LF, no tabs, no solver cache, no build output); {ref_note}.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 build via dune..."
cp -f dune dune-project "${ROCQ_FILES[@]}" "$WORK_DIR/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  timeout 1800 dune build -j 4 --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  cat "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"
CACHE_FILES="$(find . \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source tree:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

CURRENT_GATE=3
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem and Corollary)..."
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
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", text, re.M)]
if re.search(r"^\s*(?:Theorem|Corollary)\s", extract_text, re.M):
    sys.exit("ERROR: Extract.v must not state theorems")
missing = sorted(set(theorems) - set(directives))
extra = sorted(set(directives) - set(theorems))
if missing or extra:
    print("ERROR: Print Assumptions directives do not match the Theorem/Corollary set:")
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
    "WrwWhy3Int": "closed",
    "WrwWhy3Mem": "closed",
    "WrwWhy3Coll": "reals",
    "WrwPointsTo": "closed",
    "WrwRegion": "closed",
    "WrwAlias": "closed",
    "NegativeWitnesses": "closed",
    "WrwApi": "closed",
    "WrwCompCertBridge": "reals_compcert",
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
                   if not t.startswith("WrwCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every WpRegionWhy3_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name wp_region_why3_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce wp_region_why3_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/wp_region_why3_core_rocq.ml"),
    (sys.argv[3], "extracted/wp_region_why3_core_rocq.mli"),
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
    if "Rdefinitions" in text:
        sys.exit(f"ERROR: Found Rdefinitions in {dst_s}")
    if "Classical" in text:
        sys.exit(f"ERROR: Found Classical in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()

extras = sorted(p.name for p in pathlib.Path("extracted").iterdir()
                if p.name not in ("wp_region_why3_core_rocq.ml", "wp_region_why3_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/wp_region_why3_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + extracted OCaml + WP_REGION_WHY3_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/wp_region_why3_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/wp_region_why3_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/wp_region_why3_core_rocq.mli" WrwApi.v <<'PY'
import pathlib, re, sys

WP_REGION_WHY3_CORE = """
api_to_uint api_to_sint api_cdiv api_cmod api_land api_lor api_lxor
api_lnot api_lsl api_lsr api_bit_test api_separated api_included
api_sep_memval_upstream api_sep_memval_range_upstream
api_memval_init api_memval_init_upstream
api_memval_valid_base api_memval_valid_base_upstream
api_valid_rw api_decode api_encode
api_decode_be api_memcpy_read api_memcpy_read_upstream api_vrepeat
api_vnth api_region_included api_region_included_upstream
api_region_separated api_region_separated_upstream api_exec_target
api_may_alias api_may_alias_upstream
api_region_may_alias api_region_may_alias_upstream
api_contract_may_alias api_contract_may_alias_upstream
api_check
api_alias_lval_vertex api_alias_lval_vertex_upstream
api_alias_inst_summary api_alias_inst_summary_upstream
api_alias_incl api_alias_incl_upstream
api_region_node api_region_node_upstream
api_obj_path api_obj_path_upstream
api_bind_targets api_bind_targets_upstream
api_alias_fsucc api_alias_fsucc_upstream
api_alias_lhost_mem api_alias_lhost_mem_upstream
""".split()

SMOKE = r"""
module BigZ = Z
open Wp_region_why3_core_rocq

let z = BigZ.of_int
let zl l = List.map BigZ.to_int l
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. cint / cdiv / cbits *)
  check "cdiv" (BigZ.equal (api_cdiv (z (-7)) (z 2)) (z (-3)));
  check "cmod" (BigZ.equal (api_cmod (z (-7)) (z 2)) (z (-1)));
  check "to_sint8" (BigZ.equal (api_to_sint (z 8) (z 255)) (z (-1)));
  check "to_uint8" (BigZ.equal (api_to_uint (z 8) (z (-1))) (z 255));
  check "lsl" (BigZ.equal (api_lsl (z 1) (z 7)) (z 128));
  check "lsr" (BigZ.equal (api_lsr (z (-8)) (z 1)) (z (-4)));
  check "lnot" (BigZ.equal (api_lnot (z 5)) (z (-6)));
  check "lxor" (BigZ.equal (api_lxor (z 12) (z 10)) (z 6));
  check "bit_test" (api_bit_test (z 5) (z 2) && not (api_bit_test (z 5) (z 1)));
  (* 2. memaddr / membytes *)
  check "separated" (api_separated (z 1) (z 0) (z 4) (z 2) (z 0) (z 4));
  check "not separated" (not (api_separated (z 1) (z 0) (z 4) (z 1) (z 2) (z 4)));
  check "included" (api_included (z 1) (z 4) (z 4) (z 1) (z 0) (z 8));
  check "valid_rw" (api_valid_rw [ (z 1, z 8) ] (z 1) (z 4) (z 4));
  check "codec" (BigZ.equal (api_decode (api_encode 2 (z 258))) (z 258));
  check "encode" (zl (api_encode 2 (z 258)) = [ 2; 1 ]);
  check "decode_be" (BigZ.equal (api_decode_be [ z 1; z 2 ]) (z 258));
  (* 3. #282 membytes memcpy *)
  let ms = [ ((z 1, z 2), z 7) ] in
  check "memcpy fixed" (BigZ.equal (api_memcpy_read [] ms (z 1) (z 2) (z 1) (z 2) (z 2) (z 1) (z 2)) (z 7));
  check "memcpy upstream" (BigZ.equal (api_memcpy_read_upstream [] ms (z 1) (z 2) (z 1) (z 2) (z 2) (z 1) (z 2)) (z 0));
  (* 4. #289 MemVal: all four bugs *)
  check "memval sep upstream" (not (api_sep_memval_upstream (z 1) (z 0) (z 4) (z 2) (z 0) (z 4)));
  check "memval range upstream" (not (api_sep_memval_range_upstream (z 1) (z 0) (z 4) (z 1) (z 4) (z 4)));
  check "memval range fixed" (api_separated (z 1) (z 0) (z 4) (z 1) (z 4) (z 4));
  check "memval init fixed" (not (api_memval_init [] (z 1) (z 0)) && api_memval_init [ (z 1, z 0) ] (z 1) (z 0));
  check "memval init upstream" (api_memval_init_upstream [] (z 1) (z 0));
  check "memval valid base fixed" (not (api_memval_valid_base BInvalid (z 0) (z 1)));
  check "memval valid base upstream" (api_memval_valid_base_upstream BInvalid (z 0) (z 1));
  (* 5. vlist *)
  check "vrepeat" (zl (api_vrepeat [ z 1; z 2 ] (z 2)) = [ 1; 2; 1; 2 ]);
  check "vnth" (BigZ.equal (api_vnth [ z 4; z 5 ] (z 1)) (z 5));
  (* 6. #283 region included *)
  let g = [ (0, ([], 0)); (1, ([ 0 ], 1)) ] in
  check "included fixed" (api_region_included g 1 0);
  check "included upstream" (not (api_region_included_upstream g 1 0));
  check "separated upstream" (api_region_separated_upstream g 1 0);
  check "separated fixed" (not (api_region_separated g 1 0));
  (* 7. #284 formals, #285 global init, #286 roundtrip, #287 bytecopy, #288 \from \nothing *)
  let inits_f = [ (0, EAddr 2); (1, EAddr 2) ] in
  let body_f = [ SStore (0, EInt (z 1)); SStore (1, EInt (z 2)) ] in
  check "formals fixed" (api_region_may_alias 3 inits_f body_f 0 1 = Some true);
  check "formals upstream" (api_region_may_alias_upstream 3 inits_f body_f 0 1 = Some false);
  let inits_g = [ (0, EAddr 1) ] in
  let body_g = [ SAssign (1, EInt (z 0)); SStore (0, EInt (z 1)); SAssign (2, EAddr 1) ] in
  check "global_init fixed" (api_region_may_alias 3 inits_g body_g 0 2 = Some true);
  check "global_init upstream" (api_region_may_alias_upstream 3 inits_g body_g 0 2 = Some false);
  let q_rt = [ SAssign (1, ERoundTrip (EAddr 0)); SAssign (2, ERoundTrip (ERead 1)); SAssign (3, EAddr 0) ] in
  check "roundtrip fixed" (api_region_may_alias 4 [] q_rt 2 3 = Some true);
  check "roundtrip upstream" (api_region_may_alias_upstream 4 [] q_rt 2 3 = Some false);
  let p_bc = [ SAssign (2, EAddr 0); SAssign (3, EAddr 1); SByteCopy (3, 2) ] in
  check "bytecopy fixed" (api_region_may_alias 4 [] p_bc 2 3 = Some true);
  check "bytecopy upstream" (api_region_may_alias_upstream 4 [] p_bc 2 3 = Some false);
  let body_c = [ SAssign (2, EAddr 1) ] in
  check "from_nothing fixed" (api_contract_may_alias 3 0 [ 1 ] body_c 0 2 = Some true);
  check "from_nothing upstream" (api_contract_may_alias_upstream 3 0 [ 1 ] body_c 0 2 = Some false);
  (* 8. #293 struct copy, #294 union, #295 global summary, #296 loop fixpoint, #297 first-member cast *)
  let p = [ SAssign (0, EAddr 2); SCopy ([ 1 ], [ 0 ]); SAssign (3, ERead 1) ] in
  check "exec" (api_exec_target p 3 = Some 2);
  check "check" (api_check 4 p);
  check "may_alias fixed" (api_may_alias 4 p 0 3 = Some true);
  check "may_alias upstream" (api_may_alias_upstream 4 p 0 3 = Some false);
  let u_ty = [ (0, TUnion [ (0, TPrim (z 8)); (1, TPrim (z 8)) ]) ] in
  let lv_up = { lbase = 0; lview = None; lfields = [ 0 ] } in
  let lv_uq = { lbase = 0; lview = None; lfields = [ 1 ] } in
  check "union fixed" (api_alias_lval_vertex u_ty lv_up = api_alias_lval_vertex u_ty lv_uq && api_alias_lval_vertex u_ty lv_up <> None);
  check "union upstream" (api_alias_lval_vertex_upstream u_ty lv_up <> api_alias_lval_vertex_upstream u_ty lv_uq);
  let ty_i = TStruct [ ((1, z 0), TPrim (z 8)) ] in
  let fm_ty = [ (0, TStruct [ ((0, z 0), ty_i) ]) ] in
  let lv_cast = { lbase = 0; lview = Some ty_i; lfields = [ 1 ] } in
  let lv_path = { lbase = 0; lview = None; lfields = [ 0; 1 ] } in
  check "first_member fixed" (api_alias_lval_vertex fm_ty lv_cast = api_alias_lval_vertex fm_ty lv_path && api_alias_lval_vertex fm_ty lv_cast <> None);
  check "first_member upstream" (api_alias_lval_vertex_upstream fm_ty lv_cast <> api_alias_lval_vertex_upstream fm_ty lv_path);
  check "summary fixed" (api_alias_inst_summary [ 0 ] [ (0, 5) ] [ (0, 2) ] 5 = 2);
  check "summary upstream" (api_alias_inst_summary_upstream [ 0 ] [ (0, 5) ] [ (0, 2) ] 5 <> 2);
  let sb = [ ((0, 2), 7); ((1, 2), 7) ] in
  check "loop_incl fixed" (not (api_alias_incl [ 0; 1 ] 2 sb []));
  check "loop_incl upstream" (api_alias_incl_upstream [ 0; 1 ] 2 sb []);
  (* 9. crash models #290, #291, #292 (all sub-crashes) *)
  check "region node int2ptr upstream" (api_region_node_upstream RIntToPtr = None);
  check "region node int2ptr fixed" (api_region_node RIntToPtr <> None);
  check "region node fam upstream" (api_region_node_upstream (RField (z 4, z 0)) = None);
  check "region node fam fixed" (api_region_node (RField (z 4, z 0)) <> None);
  check "region node incarr upstream" (api_region_node_upstream RIncompleteArray = None);
  check "region node incarr fixed" (api_region_node RIncompleteArray <> None);
  check "obj path upstream" (api_obj_path_upstream (OPtr OInt) [ RS; RI ] = None);
  check "obj path fixed" (api_obj_path (OPtr OInt) [ RS; RI ] = Some OInt);
  check "bind upstream" (api_bind_targets_upstream 1 [ 1; 2 ] = None);
  check "bind fixed" (api_bind_targets 1 [ 1; 2 ] = Some [ 1 ]);
  check "fsucc upstream" (api_alias_fsucc_upstream [ (ELPtr, 1); (ELField 0, 2) ] 0 = None);
  check "fsucc fixed" (api_alias_fsucc [ (ELPtr, 1); (ELField 0, 2) ] 0 = Some (Some 2));
  check "lhost_mem upstream" (api_alias_lhost_mem_upstream 0 (MConstAddr (z 8192)) = None);
  check "lhost_mem fixed" (api_alias_lhost_mem 0 (MConstAddr (z 8192)) = Some 0);
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml WP_REGION_WHY3_CORE interface + smoke checks passed."
"""

sig_names = WP_REGION_WHY3_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in WP_REGION_WHY3_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: WP_REGION_WHY3_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of WrwApi.v differ from WP_REGION_WHY3_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  WP_REGION_WHY3_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = WrwApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml wp_region_why3_core_rocq.mli wp_region_why3_core_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking negative-witness catalogue against diff_report.json and writing rocq_report.json..."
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

m_ops = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
m_ver = re.search(r"^API_VERIFIED_OPS=(\d+)$", sig_out, re.M)
m_up = re.search(r"^API_UPSTREAM_OPS=(\d+)$", sig_out, re.M)
if not m_ops or not m_ver or not m_up or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report exported operations and a passed smoke test")
exported_ops = int(m_ops.group(1))
verified_ops = int(m_ver.group(1))
upstream_ops = int(m_up.group(1))

loc_by_file = {}
theorems_by_file = {}
lemmas_by_file = {}
stripped = {}
for fname in rocq_files:
    raw = pathlib.Path(fname).read_text(encoding="utf-8")
    loc_by_file[fname] = len(raw.splitlines())
    text = strip_coq_comments(raw)
    stripped[fname] = text
    theorems_by_file[fname] = len(re.findall(r"^\s*(?:Theorem|Corollary)\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_files = [
    "zarith_shim.ml",
    "extracted/wp_region_why3_core_rocq.ml",
    "extracted/wp_region_why3_core_rocq.mli",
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
nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", nw_text, re.M)
allowed_nw = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_allowed_nw = [t for t in nw_thms if "NegativeWitnesses." + t not in allowed_nw]
if not_allowed_nw:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_allowed_nw}")

entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
raw_witness_lines = re.findall(r"^\s*WITNESS\b", nw_raw, re.M)
if len(entries) != len(raw_witness_lines):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")

diff_summary = {"present": False, "path": str(diff_path)}
confirmed_live = set()
notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    for d_item in diff.get("live_defects", []):
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_live") is True:
            confirmed_live.add(d_item["id"])
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "status": diff.get("status"),
        "confirmed_live_ids": sorted(confirmed_live),
    }
else:
    notes.append(f"differential report not found: {diff_path}")

witnesses = []
if entries:
    stems = [e[0] for e in entries]
    if len(set(stems)) != len(stems):
        sys.exit(f"ERROR: duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
    for stem, cls, _lines, _diff in entries:
        if cls not in CLASSES:
            sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls}")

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
        st = re.search(r"^\s*(?:Theorem|Corollary)\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
                       nw_text, re.M | re.S)
        return st.group(1).strip() if st else None

    unbacked = []
    for stem, cls, lines, diff_id in entries:
        d = details[stem]
        if cls == "cand":
            if not (d["refutations"] or d["fixed_theorems"] or d["companions"]):
                sys.exit(f"ERROR: {cls}_{stem} has no theorem")
        elif not d["refutations"] or not d["fixed_theorems"]:
            sys.exit(f"ERROR: {cls}_{stem} needs at least one refute_* and one fixed_*_satisfies_spec Theorem")
        for t in d["refutations"]:
            st = statement(t)
            if st is None or not st.startswith("~"):
                sys.exit(f"ERROR: {t} is not stated as the negation of a specification")
        for t in d["fixed_theorems"]:
            st = statement(t)
            if st is None or st.startswith("~"):
                sys.exit(f"ERROR: {t} is stated as a negation")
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
    if unbacked and diff_path.is_file():
        for u in unbacked:
            print(f"ERROR: classified as a live defect (class=bug), not confirmed by diff_report.json: {u}")
        sys.exit(1)
    for u in unbacked:
        notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")
else:
    if not nw_thms:
        sys.exit("ERROR: NegativeWitnesses.v has no Theorem declarations")
    refutes = [t for t in nw_thms if t.startswith("refute_")]
    fixeds = [t for t in nw_thms if t.startswith("fixed_")]
    if not refutes:
        sys.exit("ERROR: NegativeWitnesses.v has no refute_* theorems")
    for t in refutes:
        witnesses.append({
            "id": t,
            "stem": t[len("refute_"):],
            "classification": "bug",
            "refutations": [t],
            "fixed_theorems": [f for f in fixeds if f.startswith("fixed_" + t[len("refute_"):])],
            "companions": [],
        })

for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

bridge_counts = assump["class_counts_by_file"].get(
    "WrwCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./') and log_lines[i + 1].startswith("Warning:")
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
    "wp_region_why3_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "section_scoped_declarations": holes["section_scoped_declarations"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "zero_rdefinitions_extracted": True,
    "zero_classical_extracted": True,
    "shim_identical_to_fval": holes["shim_identical_to_fval"],
    "shim_sha256": holes["shim_sha256"],
    "extraction_identical_to_committed": True,
    "extracted_sha256": extract_sha,
    "exported_operations_count": exported_ops,
    "verified_operations_count": verified_ops,
    "upstream_operations_count": upstream_ops,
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
        "mode": "upstream_coq_compcert_3_18_wp_region_why3",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Coqlib}, compcert.common.{AST,Values,Memdata,Memory})",
        "bridge_theorem_count": theorems_by_file["WrwCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["WrwCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("WrwCompCertBridge.")],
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
        "extracted/wp_region_why3_core_rocq.ml",
        "extracted/wp_region_why3_core_rocq.mli",
        "zarith_shim.ml",
    ],
}

pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print("  Wrote rocq_report.json successfully.")
PY
echo "VERIFY PASSED: 6/6 gates."
