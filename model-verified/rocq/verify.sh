#!/usr/bin/env bash
# Offline verification of model-verified (Rocq 9.2, Track B): Frama-C 34.0~beta
# Memory_zone, Locations/Addresses.Bits, Lmap_bitwise, Lmap and Cvalue.Model,
# composed on IvalVerified, FvalVerified, OffsetmapVerified and CvalueVerified.
# Six gates; any failure exits non-zero.  The source tree is only written in
# extracted/ (gate 4) and rocq_report.json (gate 6).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

mkdir -p extracted

ROCQ_FILES=(
  ModelTypes.v
  MemoryZone.v
  LocationsSpec.v
  LocationsExt.v
  LmapBitwise.v
  LmapModel.v
  LmapParam.v
  LmapBitwiseExt.v
  ModelApi.v
  ModelCompCertBridge.v
  NegativeWitnesses.v
  Extract.v
  ExtractDiff.v
)

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
PARITY_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$PARITY_JSON" "$SIG_OUT"
}
trap cleanup EXIT

echo "[1/6] Checking for forbidden proof holes and declarations (comment-stripped)..."
python3 - "$HOLES_JSON" "${ROCQ_FILES[@]}" <<'PY'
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

out_path = pathlib.Path(sys.argv[1])
files = sys.argv[2:]

# Every .v file of the directory must be listed (nothing escapes the audit).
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
    if b"\r" in raw:
        hits.append(f"{fname}: CR line ending")
    if b"\t" in raw:
        hits.append(f"{fname}: TAB character")
    if any(c > 127 for c in raw):
        hits.append(f"{fname}: non-ASCII byte")
    text = strip_coq_comments(raw.decode("utf-8"))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
if hits:
    print("ERROR: Found forbidden proof hole, declaration or encoding problem:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
out_path.write_text(json.dumps({"admitted_count": admitted, "files": len(files)}) + chr(10),
                    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files (ASCII, LF, no tabs).")
PY

echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" "$WORK_DIR/model"

copy_theory_no_extract() {
  local src="$1"
  local dst="$2"
  cp -f "$src/dune" "$dst/dune"
  for f in "$src"/*.v; do
    local base
    base="$(basename "$f")"
    if [ "$base" != "Extract.v" ] && [ "$base" != "ExtractDiff.v" ]; then
      cp -f "$f" "$dst/$base"
    fi
  done
}

copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
copy_theory_no_extract "$OFFSETMAP_ROCQ_DIR" "$WORK_DIR/offsetmap"
copy_theory_no_extract "$CVALUE_ROCQ_DIR" "$WORK_DIR/cvalue"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/model/"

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
CACHE_FILES="$(find . "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" \
  \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source trees:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

echo "[3/6] Verifying Print Assumptions outputs (strict audit against every Theorem)..."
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

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

theorems = []
for fname in rocq_files:
    if fname in ("Extract.v", "ExtractDiff.v"):
        continue
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    mod = fname[:-2]
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", text, re.M)]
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

# Mem.load corollaries: Memdata.decode_val's float branches pull in the
# standard Stdlib.Reals axioms (and nothing else).
ALLOWED_REALS_THMS = {
    "ModelCompCertBridge.compcert_load_int32_m_find_sound",
    "ModelCompCertBridge.compcert_load_int64_m_find_sound",
    "ModelCompCertBridge.compcert_load_int8unsigned_m_find_sound",
    "ModelCompCertBridge.compcert_load_int8signed_m_find_sound",
    "ModelCompCertBridge.compcert_load_int16unsigned_m_find_sound",
    "ModelCompCertBridge.compcert_load_int16signed_m_find_sound",
    "ModelCompCertBridge.compcert_load_bool_m_find_sound",
}
unknown_allow = sorted(ALLOWED_REALS_THMS - set(directives))
if unknown_allow:
    sys.exit(f"ERROR: allowlisted theorems without directive: {unknown_allow}")

blocks = []
i = 0
n = len(log_lines)
ax_pat = re.compile(r"^([A-Za-z0-9_.']+)\s*:")
while i < n:
    line = log_lines[i]
    if line == "Closed under the global context":
        blocks.append(("closed", []))
        i += 1
    elif line == "Axioms:":
        axioms = []
        i += 1
        while i < n:
            cur = log_lines[i]
            if cur == "Closed under the global context" or cur == "Axioms:":
                break
            if cur.startswith("File ") or cur.startswith("Warning:"):
                break
            if cur and not cur[0].isspace():
                m = ax_pat.match(cur)
                if m:
                    axioms.append(m.group(1))
                else:
                    break
            i += 1
        blocks.append(("axioms", axioms))
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

closed_count = 0
reals_only_count = 0
non_closed = []
unexpected = []
for thm, (kind, axioms) in zip(directives, blocks):
    if kind == "closed":
        closed_count += 1
        continue
    if thm not in ALLOWED_REALS_THMS:
        non_closed.append((thm, axioms))
    bad = [a for a in axioms if a not in ALLOWED_REALS_AXIOMS]
    if bad:
        unexpected.append({"theorem": thm, "axioms": bad})
    else:
        reals_only_count += 1

if non_closed:
    print("ERROR: Theorems unexpectedly depend on axioms:")
    for thm, axs in non_closed:
        print(f"  {thm}: {axs}")
    sys.exit(1)
if unexpected:
    print("ERROR: Unexpected axioms detected outside the Stdlib.Reals allowlist:")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": closed_count,
    "stdlib_reals_only_count": reals_only_count,
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every model file): "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} Stdlib.Reals-only (CompCert Mem.load corollaries), 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files, checking zero Obj.magic / assert false / == / mutable refs and Extract.v/ExtractDiff.v parity..."
python3 - "$BUILD_DIR/default" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
for name in ("model_core_rocq.ml", "model_core_rocq.mli", "model_diff_rocq.ml", "model_diff_rocq.mli"):
    matches = list(root.rglob(name))
    if not matches:
        sys.exit(f"ERROR: extraction did not produce {name}")
    src_s, dst_s = str(matches[0]), f"extracted/{name}"
    text = pathlib.Path(src_s).read_text(encoding="utf-8").replace(chr(13) + chr(10), chr(10))
    pathlib.Path(dst_s).write_text(text, encoding="utf-8", newline=chr(10))
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs in extracted/model_{core,diff}_rocq.{ml,mli} (LF).")
PY
EXTRA_EXTRACTED="$(ls extracted | grep -Ev '^model_(core|diff)_rocq\.mli?$' || true)"
if [ -n "$EXTRA_EXTRACTED" ]; then
  echo "ERROR: unexpected files in extracted/: $EXTRA_EXTRACTED" >&2
  exit 1
fi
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

OCAML_KEYWORDS = set("""and as assert begin class constraint do done downto else end exception external false for
fun function functor if in include inherit initializer lazy let match method module mutable new nonrec object of
open or private rec sig struct then to true try type val virtual when while with""".split())
TOKEN = re.compile(r"[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+|[A-Za-z_][A-Za-z0-9_']*|\d[\d_]*|\(\*\*.*?\*\*\)|\"(?:[^\"\\]|\\.)*\"|\S", re.S)

def split_blocks(text):
    lines = []
    for line in text.split("\n"):
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

def globals_of(text):
    names = set(re.findall(r"^\s*(?:let(?: rec)?|and|type(?: '\w+| \([^)]*\))?)\s+([a-z_][\w']*)", text, re.M))
    names |= set(re.findall(r"[{;]\s*([a-z_][\w']*)\s*:", text))
    return names

def alpha_equivalent(core_block, diff_block, core_globals, diff_globals):
    a, b = TOKEN.findall(core_block), TOKEN.findall(diff_block)
    if len(a) != len(b):
        return False
    fwd, bwd = {}, {}
    for x, y in zip(a, b):
        if x == y and not re.match(r"[a-z_]", x):
            continue
        if not (re.fullmatch(r"[a-z_][\w']*", x) and re.fullmatch(r"[a-z_][\w']*", y)):
            return False
        if x in OCAML_KEYWORDS or y in OCAML_KEYWORDS:
            if x != y:
                return False
            continue
        if x != y and (x in core_globals or y in diff_globals):
            return False
        if fwd.setdefault(x, y) != y or bwd.setdefault(y, x) != x:
            return False
    return True

shared, renamed = {}, {}
for ext in ("ml", "mli"):
    core_text = pathlib.Path(f"extracted/model_core_rocq.{ext}").read_text(encoding="utf-8")
    diff_text = pathlib.Path(f"extracted/model_diff_rocq.{ext}").read_text(encoding="utf-8")
    core, diff = split_blocks(core_text), split_blocks(diff_text)
    diff_set = set(diff)
    core_globals, diff_globals = globals_of(core_text), globals_of(diff_text)
    missing, alpha = [], 0
    for block in core:
        if block in diff_set:
            continue
        if any(alpha_equivalent(block, d, core_globals, diff_globals) for d in diff):
            alpha += 1
        else:
            missing.append(block.splitlines()[0])
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of model_core_rocq.{ext} are not in model_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)
    renamed[ext] = alpha

def roots(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    body = re.search(r'Extraction\s+"[^"]+"(.*)$', text, re.S).group(1).strip()
    assert body.endswith("."), name
    return body[:-1].split()

pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_blocks_alpha_renamed": renamed,
    "core_operations": len(roots("Extract.v")),
    "diff_operations": len(roots("ExtractDiff.v")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of model_core_rocq found in model_diff_rocq "
      f"({renamed['ml'] + renamed['mli']} of them with local binders renamed).")
PARITY

echo "[5/6] Compiling Zarith shim + both extractions + MODEL_CORE / MODEL_DIFF signatures & witness smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f extracted/model_core_rocq.ml "$TMP_COMPILE/model_core_rocq.ml"
cp -f extracted/model_core_rocq.mli "$TMP_COMPILE/model_core_rocq.mli"
cp -f extracted/model_diff_rocq.ml "$TMP_COMPILE/model_diff_rocq.ml"
cp -f extracted/model_diff_rocq.mli "$TMP_COMPILE/model_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" extracted/model_diff_rocq.mli extracted/model_core_rocq.mli <<'PY'
import pathlib, re, sys

SIGNATURE = r"""module type MODEL_CORE = sig
  (* Memory_zone / Locations.Zone *)
    val api_bs_union : M.base_set0 -> M.base_set0 -> M.base_set0
    val api_bs_inter : M.base_set0 -> M.base_set0 -> M.base_set0
    val api_bs_included : M.base_set0 -> M.base_set0 -> bool
    val api_bs_intersects : M.base_set0 -> M.base_set0 -> bool
    val api_z_bottom : M.zone
    val api_z_top : M.zone
    val api_z_is_bottom : M.zone -> bool
    val api_z_is_top : M.zone -> bool
    val api_z_inject : M.base_id0 -> M.int_intervals -> M.zone
    val api_z_add : M.base_id0 -> M.int_intervals -> M.zone -> M.zone
    val api_z_find : M.base_id0 -> M.zone -> M.int_intervals
    val api_z_mem_base : M.base_id0 -> M.zone -> bool
    val api_z_get_bases : M.zone -> M.base_set0
    val api_z_of_bases : M.model_env -> M.base_id0 list -> M.zone
    val api_z_is_included : M.zone -> M.zone -> bool
    val api_z_join : M.zone -> M.zone -> M.zone
    val api_z_narrow : M.zone -> M.zone -> M.zone
    val api_z_diff : M.zone -> M.zone -> M.zone
    val api_z_intersects : M.zone -> M.zone -> bool
    val api_valid_itvs : M.model_env -> M.base_id0 -> M.int_intervals
    val api_z_valid_intersects : M.model_env -> M.zone -> M.zone -> bool
    val api_z_filter_base : (M.base_id0 -> bool) -> M.zone -> M.zone
    val api_z_link : M.zone -> M.zone -> M.zone
  (* Addresses.Bits / Locations *)
    val api_ab_bottom : M.addr_bits
    val api_ab_top : M.addr_bits
    val api_ab_inject : M.base_id0 -> M.ival_in -> M.addr_bits
    val api_ab_add : M.base_id0 -> M.ival_in -> M.addr_bits -> M.addr_bits
    val api_ab_filter_base : (M.base_id0 -> bool) -> M.addr_bits -> M.addr_bits
    val api_ab_cardinal_zero_or_one : M.model_env -> M.addr_bits -> bool
    val api_ab_map_ival : (M.ival_in -> M.ival_in) -> M.addr_bits -> M.addr_bits
    val api_ab_of_bytes : M.addr_bytes -> M.addr_bits
    val api_ab_to_bytes : M.addr_bits -> M.addr_bytes
    val api_ab_to_bytes_under : M.addr_bits -> M.addr_bytes
    val api_ab_intersects : M.addr_bits -> M.addr_bits -> bool
    val api_offset_for_validity : bool -> M.access_kind -> Zarith_shim.z -> M.base_validity -> M.ival_in
    val api_valid_offset : M.model_env -> bool -> M.access_kind -> Zarith_shim.z -> M.base_id0 -> M.ival_in
    val api_offset_is_in_validity : M.access_kind -> Zarith_shim.z -> M.base_validity -> M.ival_in -> bool
    val api_is_valid_offset : M.model_env -> M.access_kind -> Zarith_shim.z -> M.base_id0 -> M.ival_in -> bool
    val api_loc_bottom : M.location
    val api_loc_top : M.location
    val api_loc_make : M.addr_bits -> M.size_or_top -> M.location
    val api_loc_addr_bytes : M.location -> M.addr_bytes
    val api_loc_is_valid : M.model_env -> M.access_kind -> M.location -> bool
    val api_loc_valid_part : M.model_env -> M.access_kind -> bool -> M.location -> M.location
    val api_loc_cardinal_zero_or_one : M.model_env -> M.location -> bool
    val api_loc_valid_cardinal_zero_or_one : M.model_env -> bool -> M.location -> bool
    val api_loc_filter_base : (M.base_id0 -> bool) -> M.location -> M.location
    val api_loc_overlaps : bool -> M.location -> M.location -> bool
    val api_loc_enumerate_bits : M.location -> M.zone
    val api_loc_enumerate_bits_under : M.model_env -> M.location -> M.zone
    val api_loc_enumerate_valid_bits : M.model_env -> M.access_kind -> M.location -> M.zone
    val api_loc_enumerate_valid_bits_under : M.model_env -> M.access_kind -> M.location -> M.zone
  (* Lmap_bitwise *)
    val api_bo_create : Zarith_shim.z -> 'a1 -> 'a1 M.bit_offsetmap
    val api_bo_get : Zarith_shim.z -> 'a1 M.bit_offsetmap -> 'a1 option
    val api_bo_map : ('a1 -> 'a1) -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap
    val api_bo_add : 'a1 M.lat_ops -> bool -> Zarith_shim.z -> Zarith_shim.z -> 'a1 -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap
    val api_bo_find_itv : 'a1 M.lat_ops -> Zarith_shim.z -> Zarith_shim.z -> 'a1 M.bit_offsetmap -> 'a1 option
    val api_bo_join_all : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 option
    val api_bo_find_iset : 'a1 M.lat_ops -> M.int_intervals -> 'a1 M.bit_offsetmap -> 'a1 option
    val api_bo_add_iset : 'a1 M.lat_ops -> bool -> M.int_intervals -> 'a1 -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap
    val api_bo_join : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap
    val api_bo_is_included : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap -> bool
    val api_bo_is_default : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> bool
    val api_bo_canon : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap option
    val api_lmb_bottom : 'a1 M.lmap_bitwise
    val api_lmb_top : 'a1 M.lmap_bitwise
    val api_lmb_empty : 'a1 M.lmap_bitwise
    val api_lmb_is_bottom : 'a1 M.lmap_bitwise -> bool
    val api_lmb_is_empty : 'a1 M.lmap_bitwise -> bool
    val api_lmb_default_bo : 'a1 M.lat_ops -> M.model_env -> M.base_id0 -> 'a1 M.bit_offsetmap option
    val api_lmb_find_bo : 'a1 M.lat_ops -> M.model_env -> M.base_id0 -> (M.base_id0 * 'a1 M.bit_offsetmap) list -> 'a1 M.bit_offsetmap option
    val api_lmb_get : 'a1 M.lat_ops -> M.model_env -> (M.base_id0 * 'a1 M.bit_offsetmap) list -> M.base_id0 -> Zarith_shim.z -> 'a1 option
    val api_zone_memb : M.zone -> M.base_id0 -> Zarith_shim.z -> bool
    val api_lmb_add_binding : 'a1 M.lat_ops -> M.model_env -> bool -> 'a1 M.lmap_bitwise -> M.zone -> 'a1 -> 'a1 M.lmap_bitwise
    val api_lmb_find : 'a1 M.lat_ops -> M.model_env -> 'a1 M.lmap_bitwise -> M.zone -> 'a1 option
    val api_lmb_join : 'a1 M.lat_ops -> M.model_env -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise
    val api_lmb_is_included : 'a1 M.lat_ops -> M.model_env -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise -> bool
    val api_lmb_add_base : M.base_id0 -> 'a1 M.bit_offsetmap -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise
    val api_lmb_remove_base : M.base_id0 -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise
    val api_lmb_filter_base : (M.base_id0 -> bool) -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise
    val api_lmb_map : ('a1 -> 'a1) -> 'a1 M.lmap_bitwise -> 'a1 M.lmap_bitwise
    val api_loc_memb : M.location -> M.base_id0 -> Zarith_shim.z -> bool
    val api_loc_zone : M.location -> M.zone
    val api_loc_is_single : M.location -> bool
    val api_lmb_loc_exact : M.model_env -> M.location -> bool
    val api_lmb_add_binding_loc : 'a1 M.lat_ops -> M.model_env -> bool -> 'a1 M.lmap_bitwise -> M.location -> 'a1 -> 'a1 M.lmap_bitwise
    val api_bool_lat_ops : bool -> bool M.lat_ops
  (* Lmap / Cvalue.Model *)
    val api_model_plevel : Zarith_shim.z
    val api_vou_make_initialized : M.v_or_uninit -> M.v_or_uninit
    val api_m_bottom : M.model
    val api_m_top : M.model
    val api_m_empty : M.model
    val api_m_is_reachable : M.model -> bool
    val api_m_is_top : M.model -> bool
    val api_m_is_empty : M.model -> bool
    val api_m_find_base : M.base_id0 -> M.model -> M.base_lookup
    val api_m_find_base_or_default : M.model_env -> M.base_id0 -> M.model -> M.base_lookup
    val api_m_join : M.model_env -> M.model -> M.model -> M.model
    val api_m_widen : M.model_env -> M.model -> M.model -> M.model
    val api_m_is_included : M.model_env -> M.model -> M.model -> bool
    val api_m_narrow : M.model_env -> bool -> M.model -> M.model -> M.model
    val api_m_merge : M.model -> M.model -> M.model
    val api_m_add_base : M.base_id0 -> M.offsetmap -> M.model -> M.model
    val api_m_add_base_value : M.base_id0 -> Zarith_shim.z -> M.v_or_uninit -> Zarith_shim.z -> M.model -> M.model
    val api_m_remove_base : M.base_id0 -> M.model -> M.model
    val api_m_filter_base : (M.base_id0 -> bool) -> M.model -> M.model
    val api_m_remove_variables : M.base_id0 list -> M.model -> M.model
    val api_m_replace_base : M.model_env -> M.base_id0 -> M.base_id0 -> M.model -> M.model
    val api_m_find_indeterminate : M.model_env -> bool -> bool -> M.model -> M.location -> M.v_or_uninit
    val api_m_find : M.model_env -> bool -> bool -> M.model -> M.location -> M.v_or_uninit
    val api_m_add_indeterminate_binding : M.model_env -> bool -> bool -> M.model -> M.location -> M.v_or_uninit -> M.model
    val api_m_add_binding : M.model_env -> bool -> bool -> M.model -> M.location -> M.v_or_uninit -> M.model
    val api_m_reduce_indeterminate_binding : M.model_env -> bool -> M.model -> M.location -> M.v_or_uninit -> M.model
    val api_m_reduce_previous_binding : M.model_env -> bool -> M.model -> M.location -> M.v_or_uninit -> M.model
    val api_m_copy_offsetmap : M.model_env -> bool -> M.model -> M.addr_bits -> Zarith_shim.z -> M.offsetmap M.or_bottom
    val api_m_paste_offsetmap : M.model_env -> bool -> bool -> M.model -> M.offsetmap -> M.addr_bits -> Zarith_shim.z -> M.model
  (* Wave 2 LocationsExt *)
    val api_addr_to_ext : M.addr_bits -> M.addr_bits_ext
    val api_loc_to_ext : M.location -> M.location_ext
    val api_loc_is_valid_ext : M.model_env -> M.access_kind -> M.location_ext -> bool
    val api_loc_valid_part_ext : M.model_env -> M.access_kind -> bool -> M.location_ext -> M.location_ext
    val api_loc_cardinal_zero_or_one_ext : M.model_env -> M.location_ext -> bool
    val api_loc_valid_cardinal_zero_or_one_ext : M.model_env -> bool -> M.location_ext -> bool
    val api_loc_filter_base_ext : (M.base_id0 -> bool) -> M.location_ext -> M.location_ext
    val api_loc_overlaps_ext : bool -> M.location_ext -> M.location_ext -> bool
    val api_loc_enumerate_bits_ext : Zarith_shim.z -> M.location_ext -> M.zone
    val api_loc_enumerate_bits_under_ext : Zarith_shim.z -> M.model_env -> M.location_ext -> M.zone
    val api_loc_enumerate_valid_bits_ext : Zarith_shim.z -> M.model_env -> M.access_kind -> M.location_ext -> M.zone
    val api_loc_enumerate_valid_bits_under_ext : Zarith_shim.z -> M.model_env -> M.access_kind -> M.location_ext -> M.zone
  (* Wave 2 Parametric Lmap.Make_LOffset *)
    val api_lm_is_top : 'a1 M.lmap_state -> bool
    val api_lm_is_bottom : 'a1 M.lmap_state -> bool
    val api_lm_is_reachable : 'a1 M.lmap_state -> bool
    val api_lm_is_empty_map : ('a1 -> bool) -> 'a1 M.lmap_state -> bool
    val api_lm_join_top_bot : ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_is_included_top_bot : ('a1 -> 'a1 -> bool) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> bool
    val api_lm_narrow_top_bot : ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> 'a1 option) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_widen_top_bot : ('a1 -> 'a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_merge_top_bot : ('a1 -> 'a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_find_base_or_default : ('a1 -> 'a2 option) -> 'a2 M.or_bottom -> 'a1 M.lmap_state -> 'a2 M.lm_lookup
    val api_lm_decide_join_base : 'a1 M.default_contents -> ('a2 -> 'a2 -> 'a2) -> ('a2 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a2 -> 'a2 option -> 'a2 option -> 'a2 option
    val api_lm_decide_is_included_base : 'a1 M.default_contents -> ('a2 -> 'a2 -> bool) -> 'a2 -> 'a2 option -> 'a2 option -> bool
    val api_lm_decide_narrow_base : 'a1 M.default_contents -> ('a2 -> 'a2 -> 'a2 option) -> ('a2 -> 'a2 -> bool) -> 'a2 -> 'a2 option -> 'a2 option -> 'a2 M.lm_narrow_decision
    val api_lm_decide_widen_base : 'a1 M.default_contents -> ('a2 -> 'a2 -> 'a2) -> ('a2 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a2 -> 'a2 option -> 'a2 option -> 'a2 option
    val api_lm_add_base_step : 'a1 M.default_contents -> ('a2 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a2 -> 'a2 -> 'a2 M.lm_update_action
    val api_lm_remove_base_step : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_filter_base_step : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lm_find_step : ('a1 -> 'a1 -> 'a1) -> ('a2 -> 'a1 M.or_bottom) -> 'a2 M.or_bottom -> 'a1 M.or_bottom -> 'a1 M.or_bottom
    val api_lm_copy_offsetmap_step : ('a1 -> 'a1 -> 'a1) -> ('a1 -> 'a1 M.or_bottom) -> 'a1 M.or_bottom -> 'a1 M.or_bottom -> 'a1 M.or_bottom
    val api_lm_add_binding_step : bool -> bool -> ('a1 -> 'a1 -> bool) -> (bool -> 'a1 -> 'a1 M.or_bottom) -> 'a1 M.or_bottom -> bool -> bool * 'a1 M.lm_update_action
    val api_lm_paste_offsetmap_step : bool -> bool -> Zarith_shim.z -> ('a1 -> 'a1 -> bool) -> (bool -> 'a1 -> 'a1 M.or_bottom) -> 'a1 M.or_bottom -> bool -> bool * 'a1 M.lm_update_action
    val api_lm_finalize_binding : bool -> 'a1 -> 'a1 M.lmap_state
  (* Wave 2 Lmap_bitwise & Offsetmap.Make_bitwise *)
    val api_bo_add_binding_ival : 'a1 M.lat_ops -> Zarith_shim.z -> bool -> M.base_validity -> M.ival_in_ext -> M.size_or_top -> 'a1 -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap M.or_bottom
    val api_bo_is_single_interval : 'a1 M.bit_offsetmap -> bool
    val api_bo_single_interval_value : 'a1 M.bit_offsetmap -> 'a1 option
    val api_bo_is_same_value : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 -> bool
    val api_lmb_join_base_step : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap option -> 'a1 M.bit_offsetmap option -> 'a1 M.bit_offsetmap option
    val api_lmb_is_included_base_step : 'a1 M.lat_ops -> 'a1 M.bit_offsetmap -> 'a1 M.bit_offsetmap option -> 'a1 M.bit_offsetmap option -> bool
    val api_lmb_add_binding_base_step : 'a1 M.lat_ops -> bool -> M.int_intervals -> 'a1 -> 'a1 M.bit_offsetmap option -> 'a1 M.bit_offsetmap option
    val api_lmb_find_base_step : 'a1 M.lat_ops -> M.int_intervals -> 'a1 M.bit_offsetmap option -> 'a1 option -> 'a1 option
    val api_lmb_top_bot_is_bottom : 'a1 M.lmap_state -> bool
    val api_lmb_top_bot_is_empty : ('a1 -> bool) -> 'a1 M.lmap_state -> bool
    val api_lmb_top_bot_join : ('a1 -> 'a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lmb_top_bot_is_included : ('a1 -> 'a1 -> bool) -> 'a1 M.lmap_state -> 'a1 M.lmap_state -> bool
    val api_lmb_top_bot_add_base : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lmb_top_bot_remove_base : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lmb_top_bot_filter_base : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
    val api_lmb_top_bot_map : ('a1 -> 'a1) -> 'a1 M.lmap_state -> 'a1 M.lmap_state
  (* Operation count (single source of truth) *)
    val api_exported_ops : Zarith_shim.z
end
"""

SMOKE = r"""
module Check : MODEL_CORE = M

let zi = Z.of_int
let null_info = { M.bi_kind = M.BKNull; bi_validity = M.VInvalid; bi_read_only = false }
let invalid_info = { M.bi_kind = M.BKGlobal; bi_validity = M.VInvalid; bi_read_only = false }
let global_info hi = { M.bi_kind = M.BKGlobal; bi_validity = M.VKnown (zi 0, zi hi); bi_read_only = false }

(* NegativeWitnesses.zenv: base 0 is NULL, every other base a 32-bit global. *)
let zenv b = if Z.equal b Z.zero then null_info else global_info 31

(* NegativeWitnesses.wenv: bases 1 and 2 are 8-bit globals, others invalid. *)
let wenv b =
  if Z.equal b Z.zero then null_info
  else if Z.equal b (zi 1) || Z.equal b (zi 2) then global_info 7
  else invalid_info

(* NegativeWitnesses.eenv: base 3 has validity Empty, others as wenv. *)
let eenv b =
  if Z.equal b (zi 3) then { M.bi_kind = M.BKGlobal; bi_validity = M.VEmpty; bi_read_only = false }
  else wenv b

let single z = M.IRange (Some (zi z), Some (zi z), zi 0, zi 1)
let vou lo hi =
  { M.vou_flags = { M.v_init = true; v_esc = false };
    vou_val = M.VInt (Some (zi lo), Some (zi hi), zi 0, zi 1) }
let slice8 lo hi =
  { M.sl_lo = zi 0; sl_hi = zi 7; sl_rem = zi 0; sl_modu = zi 8; sl_val = vou lo hi }
let loc8 keys = { M.loc_addr = M.ABMap keys; loc_size = M.SValue (zi 8) }

let () =
  (* 1. bug_zone_of_bases_extra_bit: the zone of a 32-bit base is [0..31]. *)
  let z = Check.api_z_of_bases zenv [zi 1] in
  assert (z = M.ZMap [(zi 1, M.IItvList [(zi 0, zi 31)])]);
  assert (Check.api_zone_memb z (zi 1) (zi 31));
  assert (not (Check.api_zone_memb z (zi 1) (zi 32)));

  (* 2. bug_lmap_add_binding_exact_multibase: an exact write through two
     bases is weak on both, so base 2 keeps its old value {1}. *)
  let st = M.MMap [(zi 1, [slice8 1 1]); (zi 2, [slice8 1 1])] in
  let r2 = Check.api_m_add_binding wenv true true st (loc8 [(zi 1, single 0); (zi 2, single 0)]) (vou 5 5) in
  assert (r2 = M.MMap [(zi 1, [slice8 1 5]); (zi 2, [slice8 1 5])]);
  (* ... while a single-base exact write is still a strong update. *)
  let r1 = Check.api_m_add_binding wenv true true st (loc8 [(zi 1, single 0)]) (vou 5 5) in
  assert (r1 = M.MMap [(zi 1, [slice8 5 5]); (zi 2, [slice8 1 1])]);

  (* 3. bug_locations_overlaps_partial_prefix: {b:{0}} size 8 vs size 16. *)
  let l8 = loc8 [(zi 1, single 0)] in
  let l16 = { l8 with M.loc_size = M.SValue (zi 16) } in
  assert (Check.api_loc_overlaps true l8 l16);
  assert (Check.api_loc_overlaps true l16 l8);
  assert (not (Check.api_loc_overlaps true l8 l8));
  assert (Check.api_loc_overlaps false l8 l8);

  (* 4. bug_lmap_bitwise_{find,add_binding}_bottom_top_zone. *)
  let bops = Check.api_bool_lat_ops true in
  let top_zone = M.ZTop (M.BSTop, zi 0) in
  assert (Check.api_lmb_find bops wenv Check.api_lmb_bottom top_zone = None);
  assert (Check.api_lmb_add_binding bops wenv true Check.api_lmb_bottom top_zone true = M.LMBBottom);
  assert (Check.api_lmb_add_binding bops wenv false Check.api_lmb_bottom top_zone true = M.LMBBottom);

  (* 5. bug_lmap_paste_offsetmap_invalid_not_bottom: paste at offset 16 of
     an 8-bit base is unreachable, like add_binding on the same target. *)
  let dst = M.ABMap [(zi 1, single 16)] in
  assert (Check.api_m_paste_offsetmap wenv true true Check.api_m_empty [slice8 3 3] dst (zi 8) = M.MBottom);
  assert (Check.api_m_add_binding wenv true true Check.api_m_empty
            { M.loc_addr = dst; loc_size = M.SValue (zi 8) } (vou 3 3) = M.MBottom);

  (* 6. bug_lmap_merge_into_top: merge ~into:Top (empty map) stays Top. *)
  assert (Check.api_m_merge M.MTop Check.api_m_empty = M.MTop);

  (* 7. bug_lmap_paste_size0_garbled_dst: a 0-bit paste through
     Top(Set {1; 2}) leaves the state unchanged. *)
  assert (Check.api_m_paste_offsetmap wenv true true st [] (M.ABTop (M.BSFin [zi 1; zi 2], zi 0)) (zi 0) = st);

  (* 8. bug_lmap_bitwise_is_included_fast_path: with default true, the
     empty map is not included in {1 -> all bits false}. *)
  let bops_top = Check.api_bool_lat_ops false in
  assert (not (Check.api_lmb_is_included bops_top wenv Check.api_lmb_empty
                 (M.LMBMap [(zi 1, Check.api_bo_create (zi 8) false)])));

  (* 9. bug_lmap_bitwise_add_binding_loc_exact_imprecise: an exact write of
     false through {1:{0}; 2:{0}} keeps bit 0 of both bases possibly true. *)
  let lb = M.LMBMap [(zi 1, Check.api_bo_create (zi 8) true); (zi 2, Check.api_bo_create (zi 8) true)] in
  (match Check.api_lmb_add_binding_loc bops wenv true lb (loc8 [(zi 1, single 0); (zi 2, single 0)]) false with
   | M.LMBMap mm ->
       assert (Check.api_lmb_get bops wenv mm (zi 1) (zi 0) = Some true);
       assert (Check.api_lmb_get bops wenv mm (zi 2) (zi 0) = Some true)
   | _ -> assert (1 = 0));

  (* 10. bug_base_offset_for_validity_bitfield_false: no crash, empty set. *)
  assert (Check.api_offset_for_validity false M.AKRead (zi 1) (M.VKnown (zi 1, zi 6)) = M.IBot);

  (* 11. bug_lmap_write_empty_base: an 8-bit write into an Empty base is
     unreachable. *)
  assert (Check.api_m_add_binding eenv true true Check.api_m_empty (loc8 [(zi 3, single 0)]) (vou 3 3)
          = M.MBottom);

  (* 12. Wave 2 smoke checks: LocationsExt IExtSet non-periodic precision,
     LmapParam lmap.ml:491 OOB paste fix, LmapBitwiseExt Trap #15 canonicality
     and Make_bitwise ops. *)
  let loc_np = { M.loc_ext_addr = M.ABExtMap [(zi 1, M.IExtSet [zi 0; zi 32; zi 96])];
                 loc_ext_size = M.SValue (zi 8) } in
  let z_np = Check.api_loc_enumerate_bits_ext (zi 200) loc_np in
  assert (z_np = M.ZMap [(zi 1, M.IItvList [(zi 0, zi 7); (zi 32, zi 39); (zi 96, zi 103)])]);
  assert (not (Check.api_zone_memb z_np (zi 1) (zi 64)));
  let (had_nb, act) =
    Check.api_lm_paste_offsetmap_step true true (zi 8) (fun _ _ -> false)
      (fun _ _ -> M.Bottom) (M.Value [slice8 1 1]) false
  in
  assert (not had_nb && act = M.LMKeep);
  assert (Check.api_lm_finalize_binding had_nb [] = M.LMBottom);
  assert (Check.api_lmb_join_base_step bops_top (Check.api_bo_create (zi 8) true)
            (Some (Check.api_bo_create (zi 8) false)) None = None);
  let bo8 = Check.api_bo_create (zi 8) false in
  assert (Check.api_bo_is_single_interval bo8);
  assert (Check.api_bo_single_interval_value bo8 = Some false);
  assert (Check.api_bo_is_same_value bops bo8 false);
  (match Check.api_bo_add_binding_ival bops (zi 200) true (M.VKnown (zi 0, zi 7))
           (M.IExtSet [zi 0]) (M.SValue (zi 8)) true bo8 with
   | M.Value bo8' -> assert (Check.api_bo_is_same_value bops bo8' true)
   | M.Bottom -> assert (1 = 0));

  (* Operation count: every api_* value of the signature but api_exported_ops. *)
  let n = Z.to_int Check.api_exported_ops in
  assert (n = __API_VALS__ - 1);
  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml MODEL_CORE signature + witness smoke checks passed."
"""

sig_names = re.findall(r"^\s*val\s+(api_\w+)\s*:", SIGNATURE, re.M)
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
core_mli = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
core_mli_names = re.findall(r"^val\s+(api_\w+)\s*:", core_mli, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in MODEL_DIFF")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: MODEL_DIFF drifted from model_diff_rocq.mli: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if not set(core_mli_names).issubset(set(sig_names)):
    sys.exit(f"ERROR: model_core_rocq.mli has api_* values missing from MODEL_DIFF: {sorted(set(core_mli_names) - set(sig_names))}")
if "val default_offsetmap :" not in core_mli:
    sys.exit("ERROR: model_core_rocq.mli is missing default_offsetmap")
core_check = (
    "module CoreCheck = struct\n"
    "  let _ = Model_core_rocq.api_offset_for_validity\n"
    "  let _ = Model_core_rocq.default_offsetmap\n"
    "  let _ = Model_core_rocq.api_lm_finalize_binding\n"
    "  let _ = Model_core_rocq.api_loc_overlaps_ext\n"
    "  let _ = Model_core_rocq.api_bo_add_binding_ival\n"
    "end\n"
)
code = "module M = Model_diff_rocq\n\n" + core_check + "\n" + SIGNATURE + SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  MODEL_CORE declares {len(core_mli_names)} api_* values + default_offsetmap; MODEL_DIFF declares {len(sig_names)} api_* values (= extracted interfaces).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml model_core_rocq.mli model_core_rocq.ml model_diff_rocq.mli model_diff_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT" "$PARITY_JSON" "${ROCQ_FILES[@]}" <<'PY'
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
sig_out = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
parity = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
rocq_files = sys.argv[6:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m:
    sys.exit("ERROR: sig_check did not report api_exported_ops")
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
    "extracted/model_core_rocq.ml",
    "extracted/model_core_rocq.mli",
    "extracted/model_diff_rocq.ml",
    "extracted/model_diff_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

# Defect ids: the WITNESS lines of NegativeWitnesses.v (inside its header
# comment).  Each refute_buggy_<stem>[_variant] / fixed_<stem>[_variant]_satisfies_spec
# Theorem belongs to the id bug_<stem> with the longest matching stem.
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(bug_[A-Za-z0-9_]+)\s+diff=(\S+)\s*$", nw_raw, re.M)
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids):
    sys.exit(f"ERROR: missing or duplicate WITNESS ids in NegativeWitnesses.v: {ids}")
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)

def owner(name, prefix, suffix):
    best = None
    for bid in ids:
        stem = prefix + bid[len("bug_"):]
        if name == stem + suffix or (name.startswith(stem + "_") and name.endswith(suffix)):
            if best is None or len(bid) > len(best):
                best = bid
    return best

details = {bid: {"diff_report_id": diff, "refutations": [], "fixed_theorems": []}
           for bid, diff in witness_ids}
for t in nw_thms:
    if t.startswith("refute_buggy_"):
        bid = owner(t, "refute_buggy_", "")
        if bid is None:
            sys.exit(f"ERROR: refutation {t} matches no WITNESS id")
        details[bid]["refutations"].append(t)
    elif t.startswith("fixed_") and t.endswith("_satisfies_spec"):
        bid = owner(t, "fixed_", "_satisfies_spec")
        if bid is None:
            sys.exit(f"ERROR: fixed theorem {t} matches no WITNESS id")
        details[bid]["fixed_theorems"].append(t)
for bid, d in details.items():
    if not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {bid} needs at least one refute_buggy_* and one fixed_*_satisfies_spec Theorem")

bridge = stripped["ModelCompCertBridge.v"]
statements = re.findall(r"^\s*Theorem\s+[A-Za-z0-9_']+\s*:(.*?)^\s*Proof\.", bridge, re.M | re.S)
# Mem.* operations named in theorem statements (record projections such as
# Mem.mem_contents are not operations).
ops = sorted({op for st in statements for op in re.findall(r"\bMem\.([a-z_]+)\b", st)
              if not op.startswith("mem_")})
endian_generic = any(re.search(r"\bforall\s+\(?\s*le\b", st) for st in statements)
endiannesses = ["big_endian", "little_endian"] if endian_generic else ["compcert_archi"]

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_axioms_core": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "exported_operations_count": exported_ops,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "unexpected_axioms": assump["unexpected_axioms"],
    "theorem_count": total_theorems,
    "lemma_count": total_lemmas,
    "total_proved_statements": total_theorems + total_lemmas,
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "rocq_loc_total": sum(loc_by_file.values()),
    "rocq_loc_by_file": loc_by_file,
    "ocaml_loc": ocaml_loc,
    "negative_witnesses": {bid: "refuted" for bid in ids},
    "negative_witness_details": details,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_memory_multiblock",
        "upstream_reference": "coq-compcert 3.18 (compcert.common.Memory Mem.mem, compcert.common.Memdata, compcert.common.Values, compcert.lib.Integers)",
        "operations_covered": ["Mem." + o for o in ops],
        "endiannesses_covered": endiannesses,
        "bridge_theorem_count": theorems_by_file["ModelCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["ModelCompCertBridge.v"],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "core_blocks_alpha_renamed": parity["core_blocks_alpha_renamed"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/model_core_rocq.ml",
        "extracted/model_core_rocq.mli",
        "extracted/model_diff_rocq.ml",
        "extracted/model_diff_rocq.mli",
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
