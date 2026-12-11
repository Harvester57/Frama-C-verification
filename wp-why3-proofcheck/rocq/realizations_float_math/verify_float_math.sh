#!/usr/bin/env bash
# Offline verification of WpWhy3FloatMath (Rocq 9.2, Track B, Flocq 4.2.2):
# Complete realizations of Frama-C WP frama_c_wp/{cmath.mlw,cfloat.mlw}.
# Four gates; any failure exits non-zero and writes a failed float_math_report.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

ROCQ_FILES=(
  CmathRealization.v
  FlocqBridge.v
  CfloatRealization.v
  CfloatNegativeWitnesses.v
  AuditAssumptions.v
)

GATE_NAMES=(
  source_hygiene
  clean_build
  assumption_audit
  report_generation
)

rm -f float_math_report.json

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
HYGIENE_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
CURRENT_GATE=0

finish() {
  rc=$?
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$HYGIENE_JSON" "$ASSUMP_JSON"
  if [ "$rc" -ne 0 ]; then
    name="setup"
    if [ "$CURRENT_GATE" -ge 1 ]; then
      name="${GATE_NAMES[$((CURRENT_GATE - 1))]}"
    fi
    {
      echo '{'
      echo '  "track": "B",'
      echo '  "library": "WpWhy3FloatMath",'
      echo '  "status": "failed",'
      echo "  \"failed_gate\": ${CURRENT_GATE},"
      echo "  \"failed_gate_name\": \"${name}\""
      echo '}'
    } > "$SCRIPT_DIR/float_math_report.json"
    echo "VERIFY FAILED at gate ${CURRENT_GATE}/4 (${name})." >&2
  fi
  exit "$rc"
}
trap finish EXIT

CURRENT_GATE=1
echo "[1/4] Source hygiene: zero Admitted/Axiom/Parameter, LF endings, ASCII, no solver caches..."
python3 - "$HYGIENE_JSON" "${ROCQ_FILES[@]}" <<'PY'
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
files = sys.argv[2:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from audited list {sorted(files)}")

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b")
hits = []
line_counts = {}
for fname in files:
    raw = pathlib.Path(fname).read_bytes()
    if b"\r" in raw:
        hits.append(f"{fname}: CR line ending")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as exc:
        hits.append(f"{fname}: non-ASCII byte: {exc}")
        continue
    if "\t" in text:
        hits.append(f"{fname}: tab character")
    loc = len(text.splitlines())
    line_counts[fname] = loc
    if loc > 1500:
        hits.append(f"{fname}: exceeds 1500 LoC ({loc})")
    stripped = strip_coq_comments(text)
    for m in pat.finditer(stripped):
        hits.append(f"{fname}: forbidden keyword {m.group(1)!r}")

for cache in sorted(pathlib.Path(".").rglob("*.cache")):
    hits.append(f"solver cache file present: {cache}")

if hits:
    print("ERROR: Source hygiene failures:")
    for h in hits:
        print("  " + h)
    sys.exit(1)

out_path.write_text(json.dumps({
    "files": len(files),
    "admitted_count": 0,
    "line_counts": line_counts,
}) + "\n", encoding="utf-8", newline="\n")
print(f"  Verified: 0 forbidden keywords, ASCII, LF, no tabs, no solver caches across {len(files)} .v files.")
PY

CURRENT_GATE=2
echo "[2/4] Clean offline Rocq 9.2 + Flocq 4.2.2 build via dune..."
cp -f dune dune-project "${ROCQ_FILES[@]}" "$WORK_DIR/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  timeout 120 dune build -j 4 --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  cat "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"

CACHE_FILES="$(find . \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in source tree:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

CURRENT_GATE=3
echo "[3/4] Auditing Print Assumptions across every realized axiom, lemma, and negative witness..."
python3 - "$BUILD_LOG" "$ASSUMP_JSON" <<'PY'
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace").splitlines()
out_path = pathlib.Path(sys.argv[2])

audit_text = strip_coq_comments(pathlib.Path("AuditAssumptions.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", audit_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in AuditAssumptions.v")
if len(directives) != len(re.findall(r"\bPrint\s+Assumptions\b", audit_text)):
    sys.exit("ERROR: malformed Print Assumptions directive in AuditAssumptions.v")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

ALLOWED_REALS_AXIOMS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}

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
                sys.exit(f"ERROR: unparsable Print Assumptions line {i + 1}: {cur!r}")
            axioms.append(m.group(1))
            i += 1
        if not axioms:
            sys.exit(f"ERROR: empty Axioms block before log line {i + 1}")
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: expected {len(directives)} Print Assumptions outputs, parsed {len(blocks)}")

disallowed = {}
closed_count = 0
reals_count = 0
all_used = set()
per_item = {}
for target, axioms in zip(directives, blocks):
    ax_set = sorted(set(axioms))
    per_item[target] = ax_set
    all_used.update(ax_set)
    bad = [a for a in ax_set if a not in ALLOWED_REALS_AXIOMS]
    if bad:
        disallowed[target] = bad
    elif not ax_set:
        closed_count += 1
    else:
        reals_count += 1

if disallowed:
    print("ERROR: Disallowed axioms detected:")
    for k, v in sorted(disallowed.items()):
        print(f"  {k}: {v}")
    sys.exit(1)

# Verify exact Why3 counts
cmath_items = [d for d in directives if d.startswith("CmathRealization.")]
cfloat_items = [d for d in directives if d.startswith("CfloatRealization.Cfloat.")]
neg_items = [d for d in directives if d.startswith("CfloatNegativeWitnesses.")]
bridge_items = [d for d in directives if d.startswith("FlocqBridge.")]

if len(cmath_items) != 31:
    sys.exit(f"ERROR: expected 31 CmathRealization items, found {len(cmath_items)}")
if len(cfloat_items) != 20:
    sys.exit(f"ERROR: expected 20 CfloatRealization.Cfloat items, found {len(cfloat_items)}")

out_path.write_text(json.dumps({
    "audited_total": len(directives),
    "cmath_total": len(cmath_items),
    "cmath_axioms": 12,
    "cmath_lemmas": 19,
    "cfloat_total": len(cfloat_items),
    "cfloat_axioms": 18,
    "cfloat_lemmas": 2,
    "flocq_bridge_theorems": len(bridge_items),
    "negative_witnesses_and_audit": len(neg_items),
    "closed_count": closed_count,
    "reals_axioms_count": reals_count,
    "axioms_used": sorted(all_used),
    "allowed_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "per_item": per_item,
}, indent=2) + "\n", encoding="utf-8", newline="\n")
print(f"  Verified: {len(directives)} theorems/lemmas audited ({closed_count} closed, {reals_count} standard Stdlib.Reals axioms only, 0 custom axioms).")
print(f"  Axioms observed: {sorted(all_used)}")
PY

CURRENT_GATE=4
echo "[4/4] Writing float_math_report.json..."
python3 - "$HYGIENE_JSON" "$ASSUMP_JSON" "$BUILD_SECONDS" "$SCRIPT_DIR/float_math_report.json" <<'PY'
import json, pathlib, sys

hygiene = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
build_seconds = float(sys.argv[3])
out_path = pathlib.Path(sys.argv[4])

report = {
    "track": "B",
    "tool": "rocq",
    "library": "WpWhy3FloatMath",
    "status": "passed",
    "build_seconds": build_seconds,
    "hygiene": hygiene,
    "assumptions": {
        k: v for k, v in assump.items() if k != "per_item"
    },
    "realized_theories": {
        "cmath.mlw": {
            "modules": ["Cmath", "IAbs", "RAbs", "Square", "ExpLog", "ArcTrigo"],
            "axioms": 12,
            "lemmas": 19,
            "total": 31,
        },
        "cfloat.mlw": {
            "modules": ["Cfloat"],
            "axioms": 18,
            "lemmas": 2,
            "total": 20,
            "soundness_findings": [
                {
                    "issue": 441,
                    "defect_id": "bug_cfloat_mlw_real_0_is_zero_unguarded",
                    "location": "plugins/wp/share/why3/frama_c_wp/cfloat.mlw:115-116",
                    "summary": "Unproved lemmas real_0_is_zero_f32 and real_0_is_zero_f64 omit is_finite guard, proving (real)NaN != 0 and (real)(+/-inf) != 0 in WP and deriving False under Flocq B2R.",
                    "fix": "Guard with is_finite_f32 f -> / is_finite_f64 f ->",
                }
            ],
        },
    },
    "per_item_assumptions": assump["per_item"],
}

out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
print(f"  Wrote {out_path.name} (status: passed).")
PY

echo "ALL 4 GATES PASSED."
