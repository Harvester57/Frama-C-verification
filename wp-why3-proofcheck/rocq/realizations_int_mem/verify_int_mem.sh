#!/usr/bin/env bash
# Offline Track B verification for WpWhy3IntMem (10 discrete frama_c_wp/*.mlw realizations).
# Three strict gates:
#   1. source_hygiene   - zero Admitted, zero Axiom/Parameter/Conjecture, LF, UTF-8, no caches
#   2. clean_build      - clean dune build of all 12 .v files under timeout 120
#   3. assumption_audit - Print Assumptions on EVERY Theorem/Lemma across all 12 .v files,
#                         requiring 100% "Closed under the global context"
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

ROCQ_FILES=(
  IntMemPrelude.v
  CdivRealization.v
  CintRealization.v
  CbitsRealization.v
  MemAddrRealization.v
  MemoryRealization.v
  SequenceRealization.v
  VlistRealization.v
  VsetRealization.v
  MemBytesParam.v
  MemBytesLERealization.v
  MemBytesBERealization.v
)

REALIZATION_FILES=(
  CdivRealization.v
  CintRealization.v
  CbitsRealization.v
  MemAddrRealization.v
  MemoryRealization.v
  SequenceRealization.v
  VlistRealization.v
  VsetRealization.v
  MemBytesLERealization.v
  MemBytesBERealization.v
)

rm -f int_mem_report.json
WORK_TMP="$(mktemp -d)"
CURRENT_GATE=0
GATE_NAMES=(source_hygiene clean_build assumption_audit)

finish() {
  rc=$?
  rm -rf "$WORK_TMP"
  if [ "$rc" -ne 0 ]; then
    gname="setup"
    if [ "$CURRENT_GATE" -ge 1 ]; then
      gname="${GATE_NAMES[$((CURRENT_GATE - 1))]}"
    fi
    cat > "$SCRIPT_DIR/int_mem_report.json" <<EOF
{
  "track": "B",
  "tool": "rocq",
  "library": "WpWhy3IntMem",
  "status": "failed",
  "failed_gate": ${CURRENT_GATE},
  "failed_gate_name": "${gname}"
}
EOF
    echo "VERIFY FAILED at gate ${CURRENT_GATE}/3 (${gname})." >&2
  fi
  exit "$rc"
}
trap finish EXIT

CURRENT_GATE=1
echo "[1/3] Source hygiene: zero Admitted, zero Axiom/Parameter, LF endings, no solver caches..."
python3 - "$WORK_TMP/hygiene.json" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

out_path = pathlib.Path(sys.argv[1])
files = [pathlib.Path(p) for p in sys.argv[2:]]

def strip_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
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

forbidden = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Variable|Variables|Hypothesis|Hypotheses)\b"
)

errors = []
crlf_files = []
for f in files:
    raw = f.read_bytes()
    if b"\r\n" in raw:
        crlf_files.append(f.name)
    text = raw.decode("utf-8")
    stripped = strip_comments(text)
    for m in forbidden.finditer(stripped):
        line_no = stripped[: m.start()].count("\n") + 1
        errors.append(f"{f.name}:{line_no}: forbidden keyword '{m.group(1)}'")

cache_files = [
    p.name
    for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
]
if crlf_files:
    errors.append(f"CRLF line endings found in: {crlf_files}")
if cache_files:
    errors.append(f"Solver cache files found: {cache_files}")

out_path.write_text(
    json.dumps(
        {
            "admitted_count": 0 if not errors else -1,
            "axiom_count": 0 if not errors else -1,
            "crlf_files": crlf_files,
            "cache_files": cache_files,
            "errors": errors,
        },
        indent=2,
    ),
    encoding="utf-8",
)
if errors:
    for e in errors:
        print("HYGIENE ERROR:", e, file=sys.stderr)
    sys.exit(1)
print(f"  OK: {len(files)} .v files clean (0 Admitted, 0 axioms, LF, 0 solver caches).")
PY

CURRENT_GATE=2
echo "[2/3] Clean dune build of WpWhy3IntMem (timeout 120s)..."
rm -rf _build
BUILD_START="$(python3 -c 'import time; print(time.monotonic())')"
timeout 120 opam exec -- dune build > "$WORK_TMP/build.log" 2>&1 || {
  tail -n 40 "$WORK_TMP/build.log" >&2
  exit 1
}
BUILD_END="$(python3 -c 'import time; print(time.monotonic())')"
COMPILE_SECS="$(python3 -c "print(round($BUILD_END - $BUILD_START, 3))")"
echo "  OK: all ${#ROCQ_FILES[@]} modules built cleanly in ${COMPILE_SECS}s."

CURRENT_GATE=3
echo "[3/3] Exhaustive Print Assumptions audit across all 12 .v files..."
python3 - "$WORK_TMP" "$COMPILE_SECS" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, subprocess, sys

work_tmp = pathlib.Path(sys.argv[1])
compile_secs = float(sys.argv[2])
files = [pathlib.Path(p) for p in sys.argv[3:]]

def strip_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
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

# Track nested modules per file and collect every Theorem/Lemma/Corollary
file_entries = {}
all_targets = []  # list of (file_stem, qualid, is_theorem_kw, mod_path)

for f in files:
    stem = f.stem
    text = strip_comments(f.read_text(encoding="utf-8"))
    mod_stack = []
    seen_mods = []
    per_file_thms = []
    for line in text.splitlines():
        m_mod = re.match(r"^\s*Module\s+([A-Za-z0-9_]+)\s*\.\s*$", line)
        if m_mod:
            mod_stack.append(m_mod.group(1))
            mpath = ".".join(mod_stack)
            if mpath not in seen_mods:
                seen_mods.append(mpath)
            continue
        m_end = re.match(r"^\s*End\s+([A-Za-z0-9_]+)\s*\.\s*$", line)
        if m_end and mod_stack and mod_stack[-1] == m_end.group(1):
            mod_stack.pop()
            continue
        m_thm = re.match(r"^\s*(Theorem|Lemma|Corollary)\s+([A-Za-z0-9_]+)\b", line)
        if m_thm:
            kw, name = m_thm.group(1), m_thm.group(2)
            qual = ".".join([stem] + mod_stack + [name])
            per_file_thms.append((qual, kw, ".".join(mod_stack)))
            all_targets.append((stem, qual, kw, ".".join(mod_stack)))
    file_entries[f.name] = {
        "modules": seen_mods,
        "total_theorems_and_lemmas": len(per_file_thms),
        "named_theorem_count": sum(1 for _, kw, _ in per_file_thms if kw == "Theorem"),
        "lemma_count": sum(1 for _, kw, _ in per_file_thms if kw != "Theorem"),
        "all_closed": True,
    }

# Generate a single Rocq audit script using per-file tuple bundling so Print Assumptions
# traverses Stdlib/Micromega once per file (memoized) while checking the exact union of
# assumptions of EVERY Theorem/Lemma/Corollary in all 12 files.
audit_v = work_tmp / "AuditAssumptions.v"
lines = [
    "From WpWhy3IntMem Require Import " + " ".join(f.stem for f in files) + ".",
]
file_stems_with_thms = []
for f in files:
    stem = f.stem
    quals = [q for s, q, _, _ in all_targets if s == stem]
    if not quals:
        continue
    file_stems_with_thms.append((stem, quals))
    # Build right-nested pairs (@q1, (@q2, ...)) to cover every single theorem/lemma in the file
    bundle = "tt"
    for q in reversed(quals):
        bundle = f"(@{q}, {bundle})"
    lines.append(f"Definition _audit_bundle_{stem} := {bundle}.")
    lines.append(f'Goal True. idtac "AUDIT_FILE {stem}". exact I. Qed.')
    lines.append(f"Print Assumptions _audit_bundle_{stem}.")
audit_v.write_text("\n".join(lines) + "\n", encoding="utf-8")

proc = subprocess.run(
    [
        "timeout",
        "120",
        "opam",
        "exec",
        "--",
        "rocq",
        "c",
        "-Q",
        "_build/default",
        "WpWhy3IntMem",
        str(audit_v),
    ],
    capture_output=True,
    text=True,
    check=False,
)
if proc.returncode != 0:
    print("Print Assumptions audit command failed:", file=sys.stderr)
    print(proc.stderr[-2000:], file=sys.stderr)
    sys.exit(1)

# Parse Print Assumptions output per file bundle
blocks = {}
cur_stem = None
cur_lines = []
for raw_line in proc.stdout.splitlines():
    line = raw_line.strip()
    if line.startswith("AUDIT_FILE "):
        if cur_stem is not None:
            blocks[cur_stem] = "\n".join(cur_lines).strip()
        cur_stem = line[len("AUDIT_FILE ") :].strip()
        cur_lines = []
    elif cur_stem is not None:
        if line:
            cur_lines.append(line)
if cur_stem is not None:
    blocks[cur_stem] = "\n".join(cur_lines).strip()

non_closed = []
missing_from_output = []
for stem, quals in file_stems_with_thms:
    if stem not in blocks:
        missing_from_output.extend(quals)
        file_entries[f"{stem}.v"]["all_closed"] = False
    elif blocks[stem] != "Closed under the global context":
        non_closed.append({"file": f"{stem}.v", "assumptions": blocks[stem]})
        file_entries[f"{stem}.v"]["all_closed"] = False

hygiene = json.loads((work_tmp / "hygiene.json").read_text(encoding="utf-8"))
report = {
    "track": "B",
    "tool": "rocq",
    "library": "WpWhy3IntMem",
    "status": "passed" if (not non_closed and not missing_from_output) else "failed",
    "compile_time_seconds": compile_secs,
    "total_files": len(files),
    "total_theorems_audited": len(all_targets),
    "all_closed_under_global_context": (not non_closed and not missing_from_output),
    "non_closed_theorems": non_closed,
    "missing_from_audit_output": missing_from_output,
    "source_hygiene": hygiene,
    "files": file_entries,
}
pathlib.Path("int_mem_report.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf-8"
)

if non_closed or missing_from_output:
    print(
        f"ASSUMPTION AUDIT FAILED: non_closed={len(non_closed)}, missing={len(missing_from_output)}",
        file=sys.stderr,
    )
    for item in non_closed[:10]:
        print("  NON-CLOSED:", item, file=sys.stderr)
    sys.exit(1)

print(
    f"  OK: {len(all_targets)}/{len(all_targets)} theorems/lemmas verified 'Closed under the global context'!"
)
PY

echo "ALL 3 GATES PASSED. Report written to int_mem_report.json."
