#!/usr/bin/env bash
# Offline Track B verification for WpWhy3IntMem (10 discrete frama_c_wp/*.mlw realizations
# plus isolated ShiftScanConsistency classical consistency witnesses).
# Three strict gates:
#   1. source_hygiene   - zero Admitted, zero Axiom/Parameter/Conjecture, LF, UTF-8, no caches,
#                         plus constructive isolation (12 constructive .v files never import
#                         ShiftScanConsistency / Classical / ClassicalEpsilon)
#   2. clean_build      - clean dune build of all 13 .v files under timeout 120
#   3. assumption_audit - Print Assumptions on EVERY Theorem/Lemma across all 12 constructive .v
#                         files (100% "Closed under the global context") and ShiftScanConsistency.v
#                         (strictly subset of {ClassicalEpsilon.constructive_indefinite_description,
#                         Classical_Prop.classic})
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

CLASSICAL_CONSISTENCY_FILES=(
  ShiftScanConsistency.v
)

ALL_ROCQ_FILES=(
  "${ROCQ_FILES[@]}"
  "${CLASSICAL_CONSISTENCY_FILES[@]}"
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
echo "[1/3] Source hygiene: zero Admitted, zero Axiom/Parameter, LF endings, no caches, constructive isolation..."
python3 - "$WORK_TMP/hygiene.json" "${#ROCQ_FILES[@]}" "${ALL_ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

out_path = pathlib.Path(sys.argv[1])
num_constructive = int(sys.argv[2])
files = [pathlib.Path(p) for p in sys.argv[3:]]
constructive_files = files[:num_constructive]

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
forbidden_constructive_import = re.compile(
    r"\b(ShiftScanConsistency|Classical|ClassicalEpsilon|Classical_Prop|ClassicalChoice|IndefiniteDescription)\b"
)

errors = []
crlf_files = []
isolation_errors = []
for f in files:
    raw = f.read_bytes()
    if b"\r\n" in raw:
        crlf_files.append(f.name)
    text = raw.decode("utf-8")
    stripped = strip_comments(text)
    for m in forbidden.finditer(stripped):
        line_no = stripped[: m.start()].count("\n") + 1
        errors.append(f"{f.name}:{line_no}: forbidden keyword '{m.group(1)}'")
    if f in constructive_files:
        for m in forbidden_constructive_import.finditer(stripped):
            line_no = stripped[: m.start()].count("\n") + 1
            msg = f"{f.name}:{line_no}: constructive file references '{m.group(1)}'"
            isolation_errors.append(msg)
            errors.append(msg)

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
            "constructive_isolation_ok": len(isolation_errors) == 0,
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
print(
    f"  OK: {len(files)} .v files clean (0 Admitted, 0 custom axioms, LF, 0 solver caches, constructive isolation OK)."
)
PY

CURRENT_GATE=2
echo "[2/3] Clean dune build of WpWhy3IntMem (timeout 120s)..."
rm -rf _build
if command -v opam >/dev/null 2>&1; then
  DUNE_CMD=(opam exec -- dune)
else
  DUNE_CMD=(dune)
fi
BUILD_START="$(python3 -c 'import time; print(time.monotonic())')"
timeout 120 "${DUNE_CMD[@]}" build > "$WORK_TMP/build.log" 2>&1 || {
  tail -n 40 "$WORK_TMP/build.log" >&2
  exit 1
}
BUILD_END="$(python3 -c 'import time; print(time.monotonic())')"
COMPILE_SECS="$(python3 -c "print(round($BUILD_END - $BUILD_START, 3))")"
echo "  OK: all ${#ALL_ROCQ_FILES[@]} modules built cleanly in ${COMPILE_SECS}s."

CURRENT_GATE=3
echo "[3/3] Exhaustive Print Assumptions audit across 12 constructive .v files + ShiftScanConsistency.v..."
python3 - "$WORK_TMP" "$COMPILE_SECS" "${#ROCQ_FILES[@]}" "${ALL_ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, shutil, subprocess, sys

work_tmp = pathlib.Path(sys.argv[1])
compile_secs = float(sys.argv[2])
num_constructive = int(sys.argv[3])
all_files = [pathlib.Path(p) for p in sys.argv[4:]]
constructive_files = all_files[:num_constructive]
classical_files = all_files[num_constructive:]

ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS = {
    "ClassicalEpsilon.constructive_indefinite_description",
    "Classical_Prop.classic",
}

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

def collect_targets(files):
    file_entries = {}
    all_targets = []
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
    return file_entries, all_targets

def run_audit_script(script_path, files, all_targets):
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
        bundle = "tt"
        for q in reversed(quals):
            bundle = f"(@{q}, {bundle})"
        lines.append(f"Definition _audit_bundle_{stem} := {bundle}.")
        lines.append(f'Goal True. idtac "AUDIT_FILE {stem}". exact I. Qed.')
        lines.append(f"Print Assumptions _audit_bundle_{stem}.")
    script_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    rocq_prefix = ["opam", "exec", "--", "rocq"] if shutil.which("opam") else ["rocq"]
    proc = subprocess.run(
        [
            "timeout",
            "120",
            *rocq_prefix,
            "c",
            "-Q",
            "_build/default",
            "WpWhy3IntMem",
            str(script_path),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(f"Print Assumptions audit command failed for {script_path.name}:", file=sys.stderr)
        print(proc.stderr[-2000:], file=sys.stderr)
        sys.exit(1)

    blocks = {}
    cur_stem = None
    cur_lines = []
    for raw_line in proc.stdout.splitlines():
        stripped = raw_line.strip()
        if stripped.startswith("AUDIT_FILE "):
            if cur_stem is not None:
                blocks[cur_stem] = "\n".join(cur_lines).strip("\n")
            cur_stem = stripped[len("AUDIT_FILE ") :].strip()
            cur_lines = []
        elif cur_stem is not None:
            if stripped:
                cur_lines.append(raw_line.rstrip())
    if cur_stem is not None:
        blocks[cur_stem] = "\n".join(cur_lines).strip("\n")
    return file_stems_with_thms, blocks

def parse_printed_axioms(block_text: str):
    if block_text.strip() == "Closed under the global context":
        return []
    lines = [ln for ln in block_text.splitlines() if ln.strip()]
    if not lines or lines[0].rstrip() != "Axioms:":
        raise ValueError(f"Unrecognized Print Assumptions header: {block_text!r}")
    axioms = []
    for raw_ln in lines[1:]:
        if raw_ln[0].isspace():
            if not axioms:
                raise ValueError(f"Unexpected indented continuation before any axiom: {raw_ln!r}")
            continue
        m = re.match(r"^([A-Za-z0-9_'.]+)\s*:", raw_ln)
        if not m:
            raise ValueError(f"Unrecognized non-indented Print Assumptions line: {raw_ln!r}")
        axioms.append(m.group(1))
    if not axioms:
        raise ValueError(f"Print Assumptions block was not closed but parsed 0 axioms: {block_text!r}")
    return sorted(set(axioms))

# 1. Audit 12 constructive files in strict isolation (without importing ShiftScanConsistency)
file_entries, constructive_targets = collect_targets(constructive_files)
c_stems, c_blocks = run_audit_script(work_tmp / "AuditConstructive.v", constructive_files, constructive_targets)

non_closed = []
missing_from_output = []
for stem, quals in c_stems:
    if stem not in c_blocks:
        missing_from_output.extend(quals)
        file_entries[f"{stem}.v"]["all_closed"] = False
    elif c_blocks[stem] != "Closed under the global context":
        non_closed.append({"file": f"{stem}.v", "assumptions": c_blocks[stem]})
        file_entries[f"{stem}.v"]["all_closed"] = False

# 2. Audit ShiftScanConsistency.v separately against exact allowed classical axioms
cls_entries, cls_targets = collect_targets(classical_files)
cls_stems, cls_blocks = run_audit_script(work_tmp / "AuditClassical.v", classical_files, cls_targets)

classical_unexpected = []
classical_missing = []
classical_summary = {}
for stem, quals in cls_stems:
    if stem not in cls_blocks:
        classical_missing.extend(quals)
        cls_entries[f"{stem}.v"]["all_closed"] = False
        continue
    raw_block = cls_blocks[stem]
    parse_error = None
    try:
        used_axioms = parse_printed_axioms(raw_block)
    except ValueError as exc:
        used_axioms = []
        parse_error = str(exc)
    unexpected = sorted(set(used_axioms) - ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS)
    if parse_error is not None:
        unexpected = sorted(set(unexpected) | {f"parse_error:{parse_error}"})
    if unexpected:
        classical_unexpected.append({"file": f"{stem}.v", "unexpected_axioms": unexpected, "raw": raw_block})
    classical_summary[f"{stem}.v"] = {
        "modules": cls_entries[f"{stem}.v"]["modules"],
        "total_theorems_and_lemmas": cls_entries[f"{stem}.v"]["total_theorems_and_lemmas"],
        "named_theorem_count": cls_entries[f"{stem}.v"]["named_theorem_count"],
        "lemma_count": cls_entries[f"{stem}.v"]["lemma_count"],
        "allowed_axioms": sorted(ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS),
        "axioms_used": used_axioms,
        "unexpected_axioms": unexpected,
        "raw_print_assumptions": raw_block,
        "status": "passed" if not unexpected else "failed",
    }

hygiene = json.loads((work_tmp / "hygiene.json").read_text(encoding="utf-8"))
all_ok = (
    not non_closed
    and not missing_from_output
    and not classical_unexpected
    and not classical_missing
)
report = {
    "track": "B",
    "tool": "rocq",
    "library": "WpWhy3IntMem",
    "status": "passed" if all_ok else "failed",
    "compile_time_seconds": compile_secs,
    "total_files": len(constructive_files),
    "total_theorems_audited": len(constructive_targets),
    "all_closed_under_global_context": (not non_closed and not missing_from_output),
    "non_closed_theorems": non_closed,
    "missing_from_audit_output": missing_from_output,
    "source_hygiene": hygiene,
    "files": file_entries,
    "classical_consistency_modules": {
        "total_files": len(classical_files),
        "total_theorems_audited": len(cls_targets),
        "allowed_classical_axioms": sorted(ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS),
        "unexpected_axioms": classical_unexpected,
        "missing_from_audit_output": classical_missing,
        "files": classical_summary,
    },
}
pathlib.Path("int_mem_report.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf-8"
)

if not all_ok:
    print(
        f"ASSUMPTION AUDIT FAILED: non_closed={len(non_closed)}, missing={len(missing_from_output)}, "
        f"classical_unexpected={len(classical_unexpected)}, classical_missing={len(classical_missing)}",
        file=sys.stderr,
    )
    for item in non_closed[:10]:
        print("  NON-CLOSED:", item, file=sys.stderr)
    for item in classical_unexpected[:10]:
        print("  UNEXPECTED CLASSICAL:", item, file=sys.stderr)
    sys.exit(1)

print(
    f"  OK: {len(constructive_targets)}/{len(constructive_targets)} constructive theorems/lemmas verified 'Closed under the global context'!"
)
for fname, info in classical_summary.items():
    print(
        f"  OK: {fname} ({info['total_theorems_and_lemmas']} theorems/lemmas) verified classical axioms subset: {info['axioms_used']}"
    )
PY

echo "ALL 3 GATES PASSED. Report written to int_mem_report.json."
