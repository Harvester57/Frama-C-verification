#!/usr/bin/env bash
# Checks the libm premises of the precise cos / sin and pow transformers
# (FloatBuiltins.cos_sin_shape, FloatPow.pow_mono_spec) on the run-time C
# library: c99_transcendental_premises.c built 6 ways (gcc and clang at -O0
# and -O2 with -lm, gcc and clang with ASan+UBSan, or UBSan in trap mode
# where the sanitizer runtimes are missing), outputs byte-identical,
# every premise with 0 violations.
#
#   run_premises.sh [report.json]
#
# Needs gcc, clang and python3 only (offline). Writes
# diff/premises_report.json by default; exits 1 on any violation or mismatch.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_FILE="${1:-${SCRIPT_DIR}/premises_report.json}"
SRC="${SCRIPT_DIR}/c99_transcendental_premises.c"
BUILD_DIR="$(mktemp -d /tmp/builtins_float_premises.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

builds=()
for cc in gcc clang; do
  for opt in O0 O2; do
    "${cc}" -std=c99 -ffp-contract=off "-${opt}" -Wall -Wextra -Werror "${SRC}" -lm -o "${BUILD_DIR}/p_${cc}_${opt}"
    "${BUILD_DIR}/p_${cc}_${opt}" > "${BUILD_DIR}/p_${cc}_${opt}.txt"
    builds+=("${cc} -${opt} -lm")
  done
  # Some images ship clang without sanitizer runtimes: fall back to UBSan in trap mode.
  if "${cc}" -std=c99 -ffp-contract=off -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
      -fno-sanitize-recover=all -Wall -Wextra -Werror "${SRC}" -lm -o "${BUILD_DIR}/p_${cc}_san" 2> /dev/null; then
    builds+=("${cc} ASan+UBSan -lm")
  else
    "${cc}" -std=c99 -ffp-contract=off -O1 -g -fno-omit-frame-pointer -fsanitize=undefined -fsanitize-trap=undefined \
      -fno-sanitize-recover=all -Wall -Wextra -Werror "${SRC}" -lm -o "${BUILD_DIR}/p_${cc}_san"
    builds+=("${cc} UBSan (trap) -lm")
  fi
  "${BUILD_DIR}/p_${cc}_san" > "${BUILD_DIR}/p_${cc}_san.txt"
done
identical=true
for other in gcc_O2 clang_O0 clang_O2 gcc_san clang_san; do
  cmp -s "${BUILD_DIR}/p_gcc_O0.txt" "${BUILD_DIR}/p_${other}.txt" || { identical=false; echo "[premises] ${other} differs"; }
done

python3 - "${BUILD_DIR}/p_gcc_O0.txt" "${OUT_FILE}" "${identical}" "$(gcc -dumpfullversion)" \
  "$(clang -dumpversion)" "$(ldd --version | head -n 1)" "${builds[@]}" << 'PYEOF'
import json, sys
src, out, identical, gcc_v, clang_v, libc_v = sys.argv[1:7]
builds = sys.argv[7:]
checks, violations, sizes = {}, {}, {}
for line in open(src, encoding="utf-8"):
    p = line.split()
    if not p:
        continue
    if p[0] == "N":
        checks[p[1]] = int(p[2])
    elif p[0] == "P":
        violations[p[1]] = int(p[2])
    elif p[0] == "S":
        sizes.update({p[i]: int(p[i + 1]) for i in range(1, len(p), 2)})
passed = identical == "true" and bool(violations) and all(v == 0 for v in violations.values()) \
    and set(checks) == set(violations)
report = {
    "schema_version": 1,
    "passed": passed,
    "builds": builds,
    "byte_identical": identical == "true",
    "toolchain": {"gcc": gcc_v, "clang": clang_v, "libc": libc_v.strip()},
    "set_sizes": sizes,
    "checks": checks,
    "violations": violations,
    "total_checks": sum(checks.values()),
}
with open(out, "w", encoding="utf-8", newline="\n") as fh:
    json.dump(report, fh, indent=1, sort_keys=True)
    fh.write("\n")
print(f"[premises] {sum(checks.values())} checks, violations {violations}, passed={passed}")
sys.exit(0 if passed else 1)
PYEOF
