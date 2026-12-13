#!/usr/bin/env python3
"""Measure, offline, which extracted functions the verified fork calls while its test suites run.

    python tools/ledger/coverage_run.py --fork ../frama-c-verified --image framac-dropin-src:local --out-dir DIR
    python tools/ledger/live_coverage.py --import DIR

The tracked files of the checkout, as they are on disk, are copied into a container created with
`--network=none`. The checkout itself is not changed. In the container:

  1. the fork's manifest audit must pass, and the manifest content digest is taken;
  2. the tree is built, installed and assessed as it is (`run_fork_assessment.py --ptests`): the baseline;
  3. `coverage_instrument.py apply` wraps every extracted module, and the tree is built and installed again;
  4. one small analysis must write counts (otherwise nothing below would mean anything);
  5. the assessment runs without the upstream suites, then the upstream suites run, each with its own
     count directory;
  6. every tally of step 5 is compared with step 2. The wrappers must not change what Frama-C
     computes: a difference is a defect of the measurement, never a finding. The manifest audit is the
     one section expected to differ, since it rejects the instrumented tree by design;
  7. the counts are collected into `live_coverage.json`.

`comparison.json` holds the result of step 6; `live_coverage.py --import` refuses a run whose
comparison is not clean.

With `--certc DIR`, the counts that `coverage_certc.py` took on the same tree in its own image (the
fork builds `verified/fc_certc` with its own script, not with dune) are collected as the suite
`fc_certc`, and its comparison is copied next to `comparison.json`. `fork_checkout.json` names the
commit of the checkout and how many tracked files differ from it; the run is refused when that
changed while it ran.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import wiring_audit

HERE = Path(__file__).resolve().parent

_COMPARE = r"""
import json

TIMES = ("elapsed", "seconds", "summary", "tail")


def timeless(value):
    if isinstance(value, dict):
        return {k: timeless(v) for k, v in value.items() if not any(t in k for t in TIMES)}
    if isinstance(value, list):
        return [timeless(v) for v in value]
    return value


def scalars(section):
    if not isinstance(section, dict):
        return {"value": section}
    return {
        key: (value if not isinstance(value, (list, dict)) else f"{type(value).__name__} of {len(value)}")
        for key, value in section.items()
        if not any(t in key for t in TIMES)
    }


base = json.load(open("/tmp/out/baseline.json", encoding="utf-8"))
harness = json.load(open("/tmp/out/assessment_harness.json", encoding="utf-8"))
ptests = json.load(open("/tmp/out/ptests.json", encoding="utf-8"))
expected = ["manifest_audit"]
identical, different = [], {}
for key in sorted(base):
    if key in ("elapsed_seconds", "fork_commit", "ptests", "overall_passed"):
        continue
    a, b = scalars(base[key]), scalars(harness.get(key))
    if a == b:
        identical.append(key)
    else:
        different[key] = {k: [a.get(k), b.get(k)] for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)}
tallies = ("total_cases", "identical_cases", "classified_soundness_fixes", "classified_precision_diffs")
result = {
    "baseline": "the same tree, built and assessed in the same container before the wrappers were generated",
    "sections_identical": identical,
    "sections_different": different,
    "expected_differences": expected,
    "unexpected_differences": sorted(set(different) - set(expected)),
    "upstream_suites_identical": timeless(base["ptests"]) == timeless(ptests),
    "upstream_suites": {
        "baseline": {k: base["ptests"].get(k) for k in tallies} | {"unexpected_diffs": len(base["ptests"]["unexpected_diffs"])},
        "instrumented": {k: ptests.get(k) for k in tallies} | {"unexpected_diffs": len(ptests["unexpected_diffs"])},
    },
}
json.dump(result, open("/tmp/out/comparison.json", "w", encoding="utf-8"), indent=1, sort_keys=True)
clean = not result["unexpected_differences"] and result["upstream_suites_identical"]
print("comparison:", len(identical), "sections identical;", "different:", sorted(different), "; upstream suites identical:",
      result["upstream_suites_identical"])
raise SystemExit(0 if clean else 1)
"""

_PTESTS = r"""
import json, sys
sys.path.insert(0, "verified/scripts")
import run_fork_assessment as assessment
result = assessment.check_ptests(JOBS)
json.dump(result, open("/tmp/out/ptests.json", "w", encoding="utf-8"), indent=1)
print({key: (value if not isinstance(value, (list, dict)) else len(value)) for key, value in result.items()})
"""

_INNER = r"""
set -u
mkdir -p /tmp/work /tmp/out /tmp/cov/smoke /tmp/cov/harness /tmp/cov/ptests
tar -xf /tmp/src/src.tar -C /tmp/work && cd /tmp/work || exit 90
git init -q . 2>/dev/null && git add -A >/dev/null 2>&1
git -c user.name=audit -c user.email=audit@example.invalid commit -qm audit >/dev/null 2>&1
INSTRUMENT=/tmp/src/coverage_instrument.py
: > /tmp/out/steps.txt
step() { echo "$1" | tee -a /tmp/out/steps.txt; }
timed() { start=$(date +%s); "$@"; code=$?; took=$(( $(date +%s) - start )); return $code; }

opam exec -- python3 verified/scripts/audit_manifest.py > /tmp/out/audit_before.log 2>&1 \
  || { step "the manifest audit fails on the tree as it is: $(tail -1 /tmp/out/audit_before.log | cut -c1-200)"; exit 92; }
step "manifest audit: $(tail -1 /tmp/out/audit_before.log | cut -c1-160)"
opam exec -- python3 $INSTRUMENT digest --root /tmp/work > /tmp/out/digest.txt 2> /tmp/out/digest.err \
  || { step "digest failed: $(tail -1 /tmp/out/digest.err)"; exit 92; }
step "manifest digest $(cat /tmp/out/digest.txt)"

timed opam exec -- dune build @install > /tmp/out/build_baseline.log 2>&1
step "baseline build exit $code after ${took}s"
[ $code -eq 0 ] || { grep -n -B2 -A12 "Error" /tmp/out/build_baseline.log | head -60; exit 91; }
opam exec -- dune install --release > /tmp/out/install.log 2>&1; step "install exit $?"
step "frama-c $(frama-c -version)"
timed opam exec -- python3 verified/scripts/run_fork_assessment.py --ptests --jobs JOBS \
  --json-out /tmp/out/baseline.json --md-out /tmp/out/baseline.md > /tmp/out/baseline.log 2>&1
step "baseline assessment exit $code after ${took}s"
[ -s /tmp/out/baseline.json ] || { tail -20 /tmp/out/baseline.log; exit 95; }

opam exec -- python3 $INSTRUMENT apply --root /tmp/work > /tmp/out/apply.log 2>&1 \
  || { step "apply failed: $(tail -2 /tmp/out/apply.log)"; exit 93; }
step "$(tail -1 /tmp/out/apply.log)"
timed opam exec -- dune build @install > /tmp/out/build.log 2>&1
step "instrumented build exit $code after ${took}s"
[ $code -eq 0 ] || { grep -n -B2 -A12 "Error" /tmp/out/build.log | head -60; exit 91; }
opam exec -- dune install --release > /tmp/out/install.log 2>&1; step "install exit $?"

cat > /tmp/smoke.c <<'C'
int t[10];
int main(int n) { int s = 0; for (int i = 0; i < 10; i++) { t[i] = (i * 7) % 5; s += t[i] / (i + 1); } return s % (n | 1); }
C
FC_VERIFIED_COVERAGE_DIR=/tmp/cov/smoke frama-c -eva /tmp/smoke.c > /tmp/out/smoke.log 2>&1
step "smoke: frama-c -eva exit $?, $(ls /tmp/cov/smoke | wc -l) count files"
[ "$(ls /tmp/cov/smoke | wc -l)" -gt 0 ] || { tail -5 /tmp/out/smoke.log; exit 94; }

export FC_VERIFIED_COVERAGE_DIR=/tmp/cov/harness
timed opam exec -- python3 verified/scripts/run_fork_assessment.py --jobs JOBS \
  --json-out /tmp/out/assessment_harness.json --md-out /tmp/out/assessment_harness.md > /tmp/out/assessment_harness.log 2>&1
step "assessment on the instrumented build: exit $code after ${took}s, $(ls /tmp/cov/harness | wc -l) count files"
export FC_VERIFIED_COVERAGE_DIR=/tmp/cov/ptests
timed opam exec -- python3 /tmp/src/ptests.py > /tmp/out/ptests.log 2>&1
step "upstream suites on the instrumented build: exit $code after ${took}s, $(ls /tmp/cov/ptests | wc -l) count files"
step "upstream suites: $(tail -1 /tmp/out/ptests.log | cut -c1-400)"
unset FC_VERIFIED_COVERAGE_DIR
[ -s /tmp/out/ptests.json ] || { tail -20 /tmp/out/ptests.log; exit 95; }

opam exec -- python3 /tmp/src/compare.py > /tmp/out/compare.log 2>&1; compared=$?
step "$(tail -1 /tmp/out/compare.log | cut -c1-400)"

base=$(python3 -c 'import json; print(json.load(open("verified/VERIFIED_MANIFEST.json"))["upstream_base_commit"])')
CERTC=""
if [ -f /tmp/src/certc_counts.tar ]; then
  mkdir -p /tmp/cov/fc_certc && tar -xf /tmp/src/certc_counts.tar -C /tmp/cov/fc_certc || exit 98
  CERTC="--suite fc_certc=/tmp/cov/fc_certc"
  step "fc_certc counts: $(ls /tmp/cov/fc_certc | wc -l) files"
fi
opam exec -- python3 $INSTRUMENT collect --root /tmp/work --digest "$(cat /tmp/out/digest.txt)" \
  --suite harness=/tmp/cov/harness --suite ptests=/tmp/cov/ptests $CERTC --out /tmp/out/live_coverage.json \
  --meta "image=IMAGE_ID" --meta "frama_c=$(frama-c -version)" --meta "taken_on=$(date -u +%Y-%m-%d)" \
  --meta "upstream_base_commit=$base" > /tmp/out/collect.log 2>&1
step "collect exit $?"
[ -s /tmp/out/live_coverage.json ] || { tail -20 /tmp/out/collect.log; exit 97; }
tar -czf /tmp/out/cov_raw.tar.gz -C /tmp cov 2>/dev/null
[ $compared -eq 0 ] || exit 96
exit 0
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="Measure the calls into the extracted cores of the fork, offline.")
    parser.add_argument("--fork", type=Path, required=True, help="a checkout of frama-c-verified")
    parser.add_argument("--image", required=True)
    parser.add_argument("--out-dir", type=Path, required=True, help="where reports, logs and raw counts are copied")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--certc", type=Path, default=None, help="output directory of coverage_certc.py on this tree")
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    image = wiring_audit.run(["docker", "image", "inspect", "--format", "{{.Id}}", args.image]).stdout.strip()
    if not image.startswith("sha256:"):
        print(f"no such image: {args.image}")
        return 2
    if args.certc and not (args.certc / "counts.tar").is_file():
        print(f"{args.certc} holds no counts.tar of coverage_certc.py")
        return 2
    checkout = wiring_audit.fork_checkout(args.fork)
    archive, count = wiring_audit.pack(args.fork)
    print(f"packed {count} files of {args.fork}", flush=True)
    script = _INNER.replace("JOBS", str(args.jobs)).replace("IMAGE_ID", image)
    created = wiring_audit.run(
        ["docker", "create", "--network=none", "--entrypoint", "bash", args.image, "-lc", script]
    )
    if created.returncode != 0:
        print(created.stderr[-400:])
        return 2
    container = created.stdout.strip()
    print(f"container {container[:12]}, image {image[:19]}", flush=True)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            staged = Path(tmp) / "src"
            staged.mkdir()
            (staged / "src.tar").write_bytes(archive)
            (staged / "coverage_instrument.py").write_bytes((HERE / "coverage_instrument.py").read_bytes())
            (staged / "compare.py").write_text(_COMPARE, encoding="utf-8", newline="\n")
            (staged / "ptests.py").write_text(_PTESTS.replace("JOBS", str(args.jobs)), encoding="utf-8", newline="\n")
            if args.certc:
                (staged / "certc_counts.tar").write_bytes((args.certc / "counts.tar").read_bytes())
            copied = wiring_audit.run(["docker", "cp", str(staged), f"{container}:/tmp/src"])
            if copied.returncode != 0:
                print("docker cp failed:", copied.stderr[-300:])
                return 2
        ran = subprocess.run(["docker", "start", "-a", container], capture_output=True)
        text = (ran.stdout + ran.stderr).decode("utf-8", errors="replace")
        (args.out_dir / "container.log").write_text(text, encoding="utf-8", newline="\n")
        print(text[-3500:], flush=True)
        wiring_audit.run(["docker", "cp", f"{container}:/tmp/out/.", str(args.out_dir)])
        if ran.returncode == 96:
            print("the instrumented build did not behave as the baseline: see comparison.json; nothing to import")
        if args.certc:
            (args.out_dir / "certc_comparison.json").write_bytes((args.certc / "certc_comparison.json").read_bytes())
        if wiring_audit.fork_checkout(args.fork) != checkout:
            print("the fork checkout changed while the run went on; nothing to import")
            return 3
        (args.out_dir / "fork_checkout.json").write_text(
            json.dumps(checkout, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
        )
        return ran.returncode
    finally:
        wiring_audit.run(["docker", "rm", "-f", container])


if __name__ == "__main__":
    sys.exit(main())
