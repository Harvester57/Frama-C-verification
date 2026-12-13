#!/usr/bin/env python3
"""Count the calls into the extracted core of `verified/fc_certc` while fc-certc certifies a corpus.

    python tools/ledger/coverage_certc.py --fork ../frama-c-verified --image framac-certc:local --out-dir DIR
    python tools/ledger/coverage_run.py --fork ../frama-c-verified --image framac-dropin-src:local \
        --certc DIR --out-dir RUN

The fork does not build `verified/fc_certc` with dune: its validator is a standalone executable that
`build_tools.sh` links in the CompCert image, and neither the fork's assessment nor the upstream test
suites run it. The calls are therefore counted on a workload of its own, the showcase of
`cil-clight-bridge` in this repository (`showcase/run_showcase.py`: showcase, real-world, multi-TU,
cross-architecture and adversarial cases), with the fork's copy of the tool in place of the
companion's. In a container created with `--network=none`:

  1. the fork's copy of the tool, its extracted core and its shim replace the companion's;
  2. the tools are built by `build_tools.sh` and the showcase runs twice: the baseline, and the fields
     that differ between those two runs (binary hashes, for instance), which are not verdicts;
  3. `coverage_instrument.py apply --only verified/fc_certc` wraps the extracted module, and the
     validator is linked again from the wrapped module (the plug-in that exports CIL does not use it);
  4. the showcase runs again with `FC_VERIFIED_COVERAGE_DIR` set;
  5. the wrapped run's report is compared with the first baseline, without timings, temporary
     paths and the fields of step 2: the wrapper must not change a verdict.

`counts.tar` holds the count files, `certc_comparison.json` the comparison and the manifest digest of
the tree. `coverage_run.py --certc` collects the counts as the suite `fc_certc`; `live_coverage.py
--import` refuses them when the comparison is not identical or the digests differ.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

import ledgerlib
import wiring_audit

HERE = Path(__file__).resolve().parent
COMPANION = "cil-clight-bridge"
TOOL = "verified/fc_certc"

_COMPARE = r"""
import json, re, sys

# Timings, and the ratios of run times (ccomp_vs_gcc_o2_ratio, ...), are not verdicts. A key is left out
# when one of its words is one of these: `functions_validated` stays.
TIMES = {"ms", "seconds", "elapsed", "duration", "time", "timestamp", "date", "generated", "ratio"}
TEMP = re.compile(r"/tmp/[^\s\"']*")


LEFT_OUT = set()


def timing(key):
    if TIMES & set(key.lower().split("_")):
        LEFT_OUT.add(key)
        return True
    return False


def stable(value, key=""):
    if isinstance(value, dict):
        return {k: stable(v, k) for k, v in sorted(value.items()) if not timing(k)}
    if isinstance(value, list):
        return [stable(v, key) for v in value]
    if isinstance(value, str):
        return TEMP.sub("<tmp>", value)
    return value


def walk(a, b, path, out):
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)):
            walk(a.get(k), b.get(k), path + "." + k, out)
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, (x, y) in enumerate(zip(a, b)):
            walk(x, y, f"{path}[{i}]", out)
    elif a != b:
        out.append({"path": path, "baseline": a, "wrapped": b})


W = sys.argv[2] if len(sys.argv) > 2 else "/tmp/w"
base = stable(json.load(open(f"{W}/certc_baseline.json", encoding="utf-8")))
again = stable(json.load(open(f"{W}/certc_baseline2.json", encoding="utf-8")))
wrapped = stable(json.load(open(f"{W}/certc_wrapped.json", encoding="utf-8")))
# A field that differs between two runs without the wrapper is not a verdict the wrapper could change.
unstable = []
walk(base, again, "", unstable)
moving = {d["path"] for d in unstable}
found = []
walk(base, wrapped, "", found)
differences = [d for d in found if d["path"] not in moving]
digest = open(f"{W}/digest.txt", encoding="utf-8").read().strip()
result = {
    "manifest_digest": digest,
    "image": sys.argv[1],
    "workload": "cil-clight-bridge/showcase/run_showcase.py of Frama-C-Verification, with the fork's verified/fc_certc",
    "baseline": "the same corpus certified twice by the validator built from the same files without the wrapper",
    "reports_identical": not differences,
    "differences": differences[:20],
    "differences_count": len(differences),
    "unstable_between_baselines": sorted({re.sub(r"\[\d+\]", "[]", p) for p in moving}),
    "unstable_count": len(moving),
    "left_out_as_timings": sorted(LEFT_OUT),
    "status": [base.get("status"), wrapped.get("status")],
    "cases": {k: base[k] for k in sorted(base) if k.endswith("_total")},
}
json.dump(result, open(f"{W}/certc_comparison.json", "w", encoding="utf-8"), indent=1, sort_keys=True)
print("comparison: reports identical:", result["reports_identical"], "differences:", len(differences))
raise SystemExit(0 if result["reports_identical"] else 1)
"""

_INNER = r"""
set -u
eval "$(opam env 2>/dev/null)" || true
mkdir -p /tmp/w /tmp/fork /tmp/c /tmp/cov/fc_certc /tmp/cb
tar -xf /tmp/src/fork.tar -C /tmp/fork || exit 90
tar -xf /tmp/src/companion.tar -C /tmp/c || exit 90
B=/tmp/c/cil-clight-bridge
F=/tmp/fork/verified/fc_certc
: > /tmp/w/steps.txt
step() { echo "$1" | tee -a /tmp/w/steps.txt; }
for f in cil_clight_validator.ml export_cil_sexp.ml parse_clight.ml fc_certc.py fc-certc build_tools.sh; do
  cp -f "$F/$f" "$B/fc_certc/$f" || { step "the fork has no $F/$f"; exit 92; }
done
mkdir -p "$B/rocq/extracted"
cp -f "$F/zarith_shim.ml" "$B/rocq/zarith_shim.ml" || exit 92
cp -f "$F/cil_clight_bridge_core_rocq.ml" "$F/cil_clight_bridge_core_rocq.mli" "$B/rocq/extracted/" || exit 92
cp -f "$F/rocq_report.json" "$B/rocq/rocq_report.json" || exit 92
python3 /tmp/src/coverage_instrument.py digest --root /tmp/fork > /tmp/w/digest.txt || exit 92
step "manifest digest $(cat /tmp/w/digest.txt)"
chmod +x "$B/fc_certc/build_tools.sh" "$B/fc_certc/fc-certc"
"$B/fc_certc/build_tools.sh" "$B/rocq" "$B/fc_certc/_bin" > /tmp/w/build_baseline.log 2>&1 \
  || { tail -30 /tmp/w/build_baseline.log; exit 91; }
step "baseline tools built"
rm -f "$B/reports/certc_report.json"
(cd "$B/showcase" && timeout 5400 python3 run_showcase.py > /tmp/w/showcase_baseline.log 2>&1); code=$?
step "baseline showcase exit $code: $(tail -1 /tmp/w/showcase_baseline.log | cut -c1-200)"
cp "$B/reports/certc_report.json" /tmp/w/certc_baseline.json || { tail -20 /tmp/w/showcase_baseline.log; exit 95; }
rm -f "$B/reports/certc_report.json"
(cd "$B/showcase" && timeout 5400 python3 run_showcase.py > /tmp/w/showcase_baseline2.log 2>&1); code=$?
step "second baseline showcase exit $code"
cp "$B/reports/certc_report.json" /tmp/w/certc_baseline2.json || { tail -20 /tmp/w/showcase_baseline2.log; exit 95; }

python3 /tmp/src/coverage_instrument.py apply --root /tmp/fork --only verified/fc_certc > /tmp/w/apply.log 2>&1 \
  || { step "apply failed: $(tail -2 /tmp/w/apply.log)"; exit 93; }
step "$(tail -1 /tmp/w/apply.log)"
cp "$F"/zarith_shim.ml "$F"/verified_cov_rt_fc_certc.ml "$F"/cil_clight_bridge_core_rocq_uninstrumented.ml \
  "$F"/cil_clight_bridge_core_rocq_uninstrumented.mli "$F"/cil_clight_bridge_core_rocq.ml \
  "$F"/cil_clight_bridge_core_rocq.mli "$F"/parse_clight.ml "$F"/cil_clight_validator.ml /tmp/cb/ || exit 93
(cd /tmp/cb \
  && ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
  && ocamlfind ocamlopt -c verified_cov_rt_fc_certc.ml \
  && ocamlfind ocamlopt -package zarith -w -a -c cil_clight_bridge_core_rocq_uninstrumented.mli cil_clight_bridge_core_rocq_uninstrumented.ml \
  && ocamlfind ocamlopt -package zarith -w -a -c cil_clight_bridge_core_rocq.mli cil_clight_bridge_core_rocq.ml \
  && ocamlfind ocamlopt -package zarith -c parse_clight.ml \
  && ocamlfind ocamlopt -package zarith,yojson -linkpkg zarith_shim.cmx verified_cov_rt_fc_certc.cmx \
       cil_clight_bridge_core_rocq_uninstrumented.cmx cil_clight_bridge_core_rocq.cmx parse_clight.cmx \
       cil_clight_validator.ml -o "$B/fc_certc/_bin/cil_clight_validator.exe") > /tmp/w/build_wrapped.log 2>&1 \
  || { tail -30 /tmp/w/build_wrapped.log; exit 91; }
step "wrapped validator linked"
rm -f "$B/reports/certc_report.json"
(cd "$B/showcase" && FC_VERIFIED_COVERAGE_DIR=/tmp/cov/fc_certc timeout 5400 python3 run_showcase.py \
  > /tmp/w/showcase_wrapped.log 2>&1); code=$?
step "wrapped showcase exit $code, $(ls /tmp/cov/fc_certc | wc -l) count files"
cp "$B/reports/certc_report.json" /tmp/w/certc_wrapped.json || { tail -20 /tmp/w/showcase_wrapped.log; exit 95; }
[ "$(ls /tmp/cov/fc_certc | wc -l)" -gt 0 ] || { step "the wrapped validator wrote no counts"; exit 94; }
tar -cf /tmp/w/counts.tar -C /tmp/cov/fc_certc . || exit 97
python3 /tmp/src/compare.py "IMAGE_ID" > /tmp/w/compare.log 2>&1; compared=$?
step "$(tail -1 /tmp/w/compare.log)"
[ $compared -eq 0 ] || exit 96
exit 0
"""

WANTED = [
    "steps.txt",
    "digest.txt",
    "counts.tar",
    "certc_comparison.json",
    "certc_baseline.json",
    "certc_baseline2.json",
    "certc_wrapped.json",
    "showcase_baseline.log",
    "showcase_wrapped.log",
    "build_wrapped.log",
]


def main() -> int:
    parser = argparse.ArgumentParser(description="Count calls into verified/fc_certc while fc-certc runs, offline.")
    parser.add_argument("--fork", type=Path, required=True, help="a checkout of frama-c-verified")
    parser.add_argument("--image", required=True, help="the CompCert image fc-certc is built in")
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    image = wiring_audit.run(["docker", "image", "inspect", "--format", "{{.Id}}", args.image]).stdout.strip()
    if not image.startswith("sha256:"):
        print(f"no such image: {args.image}")
        return 2
    fork, count = wiring_audit.pack(args.fork)
    companion, files = wiring_audit.pack(ledgerlib.REPO_ROOT, COMPANION)
    print(f"packed {count} files of {args.fork} and {files} of {COMPANION}", flush=True)
    sources: dict[str, Path | bytes] = {
        "fork.tar": fork,
        "companion.tar": companion,
        "coverage_instrument.py": HERE / "coverage_instrument.py",
        "compare.py": _COMPARE.encode("utf-8"),
    }
    code, log, found = wiring_audit.offline(args.image, sources, _INNER.replace("IMAGE_ID", image), WANTED)
    for name, data in found.items():
        (args.out_dir / name).write_bytes(data)
    (args.out_dir / "container.log").write_text(log, encoding="utf-8", newline="\n")
    print(log[-2500:], flush=True)
    if code == 96:
        print("the wrapped validator did not certify the corpus as the baseline did: see certc_comparison.json")
    return code


if __name__ == "__main__":
    sys.exit(main())
