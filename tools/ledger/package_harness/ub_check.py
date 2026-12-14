"""Build and run each C reproducer that has a main with gcc and clang sanitizers (inside the image).

Configs:
  gcc-ub-asan   gcc   -fsanitize=undefined,address,float-cast-overflow -fno-sanitize-recover=all
  clang-ub-asan clang -fsanitize=undefined,address -fno-sanitize-recover=all   (clang's 'undefined' includes float-cast-overflow)
  clang-msan    clang -fsanitize=memory -fsanitize-memory-track-origins -fno-sanitize-recover=all
Each file is built once per CASE_* macro it tests (and once without when it has none).
Known-dirty controls in ub_controls/ run through the identical commands first.
Output: JSON on stdout path given as argv[1].
"""

import glob
import json
import os
import re
import subprocess
import sys
import tempfile

W = os.environ.get("W", "/tmp/w")
COMMON = ["-O0", "-g", "-fno-omit-frame-pointer", "-w"]
CONFIGS = {
    "gcc-ub-asan": ["gcc", "-fsanitize=undefined,address,float-cast-overflow", "-fno-sanitize-recover=all"],
    "clang-ub-asan": ["clang", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"],
    "clang-msan": ["clang", "-fsanitize=memory", "-fsanitize-memory-track-origins", "-fno-sanitize-recover=all"],
}
ENV = dict(
    os.environ,
    ASAN_OPTIONS="detect_leaks=0:halt_on_error=1:abort_on_error=0",
    UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1",
    MSAN_OPTIONS="halt_on_error=1",
)
SAN_RE = re.compile(
    r"(runtime error:.*|ERROR: AddressSanitizer: [^\n]*|WARNING: MemorySanitizer: [^\n]*|SUMMARY: [A-Za-z]+Sanitizer: [^\n]*)"
)


def variants(src):
    text = open(src, encoding="utf-8", errors="replace").read()
    cases = sorted(set(re.findall(r"#\s*(?:if|ifdef|ifndef|elif)\s+(?:defined\s*\(?\s*)?(CASE_[A-Za-z0-9_]*)", text)))
    return [[f"-D{c}"] for c in cases] if cases else [[]]


def run_one(src, defines, cfg):
    tool = CONFIGS[cfg]
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, "a.out")
        cmd = tool[:1] + COMMON + tool[1:] + defines + [os.path.basename(src), "-o", exe, "-lm"]
        b = subprocess.run(cmd, cwd=os.path.dirname(src), capture_output=True, text=True, env=ENV)
        rec = {"cmd": " ".join(cmd), "build_rc": b.returncode}
        if b.returncode != 0:
            errs = [ln for ln in (b.stderr or "").splitlines() if "error" in ln][:4]
            rec["build_errors"] = errs
            return rec
        try:
            r = subprocess.run(
                [exe], cwd=td, capture_output=True, text=True, env=ENV, stdin=subprocess.DEVNULL, timeout=30
            )
            rec["run_rc"] = r.returncode
            out = (r.stdout or "") + (r.stderr or "")
        except subprocess.TimeoutExpired as e:
            rec["run_rc"] = "timeout"
            out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        hits = SAN_RE.findall(out)
        rec["sanitizer"] = hits[:3]
        rec["stdout_head"] = (r.stdout or "").splitlines()[:12] if rec["run_rc"] != "timeout" else []
        rec["clean"] = (not hits) and rec["run_rc"] != "timeout"
        return rec


def main(out_path):
    res: dict = {"versions": {}, "controls": [], "files": []}
    for t in ("gcc", "clang"):
        res["versions"][t] = subprocess.run([t, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    for src in sorted(glob.glob(os.path.join(W, "ub_controls", "*.c"))):
        for cfg in CONFIGS:
            rec = run_one(src, [], cfg)
            rec.update(file=os.path.basename(src), config=cfg)
            res["controls"].append(rec)
    for src in sorted(glob.glob(os.path.join(W, "repro", "*.c"))):
        text = open(src, encoding="utf-8", errors="replace").read()
        if not re.search(r"\bint\s+main\s*\(", text):
            res["files"].append({"file": os.path.basename(src), "skipped": "no main: not a program"})
            continue
        for d in variants(src):
            for cfg in CONFIGS:
                rec = run_one(src, d, cfg)
                rec.update(file=os.path.basename(src), defines=d, config=cfg)
                res["files"].append(rec)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1)
    for c in res["controls"]:
        print(
            "CONTROL",
            c["file"],
            c["config"],
            "build",
            c["build_rc"],
            "run",
            c.get("run_rc"),
            c.get("sanitizer", [])[:1],
        )
    print("files records:", len(res["files"]))


if __name__ == "__main__":
    main(sys.argv[1])
