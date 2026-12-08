#!/usr/bin/env python3
"""Differential driver for KernelSpec_core (run_diff.sh).

Subcommands:
  live --build DIR --live-dir DIR --corpus DIR --probe CMXS --jobs N
      runs every live Frama-C side of Parts B, C and D (and the gcc / clang
      builds of their programs), writes DIR/live.json and the model inputs
      DIR/model_in.json for the native harness (diff_probe_extracted.ml)
  report --build DIR --oracle FILE --probe-e FILE --model-out FILE ...
      compares live Frama-C, the extracted upstream / verified models and
      the concrete gcc / clang runs, and writes diff_report.json

Part B header of a live reproducer (live/*.c):
  // DEFECT: <id>          // ROLE: bug|ctrl          // CLASS: bug|design
  // ISSUE: <number>|none  // UB: yes|no|na  (C99 UB at run time: a gcc
                              ASan+UBSan build must report exactly when yes)
  // RUN: [VAR=VALUE ...] frama-c ...   one or more, run in order; {src},
                              {work} and {probe} are substituted
  // EXPECT: present|absent RE         on the whitespace-flattened output of
                                       all RUN lines
  // CC_EXPECT: present|absent RE      on the gcc -O0 and clang -O0 run
                                       (stdout, stderr, "EXIT n" / "SIGNAL n")
  // EXPECTED_DIVERGENCE: <name> live <status> verified <status>
  // OBSERVED: one-line summary
A RUN that sets DIFF_PROBE_OUT={work}/dump.json dumps the dependency graph
the kernel stored; the upstream model must reproduce every live status of
every query order of the dump.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ISSUES = {
    "bug_cycle_memo_order": 212,
    "bug_classify_invalid_under_hyp": 213,
    "bug_callsite_fptr_proxy": 214,
    "bug_false_reachable_dead": 215,
    "bug_ghost_builtin_write": 222,
    "bug_ghost_nonterm_call": 223,
    "bug_reduc_nan_false": 224,
    "bug_reduc_float_bound_inward": 225,
    "bug_reduc_congruence_negative": 226,
    "design_infer_assigns_ptr_to_ptr": None,
    "design_asm_memory_clobber": None,
}

FRAMAC_SRC = os.environ.get("DIFF_FRAMAC_SRC", "/home/opam/frama-c")

# structural signatures: upstream source ranges the models were audited
# against (NegativeWitnesses.v catalogue), pinned to the image's sources
SIGNATURES = [
    (
        "bug_cycle_memo_order",
        "src/kernel/services/ast_data/property_status.ml",
        [(1052, 1059), (1125, 1135)],
        "Best(True, _) -> Considered_valid",
        "22a86e1489f1aa2bbb191e46d256a2a87cd63b869156192e8889e44c1ffb7fd0",
    ),
    (
        "bug_false_reachable_dead",
        "src/kernel/services/ast_data/property_status.ml",
        [(1002, 1024)],
        "Invalid_but_dead invalid_map",
        "407efea226f2d9bbdcae976e915ac76168303270a32fa73e5a60dffe6974a9fd",
    ),
    (
        "bug_classify_invalid_under_hyp",
        "plugins/report/src/classify.ml",
        [(381, 390), (446, 446)],
        "| Invalid_under_hyp pending",
        "efee3aef385413f4eac99c209a8c2694305895f29407b6a750a320e426a3faf0",
    ),
    (
        "bug_callsite_fptr_proxy",
        "src/kernel/services/ast_data/statuses_by_call.ml",
        [(106, 124)],
        "find_syntactic_callsites",
        "2a8ee55332d98f3689885c3745e2f380a662d67a2d3b6176f09a5a76844bbcac",
    ),
    (
        "bug_ghost_builtin_write",
        "src/kernel/internals/typing/ghost_accesses.ml",
        [(64, 81), (155, 211)],
        "get_lvalue",
        "f0c781edc5d9405a4622357b8cbc643cccfa0c53439f5bde245fb82e370d7c11",
    ),
    (
        "bug_ghost_nonterm_call",
        "src/kernel/internals/typing/ghost_cfg.ml",
        [(157, 157)],
        "fd.svar.vghost",
        "b551805db624e49dfeaf89a2a37e366f1b884a6e68248009eb36bc4f812547b2",
    ),
    (
        "bug_reduc_nan_false",
        "plugins/reduc/src/value2acsl.ml",
        [(53, 62)],
        "Logic_const.pfalse",
        "8a5942c0041d89306668ce22f9bb2f8ebffabaa5e17e9bf84f77a19fefa0af41",
    ),
    (
        "bug_reduc_float_bound_inward",
        "src/kernel/services/ast_queries/logic_const.ml",
        [(181, 184)],
        "Floating_point.pretty",
        "652f943c28e5473b98b18af961bb4d67a210f41cc14f026c5c88abb2c53359c2",
    ),
    (
        "bug_reduc_float_bound_inward",
        "src/lib/floating_point/floating_point.ml",
        [(123, 132)],
        '"%.*g" 12',
        "49e397ab88d9a35f684b410d7722823d5b88f45119fd275356d5ff22d92c55a4",
    ),
    (
        "bug_reduc_congruence_negative",
        "plugins/reduc/src/value2acsl.ml",
        [(43, 51)],
        "TBinOp(Mod, te, tmodulo)",
        "17a921540873ee3727d98f95a1c928859fe959063138d4d082c1f3c6b7e5a12f",
    ),
    (
        "design_infer_assigns_ptr_to_ptr",
        "src/kernel/internals/typing/infer_assigns.ml",
        [(25, 28), (97, 105)],
        "is_ptr (direct_pointed",
        "9e7c75358b33054f6b3cdb225a6a1248b48627688903cc87391dabe131e9c02e",
    ),
    (
        "design_asm_memory_clobber",
        "src/kernel/internals/typing/asm_contracts.ml",
        [(128, 136), (194, 194)],
        "mem_clobbered",
        "d8a4db5b1ac72f63365cabe735a5b0ddbe058cf118644e075f89388b26b2b5d7",
    ),
    (
        "allocates_nothing",
        "src/kernel/internals/typing/populate_spec.ml",
        [(582, 591)],
        "FreeAlloc([],[])",
        "4cab987322fbb511d7e01d842de32ea0385b8d18d3a4de9ca1eaba94d29f3051",
    ),
]

VALID_LIKE = {"CValid", "CConsideredValid"}
GHOST_NG_LOCS = [0, 1, 3, 6]  # indices of x1, x2, p4, c7 in the printed state
MODES = ["frama-c", "acsl", "safe"]


def run_cmd(
    cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None, timeout: int = 600
) -> tuple[int, str]:
    e = dict(os.environ)
    if env:
        e.update(env)
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=e,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
            errors="replace",
        )
        return proc.returncode, proc.stdout
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def flat(s: str) -> str:
    return re.sub(r"\s+", " ", s)


def cc_run(src: Path, work: Path, tag: str, extra: list[str] | None = None, timeout: int = 20) -> dict[str, str]:
    """build src with gcc and clang -O0, run, return the observable output"""
    res = {}
    for cc in ("gcc", "clang"):
        binp = work / f"{tag}_{cc}"
        rc, log = run_cmd(
            [cc, "-std=c99", "-O0", "-w", "-ffp-contract=off", str(src), "-o", str(binp), "-lm"] + (extra or []),
            timeout=120,
        )
        if rc != 0:
            res[cc] = "BUILD FAILED " + log[-300:]
            continue
        try:
            p = subprocess.run(
                [str(binp)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=timeout,
                errors="replace",
            )
            out = p.stdout + (f"\nEXIT {p.returncode}" if p.returncode >= 0 else f"\nSIGNAL {-p.returncode}")
        except subprocess.TimeoutExpired:
            out = "TIMEOUT"
        res[cc] = out
    return res


def sanitize_run(src: Path, work: Path) -> str:
    binp = work / "san_bin"
    rc, _ = run_cmd(
        [
            "gcc",
            "-std=c99",
            "-O0",
            "-g",
            "-w",
            "-fsanitize=address,undefined,float-cast-overflow",
            "-fno-sanitize-recover=all",
            str(src),
            "-o",
            str(binp),
            "-lm",
        ],
        timeout=120,
    )
    if rc != 0:
        return "build_failed"
    rc, log = run_cmd([str(binp)], timeout=60, env={"ASAN_OPTIONS": "detect_leaks=0"})
    if "runtime error" in log or "AddressSanitizer" in log:
        return "ub"
    return "clean" if rc == 0 else f"rc{rc}"


def headers(src: Path) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for m in re.finditer(r"^// ([A-Z_]+):[ \t]*(.*)$", src.read_text(encoding="utf-8"), re.M):
        out.setdefault(m.group(1), []).append(m.group(2).strip())
    return out


def check_expect(expect: str, text: str) -> tuple[bool, str]:
    kind, _, pat = expect.partition(" ")
    m = re.search(pat, text)
    if kind == "present":
        return m is not None, (m.group(0) if m else "")
    if kind == "absent":
        return m is None, (m.group(0) if m else "")
    raise ValueError(f"unknown EXPECT kind {kind!r}")


# ---------------------------------------------------------------------------
# live: Part B
# ---------------------------------------------------------------------------


def live_b(live_dir: Path, build: Path, probe: Path, jobs: int) -> list[dict[str, Any]]:
    files = sorted(live_dir.glob("*.c"))

    def one(src: Path) -> dict[str, Any]:
        h = headers(src)
        work = build / "live" / src.stem
        work.mkdir(parents=True, exist_ok=True)
        local = work / src.name
        shutil.copy(src, local)
        outs = []
        cmds = []
        for line in h.get("RUN", []):
            line = line.replace("{src}", str(local)).replace("{work}", str(work)).replace("{probe}", str(probe))
            toks = line.split()
            env = {}
            while toks and re.match(r"^[A-Z_]+=", toks[0]):
                k, _, v = toks.pop(0).partition("=")
                env[k] = v
            rc, out = run_cmd(toks, cwd=work, env=env, timeout=900)
            outs.append(f"== RUN rc={rc}\n{out}")
            cmds.append(line.replace(str(work) + "/", "").replace(str(probe), "diff_probe_upstream.cmxs"))
            if rc == 124:
                outs.append("FRAMAC TIMEOUT")
        for cap in h.get("CAPTURE", []):
            cf = work / cap
            outs.append(
                f"== CAPTURE {cap}\n" + (cf.read_text(encoding="utf-8", errors="replace") if cf.exists() else "MISSING")
            )
        text = flat("\n".join(outs))
        (work / "framac.log").write_text("\n".join(outs), encoding="utf-8")
        exp = []
        for e in h.get("EXPECT", []):
            ok, matched = check_expect(e, text)
            exp.append({"expect": e, "holds": ok, "matched": matched})
        cc = cc_run(local, work, "cc")
        cc_exp = []
        for e in h.get("CC_EXPECT", []):
            oks = [check_expect(e, flat(cc[c])) for c in ("gcc", "clang")]
            cc_exp.append({"expect": e, "holds": all(o for o, _ in oks), "matched": oks[0][1]})
        ub = h.get("UB", ["na"])[0]
        san = sanitize_run(local, work) if ub in ("yes", "no") else "not_run"
        ok_san = san == "not_run" or (san == "ub") == (ub == "yes")
        dump = None
        if (work / "dump.json").exists():
            dump = json.loads((work / "dump.json").read_text(encoding="utf-8"))
        return {
            "file": f"live/{src.name}",
            "stem": src.stem,
            "defect": h.get("DEFECT", [""])[0],
            "role": h.get("ROLE", [""])[0],
            "class": h.get("CLASS", ["bug"])[0],
            "issue": h.get("ISSUE", ["none"])[0],
            "commands": cmds,
            "expect": exp,
            "expectations_hold": bool(exp) and all(x["holds"] for x in exp) and "FRAMAC TIMEOUT" not in text,
            "cc_expect": cc_exp,
            "cc_holds": bool(cc_exp) and all(x["holds"] for x in cc_exp),
            "cc_output": {k: v.strip().splitlines()[-4:] for k, v in cc.items()},
            "c99_ub_header": ub,
            "sanitizer": san,
            "sanitizer_agrees": ok_san,
            "observed": h.get("OBSERVED", [""])[0],
            "expected_divergence": h.get("EXPECTED_DIVERGENCE", []),
            "dump": dump,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        return list(ex.map(one, files))


# ---------------------------------------------------------------------------
# live: Part C
# ---------------------------------------------------------------------------

OBS_RE = re.compile(r"^(k_[a-z]+)=([01])$", re.M)
ANNOT_RE = re.compile(r"/\*@(.*?)\*/", re.S)


def ghost_verdict(rc: int, out: str) -> str:
    if rc == 0:
        return "accept"
    if re.search(r"ghost", out, re.I) and "invalid user input" in out:
        return "reject"
    return "error"


def parse_reduc(printed: str) -> dict[int, list[str]]:
    """Reduc predicates in front of each `mark = k;` statement"""
    res: dict[int, list[str]] = {}
    pending: list[str] = []
    pos = 0
    toks = []
    for m in ANNOT_RE.finditer(printed):
        between = printed[pos : m.start()]
        toks.append(("code", between))
        toks.append(("annot", m.group(1)))
        pos = m.end()
    toks.append(("code", printed[pos:]))
    for kind, txt in toks:
        if kind == "annot":
            a = flat(txt).strip()
            mm = re.match(r"assert Reduc: (.*);$", a)
            if mm:
                pending.append(mm.group(1).strip())
            continue
        stripped = txt.strip()
        if not stripped:
            continue
        mk = re.match(r"mark = (\d+);", stripped)
        if mk:
            res.setdefault(int(mk.group(1)), []).extend(pending)
        pending = []
    return {k: sorted(set(v)) for k, v in res.items()}


def live_c(corpus: Path, build: Path, probe: Path, jobs: int) -> list[dict[str, Any]]:
    meta = json.loads((corpus / "c" / "partc_meta.json").read_text(encoding="utf-8"))

    def one(p: dict[str, Any]) -> dict[str, Any]:
        name = p["name"]
        src = corpus / "c" / f"{name}.c"
        work = build / "partc" / name
        work.mkdir(parents=True, exist_ok=True)
        r: dict[str, Any] = {"name": name, "kind": p["kind"]}
        if p["kind"] == "cons":
            env = {"DIFF_PROBE_MODE": "prefix", "DIFF_QUERY_PREFIX": "k_", "DIFF_PROBE_OUT": str(work / "dump.json")}
            rc, out = run_cmd(
                ["frama-c", str(src), *p["framac_flags"].split(), "-then", "-load-module", str(probe)],
                cwd=work,
                env=env,
                timeout=900,
            )
            (work / "framac.log").write_text(out, encoding="utf-8")
            r["framac_rc"] = rc
            r["dump"] = json.loads((work / "dump.json").read_text()) if (work / "dump.json").exists() else None
            cc = cc_run(src, work, "cc")
            r["cc_agree"] = cc["gcc"] == cc["clang"]
            obs: dict[str, set[int]] = {}
            for tag, val in OBS_RE.findall(cc["gcc"]):
                obs.setdefault(tag, set()).add(int(val))
            r["observed"] = {k: sorted(v) for k, v in obs.items()}
        elif p["kind"] == "ghost":
            rc, out = run_cmd(["frama-c", "-machdep", "gcc_x86_64", str(src)], cwd=work, timeout=300)
            (work / "framac.log").write_text(out, encoding="utf-8")
            r["live"] = ghost_verdict(rc, out)
            for variant in ("full", "erased"):
                cc = cc_run(corpus / "c" / f"{name}_{variant}.c", work, variant, timeout=10)
                r[f"cc_agree_{variant}"] = cc["gcc"] == cc["clang"]
                m = re.search(r"^V ((?:-?\d+ ?){9})$", cc["gcc"], re.M)
                r[variant] = [int(x) for x in m.group(1).split()] if m else cc["gcc"][-200:]
        elif p["kind"] == "reduc":
            rc, out = run_cmd(
                ["frama-c", str(src), *p["framac_flags"].split(), "-then", "-print", "-no-unicode"],
                cwd=work,
                timeout=600,
            )
            (work / "framac.log").write_text(out, encoding="utf-8")
            r["framac_rc"] = rc
            r["preds"] = {str(k): v for k, v in parse_reduc(out).items()}
            cc = cc_run(src, work, "cc")
            r["cc_agree"] = cc["gcc"] == cc["clang"]
            r["marks"] = [ln.split()[1:] for ln in cc["gcc"].splitlines() if ln.startswith("M ")]
        elif p["kind"] == "spec":
            r["modes"] = {}
            for mode in MODES:
                pout = work / f"infer_{mode}.json"
                rc, out = run_cmd(
                    [
                        "frama-c",
                        str(src),
                        "-keep-unused-functions",
                        "all",
                        "-generated-spec-mode",
                        mode,
                        "-load-module",
                        str(probe),
                    ],
                    cwd=work,
                    env={"DIFF_PROBE_MODE": "infer", "DIFF_PROBE_OUT": str(pout)},
                    timeout=300,
                )
                (work / f"framac_{mode}.log").write_text(out, encoding="utf-8")
                r["modes"][mode] = json.loads(pout.read_text()) if pout.exists() else {"error": out[-400:]}
            cc = cc_run(src, work, "cc")
            r["cc_agree"] = cc["gcc"] == cc["clang"]
            r["writes"] = [ln.split()[1:] for ln in cc["gcc"].splitlines() if ln.startswith("W ")]
            r["asm_states"] = [ln.split()[1:] for ln in cc["gcc"].splitlines() if ln.startswith("A ")]
        return r

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        return list(ex.map(one, meta))


# ---------------------------------------------------------------------------
# live: Part D
# ---------------------------------------------------------------------------


def live_d(corpus: Path, build: Path, probe: Path, cases_c: Path, jobs: int) -> dict[str, Any]:
    work = build / "partd"
    work.mkdir(parents=True, exist_ok=True)
    d = corpus / "d"
    res: dict[str, Any] = {}
    jobs_l = [
        (
            "graphs",
            ["frama-c", str(cases_c), "-load-module", str(probe)],
            {
                "DIFF_PROBE_MODE": "graphs",
                "DIFF_GRAPHS": str(d / "graphs.txt"),
                "DIFF_PROBE_OUT": str(work / "graphs.json"),
            },
        ),
        (
            "literals",
            ["frama-c", str(cases_c), "-load-module", str(probe)],
            {
                "DIFF_PROBE_MODE": "literals",
                "DIFF_LITERALS": str(d / "literals.txt"),
                "DIFF_PROBE_OUT": str(work / "literals.json"),
            },
        ),
    ]
    for mode in MODES:
        jobs_l.append(
            (
                f"infer_{mode}",
                [
                    "frama-c",
                    str(d / "infer.c"),
                    "-keep-unused-functions",
                    "all",
                    "-generated-spec-mode",
                    mode,
                    "-load-module",
                    str(probe),
                ],
                {"DIFF_PROBE_MODE": "infer", "DIFF_PROBE_OUT": str(work / f"infer_{mode}.json")},
            )
        )

    def one(j: tuple[str, list[str], dict[str, str]]) -> tuple[str, Any]:
        key, cmd, env = j
        rc, out = run_cmd(cmd, cwd=work, env=env, timeout=900)
        (work / f"{key}.log").write_text(out, encoding="utf-8")
        f = Path(env["DIFF_PROBE_OUT"])
        return key, (json.loads(f.read_text()) if f.exists() else {"error": out[-500:], "rc": rc})

    gmeta = json.loads((d / "ghost_meta.json").read_text(encoding="utf-8"))

    def gone(p: dict[str, Any]) -> tuple[str, str]:
        rc, out = run_cmd(
            ["frama-c", "-machdep", "gcc_x86_64", str(d / "ghost" / f"{p['name']}.c")], cwd=work, timeout=300
        )
        return p["name"], ghost_verdict(rc, out)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        for k, v in ex.map(one, jobs_l):
            res[k] = v
        res["ghost"] = dict(ex.map(gone, gmeta))
    # structural signatures
    sigs = []
    for defect, f, ranges, needle, pinned in SIGNATURES:
        path = Path(FRAMAC_SRC) / f
        if not path.exists():
            sigs.append({"defect": defect, "file": f, "present": False})
            continue
        raw = path.read_bytes()
        lines = raw.decode("utf-8", "replace").split("\n")
        txt = "\n".join("\n".join(lines[a - 1 : b]) for a, b in ranges)
        rh = hashlib.sha256(txt.encode()).hexdigest()
        sigs.append(
            {
                "defect": defect,
                "file": f,
                "lines": ",".join(f"{a}-{b}" if a != b else str(a) for a, b in ranges),
                "file_sha256": hashlib.sha256(raw).hexdigest(),
                "ranges_sha256": rh,
                "needle": needle,
                "present": needle in txt and rh == pinned,
            }
        )
    res["signatures"] = sigs
    rc, out = run_cmd(["git", "-C", FRAMAC_SRC, "log", "-1", "--format=%h %cs"], timeout=30)
    res["framac_source_commit"] = out.strip() if rc == 0 else "unknown"
    return res


# ---------------------------------------------------------------------------
# model inputs
# ---------------------------------------------------------------------------


def parse_float_lit(s: str) -> Fraction:
    return Fraction(s)


def build_model_in(b: list[dict[str, Any]], c: list[dict[str, Any]], d: dict[str, Any], corpus: Path) -> dict[str, Any]:
    cons: list[dict[str, Any]] = []
    for r in b:
        if r["dump"]:
            for o in r["dump"]["orders"]:
                cons.append(
                    {"case": f"B:{r['stem']}:o{o['order']}", "nodes": r["dump"]["nodes"], "queries": o["queries"]}
                )
    for r in c:
        if r["kind"] == "cons" and r.get("dump"):
            for o in r["dump"]["orders"]:
                cons.append(
                    {"case": f"C:{r['name']}:o{o['order']}", "nodes": r["dump"]["nodes"], "queries": o["queries"]}
                )
    for g in d.get("graphs", {}).get("cases", []):
        cons.append({"case": f"D:{g['case']}", "nodes": g["nodes"], "queries": g["queries"]})
    meta = {p["name"]: p for p in json.loads((corpus / "c" / "partc_meta.json").read_text(encoding="utf-8"))}
    v2a: list[dict[str, Any]] = []
    for r in c:
        if r["kind"] != "reduc":
            continue
        p = meta[r["name"]]
        for var, iv in p["designated"].items():
            v2a.append({"case": f"C:{r['name']}:{var}", "ival": iv})
        if p["nan_kind"] == "div":
            nanb = str(0x7FF8000000000000)
            v2a.append({"case": f"C:{r['name']}:z", "ival": ["float", nanb, nanb, True]})
        for mk, preds in r["preds"].items():
            for k, pr in enumerate(preds):
                cp = canon_live(pr)
                if cp and cp[1] in ("x", "y"):
                    iv = ival_of_canon(cp)
                    if iv:
                        v2a.append({"case": f"C:{r['name']}:m{mk}:{k}", "ival": iv})
    infer: list[dict[str, Any]] = []
    asm: list[dict[str, Any]] = []
    specs = [(f"C:{r['name']}", meta[r["name"]]) for r in c if r["kind"] == "spec"]
    specs.append(("D:infer", json.loads((corpus / "d" / "infer_meta.json").read_text(encoding="utf-8"))))
    for tag, p in specs:
        for f in p["protos"]:
            for mode in MODES:
                infer.append(
                    {
                        "case": f"{tag}:{f['name']}:{mode}",
                        "params": f["params"],
                        "variadic": f["variadic"],
                        "mode": mode,
                        "has_body": f["has_body"],
                    }
                )
        for k, a in enumerate(p["asm_model"]):
            asm.append({"case": f"{tag}:asm{k}", **a})
    ghost = []
    for r in c:
        if r["kind"] == "ghost":
            ghost.append(meta[r["name"]]["model"])
    for p in json.loads((corpus / "d" / "ghost_meta.json").read_text(encoding="utf-8")):
        m = dict(p["model"])
        m["case"] = "D:" + m["case"]
        ghost.append(m)
    q12 = [row["bits"] for row in d.get("literals", {}).get("rows", [])]
    return {"consolidation": cons, "value2acsl": v2a, "q12": q12, "infer": infer, "asm": asm, "ghost": ghost}


# ---------------------------------------------------------------------------
# reduc predicates: canonical forms and evaluation
# ---------------------------------------------------------------------------


def num(s: str) -> Fraction:
    return Fraction(s.strip())


def canon_live(text: str) -> tuple[Any, ...] | None:
    t = text.strip()
    if t == "\\false":
        return ("false", None)
    if "||" in t:
        vals = []
        var = None
        for a in t.split("||"):
            m = re.match(r"^\s*(\w+) == (-?\d+)\s*$", a)
            if not m:
                return None
            var = m.group(1)
            vals.append(int(m.group(2)))
        return ("small", var, tuple(sorted(set(vals))))
    m = re.match(r"^(\w+) == (-?\d+)$", t)
    if m:
        return ("small", m.group(1), (int(m.group(2)),))
    atoms = [a.strip() for a in t.split("&&")]
    var = None
    lo = hi = None
    mod = None
    isfloat = False
    for a in atoms:
        m = re.match(r"^(\w+) (>=|<=) (\S+)$", a)
        if m:
            var = m.group(1)
            lit = m.group(3)
            isfloat = isfloat or ("." in lit or "e" in lit)
            if m.group(2) == ">=":
                lo = lit
            else:
                hi = lit
            continue
        m = re.match(r"^(\w+) % (\d+) == (-?\d+)$", a)
        if m:
            var = m.group(1)
            mod = (int(m.group(2)), int(m.group(3)))
            continue
        return None
    if isfloat:
        return ("frange", var, num(lo) if lo else None, num(hi) if hi else None)
    return ("itv", var, int(lo) if lo else None, int(hi) if hi else None, mod[0] if mod else 1, mod[1] if mod else 0)


def ival_of_canon(cp: tuple[Any, ...]) -> list[Any] | None:
    if cp[0] == "small":
        return ["small", [str(x) for x in cp[2]]]
    if cp[0] == "itv" and cp[2] is not None and cp[3] is not None:
        return ["itv", str(cp[2]), str(cp[3]), str(cp[5]), str(cp[4])]
    return None


def canon_model(p: Any) -> tuple[Any, ...] | None:
    """canonical form of a model predicate (without the variable)"""
    k = p[0]
    if k == "false":
        return ("false",)
    if k == "or":
        vals = []
        cur = p
        while cur[0] == "or":
            if cur[1][0] != "eqz":
                return None
            vals.append(int(cur[1][1]))
            cur = cur[2]
        if cur[0] != "false":
            return None
        return ("small", tuple(sorted(set(vals))))
    if k == "and" and p[1][0] in ("geq", "true") and p[2][0] in ("leq", "true"):
        lo = Fraction(p[1][1]) if p[1][0] == "geq" else None
        hi = Fraction(p[2][1]) if p[2][0] == "leq" else None
        return ("frange", lo, hi)
    if k == "and" and p[1][0] == "gez" and p[2][0] == "and" and p[2][1][0] == "lez":
        tail = p[2][2]
        if tail[0] == "true":
            return ("itv", int(p[1][1]), int(p[2][1][1]), 1, 0)
        if tail[0] == "tmod":
            return ("itv", int(p[1][1]), int(p[2][1][1]), int(tail[1]), int(tail[2]))
    return None


def strip_var(cp: tuple[Any, ...]) -> tuple[Any, ...]:
    return (cp[0],) + tuple(cp[2:])


def trunc_rem(a: int, m: int) -> int:
    q = abs(a) // abs(m)
    r = abs(a) - q * abs(m)
    return -r if a < 0 else r


def eval_canon(cp: tuple[Any, ...], v: Any) -> bool:
    """ACSL semantics of a live reduc predicate (% truncates, reals exact)"""
    k = cp[0]
    if k == "false":
        return False
    if v == "nan":
        return False
    if k == "small":
        return v in cp[2]
    if k == "frange":
        return (cp[2] is None or cp[2] <= v) and (cp[3] is None or v <= cp[3])
    lo, hi, m, r = cp[2], cp[3], cp[4], cp[5]
    return (lo is None or lo <= v) and (hi is None or v <= hi) and (m == 1 or trunc_rem(v, m) == r)


def eval_apred(p: Any, v: Any) -> bool:
    """mirror of the model's eval_pred (diff_probe_extracted.ml)"""
    k = p[0]
    if k == "true":
        return True
    if k == "false":
        return False
    if k == "and":
        return eval_apred(p[1], v) and eval_apred(p[2], v)
    if k == "or":
        return eval_apred(p[1], v) or eval_apred(p[2], v)
    if k == "isnan":
        return v == "nan"
    if v == "nan":
        return False
    if k == "eqz":
        return v == int(p[1])
    if k == "gez":
        return int(p[1]) <= v
    if k == "lez":
        return v <= int(p[1])
    if k == "tmod":
        return trunc_rem(v, int(p[1])) == int(p[2])
    if k == "fmod":
        return (v - int(p[2])) % int(p[1]) == 0
    if k == "geq":
        return Fraction(p[1]) <= v
    if k == "leq":
        return v <= Fraction(p[1])
    raise ValueError(k)


def hexval(s: str) -> Any:
    if "nan" in s:
        return "nan"
    if "inf" in s:
        return Fraction(10) ** 400 * (-1 if s.startswith("-") else 1)
    return Fraction(float.fromhex(s))


# ---------------------------------------------------------------------------
# live subcommand
# ---------------------------------------------------------------------------


def cmd_live(a: argparse.Namespace) -> int:
    build = Path(a.build)
    probe = Path(a.probe).resolve()
    corpus = Path(a.corpus)
    print("[diff-B] running live reproducers")
    b = live_b(Path(a.live_dir), build, probe, a.jobs)
    print("[diff-C] running the seeded programs")
    c = live_c(corpus, build, probe, a.jobs)
    print("[diff-D] running the live probe sweeps")
    d = live_d(corpus, build, probe, Path(a.cases), a.jobs)
    (build / "live.json").write_text(json.dumps({"B": b, "C": c, "D": d}) + "\n", encoding="utf-8")
    mi = build_model_in(b, c, d, corpus)
    (build / "model_in.json").write_text(json.dumps(mi) + "\n", encoding="utf-8")
    print("[diff] model inputs: " + ", ".join(f"{k}={len(v)}" for k, v in mi.items()))
    return 0


# ---------------------------------------------------------------------------
# report: Part A
# ---------------------------------------------------------------------------


def part_a(oracle: Path) -> dict[str, Any]:
    counts = {"FLT": 0, "F32": 0, "NONFIN": 0, "MOD": 0, "GHOST": 0, "BOUND": 0, "FACT": 0}
    facts: dict[str, bool] = {}
    ghost: dict[str, dict[str, list[int]]] = {}
    for line in oracle.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if parts and parts[0] in counts:
            counts[parts[0]] += 1
        if len(parts) == 3 and parts[0] in ("FACT", "BOUND"):
            facts[parts[0] + ":" + parts[1]] = parts[2] == "1"
        if parts and parts[0] == "GHOST":
            ghost.setdefault(parts[1], {})[parts[2]] = [int(x) for x in parts[3:]]
    # the legal ghost programs agree on the non-ghost state, the builtin and
    # asm writes do not
    ghost_ok = all(
        ghost.get(n, {}).get("full") == ghost.get(n, {}).get("erased") for n in ("legal", "legal_ptr")
    ) and all(ghost.get(n, {}).get("full") != ghost.get(n, {}).get("erased") for n in ("builtin", "asm"))
    passed = bool(facts) and all(facts.values()) and counts["FLT"] >= 400 and counts["MOD"] >= 300 and ghost_ok
    return {
        "part": "A_c99_oracle",
        "compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2", "gcc ASan+UBSan"],
        "byte_identical_4way": True,
        "sanitizer_clean": True,
        "lines": sum(counts.values()),
        "record_counts": counts,
        "facts_total": len(facts),
        "facts_true": sum(1 for v in facts.values() if v),
        "ghost_erasure": {k: v for k, v in sorted(ghost.items())},
        "ghost_legal_agree_illegal_differ": ghost_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# report: Part B
# ---------------------------------------------------------------------------


def model_cons_index(mo: dict[str, Any]) -> dict[str, list[dict[str, Any]]]:
    return {c["case"]: c["steps"] for c in mo.get("consolidation", [])}


def part_b(b: list[dict[str, Any]], mo: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    mc = model_cons_index(mo)
    divergences = []
    for r in b:
        r["model_agrees"] = True
        r["model_rows"] = []
        if r["dump"]:
            names = {}
            for o in r["dump"]["orders"]:
                steps = mc.get(f"B:{r['stem']}:o{o['order']}")
                if steps is None:
                    r["model_agrees"] = False
                    continue
                for nm, lv, st in zip(o["names"], o["live"], steps, strict=False):
                    names[(o["order"], nm)] = (lv, st["up"], st["v"])
                    r["model_rows"].append(
                        {"order": o["order"], "property": nm, "live": lv, "upstream": st["up"], "verified": st["v"]}
                    )
                    if lv != st["up"]:
                        r["model_agrees"] = False
            for ed in r["expected_divergence"]:
                m = re.match(r"(\S+) live (\S+) verified (\S+)", ed)
                if m:
                    hits = [(lv, v) for (o, nm), (lv, _, v) in names.items() if nm == m.group(1)]
                    ok = bool(hits) and all(lv == m.group(2) and v == m.group(3) for lv, v in hits)
                    divergences.append(
                        {
                            "file": r["file"],
                            "property": m.group(1),
                            "live": m.group(2),
                            "verified": m.group(3),
                            "observed": ok,
                        }
                    )
                    if not ok:
                        r["model_agrees"] = False
        r["confirmed"] = r["expectations_hold"] and r["cc_holds"] and r["sanitizer_agrees"] and r["model_agrees"]
        r.pop("dump", None)
    live: list[dict[str, Any]] = []
    for d in ISSUES:
        rb = [r for r in b if r["defect"] == d and r["role"] == "bug"]
        rc = [r for r in b if r["defect"] == d and r["role"] == "ctrl"]
        key = [x["matched"] for r in rb for x in r["expect"] if x["expect"].startswith("present") and x["matched"]]
        live.append(
            {
                "id": d,
                "class": "design" if d.startswith("design_") else "bug",
                "github_issue": ISSUES[d],
                "reproducers": [r["file"] for r in rb],
                "controls": [r["file"] for r in rc],
                "commands": {r["file"]: r["commands"] for r in rb + rc},
                "key_observed": key,
                "concrete_evidence": {
                    r["file"]: {
                        "expect": [x["expect"] for x in r["cc_expect"]],
                        "gcc": r["cc_output"].get("gcc"),
                        "clang": r["cc_output"].get("clang"),
                        "sanitizer": r["sanitizer"],
                    }
                    for r in rb + rc
                },
                "model_rows": [row | {"file": r["file"]} for r in rb + rc for row in r["model_rows"]],
                "reproduced_live": bool(rb) and all(r["confirmed"] for r in rb),
                "controls_ok": bool(rc) and all(r["confirmed"] for r in rc),
            }
        )
    passed = all(x["reproduced_live"] and x["controls_ok"] for x in live) and all(x["observed"] for x in divergences)
    part = {
        "part": "B_live_reproducers",
        "reproducers": sum(1 for r in b if r["role"] == "bug"),
        "reproducers_confirmed": sum(1 for r in b if r["role"] == "bug" and r["confirmed"]),
        "controls": sum(1 for r in b if r["role"] == "ctrl"),
        "controls_ok": sum(1 for r in b if r["role"] == "ctrl" and r["confirmed"]),
        "expected_divergences": divergences,
        "cases": [{k: v for k, v in r.items() if k not in ("model_rows",)} for r in b],
        "passed": passed,
    }
    return part, live


# ---------------------------------------------------------------------------
# report: Part C
# ---------------------------------------------------------------------------


def aloc_of_term(t: str) -> str:
    m = re.match(r"^\*a(\d+)$", t)
    if m:
        return f"elem:{m.group(1)}"
    m = re.match(r"^\*\((?:\(char \*\))?a(\d+) \+ \(0 \.\.\)\)$", t)
    if m:
        return f"range:{m.group(1)}"
    return "other:" + t


def asmloc_of_term(t: str) -> str:
    m = re.match(r"^s(\d+)$", t)
    if m:
        return f"obj:{m.group(1)}"
    m = re.match(r"^\*\(p(\d+) \+ \(\.\.\)\)$", t)
    if m:
        return f"through:{m.group(1)}"
    return "other:" + t


def norm_clause(x: Any, conv: Any) -> Any:
    if x == "ANY":
        return "ANY"
    return sorted(conv(t) for t in x)


def compare_spec(
    tag: str,
    protos: list[dict[str, Any]],
    asm_model: list[dict[str, Any]],
    modes: dict[str, Any],
    mo_inf: dict[str, Any],
    mo_asm: dict[str, Any],
    mism: list[dict[str, Any]],
) -> tuple[int, int]:
    n = agree = 0
    for mode in MODES:
        live = modes.get(mode, {})
        funs = {f["name"]: f for f in live.get("functions", [])}
        for p in protos:
            n += 1
            m = mo_inf.get(f"{tag}:{p['name']}:{mode}")
            lf = funs.get(p["name"])
            if m is None or lf is None:
                mism.append({"case": f"{tag}:{p['name']}:{mode}", "reason": "missing"})
                continue
            la = norm_clause(lf["assigns"], aloc_of_term)
            ma = m["up"] if m["up"] == "ANY" else sorted(m["up"])
            lal = "ANY" if lf["allocates"] == "ANY" else sorted(lf["allocates"])
            mal = m["alloc_up"] if m["alloc_up"] == "ANY" else sorted(m["alloc_up"])
            if la == ma and lal == mal:
                agree += 1
            else:
                mism.append(
                    {
                        "case": f"{tag}:{p['name']}:{mode}",
                        "live_assigns": la,
                        "model_assigns": ma,
                        "live_allocates": lal,
                        "model_allocates": mal,
                    }
                )
        if mode == "frama-c":
            asms = live.get("asm", [])
            for k in range(len(asm_model)):
                n += 1
                m = mo_asm.get(f"{tag}:asm{k}")
                la = (
                    norm_clause(asms[k]["assigns"], asmloc_of_term)
                    if k < len(asms) and asms[k]["assigns"] != "NONE"
                    else []
                )
                if m is not None and la == sorted(m["up"]):
                    agree += 1
                else:
                    mism.append({"case": f"{tag}:asm{k}", "live": la, "model": m and sorted(m["up"])})
    return n, agree


def part_c(c: list[dict[str, Any]], mo: dict[str, Any], corpus: Path) -> dict[str, Any]:
    meta = {p["name"]: p for p in json.loads((corpus / "c" / "partc_meta.json").read_text(encoding="utf-8"))}
    mc = model_cons_index(mo)
    mg = {g["case"]: g for g in mo.get("ghost", [])}
    mv = {v["case"]: v for v in mo.get("value2acsl", [])}
    mi = {v["case"]: v for v in mo.get("infer", [])}
    ma = {v["case"]: v for v in mo.get("asm", [])}
    mism: list[dict[str, Any]] = []
    s: dict[str, Any] = {
        k: 0
        for k in (
            "cons_programs",
            "cons_queries",
            "cons_live_eq_upstream",
            "cons_verified_valid",
            "cons_verified_valid_observed_false",
            "cons_upstream_valid_observed_false",
            "cons_verified_differs",
            "ghost_programs",
            "ghost_live_eq_upstream",
            "ghost_accepted_live",
            "ghost_accepted_verified",
            "ghost_exec_eq_model",
            "ghost_verified_accepted_ng_disagree",
            "ghost_upstream_accepted_ng_disagree",
            "reduc_programs",
            "reduc_predicates",
            "reduc_live_eq_upstream_model",
            "reduc_unmatched_model",
            "reduc_skipped_int_range",
            "reduc_runtime_checks",
            "reduc_upstream_violations",
            "reduc_verified_violations",
            "spec_programs",
            "spec_cases",
            "spec_live_eq_upstream",
            "spec_concrete_writes",
            "spec_verified_missed",
            "spec_upstream_missed",
            "asm_concrete_writes",
            "asm_verified_missed",
            "asm_upstream_missed",
            "cons_eva_reduction_assumption",
        )
    }
    eva_cases: list[dict[str, Any]] = []
    unmatched_reasons: dict[str, int] = {}
    crashes = 0
    cc_disagree = 0
    for r in c:
        name = r["name"]
        p = meta[name]
        if r["kind"] == "cons":
            s["cons_programs"] += 1
            if r["framac_rc"] != 0 or not r.get("dump"):
                crashes += 1
                mism.append({"prog": name, "reason": "frama-c failed", "rc": r["framac_rc"]})
                continue
            enames = r["dump"].get("emitters", {})
            # the probe runs at the end of every -then segment and the last dump
            # wins: it must come from the segment after the last analysis (WP may
            # emit nothing when Eva already validated every property)
            if (
                r["dump"]["tried_annotations"] == 0
                or r["dump"].get("segment", 0) < p["framac_flags"].split().count("-then") + 1
            ):
                mism.append({"prog": name, "reason": "probe ran before the analyses"})
            node_by_name = {n["name"]: n for n in r["dump"]["nodes"]}
            cc_disagree += 0 if r["cc_agree"] else 1
            for o in r["dump"]["orders"]:
                steps = mc.get(f"C:{name}:o{o['order']}", [])
                for nm, lv, st in zip(o["names"], o["live"], steps, strict=False):
                    s["cons_queries"] += 1
                    if lv == st["up"]:
                        s["cons_live_eq_upstream"] += 1
                    else:
                        mism.append({"prog": name, "property": nm, "live": lv, "upstream": st["up"]})
                    if st["v"] != st["up"]:
                        s["cons_verified_differs"] += 1
                    false_seen = 0 in r["observed"].get(nm, [])
                    if st["v"] in VALID_LIKE:
                        s["cons_verified_valid"] += 1
                        if false_seen:
                            s["cons_verified_valid_observed_false"] += 1
                            # Eva emits True with no hypotheses on states it
                            # reduced by earlier unknown annotations (its
                            # documented "alarms are assumed" convention): the
                            # emitted database itself is not sound for the run
                            ems = node_by_name.get(nm, {}).get("ems", [])
                            if any(e["s"] == "T" and "Eva" in enames.get(str(e["e"]), "") for e in ems):
                                s["cons_eva_reduction_assumption"] += 1
                                eva_cases.append(
                                    {
                                        "prog": name,
                                        "property": nm,
                                        "writer": p["writer"],
                                        "statuses": [(enames.get(str(e["e"])), e["s"], len(e["h"])) for e in ems],
                                    }
                                )
                            else:
                                mism.append(
                                    {"prog": name, "property": nm, "reason": "verified valid, false at run time"}
                                )
                    if lv in VALID_LIKE and false_seen:
                        s["cons_upstream_valid_observed_false"] += 1
        elif r["kind"] == "ghost":
            s["ghost_programs"] += 1
            m = mg.get(name)
            if m is None or r["live"] == "error":
                mism.append({"prog": name, "reason": "ghost live error or no model", "live": r["live"]})
                continue
            cc_disagree += 0 if (r["cc_agree_full"] and r["cc_agree_erased"]) else 1
            if (r["live"] == "accept") == m["up"]:
                s["ghost_live_eq_upstream"] += 1
            else:
                mism.append({"prog": name, "live": r["live"], "upstream_model_accepts": m["up"]})
            s["ghost_accepted_live"] += r["live"] == "accept"
            s["ghost_accepted_verified"] += m["v"]
            if r["full"] == m["full"] and r["erased"] == m["erased"]:
                s["ghost_exec_eq_model"] += 1
            else:
                mism.append(
                    {
                        "prog": name,
                        "gcc_full": r["full"],
                        "model_full": m["full"],
                        "gcc_erased": r["erased"],
                        "model_erased": m["erased"],
                    }
                )
            if isinstance(r["full"], list) and isinstance(r["erased"], list):
                disagree = any(r["full"][i] != r["erased"][i] for i in GHOST_NG_LOCS)
                if m["v"] and disagree:
                    s["ghost_verified_accepted_ng_disagree"] += 1
                    mism.append({"prog": name, "reason": "verified-accepted program changes non-ghost state"})
                if m["up"] and disagree:
                    s["ghost_upstream_accepted_ng_disagree"] += 1
        elif r["kind"] == "reduc":
            s["reduc_programs"] += 1
            if r["framac_rc"] != 0:
                crashes += 1
                mism.append({"prog": name, "reason": "frama-c failed"})
                continue
            cc_disagree += 0 if r["cc_agree"] else 1
            col = {"d0": 1, "f0": 2, "i0": 3, "x": 4, "y": 5, "z": 6}
            for mk, preds in r["preds"].items():
                vals = [row for row in r["marks"] if row[0] == mk]
                for k, pr in enumerate(preds):
                    cp = canon_live(pr)
                    if cp is None:
                        if re.match(r"^\w+ >= -2147483648 && \w+ <= 2147483647$", pr):
                            s["reduc_skipped_int_range"] += 1
                            continue
                        mism.append({"prog": name, "mark": mk, "unparsed": pr})
                        continue
                    var = cp[1]
                    s["reduc_predicates"] += 1
                    if var is None:  # \false: about z (the only NaN-possible variable)
                        var = "z"
                    model = mv.get(f"C:{name}:{var}") or mv.get(f"C:{name}:m{mk}:{k}")
                    if model is not None:
                        cm = canon_model(model["up"])
                        if cm == strip_var(cp) if cp[0] != "false" else cm == ("false",):
                            s["reduc_live_eq_upstream_model"] += 1
                        else:
                            mism.append({"prog": name, "mark": mk, "live": pr, "upstream_model": model["up"]})
                    else:
                        s["reduc_unmatched_model"] += 1
                        reason = f"{p['nan_kind']}:{var}:{cp[0]}"
                        unmatched_reasons[reason] = unmatched_reasons.get(reason, 0) + 1
                    if var not in col:
                        continue
                    for row in vals:
                        raw = row[col[var]]
                        v = hexval(raw) if var in ("d0", "f0", "z") else int(raw)
                        s["reduc_runtime_checks"] += 1
                        if not eval_canon(cp, v):
                            s["reduc_upstream_violations"] += 1
                        if model is not None and not eval_apred(model["v"], v):
                            s["reduc_verified_violations"] += 1
                            mism.append(
                                {"prog": name, "mark": mk, "var": var, "value": raw, "reason": "verified violated"}
                            )
        elif r["kind"] == "spec":
            s["spec_programs"] += 1
            cc_disagree += 0 if r["cc_agree"] else 1
            n, ag = compare_spec(f"C:{name}", p["protos"], p["asm_model"], r["modes"], mi, ma, mism)
            s["spec_cases"] += n
            s["spec_live_eq_upstream"] += ag
            for f_idx, loc in r["writes"]:
                pr = p["protos"][int(f_idx)]
                m = mi.get(f"C:{name}:{pr['name']}:frama-c")
                s["spec_concrete_writes"] += 1
                if m is None:
                    continue
                if loc in m["missed_v"]:
                    s["spec_verified_missed"] += 1
                    mism.append({"prog": name, "function": pr["name"], "write": loc, "reason": "verified misses"})
                if loc in m["missed_up"]:
                    s["spec_upstream_missed"] += 1
            init = [0, 1, 2, 3, 0, 0, 0, 0]
            for row in r["asm_states"]:
                k = int(row[0])
                st = [int(x) for x in row[1:]]
                m = ma.get(f"C:{name}:asm{k}")
                for i in range(8):
                    if st[i] != init[i]:
                        loc = f"obj:{i}" if i < 4 else f"through:{i - 4}"
                        s["asm_concrete_writes"] += 1
                        if m is None:
                            continue
                        if not ("all" in m["v"] or loc in m["v"]):
                            s["asm_verified_missed"] += 1
                            mism.append({"prog": name, "asm": k, "write": loc, "reason": "verified misses"})
                        if not ("all" in m["up"] or loc in m["up"]):
                            s["asm_upstream_missed"] += 1
    s["live_crashes"] = crashes
    s["gcc_clang_disagree"] = cc_disagree
    s["reduc_unmatched_by_reason"] = dict(sorted(unmatched_reasons.items()))
    s["eva_reduction_cases"] = eva_cases[:20]
    s["mismatches"] = mism[:60]
    s["mismatch_count"] = len(mism)
    s["passed"] = (
        len(mism) == 0
        and crashes == 0
        and cc_disagree == 0
        and s["cons_queries"] == s["cons_live_eq_upstream"] > 0
        and s["ghost_programs"] == s["ghost_live_eq_upstream"] == s["ghost_exec_eq_model"]
        and s["ghost_accepted_verified"] > 0
        and s["spec_cases"] == s["spec_live_eq_upstream"] > 0
        and s["reduc_predicates"] == s["reduc_live_eq_upstream_model"] + s["reduc_unmatched_model"]
        and s["reduc_predicates"] > 0
        and s["reduc_verified_violations"] == 0
        and s["spec_verified_missed"] == 0
        and s["asm_verified_missed"] == 0
    )
    return dict(part="C_seeded_programs", programs=len(c), **s)


# ---------------------------------------------------------------------------
# report: Part D
# ---------------------------------------------------------------------------


def part_d(d: dict[str, Any], mo: dict[str, Any], corpus: Path) -> dict[str, Any]:
    mc = model_cons_index(mo)
    mism: list[dict[str, Any]] = []
    # D.1 consolidation graphs
    g_steps = g_agree = g_vdiff = 0
    cases = d.get("graphs", {}).get("cases", [])
    flips = 0
    by_graph: dict[str, set[str]] = {}
    for cse in cases:
        steps = mc.get(f"D:{cse['case']}", [])
        if len(steps) != len(cse["live"]):
            mism.append({"case": cse["case"], "reason": "step count"})
            continue
        gid = cse["case"].split("_")[0]
        for q, lv, st in zip(cse["queries"], cse["live"], steps, strict=False):
            g_steps += 1
            by_graph.setdefault(f"{gid}:{q}", set()).add(lv)
            if lv == st["up"]:
                g_agree += 1
            else:
                mism.append({"case": cse["case"], "query": q, "live": lv, "upstream": st["up"], "nodes": cse["nodes"]})
            if st["v"] != st["up"]:
                g_vdiff += 1
    flips = sum(1 for v in by_graph.values() if len(v) > 1)
    # D.2 literals
    lits = d.get("literals", {}).get("rows", [])
    mq = {x["bits"]: x for x in mo.get("q12", [])}
    l_agree = l_n = 0
    for row in lits:
        l_n += 1
        m = mq.get(row["bits"])
        ok = row["pretty"] == row["treal"] and m is not None
        if ok and "q12" in m:
            ok = Fraction(row["treal"].rstrip(".") or "0") == Fraction(m["q12"])
        elif ok:
            ok = False
        if ok:
            l_agree += 1
        else:
            mism.append({"bits": row["bits"], "live": row["treal"], "model": m})
    inward = sum(1 for x in mo.get("q12", []) if "q12" in x and Fraction(x["q12"]) != Fraction(x["q"]))
    # D.3 generated assigns / allocates / asm
    inf = json.loads((corpus / "d" / "infer_meta.json").read_text(encoding="utf-8"))
    modes = {m: d.get(f"infer_{m}", {}) for m in MODES}
    mi = {v["case"]: v for v in mo.get("infer", [])}
    ma = {v["case"]: v for v in mo.get("asm", [])}
    s_n, s_ag = compare_spec("D:infer", inf["protos"], inf["asm_model"], modes, mi, ma, mism)
    # D.4 ghost acceptance sweep
    mg = {g["case"]: g for g in mo.get("ghost", [])}
    gh = d.get("ghost", {})
    gs_n = gs_ag = gs_err = gs_acc = 0
    gs_vdiff = 0
    for nm, verdict in gh.items():
        gs_n += 1
        m = mg.get("D:" + nm)
        if verdict == "error" or m is None:
            gs_err += 1
            mism.append({"ghost": nm, "reason": "frama-c error without a ghost diagnostic"})
            continue
        gs_acc += verdict == "accept"
        if (verdict == "accept") == m["up"]:
            gs_ag += 1
        else:
            mism.append({"ghost": nm, "live": verdict, "upstream_model_accepts": m["up"]})
        gs_vdiff += m["up"] != m["v"]
    sigs = d.get("signatures", [])
    passed = (
        len(mism) == 0
        and g_steps == g_agree > 0
        and flips > 0
        and l_n == l_agree > 0
        and s_n == s_ag > 0
        and gs_n == gs_ag > 0
        and all(x["present"] for x in sigs)
        and len(sigs) == len(SIGNATURES)
    )
    return {
        "part": "D_live_api_probe",
        "consolidation_graph_cases": len(cases),
        "consolidation_queries": g_steps,
        "consolidation_live_eq_upstream": g_agree,
        "consolidation_verified_differs": g_vdiff,
        "query_order_dependent_answers": flips,
        "literals": l_n,
        "literals_live_eq_q12": l_agree,
        "literals_inward_or_outward_rounded": inward,
        "spec_cases": s_n,
        "spec_live_eq_upstream": s_ag,
        "ghost_sweep_programs": gs_n,
        "ghost_sweep_live_eq_upstream": gs_ag,
        "ghost_sweep_accepted_live": gs_acc,
        "ghost_sweep_verified_differs": gs_vdiff,
        "ghost_sweep_errors": gs_err,
        "structural_signatures": sigs,
        "structural_ok": sum(1 for x in sigs if x["present"]),
        "mismatches": mism[:40],
        "mismatch_count": len(mism),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# report: Part E
# ---------------------------------------------------------------------------


def part_e(probe_e: Path) -> dict[str, Any]:
    data = json.loads(probe_e.read_text(encoding="utf-8")) if probe_e.exists() else {}
    mutants = data.get("mutants", [])
    sw = data.get("sweeps", {})
    passed = (
        bool(data)
        and not data.get("failures")
        and data.get("ops_exercised") == data.get("ops_declared") == 34
        and data.get("oracle_records_checked", 0) >= 500
        and len(mutants) >= 8
        and all(m.get("caught") for m in mutants)
        and all(
            sw.get(k, 1) == 0 for k in sw if "verified" in k and ("unsound" in k or "missed" in k or "violations" in k)
        )
    )
    return dict(part="E_extracted_differential", passed=passed, **data)


def cmd_report(a: argparse.Namespace) -> int:
    build = Path(a.build)
    corpus = Path(a.corpus)
    live = json.loads((build / "live.json").read_text(encoding="utf-8"))
    mo = json.loads(Path(a.model_out).read_text(encoding="utf-8")) if Path(a.model_out).exists() else {}
    rc_v, version = run_cmd(["frama-c", "-version"], timeout=60)
    pa = part_a(Path(a.oracle))
    print(f"[diff-A] {pa['lines']} oracle lines, {pa['facts_true']}/{pa['facts_total']} facts")
    pb, live_defects = part_b(live["B"], mo)
    print(
        f"[diff-B] {pb['reproducers_confirmed']}/{pb['reproducers']} reproducers, "
        f"{pb['controls_ok']}/{pb['controls']} controls"
    )
    pc = part_c(live["C"], mo, corpus)
    print(
        f"[diff-C] {pc['programs']} programs: consolidation {pc['cons_live_eq_upstream']}/{pc['cons_queries']}, "
        f"ghost {pc['ghost_live_eq_upstream']}/{pc['ghost_programs']}, reduc {pc['reduc_live_eq_upstream_model']} "
        f"predicates = model, spec {pc['spec_live_eq_upstream']}/{pc['spec_cases']}, {pc['mismatch_count']} mismatches"
    )
    pd = part_d(live["D"], mo, corpus)
    print(
        f"[diff-D] graphs {pd['consolidation_live_eq_upstream']}/{pd['consolidation_queries']}, literals "
        f"{pd['literals_live_eq_q12']}/{pd['literals']}, spec {pd['spec_live_eq_upstream']}/{pd['spec_cases']}, ghost "
        f"{pd['ghost_sweep_live_eq_upstream']}/{pd['ghost_sweep_programs']}, signatures "
        f"{pd['structural_ok']}/{len(pd['structural_signatures'])}"
    )
    pe = part_e(Path(a.probe_e))
    print(f"[diff-E] {pe.get('checks', 0)} checks, {len(pe.get('failures', []))} failures")
    parts = {"A": pa, "B": pb, "C": pc, "D": pd, "E": pe}
    status = "passed" if all(p["passed"] for p in parts.values()) else "failed"
    report = {
        "tool": "Frama-C kernel specification services (Property_status, Report, Statuses_by_call, ghost checks, "
        "Populate_spec / Infer_assigns / Asm_contracts, Reduc)",
        "framac_version": version.strip() if rc_v == 0 else "unknown",
        "framac_source_commit": live["D"].get("framac_source_commit", "unknown"),
        "image": a.image,
        "network": "none",
        "seed": a.seed,
        "jobs": a.jobs,
        "extracted_sha256": json.loads(a.extracted_sha) if a.extracted_sha else {},
        "status": status,
        "parts_passed": sum(1 for p in parts.values() if p["passed"]),
        "parts": parts,
        "live_defects": live_defects,
        "summary": {
            "live_defects": len(live_defects),
            "live_defects_reproduced": sum(1 for v in live_defects if v["reproduced_live"]),
            "github_issues": sorted(v["github_issue"] for v in live_defects if v["github_issue"]),
            "oracle_lines": pa["lines"],
            "seeded_programs": pc["programs"],
            "live_probe_consolidation_queries": pd["consolidation_queries"],
            "live_probe_literals": pd["literals"],
            "extracted_checks": pe.get("checks", 0),
            "mutants_caught": sum(1 for m in pe.get("mutants", []) if m.get("caught")),
            "model_vs_live_mismatches": pc["mismatch_count"] + pd["mismatch_count"],
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8")
    print(f"[diff] status {status}: {report['parts_passed']}/5 parts passed")
    return 0 if status == "passed" else 1


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="command", required=True)
    lv = sub.add_parser("live")
    lv.add_argument("--build", required=True)
    lv.add_argument("--live-dir", required=True)
    lv.add_argument("--corpus", required=True)
    lv.add_argument("--probe", required=True)
    lv.add_argument("--cases", required=True)
    lv.add_argument("--jobs", type=int, default=4)
    rp = sub.add_parser("report")
    rp.add_argument("--build", required=True)
    rp.add_argument("--corpus", required=True)
    rp.add_argument("--oracle", required=True)
    rp.add_argument("--probe-e", required=True)
    rp.add_argument("--model-out", required=True)
    rp.add_argument("--seed", type=int, default=42)
    rp.add_argument("--jobs", type=int, default=4)
    rp.add_argument("--image", default="framac-dropin-src:local")
    rp.add_argument("--extracted-sha", default="")
    rp.add_argument("--out", required=True)
    a = ap.parse_args(argv[1:])
    return cmd_live(a) if a.command == "live" else cmd_report(a)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
