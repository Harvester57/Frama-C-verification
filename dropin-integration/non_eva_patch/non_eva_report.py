#!/usr/bin/env python3
"""Replay and report builder for the non-Eva verified subsystem drop-in
(RTE, ACSL typing, CIL/CilTransform, and WP/Qed/Why3).

Runs offline inside framac-dropin-src:local:

    non_eva_report.py replay <repo root> <out.json>
    non_eva_report.py report <repo root> <run dir> <report.json>
"""

from __future__ import annotations

import csv
import io
import json
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any


def _run(cmd: list[str], cwd: Path, timeout: int = 30) -> tuple[int, str, bool]:
    try:
        proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return proc.returncode, proc.stdout + proc.stderr, False
    except subprocess.TimeoutExpired as exc:
        out = (exc.stdout or "") + (exc.stderr or "") if isinstance(exc.stdout, str) else ""
        return 124, out, True


def _read_csv(path: Path) -> list[dict[str, str]]:
    if not path.exists():
        return []
    return list(csv.DictReader(io.StringIO(path.read_text(encoding="utf-8")), delimiter="\t"))


def _statuses_by_kind(rows: list[dict[str, str]], cfile: str) -> list[dict[str, str]]:
    return [
        {
            "line": r.get("line", ""),
            "kind": r.get("property kind", ""),
            "status": r.get("status", ""),
            "property": r.get("property", ""),
        }
        for r in rows
        if (r.get("file") or "").endswith(cfile)
    ]


def _has_crash(code: int, out: str) -> bool:
    low = out.lower()
    return code == 125 or "unexpected error" in low or "assertion failed" in low or "z.overflow" in low


def _run_wp_tactic(tdir: Path, cfile: str, tmp: Path) -> tuple[int, str, list[dict[str, str]]]:
    work = tmp / tdir.name
    shutil.copytree(tdir, work)
    csv_out = work / "report.csv"
    code, out, _ = _run(
        [
            "frama-c",
            "-no-unicode",
            cfile,
            "-wp",
            "-wp-cache",
            "none",
            "-wp-prover",
            "script,alt-ergo",
            "-wp-session",
            "s",
            "-wp-timeout",
            "5",
            "-then",
            "-report-csv",
            str(csv_out),
        ],
        cwd=work,
        timeout=45,
    )
    return code, out, _statuses_by_kind(_read_csv(csv_out), cfile)


def cmd_replay(root: Path, out_path: Path) -> int:
    rdir = root / "dropin-integration" / "non_eva_patch" / "reproducers"
    cases: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)

        # ------------------------------------------------------------------
        # 1. RTE (Rte_core: #192-#197 + control)
        # ------------------------------------------------------------------
        # #192: typedef float_to_int alarm must be emitted
        c = rdir / "rte" / "192_f2i_typedef.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-rte", "-print"], c.parent)
        has_alarm = "rte: float_to_int" in out
        cases.append(
            {
                "id": "rte-192-f2i-typedef",
                "subsystem": "rte",
                "issue": 192,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "float_to_int_emitted" if has_alarm else "float_to_int_missing",
                "sound": (code == 0) and has_alarm,
            }
        )

        # #193: enum float_to_int alarm must be emitted
        c = rdir / "rte" / "193_f2i_enum.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-rte", "-print"], c.parent)
        has_alarm = "rte: float_to_int" in out
        cases.append(
            {
                "id": "rte-193-f2i-enum",
                "subsystem": "rte",
                "issue": 193,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "float_to_int_emitted" if has_alarm else "float_to_int_missing",
                "sound": (code == 0) and has_alarm,
            }
        )

        # #194: Float_to_int upper-bound predicate must use rounded float (WP must NOT prove it)
        c = rdir / "rte" / "194_f2i_rounded_pred.c"
        csv_p = tmp / "194.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-rte",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        f2i_statuses = [p["status"] for p in props if p["kind"] == "float_to_int" and "2147483648" in p["property"]]
        proved_f2i = any(s in ("Valid", "Partially proven") for s in f2i_statuses)
        cases.append(
            {
                "id": "rte-194-f2i-rounded-pred",
                "subsystem": "rte",
                "issue": 194,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(f2i_statuses) if f2i_statuses else "none",
                "sound": (code == 0) and (not proved_f2i) and bool(f2i_statuses),
            }
        )

        # #195: zero-length array s.a[i] must emit mem_access validity alarm
        c = rdir / "rte" / "195_zero_len_array.c"
        code, out, to = _run(["frama-c", "-no-unicode", "-machdep", "gcc_x86_64", str(c), "-rte", "-print"], c.parent)
        has_mem = "rte: mem_access" in out
        cases.append(
            {
                "id": "rte-195-zero-len-array",
                "subsystem": "rte",
                "issue": 195,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "mem_access_emitted" if has_mem else "mem_access_missing",
                "sound": (code == 0) and has_mem,
            }
        )

        # #196: 2147483647 << 0 must NOT be tagged guaranteed RTE (Invalid)
        c = rdir / "rte" / "196_shift_max_valid.c"
        csv_p = tmp / "196.csv"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-rte", "-then", "-report-csv", str(csv_p)], c.parent)
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        inv = [p for p in props if "Invalid" in p["status"]]
        cases.append(
            {
                "id": "rte-196-shift-max-valid",
                "subsystem": "rte",
                "issue": 196,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "false_invalid" if inv else "valid_no_false_rte",
                "sound": (code == 0) and (not inv),
            }
        )

        # #197: 1LL << 0x7fffffffffffffffLL must NOT crash with Z.Overflow
        c = rdir / "rte" / "197_shift_huge_crash.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-rte"], c.parent)
        crashed = _has_crash(code, out) or code != 0
        cases.append(
            {
                "id": "rte-197-shift-huge-crash",
                "subsystem": "rte",
                "issue": 197,
                "role": "defect",
                "exit": code,
                "crash": crashed,
                "timeout": to,
                "observed": "crash_z_overflow" if crashed else "no_crash",
                "sound": not crashed,
            }
        )

        # Control: safe typedef float_to_int and safe shift proved Valid by WP+RTE
        c = rdir / "rte" / "ctl_rte_valid.c"
        csv_p = tmp / "ctl_rte.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-rte",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        all_valid = bool(props) and all(p["status"] == "Valid" for p in props)
        cases.append(
            {
                "id": "ctl-rte-valid",
                "subsystem": "rte",
                "issue": None,
                "role": "control",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": f"{sum(1 for p in props if p['status'] == 'Valid')}/{len(props)}_valid",
                "sound": (code == 0) and all_valid,
            }
        )

        # ------------------------------------------------------------------
        # 2. ACSL Typing & Kernel Logic (AcslTyping_core: #236-#240, #298 + control)
        # ------------------------------------------------------------------
        # #236: numeric_coerce inexact float literal 0.1 must NOT prove division_by_zero Valid
        c = rdir / "acsl" / "236_numeric_coerce_real.c"
        csv_p = tmp / "236.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-rte",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        div_st = [p["status"] for p in props if p["kind"] == "division_by_zero"]
        cases.append(
            {
                "id": "acsl-236-numeric-coerce-real",
                "subsystem": "acsl_typing",
                "issue": 236,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(div_st) if div_st else "none",
                "sound": (code == 0) and bool(div_st) and all(s not in ("Valid", "Partially proven") for s in div_st),
            }
        )

        # #237: pxor(\true, x==x) must NOT prove Valid
        c = rdir / "acsl" / "237_pxor_true.c"
        csv_p = tmp / "237.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st237 = [p["status"] for p in props if "assert" in p["kind"].lower()]
        cases.append(
            {
                "id": "acsl-237-pxor-true",
                "subsystem": "acsl_typing",
                "issue": 237,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st237),
                "sound": (code == 0) and bool(st237) and all(s != "Valid" for s in st237),
            }
        )

        # #238 (div/mod): loop unroll (-7/2 + 13) == 10 unrolls 10-iter loop so s == 45 is Valid
        c = rdir / "acsl" / "238_constfold_div_mod.c"
        csv_p = tmp / "238a.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-eva",
                "-eva-auto-loop-unroll",
                "0",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st238a = [p["status"] for p in props if "assert" in p["kind"].lower()]
        cases.append(
            {
                "id": "acsl-238-constfold-div-mod",
                "subsystem": "acsl_typing",
                "issue": 238,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st238a),
                "sound": (code == 0) and st238a == ["Valid"],
            }
        )

        # #238 (div0 crash): loop unroll 1/0 must NOT crash with Division_by_zero
        c = rdir / "acsl" / "238_constfold_div0.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-eva", "-eva-auto-loop-unroll", "0"], c.parent)
        crashed = _has_crash(code, out) or code != 0
        cases.append(
            {
                "id": "acsl-238-constfold-div0",
                "subsystem": "acsl_typing",
                "issue": 238,
                "role": "defect",
                "exit": code,
                "crash": crashed,
                "timeout": to,
                "observed": "crash_div0" if crashed else "no_crash",
                "sound": not crashed,
            }
        )

        # #239: is_same_behavior must preserve frees p;
        c = rdir / "acsl" / "239_same_behavior_alloc.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-print"], c.parent)
        has_frees = "frees p;" in out
        cases.append(
            {
                "id": "acsl-239-same-behavior-alloc",
                "subsystem": "acsl_typing",
                "issue": 239,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "frees_preserved" if has_frees else "frees_dropped",
                "sound": (code == 0) and has_frees,
            }
        )

        # #240: (_Bool)2 == 2 must NOT prove Valid
        c = rdir / "acsl" / "240_numeric_coerce_bool.c"
        csv_p = tmp / "240.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st240 = [p["status"] for p in props if "assert" in p["kind"].lower()]
        cases.append(
            {
                "id": "acsl-240-numeric-coerce-bool",
                "subsystem": "acsl_typing",
                "issue": 240,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st240),
                "sound": (code == 0) and bool(st240) and all(s != "Valid" for s in st240),
            }
        )

        # #298: cyclic list unification must terminate with user error, not hang
        c = rdir / "acsl" / "298_unify_occurs_hang.c"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-print"], c.parent, timeout=10)
        cases.append(
            {
                "id": "acsl-298-unify-occurs-hang",
                "subsystem": "acsl_typing",
                "issue": 298,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": "timeout_hang"
                if to
                else ("cyclic_rejected" if "cyclic" in out.lower() else f"exit_{code}"),
                "sound": (not to) and (not _has_crash(code, out)) and (code != 0),
            }
        )

        # Control: valid ACSL logic
        c = rdir / "acsl" / "ctl_acsl_valid.c"
        csv_p = tmp / "ctl_acsl.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=45,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st_ctl = [p["status"] for p in props if "assert" in p["kind"].lower()]
        cases.append(
            {
                "id": "ctl-acsl-valid",
                "subsystem": "acsl_typing",
                "issue": None,
                "role": "control",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st_ctl),
                "sound": (code == 0) and len(st_ctl) == 3 and all(s == "Valid" for s in st_ctl),
            }
        )

        # ------------------------------------------------------------------
        # 3. CIL Front End & Transforms (Cil_core + CilTransform_core)
        # ------------------------------------------------------------------
        # #199: -constfold must NOT erase signed UB alarms (6 alarms expected)
        c = rdir / "cil" / "199_constfold_overflow.c"
        csv_p = tmp / "199.csv"
        code, out, to = _run(
            ["frama-c", "-no-unicode", str(c), "-constfold", "-eva", "-then", "-report-csv", str(csv_p)], c.parent
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        eva_alarm_kinds = {"signed_overflow", "division_by_zero", "shift", "index_bound", "mem_access"}
        alarms199 = [p for p in props if p["kind"] in eva_alarm_kinds]
        cases.append(
            {
                "id": "cil-199-constfold-overflow",
                "subsystem": "cil",
                "issue": 199,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": f"alarms={len(alarms199)}",
                "sound": (code == 0) and len(alarms199) >= 6,
            }
        )

        # #200: -constfold must NOT absorb UB in 0*(y/0), 0<<(y-1), 0&(y%0)
        c = rdir / "cil" / "200_constfold_absorb_ub.c"
        csv_p = tmp / "200.csv"
        code, out, to = _run(
            ["frama-c", "-no-unicode", str(c), "-constfold", "-eva", "-then", "-report-csv", str(csv_p)], c.parent
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        alarms200 = [p for p in props if p["kind"] in eva_alarm_kinds]
        cases.append(
            {
                "id": "cil-200-constfold-absorb-ub",
                "subsystem": "cil",
                "issue": 200,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": f"alarms={len(alarms200)}",
                "sound": (code == 0) and len(alarms200) >= 3,
            }
        )

        # #201: single rounding int->float under -constfold (x == 18014400656965632LL)
        c = rdir / "cil" / "201_int_to_float_round.c"
        csv_p = tmp / "201.csv"
        code, out, to = _run(
            ["frama-c", "-no-unicode", str(c), "-constfold", "-eva", "-then", "-report-csv", str(csv_p)], c.parent
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st201 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-201-int-to-float-round",
                "subsystem": "cil",
                "issue": 201,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st201),
                "sound": (code == 0) and st201 == ["Valid"],
            }
        )

        # #202: single rounding hex float literal (gt == 1)
        c = rdir / "cil" / "202_hexfloat_single.c"
        csv_p = tmp / "202.csv"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-eva", "-then", "-report-csv", str(csv_p)], c.parent)
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st202 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-202-hexfloat-single",
                "subsystem": "cil",
                "issue": 202,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st202),
                "sound": (code == 0) and st202 == ["Valid"],
            }
        )

        # #210: -keep-logical-operators -constfold must normalize &&/|| to 0/1
        c = rdir / "cil" / "210_constfold_logical.c"
        csv_p = tmp / "210.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-keep-logical-operators",
                "-constfold",
                "-eva",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st210 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-210-constfold-logical",
                "subsystem": "cil",
                "issue": 210,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st210),
                "sound": (code == 0) and st210 == ["Valid"],
            }
        )

        # #210 regression: direct API probe Cil.constFoldBinOp on LAnd/LOr
        # (2 && 3 == 1, x && 1 -> x != 0, (x == 1) && 0 stays LAnd,
        #  (x == 1) && 1 / 0 || (x == 1) avoid redundant != 0, div LHS UB preserved)
        pb210_dir = tmp / "neprobe210"
        pb210_dir.mkdir()
        shutil.copy(rdir / "cil_constfold_logical_probe.ml", pb210_dir / "cil_constfold_logical_probe.ml")
        (pb210_dir / "d.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
        c_b210, o_b210, _ = _run(
            [
                "ocamlfind",
                "ocamlopt",
                "-package",
                "frama-c.kernel",
                "-shared",
                "cil_constfold_logical_probe.ml",
                "-o",
                "cil_constfold_logical_probe.cmxs",
            ],
            pb210_dir,
        )
        p210_out = pb210_dir / "probe210.jsonl"
        if c_b210 == 0:
            env210 = dict(**__import__("os").environ, NEPROBE_LAND_OUT=str(p210_out))
            proc210 = subprocess.run(
                [
                    "frama-c",
                    "-load-module",
                    str(pb210_dir / "cil_constfold_logical_probe.cmxs"),
                    str(pb210_dir / "d.c"),
                ],
                cwd=pb210_dir,
                env=env210,
                capture_output=True,
                text=True,
                timeout=30,
            )
            p210_data = (
                json.loads(p210_out.read_text(encoding="utf-8").strip())
                if p210_out.exists()
                else {"observed": "missing", "sound": False}
            )
            cases.append(
                {
                    "id": "cil-210-constfold-land-zero-api",
                    "subsystem": "cil",
                    "issue": 210,
                    "role": "defect",
                    "exit": proc210.returncode,
                    "crash": _has_crash(proc210.returncode, proc210.stdout + proc210.stderr),
                    "timeout": False,
                    "observed": p210_data["observed"],
                    "sound": bool(p210_data["sound"]),
                }
            )
        else:
            cases.append(
                {
                    "id": "cil-210-constfold-land-zero-api",
                    "subsystem": "cil",
                    "issue": 210,
                    "role": "defect",
                    "exit": c_b210,
                    "crash": True,
                    "timeout": False,
                    "observed": f"probe_build_failed: {o_b210[:120]}",
                    "sound": False,
                }
            )

        # #211: direct API probe Cil.constFold CastE(IBool, 256) == 1
        pb_dir = tmp / "neprobe"
        pb_dir.mkdir()
        shutil.copy(rdir / "non_eva_probe.ml", pb_dir / "non_eva_probe.ml")
        (pb_dir / "d.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
        c_b, o_b, _ = _run(
            [
                "ocamlfind",
                "ocamlopt",
                "-package",
                "frama-c.kernel",
                "-shared",
                "non_eva_probe.ml",
                "-o",
                "non_eva_probe.cmxs",
            ],
            pb_dir,
        )
        p_out = pb_dir / "probe.jsonl"
        if c_b == 0:
            env = dict(**__import__("os").environ, NEPROBE_OUT=str(p_out))
            proc = subprocess.run(
                ["frama-c", "-load-module", str(pb_dir / "non_eva_probe.cmxs"), str(pb_dir / "d.c")],
                cwd=pb_dir,
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            p_data = (
                json.loads(p_out.read_text(encoding="utf-8").strip())
                if p_out.exists()
                else {"observed": "missing", "sound": False}
            )
            cases.append(
                {
                    "id": "cil-211-constfold-bool-cast",
                    "subsystem": "cil",
                    "issue": 211,
                    "role": "defect",
                    "exit": proc.returncode,
                    "crash": _has_crash(proc.returncode, proc.stdout + proc.stderr),
                    "timeout": False,
                    "observed": p_data["observed"],
                    "sound": bool(p_data["sound"]),
                }
            )
        else:
            cases.append(
                {
                    "id": "cil-211-constfold-bool-cast",
                    "subsystem": "cil",
                    "issue": 211,
                    "role": "defect",
                    "exit": c_b,
                    "crash": True,
                    "timeout": False,
                    "observed": f"probe_build_failed: {o_b[:120]}",
                    "sound": False,
                }
            )

        # #243: cabs2cil conditional assignment tresult conversion
        c = rdir / "cil" / "243_cond_assign_tresult.c"
        csv_p = tmp / "243.csv"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-eva", "-then", "-report-csv", str(csv_p)], c.parent)
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st243 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-243-cond-assign-tresult",
                "subsystem": "cil_transform",
                "issue": 243,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st243),
                "sound": (code == 0) and st243 == ["Valid"],
            }
        )

        # #244: cabs2cil _Bool return collapse
        c = rdir / "cil" / "244_bool_call_collapse.c"
        csv_p = tmp / "244.csv"
        code, out, to = _run(["frama-c", "-no-unicode", str(c), "-eva", "-then", "-report-csv", str(csv_p)], c.parent)
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st244 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-244-bool-call-collapse",
                "subsystem": "cil_transform",
                "issue": 244,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st244),
                "sound": (code == 0) and st244 == ["Valid"],
            }
        )

        # #245: -simplify-cfg switch with case 1: default:
        c = rdir / "cil" / "245_simplify_cfg_default.c"
        csv_p = tmp / "245.csv"
        code, out, to = _run(
            ["frama-c", "-no-unicode", str(c), "-simplify-cfg", "-eva", "-then", "-report-csv", str(csv_p)], c.parent
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st245 = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "cil-245-simplify-cfg-default",
                "subsystem": "cil_transform",
                "issue": 245,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st245),
                "sound": (code == 0) and st245 == ["Valid"],
            }
        )

        # Control: safe CIL constfold + simplify-cfg
        c = rdir / "cil" / "ctl_cil_valid.c"
        csv_p = tmp / "ctl_cil.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-constfold",
                "-simplify-cfg",
                "-eva",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st_cc = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        cases.append(
            {
                "id": "ctl-cil-valid",
                "subsystem": "cil",
                "issue": None,
                "role": "control",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st_cc),
                "sound": (code == 0) and st_cc == ["Valid"],
            }
        )

        # Control / regression: (x == 1) && 0 must stay 0 (not (x == 1) != 0)
        # and (x == 1) && 1 / 0 || (x == 1) must not emit redundant != 0 wrapping
        c = rdir / "cil" / "ctl_cil_land_zero.c"
        csv_p = tmp / "ctl_cil_land_zero.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-keep-logical-operators",
                "-constfold",
                "-print",
                "-eva",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st_lz = [p["status"] for p in props if "user assertion" in p["kind"].lower()]
        has_extra_ne = "!= 0" in out
        cases.append(
            {
                "id": "ctl-cil-land-zero",
                "subsystem": "cil",
                "issue": None,
                "role": "control",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": f"{','.join(st_lz)};extra_ne={has_extra_ne}",
                "sound": (code == 0) and st_lz == ["Valid"] and (not has_extra_ne),
            }
        )

        # ------------------------------------------------------------------
        # 4. WP / Qed / Why3 (WpQed_core + WpVc_core + WpRegionWhy3_core)
        # ------------------------------------------------------------------
        # #162: Cfloat -0.0 must NOT prove \is_plus_infinity(1.0f / (-0.0f)) Valid
        c = rdir / "wp" / "162_cfloat_neg_zero.c"
        csv_p = tmp / "162.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo,z3",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=60,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st162 = [p["status"] for p in props if "is_plus_infinity" in p["property"]]
        cases.append(
            {
                "id": "wp-162-cfloat-neg-zero",
                "subsystem": "wp_qed",
                "issue": 162,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st162),
                "sound": (code == 0) and bool(st162) and all(s != "Valid" for s in st162),
            }
        )

        # #165: cfloat.mlw sign on NaN must NOT prove \sign(x) == \Positive || \sign(x) == \Negative Valid
        c = rdir / "wp" / "165_cfloat_sign_nan.c"
        csv_p = tmp / "165.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo,z3",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=60,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st165 = [p["status"] for p in props if p["kind"] == "user assertion"]
        cases.append(
            {
                "id": "wp-165-cfloat-sign-nan",
                "subsystem": "wp_qed",
                "issue": 165,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st165),
                "sound": (code == 0) and bool(st165) and all(s != "Valid" for s in st165),
            }
        )

        # #221: 64-bit unsigned switch case must NOT crash with Z.Overflow
        c = rdir / "wp" / "221_switch_u64_crash.c"
        csv_p = tmp / "221.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-prover",
                "qed,alt-ergo",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=60,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st221 = [p["status"] for p in props]
        crashed = _has_crash(code, out) or code != 0
        cases.append(
            {
                "id": "wp-221-switch-u64-crash",
                "subsystem": "wp_vc",
                "issue": 221,
                "role": "defect",
                "exit": code,
                "crash": crashed,
                "timeout": to,
                "observed": "crash_z_overflow" if crashed else ",".join(st221),
                "sound": (not crashed) and bool(st221) and all(s == "Valid" for s in st221),
            }
        )

        # #231, #232, #233, #235: WP interactive tactic soundness (lemma goals parsed from WP stdout)
        for cid, iss, folder, cfile in (
            ("wp-231-tac-compute-ite", 231, "tac_compute_if_split", "b1.c"),
            ("wp-232-tac-split-xor", 232, "tac_split_xor", "x1.c"),
            ("wp-233-tac-cnf-xor", 233, "tac_cnf_xor", "nf1.c"),
            ("wp-235-tac-lemma-circular", 235, "tac_lemma_circular", "lm.c"),
        ):
            code, out, _props = _run_wp_tactic(rdir / "wp" / "tactics" / folder, cfile, tmp)
            m = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", out)
            if m:
                proved, total = int(m.group(1)), int(m.group(2))
                obs = f"proved_{proved}/{total}"
                sound = (code == 0) and (total >= 1) and (proved == 0)
            else:
                obs = f"no_wp_summary_exit_{code}"
                sound = False
            cases.append(
                {
                    "id": cid,
                    "subsystem": "wp_vc",
                    "issue": iss,
                    "role": "defect",
                    "exit": code,
                    "crash": _has_crash(code, out),
                    "timeout": False,
                    "observed": obs,
                    "sound": sound,
                }
            )

        # #282: membytes memcpy must NOT prove t[2] == 5 after assigns t[2..3]
        c = rdir / "wp" / "282_membytes_memcpy.c"
        csv_p = tmp / "282.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-model",
                "bytes+raw",
                "-wp-fct",
                "f",
                "-wp-prover",
                "qed,alt-ergo,z3",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=60,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st282 = [p["status"] for p in props if "assert" in p["kind"].lower()]
        cases.append(
            {
                "id": "wp-282-membytes-memcpy",
                "subsystem": "wp_region_why3",
                "issue": 282,
                "role": "defect",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": ",".join(st282),
                "sound": (code == 0) and bool(st282) and all(s != "Valid" for s in st282),
            }
        )

        # Control: valid WP float, switch, and membytes frame
        c = rdir / "wp" / "ctl_wp_valid.c"
        csv_p = tmp / "ctl_wp.csv"
        code, out, to = _run(
            [
                "frama-c",
                "-no-unicode",
                str(c),
                "-wp",
                "-wp-cache",
                "none",
                "-wp-model",
                "bytes+raw",
                "-wp-prover",
                "qed,alt-ergo,z3",
                "-wp-timeout",
                "5",
                "-then",
                "-report-csv",
                str(csv_p),
            ],
            c.parent,
            timeout=60,
        )
        props = _statuses_by_kind(_read_csv(csv_p), c.name)
        st_cw = [p["status"] for p in props if p["kind"] in ("postcondition", "user assertion")]
        cases.append(
            {
                "id": "ctl-wp-valid",
                "subsystem": "wp",
                "issue": None,
                "role": "control",
                "exit": code,
                "crash": _has_crash(code, out),
                "timeout": to,
                "observed": f"{sum(1 for s in st_cw if s in ('Valid', 'Considered valid'))}/{len(st_cw)}_valid",
                "sound": (code == 0) and bool(st_cw) and all(s in ("Valid", "Considered valid") for s in st_cw),
            }
        )

    payload = {"cases": cases}
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[non-eva-replay] {len(cases)} cases written to {out_path.name}")
    return 0


def _read_tgz(path: Path) -> dict[str, bytes]:
    files: dict[str, bytes] = {}
    if not path.exists():
        return files
    with tarfile.open(path, "r:gz") as tf:
        for m in tf.getmembers():
            if m.isfile() and (m.name.endswith(".res.log") or m.name.endswith(".err.log")):
                fh = tf.extractfile(m)
                if fh is not None:
                    files[m.name] = fh.read()
    return files


def _test_key(name: str) -> tuple[str, str]:
    parts = name.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite = "/".join(parts[2:i])
    case = parts[-1].rsplit(".", 2)[0]
    if parts[i] != "result":
        case = f"{parts[i]}/{case}"
    return suite, case


def cmd_report(root: Path, run: Path, out_path: Path) -> int:
    nat, ver = run / "native", run / "verified"
    rn = json.loads((nat / "replay.json").read_text(encoding="utf-8"))
    rv = json.loads((ver / "replay.json").read_text(encoding="utf-8"))
    rv_map = {c["id"]: c for c in rv["cases"]}

    merged = []
    defect_fixed_issues: set[int] = set()
    defect_all_issues: set[int] = set()
    defect_unsound_verified: list[str] = []
    control_regressions: list[str] = []

    for cn in rn["cases"]:
        cv = rv_map[cn["id"]]
        if cn["role"] == "defect" and cn["issue"] is not None:
            defect_all_issues.add(cn["issue"])
        verdict = (
            "fixed"
            if cn["role"] == "defect" and (not cn["sound"]) and cv["sound"]
            else "control_ok"
            if cn["role"] == "control" and cn["sound"] and cv["sound"]
            else "regressed"
            if not cv["sound"]
            else "already_sound_native"
        )
        if verdict == "fixed" and cn["issue"] is not None:
            defect_fixed_issues.add(cn["issue"])
        if cn["role"] == "defect" and not cv["sound"]:
            defect_unsound_verified.append(cn["id"])
        if cn["role"] == "control" and not cv["sound"]:
            control_regressions.append(cn["id"])
        merged.append(
            {
                "id": cn["id"],
                "subsystem": cn["subsystem"],
                "issue": cn["issue"],
                "role": cn["role"],
                "native": {k: cn[k] for k in ("exit", "crash", "timeout", "observed", "sound")},
                "verified": {k: cv[k] for k in ("exit", "crash", "timeout", "observed", "sound")},
                "verdict": verdict,
            }
        )

    # Compare upstream ptests suites (RTE + WP)
    cls_path = root / "dropin-integration" / "non_eva_patch" / "ptests_classification.json"
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution  # the allowlist of this layer's stack, generated from the ablation records (tools/ledger/attribution.py)

    classification: dict[str, dict[str, str]] = attribution.allowlist(root, "non_eva_patch")
    nt, vt = _read_tgz(nat / "native-results.tgz"), _read_tgz(ver / "verified-results.tgz")
    by_case: dict[tuple[str, str], dict[str, bool]] = {}
    for k in set(nt) | set(vt):
        sk = _test_key(k)
        by_case.setdefault(sk, {})[k] = nt.get(k) == vt.get(k)

    suites_out: dict[str, dict[str, Any]] = {}
    unexpected: list[str] = []
    cats: dict[str, list[dict[str, str]]] = {"soundness_fix": [], "precision": []}
    for (suite, case), fmap in sorted(by_case.items()):
        s = suites_out.setdefault(suite, {"test_cases": 0, "identical": 0, "differing": []})
        s["test_cases"] += 1
        if all(fmap.values()):
            s["identical"] += 1
        else:
            s["differing"].append(case)
            full = f"{suite}/{case}"
            meta = classification.get(full)
            if meta and meta.get("category") in cats:
                cats[meta["category"]].append({"test": full, "reason": meta.get("reason", "")})
            else:
                unexpected.append(full)

    patch_text = (root / "dropin-integration" / "non_eva_patch" / "verified-non-eva.patch").read_text(encoding="utf-8")
    patch_files = sorted(set(re.findall(r"^diff --git a/(\S+) b/\S+$", patch_text, flags=re.MULTILINE)))

    report = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text(encoding="utf-8").strip(),
            "verified_version": (ver / "version.txt").read_text(encoding="utf-8").strip(),
            "commit": (nat / "commit.txt").read_text(encoding="utf-8").strip(),
            "rebuild_and_install_seconds": float((run / "build_seconds.txt").read_text(encoding="utf-8").strip()),
        },
        "patch": {
            "files": patch_files,
            "file_count": len(patch_files),
            "stat": (run / "patch_stat.txt").read_text(encoding="utf-8").splitlines(),
        },
        "reproducers": merged,
        "upstream_tests": {
            "suites": suites_out,
            "categories": cats,
            "unexpected_regressions": unexpected,
        },
        "summary": {
            "total_cases": len(merged),
            "defect_cases": sum(1 for c in merged if c["role"] == "defect"),
            "control_cases": sum(1 for c in merged if c["role"] == "control"),
            "defect_issues_total": len(defect_all_issues),
            "defect_issues_fixed": sorted(defect_fixed_issues),
            "defect_issues_fixed_count": len(defect_fixed_issues),
            "defect_unsound_verified": defect_unsound_verified,
            "control_regressions": control_regressions,
            "upstream_tests": sum(s["test_cases"] for s in suites_out.values()),
            "upstream_tests_identical": sum(s["identical"] for s in suites_out.values()),
            "upstream_tests_soundness_fix": len(cats["soundness_fix"]),
            "upstream_tests_precision": len(cats["precision"]),
            "unexpected_regressions": len(unexpected),
        },
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report["summary"], indent=2))
    ok = (not defect_unsound_verified) and (not control_regressions) and (not unexpected)
    return 0 if ok else 1


def main() -> int:
    cmd = sys.argv[1]
    if cmd == "replay":
        return cmd_replay(Path(sys.argv[2]), Path(sys.argv[3]))
    if cmd == "report":
        return cmd_report(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
    raise SystemExit(f"unknown command: {cmd}")


if __name__ == "__main__":
    raise SystemExit(main())
