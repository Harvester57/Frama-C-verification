#!/usr/bin/env python3
"""Offline runner for the fc-certc showcase, real-world corpus, and adversarial suite.

Runs all 5 certified flagship C99 modules and 3 pinned real-world open-source C
modules (TweetNaCl, musl string, OSCS PowerWindow) through fc-certc, checks
4-way bit-exact oracle parity (gcc -O0, gcc -O2,
gcc -O1 -fsanitize=address,undefined, clang -O2), measures CompCert vs gcc -O2 /
clang -O2 execution speed, collects CertifiedEvaChecker TCB-reduction metrics,
verifies realworld/SOURCES.json SHA-256 provenance, runs all 16 adversarial
rejection cases, and writes reports/certc_report.json.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

SHOWCASE_MODULES: list[dict[str, Any]] = [
    {
        "id": "01_chacha20_crypto",
        "source": "01_chacha20_crypto/chacha20.c",
        "description": "RFC 8439 ChaCha20 block and quarter-round cryptographic core",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "02_tlv_packet_parser",
        "source": "02_tlv_packet_parser/tlv_parser.c",
        "description": "Binary TLV network packet parser with bounds and endian decoding",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "03_flight_pid_controller",
        "source": "03_flight_pid_controller/flight_pid.c",
        "description": "IEEE-754 flight/PID control loop with typedef float-to-int casts",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "04_ring_buffer_pool",
        "source": "04_ring_buffer_pool/ring_buffer.c",
        "description": "Bounded ring buffer / fixed-pool allocator with Eva + WP contracts",
        "wp": True,
        "slevel": 64,
    },
    {
        "id": "05_c99_mem_primitives",
        "source": "05_c99_mem_primitives/mem_primitives.c",
        "description": "Verified C99 memset/memmove/memcmp/strnlen routines with Eva + WP",
        "wp": True,
        "slevel": 64,
    },
]

REALWORLD_MODULES: list[dict[str, Any]] = [
    {
        "id": "06_tweetnacl_core",
        "source": "realworld/06_tweetnacl_core/tweetnacl_harness.c",
        "description": "Verbatim TweetNaCl 20140427 Salsa20/HSalsa20/XSalsa20 stream core + constant-time verify",
        "upstream": "TweetNaCl 20140427",
        "wp": False,
        "slevel": 256,
    },
    {
        "id": "07_musl_string",
        "source": "realworld/07_musl_string/musl_string_harness.c",
        "description": "Verbatim musl libc 1.2.5 memcmp, strcmp, and strncmp routines",
        "upstream": "musl 1.2.5",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "08_oscs_powerwindow",
        "source": "realworld/08_oscs_powerwindow/powerwindow_harness.c",
        "description": "Verbatim OSCS TACLeBench automotive PowerWindow debounce controller + wcclib_memset",
        "upstream": "OSCS 774c7f6f9cb6",
        "wp": False,
        "slevel": 64,
    },
]

ADVERSARIAL_CASES: list[dict[str, Any]] = [
    {
        "id": "ub_01_signed_overflow",
        "source": "adversarial/ub_01_signed_overflow.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_02_shift_oob",
        "source": "adversarial/ub_02_shift_oob.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_03_array_oob",
        "source": "adversarial/ub_03_array_oob.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_04_uninit_read",
        "source": "adversarial/ub_04_uninit_read.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_05_typedef_float_to_int_192",
        "source": "adversarial/ub_05_typedef_float_to_int_192.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_06_invalid_acsl_contract",
        "source": "adversarial/ub_06_invalid_acsl_contract.c",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": True,
    },
    {
        "id": "bridge_01_machdep_char_signedness",
        "source": "adversarial/bridge_01_machdep_char_signedness.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "aarch64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_02_packed_bitfield",
        "source": "adversarial/bridge_02_packed_bitfield.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "BitfieldUnsupported",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_03_dropped_volatile",
        "source": "adversarial/bridge_03_dropped_volatile.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "VolatileMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_04_eval_order_side_effect",
        "source": "adversarial/bridge_04_eval_order_side_effect.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "EvalOrderSideEffectHazard",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_05_inline_asm",
        "source": "adversarial/bridge_05_inline_asm.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "UnsupportedAsmOrGnuExt",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_06_float_literal_mismatch",
        "source": "adversarial/bridge_06_float_literal_mismatch.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "FloatLiteralMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_07_signed_unsigned_mismatch",
        "source": "adversarial/bridge_07_signed_unsigned_mismatch.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_08_extra_compcert_global",
        "source": "adversarial/bridge_08_extra_compcert_global.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_09_extra_compcert_func",
        "source": "adversarial/bridge_09_extra_compcert_func.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_10_extra_compcert_struct",
        "source": "adversarial/bridge_10_extra_compcert_struct.c",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
]

ORACLES: list[tuple[str, list[str]]] = [
    ("gcc_O0", ["gcc", "-std=c99", "-O0"]),
    ("gcc_O2", ["gcc", "-std=c99", "-O2"]),
    (
        "gcc_asan_ubsan",
        ["gcc", "-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"],
    ),
    ("clang_O2", ["clang", "-std=c99", "-O2"]),
]


def run_timed(binary: pathlib.Path, repeats: int = 3) -> tuple[int, str, float]:
    times_ms: list[float] = []
    rc = 0
    stdout = ""
    for _ in range(repeats):
        t0 = time.perf_counter()
        res = subprocess.run([str(binary)], capture_output=True, text=True, timeout=60, check=False)
        t1 = time.perf_counter()
        rc = res.returncode
        stdout = res.stdout.strip()
        times_ms.append((t1 - t0) * 1000.0)
    return rc, stdout, round(statistics.median(times_ms), 3)


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_realworld_provenance(realworld_dir: pathlib.Path) -> tuple[bool, list[str]]:
    sources_path = realworld_dir / "SOURCES.json"
    if not sources_path.is_file():
        return False, ["missing realworld/SOURCES.json"]
    data = json.loads(sources_path.read_text(encoding="utf-8"))
    errors: list[str] = []
    for mod_id, info in data.get("modules", {}).items():
        for entry in info.get("files", []):
            fpath = realworld_dir / str(entry["path"])
            if not fpath.is_file():
                errors.append(f"{mod_id}: missing file {entry['path']}")
                continue
            actual = sha256_file(fpath)
            expected = str(entry["sha256"])
            if actual != expected:
                errors.append(f"{mod_id}: sha256 mismatch on {entry['path']} ({actual} != {expected})")
    return len(errors) == 0, errors


def run_certified_module(
    mod: dict[str, Any],
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    certs_dir: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    mod_id = str(mod["id"])
    src = showcase_dir / str(mod["source"])
    out_bin = tmp / f"{mod_id}.ccomp.bin"
    cert_json = certs_dir / f"{mod_id}.cert.json"
    cert_html = certs_dir / f"{mod_id}.cert.html"

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        "x86_64-linux",
        "--cert-eva",
        "--slevel",
        str(mod["slevel"]),
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        "--html",
        str(cert_html),
    ]
    if mod["wp"]:
        cmd.append("--wp")
    cmd.append(str(src))

    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=180, check=False)
    elapsed_s = round(time.perf_counter() - t0, 3)

    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"

    oracle_outcomes: dict[str, Any] = {}
    ccomp_digest = ""
    ccomp_ms = 0.0
    ccomp_rc = -1
    parity_ok = False

    if certified:
        ccomp_rc, ccomp_digest, ccomp_ms = run_timed(out_bin, repeats=3)
        parity_ok = ccomp_rc == 0 and len(ccomp_digest) > 0
        for oname, ocmd in ORACLES:
            obin = tmp / f"{mod_id}.{oname}.bin"
            comp = subprocess.run(
                [*ocmd, str(src), "-o", str(obin)],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if comp.returncode != 0 or not obin.is_file():
                oracle_outcomes[oname] = {
                    "compiled": False,
                    "parity_ok": False,
                    "stderr": comp.stderr[-300:],
                }
                parity_ok = False
                continue
            orc, odigest, oms = run_timed(obin, repeats=3)
            match = orc == 0 and odigest == ccomp_digest
            if not match:
                parity_ok = False
            oracle_outcomes[oname] = {
                "compiled": True,
                "exit_code": orc,
                "digest": odigest,
                "parity_ok": match,
                "median_ms": oms,
            }

    ub_gate = cert_data.get("framac_verification", {}).get("ub_and_spec_gate", {})
    br = cert_data.get("bridge_validation", {})
    gcc_ms = oracle_outcomes.get("gcc_O2", {}).get("median_ms", 0.0)
    clang_ms = oracle_outcomes.get("clang_O2", {}).get("median_ms", 0.0)
    mod_passed = certified and parity_ok
    if not mod_passed:
        print(f"  [FAIL] {mod_id}: rc={res.returncode} stderr={res.stderr.strip()}")
    else:
        print(
            f"  [PASS] {mod_id}: digest={ccomp_digest} "
            f"ccomp={ccomp_ms}ms gcc-O2={gcc_ms}ms clang-O2={clang_ms}ms "
            f"fns={br.get('functions_checked', 0)} "
            f"cert_eva={br.get('certified_eva_functions', 0)}/{br.get('functions_checked', 0)}"
        )

    entry: dict[str, Any] = {
        "id": mod_id,
        "source": str(mod["source"]),
        "description": str(mod["description"]),
        "wp_enabled": bool(mod["wp"]),
        "passed": mod_passed,
        "certified": certified,
        "pipeline_seconds": elapsed_s,
        "alarms_valid": ub_gate.get("alarms_valid", 0),
        "alarms_total": ub_gate.get("alarms_total", 0),
        "acsl_valid": ub_gate.get("acsl_valid", 0),
        "acsl_total": ub_gate.get("acsl_total", 0),
        "bridge_status": br.get("status", "error"),
        "functions_validated": br.get("functions_checked", 0),
        "certified_eva_functions": br.get("certified_eva_functions", 0),
        "certified_eva_results": br.get("certified_eva_results", []),
        "ccomp_exit_code": ccomp_rc,
        "ccomp_digest": ccomp_digest,
        "ccomp_median_ms": ccomp_ms,
        "gcc_o2_median_ms": gcc_ms,
        "clang_o2_median_ms": clang_ms,
        "ccomp_vs_gcc_o2_ratio": round(ccomp_ms / gcc_ms, 3) if gcc_ms > 0 else None,
        "ccomp_vs_clang_o2_ratio": round(ccomp_ms / clang_ms, 3) if clang_ms > 0 else None,
        "oracle_4way_parity_ok": parity_ok,
        "oracles": oracle_outcomes,
        "cert_json": f"certs/{mod_id}.cert.json",
        "cert_html": f"certs/{mod_id}.cert.html",
        "binary_sha256": cert_data.get("compcert_compilation", {}).get("binary_sha256"),
    }
    if "upstream" in mod:
        entry["upstream"] = str(mod["upstream"])
    return mod_passed, entry


def main() -> int:
    showcase_dir = pathlib.Path(__file__).resolve().parent
    root_dir = showcase_dir.parent
    fc_certc_py = root_dir / "fc_certc" / "fc_certc.py"
    tools_dir = root_dir / "fc_certc" / "_bin"
    rocq_report = root_dir / "rocq" / "rocq_report.json"
    reports_dir = root_dir / "reports"
    certs_dir = reports_dir / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)

    showcase_results: list[dict[str, Any]] = []
    realworld_results: list[dict[str, Any]] = []
    adversarial_results: list[dict[str, Any]] = []
    all_ok = True

    prov_ok, prov_errors = verify_realworld_provenance(showcase_dir / "realworld")
    if not prov_ok:
        all_ok = False
        print(f"[FAIL] realworld/SOURCES.json provenance errors: {prov_errors}")

    with tempfile.TemporaryDirectory(prefix="certc_showcase_") as tmp_s:
        tmp = pathlib.Path(tmp_s)

        print(f"=== Running {len(SHOWCASE_MODULES)} Certified Showcase Modules ===")
        for mod in SHOWCASE_MODULES:
            mod_passed, entry = run_certified_module(
                mod,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                certs_dir=certs_dir,
                tmp=tmp,
            )
            if not mod_passed:
                all_ok = False
            showcase_results.append(entry)

        print(f"\n=== Running {len(REALWORLD_MODULES)} Real-World Open-Source C Modules ===")
        for mod in REALWORLD_MODULES:
            mod_passed, entry = run_certified_module(
                mod,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                certs_dir=certs_dir,
                tmp=tmp,
            )
            if not mod_passed:
                all_ok = False
            realworld_results.append(entry)

        print(f"\n=== Running {len(ADVERSARIAL_CASES)} Adversarial Rejection Cases ===")
        for case in ADVERSARIAL_CASES:
            cid = str(case["id"])
            src = showcase_dir / str(case["source"])
            out_bin = tmp / f"{cid}.bin"
            cert_json = tmp / f"{cid}.cert.json"

            cmd = [
                sys.executable,
                str(fc_certc_py),
                "--target",
                str(case["target"]),
                "--tools-dir",
                str(tools_dir),
                "--rocq-report",
                str(rocq_report),
                "-o",
                str(out_bin),
                "--cert",
                str(cert_json),
            ]
            if case["machdep"] is not None:
                cmd += ["--machdep", str(case["machdep"])]
            if case["wp"]:
                cmd.append("--wp")
            cmd.append(str(src))

            res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
            cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
            no_binary = not out_bin.exists()
            actual_gate = cert_data.get("failed_gate")
            actual_diag = cert_data.get("bridge_validation", {}).get("error_kind")
            gate_match = actual_gate == case["expected_gate"]
            diag_match = case["expected_diagnostic"] is None or actual_diag == case["expected_diagnostic"]
            case_passed = res.returncode != 0 and no_binary and gate_match and diag_match
            if not case_passed:
                all_ok = False
                print(
                    f"  [FAIL] {cid}: rc={res.returncode} no_bin={no_binary} "
                    f"gate={actual_gate} (exp {case['expected_gate']}) "
                    f"diag={actual_diag} (exp {case['expected_diagnostic']})"
                )
            else:
                print(f"  [REJECTED OK] {cid}: gate={actual_gate} diag={actual_diag or 'ub_alarm'} no_binary=True")

            adversarial_results.append(
                {
                    "id": cid,
                    "source": str(case["source"]),
                    "category": str(case["category"]),
                    "expected_gate": case["expected_gate"],
                    "actual_gate": actual_gate,
                    "expected_diagnostic": case["expected_diagnostic"],
                    "actual_diagnostic": actual_diag,
                    "no_binary_produced": no_binary,
                    "exit_code": res.returncode,
                    "passed": case_passed,
                }
            )

    total_fns = sum(int(m["functions_validated"]) for m in showcase_results)
    total_cert_eva = sum(int(m["certified_eva_functions"]) for m in showcase_results)
    rw_total_fns = sum(int(m["functions_validated"]) for m in realworld_results)
    rw_total_cert_eva = sum(int(m["certified_eva_functions"]) for m in realworld_results)
    ub_cases = [c for c in adversarial_results if c["category"] == "ub_gate"]
    br_cases = [c for c in adversarial_results if c["category"] == "bridge_gate"]

    report: dict[str, Any] = {
        "schema_version": "1.1",
        "status": "passed" if all_ok else "failed",
        "showcase_total": len(showcase_results),
        "showcase_passed": sum(1 for m in showcase_results if m["passed"]),
        "oracle_4way_parity_all_ok": all(m["oracle_4way_parity_ok"] for m in showcase_results),
        "certified_eva_summary": {
            "total_functions_validated": total_fns,
            "certified_eva_functions": total_cert_eva,
            "tcb_reduced_function_names": [
                f"{m['id']}::{e['function']}"
                for m in showcase_results
                for e in m["certified_eva_results"]
                if e.get("status") == "certified"
            ],
        },
        "realworld_provenance_verified": prov_ok,
        "realworld_total": len(realworld_results),
        "realworld_passed": sum(1 for m in realworld_results if m["passed"]),
        "realworld_oracle_4way_parity_all_ok": all(m["oracle_4way_parity_ok"] for m in realworld_results),
        "realworld_certified_eva_summary": {
            "total_functions_validated": rw_total_fns,
            "certified_eva_functions": rw_total_cert_eva,
            "tcb_reduced_function_names": [
                f"{m['id']}::{e['function']}"
                for m in realworld_results
                for e in m["certified_eva_results"]
                if e.get("status") == "certified"
            ],
        },
        "adversarial_total": len(adversarial_results),
        "adversarial_passed": sum(1 for c in adversarial_results if c["passed"]),
        "adversarial_ub_gate_total": len(ub_cases),
        "adversarial_ub_gate_passed": sum(1 for c in ub_cases if c["passed"]),
        "adversarial_bridge_gate_total": len(br_cases),
        "adversarial_bridge_gate_passed": sum(1 for c in br_cases if c["passed"]),
        "showcase_modules": showcase_results,
        "realworld_modules": realworld_results,
        "adversarial_cases": adversarial_results,
    }

    report_path = reports_dir / "certc_report.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nWrote {report_path} (status={report['status']})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
