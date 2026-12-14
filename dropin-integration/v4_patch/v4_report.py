#!/usr/bin/env python3
"""Replay and report builder for the Unified Drop-In v4 verified subsystem
layer (Parser_core, KernelSpec_core, WpBackend_core, FromPdgSlicing_core).

Runs offline inside framac-dropin-src:local:

    v4_report.py replay <repo root> <out.json>
    v4_report.py report <repo root> <run dir> <report.json>
"""

from __future__ import annotations

import json
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

SUBSYSTEMS: tuple[tuple[str, str], ...] = (
    ("parser", "check_parser.py"),
    ("kernelspec", "check_kernelspec.py"),
    ("wpbackend", "check_wpbackend.py"),
    ("fps", "check_fps.py"),
)

EXPECTED_V4_ISSUES: tuple[int, ...] = (
    *range(212, 216),
    *range(222, 227),
    *range(299, 342),
)


def cmd_replay(root: Path, out_path: Path) -> int:
    repro_root = root / "dropin-integration" / "v4_patch" / "reproducers"
    all_cases: list[dict[str, Any]] = []
    subsystem_meta: dict[str, dict[str, Any]] = {}

    with tempfile.TemporaryDirectory(prefix="v4_replay_") as tmp_s:
        tmp = Path(tmp_s)
        for sub, script_name in SUBSYSTEMS:
            sub_dir = repro_root / sub
            script = sub_dir / script_name
            sub_out = tmp / f"{sub}.json"
            proc = subprocess.run(
                [sys.executable, str(script), str(sub_dir), str(sub_out)],
                capture_output=True,
                text=True,
                timeout=600,
                check=False,
            )
            if proc.returncode != 0 or not sub_out.exists():
                sys.stderr.write(f"[v4_replay] {sub} failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}\n")
                return 2
            data = json.loads(sub_out.read_text(encoding="utf-8"))
            sub_cases: list[dict[str, Any]] = data["cases"]
            all_cases.extend(sub_cases)
            defects = [c for c in sub_cases if c["role"] == "defect"]
            controls = [c for c in sub_cases if c["role"] == "control"]
            subsystem_meta[sub] = {
                "cases": len(sub_cases),
                "defects": len(defects),
                "defects_sound": sum(1 for c in defects if c["sound"]),
                "controls": len(controls),
                "controls_sound": sum(1 for c in controls if c["sound"]),
                "crashes": sum(1 for c in sub_cases if c["crash"]),
                "timeouts": sum(1 for c in sub_cases if c["timeout"]),
            }
            print(
                f"[v4_replay] {sub}: defects_sound={subsystem_meta[sub]['defects_sound']}/{len(defects)} "
                f"controls_sound={subsystem_meta[sub]['controls_sound']}/{len(controls)} "
                f"crashes={subsystem_meta[sub]['crashes']}"
            )

    payload = {
        "subsystems": subsystem_meta,
        "cases": all_cases,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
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


def summarize_v4_replay(nat_cases_list: list[dict[str, Any]], pat_cases_list: list[dict[str, Any]]) -> dict[str, Any]:
    nat_map = {c["id"]: c for c in nat_cases_list}
    rows: list[dict[str, Any]] = []
    defect_unsound: list[str] = []
    defect_crashes: list[str] = []
    control_regressions: list[str] = []

    issues_native_reproduced: dict[int, bool] = {}
    issues_patched_sound: dict[int, bool] = {}
    by_sub: dict[str, dict[str, int]] = {}

    for cu in pat_cases_list:
        cn = nat_map[cu["id"]]
        sub = str(cu["subsystem"])
        s = by_sub.setdefault(
            sub,
            {
                "cases": 0,
                "defects": 0,
                "defects_native_unsound": 0,
                "defects_patched_sound": 0,
                "controls": 0,
                "controls_native_sound": 0,
                "controls_patched_sound": 0,
                "crashes_patched": 0,
            },
        )
        s["cases"] += 1
        if cu["crash"]:
            s["crashes_patched"] += 1

        fixed = (cu["role"] == "defect") and (not cn["sound"]) and bool(cu["sound"]) and (not cu["crash"])
        rows.append(
            {
                "id": cu["id"],
                "subsystem": sub,
                "issue": cu["issue"],
                "role": cu["role"],
                "native": cn,
                "patched": cu,
                "fixed": fixed,
            }
        )
        if cu["role"] == "defect":
            s["defects"] += 1
            if not cn["sound"]:
                s["defects_native_unsound"] += 1
            if cu["sound"] and not cu["crash"]:
                s["defects_patched_sound"] += 1
            else:
                defect_unsound.append(cu["id"])
            if cu["crash"]:
                defect_crashes.append(cu["id"])
            if cu["issue"] is not None:
                iss = int(cu["issue"])
                issues_native_reproduced[iss] = issues_native_reproduced.get(iss, True) and (not cn["sound"])
                issues_patched_sound[iss] = issues_patched_sound.get(iss, True) and bool(cu["sound"]) and (not cu["crash"])
        elif cu["role"] == "control":
            s["controls"] += 1
            if cn["sound"]:
                s["controls_native_sound"] += 1
            if cu["sound"] and not cu["crash"]:
                s["controls_patched_sound"] += 1
            else:
                control_regressions.append(cu["id"])

    issues_total = sorted(set(issues_native_reproduced) | set(issues_patched_sound))
    issues_fixed = sorted(
        iss for iss in issues_total if issues_native_reproduced.get(iss, False) and issues_patched_sound.get(iss, False)
    )
    return {
        "cases": rows,
        "by_subsystem": by_sub,
        "defect_unsound": defect_unsound,
        "defect_crashes": defect_crashes,
        "control_regressions": control_regressions,
        "issues_total": issues_total,
        "issues_fixed": issues_fixed,
    }


def cmd_report(root: Path, run_dir: Path, out_path: Path) -> int:
    nat, pat = run_dir / "native", run_dir / "patched"
    nat_replay = json.loads((nat / "v4_replay.json").read_text(encoding="utf-8"))
    pat_replay = json.loads((pat / "v4_replay.json").read_text(encoding="utf-8"))
    v4_sum = summarize_v4_replay(nat_replay["cases"], pat_replay["cases"])

    ne_cls_p = root / "dropin-integration" / "non_eva_patch" / "ptests_classification.json"
    v4_cls_p = root / "dropin-integration" / "v4_patch" / "ptests_classification.json"
    sys.path.insert(0, str(root / "tools" / "ledger"))
    import attribution  # the allowlist of this layer's stack, generated from the ablation records (tools/ledger/attribution.py)

    classification = attribution.allowlist(root, "v4_patch")

    fn = _read_tgz(nat / "native-results.tgz")
    fp = _read_tgz(pat / "patched-results.tgz")
    tests: dict[str, dict[str, set[str]]] = {}
    for name in set(fn) | set(fp):
        suite, case = _test_key(name)
        t = tests.setdefault(suite, {"all": set(), "diff": set()})
        t["all"].add(case)
        if fn.get(name) != fp.get(name):
            t["diff"].add(case)

    suites_out: dict[str, Any] = {}
    unexpected: list[str] = []
    categories: dict[str, list[dict[str, str]]] = {"soundness_fix": [], "precision": []}
    for suite, t in sorted(tests.items()):
        differing = sorted(t["diff"])
        suites_out[suite] = {
            "test_cases": len(t["all"]),
            "identical_to_native": len(t["all"]) - len(differing),
            "differing": differing,
        }
        for case in differing:
            full_name = f"{suite}/{case}"
            c = classification.get(full_name)
            if c and c.get("category") in categories:
                categories[c["category"]].append({"test": full_name, "reason": c["reason"]})
            else:
                unexpected.append(full_name)

    report = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text(encoding="utf-8").strip(),
            "patched_version": (pat / "version.txt").read_text(encoding="utf-8").strip(),
            "commit": (nat / "commit.txt").read_text(encoding="utf-8").strip(),
        },
        "v4_reproducers": v4_sum,
        "upstream_ptests": {
            "suites": suites_out,
            "categories": categories,
            "unexpected_regressions": unexpected,
        },
        "summary": {
            "v4_cases": len(v4_sum["cases"]),
            "v4_issues_total": len(v4_sum["issues_total"]),
            "v4_issues_fixed_count": len(v4_sum["issues_fixed"]),
            "v4_issues_fixed": v4_sum["issues_fixed"],
            "v4_defect_unsound_patched": len(v4_sum["defect_unsound"]),
            "v4_defect_crashes_patched": len(v4_sum["defect_crashes"]),
            "v4_control_regressions": len(v4_sum["control_regressions"]),
            "upstream_tests": sum(s["test_cases"] for s in suites_out.values()),
            "upstream_tests_identical": sum(s["identical_to_native"] for s in suites_out.values()),
            "upstream_tests_soundness_fix": len(categories["soundness_fix"]),
            "upstream_tests_precision": len(categories["precision"]),
            "unexpected_regressions": len(unexpected),
        },
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report["summary"], indent=2))
    ok = (
        v4_sum["issues_fixed"] == list(EXPECTED_V4_ISSUES)
        and not v4_sum["defect_unsound"]
        and not v4_sum["defect_crashes"]
        and not v4_sum["control_regressions"]
        and not unexpected
    )
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "replay" and len(argv) == 4:
        return cmd_replay(Path(argv[2]), Path(argv[3]))
    if cmd == "report" and len(argv) == 5:
        return cmd_report(Path(argv[2]), Path(argv[3]), Path(argv[4]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
