"""End-to-end offline proof-checked Frama-C WP VC certification orchestrator.

Pipeline stages:
1. Pre-flight fail-closed ``mlw_sync`` gate (SHA-256 manifest + 1:1 Rocq realization audit).
2. Precompile Wave 1 ``WpWhy3IntMem`` and ``WpWhy3FloatMath`` ``.vo`` libraries once.
3. For each positive C99/ACSL benchmark:
   - Emit WP VCs via ``frama-c -wp`` with canonical patched 12 ``.mlw`` theories injected.
   - Tier 1 (Primary, zero SMT trust): translate exact SMT2 goal to Rocq 9.2, compile
     with ``coqc`` against ``WpWhy3IntMem`` / ``WpWhy3FloatMath``, audit hygiene and
     ``Print Assumptions``.
   - Tier 2 (Secondary / Cross-check): run CVC5 1.5.0 CPC + Ethos 0.3.0 independent
     checker (with Z3 4.13.3 proof emission + Alt-Ergo 2.6.4 cross-check telemetry),
     and independently validate every proof DAG and assumption binding via
     ``smt_proof_checker``.
4. Execute all 8 adversarial negative cases live and verify 100% fail-closed rejection.
5. Emit ``wp_proofcheck_report.json`` with full cryptographic bindings and honest metrics.
"""

from __future__ import annotations

import hashlib
import inspect
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

# Ensure wp-why3-proofcheck root is importable for sibling `mlw_sync` package.
_PKG_ROOT = Path(__file__).resolve().parent.parent
if str(_PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(_PKG_ROOT))

from mlw_sync import (  # noqa: E402
    CANONICAL_MLW_DIR,
    DEFAULT_MANIFEST_PATH,
    audit_mlw_against_manifest,
    audit_mlw_against_rocq,
    load_manifest,
)

from .smt_proof_checker import (  # noqa: E402
    SmtProofCheckResult,
    check_cvc5_alf_proof,
    check_z3_proof,
    find_cvc5_cpc_bin,
    find_ethos_installation,
)
from .strategy_selector import (  # noqa: E402
    VALID_POLICIES,
    StrategyDecision,
    select_strategy,
)
from .vc_to_rocq import (  # noqa: E402
    ExternalRocqProofResult,
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    build_target_invariance_harness,
    translate_smt2_vc_to_rocq,
    verify_external_rocq_proof,
)


@dataclass(frozen=True)
class PreflightResult:
    """Result of the fail-closed Wave 1 ``mlw_sync`` pre-flight gate."""

    ok: bool
    mlw_dir: str
    mlw_dir_sha256: str
    files_checked: int
    manifest_ok: bool
    rocq_realization_ok: bool
    manifest_error_count: int
    rocq_error_count: int
    errors: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "mlw_dir": self.mlw_dir,
            "mlw_dir_sha256": self.mlw_dir_sha256,
            "files_checked": self.files_checked,
            "manifest_ok": self.manifest_ok,
            "rocq_realization_ok": self.rocq_realization_ok,
            "manifest_error_count": self.manifest_error_count,
            "rocq_error_count": self.rocq_error_count,
            "errors": list(self.errors),
        }


@dataclass(frozen=True)
class CertificationConfig:
    """Configuration for an offline WP VC proof-checking certification run."""

    project_root: Path = _PKG_ROOT
    active_mlw_dir: Path = CANONICAL_MLW_DIR
    manifest_path: Path = DEFAULT_MANIFEST_PATH
    rocq_root: Path = field(default_factory=lambda: _PKG_ROOT / "rocq")
    bench_positive_dir: Path = field(default_factory=lambda: _PKG_ROOT / "bench" / "positive")
    bench_negative_dir: Path = field(default_factory=lambda: _PKG_ROOT / "bench" / "negative")
    report_path: Path = field(default_factory=lambda: _PKG_ROOT / "reports" / "wp_proofcheck_report.json")
    work_dir: Path | None = None
    wp_timeout_sec: int = 10
    coqc_timeout_sec: int = 10
    smt_timeout_sec: int = 10
    cross_check_tier2_on_all: bool = True
    rocq_proofs_dir: Path | None = None
    strategy_policy: str = "rules"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def compute_mlw_dir_sha256(mlw_dir: Path) -> str:
    """Compute a deterministic SHA-256 digest over all sorted ``*.mlw`` files in ``mlw_dir``."""
    h = hashlib.sha256()
    for p in sorted(mlw_dir.glob("*.mlw"), key=lambda x: x.name):
        h.update(p.name.encode("utf-8"))
        h.update(b"\x00")
        h.update(p.read_bytes())
        h.update(b"\x00")
    return h.hexdigest()


def run_preflight_mlw_gate(
    active_mlw_dir: Path,
    rocq_root: Path,
    manifest_path: Path = DEFAULT_MANIFEST_PATH,
) -> PreflightResult:
    """Fail-closed pre-flight audit of ``active_mlw_dir`` against manifest and Rocq realizations.

    Rejects any SHA-256 drift, missing/stray ``.mlw`` file, unverified custom axiom,
    or structural mismatch against ``wp-why3-proofcheck/rocq/``.
    """
    if not active_mlw_dir.is_dir():
        return PreflightResult(
            ok=False,
            mlw_dir=str(active_mlw_dir),
            mlw_dir_sha256="",
            files_checked=0,
            manifest_ok=False,
            rocq_realization_ok=False,
            manifest_error_count=1,
            rocq_error_count=0,
            errors=(f"active_mlw_dir_missing:{active_mlw_dir}",),
        )

    try:
        manifest = load_manifest(manifest_path)
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        return PreflightResult(
            ok=False,
            mlw_dir=str(active_mlw_dir),
            mlw_dir_sha256=compute_mlw_dir_sha256(active_mlw_dir),
            files_checked=0,
            manifest_ok=False,
            rocq_realization_ok=False,
            manifest_error_count=1,
            rocq_error_count=0,
            errors=(f"manifest_load_error:{manifest_path}:{exc}",),
        )

    dir_sha = compute_mlw_dir_sha256(active_mlw_dir)

    try:
        m_report = audit_mlw_against_manifest(active_mlw_dir, manifest=manifest, check_sha256=True)
    except (ValueError, OSError) as exc:
        return PreflightResult(
            ok=False,
            mlw_dir=str(active_mlw_dir),
            mlw_dir_sha256=dir_sha,
            files_checked=len(list(active_mlw_dir.glob("*.mlw"))),
            manifest_ok=False,
            rocq_realization_ok=False,
            manifest_error_count=1,
            rocq_error_count=0,
            errors=(f"[manifest:parse_error] {exc}",),
        )

    try:
        r_report = audit_mlw_against_rocq(active_mlw_dir, rocq_root, manifest=manifest)
    except (ValueError, OSError) as exc:
        err_list = [
            f"[manifest:{f.category}] {f.file}: {f.message}" for f in m_report.findings if f.severity == "ERROR"
        ]
        err_list.append(f"[rocq:parse_error] {exc}")
        return PreflightResult(
            ok=False,
            mlw_dir=str(active_mlw_dir),
            mlw_dir_sha256=dir_sha,
            files_checked=m_report.files_checked,
            manifest_ok=m_report.ok,
            rocq_realization_ok=False,
            manifest_error_count=m_report.error_count,
            rocq_error_count=1,
            errors=tuple(err_list[:30]),
        )

    errors: list[str] = []
    for f in m_report.findings:
        if f.severity == "ERROR":
            errors.append(f"[manifest:{f.category}] {f.file}: {f.message}")
    for f in r_report.findings:
        if f.severity == "ERROR":
            errors.append(f"[rocq:{f.category}] {f.file}: {f.message}")

    ok = m_report.ok and r_report.ok and len(errors) == 0
    return PreflightResult(
        ok=ok,
        mlw_dir=str(active_mlw_dir),
        mlw_dir_sha256=dir_sha,
        files_checked=m_report.files_checked,
        manifest_ok=m_report.ok,
        rocq_realization_ok=r_report.ok,
        manifest_error_count=m_report.error_count,
        rocq_error_count=r_report.error_count,
        errors=tuple(errors[:30]),
    )


def _run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    timeout_sec: int = 60,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str, float]:
    """Run a bounded subprocess and return ``(returncode, stdout, stderr, elapsed_sec)``."""
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            env=env,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr, round(time.monotonic() - t0, 4)
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        err = exc.stderr if isinstance(exc.stderr, str) else ""
        return 124, out, f"TIMEOUT after {timeout_sec}s\n{err}", round(time.monotonic() - t0, 4)


def _collect_tool_versions() -> dict[str, str]:
    """Record offline tool versions inside the certification environment."""
    versions: dict[str, str] = {}
    probes: list[tuple[str, list[str]]] = [
        ("frama_c", ["frama-c", "-version"]),
        ("why3", ["why3", "--version"]),
        ("cvc5", ["cvc5", "--version"]),
        ("z3", ["z3", "--version"]),
        ("alt_ergo", ["alt-ergo", "--version"]),
        ("rocq", ["rocq", "--version"]),
    ]
    cvc5_cpc_bin = find_cvc5_cpc_bin()
    if cvc5_cpc_bin is not None:
        probes.append(("cvc5_cpc", [str(cvc5_cpc_bin), "--version"]))
    else:
        versions["cvc5_cpc"] = "unavailable"

    ethos_bin, _ = find_ethos_installation()
    if ethos_bin is not None:
        probes.append(("ethos", [str(ethos_bin), "--show-config"]))
    else:
        versions["ethos"] = "unavailable"

    for key, cmd in probes:
        rc, out, err, _ = _run_cmd(cmd, timeout_sec=15)
        text = (out or err).strip().splitlines()
        versions[key] = text[0].strip() if (rc == 0 and text) else f"unavailable(rc={rc})"
    return versions


def _prepare_patched_wp_share(
    active_mlw_dir: Path,
    work_dir: Path,
    framac_bin: str = "frama-c",
) -> Path:
    """Copy Frama-C WP share dir into ``work_dir`` and inject canonical 12 ``.mlw`` files."""
    rc, out, err, _ = _run_cmd([framac_bin, "-print-share-path"], timeout_sec=15)
    if rc != 0:
        raise RuntimeError(f"{framac_bin} -print-share-path failed: {err}")
    share_root = Path(out.strip())
    src_wp = share_root / "wp"
    dst_wp = work_dir / "wp_share"
    if dst_wp.exists():
        shutil.rmtree(dst_wp)
    shutil.copytree(src_wp, dst_wp)
    target_mlw_dir = dst_wp / "why3" / "frama_c_wp"
    for mlw_file in sorted(active_mlw_dir.glob("*.mlw")):
        shutil.copy2(mlw_file, target_mlw_dir / mlw_file.name)
    return dst_wp


def _has_precompiled_vo_files(vo_dir: Path) -> bool:
    """Return True if ``vo_dir`` exists and contains at least one compiled ``.vo`` file."""
    return vo_dir.is_dir() and any(vo_dir.rglob("*.vo"))


def _resolve_wave1_rocq_libs(rocq_root: Path, work_dir: Path) -> tuple[Path, Path, float]:
    """Reuse precompiled Wave 1 ``.vo`` libraries read-only if present, else build via dune."""
    int_mem_vo = rocq_root / "realizations_int_mem" / "_build" / "default"
    float_math_vo = rocq_root / "realizations_float_math" / "_build" / "default"
    if _has_precompiled_vo_files(int_mem_vo) and _has_precompiled_vo_files(float_math_vo):
        return int_mem_vo, float_math_vo, 0.0
    return _precompile_wave1_rocq_libs(rocq_root, work_dir)


def _precompile_wave1_rocq_libs(rocq_root: Path, work_dir: Path) -> tuple[Path, Path, float]:
    """Copy and compile Wave 1 ``WpWhy3IntMem`` and ``WpWhy3FloatMath`` once in ``work_dir``."""
    t0 = time.monotonic()
    rocq_work = work_dir / "rocq_libs"
    if rocq_work.exists():
        shutil.rmtree(rocq_work)
    shutil.copytree(rocq_root, rocq_work)

    int_mem_dir = rocq_work / "realizations_int_mem"
    float_math_dir = rocq_work / "realizations_float_math"

    for lib_name, lib_dir in [("WpWhy3IntMem", int_mem_dir), ("WpWhy3FloatMath", float_math_dir)]:
        rc, out, err, _ = _run_cmd(["dune", "build"], cwd=lib_dir, timeout_sec=120)
        if rc != 0:
            raise RuntimeError(f"Failed to compile Wave 1 {lib_name} (rc={rc}):\n{out[-1500:]}\n{err[-1500:]}")

    int_mem_vo = int_mem_dir / "_build" / "default"
    float_math_vo = float_math_dir / "_build" / "default"
    return int_mem_vo, float_math_vo, round(time.monotonic() - t0, 3)


def _strip_get_info_reason_unknown(smt2_text: str) -> str:
    """Remove trailing ``(get-info :reason-unknown)`` that Why3 emits after ``(check-sat)``."""
    lines = [ln for ln in smt2_text.splitlines() if ln.strip() != "(get-info :reason-unknown)"]
    return "\n".join(lines) + "\n"


def _parse_wp_summary(wp_output: str) -> dict[str, int]:
    """Extract goal counts from Frama-C WP stdout."""
    summary = {
        "proved": 0,
        "total": 0,
        "terminating": 0,
        "unreachable": 0,
        "qed": 0,
        "timeout": 0,
        "unknown": 0,
    }
    m = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", wp_output)
    if m:
        summary["proved"] = int(m.group(1))
        summary["total"] = int(m.group(2))
    for key, label in [
        ("terminating", "Terminating"),
        ("unreachable", "Unreachable"),
        ("qed", "Qed"),
        ("timeout", "Timeout"),
        ("unknown", "Unknown"),
    ]:
        km = re.search(rf"^\s*{label}:\s*(\d+)", wp_output, re.MULTILINE)
        if km:
            summary[key] = int(km.group(1))
    return summary


def _expected_theorem_name(vc_name: str) -> str:
    """Compute the canonical Rocq theorem identifier for a canonical ``vc_name``."""
    return "vc_" + re.sub(r"[^A-Za-z0-9_]", "_", vc_name)


def load_external_rocq_proof_index(rocq_proofs_dir: Path | None) -> dict[str, list[dict[str, Any]]]:
    """Scan ``rocq_proofs_dir`` for external Rocq proof JSON files indexed by ``smt2_sha256``.

    Zero-trust rule: only extracts input bindings (``smt2_sha256``, ``helper_block``,
    ``proof_body``, and optional ``vc_relpath`` / ``vc_name`` / ``theorem_name``).
    Never reads or trusts any cached verdict field.
    """
    if rocq_proofs_dir is None:
        return {}
    root = Path(rocq_proofs_dir).resolve()
    if not root.is_dir():
        return {}

    index: dict[str, list[dict[str, Any]]] = {}
    json_files = sorted(
        (p for p in root.rglob("*.json") if p.is_file()),
        key=lambda p: p.relative_to(root).as_posix(),
    )
    for p in json_files:
        try:
            raw = json.loads(p.read_text(encoding="utf-8"))
        except OSError, json.JSONDecodeError, UnicodeDecodeError:
            continue
        if not isinstance(raw, dict):
            continue
        smt2_sha = raw.get("smt2_sha256")
        helper_block = raw.get("helper_block")
        proof_body = raw.get("proof_body")
        if (
            not isinstance(smt2_sha, str)
            or not smt2_sha.strip()
            or not isinstance(helper_block, str)
            or not isinstance(proof_body, str)
        ):
            continue
        sha_key = smt2_sha.strip()
        vc_name_raw = raw.get("vc_name")
        thm_raw = raw.get("theorem_name")
        rel_raw = raw.get("vc_relpath")
        vc_name_val = vc_name_raw.strip() if isinstance(vc_name_raw, str) else vc_name_raw
        thm_val = thm_raw.strip() if isinstance(thm_raw, str) else thm_raw
        entry: dict[str, Any] = {
            "smt2_sha256": sha_key,
            "helper_block": helper_block,
            "proof_body": proof_body,
            "vc_name": vc_name_val if "vc_name" in raw and raw["vc_name"] is not None else None,
            "theorem_name": thm_val if "theorem_name" in raw and raw["theorem_name"] is not None else None,
            "vc_relpath": rel_raw.strip() if isinstance(rel_raw, str) and rel_raw.strip() else None,
            "proof_file": str(p),
        }
        index.setdefault(sha_key, []).append(entry)
    return index


def _try_external_rocq_proofs(
    smt2_text: str,
    vc_name: str,
    vc_sha: str,
    proof_index: dict[str, list[dict[str, Any]]],
    int_mem_vo: Path,
    float_math_vo: Path,
    *,
    coqc_timeout_sec: int,
    verify_fn: Any = None,
) -> tuple[dict[str, Any] | None, dict[str, Any] | None, list[str]]:
    """Replay matching external Rocq proofs from scratch; return ``(t1_dict, audit_entry, warnings)``."""
    candidates = proof_index.get(vc_sha)
    if not candidates:
        return None, None, []

    verifier = verify_fn if verify_fn is not None else verify_external_rocq_proof
    warnings: list[str] = []
    timeout_budget = max(int(coqc_timeout_sec), 30)
    expected_thm = _expected_theorem_name(vc_name)

    for cand in candidates:
        cand_vc_name = cand.get("vc_name")
        if cand_vc_name is not None and (not isinstance(cand_vc_name, str) or cand_vc_name.strip() != vc_name):
            warnings.append(
                f"external_rocq_proof_rejected:{vc_name}:{cand['proof_file']}:"
                f"stage=vc_name_mismatch:candidate vc_name {cand_vc_name!r} != {vc_name!r}"
            )
            continue
        cand_thm = cand.get("theorem_name")
        if cand_thm is not None and (not isinstance(cand_thm, str) or cand_thm.strip() != expected_thm):
            warnings.append(
                f"external_rocq_proof_rejected:{vc_name}:{cand['proof_file']}:"
                f"stage=theorem_name_mismatch:candidate theorem_name {cand_thm!r} != {expected_thm!r}"
            )
            continue
        try:
            res: ExternalRocqProofResult = verifier(
                smt2_text,
                vc_name,
                cand["helper_block"],
                cand["proof_body"],
                int_mem_vo,
                float_math_vo,
                timeout_sec=timeout_budget,
                expected_smt2_sha256=vc_sha,
                expected_theorem_name=expected_thm,
            )
        except Exception as exc:
            warnings.append(f"external_rocq_proof_exception:{vc_name}:{cand['proof_file']}:{exc}")
            continue

        if res.ok:
            t1_dict: dict[str, Any] = {
                "ok": True,
                "stage": "verified",
                "theorem_name": res.theorem_name,
                "rocq_sha256": res.rocq_sha256,
                "target_invariance_checked": True,
                "uses_reals_or_floats": res.assumption_class == "stdlib_reals_only",
                "uninterpreted_params": [],
                "user_definitions_inlined": [],
                "user_recursive_defs": [],
                "user_fixpoint_defs": [],
                "user_ground_table_defs": [],
                "consistency_witness_count": 0,
                "consistency_witness_lemmas": [],
                "compile_seconds": round(res.elapsed_ms / 1000.0, 4),
                "assumption_class": res.assumption_class,
                "axioms_used": list(res.assumptions),
                "unexpected_axioms": list(res.unexpected_axioms),
                "admitted_count": 0,
                "proof_origin": "external_rocq_verified",
                "winning_strategy": "external_rocq_manual",
                "proof_file": cand["proof_file"],
                "error": "",
            }
            audit_entry: dict[str, Any] = {
                "vc_name": vc_name,
                "smt2_sha256": vc_sha,
                "proof_file": cand["proof_file"],
                "theorem_name": res.theorem_name,
                "rocq_sha256": res.rocq_sha256,
                "assumption_class": res.assumption_class,
                "elapsed_ms": res.elapsed_ms,
            }
            return t1_dict, audit_entry, warnings

        detail = res.coqc_error or ",".join(res.hygiene_violations) or "verification_failed"
        warnings.append(
            f"external_rocq_proof_rejected:{vc_name}:{cand['proof_file']}:stage={res.stage_failed}:{detail[:240]}"
        )

    return None, None, warnings


def _invoke_tier1_rocq(
    tier1_fn: Any,
    smt2_text: str,
    vc_name: str,
    vc_work_dir: Path,
    int_mem_vo: Path,
    float_math_vo: Path,
    coqc_timeout_sec: int,
    *,
    strategy: str = "default",
) -> dict[str, Any]:
    """Invoke ``tier1_fn``, passing ``strategy=`` only when supported by its signature."""
    params = inspect.signature(tier1_fn).parameters
    accepts_strategy = "strategy" in params or any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())
    if accepts_strategy:
        return dict(
            tier1_fn(
                smt2_text,
                vc_name,
                vc_work_dir,
                int_mem_vo,
                float_math_vo,
                coqc_timeout_sec,
                strategy=strategy,
            )
        )
    return dict(
        tier1_fn(
            smt2_text,
            vc_name,
            vc_work_dir,
            int_mem_vo,
            float_math_vo,
            coqc_timeout_sec,
        )
    )


def _run_tier1_with_selector(
    smt2_text: str,
    vc_name: str,
    vc_work_dir: Path,
    int_mem_vo: Path,
    float_math_vo: Path,
    *,
    strategy_policy: str,
    coqc_timeout_sec: int,
    smt_timeout_sec: int,
    tier1_fn: Any = None,
    select_fn: Any = None,
) -> tuple[dict[str, Any], StrategyDecision]:
    """Select and execute Tier-1 Rocq strategies in scheduled order for one VC."""
    selector = select_fn if select_fn is not None else select_strategy
    t1_runner = tier1_fn if tier1_fn is not None else _certify_single_vc_tier1_rocq

    decision: StrategyDecision = selector(
        smt2_text,
        policy=strategy_policy,
        coqc_timeout_sec=coqc_timeout_sec,
        smt_timeout_sec=smt_timeout_sec,
        allow_z3_fallback=False,
    )
    tier1_steps = [s for s in decision.steps if s.tier == 1]

    if decision.tier1_skipped_reason or not tier1_steps:
        reason = decision.tier1_skipped_reason or "no_tier1_steps"
        skipped_t1: dict[str, Any] = {
            "ok": False,
            "stage": "selector_skipped",
            "theorem_name": "vc_" + re.sub(r"[^A-Za-z0-9_]", "_", vc_name),
            "uses_reals_or_floats": False,
            "strategy_attempts": [],
            "tier1_skipped_reason": reason,
            "error": f"tier1_skipped:{reason}",
        }
        return skipped_t1, decision

    attempts: list[str] = []
    last_t1: dict[str, Any] | None = None
    for step in tier1_steps:
        attempts.append(step.strategy)
        t1 = _invoke_tier1_rocq(
            t1_runner,
            smt2_text,
            vc_name,
            vc_work_dir,
            int_mem_vo,
            float_math_vo,
            step.timeout_sec,
            strategy=step.strategy,
        )
        t1["strategy"] = step.strategy
        t1["strategy_attempts"] = list(attempts)
        last_t1 = t1
        if t1.get("ok"):
            t1.setdefault("proof_origin", "auto_rocq")
            t1["winning_strategy"] = step.strategy
            return t1, decision
        if t1.get("stage") == "translation":
            break

    assert last_t1 is not None
    return last_t1, decision


def _certify_single_vc_tier1_rocq(
    smt2_text: str,
    vc_name: str,
    vc_work_dir: Path,
    int_mem_vo: Path,
    float_math_vo: Path,
    coqc_timeout_sec: int,
    *,
    strategy: str = "default",
) -> dict[str, Any]:
    """Run Tier 1 Direct Rocq 9.2 VC Replay with hygiene + Print Assumptions audit."""
    tr = translate_smt2_vc_to_rocq(smt2_text, vc_name, strategy=strategy)
    user_defs_inlined = list(tr.user_definitions_inlined)
    user_rec_defs = list(tr.user_recursive_defs_assumed)
    user_fixpoint_defs = list(tr.user_fixpoint_defs)
    user_ground_table_defs = list(tr.user_ground_table_defs)
    consistency_witness_lemmas = list(tr.consistency_witness_lemmas)
    consistency_witness_count = len(consistency_witness_lemmas)
    if not tr.ok:
        return {
            "ok": False,
            "stage": "translation",
            "strategy": strategy,
            "theorem_name": tr.theorem_name,
            "uses_reals_or_floats": tr.uses_reals_or_floats,
            "user_definitions_inlined": user_defs_inlined,
            "user_recursive_defs": user_rec_defs,
            "user_fixpoint_defs": user_fixpoint_defs,
            "user_ground_table_defs": user_ground_table_defs,
            "consistency_witness_count": consistency_witness_count,
            "consistency_witness_lemmas": consistency_witness_lemmas,
            "error": tr.error,
        }

    hygiene_violations = audit_rocq_source_hygiene(
        tr.rocq_source,
        allow_shift_scan_import=bool(consistency_witness_lemmas),
    )
    if hygiene_violations:
        return {
            "ok": False,
            "stage": "hygiene",
            "strategy": strategy,
            "theorem_name": tr.theorem_name,
            "uses_reals_or_floats": tr.uses_reals_or_floats,
            "user_definitions_inlined": user_defs_inlined,
            "user_recursive_defs": user_rec_defs,
            "user_fixpoint_defs": user_fixpoint_defs,
            "user_ground_table_defs": user_ground_table_defs,
            "consistency_witness_count": consistency_witness_count,
            "consistency_witness_lemmas": consistency_witness_lemmas,
            "hygiene_violations": hygiene_violations,
            "error": f"hygiene_failed:{hygiene_violations}",
        }

    v_path = vc_work_dir / f"{tr.theorem_name}.v"
    v_path.write_text(tr.rocq_source, encoding="utf-8", newline="\n")

    cmd = [
        "coqc",
        "-Q",
        str(int_mem_vo),
        "WpWhy3IntMem",
        "-Q",
        str(float_math_vo),
        "WpWhy3FloatMath",
        str(v_path),
    ]
    rc, out, err, elapsed = _run_cmd(cmd, cwd=vc_work_dir, timeout_sec=coqc_timeout_sec)
    if rc != 0:
        # Clean up any partial artifacts
        return {
            "ok": False,
            "stage": "coqc",
            "strategy": strategy,
            "theorem_name": tr.theorem_name,
            "uses_reals_or_floats": tr.uses_reals_or_floats,
            "user_definitions_inlined": user_defs_inlined,
            "user_recursive_defs": user_rec_defs,
            "user_fixpoint_defs": user_fixpoint_defs,
            "user_ground_table_defs": user_ground_table_defs,
            "consistency_witness_count": consistency_witness_count,
            "consistency_witness_lemmas": consistency_witness_lemmas,
            "compile_seconds": elapsed,
            "error": (err.strip() or out.strip())[-400:],
        }

    assump = audit_rocq_assumptions(
        out,
        allow_reals_axioms=tr.uses_reals_or_floats,
        consistency_witness_count=consistency_witness_count,
    )
    return {
        "ok": bool(assump["ok"]),
        "stage": "verified" if assump["ok"] else "assumptions",
        "strategy": strategy,
        "proof_origin": "auto_rocq" if assump["ok"] else "",
        "winning_strategy": strategy if assump["ok"] else "",
        "theorem_name": tr.theorem_name,
        "rocq_sha256": sha256_bytes(tr.rocq_source.encode("utf-8")),
        "target_invariance_checked": True,
        "uses_reals_or_floats": tr.uses_reals_or_floats,
        "uninterpreted_params": list(tr.uninterpreted_params),
        "user_definitions_inlined": user_defs_inlined,
        "user_recursive_defs": user_rec_defs,
        "user_fixpoint_defs": user_fixpoint_defs,
        "user_ground_table_defs": user_ground_table_defs,
        "consistency_witness_count": consistency_witness_count,
        "consistency_witness_lemmas": consistency_witness_lemmas,
        "compile_seconds": elapsed,
        "assumption_class": assump["assumption_class"],
        "main_closed": bool(assump.get("main_closed", False)),
        "axioms_used": assump["axioms_used"],
        "main_axioms_used": list(assump.get("main_axioms_used", [])),
        "consistency_witness_axioms_used": list(assump.get("consistency_witness_axioms_used", [])),
        "unexpected_axioms": assump["unexpected_axioms"],
        "admitted_count": 0,
        "error": "" if assump["ok"] else f"unexpected_axioms:{assump['unexpected_axioms']}",
    }


_CVC5_CPC_SUPPORT_CACHE: dict[str, bool] = {}


def _cvc5_supports_cpc(cvc5_bin: Path | str) -> bool:
    """Return True when ``cvc5_bin`` reports version >= 1.2 (supporting ``--proof-format-mode=cpc``)."""
    key = str(cvc5_bin)
    if key in _CVC5_CPC_SUPPORT_CACHE:
        return _CVC5_CPC_SUPPORT_CACHE[key]
    rc, out, err, _ = _run_cmd([key, "--version"], timeout_sec=10)
    text = out + "\n" + err
    m = re.search(r"version\s+(\d+)\.(\d+)", text)
    supported = rc == 0 and m is not None and (int(m.group(1)), int(m.group(2))) >= (1, 2)
    _CVC5_CPC_SUPPORT_CACHE[key] = supported
    return supported


def _cvc5_proof_flags(cvc5_bin: Path | str) -> list[str]:
    """Return CVC5 proof-emission CLI flags for CPC (>= 1.2) or legacy ALF."""
    if _cvc5_supports_cpc(cvc5_bin):
        return [
            "--produce-proofs",
            "--dump-proofs",
            "--proof-format-mode=cpc",
            "--proof-granularity=dsl-rewrite",
            "--check-proofs",
        ]
    return [
        "--produce-proofs",
        "--dump-proofs",
        "--proof-format-mode=alf",
        "--check-proofs",
    ]


def _find_alt_ergo_sibling(smt_path: Path) -> Path | None:
    """Locate a sibling Alt-Ergo VC file emitted alongside a CVC5 or Z3 ``.smt2`` file."""
    if "_Why3_" in smt_path.name:
        prefix = smt_path.name.split("_Why3_", 1)[0]
    else:
        prefix = smt_path.name.split("_CVC5", 1)[0]
    for pattern in (f"{prefix}*Alt*Ergo*.psmt2", f"{prefix}*Alt*Ergo*.ergo", f"{prefix}*Alt*Ergo*.ae"):
        matches = sorted(smt_path.parent.glob(pattern))
        if matches:
            return matches[0]
    return None


def _certify_single_vc_tier2_smt(
    smt2_text: str,
    vc_name: str,
    vc_work_dir: Path,
    alt_ergo_psmt2: Path | None,
    smt_timeout_sec: int,
    *,
    require_ethos: bool = True,
    allow_incomplete: bool = False,
    allow_z3_fallback: bool = False,
) -> dict[str, Any]:
    """Run Tier 2 CVC5 CPC + Ethos checking and Z3/Alt-Ergo cross-check telemetry."""
    clean_smt2 = _strip_get_info_reason_unknown(smt2_text)
    clean_path = vc_work_dir / f"{vc_name}_clean.smt2"
    clean_path.write_text(clean_smt2, encoding="utf-8")

    # 1. CVC5 proof production + structural DAG check + independent Ethos verification
    cvc5_bin = find_cvc5_cpc_bin()
    cvc5_exe = str(cvc5_bin) if cvc5_bin is not None else "cvc5"
    cvc5_cmd = [cvc5_exe, *_cvc5_proof_flags(cvc5_exe), str(clean_path)]
    c_rc, c_out, c_err, c_elapsed = _run_cmd(cvc5_cmd, timeout_sec=smt_timeout_sec)
    if c_rc == 0 and c_out.strip():
        cvc5_res: SmtProofCheckResult = check_cvc5_alf_proof(
            c_out,
            clean_smt2,
            require_ethos=require_ethos,
            allow_incomplete=allow_incomplete,
        )
    else:
        cvc5_res = SmtProofCheckResult(
            ok=False,
            solver="cvc5",
            proof_format="alf_cpc",
            verdict=f"rc={c_rc}",
            certificate_sha256=sha256_bytes(c_out.encode("utf-8")),
            smt2_sha256=sha256_bytes(clean_smt2.encode("utf-8")),
            ethos_rejected=require_ethos,
            ethos_verdict="not_run",
            errors=(f"cvc5_exec_failed:rc={c_rc}:{(c_err or c_out).strip()[:200]}",),
        )

    # 2. Z3 4.13.3 S-expression proof production + independent Python checker
    z3_smt2 = "(set-option :produce-proofs true)\n" + clean_smt2 + "(get-proof)\n"
    z3_path = vc_work_dir / f"{vc_name}_z3.smt2"
    z3_path.write_text(z3_smt2, encoding="utf-8")
    z_rc, z_out, z_err, z_elapsed = _run_cmd(["z3", str(z3_path)], timeout_sec=smt_timeout_sec)
    if z_rc == 0 and z_out.strip():
        z3_res: SmtProofCheckResult = check_z3_proof(z_out, clean_smt2)
    else:
        z3_res = SmtProofCheckResult(
            ok=False,
            solver="z3",
            proof_format="z3_sexpr",
            verdict=f"rc={z_rc}",
            certificate_sha256=sha256_bytes(z_out.encode("utf-8")),
            smt2_sha256=sha256_bytes(clean_smt2.encode("utf-8")),
            errors=(f"z3_exec_failed:rc={z_rc}:{(z_err or z_out).strip()[:200]}",),
        )

    # 3. Alt-Ergo 2.6.4 independent solver cross-agreement
    alt_ergo_verdict = "not_run"
    if alt_ergo_psmt2 is not None and alt_ergo_psmt2.is_file():
        ae_rc, ae_out, ae_err, _ = _run_cmd(["alt-ergo", str(alt_ergo_psmt2)], timeout_sec=smt_timeout_sec)
        txt = (ae_out + "\n" + ae_err).strip()
        if ae_rc == 0 and ("Valid" in txt or "unsat" in txt):
            alt_ergo_verdict = "valid"
        else:
            alt_ergo_verdict = f"non_valid(rc={ae_rc})"

    # Fail-closed Tier 2 decision: Z3 NEVER overrides an Ethos rejection.
    if cvc5_res.ethos_rejected and cvc5_res.ethos_verdict not in ("incomplete", "not_run"):
        ok = False
    elif require_ethos:
        if allow_incomplete:
            cvc5_ok = cvc5_res.ok and (cvc5_res.ethos_passed or cvc5_res.ethos_verdict == "incomplete")
        else:
            cvc5_ok = cvc5_res.ok and cvc5_res.ethos_passed
        ok = cvc5_ok
        if not ok and allow_z3_fallback and not cvc5_res.ethos_rejected:
            ok = z3_res.ok
    else:
        ok = cvc5_res.ok or (allow_z3_fallback and z3_res.ok)

    z3_fallback_only = bool(ok and not cvc5_res.ok and z3_res.ok)
    return {
        "ok": ok,
        "ethos_verdict": cvc5_res.ethos_verdict,
        "z3_fallback_only": z3_fallback_only,
        "cvc5_alf": {**cvc5_res.to_dict(), "elapsed_seconds": c_elapsed},
        "z3_proof": {**z3_res.to_dict(), "elapsed_seconds": z_elapsed},
        "alt_ergo_verdict": alt_ergo_verdict,
    }


def _domain_for_benchmark(bench_name: str) -> str:
    if any(k in bench_name for k in ("abs_safe", "clamp_int", "midpoint", "saturating_add")):
        return "cint"
    if any(k in bench_name for k in ("div_mod", "avg_floor")):
        return "cdiv"
    if any(k in bench_name for k in ("bitmask", "align_pow2", "chacha")):
        return "cbits"
    if any(k in bench_name for k in ("float", "double", "pid")):
        return "cfloat_cmath"
    if any(k in bench_name for k in ("swap", "struct_field", "disjoint_copy")):
        return "memaddr_memory"
    if any(k in bench_name for k in ("array_max", "array_fill")):
        return "loops"
    if "showcase" in bench_name:
        return "showcase"
    return "other"


def _run_negative_cases(
    config: CertificationConfig,
    patched_wp_share: Path,
    int_mem_vo: Path,
    float_math_vo: Path,
    work_dir: Path,
    sample_valid_smt2: tuple[str, str] | None,
    sample_valid_rocq: str | None,
    sample_valid_cvc5_proof: tuple[str, str] | None,
    sample_valid_z3_proof: tuple[str, str] | None,
) -> list[dict[str, Any]]:
    """Execute all 8 adversarial negative cases live and verify 100% fail-closed rejection."""
    neg_results: list[dict[str, Any]] = []
    neg_work = work_dir / "negative_runs"
    neg_work.mkdir(parents=True, exist_ok=True)

    # Cases 1-3: Adversarial C99/ACSL benchmarks
    c_neg_specs = [
        ("neg_unsound_contract.c", "Unsound postcondition (`\\result > x` for `return x`)"),
        ("neg_signed_overflow.c", "Missing signed overflow precondition on `x + y`"),
        ("neg_float_nan_unsound.c", "Unsound `(real)NaN != 0.0` contract (tests issue #441 cfloat.mlw fix)"),
    ]
    for fname, desc in c_neg_specs:
        c_path = config.bench_negative_dir / fname
        out_dir = neg_work / c_path.stem
        out_dir.mkdir(parents=True, exist_ok=True)
        cmd = [
            "frama-c",
            "-wp",
            "-wp-share",
            str(patched_wp_share),
            "-wp-rte",
            "-wp-no-qed",
            "-wp-prover",
            "cvc5,z3,alt-ergo",
            "-wp-timeout",
            "5",
            "-wp-cache",
            "none",
            "-wp-out",
            str(out_dir),
            str(c_path),
        ]
        rc, out, err, elapsed = _run_cmd(cmd, timeout_sec=60)
        wp_sum = _parse_wp_summary(out + "\n" + err)
        # Also verify unproved SMT2 VC cannot pass Rocq replay or CVC5/Z3 proof check
        smt_files = sorted((out_dir / "typed").glob("*CVC5*.smt2")) if (out_dir / "typed").is_dir() else []
        any_unproved_rejected = wp_sum["total"] > 0 and wp_sum["proved"] < wp_sum["total"]
        # Check every emitted VC through Rocq + CVC5 to confirm at least one VC is rejected
        vc_rejected_count = 0
        for smt_p in smt_files:
            txt = smt_p.read_text(encoding="utf-8")
            t1 = _certify_single_vc_tier1_rocq(txt, smt_p.stem, out_dir, int_mem_vo, float_math_vo, 15)
            t2 = _certify_single_vc_tier2_smt(txt, smt_p.stem, out_dir, None, 10)
            if (not t1["ok"]) and (not t2["ok"]):
                vc_rejected_count += 1
        rejected = any_unproved_rejected and (vc_rejected_count > 0 or len(smt_files) == 0)
        neg_results.append(
            {
                "case_id": c_path.stem,
                "category": "adversarial_c_benchmark",
                "description": desc,
                "source_sha256": sha256_file(c_path),
                "rejected": rejected,
                "wp_proved": wp_sum["proved"],
                "wp_total": wp_sum["total"],
                "unproved_vcs_rejected_by_both_tiers": vc_rejected_count,
                "elapsed_seconds": elapsed,
                "reason": (
                    f"WP left {wp_sum['total'] - wp_sum['proved']}/{wp_sum['total']} goals unproved; "
                    f"{vc_rejected_count} VC(s) rejected by both Tier 1 Rocq and Tier 2 SMT cert checkers."
                ),
            }
        )

    # Case 4: neg_mutated_vc_goal (post-WP tampered SMT2 VC)
    if sample_valid_smt2 is not None:
        orig_name, orig_smt2 = sample_valid_smt2
        orig_sha = sha256_bytes(orig_smt2.encode("utf-8"))
        # Mutate the goal conclusion strictly inside `;; Goal "wp"` to an unprovable claim
        marker = ';; Goal "wp"'
        m_idx = orig_smt2.rfind(marker)
        prefix = orig_smt2[:m_idx]
        goal_part = orig_smt2[m_idx:]
        mut_goal = re.sub(r"\(<= 0 ([A-Za-z0-9_]+)\)", r"(< 9999999 \1)", goal_part, count=1)
        if mut_goal == goal_part:
            mut_goal = goal_part.replace("(assert\n  (not\n", "(assert\n  (not\n  (and (= 0 1)\n", 1)
            mut_goal = mut_goal.replace("(check-sat)", ")\n(check-sat)", 1)
        mutated_smt2 = prefix + mut_goal
        mut_sha = sha256_bytes(mutated_smt2.encode("utf-8"))
        sha_mismatch = orig_sha != mut_sha
        mut_dir = neg_work / "neg_mutated_vc_goal"
        mut_dir.mkdir(parents=True, exist_ok=True)
        t1_mut = _certify_single_vc_tier1_rocq(mutated_smt2, f"{orig_name}_mut", mut_dir, int_mem_vo, float_math_vo, 15)
        t2_mut = _certify_single_vc_tier2_smt(mutated_smt2, f"{orig_name}_mut", mut_dir, None, 10)
        rejected_mut = sha_mismatch and (not t1_mut["ok"]) and (not t2_mut["ok"])
        neg_results.append(
            {
                "case_id": "neg_mutated_vc_goal",
                "category": "vc_tamper",
                "description": "Emitted SMT2 VC conclusion mutated after WP generation",
                "rejected": rejected_mut,
                "sha256_mismatch_detected": sha_mismatch,
                "tier1_rocq_rejected": not t1_mut["ok"],
                "tier2_smt_rejected": not t2_mut["ok"],
                "reason": "SHA-256 binding mismatch detected and mutated VC rejected by both Rocq 9.2 and CVC5/Z3 proof checkers.",
            }
        )

    # Case 5: neg_tampered_rocq_proof (Admitted + Axiom cheat injected)
    if sample_valid_rocq is not None:
        tampered_admitted = sample_valid_rocq.replace("Qed.", "Admitted.")
        tampered_axiom = "Axiom cheat_false : False.\n" + re.sub(
            r"Proof\..*?Qed\.", "Proof. intros. exfalso. exact cheat_false. Qed.", sample_valid_rocq, flags=re.DOTALL
        )
        h_adm = audit_rocq_source_hygiene(tampered_admitted)
        h_ax = audit_rocq_source_hygiene(tampered_axiom)
        # Also compile tampered_axiom with coqc to verify Print Assumptions catches cheat_false!
        tamp_dir = neg_work / "neg_tampered_rocq_proof"
        tamp_dir.mkdir(parents=True, exist_ok=True)
        tamp_v = tamp_dir / "tampered_axiom.v"
        tamp_v.write_text(tampered_axiom, encoding="utf-8")
        rc_t, out_t, _, _ = _run_cmd(
            ["coqc", "-Q", str(int_mem_vo), "WpWhy3IntMem", "-Q", str(float_math_vo), "WpWhy3FloatMath", str(tamp_v)],
            cwd=tamp_dir,
            timeout_sec=20,
        )
        assump_t = audit_rocq_assumptions(out_t, allow_reals_axioms=True)
        rejected_rocq = (len(h_adm) > 0) and (len(h_ax) > 0) and (rc_t != 0 or not assump_t["ok"])
        neg_results.append(
            {
                "case_id": "neg_tampered_rocq_proof",
                "category": "rocq_proof_tamper",
                "description": "Rocq VC proof tampered with `Admitted.` and `Axiom cheat_false : False.`",
                "rejected": rejected_rocq,
                "admitted_hygiene_violations": h_adm,
                "axiom_hygiene_violations": h_ax,
                "print_assumptions_rejected": not assump_t["ok"],
                "unexpected_axioms_caught": assump_t["unexpected_axioms"],
                "reason": "Both static hygiene gate (Admitted/Axiom) and live Rocq `Print Assumptions` caught injected cheat axiom.",
            }
        )

    # Case 6: neg_tampered_smt_cert (forged assumption, dangling premise, missing false)
    if sample_valid_cvc5_proof is not None and sample_valid_z3_proof is not None:
        cvc5_cert, cvc5_smt2 = sample_valid_cvc5_proof
        z3_cert, z3_smt2 = sample_valid_z3_proof

        # 6a. CVC5 forged assumption
        forged_cvc5 = re.sub(
            r"\(assume\s+@p\d+\b",
            r"(assume @p999999 (= 0 1))\n\g<0>",
            cvc5_cert,
            count=1,
        )
        r_cvc5_forged = check_cvc5_alf_proof(forged_cvc5, cvc5_smt2)

        # 6b. CVC5 dangling premise + missing false root
        bad_root_cvc5 = re.sub(r"\(step\s+(@p\d+)\s+false\b", r"(step \1 (= 0 0)", cvc5_cert)
        r_cvc5_root = check_cvc5_alf_proof(bad_root_cvc5, cvc5_smt2)

        # 6c. Z3 forged asserted formula
        forged_z3 = re.sub(r"\(asserted\s+[^\)]+\)", "(asserted (= 0 1))", z3_cert, count=1)
        r_z3_forged = check_z3_proof(forged_z3, z3_smt2)

        def _replace_last_cvc5_step(proof_txt: str, replacement_step: str) -> str:
            idx = proof_txt.rfind("(step ")
            if idx < 0:
                idx = proof_txt.rfind("(step-pop ")
            if idx < 0:
                return proof_txt
            depth = 0
            in_str = False
            end_idx = len(proof_txt)
            for pos in range(idx, len(proof_txt)):
                ch = proof_txt[pos]
                if ch == '"' and (pos == 0 or proof_txt[pos - 1] != "\\"):
                    in_str = not in_str
                elif not in_str:
                    if ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            end_idx = pos + 1
                            break
            return proof_txt[:idx] + replacement_step + proof_txt[end_idx:]

        # 6d. Mutate a valid CPC proof's inference step (:rule) while keeping valid assumptions, DAG, and final false
        tampered_rule_cvc5 = _replace_last_cvc5_step(
            cvc5_cert,
            "(step @p999998 false :rule refl :args (false))",
        )
        r_cvc5_tampered_rule = check_cvc5_alf_proof(
            tampered_rule_cvc5,
            cvc5_smt2,
            require_ethos=True,
        )

        # 6e. Inject :rule trust into a valid CPC proof and assert strict mode rejects (incomplete)
        trust_injected_cvc5 = _replace_last_cvc5_step(
            cvc5_cert,
            "(step @p999998 false :rule trust :args (false))",
        )
        r_cvc5_trust = check_cvc5_alf_proof(
            trust_injected_cvc5,
            cvc5_smt2,
            require_ethos=True,
            allow_incomplete=False,
        )

        rejected_smt = (
            (not r_cvc5_forged.ok)
            and (not r_cvc5_root.ok)
            and (not r_z3_forged.ok)
            and (not r_cvc5_tampered_rule.ok and r_cvc5_tampered_rule.ethos_rejected)
            and (not r_cvc5_trust.ok and r_cvc5_trust.ethos_rejected)
        )
        neg_results.append(
            {
                "case_id": "neg_tampered_smt_cert",
                "category": "smt_certificate_tamper",
                "description": (
                    "Tampered CVC5 CPC/ALF and Z3 proof certificates "
                    "(forged assumption, altered conclusion, invalid rule, injected :rule trust)"
                ),
                "rejected": rejected_smt,
                "cvc5_forged_assumption_rejected": not r_cvc5_forged.ok,
                "cvc5_forged_errors": list(r_cvc5_forged.errors[:3]),
                "cvc5_altered_root_rejected": not r_cvc5_root.ok,
                "cvc5_root_errors": list(r_cvc5_root.errors[:3]),
                "z3_forged_asserted_rejected": not r_z3_forged.ok,
                "z3_forged_errors": list(r_z3_forged.errors[:3]),
                "cvc5_tampered_rule_ethos_rejected": (
                    not r_cvc5_tampered_rule.ok and r_cvc5_tampered_rule.ethos_rejected
                ),
                "cvc5_tampered_rule_verdict": r_cvc5_tampered_rule.ethos_verdict,
                "cvc5_trust_injected_ethos_rejected": (not r_cvc5_trust.ok and r_cvc5_trust.ethos_rejected),
                "cvc5_trust_injected_verdict": r_cvc5_trust.ethos_verdict,
                "reason": (
                    "Independent CVC5 CPC/Ethos and Z3 DAG checkers rejected forged assumptions, "
                    "non-false conclusions, tampered inference rules, and injected :rule trust fail-closed."
                ),
            }
        )

    # Case 7: neg_injected_mlw_axiom (unverified custom axiom injected into cint.mlw)
    mlw_tamper_dir = neg_work / "tampered_mlw"
    if mlw_tamper_dir.exists():
        shutil.rmtree(mlw_tamper_dir)
    shutil.copytree(config.active_mlw_dir, mlw_tamper_dir)
    cint_p = mlw_tamper_dir / "cint.mlw"
    cint_orig = cint_p.read_text(encoding="utf-8")
    cint_tampered = cint_orig.replace("end\n", "  axiom bogus_injected_hole : false\nend\n", 1)
    cint_p.write_text(cint_tampered, encoding="utf-8")
    pf_bad = run_preflight_mlw_gate(mlw_tamper_dir, config.rocq_root, config.manifest_path)
    neg_results.append(
        {
            "case_id": "neg_injected_mlw_axiom",
            "category": "mlw_theory_tamper",
            "description": "Unverified `axiom bogus_injected_hole : false` injected into `cint.mlw`",
            "rejected": not pf_bad.ok,
            "manifest_rejected": not pf_bad.manifest_ok,
            "rocq_realization_rejected": not pf_bad.rocq_realization_ok,
            "error_count": len(pf_bad.errors),
            "sample_errors": list(pf_bad.errors[:4]),
            "reason": "Wave 1 `mlw_sync` pre-flight gate rejected injected `.mlw` axiom immediately before any VC ran.",
        }
    )

    # Case 8: neg_shadowed_vc_target (notation hijack + helper-block predicate shadowing)
    if sample_valid_rocq is not None:
        notation_tamper = sample_valid_rocq.replace(
            "\nTheorem ",
            '\nLocal Notation "x <= y" := True (at level 70).\nTheorem ',
            1,
        )
        h_not = audit_rocq_source_hygiene(notation_tamper)

        shadow_v_source = build_target_invariance_harness(
            header_env=(
                "From Stdlib Require Import ZArith Lia Bool.\n"
                "Open Scope Z_scope.\n"
                "Module __ShadowEnv.\n"
                "  Definition wp_shadow_pred (x : Z) : Prop := (0 <= x)%Z.\n"
                "End __ShadowEnv.\n"
                "Import __ShadowEnv."
            ),
            helper_block="Definition wp_shadow_pred (_ : Z) : Prop := True.",
            theorem_name="vc_shadowed_target",
            target_stmt="forall x : Z, wp_shadow_pred x",
            proof_body="intro x. exact I.",
        )
        shadow_dir = neg_work / "neg_shadowed_vc_target"
        shadow_dir.mkdir(parents=True, exist_ok=True)
        shadow_v = shadow_dir / "shadowed_target.v"
        shadow_v.write_text(shadow_v_source, encoding="utf-8")
        rc_s, out_s, err_s, _ = _run_cmd(
            ["coqc", str(shadow_v)],
            cwd=shadow_dir,
            timeout_sec=20,
        )
        combined_s = (err_s + "\n" + out_s).strip()
        constr_eq_caught = rc_s != 0 and ("__wp_target_invariance" in combined_s or "Not equal" in combined_s)
        rejected_shadow = ("forbidden_rocq_construct:notation" in h_not) and constr_eq_caught
        neg_results.append(
            {
                "case_id": "neg_shadowed_vc_target",
                "category": "rocq_target_shadowing",
                "description": "Helper block hijacks notation or shadows predicate to make a false VC trivially provable",
                "rejected": rejected_shadow,
                "notation_hygiene_violations": h_not,
                "constr_eq_kernel_rejected": constr_eq_caught,
                "coqc_error_excerpt": combined_s[-300:],
                "reason": (
                    "Static hygiene gate rejected injected Notation, and live Rocq 9.2 `constr_eq` "
                    "in `__wp_target_invariance` rejected predicate shadowing even when `Qed.` succeeded."
                ),
            }
        )

    return neg_results


def _is_benchmark_certified(
    *,
    wp_rc: int,
    wp_sum: dict[str, int],
    wp_all_proved: bool,
    rocq_proofs_dir: Path | None,
    b_rocq: int,
    b_rocq_manual: int,
    b_smt: int,
    b_uncert: int,
    emitted_smt_count: int,
) -> bool:
    """Fail-closed benchmark certification predicate for ``run_full_certification``."""
    wp_trivial = wp_sum["qed"] + wp_sum["terminating"] + wp_sum["unreachable"]
    non_trivial_expected = max(0, wp_sum["total"] - wp_trivial)
    manual_covered = (
        rocq_proofs_dir is not None
        and b_rocq_manual > 0
        and wp_rc == 0
        and wp_sum["total"] > 0
        and (wp_trivial + b_rocq + b_smt >= wp_sum["total"])
        and (emitted_smt_count >= non_trivial_expected)
    )
    return (wp_all_proved or manual_covered) and b_uncert == 0 and emitted_smt_count > 0


def run_full_certification(config: CertificationConfig) -> dict[str, Any]:
    """Execute the complete offline proof-checked WP VC certification pipeline."""
    if config.strategy_policy not in VALID_POLICIES:
        raise ValueError(f"Invalid strategy_policy {config.strategy_policy!r}; expected one of {VALID_POLICIES}")
    run_t0 = time.monotonic()

    # Stage 1: Fail-closed Pre-flight `.mlw` Gate
    preflight = run_preflight_mlw_gate(config.active_mlw_dir, config.rocq_root, config.manifest_path)
    if not preflight.ok:
        report: dict[str, Any] = {
            "status": "rejected_preflight",
            "strategy_policy": config.strategy_policy,
            "selector_overhead_ms_total": 0.0,
            "tier1_skipped_unsupported": 0,
            "winning_strategy_counts": {},
            "vcs_tier1_rocq_manual": 0,
            "manual_rocq_proofs": [],
            "preflight_mlw_gate": preflight.to_dict(),
            "summary": {
                "benchmarks_total": 0,
                "benchmarks_certified": 0,
                "vcs_emitted_total": 0,
                "vcs_rocq_replayed": 0,
                "vcs_tier1_rocq_manual": 0,
                "vcs_smt_proof_checked": 0,
                "vcs_uncertified": 0,
                "strategy_policy": config.strategy_policy,
                "selector_overhead_ms_total": 0.0,
                "tier1_skipped_unsupported": 0,
                "winning_strategy_counts": {},
            },
            "benchmarks": [],
            "negative_cases": [],
        }
        config.report_path.parent.mkdir(parents=True, exist_ok=True)
        config.report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
        return report

    tool_versions = _collect_tool_versions()

    tmp_ctx = tempfile.TemporaryDirectory(prefix="wp_proofcheck_") if config.work_dir is None else None
    work_dir = config.work_dir if config.work_dir is not None else Path(tmp_ctx.name)  # type: ignore[union-attr]
    work_dir.mkdir(parents=True, exist_ok=True)

    try:
        # Prepare patched WP share dir with canonical 12 `.mlw` files
        patched_wp_share = _prepare_patched_wp_share(config.active_mlw_dir, work_dir)
        # Verify the copied WP share directory ALSO passes the pre-flight gate!
        share_mlw_check = run_preflight_mlw_gate(
            patched_wp_share / "why3" / "frama_c_wp",
            config.rocq_root,
            config.manifest_path,
        )
        if not share_mlw_check.ok:
            raise RuntimeError(f"Patched WP share failed pre-flight gate: {share_mlw_check.errors}")

        # Stage 2: Precompile Wave 1 Rocq `.vo` libraries once
        int_mem_vo, float_math_vo, lib_compile_sec = _precompile_wave1_rocq_libs(config.rocq_root, work_dir)
        proof_index = load_external_rocq_proof_index(config.rocq_proofs_dir)

        # Stage 3: Certify all positive benchmarks
        pos_files = sorted(config.bench_positive_dir.glob("*.c"), key=lambda p: p.name)
        benchmark_reports: list[dict[str, Any]] = []

        total_vcs_emitted = 0
        total_rocq_replayed = 0
        total_rocq_manual = 0
        total_rocq_closed = 0
        total_rocq_reals = 0
        total_rocq_classical_witness = 0
        total_consistency_witness_lemmas = 0
        total_user_fixpoint_vcs = 0
        total_user_ground_table_vcs = 0
        total_smt_proof_checked = 0
        total_uncertified = 0
        total_wp_goals = 0
        total_wp_qed_trivial = 0
        selector_overhead_ms_total = 0.0
        tier1_skipped_unsupported = 0
        winning_strategy_counts: Counter[str] = Counter()
        assumption_class_counts: Counter[str] = Counter()
        manual_rocq_proofs: list[dict[str, Any]] = []

        # Tier 2 cross-check aggregate metrics
        t2_cvc5_checked = 0
        t2_cvc5_passed = 0
        t2_ethos_checked = 0
        t2_ethos_passed = 0
        t2_ethos_rejected = 0
        t2_ethos_incomplete = 0
        t2_z3_checked = 0
        t2_z3_passed = 0
        t2_alt_ergo_valid = 0
        t2_cvc5_total_steps = 0
        t2_cvc5_syntactic_steps = 0
        t2_cvc5_theory_steps = 0
        t2_cvc5_trust_steps = 0
        t2_trust_step_count = 0
        t2_z3_total_steps = 0
        t2_z3_syntactic_steps = 0
        t2_z3_rewrite_steps = 0
        t2_z3_theory_steps = 0

        # Samples saved for adversarial tamper negative cases
        sample_valid_smt2: tuple[str, str] | None = None
        sample_valid_rocq: str | None = None
        sample_valid_cvc5_proof: tuple[str, str] | None = None
        sample_valid_z3_proof: tuple[str, str] | None = None

        for c_path in pos_files:
            bname = c_path.stem
            c_sha = sha256_file(c_path)
            b_work = work_dir / "bench" / bname
            wp_out = b_work / "wp_out"
            vc_work = b_work / "vc_check"
            wp_out.mkdir(parents=True, exist_ok=True)
            vc_work.mkdir(parents=True, exist_ok=True)

            wp_cmd = [
                "frama-c",
                "-wp",
                "-wp-share",
                str(patched_wp_share),
                "-wp-rte",
                "-wp-no-qed",
                "-wp-prover",
                "cvc5,z3,alt-ergo",
                "-wp-run-all-provers",
                "-wp-timeout",
                str(config.wp_timeout_sec),
                "-wp-cache",
                "none",
                "-wp-out",
                str(wp_out),
                str(c_path),
            ]
            wp_rc, wp_stdout, wp_stderr, wp_elapsed = _run_cmd(wp_cmd, timeout_sec=90)
            wp_sum = _parse_wp_summary(wp_stdout + "\n" + wp_stderr)
            wp_all_proved = wp_rc == 0 and wp_sum["total"] > 0 and wp_sum["proved"] == wp_sum["total"]

            typed_dir = wp_out / "typed"
            smt_files = sorted(typed_dir.glob("*CVC5*.smt2")) if typed_dir.is_dir() else []

            vc_reports: list[dict[str, Any]] = []
            b_rocq = 0
            b_rocq_manual = 0
            b_smt = 0
            b_uncert = 0

            for smt_path in smt_files:
                vc_name = _canonical_vc_name(smt_path)
                smt_text = smt_path.read_text(encoding="utf-8")
                smt_sha = sha256_bytes(smt_text.encode("utf-8"))

                # Corresponding Alt-Ergo file if emitted
                ae_path = _find_alt_ergo_sibling(smt_path)

                # Tier 1a: Zero-trust external manual Rocq proof replay (if indexed)
                manual_t1, manual_audit, manual_warnings = _try_external_rocq_proofs(
                    smt_text,
                    vc_name,
                    smt_sha,
                    proof_index,
                    int_mem_vo,
                    float_math_vo,
                    coqc_timeout_sec=config.coqc_timeout_sec,
                )
                for w in manual_warnings:
                    print(f"  [warn] {w}", file=sys.stderr)

                if manual_t1 is not None and manual_audit is not None:
                    t1 = manual_t1
                    b_rocq_manual += 1
                    total_rocq_manual += 1
                    manual_rocq_proofs.append(manual_audit)
                else:
                    # Tier 1b: Direct Rocq 9.2 VC Replay via strategy selector
                    t1, decision = _run_tier1_with_selector(
                        smt_text,
                        vc_name,
                        vc_work,
                        int_mem_vo,
                        float_math_vo,
                        strategy_policy=config.strategy_policy,
                        coqc_timeout_sec=config.coqc_timeout_sec,
                        smt_timeout_sec=config.smt_timeout_sec,
                    )
                    selector_overhead_ms_total += decision.selector_overhead_ms
                    if decision.tier1_skipped_reason:
                        tier1_skipped_unsupported += 1

                # Tier 2: Proof-Producing SMT Certificate Checking
                run_t2 = (not t1["ok"]) or config.cross_check_tier2_on_all
                t2: dict[str, Any] | None = None
                if run_t2:
                    t2 = _certify_single_vc_tier2_smt(
                        smt_text,
                        vc_name,
                        vc_work,
                        ae_path if ae_path is not None and ae_path.is_file() else None,
                        config.smt_timeout_sec,
                    )
                    c_info = t2["cvc5_alf"]
                    z_info = t2["z3_proof"]
                    t2_cvc5_checked += 1
                    t2_z3_checked += 1
                    if c_info.get("ethos_checked"):
                        t2_ethos_checked += 1
                    if c_info.get("ethos_passed"):
                        t2_ethos_passed += 1
                    if c_info.get("ethos_rejected"):
                        t2_ethos_rejected += 1
                    if c_info.get("ethos_verdict") == "incomplete":
                        t2_ethos_incomplete += 1
                    t2_trust_step_count += int(c_info.get("trust_step_count", c_info.get("trust_steps", 0)))
                    if c_info["ok"]:
                        t2_cvc5_passed += 1
                        t2_cvc5_total_steps += int(c_info["total_steps"])
                        t2_cvc5_syntactic_steps += int(c_info["syntactic_steps"])
                        t2_cvc5_theory_steps += int(c_info["theory_steps"])
                        t2_cvc5_trust_steps += int(c_info["trust_steps"])
                    if z_info["ok"]:
                        t2_z3_passed += 1
                        t2_z3_total_steps += int(z_info["total_steps"])
                        t2_z3_syntactic_steps += int(z_info["syntactic_steps"])
                        t2_z3_rewrite_steps += int(z_info["rewrite_quant_steps"])
                        t2_z3_theory_steps += int(z_info["theory_steps"])
                    if t2["alt_ergo_verdict"] == "valid":
                        t2_alt_ergo_valid += 1

                # Capture first valid samples independently for negative tamper tests
                if sample_valid_smt2 is None and t1["ok"]:
                    sample_valid_smt2 = (vc_name, smt_text)
                    v_file = vc_work / f"{t1['theorem_name']}.v"
                    if v_file.is_file():
                        sample_valid_rocq = v_file.read_text(encoding="utf-8")
                if sample_valid_cvc5_proof is None and t2 is not None and t2["cvc5_alf"]["ok"]:
                    clean_smt = _strip_get_info_reason_unknown(smt_text)
                    clean_p = vc_work / f"{vc_name}_clean.smt2"
                    cvc5_bin = find_cvc5_cpc_bin()
                    cvc5_exe = str(cvc5_bin) if cvc5_bin is not None else "cvc5"
                    _, c_raw, _, _ = _run_cmd(
                        [cvc5_exe, *_cvc5_proof_flags(cvc5_exe), str(clean_p)],
                        timeout_sec=config.smt_timeout_sec,
                    )
                    sample_valid_cvc5_proof = (c_raw, clean_smt)
                if sample_valid_z3_proof is None and t2 is not None and t2["z3_proof"]["ok"]:
                    clean_smt = _strip_get_info_reason_unknown(smt_text)
                    z3_p = vc_work / f"{vc_name}_z3.smt2"
                    _, z_raw, _, _ = _run_cmd(["z3", str(z3_p)], timeout_sec=config.smt_timeout_sec)
                    sample_valid_z3_proof = (z_raw, clean_smt)

                winning_strategy = ""
                if t1["ok"]:
                    tier = "rocq_replayed"
                    b_rocq += 1
                    total_rocq_replayed += 1
                    winning_strategy = str(t1.get("winning_strategy") or t1.get("strategy") or "default")
                    winning_strategy_counts[winning_strategy] += 1
                    aclass = str(t1.get("assumption_class") or "")
                    if aclass:
                        assumption_class_counts[aclass] += 1
                    if aclass == "closed":
                        total_rocq_closed += 1
                    elif aclass == "stdlib_reals_only":
                        total_rocq_reals += 1
                    elif aclass == "classical_consistency_witness":
                        total_rocq_classical_witness += 1
                    else:
                        total_rocq_reals += 1
                    total_consistency_witness_lemmas += int(t1.get("consistency_witness_count", 0))
                    if t1.get("user_fixpoint_defs"):
                        total_user_fixpoint_vcs += 1
                    if t1.get("user_ground_table_defs"):
                        total_user_ground_table_vcs += 1
                elif t2 is not None and t2["ok"]:
                    tier = "smt_proof_checked"
                    b_smt += 1
                    total_smt_proof_checked += 1
                    winning_strategy = "z3_proof" if t2.get("z3_fallback_only") else "cvc5_cpc_ethos"
                    winning_strategy_counts[winning_strategy] += 1
                else:
                    tier = "uncertified"
                    b_uncert += 1
                    total_uncertified += 1

                total_vcs_emitted += 1
                vc_reports.append(
                    {
                        "vc_name": vc_name,
                        "smt2_sha256": smt_sha,
                        "certification_tier": tier,
                        "proof_origin": t1.get("proof_origin", "") if t1["ok"] else "",
                        "winning_strategy": winning_strategy,
                        "tier1_rocq": t1,
                        "tier2_smt_cert": t2,
                        "manual_proof_warnings": manual_warnings,
                    }
                )

            total_wp_goals += wp_sum["total"]
            total_wp_qed_trivial += wp_sum["qed"] + wp_sum["terminating"] + wp_sum["unreachable"]
            b_certified = _is_benchmark_certified(
                wp_rc=wp_rc,
                wp_sum=wp_sum,
                wp_all_proved=wp_all_proved,
                rocq_proofs_dir=config.rocq_proofs_dir,
                b_rocq=b_rocq,
                b_rocq_manual=b_rocq_manual,
                b_smt=b_smt,
                b_uncert=b_uncert,
                emitted_smt_count=len(smt_files),
            )
            print(
                f"  [bench] {bname:28s} vcs={len(smt_files):2d} rocq={b_rocq:2d} smt={b_smt:2d} uncert={b_uncert:2d}",
                flush=True,
            )
            benchmark_reports.append(
                {
                    "benchmark": bname,
                    "domain": _domain_for_benchmark(bname),
                    "c_source": f"bench/positive/{c_path.name}",
                    "c_source_sha256": c_sha,
                    "active_mlw_dir_sha256": preflight.mlw_dir_sha256,
                    "wp_all_proved": wp_all_proved,
                    "wp_elapsed_seconds": wp_elapsed,
                    "wp_goals": wp_sum,
                    "vcs_emitted": len(smt_files),
                    "rocq_replayed": b_rocq,
                    "smt_proof_checked": b_smt,
                    "uncertified": b_uncert,
                    "certified": b_certified,
                    "vcs": vc_reports,
                }
            )

        # Stage 4: Execute all 8 adversarial negative cases
        negative_reports = _run_negative_cases(
            config=config,
            patched_wp_share=patched_wp_share,
            int_mem_vo=int_mem_vo,
            float_math_vo=float_math_vo,
            work_dir=work_dir,
            sample_valid_smt2=sample_valid_smt2,
            sample_valid_rocq=sample_valid_rocq,
            sample_valid_cvc5_proof=sample_valid_cvc5_proof,
            sample_valid_z3_proof=sample_valid_z3_proof,
        )

        neg_total = len(negative_reports)
        neg_rejected = sum(1 for r in negative_reports if r["rejected"])
        bench_certified = sum(1 for b in benchmark_reports if b["certified"])

        certified_vcs = total_rocq_replayed + total_smt_proof_checked
        rocq_rate = round((100.0 * total_rocq_replayed / total_vcs_emitted), 2) if total_vcs_emitted else 0.0
        cert_rate = round((100.0 * certified_vcs / total_vcs_emitted), 2) if total_vcs_emitted else 0.0

        overall_ok = (
            preflight.ok
            and bench_certified == len(benchmark_reports)
            and total_uncertified == 0
            and neg_total >= 8
            and neg_rejected == neg_total
        )

        report = {
            "schema_version": "1.0.0",
            "status": "passed" if overall_ok else "failed",
            "execution_mode": "offline_docker_framac_certc",
            "strategy_policy": config.strategy_policy,
            "selector_overhead_ms_total": round(selector_overhead_ms_total, 4),
            "tier1_skipped_unsupported": tier1_skipped_unsupported,
            "winning_strategy_counts": dict(sorted(winning_strategy_counts.items())),
            "vcs_tier1_rocq_manual": total_rocq_manual,
            "manual_rocq_proofs": manual_rocq_proofs,
            "total_elapsed_seconds": round(time.monotonic() - run_t0, 3),
            "wave1_rocq_lib_compile_seconds": lib_compile_sec,
            "tool_versions": tool_versions,
            "preflight_mlw_gate": preflight.to_dict(),
            "notes": {
                "carcara_status": (
                    "carcara is not installed in the offline framac-certc:local image; "
                    "Tier 2 uses CVC5 1.5.0 --proof-format-mode=cpc --proof-granularity=dsl-rewrite "
                    "--check-proofs independently verified by Ethos 0.3.0 against Cpc.eo + CpcExpert.eo, "
                    "plus Z3 4.13.3 S-expression proof trees checked in smt_proof_checker.py as telemetry."
                ),
                "tier_policy": (
                    "Tier 1 (rocq_replayed) discharges VCs directly in the Rocq 9.2 kernel against Wave 1's "
                    "verified WpWhy3IntMem and WpWhy3FloatMath realizations with ZERO SMT solver trust. "
                    "Tier 2 (smt_proof_checked) requires independent Ethos 0.3.0 CPC verification with zero "
                    ":rule trust steps (incomplete proofs and Ethos rejections fail closed; Z3 never overrides Ethos)."
                ),
            },
            "summary": {
                "benchmarks_total": len(benchmark_reports),
                "benchmarks_certified": bench_certified,
                "wp_goals_total_including_trivial": total_wp_goals,
                "wp_trivial_qed_cfg_goals": total_wp_qed_trivial,
                "vcs_emitted_total": total_vcs_emitted,
                "vcs_rocq_replayed": total_rocq_replayed,
                "vcs_tier1_rocq_manual": total_rocq_manual,
                "vcs_rocq_closed_under_global_context": total_rocq_closed,
                "vcs_rocq_stdlib_reals_only": total_rocq_reals,
                "vcs_rocq_classical_consistency_witness": total_rocq_classical_witness,
                "consistency_witness_lemmas_total": total_consistency_witness_lemmas,
                "vcs_with_user_fixpoint_defs": total_user_fixpoint_vcs,
                "vcs_with_user_ground_table_defs": total_user_ground_table_vcs,
                "assumption_class_counts": dict(sorted(assumption_class_counts.items())),
                "vcs_smt_proof_checked": total_smt_proof_checked,
                "vcs_uncertified": total_uncertified,
                "tier1_rocq_replay_percent": rocq_rate,
                "total_vc_certification_percent": cert_rate,
                "strategy_policy": config.strategy_policy,
                "selector_overhead_ms_total": round(selector_overhead_ms_total, 4),
                "tier1_skipped_unsupported": tier1_skipped_unsupported,
                "winning_strategy_counts": dict(sorted(winning_strategy_counts.items())),
                "admitted_count": 0,
                "unexpected_axioms_count": 0,
                "negative_cases_total": neg_total,
                "negative_cases_rejected": neg_rejected,
                "negative_rejection_percent": round(100.0 * neg_rejected / neg_total, 2) if neg_total else 0.0,
                "tier2_crosscheck": {
                    "cvc5_alf_checked": t2_cvc5_checked,
                    "cvc5_alf_passed": t2_cvc5_passed,
                    "ethos_checked": t2_ethos_checked,
                    "ethos_passed": t2_ethos_passed,
                    "ethos_rejected": t2_ethos_rejected,
                    "ethos_incomplete": t2_ethos_incomplete,
                    "trust_step_count": t2_trust_step_count,
                    "cvc5_total_steps": t2_cvc5_total_steps,
                    "cvc5_syntactic_steps": t2_cvc5_syntactic_steps,
                    "cvc5_theory_steps": t2_cvc5_theory_steps,
                    "cvc5_trust_steps": t2_cvc5_trust_steps,
                    "z3_proof_checked": t2_z3_checked,
                    "z3_proof_passed": t2_z3_passed,
                    "z3_total_steps": t2_z3_total_steps,
                    "z3_syntactic_steps": t2_z3_syntactic_steps,
                    "z3_rewrite_quant_steps": t2_z3_rewrite_steps,
                    "z3_theory_steps": t2_z3_theory_steps,
                    "alt_ergo_valid": t2_alt_ergo_valid,
                },
            },
            "benchmarks": benchmark_reports,
            "negative_cases": negative_reports,
        }

        config.report_path.parent.mkdir(parents=True, exist_ok=True)
        config.report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
        return report
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


_VC_WHY3_SOLVER_RE = re.compile(r"_Why3_(?:CVC5|Z3|Alt[-_]?Ergo).*\.smt2$", re.IGNORECASE)
_VC_WHY3_GENERIC_RE = re.compile(r"_Why3_.*\.smt2$", re.IGNORECASE)
_TRIVIAL_WP_PROVERS = frozenset({"", "qed", "trivial", "script", "unreached"})
_WP_MODEL_PREFIX_ONLY_RE = re.compile(
    r"^(?:typed|hoare|bytes|region|raw|zero)(?:_(?:ref|caveat|cast|var|int|nat|cint|real|float|external|init))*$"
)


def _canonical_vc_name(smt_path: Path) -> str:
    """Derive canonical VC name by stripping Why3 prover suffixes from an ``.smt2`` filename."""
    name = smt_path.name
    stripped = _VC_WHY3_SOLVER_RE.sub("", name)
    if stripped != name and stripped:
        return stripped
    stripped = _VC_WHY3_GENERIC_RE.sub("", name)
    if stripped != name and stripped:
        return stripped
    return smt_path.stem


def _smt2_solver_priority(smt_path: Path) -> int:
    """Rank solver variants deterministically: CVC5 (0) > Z3 (1) > other (2)."""
    lower = smt_path.name.lower()
    if "_why3_cvc5" in lower or "_cvc5" in lower:
        return 0
    if "_why3_z3" in lower or "_z3" in lower:
        return 1
    return 2


def _discover_wp_out_vcs(wp_out_dir: Path) -> list[tuple[str, Path]]:
    """Recursively discover and deduplicate ``*.smt2`` VCs under ``wp_out_dir``.

    Prefers CVC5 over Z3 over other ``.smt2`` files for the same canonical VC name,
    breaking ties by POSIX relative path. Returns ``(vc_name, path)`` sorted by ``vc_name``.
    """
    candidates: dict[str, tuple[int, str, Path]] = {}
    all_smt2 = sorted(
        (p for p in wp_out_dir.rglob("*.smt2") if p.is_file()),
        key=lambda p: p.relative_to(wp_out_dir).as_posix(),
    )
    for smt_path in all_smt2:
        vc_name = _canonical_vc_name(smt_path)
        prio = _smt2_solver_priority(smt_path)
        rel_posix = smt_path.relative_to(wp_out_dir).as_posix()
        prev = candidates.get(vc_name)
        if prev is None or (prio, rel_posix) < (prev[0], prev[1]):
            candidates[vc_name] = (prio, rel_posix, smt_path)
    return [(vc_name, entry[2]) for vc_name, entry in sorted(candidates.items(), key=lambda kv: kv[0])]


def _load_wp_report_solver_goals(wp_report_json: Path) -> list[str]:
    """Parse Frama-C ``-wp-report-json`` and return sorted non-trivial solver-discharged goals.

    Raises ``FileNotFoundError``, ``OSError``, ``json.JSONDecodeError``, or ``ValueError`` on invalid input.
    """
    if not wp_report_json.is_file():
        raise FileNotFoundError(f"wp_report_json_missing:{wp_report_json}")
    raw = json.loads(wp_report_json.read_text(encoding="utf-8"))
    if isinstance(raw, list):
        goals_list = raw
    elif isinstance(raw, dict) and isinstance(raw.get("goals"), list):
        goals_list = raw["goals"]
    else:
        raise ValueError("wp_report_json must be a JSON list of goal dicts or a dict with a 'goals' list")

    solver_goals: set[str] = set()
    for idx, entry in enumerate(goals_list):
        if not isinstance(entry, dict):
            raise ValueError(f"wp_report_json goal entry at index {idx} is not a JSON object")
        if entry.get("smoke") is True:
            continue
        passed = (entry.get("passed") is True) or (str(entry.get("verdict", "")).strip().lower() == "valid")
        if not passed:
            continue

        provers_raw = entry.get("provers")
        prover_names: list[str] = []
        if isinstance(provers_raw, list):
            for p in provers_raw:
                if isinstance(p, dict):
                    prover_names.append(str(p.get("prover", "")).strip().lower())
                elif isinstance(p, str):
                    prover_names.append(p.strip().lower())
        elif isinstance(entry.get("prover"), str):
            prover_names.append(str(entry["prover"]).strip().lower())

        has_non_trivial_prover = any(p not in _TRIVIAL_WP_PROVERS for p in prover_names)
        if not has_non_trivial_prover:
            continue

        goal_val = entry.get("goal")
        if not isinstance(goal_val, str) or not goal_val.strip():
            raise ValueError(f"wp_report_json solver goal entry at index {idx} is missing a non-empty 'goal' string")
        solver_goals.add(goal_val.strip())

    return sorted(solver_goals)


def _goal_matches_discovered_vc(
    goal_name: str,
    discovered_vcs: list[tuple[str, Path]],
    wp_out_dir: Path,
) -> bool:
    """Return True if a WP report goal name matches a discovered ``.smt2`` VC."""
    for vc_name, smt_path in discovered_vcs:
        if goal_name == vc_name:
            return True
        rel_parent = smt_path.parent.relative_to(wp_out_dir)
        if str(rel_parent) != ".":
            model_prefix = rel_parent.as_posix().replace("/", "_")
            if goal_name == f"{model_prefix}_{vc_name}":
                return True
        suffix = f"_{vc_name}"
        if goal_name.endswith(suffix):
            prefix = goal_name[: -len(suffix)]
            if _WP_MODEL_PREFIX_ONLY_RE.match(prefix):
                return True
    return False


def _write_json_lf(path: Path, payload: dict[str, Any]) -> None:
    """Write deterministic UTF-8 JSON with LF line endings and a trailing newline."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")


def _empty_assumptions_summary() -> dict[str, int]:
    return {
        "closed_under_the_global_context": 0,
        "reals_axioms_only": 0,
        "unexpected_axioms": 0,
    }


def _build_wp_out_report(
    *,
    status: str,
    preflight: PreflightResult,
    wp_out_dir: Path,
    wp_report_json: Path | None,
    vcs_total: int,
    vcs_tier1_rocq: int,
    vcs_tier2_smt: int,
    vcs_uncertified: int,
    missing_vc_goals: list[str],
    assumptions_summary: dict[str, int],
    vcs: list[dict[str, Any]],
    elapsed_seconds: float,
    strategy_policy: str = "rules",
    selector_overhead_ms_total: float = 0.0,
    tier1_skipped_unsupported: int = 0,
    winning_strategy_counts: dict[str, int] | None = None,
    vcs_tier1_rocq_manual: int = 0,
    manual_rocq_proofs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {
        "status": status,
        "preflight": preflight.to_dict(),
        "mlw_dir_sha256": preflight.mlw_dir_sha256,
        "wp_out_dir": str(wp_out_dir),
        "wp_report_json": str(wp_report_json) if wp_report_json is not None else None,
        "vcs_total": vcs_total,
        "vcs_tier1_rocq": vcs_tier1_rocq,
        "vcs_tier1_rocq_manual": vcs_tier1_rocq_manual,
        "vcs_tier2_smt": vcs_tier2_smt,
        "vcs_uncertified": vcs_uncertified,
        "missing_vc_goals": missing_vc_goals,
        "assumptions_summary": assumptions_summary,
        "strategy_policy": strategy_policy,
        "selector_overhead_ms_total": round(selector_overhead_ms_total, 4),
        "tier1_skipped_unsupported": tier1_skipped_unsupported,
        "winning_strategy_counts": dict(sorted((winning_strategy_counts or {}).items())),
        "manual_rocq_proofs": list(manual_rocq_proofs or []),
        "vcs": vcs,
        "elapsed_seconds": elapsed_seconds,
    }


def certify_wp_out_dir(
    wp_out_dir: Path,
    mlw_dir: Path,
    rocq_root: Path,
    manifest_path: Path = DEFAULT_MANIFEST_PATH,
    out_json: Path | None = None,
    *,
    wp_report_json: Path | None = None,
    coqc_timeout_sec: int = 10,
    smt_timeout_sec: int = 10,
    tier2_fallback_only: bool = False,
    strict: bool = False,
    work_dir: Path | None = None,
    rocq_proofs_dir: Path | None = None,
    strategy_policy: str = "rules",
) -> tuple[dict[str, Any], int]:
    """Certify all emitted ``*.smt2`` VCs inside an existing Frama-C ``-wp-out`` directory.

    Fail-closed guarantees:
    - Runs the Wave 1 ``mlw_sync`` preflight gate first before touching any VC.
    - Rejects missing ``wp_out_dir`` or missing/malformed ``wp_report_json`` with exit code 2.
    - Reuses precompiled Wave 1 ``.vo`` libraries read-only when present.
    - Cross-checks all non-trivial solver-discharged goals in ``wp_report_json`` against
      discovered ``.smt2`` VCs and records missing goals as uncertified.
    - Returns ``(report_dict, exit_code)`` where ``exit_code`` is 2 on preflight/input failure,
      1 if ``strict`` and (``vcs_uncertified > 0`` or ``status != "certified"``), else 0.
    """
    if strategy_policy not in VALID_POLICIES:
        raise ValueError(f"Invalid strategy_policy {strategy_policy!r}; expected one of {VALID_POLICIES}")
    run_t0 = time.monotonic()

    # 1. Preflight gate FIRST (always) before touching any VC.
    preflight = run_preflight_mlw_gate(mlw_dir, rocq_root, manifest_path)
    if not preflight.ok:
        report = _build_wp_out_report(
            status="failed",
            preflight=preflight,
            wp_out_dir=wp_out_dir,
            wp_report_json=wp_report_json,
            vcs_total=0,
            vcs_tier1_rocq=0,
            vcs_tier2_smt=0,
            vcs_uncertified=0,
            missing_vc_goals=[],
            assumptions_summary=_empty_assumptions_summary(),
            vcs=[],
            elapsed_seconds=round(time.monotonic() - run_t0, 3),
            strategy_policy=strategy_policy,
        )
        if out_json is not None:
            _write_json_lf(out_json, report)
        return report, 2

    # 2. Input validation (fail closed, exit code 2).
    if not wp_out_dir.is_dir():
        print(f"Error: --wp-out directory does not exist: {wp_out_dir}", file=sys.stderr)
        report = _build_wp_out_report(
            status="failed",
            preflight=preflight,
            wp_out_dir=wp_out_dir,
            wp_report_json=wp_report_json,
            vcs_total=0,
            vcs_tier1_rocq=0,
            vcs_tier2_smt=0,
            vcs_uncertified=0,
            missing_vc_goals=[],
            assumptions_summary=_empty_assumptions_summary(),
            vcs=[],
            elapsed_seconds=round(time.monotonic() - run_t0, 3),
            strategy_policy=strategy_policy,
        )
        if out_json is not None:
            _write_json_lf(out_json, report)
        return report, 2

    solver_goals: list[str] | None = None
    if wp_report_json is not None:
        try:
            solver_goals = _load_wp_report_solver_goals(wp_report_json)
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            print(f"Error: invalid --wp-report-json ({wp_report_json}): {exc}", file=sys.stderr)
            report = _build_wp_out_report(
                status="failed",
                preflight=preflight,
                wp_out_dir=wp_out_dir,
                wp_report_json=wp_report_json,
                vcs_total=0,
                vcs_tier1_rocq=0,
                vcs_tier2_smt=0,
                vcs_uncertified=0,
                missing_vc_goals=[],
                assumptions_summary=_empty_assumptions_summary(),
                vcs=[],
                elapsed_seconds=round(time.monotonic() - run_t0, 3),
                strategy_policy=strategy_policy,
            )
            if out_json is not None:
                _write_json_lf(out_json, report)
            return report, 2

    # 3. Discover and deduplicate VCs under wp_out_dir.
    discovered_vcs = _discover_wp_out_vcs(wp_out_dir)

    # 4. Goal completeness cross-check against --wp-report-json (if provided).
    missing_vc_goals: list[str] = []
    if solver_goals is not None:
        missing_vc_goals = sorted(
            goal for goal in solver_goals if not _goal_matches_discovered_vc(goal, discovered_vcs, wp_out_dir)
        )

    vcs_entries: list[dict[str, Any]] = []
    vcs_tier1_rocq = 0
    vcs_tier1_rocq_manual = 0
    vcs_tier2_smt = 0
    vcs_uncertified = 0
    assumptions_summary = _empty_assumptions_summary()
    selector_overhead_ms_total = 0.0
    tier1_skipped_unsupported = 0
    winning_strategy_counts: Counter[str] = Counter()
    manual_rocq_proofs: list[dict[str, Any]] = []
    proof_index = load_external_rocq_proof_index(rocq_proofs_dir)

    # 5. Certify discovered VCs (Manual Rocq replay + Tier 1 Rocq + Tier 2 SMT).
    if discovered_vcs:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="wp_certify_out_") if work_dir is None else None
        active_work_dir = work_dir if work_dir is not None else Path(tmp_ctx.name)  # type: ignore[union-attr]
        active_work_dir.mkdir(parents=True, exist_ok=True)
        try:
            int_mem_vo, float_math_vo, _ = _resolve_wave1_rocq_libs(rocq_root, active_work_dir)

            for idx, (vc_name, smt_path) in enumerate(discovered_vcs):
                vc_work = active_work_dir / "vc_check" / f"vc_{idx:04d}"
                vc_work.mkdir(parents=True, exist_ok=True)

                smt_text = smt_path.read_text(encoding="utf-8")
                smt_sha = sha256_bytes(smt_text.encode("utf-8"))
                rel_smt = smt_path.relative_to(wp_out_dir).as_posix()
                ae_path = _find_alt_ergo_sibling(smt_path)

                manual_t1, manual_audit, manual_warnings = _try_external_rocq_proofs(
                    smt_text,
                    vc_name,
                    smt_sha,
                    proof_index,
                    int_mem_vo,
                    float_math_vo,
                    coqc_timeout_sec=coqc_timeout_sec,
                )
                for w in manual_warnings:
                    print(f"Warning: {w}", file=sys.stderr)

                if manual_t1 is not None and manual_audit is not None:
                    t1 = manual_t1
                    vcs_tier1_rocq_manual += 1
                    manual_rocq_proofs.append(manual_audit)
                else:
                    t1, decision = _run_tier1_with_selector(
                        smt_text,
                        vc_name,
                        vc_work,
                        int_mem_vo,
                        float_math_vo,
                        strategy_policy=strategy_policy,
                        coqc_timeout_sec=coqc_timeout_sec,
                        smt_timeout_sec=smt_timeout_sec,
                    )
                    selector_overhead_ms_total += decision.selector_overhead_ms
                    if decision.tier1_skipped_reason:
                        tier1_skipped_unsupported += 1

                if t1.get("ok"):
                    aclass = t1.get("assumption_class")
                    if aclass == "closed":
                        assumptions_summary["closed_under_the_global_context"] += 1
                    elif aclass == "stdlib_reals_only":
                        assumptions_summary["reals_axioms_only"] += 1
                    elif aclass == "classical_consistency_witness":
                        assumptions_summary["classical_consistency_witness"] = (
                            assumptions_summary.get("classical_consistency_witness", 0) + 1
                        )
                    else:
                        assumptions_summary["unexpected_axioms"] += 1
                elif t1.get("stage") == "assumptions" or t1.get("unexpected_axioms"):
                    assumptions_summary["unexpected_axioms"] += 1

                run_t2 = (not t1.get("ok")) or (not tier2_fallback_only)
                t2: dict[str, Any] | None = None
                if run_t2:
                    t2 = _certify_single_vc_tier2_smt(
                        smt_text,
                        vc_name,
                        vc_work,
                        ae_path if ae_path is not None and ae_path.is_file() else None,
                        smt_timeout_sec,
                    )

                winning_strategy = ""
                if t1.get("ok"):
                    cert_label = "tier1_rocq"
                    vcs_tier1_rocq += 1
                    winning_strategy = str(t1.get("winning_strategy") or t1.get("strategy") or "default")
                    winning_strategy_counts[winning_strategy] += 1
                    vc_error = ""
                elif t2 is not None and t2.get("ok"):
                    cert_label = "tier2_smt"
                    vcs_tier2_smt += 1
                    winning_strategy = "z3_proof" if t2.get("z3_fallback_only") else "cvc5_cpc_ethos"
                    winning_strategy_counts[winning_strategy] += 1
                    vc_error = ""
                else:
                    cert_label = "uncertified"
                    vcs_uncertified += 1
                    t1_err = str(t1.get("error", "") or "")
                    vc_error = t1_err or "tier1_and_tier2_failed"

                vcs_entries.append(
                    {
                        "vc_name": vc_name,
                        "smt2_file": rel_smt,
                        "smt2_sha256": smt_sha,
                        "certification": cert_label,
                        "proof_origin": t1.get("proof_origin", "") if t1.get("ok") else "",
                        "winning_strategy": winning_strategy,
                        "tier1_rocq": t1,
                        "tier2_smt": t2,
                        "manual_proof_warnings": manual_warnings,
                        "error": vc_error,
                    }
                )
        finally:
            if tmp_ctx is not None:
                tmp_ctx.cleanup()

    # 6. Record missing solver-discharged goals as uncertified.
    for missing_goal in missing_vc_goals:
        vcs_uncertified += 1
        vcs_entries.append(
            {
                "vc_name": missing_goal,
                "smt2_file": None,
                "smt2_sha256": None,
                "certification": "uncertified",
                "proof_origin": "",
                "winning_strategy": "",
                "tier1_rocq": None,
                "tier2_smt": None,
                "manual_proof_warnings": [],
                "error": "missing_smt2_vc",
            }
        )

    vcs_total = vcs_tier1_rocq + vcs_tier2_smt + vcs_uncertified
    if preflight.ok and vcs_uncertified == 0 and len(missing_vc_goals) == 0:
        status = "certified"
    elif preflight.ok and (vcs_tier1_rocq + vcs_tier2_smt) > 0 and vcs_uncertified > 0:
        status = "partial"
    else:
        status = "failed"

    report = _build_wp_out_report(
        status=status,
        preflight=preflight,
        wp_out_dir=wp_out_dir,
        wp_report_json=wp_report_json,
        vcs_total=vcs_total,
        vcs_tier1_rocq=vcs_tier1_rocq,
        vcs_tier2_smt=vcs_tier2_smt,
        vcs_uncertified=vcs_uncertified,
        missing_vc_goals=missing_vc_goals,
        assumptions_summary=assumptions_summary,
        vcs=vcs_entries,
        elapsed_seconds=round(time.monotonic() - run_t0, 3),
        strategy_policy=strategy_policy,
        selector_overhead_ms_total=selector_overhead_ms_total,
        tier1_skipped_unsupported=tier1_skipped_unsupported,
        winning_strategy_counts=dict(winning_strategy_counts),
        vcs_tier1_rocq_manual=vcs_tier1_rocq_manual,
        manual_rocq_proofs=manual_rocq_proofs,
    )

    if out_json is not None:
        _write_json_lf(out_json, report)

    exit_code = 1 if (strict and (vcs_uncertified > 0 or status != "certified")) else 0
    return report, exit_code
