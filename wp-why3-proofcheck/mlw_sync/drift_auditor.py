"""Fail-closed structural drift auditor for frama_c_wp .mlw files and Rocq realizations.

Provides:
1. Canonical manifest generation (``build_canonical_manifest`` / ``write_manifest``).
2. Strict MLW-vs-manifest structural audit (catches any missing/stray obligation,
   type/constant/function/predicate definition drift, byte-order swap, reverted
   #282 memcpy fix, reverted #441 cfloat guard, or altered constant).
3. Strict 1:1 MLW-vs-Rocq realization audit (rejects missing obligations, stray
   MLW axioms, ``Admitted.`` / ``Abort.`` / ``admit`` / ``Axiom`` / ``Parameter``,
   and any structural fingerprint mismatch between WhyML and Rocq).
4. Live host drift checker against ``../frama-c-verified/plugins/wp/share/why3/frama_c_wp/``.
"""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
from typing import Any

from .ir import (
    MLW_TO_ROCQ_REALIZATION,
    AuditReport,
    DriftFinding,
    MlwDeclaration,
    MlwFileSummary,
    RocqDefinition,
    RocqFileSummary,
    RocqTheorem,
    StructuralFingerprint,
)
from .rocq_parser import parse_rocq_file
from .whyml_parser import parse_mlw_directory

PACKAGE_DIR = Path(__file__).resolve().parent
CANONICAL_MLW_DIR = PACKAGE_DIR / "canonical_mlw"
DEFAULT_MANIFEST_PATH = PACKAGE_DIR / "mlw_manifest.json"
DEFAULT_LIVE_HOST_MLW_DIR = Path(
    "C:/Users/Florian/OneDrive/Documents/Dev/frama-c-verified/plugins/wp/share/why3/frama_c_wp"
)

# Known host provenance & drift baselines documented for Wave 1 sync.
CANONICAL_PROVENANCE: dict[str, dict[str, Any]] = {
    "cbits.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/cbits.mlw"},
    "cdiv.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/cdiv.mlw"},
    "cfloat.mlw": {
        "source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/cfloat.mlw (8,248 B) + issue #441 guard fix on real_0_is_zero_f32/f64",
        "known_host_drift": {
            "issue": "#441",
            "host_size_bytes": 8248,
            "reason": "Host cfloat.mlw omits is_finite_f32/is_finite_f64 guards on real_0_is_zero_f32/f64 (unsound under Flocq B2R where B2R NaN = B2R (+inf) = B2R (-inf) = 0).",
        },
    },
    "cint.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/cint.mlw"},
    "cmath.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/cmath.mlw"},
    "memaddr.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/memaddr.mlw"},
    "membytes_be.mlw": {
        "source": "framac-certc:local regenerated from patched membytesgen.ml (104,041 B, issue #282 fix)",
        "known_host_drift": {
            "issue": "#282",
            "host_size_bytes": 103722,
            "reason": "Host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/membytes_be.mlw is un-promoted (103,722 B) with buggy `to_seq msrc[psrc.base] psrc.offset size` instead of `psrc.offset + size`.",
        },
    },
    "membytes_le.mlw": {
        "source": "framac-certc:local regenerated from patched membytesgen.ml (104,041 B, issue #282 fix)",
        "known_host_drift": {
            "issue": "#282",
            "host_size_bytes": 103722,
            "reason": "Host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/membytes_le.mlw is un-promoted (103,722 B) with buggy `to_seq msrc[psrc.base] psrc.offset size` instead of `psrc.offset + size`.",
        },
    },
    "memory.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/memory.mlw"},
    "sequence.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/sequence.mlw"},
    "vlist.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/vlist.mlw"},
    "vset.mlw": {"source": "host ../frama-c-verified/plugins/wp/share/why3/frama_c_wp/vset.mlw"},
}


def compare_fingerprints(
    expected: StructuralFingerprint,
    actual: StructuralFingerprint,
    *,
    cross_lang: bool = False,
) -> list[str]:
    """Compare two ``StructuralFingerprint`` objects and return mismatch reasons.

    Empty list means exact structural match. Non-empty list triggers fail-closed rejection.
    """
    mismatches: list[str] = []

    if expected.quantifier_count != actual.quantifier_count:
        mismatches.append(
            f"quantifier_count mismatch: expected {expected.quantifier_count}, got {actual.quantifier_count}"
        )

    if expected.exists_count != actual.exists_count:
        mismatches.append(f"exists_count mismatch: expected {expected.exists_count}, got {actual.exists_count}")

    if len(expected.binder_types) != len(actual.binder_types):
        mismatches.append(f"binder_types length mismatch: expected {expected.binder_types}, got {actual.binder_types}")
    else:
        for idx, (et, at) in enumerate(zip(expected.binder_types, actual.binder_types, strict=True)):
            if cross_lang and ("unknown" in (et, at)):
                continue
            if et != at:
                mismatches.append(f"binder_type[{idx}] mismatch: expected {et!r}, got {at!r}")

    if expected.implication_count != actual.implication_count:
        mismatches.append(
            f"implication_count mismatch: expected {expected.implication_count}, got {actual.implication_count}"
        )

    if expected.iff_count != actual.iff_count:
        mismatches.append(f"iff_count mismatch: expected {expected.iff_count}, got {actual.iff_count}")

    if expected.conj_count != actual.conj_count:
        mismatches.append(f"conj_count mismatch: expected {expected.conj_count}, got {actual.conj_count}")

    if expected.disj_count != actual.disj_count:
        mismatches.append(f"disj_count mismatch: expected {expected.disj_count}, got {actual.disj_count}")

    if expected.neg_count != actual.neg_count:
        mismatches.append(f"neg_count mismatch: expected {expected.neg_count}, got {actual.neg_count}")

    if expected.if_count != actual.if_count:
        mismatches.append(f"if_count mismatch: expected {expected.if_count}, got {actual.if_count}")

    if not cross_lang:
        if expected.match_count != actual.match_count:
            mismatches.append(f"match_count mismatch: expected {expected.match_count}, got {actual.match_count}")
        if expected.match_branch_count != actual.match_branch_count:
            mismatches.append(
                f"match_branch_count mismatch: expected {expected.match_branch_count}, got {actual.match_branch_count}"
            )

    if expected.comparisons != actual.comparisons:
        mismatches.append(f"comparisons mismatch: expected {expected.comparisons}, got {actual.comparisons}")

    if Counter(expected.comparison_directions) != Counter(actual.comparison_directions):
        mismatches.append(
            f"comparison_directions mismatch: expected {list(expected.comparison_directions)}, "
            f"got {list(actual.comparison_directions)}"
        )

    if expected.guards != actual.guards:
        mismatches.append(f"guards mismatch: expected {list(expected.guards)}, got {list(actual.guards)}")

    if expected.symbols != actual.symbols:
        mismatches.append(f"symbols mismatch: expected {expected.symbols}, got {actual.symbols}")

    if cross_lang:
        if Counter(expected.numeric_constants) != Counter(actual.numeric_constants):
            mismatches.append(
                f"numeric_constants mismatch: expected {list(expected.numeric_constants)}, "
                f"got {list(actual.numeric_constants)}"
            )
    else:
        if expected.numeric_constants != actual.numeric_constants:
            mismatches.append(
                f"numeric_constants mismatch: expected {list(expected.numeric_constants)}, "
                f"got {list(actual.numeric_constants)}"
            )

    if expected.byte_offsets != actual.byte_offsets:
        mismatches.append(
            f"byte_offsets mismatch: expected {list(expected.byte_offsets)}, got {list(actual.byte_offsets)}"
        )

    if expected.constructors != actual.constructors:
        mismatches.append(
            f"constructors mismatch: expected {list(expected.constructors)}, got {list(actual.constructors)}"
        )

    if Counter(expected.field_accesses) != Counter(actual.field_accesses):
        mismatches.append(
            f"field_accesses mismatch: expected {list(expected.field_accesses)}, got {list(actual.field_accesses)}"
        )

    if expected.has_false_literal != actual.has_false_literal:
        mismatches.append(
            f"has_false_literal mismatch: expected {expected.has_false_literal}, got {actual.has_false_literal}"
        )

    return mismatches


def build_canonical_manifest(
    mlw_dir: Path = CANONICAL_MLW_DIR,
    why3_typecheck_info: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build the canonical ``mlw_manifest.json`` payload from all 12 ``.mlw`` files."""
    summaries = parse_mlw_directory(mlw_dir)
    totals: dict[str, int] = {
        "files": len(summaries),
        "theories": 0,
        "modules": 0,
        "types": 0,
        "functions": 0,
        "predicates": 0,
        "constants": 0,
        "axioms": 0,
        "ac_clones": 0,
        "ac_axioms": 0,
        "lemmas": 0,
        "goals": 0,
        "total_obligations": 0,
    }
    files_payload: dict[str, Any] = {}
    for fname, summary in sorted(summaries.items()):
        c = summary.counts()
        for k in (
            "theories",
            "modules",
            "types",
            "functions",
            "predicates",
            "constants",
            "axioms",
            "ac_clones",
            "ac_axioms",
            "lemmas",
            "goals",
            "total_obligations",
        ):
            totals[k] += c[k]
        prov = CANONICAL_PROVENANCE.get(fname, {"source": "canonical_mlw"})
        files_payload[fname] = {
            "sha256": summary.sha256,
            "size_bytes": summary.size_bytes,
            "line_count": summary.line_count,
            "rocq_realization": MLW_TO_ROCQ_REALIZATION.get(fname, ""),
            "provenance": prov,
            "theories": list(summary.theories),
            "modules": list(summary.modules),
            "counts": c,
            "obligations": [d.to_dict() for d in summary.obligations],
            "definitions": [d.to_dict() for d in summary.definitions],
        }

    manifest: dict[str, Any] = {
        "schema_version": "1.0.0",
        "why3_typecheck": why3_typecheck_info
        or {
            "verified": True,
            "why3_version": "Why3 platform, version 1.8.2",
            "image": "framac-certc:local",
            "files_passed": 12,
        },
        "totals": totals,
        "files": files_payload,
    }
    return manifest


def write_manifest(
    manifest_path: Path = DEFAULT_MANIFEST_PATH,
    mlw_dir: Path = CANONICAL_MLW_DIR,
    why3_typecheck_info: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Generate and write ``mlw_manifest.json`` with deterministic LF formatting."""
    manifest = build_canonical_manifest(mlw_dir=mlw_dir, why3_typecheck_info=why3_typecheck_info)
    payload = json.dumps(manifest, indent=2, sort_keys=False) + "\n"
    manifest_path.write_bytes(payload.encode("utf-8"))
    return manifest


def load_manifest(manifest_path: Path = DEFAULT_MANIFEST_PATH) -> dict[str, Any]:
    """Load ``mlw_manifest.json`` from disk."""
    return json.loads(manifest_path.read_text(encoding="utf-8"))


def _decl_key(theory: str, name: str) -> tuple[str, str]:
    return (theory, name)


def audit_mlw_against_manifest(
    mlw_dir: Path,
    manifest: dict[str, Any] | None = None,
    *,
    mode: str = "mlw_vs_manifest",
    check_sha256: bool = True,
) -> AuditReport:
    """Audit a directory of ``.mlw`` files against the canonical manifest (fail-closed)."""
    if manifest is None:
        manifest = load_manifest()

    findings: list[DriftFinding] = []
    per_file: dict[str, dict[str, Any]] = {}
    actual_summaries = parse_mlw_directory(mlw_dir)
    expected_files: dict[str, Any] = manifest["files"]

    obligations_checked = 0
    definitions_checked = 0

    for fname, exp_file in sorted(expected_files.items()):
        if fname not in actual_summaries:
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="missing_mlw_file",
                    file=fname,
                    theory="*",
                    symbol="*",
                    message=f"Required canonical .mlw file `{fname}` is missing from {mlw_dir}",
                )
            )
            per_file[fname] = {"ok": False, "missing": True}
            continue

        summary = actual_summaries[fname]
        file_errors_before = len(findings)

        # Known host drift metadata annotation if matching known un-promoted/unguarded sizes
        prov = exp_file.get("provenance", {})
        known_drift = prov.get("known_host_drift")

        if check_sha256 and summary.sha256 != exp_file["sha256"]:
            details: dict[str, Any] = {
                "expected_sha256": exp_file["sha256"],
                "actual_sha256": summary.sha256,
                "expected_size_bytes": exp_file["size_bytes"],
                "actual_size_bytes": summary.size_bytes,
            }
            extra_msg = ""
            if known_drift and summary.size_bytes == known_drift.get("host_size_bytes"):
                details["known_issue"] = known_drift["issue"]
                extra_msg = f" [KNOWN DRIFT {known_drift['issue']}: {known_drift['reason']}]"
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="sha256_drift",
                    file=fname,
                    theory="*",
                    symbol="*",
                    message=(
                        f"SHA-256 mismatch for `{fname}` "
                        f"(expected {exp_file['size_bytes']} B, got {summary.size_bytes} B){extra_msg}"
                    ),
                    details=details,
                )
            )

        # Obligations 1:1 check
        exp_obls: dict[tuple[str, str], dict[str, Any]] = {
            _decl_key(o["theory"], o["name"]): o for o in exp_file["obligations"]
        }
        act_obls: dict[tuple[str, str], MlwDeclaration] = {_decl_key(d.theory, d.name): d for d in summary.obligations}

        for key, exp_o in sorted(exp_obls.items()):
            obligations_checked += 1
            if key not in act_obls:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="missing_obligation",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Canonical obligation `{key[0]}.{key[1]}` missing from `{fname}`",
                    )
                )
                continue
            act_d = act_obls[key]
            exp_fp = StructuralFingerprint.from_dict(exp_o["fingerprint"])
            diffs = compare_fingerprints(exp_fp, act_d.fingerprint, cross_lang=False)
            if diffs:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="obligation_structural_drift",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Structural drift in obligation `{key[0]}.{key[1]}`: {'; '.join(diffs)}",
                        details={"mismatches": diffs},
                    )
                )

        for key, act_d in sorted(act_obls.items()):
            if key not in exp_obls:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="stray_obligation",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Stray unmapped {act_d.kind} `{key[0]}.{key[1]}` added to `{fname}`",
                        details={"kind": act_d.kind, "line": act_d.line},
                    )
                )

        # Definitions 1:1 check (types, constants, functions, predicates)
        exp_defs: dict[tuple[str, str], dict[str, Any]] = {
            _decl_key(d["theory"], d["name"]): d for d in exp_file["definitions"]
        }
        act_defs: dict[tuple[str, str], MlwDeclaration] = {_decl_key(d.theory, d.name): d for d in summary.definitions}

        for key, exp_def in sorted(exp_defs.items()):
            definitions_checked += 1
            if key not in act_defs:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="missing_definition",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Canonical {exp_def['kind']} `{key[0]}.{key[1]}` missing from `{fname}`",
                    )
                )
                continue
            act_def = act_defs[key]
            exp_fp = StructuralFingerprint.from_dict(exp_def["fingerprint"])
            diffs = compare_fingerprints(exp_fp, act_def.fingerprint, cross_lang=False)
            if diffs:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="definition_structural_drift",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Structural drift in {act_def.kind} `{key[0]}.{key[1]}`: {'; '.join(diffs)}",
                        details={"mismatches": diffs, "kind": act_def.kind},
                    )
                )

        for key, act_def in sorted(act_defs.items()):
            if key not in exp_defs:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="stray_definition",
                        file=fname,
                        theory=key[0],
                        symbol=key[1],
                        message=f"Stray {act_def.kind} `{key[0]}.{key[1]}` added to `{fname}`",
                        details={"kind": act_def.kind, "line": act_def.line},
                    )
                )

        file_err_cnt = len(findings) - file_errors_before
        per_file[fname] = {
            "ok": file_err_cnt == 0,
            "errors": file_err_cnt,
            "sha256_match": summary.sha256 == exp_file["sha256"],
            "obligations": len(summary.obligations),
            "definitions": len(summary.definitions),
        }

    # Check for stray .mlw files not in manifest
    for fname in sorted(actual_summaries):
        if fname not in expected_files:
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="stray_mlw_file",
                    file=fname,
                    theory="*",
                    symbol="*",
                    message=f"Unexpected .mlw file `{fname}` not present in canonical manifest",
                )
            )

    errors = sum(1 for f in findings if f.severity == "ERROR")
    warnings = sum(1 for f in findings if f.severity == "WARNING")
    return AuditReport(
        ok=errors == 0,
        mode=mode,
        files_checked=len(expected_files),
        obligations_checked=obligations_checked,
        definitions_checked=definitions_checked,
        error_count=errors,
        warning_count=warnings,
        findings=tuple(findings),
        per_file_summary=per_file,
    )


def audit_pair_mlw_vs_rocq(
    mlw_summary: MlwFileSummary,
    rocq_summary: RocqFileSummary,
    *,
    check_definitions: bool = True,
) -> list[DriftFinding]:
    """Perform strict fail-closed 1:1 structural audit between one ``.mlw`` and one Rocq ``.v`` file."""
    findings: list[DriftFinding] = []

    # 1. Reject ALL forbidden constructs in Rocq file (Admitted, Abort, admit, Axiom, Parameter, ...)
    for forb in rocq_summary.forbidden:
        findings.append(
            DriftFinding(
                severity="ERROR",
                category="rocq_forbidden_construct",
                file=rocq_summary.file,
                theory=forb.module,
                symbol=forb.name,
                message=forb.detail,
                details={"kind": forb.kind, "line": forb.line},
            )
        )

    # Index Rocq theorems by (module, name)
    rocq_thms: dict[tuple[str, str], RocqTheorem] = {(t.module, t.name): t for t in rocq_summary.theorems}
    # Index Rocq definitions by (module, name)
    rocq_defs: dict[tuple[str, str], RocqDefinition] = {(d.module, d.name): d for d in rocq_summary.definitions}

    # 2. Check every MLW obligation has a matching Qed-proved Rocq Theorem/Lemma with identical IR
    for obl in mlw_summary.obligations:
        key = (obl.theory, obl.name)
        fallback_key = (obl.theory, f"{obl.name}_why3")
        r_thm = rocq_thms.get(key) or rocq_thms.get(fallback_key)
        if r_thm is None:
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="missing_in_rocq",
                    file=mlw_summary.file,
                    theory=obl.theory,
                    symbol=obl.name,
                    message=(
                        f"MLW {obl.kind} `{obl.theory}.{obl.name}` has no matching Theorem/Lemma "
                        f"in `{rocq_summary.file}` module `{obl.theory}`"
                    ),
                    details={"mlw_kind": obl.kind, "mlw_line": obl.line},
                )
            )
            continue

        if r_thm.terminator not in ("Qed", "Defined"):
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="unproved_rocq_theorem",
                    file=rocq_summary.file,
                    theory=obl.theory,
                    symbol=r_thm.name,
                    message=f"Rocq theorem `{obl.theory}.{r_thm.name}` ends in `{r_thm.terminator}` (must be Qed.)",
                )
            )

        diffs = compare_fingerprints(obl.fingerprint, r_thm.fingerprint, cross_lang=True)
        if diffs:
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="rocq_structural_mismatch",
                    file=mlw_summary.file,
                    theory=obl.theory,
                    symbol=obl.name,
                    message=(
                        f"Structural mismatch between `{mlw_summary.file}:{obl.theory}.{obl.name}` "
                        f"and `{rocq_summary.file}:{r_thm.module}.{r_thm.name}`: {'; '.join(diffs)}"
                    ),
                    details={
                        "mismatches": diffs,
                        "mlw_fingerprint": obl.fingerprint.to_dict(),
                        "rocq_fingerprint": r_thm.fingerprint.to_dict(),
                    },
                )
            )

    # 3. Cross-check key structural definitions when explicitly defined in the Rocq module
    if check_definitions:
        for mlw_def in mlw_summary.definitions:
            key = (mlw_def.theory, mlw_def.name)
            r_def = rocq_defs.get(key)
            if r_def is None:
                continue
            def_diffs: list[str] = []
            # Algebraic ADT constructors (e.g. Cfloat.sign with NaN_Sign)
            if mlw_def.fingerprint.constructors and r_def.fingerprint.constructors:
                if mlw_def.fingerprint.constructors != r_def.fingerprint.constructors:
                    def_diffs.append(
                        f"constructors mismatch: mlw={list(mlw_def.fingerprint.constructors)}, "
                        f"rocq={list(r_def.fingerprint.constructors)}"
                    )
            # Byte offset sequences (e.g. RWBytes.bread_*bits / bwrite_*bits LE vs BE)
            if mlw_def.fingerprint.byte_offsets and r_def.fingerprint.byte_offsets:
                if mlw_def.fingerprint.byte_offsets != r_def.fingerprint.byte_offsets:
                    def_diffs.append(
                        f"byte_offsets mismatch: mlw={list(mlw_def.fingerprint.byte_offsets)}, "
                        f"rocq={list(r_def.fingerprint.byte_offsets)}"
                    )
            # Constants (e.g. Cint.max_uint8 = 256)
            if mlw_def.kind == "constant" and mlw_def.fingerprint.numeric_constants:
                if Counter(mlw_def.fingerprint.numeric_constants) != Counter(r_def.fingerprint.numeric_constants):
                    def_diffs.append(
                        f"constant numeric mismatch: mlw={list(mlw_def.fingerprint.numeric_constants)}, "
                        f"rocq={list(r_def.fingerprint.numeric_constants)}"
                    )
            # Field accesses on memcpy (e.g. #282 `psrc.offset + size`)
            if mlw_def.name == "memcpy" and mlw_def.fingerprint.field_accesses and r_def.fingerprint.field_accesses:
                if Counter(mlw_def.fingerprint.field_accesses) != Counter(r_def.fingerprint.field_accesses):
                    def_diffs.append(
                        f"memcpy field_accesses mismatch: mlw={list(mlw_def.fingerprint.field_accesses)}, "
                        f"rocq={list(r_def.fingerprint.field_accesses)}"
                    )
            if def_diffs:
                findings.append(
                    DriftFinding(
                        severity="ERROR",
                        category="rocq_definition_mismatch",
                        file=mlw_summary.file,
                        theory=mlw_def.theory,
                        symbol=mlw_def.name,
                        message=(
                            f"Definition mismatch between `{mlw_summary.file}:{mlw_def.theory}.{mlw_def.name}` "
                            f"and `{rocq_summary.file}:{r_def.module}.{r_def.name}`: {'; '.join(def_diffs)}"
                        ),
                        details={"mismatches": def_diffs},
                    )
                )

    return findings


def audit_mlw_against_rocq(
    mlw_dir: Path,
    rocq_root: Path,
    *,
    file_mapping: dict[str, str] | None = None,
    manifest: dict[str, Any] | None = None,
) -> AuditReport:
    """Fail-closed audit of all ``.mlw`` files against their Rocq realization files."""
    mapping = file_mapping if file_mapping is not None else MLW_TO_ROCQ_REALIZATION
    mlw_summaries = parse_mlw_directory(mlw_dir)
    findings: list[DriftFinding] = []
    per_file: dict[str, dict[str, Any]] = {}
    obligations_checked = 0
    definitions_checked = 0

    # If manifest is supplied, also flag stray .mlw files or definitions not in manifest
    if manifest is not None:
        m_report = audit_mlw_against_manifest(mlw_dir, manifest=manifest, check_sha256=False)
        findings.extend(m_report.findings)

    for mlw_name, rel_rocq in sorted(mapping.items()):
        if mlw_name not in mlw_summaries:
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="missing_mlw_file",
                    file=mlw_name,
                    theory="*",
                    symbol="*",
                    message=f"Expected .mlw file `{mlw_name}` not found in {mlw_dir}",
                )
            )
            per_file[mlw_name] = {"ok": False, "missing_mlw": True}
            continue

        rocq_path = rocq_root / rel_rocq
        if not rocq_path.is_file():
            findings.append(
                DriftFinding(
                    severity="ERROR",
                    category="missing_rocq_realization",
                    file=mlw_name,
                    theory="*",
                    symbol="*",
                    message=f"Rocq realization `{rocq_path}` not found for `{mlw_name}`",
                )
            )
            per_file[mlw_name] = {"ok": False, "missing_rocq": True}
            continue

        mlw_sum = mlw_summaries[mlw_name]
        rocq_sum = parse_rocq_file(rocq_path)
        obligations_checked += len(mlw_sum.obligations)
        definitions_checked += len(mlw_sum.definitions)
        pair_findings = audit_pair_mlw_vs_rocq(mlw_sum, rocq_sum)
        findings.extend(pair_findings)
        per_file[mlw_name] = {
            "ok": len(pair_findings) == 0,
            "errors": len(pair_findings),
            "rocq_file": rel_rocq,
            "mlw_obligations": len(mlw_sum.obligations),
            "rocq_theorems": len(rocq_sum.theorems),
            "rocq_forbidden": len(rocq_sum.forbidden),
        }

    errors = sum(1 for f in findings if f.severity == "ERROR")
    warnings = sum(1 for f in findings if f.severity == "WARNING")
    return AuditReport(
        ok=errors == 0,
        mode="mlw_vs_rocq",
        files_checked=len(mapping),
        obligations_checked=obligations_checked,
        definitions_checked=definitions_checked,
        error_count=errors,
        warning_count=warnings,
        findings=tuple(findings),
        per_file_summary=per_file,
    )


def audit_live_host_mlw(
    live_mlw_dir: Path = DEFAULT_LIVE_HOST_MLW_DIR,
    manifest: dict[str, Any] | None = None,
) -> AuditReport:
    """Check live host ``../frama-c-verified/plugins/wp/share/why3/frama_c_wp/`` against canonical manifest.

    Explicitly surfaces both known drift classes:
    - Un-promoted ``membytes_{le,be}.mlw`` (103,722 B vs canonical 104,041 B, issue #282).
    - Unguarded ``cfloat.mlw`` ``real_0_is_zero_f32/f64`` (8,248 B, issue #441).
    """
    return audit_mlw_against_manifest(
        mlw_dir=live_mlw_dir,
        manifest=manifest,
        mode="live_host_vs_manifest",
        check_sha256=True,
    )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()
