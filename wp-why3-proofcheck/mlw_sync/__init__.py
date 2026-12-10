"""Canonical WhyML .mlw snapshot, parser, Rocq realization parser, and drift auditor."""

from .drift_auditor import (
    CANONICAL_MLW_DIR,
    DEFAULT_LIVE_HOST_MLW_DIR,
    DEFAULT_MANIFEST_PATH,
    audit_live_host_mlw,
    audit_mlw_against_manifest,
    audit_mlw_against_rocq,
    audit_pair_mlw_vs_rocq,
    build_canonical_manifest,
    compare_fingerprints,
    load_manifest,
    write_manifest,
)
from .formula_fingerprint import fingerprint_formula
from .ir import (
    MLW_TO_ROCQ_REALIZATION,
    AuditReport,
    DriftFinding,
    MlwDeclaration,
    MlwFileSummary,
    RocqDefinition,
    RocqFileSummary,
    RocqForbiddenItem,
    RocqTheorem,
    StructuralFingerprint,
    strip_nested_comments,
)
from .rocq_parser import parse_rocq_file, parse_rocq_text
from .whyml_parser import parse_mlw_directory, parse_mlw_file, parse_mlw_text

__all__ = [
    "AuditReport",
    "CANONICAL_MLW_DIR",
    "DEFAULT_LIVE_HOST_MLW_DIR",
    "DEFAULT_MANIFEST_PATH",
    "DriftFinding",
    "MLW_TO_ROCQ_REALIZATION",
    "MlwDeclaration",
    "MlwFileSummary",
    "RocqDefinition",
    "RocqFileSummary",
    "RocqForbiddenItem",
    "RocqTheorem",
    "StructuralFingerprint",
    "audit_live_host_mlw",
    "audit_mlw_against_manifest",
    "audit_mlw_against_rocq",
    "audit_pair_mlw_vs_rocq",
    "build_canonical_manifest",
    "compare_fingerprints",
    "fingerprint_formula",
    "load_manifest",
    "parse_mlw_directory",
    "parse_mlw_file",
    "parse_mlw_text",
    "parse_rocq_file",
    "parse_rocq_text",
    "strip_nested_comments",
    "write_manifest",
]
