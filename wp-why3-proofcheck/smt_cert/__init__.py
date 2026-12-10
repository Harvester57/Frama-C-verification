"""Proof-checked Frama-C WP VC certification engine (Tier 1 Rocq + Tier 2 SMT proof checking)."""

from .sexpr import SExpr, SExprAtom, SExprError, SExprList, parse_sexprs
from .smt_proof_checker import (
    SmtProofCheckResult,
    check_cvc5_alf_proof,
    check_z3_proof,
    extract_smt2_assertions,
)
from .vc_to_rocq import (
    ALLOWED_REALS_AXIOMS,
    RocqTranslationResult,
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    translate_smt2_vc_to_rocq,
)
from .wp_certify import (
    CertificationConfig,
    PreflightResult,
    run_full_certification,
    run_preflight_mlw_gate,
)

__all__ = [
    "ALLOWED_REALS_AXIOMS",
    "CertificationConfig",
    "PreflightResult",
    "RocqTranslationResult",
    "SExpr",
    "SExprAtom",
    "SExprError",
    "SExprList",
    "SmtProofCheckResult",
    "audit_rocq_assumptions",
    "audit_rocq_source_hygiene",
    "check_cvc5_alf_proof",
    "check_z3_proof",
    "extract_smt2_assertions",
    "parse_sexprs",
    "run_full_certification",
    "run_preflight_mlw_gate",
    "translate_smt2_vc_to_rocq",
]
