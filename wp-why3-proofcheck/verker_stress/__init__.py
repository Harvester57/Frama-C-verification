"""Standalone offline VerKer external VC stress-test package for ``wp-why3-proofcheck``."""

from __future__ import annotations

from .runner import VerkerStressConfig, run_verker_stress
from .why3_prover_patch import patch_why3_z3_5x_conf

__all__ = [
    "VerkerStressConfig",
    "patch_why3_z3_5x_conf",
    "run_verker_stress",
]
