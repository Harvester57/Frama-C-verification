"""Gate 6b: Declarative rocq_report.json assembly and failure-report writer."""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Any

from .assumptions import AssumptionsResult
from .build import BuildResult
from .config import BridgeSpec, StageConfig
from .coq_parse import extract_theorem_statement, extract_theorems
from .extraction import ExtractionResult
from .hygiene import HygieneResult
from .ocaml_check import OcamlResult
from .witnesses import WitnessesResult


def _probe_versions(cfg: StageConfig) -> tuple[str, str]:
    rocq_ver = subprocess.check_output(list(cfg.rocq_version_cmd), text=True).splitlines()[0].strip()
    ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()
    return rocq_ver, ocaml_ver


def _parse_dune_composition(rocq_dir: Path, include_siblings: bool) -> dict[str, Any]:
    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
    theories = tm.group(1).split() if tm else []
    siblings = [t for t in theories if t.endswith("Verified")]
    externals = [t for t in theories if not t.endswith("Verified")]
    if include_siblings:
        return {"sibling_theories": siblings, "external_libraries": externals}
    return {"external_libraries": externals}


def _build_bridge(spec: BridgeSpec, assumptions: AssumptionsResult) -> dict[str, Any]:
    bridge_file = spec.file
    bridge_mod = spec.module or (bridge_file[:-2] if bridge_file.endswith(".v") else "")
    bridge_counts = assumptions.class_counts_by_file.get(bridge_file, {"closed": 0, "reals": 0, "reals_compcert": 0})

    computed: dict[str, Any] = dict(spec.static_fields)
    if bridge_file:
        computed["bridge_theorem_count"] = assumptions.theorems_by_file.get(bridge_file, 0)
        computed["bridge_lemma_count"] = assumptions.lemmas_by_file.get(bridge_file, 0)
        computed["closed_count"] = bridge_counts["closed"]
        computed["stdlib_reals_only_count"] = bridge_counts["reals"]
        computed["stdlib_reals_and_compcert_count"] = bridge_counts["reals_compcert"]
        computed["compcert_parameter_theorems"] = [
            t for t in assumptions.reals_compcert_theorems if t.startswith(f"{bridge_mod}.")
        ]
    computed["zero_custom_axioms"] = not assumptions.unexpected_axioms
    computed["zero_axioms"] = not assumptions.unexpected_axioms

    # Multi-file theorem/lemma counts (e.g. cil-clight-bridge).
    for key_prefix, file_spec in spec.file_counts.items():
        fname = file_spec["file"]
        computed[f"{key_prefix}_theorem_count"] = assumptions.theorems_by_file.get(fname, 0)
        computed[f"{key_prefix}_lemma_count"] = assumptions.lemmas_by_file.get(fname, 0)

    # Dynamic theorem-statement scans (e.g. exec_stmt_theorems, theorems_naming_*).
    if bridge_file and spec.statement_scans:
        btext = assumptions.stripped_sources.get(bridge_file, "")
        bthms = extract_theorems(btext)
        for scan_key, scan_cfg in spec.statement_scans.items():
            pattern = str(scan_cfg["pattern"])
            kind = str(scan_cfg.get("kind", "list"))  # "list" | "count"
            matched: list[str] = []
            for thm in bthms:
                stmt = extract_theorem_statement(btext, thm)
                if stmt is not None and re.search(pattern, stmt):
                    matched.append(thm)
            computed[scan_key] = len(matched) if kind == "count" else matched

    if spec.key_order:
        return {k: computed[k] for k in spec.key_order if k in computed}
    return computed


def build_report(
    cfg: StageConfig,
    rocq_dir: Path,
    hygiene: HygieneResult,
    build: BuildResult,
    assumptions: AssumptionsResult,
    extraction: ExtractionResult,
    ocaml: OcamlResult,
    witnesses: WitnessesResult,
    *,
    versions: tuple[str, str] | None = None,
) -> dict[str, Any]:
    """Assemble the exact `rocq_report.json` dictionary for `cfg`."""
    rocq_ver, ocaml_ver = versions if versions is not None else _probe_versions(cfg)
    r = cfg.report

    total_theorems = sum(assumptions.theorems_by_file.values())
    total_lemmas = sum(assumptions.lemmas_by_file.values())
    total_loc = sum(assumptions.rocq_loc_by_file.values())

    extracted_files_list = list(r.extracted_files)
    if not extracted_files_list:
        mods = [cfg.extraction.core_module] + ([cfg.extraction.diff_module] if cfg.extraction.diff_module else [])
        extracted_files_list = [f"extracted/{m}.{ext}" for m in mods for ext in ("ml", "mli")] + list(cfg.hygiene.shims)

    # Nested report schema (apron-glue-verified, multidim-glue-verified).
    if r.schema == "nested":
        pool: dict[str, Any] = {
            "track": "B",
            "tool": "rocq",
            "rocq_version": rocq_ver,
            "ocaml_version": ocaml_ver,
            "status": "passed",
            "gates_passed": len(cfg.gates),
            "gates_total": len(cfg.gates),
            "build_seconds": build.build_time_seconds,
            "admitted_count": hygiene.admitted_count,
            "zarith_shim_sha256": hygiene.zarith_shim_sha256,
            "theorems_total": total_theorems,
            "lemmas_total": total_lemmas,
            "proved_statements_total": total_theorems + total_lemmas,
            "lines_total": total_loc,
            "theorems_by_file": assumptions.theorems_by_file,
            "lemmas_by_file": assumptions.lemmas_by_file,
            "lines_by_file": assumptions.rocq_loc_by_file,
            "axiom_audit": {
                "closed_under_global_context": len(assumptions.closed_theorems),
                "stdlib_4_axioms_only": len(assumptions.reals_theorems),
                "stdlib_4_plus_compcert_events": len(assumptions.reals_compcert_theorems),
                "unexpected_axioms": assumptions.unexpected_axioms,
            },
            "extraction": extraction.extracted_stats,
            "negative_witnesses": witnesses.negative_witnesses,
            "notes": witnesses.notes,
        }
        if extraction.diff_parity is not None:
            pool["extraction_directives_identical"] = True
            pool["extraction_directive_count"] = extraction.diff_parity.directive_count
            pool["core_blocks_in_diff_module"] = extraction.diff_parity.core_blocks_in_diff_module
            pool["frama_c_facing_operations"] = extraction.diff_parity.core_operations
            pool["diff_harness_operations"] = extraction.diff_parity.diff_operations
        pool.update(r.static_fields)
        if r.key_order:
            return {k: pool[k] for k in r.key_order if k in pool}
        return pool

    # Flat schemas (standard_v2, standard_v1, loc_by_file, early_flat).
    pool = {
        "track": "B",
        "tool": "rocq",
        "module": r.module_name,
        "status": "passed",
        "gates": list(cfg.gates),
        "gates_passed": len(cfg.gates),
        "rocq_version": rocq_ver,
        "ocaml_version": ocaml_ver,
        "build_time_seconds": build.build_time_seconds,
        "admitted_count": hygiene.admitted_count,
        "section_scoped_declarations": hygiene.section_scoped_declarations,
        "zero_axioms": not assumptions.unexpected_axioms,
        "axiom_check_status": "closed_under_global_context",
        "zero_custom_axioms": not assumptions.unexpected_axioms,
        "zero_compcert_parameters_core": assumptions.zero_compcert_parameters_core,
        "zero_axioms_core": assumptions.zero_axioms_core,
        "zero_obj_magic": True,
        "zero_assert_false": True,
        "zero_physical_equality": True,
        "zero_mutable_refs": True,
        "zero_rdefinitions_extracted": True,
        "zero_classical_extracted": True,
        "zero_float_primitives": True,
        "float_shims_extracted": False,
        "floating_point_shims_extracted": False,
        "shim_identical_to_fval": hygiene.shim_identical_to_fval,
        "shims_identical_to_fval": hygiene.shim_identical_to_fval,
        "zarith_shim_identical_to_fval": hygiene.shim_identical_to_fval,
        "shim_sha256": hygiene.shim_sha256,
        "zarith_shim_sha256": hygiene.zarith_shim_sha256,
        "extraction_identical_to_committed": True,
        "extraction_byte_identical_to_committed": True,
        "extracted_sha256": extraction.extracted_sha256,
        "exported_operations_count": ocaml.exported_operations_count,
        "api_exported_ops": ocaml.exported_operations_count,
        "verified_operations_count": ocaml.verified_operations_count,
        "upstream_operations_count": ocaml.upstream_operations_count,
        "smoke_checks": ocaml.smoke_checks,
        "assumptions_checked": assumptions.assumptions_checked,
        "closed_under_global_context_count": len(assumptions.closed_theorems),
        "stdlib_reals_only_count": len(assumptions.reals_theorems),
        "stdlib_reals_and_compcert_count": len(assumptions.reals_compcert_theorems),
        "allowed_stdlib_reals_axioms": assumptions.allowed_reals_axioms,
        "upstream_compcert_parameters": assumptions.upstream_compcert_parameters,
        "unexpected_axioms": assumptions.unexpected_axioms,
        "assumption_file_max_class": assumptions.file_max_class,
        "assumption_class_counts_by_file": assumptions.class_counts_by_file,
        "class_counts_by_file": assumptions.class_counts_by_file,
        "closed_under_global_context_theorems": assumptions.closed_theorems,
        "stdlib_reals_only_theorems": assumptions.reals_theorems,
        "stdlib_reals_and_compcert_theorems": assumptions.reals_compcert_theorems,
        "allowed_reals_theorems": assumptions.reals_theorems,
        "allowed_reals_compcert_theorems": assumptions.reals_compcert_theorems,
        "theorem_count": total_theorems,
        "lemma_count": total_lemmas,
        "total_proved_statements": total_theorems + total_lemmas,
        "theorems_by_file": assumptions.theorems_by_file,
        "lemmas_by_file": assumptions.lemmas_by_file,
        "rocq_loc_total": total_loc,
        "rocq_loc_by_file": assumptions.rocq_loc_by_file,
        "loc_by_file": assumptions.rocq_loc_by_file,
        "ocaml_loc": extraction.ocaml_loc,
        "negative_witness_classes": witnesses.negative_witness_classes,
        "negative_witness_count": witnesses.negative_witness_count,
        "negative_witness_ids_by_class": witnesses.negative_witness_ids_by_class,
        "negative_witnesses": witnesses.negative_witnesses,
        "negative_witness_details": witnesses.negative_witness_details,
        "negative_witnesses_without_refutation": witnesses.negative_witnesses_without_refutation,
        "live_defect_count": witnesses.live_defect_count,
        "live_defect_ids": witnesses.live_defect_ids,
        "live_defects": witnesses.live_defects,
        "precondition_witnesses": witnesses.precondition_witnesses,
        "design_trap_theorems": witnesses.design_trap_theorems,
        "diff_report": witnesses.diff_report,
        "notes": witnesses.notes,
        "ocaml_compile_ok": True,
        "signature_check_ok": True,
        "smoke_test_ok": True,
        "extracted_files": extracted_files_list,
    }

    if r.warning_count_key:
        pool[r.warning_count_key] = build.stage_warning_count

    if r.include_composition:
        if r.composition_static:
            pool["composition"] = dict(r.composition_static)
        else:
            pool["composition"] = _parse_dune_composition(rocq_dir, r.composition_include_siblings)

    for bspec in r.bridges:
        pool[bspec.report_key] = _build_bridge(bspec, assumptions)

    if extraction.diff_parity is not None:
        pool["extraction_directives_identical"] = True
        pool["extraction_directive_count"] = extraction.diff_parity.directive_count
        pool["core_blocks_in_diff_module"] = extraction.diff_parity.core_blocks_in_diff_module
        if extraction.diff_parity.core_blocks_alpha_renamed is not None:
            pool["core_blocks_alpha_renamed"] = extraction.diff_parity.core_blocks_alpha_renamed
        pool["frama_c_facing_operations"] = extraction.diff_parity.core_operations
        pool["diff_harness_operations"] = extraction.diff_parity.diff_operations

    pool.update(r.static_fields)

    if r.key_order:
        missing = [k for k in r.key_order if k not in pool]
        if missing:
            raise KeyError(f"Report key_order names unknown field(s): {missing}")
        return {k: pool[k] for k in r.key_order}

    return pool


def write_report(path: Path, report: dict[str, Any]) -> None:
    """Write `rocq_report.json` with 2-space indent and trailing LF."""
    path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")


def write_failure_report(path: Path, failed_gate: int, failed_gate_name: str) -> None:
    """Write the standard failure-mode `rocq_report.json`."""
    payload = {
        "track": "B",
        "tool": "rocq",
        "status": "failed",
        "failed_gate": failed_gate,
        "failed_gate_name": failed_gate_name,
    }
    write_report(path, payload)
