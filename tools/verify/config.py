"""Declarative per-stage configuration loader for stage.toml."""

from __future__ import annotations

import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

DEFAULT_GATES: tuple[str, ...] = (
    "source_hygiene",
    "clean_build",
    "assumption_audit",
    "extraction_hygiene",
    "ocaml_compile_and_smoke",
    "negative_witnesses_and_report",
)

DEFAULT_ALLOWED_REALS_AXIOMS: tuple[str, ...] = (
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
)

DEFAULT_UPSTREAM_COMPCERT_PARAMETERS: tuple[str, ...] = (
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
)

DEFAULT_FORBIDDEN_KEYWORDS: tuple[str, ...] = (
    "Admitted",
    "Axiom",
    "Axioms",
    "Parameter",
    "Parameters",
    "Conjecture",
    "Abort",
)

DEFAULT_SECTION_KEYWORDS: tuple[str, ...] = (
    "Variable",
    "Variables",
    "Hypothesis",
    "Hypotheses",
    "Context",
)

DEFAULT_WITNESS_CLASSES: dict[str, str] = {
    "bug": "defect confirmed on live Frama-C by the differential probe",
    "design": "design assumption or latent defect, proved on the model only, not shown reachable",
    "precond": "documented precondition (guard of the source), total answer of the model",
    "cand": "rejected candidate",
}


@dataclass(frozen=True)
class SiblingDep:
    """A sibling theory directory staged alongside the current stage during dune build."""

    dir: str
    subdir: str
    env_var: str = ""
    exclude: tuple[str, ...] = ("Extract.v",)
    required: bool = True


@dataclass(frozen=True)
class HygieneConfig:
    """Gate 1: Rocq source hygiene and shim parity checks."""

    check_exact_v_files: bool = True
    strip_comments: bool = True
    forbidden_keywords: tuple[str, ...] = DEFAULT_FORBIDDEN_KEYWORDS
    section_keywords: tuple[str, ...] = DEFAULT_SECTION_KEYWORDS
    allow_section_scoped: bool = False
    check_cr: bool = True
    check_tab: bool = True
    check_ascii: bool = True
    max_lines: int = 0
    check_caches: bool = True
    check_build_outputs: bool = True
    shims: tuple[str, ...] = ("zarith_shim.ml",)
    forbidden_shims: tuple[str, ...] = ()
    check_shim_purity: bool = True
    shim_ref_dir: str = "../../fval-verified/rocq"
    shim_ref_env_var: str = "FVAL_ROCQ_DIR"
    shim_ref_required: bool = False
    check_scripts: tuple[str, ...] = ("verify.sh",)


@dataclass(frozen=True)
class BuildConfig:
    """Gate 2: Clean offline Rocq build via dune."""

    stage_subdir: str = ""
    in_place: bool = False
    deps: tuple[SiblingDep, ...] = ()
    jobs: int = 0
    timeout_seconds: int = 0
    warning_prefix: str = 'File "./'
    warning_ignore_substrings: tuple[str, ...] = ()
    check_caches_in_deps: bool = True
    no_buffer: bool = False


@dataclass(frozen=True)
class AssumptionsConfig:
    """Gate 3: Print Assumptions audit."""

    mode: str = "three_class"  # "three_class" | "closed_only"
    include_corollary: bool = False
    audit_all_statements: bool = False
    sort_assumption_lists: bool = False
    count_lemmas_unstripped: bool = False
    count_theorems_unstripped: bool = False
    strict_directive_match: bool = True
    forbid_theorems_in_extract: bool = True
    allowed_reals_axioms: tuple[str, ...] = DEFAULT_ALLOWED_REALS_AXIOMS
    upstream_compcert_parameters: tuple[str, ...] = DEFAULT_UPSTREAM_COMPCERT_PARAMETERS
    file_max_class: dict[str, str] = field(default_factory=dict)
    core_exempt_modules: tuple[str, ...] = ()
    core_check_mode: str = "compcert_only"  # "compcert_only" | "all_axioms" | "none"


@dataclass(frozen=True)
class ExtractionConfig:
    """Gate 4: Extracted OCaml audit and optional ExtractDiff.v parity."""

    core_module: str = ""
    diff_module: str = ""
    compare_committed: bool = True
    check_extra_files: bool = True
    check_cr: bool = True
    check_ascii: bool = True
    forbid_obj_magic: bool = True
    forbid_assert_false: bool = True
    forbid_physical_eq: bool = True
    forbid_mutable_refs: bool = True
    forbid_rdefinitions: bool = False
    forbid_classical: bool = False
    forbid_float_module: bool = False
    check_diff_parity: bool = False
    alpha_rename_diff: bool = False
    split_module_headers: bool = True
    include_all_extraction: bool = True
    ocaml_loc_files: tuple[str, ...] = ()


@dataclass(frozen=True)
class OcamlConfig:
    """Gate 5: Native OCaml compilation, signature check, and smoke test."""

    expected_api_ops: tuple[str, ...] = ()
    mli_module: str = ""
    api_v_file: str = ""
    api_v_pattern: str = r"^Definition\s+(api_[A-Za-z0-9_']+)"
    mli_pattern: str = r"^val\s+(api_\w+)\s*:"
    check_sig_block_in_file: str = ""  # e.g. "sig_check.ml" for on-disk BEGIN/END SIGNATURE
    sig_check_file: str = ""  # on-disk sig_check.ml path relative to rocq/
    sig_check_ml: str = ""  # inline OCaml sig_check.ml content
    smoke_ml: str = ""  # optional separate smoke.ml content
    compile_commands: tuple[tuple[str, ...], ...] = ()
    run_binaries: tuple[str, ...] = ("./sig_check",)
    smoke_ok_substring: str = ""
    parse_exported_ops: bool = True
    parse_verified_upstream_ops: bool = False
    parse_smoke_checks: bool = False
    static_exported_ops: int | None = None
    exported_ops_from_parity: str = ""  # "core_operations" | "diff_operations" | ""


@dataclass(frozen=True)
class WitnessesConfig:
    """Gate 6a: Negative witnesses and diff_report.json cross-check."""

    mode: str = "witness_tags"  # "witness_tags" | "static_map" | "bug_diff" | "bug_issue" | "cil_clight" | "apron_file" | "gauges" | "multidim" | "engine_style" | "none"
    file: str = "NegativeWitnesses.v"
    classes: dict[str, str] = field(default_factory=lambda: dict(DEFAULT_WITNESS_CLASSES))
    refute_prefix: str = "refute_buggy_"
    fixed_suffixes: tuple[str, ...] = ("_satisfies_spec",)
    require_no_compcert_params: bool = True
    check_refutation_negation: bool = True
    fail_on_unbacked_bugs: bool = False
    diff_report_path: str = "../diff/diff_report.json"
    diff_report_env_var: str = ""
    diff_report_mode: str = "live_defects"
    static_witnesses: dict[str, str] = field(default_factory=dict)
    static_details: dict[str, Any] = field(default_factory=dict)
    precondition_witnesses: dict[str, Any] = field(default_factory=dict)
    design_trap_theorems: tuple[str, ...] = ()
    witness_regex: str = ""
    default_upstream_file: str = ""
    upstream_dir: str = ""


@dataclass(frozen=True)
class BridgeSpec:
    """Declarative bridge metadata block (compcert_bridge / clight_bridge / offsetmap_bridge)."""

    report_key: str = "compcert_bridge"
    file: str = ""
    module: str = ""
    key_order: tuple[str, ...] = ()
    static_fields: dict[str, Any] = field(default_factory=dict)
    statement_scans: dict[str, dict[str, Any]] = field(default_factory=dict)
    file_counts: dict[str, dict[str, str]] = field(default_factory=dict)


@dataclass(frozen=True)
class ReportConfig:
    """Gate 6b: rocq_report.json exact schema and key layout."""

    schema: str = "standard_v2"  # "standard_v2" | "standard_v1" | "early_flat" | "nested" | "loc_by_file"
    key_order: tuple[str, ...] = ()
    warning_count_key: str = ""
    shim_identical_key: str = "shim_identical_to_fval"
    shim_sha_mode: str = "dict"  # "dict" | "zarith_str" | "none"
    extracted_files: tuple[str, ...] = ()
    static_fields: dict[str, Any] = field(default_factory=dict)
    bridges: tuple[BridgeSpec, ...] = ()
    include_composition: bool = True
    composition_include_siblings: bool = True
    composition_static: dict[str, Any] = field(default_factory=dict)
    module_name: str = ""


@dataclass(frozen=True)
class StageConfig:
    """Complete declarative verification configuration for one stage."""

    stage: str
    rocq_files: tuple[str, ...]
    gates: tuple[str, ...] = DEFAULT_GATES
    write_failure_report: bool = True
    rocq_version_cmd: tuple[str, ...] = ("rocq", "-v")
    hygiene: HygieneConfig = field(default_factory=HygieneConfig)
    build: BuildConfig = field(default_factory=BuildConfig)
    assumptions: AssumptionsConfig = field(default_factory=AssumptionsConfig)
    extraction: ExtractionConfig = field(default_factory=ExtractionConfig)
    ocaml: OcamlConfig = field(default_factory=OcamlConfig)
    witnesses: WitnessesConfig = field(default_factory=WitnessesConfig)
    report: ReportConfig = field(default_factory=ReportConfig)


def _as_str_tuple(raw: Any, default: tuple[str, ...] = ()) -> tuple[str, ...]:
    if raw is None:
        return default
    return tuple(str(x) for x in raw)


def load_config(path: Path) -> StageConfig:
    """Load and parse a `stage.toml` file into a strongly-typed `StageConfig`."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))

    stage_sec = data.get("stage", {})
    hyg_sec = data.get("hygiene", {})
    bld_sec = data.get("build", {})
    asm_sec = data.get("assumptions", {})
    ext_sec = data.get("extraction", {})
    ocl_sec = data.get("ocaml", {})
    wit_sec = data.get("witnesses", {})
    rep_sec = data.get("report", {})

    deps = tuple(
        SiblingDep(
            dir=str(d["dir"]),
            subdir=str(d["subdir"]),
            env_var=str(d.get("env_var", "")),
            exclude=_as_str_tuple(d.get("exclude"), ("Extract.v",)),
            required=bool(d.get("required", True)),
        )
        for d in bld_sec.get("deps", [])
    )

    hygiene = HygieneConfig(
        check_exact_v_files=bool(hyg_sec.get("check_exact_v_files", True)),
        strip_comments=bool(hyg_sec.get("strip_comments", True)),
        forbidden_keywords=_as_str_tuple(hyg_sec.get("forbidden_keywords"), DEFAULT_FORBIDDEN_KEYWORDS),
        section_keywords=_as_str_tuple(hyg_sec.get("section_keywords"), DEFAULT_SECTION_KEYWORDS),
        allow_section_scoped=bool(hyg_sec.get("allow_section_scoped", False)),
        check_cr=bool(hyg_sec.get("check_cr", True)),
        check_tab=bool(hyg_sec.get("check_tab", True)),
        check_ascii=bool(hyg_sec.get("check_ascii", True)),
        max_lines=int(hyg_sec.get("max_lines", 0)),
        check_caches=bool(hyg_sec.get("check_caches", True)),
        check_build_outputs=bool(hyg_sec.get("check_build_outputs", True)),
        shims=_as_str_tuple(hyg_sec.get("shims"), ("zarith_shim.ml",)),
        forbidden_shims=_as_str_tuple(hyg_sec.get("forbidden_shims"), ()),
        check_shim_purity=bool(hyg_sec.get("check_shim_purity", True)),
        shim_ref_dir=str(hyg_sec.get("shim_ref_dir", "../../fval-verified/rocq")),
        shim_ref_env_var=str(hyg_sec.get("shim_ref_env_var", "FVAL_ROCQ_DIR")),
        shim_ref_required=bool(hyg_sec.get("shim_ref_required", False)),
        check_scripts=_as_str_tuple(hyg_sec.get("check_scripts"), ("verify.sh",)),
    )

    build = BuildConfig(
        stage_subdir=str(bld_sec.get("stage_subdir", "")),
        in_place=bool(bld_sec.get("in_place", False)),
        deps=deps,
        jobs=int(bld_sec.get("jobs", 0)),
        timeout_seconds=int(bld_sec.get("timeout_seconds", 0)),
        warning_prefix=str(bld_sec.get("warning_prefix", 'File "./')),
        warning_ignore_substrings=_as_str_tuple(bld_sec.get("warning_ignore_substrings"), ()),
        check_caches_in_deps=bool(bld_sec.get("check_caches_in_deps", True)),
        no_buffer=bool(bld_sec.get("no_buffer", False)),
    )

    assumptions = AssumptionsConfig(
        mode=str(asm_sec.get("mode", "three_class")),
        include_corollary=bool(asm_sec.get("include_corollary", False)),
        audit_all_statements=bool(asm_sec.get("audit_all_statements", False)),
        sort_assumption_lists=bool(asm_sec.get("sort_assumption_lists", False)),
        count_lemmas_unstripped=bool(asm_sec.get("count_lemmas_unstripped", False)),
        count_theorems_unstripped=bool(asm_sec.get("count_theorems_unstripped", False)),
        strict_directive_match=bool(asm_sec.get("strict_directive_match", True)),
        forbid_theorems_in_extract=bool(asm_sec.get("forbid_theorems_in_extract", True)),
        allowed_reals_axioms=_as_str_tuple(asm_sec.get("allowed_reals_axioms"), DEFAULT_ALLOWED_REALS_AXIOMS),
        upstream_compcert_parameters=_as_str_tuple(
            asm_sec.get("upstream_compcert_parameters"), DEFAULT_UPSTREAM_COMPCERT_PARAMETERS
        ),
        file_max_class={str(k): str(v) for k, v in asm_sec.get("file_max_class", {}).items()},
        core_exempt_modules=_as_str_tuple(asm_sec.get("core_exempt_modules"), ()),
        core_check_mode=str(asm_sec.get("core_check_mode", "compcert_only")),
    )

    extraction = ExtractionConfig(
        core_module=str(ext_sec.get("core_module", "")),
        diff_module=str(ext_sec.get("diff_module", "")),
        compare_committed=bool(ext_sec.get("compare_committed", True)),
        check_extra_files=bool(ext_sec.get("check_extra_files", True)),
        check_cr=bool(ext_sec.get("check_cr", True)),
        check_ascii=bool(ext_sec.get("check_ascii", True)),
        forbid_obj_magic=bool(ext_sec.get("forbid_obj_magic", True)),
        forbid_assert_false=bool(ext_sec.get("forbid_assert_false", True)),
        forbid_physical_eq=bool(ext_sec.get("forbid_physical_eq", True)),
        forbid_mutable_refs=bool(ext_sec.get("forbid_mutable_refs", True)),
        forbid_rdefinitions=bool(ext_sec.get("forbid_rdefinitions", False)),
        forbid_classical=bool(ext_sec.get("forbid_classical", False)),
        forbid_float_module=bool(ext_sec.get("forbid_float_module", False)),
        check_diff_parity=bool(ext_sec.get("check_diff_parity", False)),
        alpha_rename_diff=bool(ext_sec.get("alpha_rename_diff", False)),
        split_module_headers=bool(ext_sec.get("split_module_headers", True)),
        include_all_extraction=bool(ext_sec.get("include_all_extraction", True)),
        ocaml_loc_files=_as_str_tuple(ext_sec.get("ocaml_loc_files"), ()),
    )

    compile_commands = tuple(tuple(str(arg) for arg in cmd) for cmd in ocl_sec.get("compile_commands", []))
    ocaml = OcamlConfig(
        expected_api_ops=_as_str_tuple(ocl_sec.get("expected_api_ops"), ()),
        mli_module=str(ocl_sec.get("mli_module", "")),
        api_v_file=str(ocl_sec.get("api_v_file", "")),
        api_v_pattern=str(ocl_sec.get("api_v_pattern", r"^Definition\s+(api_[A-Za-z0-9_']+)")),
        mli_pattern=str(ocl_sec.get("mli_pattern", r"^val\s+(api_\w+)\s*:")),
        check_sig_block_in_file=str(ocl_sec.get("check_sig_block_in_file", "")),
        sig_check_file=str(ocl_sec.get("sig_check_file", "")),
        sig_check_ml=str(ocl_sec.get("sig_check_ml", "")),
        smoke_ml=str(ocl_sec.get("smoke_ml", "")),
        compile_commands=compile_commands,
        run_binaries=_as_str_tuple(ocl_sec.get("run_binaries"), ("./sig_check",)),
        smoke_ok_substring=str(ocl_sec.get("smoke_ok_substring", "")),
        parse_exported_ops=bool(ocl_sec.get("parse_exported_ops", True)),
        parse_verified_upstream_ops=bool(ocl_sec.get("parse_verified_upstream_ops", False)),
        parse_smoke_checks=bool(ocl_sec.get("parse_smoke_checks", False)),
        static_exported_ops=(
            int(ocl_sec["static_exported_ops"]) if ocl_sec.get("static_exported_ops") is not None else None
        ),
        exported_ops_from_parity=str(ocl_sec.get("exported_ops_from_parity", "")),
    )

    witnesses = WitnessesConfig(
        mode=str(wit_sec.get("mode", "witness_tags")),
        file=str(wit_sec.get("file", "NegativeWitnesses.v")),
        classes=dict(wit_sec.get("classes", DEFAULT_WITNESS_CLASSES)),
        refute_prefix=str(wit_sec.get("refute_prefix", "refute_buggy_")),
        fixed_suffixes=_as_str_tuple(wit_sec.get("fixed_suffixes"), ("_satisfies_spec",)),
        require_no_compcert_params=bool(wit_sec.get("require_no_compcert_params", True)),
        check_refutation_negation=bool(wit_sec.get("check_refutation_negation", True)),
        fail_on_unbacked_bugs=bool(wit_sec.get("fail_on_unbacked_bugs", False)),
        diff_report_path=str(wit_sec.get("diff_report_path", "../diff/diff_report.json")),
        diff_report_env_var=str(wit_sec.get("diff_report_env_var", "")),
        diff_report_mode=str(wit_sec.get("diff_report_mode", "live_defects")),
        static_witnesses={str(k): str(v) for k, v in wit_sec.get("static_witnesses", {}).items()},
        static_details=dict(wit_sec.get("static_details", {})),
        precondition_witnesses=dict(wit_sec.get("precondition_witnesses", {})),
        design_trap_theorems=_as_str_tuple(wit_sec.get("design_trap_theorems"), ()),
        witness_regex=str(wit_sec.get("witness_regex", "")),
        default_upstream_file=str(wit_sec.get("default_upstream_file", "")),
        upstream_dir=str(wit_sec.get("upstream_dir", "")),
    )

    bridges = tuple(
        BridgeSpec(
            report_key=str(b.get("report_key", "compcert_bridge")),
            file=str(b.get("file", "")),
            module=str(b.get("module", "")),
            key_order=_as_str_tuple(b.get("key_order"), ()),
            static_fields=dict(b.get("static_fields", {})),
            statement_scans=dict(b.get("statement_scans", {})),
            file_counts=dict(b.get("file_counts", {})),
        )
        for b in rep_sec.get("bridges", [])
    )

    report = ReportConfig(
        schema=str(rep_sec.get("schema", "standard_v2")),
        key_order=_as_str_tuple(rep_sec.get("key_order"), ()),
        warning_count_key=str(rep_sec.get("warning_count_key", "")),
        shim_identical_key=str(rep_sec.get("shim_identical_key", "shim_identical_to_fval")),
        shim_sha_mode=str(rep_sec.get("shim_sha_mode", "dict")),
        extracted_files=_as_str_tuple(rep_sec.get("extracted_files"), ()),
        static_fields=dict(rep_sec.get("static_fields", {})),
        bridges=bridges,
        include_composition=bool(rep_sec.get("include_composition", True)),
        composition_include_siblings=bool(rep_sec.get("composition_include_siblings", True)),
        composition_static=dict(rep_sec.get("composition_static", {})),
        module_name=str(rep_sec.get("module_name", "")),
    )

    return StageConfig(
        stage=str(stage_sec["name"]),
        rocq_files=_as_str_tuple(stage_sec["rocq_files"]),
        gates=_as_str_tuple(stage_sec.get("gates"), DEFAULT_GATES),
        write_failure_report=bool(stage_sec.get("write_failure_report", True)),
        rocq_version_cmd=_as_str_tuple(stage_sec.get("rocq_version_cmd"), ("rocq", "-v")),
        hygiene=hygiene,
        build=build,
        assumptions=assumptions,
        extraction=extraction,
        ocaml=ocaml,
        witnesses=witnesses,
        report=report,
    )
