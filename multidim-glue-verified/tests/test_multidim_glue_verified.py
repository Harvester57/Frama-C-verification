"""Verification, hygiene, and report tests for MultidimGlue_core."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
ROCQ_DIR = ROOT / "rocq"
EXTRACTED_DIR = ROCQ_DIR / "extracted"
DIFF_DIR = ROOT / "diff"

EXPECTED_V_FILES = [
    "BoundExp.v",
    "CellLocation.v",
    "CellMemory.v",
    "Extract.v",
    "ExtractDiff.v",
    "MultidimDomain.v",
    "MultidimGlueApi.v",
    "MultidimGlueCexp.v",
    "MultidimGlueCompCertBridge.v",
    "NegativeWitnesses.v",
]

ADAPTER = REPO / "dropin-integration" / "eva_plugins" / "verified_multidim" / "verified_multidim.ml"

# The values of the extracted module that a Frama-C file names (ADAPTER, as module C): the roots of
# rocq/Extract.v, extracted to multidim_glue_rocq.ml. top is IvalSpec.top, which the extraction of all
# operations emits as a dependency. rocq/ExtractDiff.v extracts multidim_glue_diff_rocq.ml under the same
# directives: its 113 roots are IvalSpec.top and the 112 operations the differential harness runs, so every
# root of Extract.v is one of them.
FRAMA_C_FACING_VALUES: tuple[str, ...] = (
    "top",
    "api_mk_cfg",
    "api_mv_to_bit",
    "api_glue_co_eval_exp",
    "api_glue_bound_of_exp_guarded",
    "api_glue_cloc_of_var",
    "api_glue_mk_cm_hc",
    "api_glue_ps_empty",
    "api_glue_ps_add_hc",
    "api_glue_cm_top",
    "api_glue_cm_is_empty",
    "api_glue_cm_cardinal",
    "api_glue_cm_get",
    "api_glue_cm_filter_ps_hc",
    "api_glue_cm_is_included_hc",
    "api_glue_cm_join_hc",
    "api_glue_cm_overwrite_ps_hc",
    "api_glue_dom_enter_scope_hc",
    "api_glue_dom_leave_scope_hc",
    "api_glue_dom_array_partition_hc",
    "api_glue_dom_eva_domain_scope_hc",
    "api_glue_cexp_cloc_of_var_raw",
    "api_glue_cexp_cloc_of_bases",
    "api_glue_cexp_extract_lval",
    "api_glue_cexp_assume_step_hc",
    "api_glue_cexp_assign_hc",
    "api_glue_cexp_start_call_hc",
    "api_glue_cexp_finalize_call_hc",
    "api_glue_cexp_logic_assign_hc",
    "api_glue_cexp_init_var_hc",
    "api_glue_cexp_init_var_type_hc",
    "api_glue_cm_join_fast_hc",
    "api_glue_cm_widen_fast_hc",
    "api_glue_cm_narrow_fast_hc",
    "api_glue_cexp_cloc_of_mem_raw_opt",
)

# The MultidimApi operations (multidim-verified) that the harness module extracts, in extraction order.
MULTIDIM_API_OPS: tuple[str, ...] = (
    "api_mk_cfg",
    "api_mv_top",
    "api_mv_of_int",
    "api_mv_of_itv",
    "api_mv_of_bit",
    "api_mv_to_bit",
    "api_mv_to_integer",
    "api_mv_is_initialized",
    "api_mv_join",
    "api_mv_narrow",
)

EXTRACTED_MODULES: tuple[str, ...] = ("multidim_glue_rocq", "multidim_glue_diff_rocq")
EXTRACTED_FILES: tuple[str, ...] = tuple(f"{m}.{ext}" for m in EXTRACTED_MODULES for ext in ("ml", "mli"))

FORBIDDEN_V_PAT = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
    r"Hypothesis|Hypotheses|Context|Abort)\b"
)


def _strip_coq_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _strip_coq_comments_strings_aware(text: str) -> str:
    """Comments removed, string literals kept: Extract Inductive prod => "(*)" opens no comment."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        c = text[i]
        if in_string:
            if text.startswith('""', i):
                if depth == 0:
                    out.append('""')
                i += 2
                continue
            if c == '"':
                in_string = False
        elif c == '"':
            in_string = True
        elif text.startswith("(*", i):
            depth += 1
            i += 2
            continue
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
            continue
        if depth == 0 or c == "\n":
            out.append(c)
        i += 1
    assert depth == 0 and not in_string, "unterminated comment or string"
    return "".join(out)


def _extraction_source(name: str) -> str:
    return _strip_coq_comments_strings_aware((ROCQ_DIR / name).read_text(encoding="utf-8"))


def _extraction_roots(name: str, target: str) -> list[str]:
    """The qualified roots of the one Extraction command, which ends the file."""
    text = _extraction_source(name)
    assert re.findall(r'^Extraction\s+"([^"]+)"', text, re.M) == [target], f"{name}: one Extraction command expected"
    match = re.search(r'^Extraction\s+"[^"]+"', text, re.M)
    assert match
    body = text[match.end() :].strip()
    assert body.endswith("."), f"{name}: the Extraction command must end the file"
    roots = body[:-1].split()
    assert all(re.fullmatch(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)+", r) for r in roots), roots
    return roots


def _extraction_directives(name: str) -> list[str]:
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", _extraction_source(name)) if s.strip()]
    return [
        s
        for s in sentences
        if s.startswith(("Extract ", "Extraction ", "Set Extraction ", "Unset Extraction "))
        and not s.startswith('Extraction "')
    ]


def _mli_values(module: str) -> list[str]:
    mli = (EXTRACTED_DIR / f"{module}.mli").read_text(encoding="utf-8")
    return re.findall(r"^val ([a-z_][A-Za-z0-9_']*)\s*:", mli, re.M)


def test_rocq_file_inventory_and_hygiene() -> None:
    on_disk = sorted(p.name for p in ROCQ_DIR.glob("*.v"))
    assert on_disk == EXPECTED_V_FILES
    for fname in EXPECTED_V_FILES:
        raw = (ROCQ_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"{fname} has CR line endings"
        assert b"\t" not in raw, f"{fname} has TAB characters"
        assert all(b <= 127 for b in raw), f"{fname} has non-ASCII bytes"
        clean = _strip_coq_comments(raw.decode("utf-8"))
        assert not FORBIDDEN_V_PAT.search(clean), f"Forbidden declaration in {fname}"
    caches = [p for p in ROOT.rglob("*") if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))]
    assert caches == []


def test_zarith_shim_parity_and_extraction_hygiene() -> None:
    shim = ROCQ_DIR / "zarith_shim.ml"
    fval_shim = REPO / "fval-verified" / "rocq" / "zarith_shim.ml"
    assert shim.read_bytes() == fval_shim.read_bytes()
    assert not (ROCQ_DIR / "float_shim.ml").exists()
    # Both modules: multidim_glue_rocq (what Frama-C links) and multidim_glue_diff_rocq (what the
    # differential harness links). No other file in extracted/.
    assert sorted(p.name for p in EXTRACTED_DIR.iterdir()) == sorted(EXTRACTED_FILES)
    for fname in EXTRACTED_FILES:
        raw = (EXTRACTED_DIR / fname).read_bytes()
        assert b"\r" not in raw, f"{fname} has CR line endings"
        text = raw.decode("utf-8")
        for pat in (r"Obj\.magic", r"assert false", r"==", r"\bref\b", r":=", r"Float\."):
            assert not re.search(pat, text), f"Forbidden pattern {pat} in {fname}"


def test_dockerfile_layer_cache_parity() -> None:
    glue_df = (ROOT / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    core_df = (REPO / "multidim-verified" / "docker" / "Dockerfile.rocq").read_text(encoding="utf-8")
    glue_prefix = glue_df.split("LABEL ", 1)[0]
    core_prefix = core_df.split("LABEL ", 1)[0]
    assert glue_prefix == core_prefix


def test_compcert_bridge_uses_upstream_imports() -> None:
    text = (ROCQ_DIR / "MultidimGlueCompCertBridge.v").read_text(encoding="utf-8")
    assert "From compcert Require Import" in text
    assert "Ctypes Cop Clight ClightBigstep" in text
    assert "Memdata Memory Values Globalenvs Events" in text


def test_rocq_report_passed_and_complete() -> None:
    report = json.loads((ROCQ_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert report["track"] == "B"
    assert report["status"] == "passed"
    assert report["gates_passed"] == 6
    assert report["gates_total"] == 6
    assert report["admitted_count"] == 0
    assert report["theorems_total"] == 179
    assert report["axiom_audit"]["unexpected_axioms"] == []
    assert (
        report["axiom_audit"]["closed_under_global_context"]
        + report["axiom_audit"]["stdlib_4_axioms_only"]
        + report["axiom_audit"]["stdlib_4_plus_compcert_events"]
        == report["theorems_total"]
    )
    assert report["notes"] == []
    shim_sha = hashlib.sha256((ROCQ_DIR / "zarith_shim.ml").read_bytes()).hexdigest()
    assert report["zarith_shim_sha256"] == shim_sha
    assert len(report["negative_witnesses"]) == 9
    # Both extracted modules, as verify.sh audited them (gate 4).
    assert sorted(report["extraction"]) == sorted(EXTRACTED_FILES)
    for fname, stats in report["extraction"].items():
        raw = (EXTRACTED_DIR / fname).read_bytes()
        assert stats["sha256"] == hashlib.sha256(raw).hexdigest(), f"{fname} is not the extraction verify.sh audited"
        assert stats["bytes"] == len(raw)
        assert stats["lines"] == len(raw.decode("utf-8").splitlines())
    # Extract.v and ExtractDiff.v: the same directives, the roots of the first among those of the second,
    # every block of the core module verbatim in the harness module (gate 4).
    assert report["extraction_directives_identical"] is True
    assert report["extraction_directive_count"] == len(_extraction_directives("Extract.v"))
    blocks = report["core_blocks_in_diff_module"]
    assert sorted(blocks) == ["ml", "mli"] and all(isinstance(v, int) and v > 0 for v in blocks.values())
    assert report["frama_c_facing_operations"] == len(FRAMA_C_FACING_VALUES) == 35
    assert report["diff_harness_operations"] == len(_extraction_roots("ExtractDiff.v", "multidim_glue_diff_rocq.ml"))
    assert report["diff_harness_operations"] == 113


def test_extract_names_the_frama_c_facing_values_and_extract_diff_the_rest() -> None:
    core = _extraction_roots("Extract.v", "multidim_glue_rocq.ml")
    diff = _extraction_roots("ExtractDiff.v", "multidim_glue_diff_rocq.ml")
    assert len(core) == len(set(core)) == len(FRAMA_C_FACING_VALUES) == 35
    # The roots of Extract.v are exactly the Frama-C-facing values: IvalSpec.top and these operations.
    expected_core = [
        "IvalSpec.top" if name == "top" else ("MultidimApi." if name in MULTIDIM_API_OPS else "MultidimGlueApi.") + name
        for name in FRAMA_C_FACING_VALUES
    ]
    assert sorted(core) == sorted(expected_core)
    # ExtractDiff.v: IvalSpec.top, the MultidimApi operations, then every api_* definition of
    # MultidimGlueApi.v in the order of that file (the root list of the previous single extraction).
    glue_defs = re.findall(
        r"^Definition\s+(api_[A-Za-z0-9_']+)", (ROCQ_DIR / "MultidimGlueApi.v").read_text(encoding="utf-8"), re.M
    )
    assert diff == [
        "IvalSpec.top",
        *(f"MultidimApi.{op}" for op in MULTIDIM_API_OPS),
        *(f"MultidimGlueApi.{op}" for op in glue_defs),
    ]
    assert len(diff) == len(set(diff)) == 113
    # Every root of Extract.v is a root of ExtractDiff.v (verify.sh gate 4 checks it on the build too).
    assert set(core) <= set(diff)

    # Both interfaces declare the Frama-C-facing values; the harness interface declares every root.
    core_vals, diff_vals = set(_mli_values("multidim_glue_rocq")), set(_mli_values("multidim_glue_diff_rocq"))
    assert not set(FRAMA_C_FACING_VALUES) - core_vals, sorted(set(FRAMA_C_FACING_VALUES) - core_vals)
    assert not {r.rsplit(".", 1)[1] for r in diff} - diff_vals
    assert core_vals <= diff_vals

    # The values the adapter names (module C = Multidim_glue_rocq) are the Frama-C-facing values, and
    # every name it takes from C (value, type, constructor, record field) is declared by the core module.
    adapter = ADAPTER.read_text(encoding="utf-8")
    assert "module C = Multidim_glue_rocq" in adapter
    code = re.sub(r"\(\*.*?\*\)", "", adapter, flags=re.S)
    used = {
        m.group(2)
        for m in re.finditer(r"(?:\b([A-Za-z_][\w']*)\.)?\bC\.([A-Za-z_][\w']*)", code)
        if not (m.group(1) and m.group(1)[0].isupper())
    }
    assert {name for name in used if name in diff_vals} == set(FRAMA_C_FACING_VALUES)
    core_mli = (EXTRACTED_DIR / "multidim_glue_rocq.mli").read_text(encoding="utf-8")
    declared = set(core_vals)
    declared |= set(re.findall(r"^type\s+(?:'\w+\s+|\([^)]*\)\s+)?([a-z_][\w']*)", core_mli, re.M))
    declared |= set(re.findall(r"^\|\s*([A-Z][\w']*)", core_mli, re.M))
    declared |= set(re.findall(r"([a-z_][\w']*)\s*:", core_mli))
    assert not used - declared, sorted(used - declared)

    # Both files state the same extraction directives (verify.sh gate 4 checks it on the build too).
    assert _extraction_directives("Extract.v") == _extraction_directives("ExtractDiff.v") != []
    assert "Print Assumptions" not in _extraction_source("ExtractDiff.v"), "the axiom audit belongs to Extract.v"
    for name in ("Extract.v", "ExtractDiff.v"):
        assert not re.search(r"^\s*(Theorem|Lemma)\s", _extraction_source(name), re.M), f"{name} states a theorem"

    # The differential harness links the harness module.
    probe = (DIFF_DIR / "diff_probe.ml").read_text(encoding="utf-8")
    assert "module MG = Multidim_glue_diff_rocq" in probe
    run_diff = (DIFF_DIR / "run_diff.sh").read_text(encoding="utf-8")
    assert "multidim_glue_diff_rocq.cmx diff_probe.cmx" in run_diff


def test_diff_report_passed_and_all_reproducers_verified() -> None:
    diff = json.loads((DIFF_DIR / "diff_report.json").read_text(encoding="utf-8"))
    assert diff["status"] == "passed"
    assert diff["passed"] is True
    assert diff["part_a_oracle"]["four_way_agreement"] is True
    assert diff["part_a_oracle"]["programs"] == 158
    assert diff["part_a_oracle"]["records"] >= 22559
    assert diff["part_b_live_multidim"]["unexplained_failures"] == 0
    assert diff["part_d_direct_calls"]["status"] == "passed"
    assert diff["part_d_direct_calls"]["model_check_failures"] == 0
    assert diff["part_d_direct_calls"]["ref_inv_failures"] == 0
    assert diff["part_e_multidim_glue"]["status"] == "passed"
    assert diff["part_e_multidim_glue"]["eva_domain"] == "multidim-glue"
    assert diff["part_e_multidim_glue"]["checks"] >= 40000
    assert diff["part_e_multidim_glue"]["soundness_failures"] == 0
    bugs = diff["known_bugs"]
    assert len(bugs) == 10
    assert all(b["reproduced_live"] for b in bugs)
    assert all(b["multidim_glue_sound"] for b in bugs)
    assert all(b["inside_modelled_core"] for b in bugs)


def test_docs_links_and_lf_hygiene() -> None:
    for doc in (
        ROOT / "README.md",
        ROOT / "TCB_AUDIT.md",
        REPO / "docs" / "PLAN_MULTIDIM_GLUE_VERIFIED.md",
    ):
        raw = doc.read_bytes()
        assert b"\r" not in raw, f"{doc.name} has CR line endings"
        text = raw.decode("utf-8")
        # Check every local markdown link starts with ./ or ../ or # or http
        for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
            target = m.group(1)
            assert target.startswith(("./", "../", "#", "http://", "https://")), (
                f"Non-relative link {target!r} in {doc.name}"
            )
