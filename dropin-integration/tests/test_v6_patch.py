"""Host QA tests for the Unified Drop-In v6 layer (KernelStdlibAux_core, Stage 48)."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
REPO = DROPIN.parent
V6 = DROPIN / "v6_patch"
REPORT = V6 / "v6_dropin_report.json"

V6_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_v6_patch.sh",
    "ptests_classification.json",
    "run_v6_dropin.sh",
    "v6_report.py",
    "verified_v6_cores.dune",
)
V6_SUBPATCHES = (
    "lib_reexport",
    "variadic",
    "analysis",
    "printing",
    "libc",
)
V6_CHECKERS = (
    "reproducers/check_v6_ksa.py",
    "reproducers/check_libc_sanity.py",
)
EXPECTED_V6_ISSUES = list(range(378, 416))
FORBIDDEN_PREFIXES = (
    "src/lib/utils/hptmap",
    "src/lib/utils/hptset",
    "plugins/eva/src/",
)
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_names(dune_path: Path) -> set[str]:
    text = dune_path.read_text(encoding="utf-8")
    return set(re.findall(r"\(public_name\s+([^)\s]+)\)", text))


@pytest.mark.unit
def test_v6_subpatch_disjointness_boundaries_and_core_routing() -> None:
    files_by_sub = {s: _patch_files(V6 / "patches" / f"{s}.patch") for s in V6_SUBPATCHES}

    # Pairwise disjoint among v6 sub-patches
    for i, s1 in enumerate(V6_SUBPATCHES):
        for s2 in V6_SUBPATCHES[i + 1 :]:
            assert not (files_by_sub[s1] & files_by_sub[s2]), f"overlap between {s1} and {s2}"

    # Strict upstream surface boundary checks
    assert files_by_sub["lib_reexport"] == {"src/lib/dune"}
    assert files_by_sub["variadic"] and all(
        f.startswith("src/kernel/services/ast_transformations/variadic/") for f in files_by_sub["variadic"]
    )
    assert files_by_sub["analysis"] and all(
        f.startswith(("src/kernel/services/analysis/", "src/kernel/services/ast_queries/filecheck.ml"))
        for f in files_by_sub["analysis"]
    )
    assert files_by_sub["printing"] == {"src/kernel/services/ast_printing/cil_printer.ml"}
    assert files_by_sub["libc"] and all(f.startswith("share/libc/") for f in files_by_sub["libc"])

    # Strict disjointness from forbidden surfaces owned by sibling workers
    v6_all = set().union(*files_by_sub.values())
    for f in v6_all:
        assert not f.startswith(FORBIDDEN_PREFIXES), f"forbidden path touched: {f}"

    # Zero file overlap with all 5 earlier drop-in layers outside sequentially layered src/lib/dune
    earlier = (
        _patch_files(DROPIN / "kernel_patch" / "verified-kernel.patch")
        | _patch_files(DROPIN / "engine_patch" / "verified-engine.patch")
        | _patch_files(DROPIN / "non_eva_patch" / "verified-non-eva.patch")
        | set().union(*(_patch_files(p) for p in sorted((DROPIN / "v4_patch" / "patches").glob("*.patch"))))
        | set().union(*(_patch_files(p) for p in sorted((DROPIN / "v5_patch" / "patches").glob("*.patch"))))
    )
    assert (v6_all & earlier) == {"src/lib/dune"}

    # Distinct OCaml library public names across all 5 verified core dune files
    libs = [
        _public_names(DROPIN / "kernel_patch" / "verified_cores.dune"),
        _public_names(DROPIN / "non_eva_patch" / "verified_non_eva_cores.dune"),
        _public_names(DROPIN / "v4_patch" / "verified_v4_cores.dune"),
        _public_names(DROPIN / "v5_patch" / "verified_v5_cores.dune"),
        _public_names(V6 / "verified_v6_cores.dune"),
    ]
    all_libs = [name for group in libs for name in group]
    assert len(all_libs) == len(set(all_libs))
    assert "frama-c.verified_v6_cores" in all_libs

    # Genuine Rocq core routing check in every OCaml sub-patch (no fake OCaml-only fixes or dummy probes)
    expected_symbols: dict[str, tuple[str, ...]] = {
        "variadic": (
            "Kernel_stdlib_aux_core_rocq",
            "api_var_scanf_arg_dir",
            "api_var_infer_scanf_spec",
            "api_var_static_string",
            "api_var_parse_precision_literal",
            "api_var_buffer_get",
            "api_var_parse_scanset",
            "api_var_format_of_ikind",
            "api_var_va_start_find_vpar",
            "vPAR_ID",
            "api_var_type_int_lm",
            "api_var_funptr_compat",
        ),
        "analysis": (
            "Kernel_stdlib_aux_core_rocq",
            "api_ana_expand_destructors",
            "api_ana_may_overlap_lval",
            "api_ana_find_offset",
            "service_graph_compute_verified",
            "api_ana_exn_dispatch",
            "api_ana_resolve_contract_label",
            "api_ana_logic_deps_pred",
            "api_ana_loop_annot_target",
        ),
        "printing": (
            "Kernel_stdlib_aux_core_rocq",
            "api_print_c_stmt",
            "api_print_lterm",
            "api_elide_if_goto",
            "api_encode_c_string",
            "api_unspec_seq_open",
            "api_print_acsl_label",
            "api_needs_lexpr_inner_parens",
            "api_fold_pand_chain",
            "api_print_attrparam",
        ),
    }
    tcb_text = (V6 / "TCB_AUDIT.md").read_text(encoding="utf-8")
    for sub, syms in expected_symbols.items():
        patch_text = (V6 / "patches" / f"{sub}.patch").read_text(encoding="utf-8")
        for sym in syms:
            assert sym in patch_text, f"{sub}.patch missing routed symbol {sym}"
            assert sym in tcb_text, f"TCB_AUDIT.md missing routed symbol {sym}"

    # Anti-fake-wiring / anti-regression static guards on patches
    variadic_patch = (V6 / "patches" / "variadic.patch").read_text(encoding="utf-8")
    assert "probe_buf" not in variadic_patch, "dummy probe_buf must not remain in variadic.patch"
    assert "Z.of_int 9999" not in variadic_patch, "hardcoded 9999 vid collision must not remain"
    printing_patch = (V6 / "patches" / "printing.patch").read_text(encoding="utf-8")
    assert "APInt Z.one" not in printing_patch, "hardcoded dummy ACons sample must not remain"
    analysis_patch = (V6 / "patches" / "analysis.patch").read_text(encoding="utf-8")
    assert "| Some _ -> raise NoMatchingOffset" not in analysis_patch, "dead-coded api_ana_find_offset must not remain"
    assert "apply_lib_reexport" in (V6 / "apply_v6_patch.sh").read_text(encoding="utf-8")


@pytest.mark.unit
def test_v6_lib_reexport_order_independent(tmp_path: Path) -> None:
    """Verify apply_v6_patch.sh's src/lib/dune fallback composes cleanly on
    Frama-C's real single-line (libraries ...) stanza when a sibling layer
    (e.g. hptmap_kernel_patch) was already applied first."""
    script_text = (V6 / "apply_v6_patch.sh").read_text(encoding="utf-8")
    m = re.search(r"<<'PY'\n(.*?)\nPY", script_text, flags=re.DOTALL)
    assert m is not None, "missing embedded Python fallback in apply_v6_patch.sh"
    py_code = m.group(1)

    # Case 1: Real Frama-C single-line src/lib/dune with hptmap_kernel_patch applied first (Order B)
    dune = tmp_path / "dune_inline"
    dune.write_text(
        "(library\n"
        "  (public_name frama-c.fclib)\n"
        "  (flags :standard -w -9)\n"
        "  (libraries (re_export frama-c.verified_non_eva_cores) "
        "(re_export frama-c.verified_v4_cores) "
        "(re_export frama-c.verified_v5_cores) "
        "dynlink ocamlgraph str yojson zarith zip "
        "frama-c.verified_hptmap_kernel frama-c.fc_internal_z))\n",
        encoding="utf-8",
        newline="\n",
    )
    proc = subprocess.run([sys.executable, "-c", py_code, str(dune)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stderr
    out = dune.read_text(encoding="utf-8")
    expected_line = (
        "  (libraries (re_export frama-c.verified_non_eva_cores) "
        "(re_export frama-c.verified_v4_cores) "
        "(re_export frama-c.verified_v5_cores) "
        "(re_export frama-c.verified_v6_cores) "
        "dynlink ocamlgraph str yojson zarith zip "
        "frama-c.verified_hptmap_kernel frama-c.fc_internal_z))"
    )
    assert expected_line in out, out
    assert out.count("frama-c.verified_v6_cores") == 1
    assert out.count("(") == out.count(")")

    # Idempotent on second invocation
    proc2 = subprocess.run([sys.executable, "-c", py_code, str(dune)], capture_output=True, text=True, check=False)
    assert proc2.returncode == 0, proc2.stderr
    assert dune.read_text(encoding="utf-8") == out

    # Case 2: Balanced-paren fallback when no prior verified re_export exists
    dune_plain = tmp_path / "dune_plain"
    dune_plain.write_text(
        "(library\n"
        "  (public_name frama-c.fclib)\n"
        "  (libraries (re_export frama-c.other) dynlink frama-c.fc_internal_z))\n",
        encoding="utf-8",
        newline="\n",
    )
    proc3 = subprocess.run(
        [sys.executable, "-c", py_code, str(dune_plain)], capture_output=True, text=True, check=False
    )
    assert proc3.returncode == 0, proc3.stderr
    out3 = dune_plain.read_text(encoding="utf-8")
    assert "(re_export frama-c.other) dynlink frama-c.fc_internal_z (re_export frama-c.verified_v6_cores))" in out3
    assert out3.count("(") == out3.count(")")


@pytest.mark.unit
def test_v6_extracted_core_and_shim_integrity() -> None:
    extracted_files = (
        REPO / "kernel-stdlib-aux-verified" / "rocq" / "extracted" / "kernel_stdlib_aux_core_rocq.ml",
        REPO / "kernel-stdlib-aux-verified" / "rocq" / "extracted" / "kernel_stdlib_aux_core_rocq.mli",
    )
    for path in extracted_files:
        assert path.is_file(), path
        text = path.read_text(encoding="utf-8")
        assert "Obj.magic" not in text, path
        assert "assert false" not in text, path
        assert " == " not in text, path
        assert " ref " not in text, path
        assert "Float_shim" not in text, f"{path} unexpectedly references Float_shim"

    # Byte-identical zarith_shim.ml between fval-verified and kernel-stdlib-aux-verified
    shims = (
        REPO / "fval-verified" / "rocq" / "zarith_shim.ml",
        REPO / "kernel-stdlib-aux-verified" / "rocq" / "zarith_shim.ml",
    )
    digests = {hashlib.sha256(p.read_bytes()).hexdigest() for p in shims}
    assert len(digests) == 1, f"zarith_shim.ml mismatch: {digests}"


@pytest.mark.unit
def test_v6_report_completeness_and_readme_consistency() -> None:
    assert REPORT.is_file(), f"missing report: {REPORT}"
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    summary = rep["summary"]

    assert rep["composition"]["passed"] is True
    assert rep["composition"]["forbidden_surface_hits"] == []
    assert summary["unified_cores_total"] == 29
    assert summary["v6_cases"] == 76
    assert summary["v6_issues_total"] == 38
    assert summary["v6_issues_fixed_count"] == 38
    assert summary["v6_issues_fixed"] == EXPECTED_V6_ISSUES
    assert summary["v6_defect_unsound_patched"] == 0
    assert summary["v6_defect_crashes_patched"] == 0
    assert summary["v6_defect_timeouts_patched"] == 0
    assert summary["v6_control_regressions"] == 0
    assert summary["printer_roundtrips_total"] == 6
    assert summary["printer_roundtrips_passed"] == 6
    assert summary["scanf_percent_n_regression_passed"] is True
    assert rep["scanf_percent_n_regression"]["has_idx0_guard"] is True
    assert rep["scanf_percent_n_regression"]["has_idx1_guard"] is True
    assert rep["scanf_percent_n_regression"]["no_off_by_one"] is True
    assert rep["scanf_percent_n_regression"]["no_unsound_n_init"] is True
    assert rep["scanf_percent_n_regression"]["eva_sound_unchecked"] is True
    assert summary["libc_sanity_passed"] is True
    assert rep["libc_sanity"]["eva"]["passed"] is True
    assert rep["libc_sanity"]["wp"]["passed"] is True
    assert rep["libc_sanity"]["eacsl"]["passed"] is True
    assert summary["unexpected_regressions"] == 0
    assert summary["upstream_suites"] == 13
    assert summary["upstream_tests"] > 1000
    assert (
        summary["upstream_tests_identical"]
        + summary["upstream_tests_soundness_fix"]
        + summary["upstream_tests_precision"]
        == summary["upstream_tests"]
    )

    by_sub = summary["v6_by_subsystem"]
    assert set(by_sub) == {"variadic", "analysis", "printing", "libc_core", "libc_math", "libc_posix"}
    for sub, stats in by_sub.items():
        assert stats["defects"] > 0, sub
        assert stats["defects_native_unsound"] == stats["defects"], sub
        assert stats["defects_patched_sound"] == stats["defects"], sub
        assert stats["controls"] > 0, sub
        assert stats["controls_native_sound"] == stats["controls"], sub
        assert stats["controls_patched_sound"] == stats["controls"], sub
        assert stats["crashes_patched"] == 0, sub
        assert stats["timeouts_patched"] == 0, sub

    # README / report numerical consistency
    readme = (V6 / "README.md").read_text(encoding="utf-8")
    assert "38/38" in readme
    assert "29-core" in readme
    assert str(summary["v6_cases"]) in readme
    assert f"{summary['upstream_tests']:,}" in readme or str(summary["upstream_tests"]) in readme
    assert f"{summary['upstream_tests_identical']:,}" in readme or str(summary["upstream_tests_identical"]) in readme
    assert str(summary["upstream_tests_soundness_fix"]) in readme
    assert str(summary["upstream_tests_precision"]) in readme


@pytest.mark.unit
def test_v6_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(V6 / f for f in V6_CORE_FILES),
        *(V6 / "patches" / f"{s}.patch" for s in V6_SUBPATCHES),
        *(V6 / c for c in V6_CHECKERS),
        REPORT,
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [V6 / "README.md", V6 / "TCB_AUDIT.md"]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
