"""Host QA tests for the Unified Drop-In v4 layer (Parser_core,
KernelSpec_core, WpBackend_core, FromPdgSlicing_core).
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
V4 = DROPIN / "v4_patch"
REPORT = DROPIN / "reports" / "unified_dropin_report.json"

V4_CORE_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "apply_v4_patch.sh",
    "ptests_classification.json",
    "run_v4_dropin.sh",
    "v4_report.py",
    "verified_v4_cores.dune",
)
V4_NOTES = (
    "notes/parser_tcb.md",
    "notes/kernelspec_tcb.md",
    "notes/wpbackend_tcb.md",
    "notes/fps_tcb.md",
)
V4_SUBPATCHES = ("lib_reexport", "parser", "kernelspec", "wpbackend", "fps")
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


@pytest.mark.unit
def test_v4_subpatch_boundaries_and_core_routing() -> None:
    lib_files = _patch_files(V4 / "patches" / "lib_reexport.patch")
    parser_files = _patch_files(V4 / "patches" / "parser.patch")
    ks_files = _patch_files(V4 / "patches" / "kernelspec.patch")
    wp_files = _patch_files(V4 / "patches" / "wpbackend.patch")
    fps_files = _patch_files(V4 / "patches" / "fps.patch")

    assert lib_files == {"src/lib/dune"}
    assert parser_files and all(f.startswith("src/kernel/internals/parsing/") for f in parser_files)
    assert ks_files and all(
        f
        in {
            "src/kernel/services/ast_data/property_status.ml",
            "src/kernel/services/ast_data/statuses_by_call.ml",
            "src/kernel/internals/typing/ghost_accesses.ml",
            "src/kernel/internals/typing/ghost_cfg.ml",
        }
        or f.startswith(("plugins/report/src/", "plugins/reduc/src/"))
        for f in ks_files
    )
    assert "src/kernel/services/ast_queries/logic_const.ml" not in ks_files
    assert wp_files and all(
        f.startswith(("src/lib/qed/", "plugins/wp/src/")) or f == "src/kernel/internals/typing/cfg.ml" for f in wp_files
    )
    assert fps_files and all(
        f.startswith(
            (
                "plugins/from/src/",
                "plugins/pdg/src/",
                "plugins/slicing/src/",
                "plugins/sparecode/src/",
                "plugins/impact/src/",
                "plugins/scope/src/",
            )
        )
        for f in fps_files
    )

    # Genuine Rocq core routing check: every domain sub-patch invokes its extracted core
    assert "Parser_core_rocq" in (V4 / "patches" / "parser.patch").read_text(encoding="utf-8")
    assert "Kernel_spec_core_rocq" in (V4 / "patches" / "kernelspec.patch").read_text(encoding="utf-8")
    assert "Wp_backend_core_rocq" in (V4 / "patches" / "wpbackend.patch").read_text(encoding="utf-8")
    assert "From_pdg_slicing_core_rocq" in (V4 / "patches" / "fps.patch").read_text(encoding="utf-8")


@pytest.mark.unit
def test_v4_subsystem_results_in_unified_report() -> None:
    rep: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    v4_sub = rep["summary"]["v4_by_subsystem"]
    expected = {
        "parser": (51, 26, 25),
        "kernelspec": (20, 11, 9),
        "wpbackend": (33, 19, 14),
        "fps": (40, 20, 20),
    }
    assert set(v4_sub) == set(expected)
    for sub, (total, defs, ctrls) in expected.items():
        s = v4_sub[sub]
        assert s["cases"] == total, sub
        assert s["defects"] == defs, sub
        assert s["defects_native_unsound"] == defs, sub
        assert s["defects_patched_sound"] == defs, sub
        assert s["controls"] == ctrls, sub
        assert s["controls_native_sound"] == ctrls, sub
        assert s["controls_patched_sound"] == ctrls, sub
        assert s["crashes_patched"] == 0, sub


@pytest.mark.unit
def test_v4_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [
        *(V4 / f for f in V4_CORE_FILES),
        *(V4 / n for n in V4_NOTES),
        *(V4 / "patches" / f"{s}.patch" for s in V4_SUBPATCHES),
        Path(__file__),
    ]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path}"

    md_files = [V4 / "README.md", V4 / "TCB_AUDIT.md", *(V4 / n for n in V4_NOTES)]
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md}: broken link {target}"
