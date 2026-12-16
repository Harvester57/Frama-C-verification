"""Gate 5: Native OCaml compilation, interface signature check, and smoke test."""

from __future__ import annotations

import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

from .config import StageConfig
from .extraction import ExtractionResult
from .hygiene import GateError


@dataclass(frozen=True)
class OcamlResult:
    """Outputs computed by Gate 5."""

    exported_operations_count: int | None
    verified_operations_count: int | None
    upstream_operations_count: int | None
    smoke_checks: int | None
    sig_stdout: str


def run_ocaml_check(
    cfg: StageConfig,
    rocq_dir: Path,
    extraction: ExtractionResult,
    tmp_compile: Path,
) -> OcamlResult:
    """Execute Gate 5 OCaml compilation, interface check, and smoke test."""
    o = cfg.ocaml
    e = cfg.extraction

    # Copy shims and extracted files into tmp_compile.
    for shim in cfg.hygiene.shims:
        shutil.copy2(rocq_dir / shim, tmp_compile / shim)
    for opt_shim in ("float_shim.ml", "float_shim_stubs.c"):
        p = rocq_dir / opt_shim
        if p.is_file() and not (tmp_compile / opt_shim).exists():
            shutil.copy2(p, tmp_compile / opt_shim)

    modules = [e.core_module] + ([e.diff_module] if e.diff_module else [])
    for mod in modules:
        for ext in ("ml", "mli"):
            fname = f"{mod}.{ext}"
            src = extraction.fresh_paths.get(fname, rocq_dir / "extracted" / fname)
            shutil.copy2(src, tmp_compile / fname)

    # Determine primary .mli for API validation.
    target_mod = o.mli_module or e.core_module
    primary_mli_path = tmp_compile / f"{target_mod}.mli"
    mli_text = primary_mli_path.read_text(encoding="utf-8")
    mli_names = re.findall(o.mli_pattern, mli_text, re.M)

    up_count = sum(1 for name in mli_names if name.endswith("_upstream"))
    ver_count = len(mli_names) - up_count

    if o.check_sig_block_in_file:
        body = (rocq_dir / o.check_sig_block_in_file).read_text(encoding="utf-8")
        m_sig = re.search(r"\(\* BEGIN SIGNATURE \*\)(.*?)\(\* END SIGNATURE \*\)", body, re.S)
        if not m_sig:
            raise GateError(f"ERROR: {o.check_sig_block_in_file} has no BEGIN/END SIGNATURE block")
        sig_names = re.findall(r"^\s*val\s+(api_\w+)\s*:", m_sig.group(1), re.M)
        if len(set(sig_names)) != len(sig_names):
            raise GateError(f"ERROR: duplicate api_* value in {o.check_sig_block_in_file}")
        if set(sig_names) != set(mli_names):
            raise GateError(
                f"ERROR: {o.check_sig_block_in_file} drifted from extracted interface: "
                f"missing={sorted(set(mli_names) - set(sig_names))}, "
                f"extra={sorted(set(sig_names) - set(mli_names))}"
            )
        code = (
            body.replace("__API_VALS__", str(len(mli_names)))
            .replace("__VER_VALS__", str(ver_count))
            .replace("__UP_VALS__", str(up_count))
        )
        (tmp_compile / "sig_check.ml").write_text(code, encoding="utf-8", newline="\n")
    else:
        if o.expected_api_ops:
            sig_names = list(o.expected_api_ops)
            if len(set(sig_names)) != len(sig_names):
                raise GateError("ERROR: duplicate api_* value in expected_api_ops")
            if len(set(mli_names)) != len(mli_names):
                raise GateError("ERROR: duplicate api_* value in extracted interface")
            if set(sig_names) != set(mli_names):
                raise GateError(
                    "ERROR: expected_api_ops drifted from extracted interface: "
                    f"missing={sorted(set(mli_names) - set(sig_names))}, "
                    f"extra={sorted(set(sig_names) - set(mli_names))}"
                )
            if o.api_v_file:
                api_v_text = (rocq_dir / o.api_v_file).read_text(encoding="utf-8")
                def_names = re.findall(o.api_v_pattern, api_v_text, re.M)
                if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
                    raise GateError(
                        f"ERROR: {o.api_v_file} definitions differ from expected_api_ops: "
                        f"{sorted(set(def_names) ^ set(sig_names))}"
                    )

        if o.sig_check_file:
            raw_sig = (rocq_dir / o.sig_check_file).read_text(encoding="utf-8")
            code = (
                raw_sig.replace("__API_VALS__", str(len(mli_names)))
                .replace("__VER_VALS__", str(ver_count))
                .replace("__UP_VALS__", str(up_count))
            )
            (tmp_compile / "sig_check.ml").write_text(code, encoding="utf-8", newline="\n")
        elif o.sig_check_ml:
            code = (
                o.sig_check_ml.replace("__API_VALS__", str(len(mli_names)))
                .replace("__VER_VALS__", str(ver_count))
                .replace("__UP_VALS__", str(up_count))
            )
            (tmp_compile / "sig_check.ml").write_text(code, encoding="utf-8", newline="\n")

    if o.smoke_ml:
        smoke_code = (
            o.smoke_ml.replace("__API_VALS__", str(len(mli_names)))
            .replace("__VER_VALS__", str(ver_count))
            .replace("__UP_VALS__", str(up_count))
        )
        (tmp_compile / "smoke.ml").write_text(smoke_code, encoding="utf-8", newline="\n")

    ocaml_inc: str | None = None
    for cmd in o.compile_commands:
        resolved_cmd: list[str] = []
        for tok in cmd:
            if "${OCAML_INC}" in tok or "$OCAML_INC" in tok:
                if ocaml_inc is None:
                    ocaml_inc = subprocess.check_output(["ocamlc", "-where"], text=True).strip()
                tok = tok.replace("${OCAML_INC}", ocaml_inc).replace("$OCAML_INC", ocaml_inc)
            resolved_cmd.append(tok)
        proc = subprocess.run(
            resolved_cmd,
            cwd=str(tmp_compile),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if proc.returncode != 0:
            raise GateError(f"ERROR: OCaml compile failed ({' '.join(resolved_cmd)}):\n{proc.stdout}")

    outputs: list[str] = []
    for binary in o.run_binaries:
        proc = subprocess.run(
            [binary],
            cwd=str(tmp_compile),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if proc.returncode != 0:
            raise GateError(f"ERROR: OCaml smoke binary {binary} failed (exit {proc.returncode}):\n{proc.stdout}")
        outputs.append(proc.stdout)

    sig_out = "\n".join(outputs)
    if o.smoke_ok_substring and o.smoke_ok_substring not in sig_out:
        raise GateError(f"ERROR: OCaml smoke output missing required marker {o.smoke_ok_substring!r}:\n{sig_out}")

    exported_ops: int | None = o.static_exported_ops
    if o.parse_exported_ops:
        m_ops = re.search(r"^(?:API_EXPORTED_OPS|EXPORTED_OPS)=(\d+)$", sig_out, re.M)
        if not m_ops:
            raise GateError(f"ERROR: sig_check did not print API_EXPORTED_OPS=<N>:\n{sig_out}")
        exported_ops = int(m_ops.group(1))

    if o.exported_ops_from_parity and extraction.diff_parity is not None:
        if o.exported_ops_from_parity == "core_operations":
            exported_ops = extraction.diff_parity.core_operations
        elif o.exported_ops_from_parity == "diff_operations":
            exported_ops = extraction.diff_parity.diff_operations

    verified_ops: int | None = None
    upstream_ops: int | None = None
    if o.parse_verified_upstream_ops:
        m_ver = re.search(r"^API_VERIFIED_OPS=(\d+)$", sig_out, re.M)
        m_up = re.search(r"^API_UPSTREAM_OPS=(\d+)$", sig_out, re.M)
        if not m_ver or not m_up:
            raise GateError(f"ERROR: sig_check did not print API_VERIFIED_OPS/API_UPSTREAM_OPS:\n{sig_out}")
        verified_ops = int(m_ver.group(1))
        upstream_ops = int(m_up.group(1))

    smoke_checks: int | None = None
    if o.parse_smoke_checks:
        m_sc = re.search(r"^SMOKE_CHECKS=(\d+)$", sig_out, re.M)
        if not m_sc:
            raise GateError(f"ERROR: sig_check did not print SMOKE_CHECKS=<N>:\n{sig_out}")
        smoke_checks = int(m_sc.group(1))

    return OcamlResult(
        exported_operations_count=exported_ops,
        verified_operations_count=verified_ops,
        upstream_operations_count=upstream_ops,
        smoke_checks=smoke_checks,
        sig_stdout=sig_out,
    )
