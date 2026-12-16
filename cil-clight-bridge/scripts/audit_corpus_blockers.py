#!/usr/bin/env python3
"""Read-only per-TU and ptests blocker audit for fc-certc real-world C99 coverage.

Runs strictly offline inside framac-certc:local (with /home/opam/corpus populated
from framac-realworld-corpus:local) against:
  1. All 19 benchmark targets / 147 TUs in realworld-benchmark/corpus_manifest.json.
  2. All 626 .c files under Frama-C's tests/ directory (upstream ptests), with deep
     per-stage diagnostics on every non-preprocess-error failure.

Produces cil-clight-bridge/reports/certc_blocker_audit.json recording:
  - Exact CompCert-eligible TU ceiling (total, by TU role, and per target).
  - Exact first-error strings from ccomp, export_cil_sexp, parse_clight,
    validate_glue, and cil_clight_validator, ranked by root cause.
  - All unlisted extern function names needed (with frequencies and sample signatures).
  - Tier A unlock estimates for both real-world TUs and ptests.
  - Per-target feasibility summary and Wave 1 deterministic harness recommendations.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import pathlib
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any

CURRENT_WHITELISTED_EXTERNS: frozenset[str] = frozenset(
    {
        "putchar",
        "abs",
        "labs",
        "memcmp",
        "strcmp",
        "strncmp",
        "strlen",
        "strnlen",
        "memcpy",
        "memmove",
        "memset",
    }
)

# Known benign non-ABI GNU/C attributes that do not alter memory layout or calling convention.
BENIGN_NON_ABI_ATTRIBUTES: frozenset[str] = frozenset(
    {
        "unused",
        "__unused__",
        "noreturn",
        "__noreturn__",
        "const",
        "__const__",
        "pure",
        "__pure__",
        "always_inline",
        "__always_inline__",
        "noinline",
        "__noinline__",
        "malloc",
        "__malloc__",
        "nonnull",
        "__nonnull__",
        "format",
        "__format__",
        "format_arg",
        "__format_arg__",
        "deprecated",
        "__deprecated__",
        "weak",
        "__weak__",
        "may_alias",
        "__may_alias__",
        "cold",
        "__cold__",
        "hot",
        "__hot__",
        "nothrow",
        "__nothrow__",
        "leaf",
        "__leaf__",
        "artificial",
        "__artificial__",
        "gnu_inline",
        "__gnu_inline__",
        "warn_unused_result",
        "__warn_unused_result__",
        "returns_twice",
        "__returns_twice__",
        "returns_nonnull",
        "__returns_nonnull__",
        "alloc_size",
        "__alloc_size__",
        "alloc_align",
        "__alloc_align__",
        "access",
        "__access__",
        "used",
        "__used__",
        "fallthrough",
        "__fallthrough__",
        "sentinel",
        "__sentinel__",
        "visibility",
        "__visibility__",
        "no_sanitize",
        "__no_sanitize__",
        "no_instrument_function",
        "__no_instrument_function__",
        "optimize",
        "__optimize__",
        "flatten",
        "__flatten__",
        "fd_arg",
        "__fd_arg__",
        "fd_arg_read",
        "__fd_arg_read__",
        "fd_arg_write",
        "__fd_arg_write__",
        "null_terminated_string_arg",
        "__null_terminated_string_arg__",
        "nonstring",
        "__nonstring__",
        "tainted_args",
        "__tainted_args__",
        "no_stack_protector",
        "__no_stack_protector__",
        "externally_visible",
        "__externally_visible__",
        "copy",
        "__copy__",
    }
)

# ABI- or layout-altering attributes that must stay fail-closed.
ABI_ALTERING_ATTRIBUTES: frozenset[str] = frozenset(
    {
        "packed",
        "__packed__",
        "aligned",
        "__aligned__",
        "transparent_union",
        "__transparent_union__",
        "mode",
        "__mode__",
        "vector_size",
        "__vector_size__",
        "section",
        "__section__",
        "regparm",
        "__regparm__",
        "cdecl",
        "__cdecl__",
        "stdcall",
        "__stdcall__",
        "fastcall",
        "__fastcall__",
        "ms_abi",
        "__ms_abi__",
        "sysv_abi",
        "__sysv_abi__",
        "designated_init",
        "__designated_init__",
        "scalar_storage_order",
        "__scalar_storage_order__",
    }
)

# Standard C99/POSIX non-variadic libc functions suitable for Stage 48 audited extern specs.
STAGE48_CANDIDATE_LIBC: dict[str, tuple[str, str]] = {
    "memchr": ("ExtReadOnlyMem", "memchr(const void*, int, size_t) -> void*"),
    "strchr": ("ExtReadOnlyMem", "strchr(const char*, int) -> char*"),
    "strrchr": ("ExtReadOnlyMem", "strrchr(const char*, int) -> char*"),
    "strstr": ("ExtReadOnlyMem", "strstr(const char*, const char*) -> char*"),
    "strspn": ("ExtReadOnlyMem", "strspn(const char*, const char*) -> size_t"),
    "strcspn": ("ExtReadOnlyMem", "strcspn(const char*, const char*) -> size_t"),
    "strpbrk": ("ExtReadOnlyMem", "strpbrk(const char*, const char*) -> char*"),
    "strcpy": ("ExtBoundedWriteDst", "strcpy(char*, const char*) -> char*"),
    "strncpy": ("ExtBoundedWriteDst", "strncpy(char*, const char*, size_t) -> char*"),
    "strcat": ("ExtBoundedWriteDst", "strcat(char*, const char*) -> char*"),
    "strncat": ("ExtBoundedWriteDst", "strncat(char*, const char*, size_t) -> char*"),
    "strtol": ("ExtReadOnlyMem", "strtol(const char*, char**, int) -> long"),
    "strtoul": ("ExtReadOnlyMem", "strtoul(const char*, char**, int) -> unsigned long"),
    "strtoll": ("ExtReadOnlyMem", "strtoll(const char*, char**, int) -> long long"),
    "strtoull": ("ExtReadOnlyMem", "strtoull(const char*, char**, int) -> unsigned long long"),
    "atoi": ("ExtReadOnlyMem", "atoi(const char*) -> int"),
    "atol": ("ExtReadOnlyMem", "atol(const char*) -> long"),
    "atoll": ("ExtReadOnlyMem", "atoll(const char*) -> long long"),
    "llabs": ("ExtPure", "llabs(long long) -> long long"),
    "fabs": ("ExtPure", "fabs(double) -> double"),
    "fabsf": ("ExtPure", "fabsf(float) -> float"),
    "sqrt": ("ExtPure", "sqrt(double) -> double"),
    "sqrtf": ("ExtPure", "sqrtf(float) -> float"),
    "floor": ("ExtPure", "floor(double) -> double"),
    "floorf": ("ExtPure", "floorf(float) -> float"),
    "ceil": ("ExtPure", "ceil(double) -> double"),
    "ceilf": ("ExtPure", "ceilf(float) -> float"),
    "rint": ("ExtPure", "rint(double) -> double"),
    "round": ("ExtPure", "round(double) -> double"),
    "trunc": ("ExtPure", "trunc(double) -> double"),
    "fmod": ("ExtPure", "fmod(double, double) -> double"),
    "copysign": ("ExtPure", "copysign(double, double) -> double"),
    "scalbn": ("ExtPure", "scalbn(double, int) -> double"),
    "ldexp": ("ExtPure", "ldexp(double, int) -> double"),
    "frexp": ("ExtBoundedWriteDst", "frexp(double, int*) -> double"),
    "sin": ("ExtPure", "sin(double) -> double"),
    "cos": ("ExtPure", "cos(double) -> double"),
    "tan": ("ExtPure", "tan(double) -> double"),
    "atan": ("ExtPure", "atan(double) -> double"),
    "atan2": ("ExtPure", "atan2(double, double) -> double"),
    "asin": ("ExtPure", "asin(double) -> double"),
    "acos": ("ExtPure", "acos(double) -> double"),
    "exp": ("ExtPure", "exp(double) -> double"),
    "log": ("ExtPure", "log(double) -> double"),
    "log10": ("ExtPure", "log10(double) -> double"),
    "pow": ("ExtPure", "pow(double, double) -> double"),
    "fma": ("ExtPure", "fma(double, double, double) -> double"),
    "sinf": ("ExtPure", "sinf(float) -> float"),
    "cosf": ("ExtPure", "cosf(float) -> float"),
    "atan2f": ("ExtPure", "atan2f(float, float) -> float"),
    "expf": ("ExtPure", "expf(float) -> float"),
    "logf": ("ExtPure", "logf(float) -> float"),
    "powf": ("ExtPure", "powf(float, float) -> float"),
    "isalpha": ("ExtPure", "isalpha(int) -> int"),
    "isdigit": ("ExtPure", "isdigit(int) -> int"),
    "isalnum": ("ExtPure", "isalnum(int) -> int"),
    "isspace": ("ExtPure", "isspace(int) -> int"),
    "isxdigit": ("ExtPure", "isxdigit(int) -> int"),
    "isprint": ("ExtPure", "isprint(int) -> int"),
    "isupper": ("ExtPure", "isupper(int) -> int"),
    "islower": ("ExtPure", "islower(int) -> int"),
    "tolower": ("ExtPure", "tolower(int) -> int"),
    "toupper": ("ExtPure", "toupper(int) -> int"),
    "puts": ("ExtIoPure", "puts(const char*) -> int"),
    "fputc": ("ExtIoPure", "fputc(int, FILE*) -> int"),
    "fputs": ("ExtIoPure", "fputs(const char*, FILE*) -> int"),
    "fwrite": ("ExtIoPure", "fwrite(const void*, size_t, size_t, FILE*) -> size_t"),
    "fread": ("ExtBoundedWriteDst", "fread(void*, size_t, size_t, FILE*) -> size_t"),
    "fflush": ("ExtIoPure", "fflush(FILE*) -> int"),
    "exit": ("ExtIoPure", "exit(int) -> void"),
    "abort": ("ExtIoPure", "abort(void) -> void"),
    "malloc": ("ExtBoundedWriteDst", "malloc(size_t) -> void*"),
    "calloc": ("ExtBoundedWriteDst", "calloc(size_t, size_t) -> void*"),
    "realloc": ("ExtBoundedWriteDst", "realloc(void*, size_t) -> void*"),
    "free": ("ExtBoundedWriteDst", "free(void*) -> void"),
}

DUMMY_X86_64_CIL_JSON: dict[str, Any] = {
    "machdep": {
        "ptr_size": 8,
        "big_endian": False,
        "char_signed": True,
        "sizeof_short": 2,
        "sizeof_int": 4,
        "sizeof_long": 8,
        "sizeof_longlong": 8,
        "sizeof_float": 4,
        "sizeof_double": 8,
        "alignof_short": 2,
        "alignof_int": 4,
        "alignof_long": 8,
        "alignof_longlong": 8,
        "alignof_float": 4,
        "alignof_double": 8,
        "alignof_ptr": 8,
    },
    "composites": [],
    "globals": [],
    "functions": [],
    "exports": [],
    "imports": [],
    "properties": [],
    "eva_invariants": [],
}


def _extract_ccomp_cpp_flags(cpp_extra: str) -> list[str]:
    """Extract preprocessor flags accepted by ccomp (-I, -D, -U, -include)."""
    tokens = shlex.split(cpp_extra)
    out: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in ("-I", "-D", "-U", "-include") and i + 1 < len(tokens):
            out.extend([tok, tokens[i + 1]])
            i += 2
            continue
        if tok.startswith(("-I", "-D", "-U")) and len(tok) > 2:
            out.append(tok)
        i += 1
    return out


def _extract_cpp_flags_from_fc_flags(fc_flags: list[str]) -> list[str]:
    """Extract safe -I/-D/-U/-include flags embedded inside fc_flags (-cpp-command)."""
    out: list[str] = []
    i = 0
    while i < len(fc_flags):
        tok = str(fc_flags[i])
        if tok == "-cpp-command" and i + 1 < len(fc_flags):
            out.extend(_extract_ccomp_cpp_flags(str(fc_flags[i + 1])))
            i += 2
            continue
        if tok.startswith("-cpp-command="):
            out.extend(_extract_ccomp_cpp_flags(tok.split("=", 1)[1]))
        i += 1
    return out


def _resolve_target_cpp_flags(
    *,
    cwd: pathlib.Path,
    cpp_extra_raw: str,
    fc_flags: list[str],
    extra_includes: list[str],
) -> tuple[list[str], list[str]]:
    """Return (resolved_ccomp_flags, resolved_fc_cpp_tokens) for a manifest target."""
    raw_flags = _extract_ccomp_cpp_flags(cpp_extra_raw)
    raw_flags.extend(_extract_cpp_flags_from_fc_flags(fc_flags))

    resolved_ccomp: list[str] = []
    resolved_fc: list[str] = []
    seen_inc: set[str] = set()

    def _add_inc(inc_path: pathlib.Path) -> None:
        s = str(inc_path)
        if s not in seen_inc:
            seen_inc.add(s)
            resolved_ccomp.append(f"-I{s}")
            resolved_fc.append(f"-I{s}")

    i = 0
    while i < len(raw_flags):
        tok = raw_flags[i]
        if tok == "-I" and i + 1 < len(raw_flags):
            inc = pathlib.Path(raw_flags[i + 1])
            if not inc.is_absolute():
                inc = (cwd / inc).resolve()
            _add_inc(inc)
            i += 2
            continue
        if tok.startswith("-I") and len(tok) > 2:
            inc = pathlib.Path(tok[2:])
            if not inc.is_absolute():
                inc = (cwd / inc).resolve()
            _add_inc(inc)
            i += 1
            continue
        if tok == "-include" and i + 1 < len(raw_flags):
            inc = pathlib.Path(raw_flags[i + 1])
            if not inc.is_absolute():
                inc = (cwd / inc).resolve()
            resolved_ccomp.extend(["-include", str(inc)])
            resolved_fc.extend(["-include", str(inc)])
            i += 2
            continue
        resolved_ccomp.append(tok)
        resolved_fc.append(tok)
        i += 1

    if extra_includes:
        resolved_ccomp.extend(extra_includes)
        resolved_fc.extend(extra_includes)

    _add_inc(cwd)
    return resolved_ccomp, resolved_fc


def _run_cmd(
    cmd: list[str],
    *,
    cwd: pathlib.Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 30,
) -> tuple[int, str, str, bool]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd is not None else None,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout or "", proc.stderr or "", False
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT", True


def _first_meaningful_error_line(stderr: str, stdout: str) -> str:
    combined = "\n".join(p for p in (stderr, stdout) if p)
    lines = [ln.strip() for ln in combined.splitlines() if ln.strip()]
    if not lines:
        return ""
    for pat in (
        r"export_cil:",
        r"parse_clight:",
        r"validate_glue:",
        r"\bfatal error:",
        r"\berror:",
        r"\bError:",
        r"\bsyntax error\b",
        r"\[kernel\]\s*User Error:",
        r"\[kernel:[a-z0-9_-]+\]",
        r"Fatal error:",
    ):
        for ln in lines:
            if re.search(pat, ln):
                return ln[:300]
    return lines[0][:300]


def _normalize_ccomp_error(raw: str) -> str:
    if not raw:
        return ""
    s = raw.strip()
    # Strip leading file:line:col: prefix
    s = re.sub(r"^[^:\s]+:\d+(?::\d+)?:\s*", "", s)
    # Normalize quoted file paths in missing header errors
    s = re.sub(r"'[^']+': No such file or directory", "<HEADER>: No such file or directory", s)
    s = re.sub(r"[^:\s]+\.h: No such file or directory", "<HEADER>: No such file or directory", s)
    # Normalize specific undeclared identifier names except Frama_C_* / __builtin_*
    m_undecl = re.match(r"^(error:\s*)?use of undeclared identifier '([^']+)'(.*)$", s)
    if m_undecl:
        ident = m_undecl.group(2)
        if ident.startswith(("Frama_C_", "__builtin_", "__fc_")):
            return f"error: use of undeclared identifier '{ident}'"
        return "error: use of undeclared identifier '<IDENT>'"
    m_unk = re.match(r"^(error:\s*)?unknown type name '([^']+)'(.*)$", s)
    if m_unk:
        ident = m_unk.group(2)
        if ident.startswith(("__int128", "__uint128", "__float", "__builtin", "_Float")):
            return f"error: unknown type name '{ident}'"
        return "error: unknown type name '<TYPE>'"
    return s[:240]


def _categorize_ccomp_error(raw: str, *, uses_fc_builtin: bool) -> str:
    low = raw.lower()
    if not raw:
        return "ok"
    if raw == "TIMEOUT":
        return "timeout"
    if "__fc_builtin.h" in low or "frama_c_" in low or (uses_fc_builtin and "no such file" in low):
        return "ccomp_fc_builtin"
    if "passing" in low and ("struct" in low or "union" in low) and "value" in low:
        return "ccomp_struct_passing"
    if "returning" in low and ("struct" in low or "union" in low) and "value" in low:
        return "ccomp_struct_passing"
    if "-fstruct-passing" in low:
        return "ccomp_struct_passing"
    if "bitfield" in low or "bit-field" in low:
        return "ccomp_bitfield"
    if "long double" in low or "__int128" in low or "__uint128" in low or "_float" in low or "__float128" in low:
        return "ccomp_int128_or_long_double"
    if "variable-length array" in low or "variable length array" in low or "variably modified" in low:
        return "ccomp_vla"
    if "inline assembly" in low or "'asm'" in low or "extended asm" in low or "asm " in low:
        return "ccomp_inline_asm"
    if "no such file or directory" in low:
        return "ccomp_missing_header"
    if "redefinition of " in low and "different type" in low:
        return "ccomp_header_conflict"
    if "unimplemented" in low or "unsupported" in low or "__builtin" in low or "attribute" in low or "gnu" in low:
        return "ccomp_gnu_ext_or_unsupported"
    if "syntax error" in low or "parse error" in low:
        return "ccomp_syntax_or_gnu_ext"
    if "undeclared" in low or "unknown type" in low:
        return "ccomp_undeclared_or_type_error"
    return "ccomp_other_error"


def _normalize_bridge_error(raw: str) -> str:
    if not raw:
        return ""
    s = raw.strip()
    # Keep attribute name verbatim, normalize only token number
    s = re.sub(r"\bat token \d+\b", "at token <N>", s)
    s = re.sub(r"\bopened at token \d+\b", "opened at token <N>", s)
    s = re.sub(r"\bat \d+\b", "at <N>", s)
    # Normalize string literal payload inside TStrLit("...")
    s = re.sub(r'TStrLit\(".*?"\)', 'TStrLit("<STR>")', s)
    # Normalize specific composite/global/function/field names in common export_cil messages
    s = re.sub(
        r"export_cil: unsupported wide string initializer on global \S+",
        "export_cil: unsupported wide string initializer on global <NAME>",
        s,
    )
    s = re.sub(
        r"export_cil: unsupported union \S+ in CompoundInit", "export_cil: unsupported union <NAME> in CompoundInit", s
    )
    s = re.sub(
        r"export_cil: incomplete composite \S+ has no fields",
        "export_cil: incomplete composite <NAME> has no fields",
        s,
    )
    s = re.sub(
        r"export_cil: incomplete struct \S+ in CompoundInit", "export_cil: incomplete struct <NAME> in CompoundInit", s
    )
    s = re.sub(r"export_cil: unsupported variadic function \S+", "export_cil: unsupported variadic function <NAME>", s)
    s = re.sub(
        r"export_cil: StrInit on non-sized-array global \S+", "export_cil: StrInit on non-sized-array global <NAME>", s
    )
    s = re.sub(
        r"export_cil: bytesSizeOf failed for composite \S+ \(.*\)",
        "export_cil: bytesSizeOf failed for composite <NAME>",
        s,
    )
    s = re.sub(
        r"parse_clight: composite '[^']+' is a union, expected struct in initializer",
        "parse_clight: composite '<NAME>' is a union, expected struct in initializer",
        s,
    )
    s = re.sub(
        r"parse_clight: unknown composite tag '[^']+' in (sizeof|alignof)",
        r"parse_clight: unknown composite tag '<NAME>' in \1",
        s,
    )
    s = re.sub(r"parse_clight: unknown identifier '[^']+'", "parse_clight: unknown identifier '<NAME>'", s)
    s = re.sub(
        r"parse_clight: unknown field '[^']+' in composite '[^']+'",
        "parse_clight: unknown field '<FIELD>' in composite '<COMP>'",
        s,
    )
    s = re.sub(
        r"parse_clight: malformed/unnamed local declaration in '[^']+'",
        "parse_clight: malformed/unnamed local declaration in '<FN>'",
        s,
    )
    s = re.sub(
        r"parse_clight: expected function type for '[^']+'", "parse_clight: expected function type for '<FN>'", s
    )
    return s[:240]


def _extract_unsupported_attribute(raw: str) -> str | None:
    m = re.search(r"parse_clight:\s*unsupported attribute '([^']+)'", raw)
    if m:
        return m.group(1)
    return None


def _categorize_bridge_error(stage: str, raw: str, validator_error_kind: str | None = None) -> str:
    if raw == "TIMEOUT":
        return "timeout"
    low = raw.lower()
    attr = _extract_unsupported_attribute(raw)
    if attr is not None:
        if attr in ABI_ALTERING_ATTRIBUTES:
            return "abi_altering_attribute"
        if attr in BENIGN_NON_ABI_ATTRIBUTES:
            return "benign_non_abi_attribute"
        return "other_attribute"
    if "tstrlit" in low or "string literal" in low or "strinit" in low:
        return "str_lit_expr"
    if "unsupported pointer global singleinit" in low or "non-zero offset" in low or "global pointer" in low:
        return "global_ptr_offset_init"
    if "unsupported union" in low or "is a union, expected struct in initializer" in low:
        return "union_init"
    if "incomplete array type" in low:
        return "incomplete_extern_array"
    if "variadic" in low or "tbuiltin_va_list" in low or "'...'" in low:
        return "variadic_or_va_list"
    if "iint128" in low or "iuint128" in low or "flongdouble" in low:
        return "int128_or_long_double"
    if "inline assembly" in low or "gasm" in low:
        return "inline_asm"
    if "bitfield" in low or validator_error_kind == "BitfieldUnsupported":
        return "bitfield"
    if "indirect" in low or "function pointer" in low:
        return "indirect_call"
    if "unsupported global singleinit" in low:
        return "other_global_init"
    if "incomplete composite" in low or "incomplete struct" in low:
        return "incomplete_composite"
    if "expected" in low and "in struct initializer" in low:
        return "struct_init_parse"
    if "unsupported braced global initializer" in low or "unsupported scalar global initializer" in low:
        return "clight_global_init_parse"
    if stage == "validator" and validator_error_kind:
        mapping = {
            "TypeOrSignednessMismatch": "validator_type_or_signedness",
            "ControlFlowMismatch": "validator_control_flow",
            "MachdepMismatch": "validator_machdep",
            "FloatLiteralMismatch": "validator_float_literal",
            "GlobalInitMismatch": "validator_global_init",
            "EvalOrderSideEffectHazard": "validator_eval_order_hazard",
            "VolatileMismatch": "validator_volatile_mismatch",
            "ImplicitCastMismatch": "validator_implicit_cast",
            "UnsupportedAsmOrGnuExt": "validator_unsupported_asm_or_gnu",
            "UnresolvedExtern": "unlisted_extern_symbol",
            "CrossTuInterfaceMismatch": "validator_cross_tu_interface",
            "CrossTuCompositeMismatch": "validator_cross_tu_composite",
            "DuplicateStrongSymbol": "validator_duplicate_symbol",
        }
        return mapping.get(validator_error_kind, f"validator_{validator_error_kind}")
    if stage == "export_cil":
        return "other_export_cil"
    if stage == "parse_clight":
        return "other_parse_clight"
    if stage == "validate_glue":
        return "other_validate_glue"
    if stage == "framac_parse":
        return "framac_parse_or_type_error"
    return "other"


def _tier_a_tag_of_category(cat: str) -> str | None:
    mapping = {
        "str_lit_expr": "str_lit_expr",
        "global_ptr_offset_init": "global_ptr_offset_init",
        "union_init": "union_init",
        "incomplete_extern_array": "incomplete_extern_array",
        "benign_non_abi_attribute": "benign_non_abi_attribute",
        "unlisted_extern_symbol": "stage48_libc_externs",
    }
    return mapping.get(cat)


def _strip_c_comments_and_preproc(src: str) -> str:
    # Remove block comments, line comments, preprocessor lines, and quoted literals
    src = re.sub(r"/\*.*?\*/", " ", src, flags=re.DOTALL)
    src = re.sub(r"//[^\n]*", " ", src)
    src = re.sub(r"^\s*#[^\n]*", " ", src, flags=re.MULTILINE)
    src = re.sub(r'"(?:\\.|[^"\\])*"', '""', src)
    src = re.sub(r"'(?:\\.|[^'\\])*'", "''", src)
    return src


def _extract_clight_symbols(light_c_text: str) -> tuple[list[tuple[str, str]], set[str], bool]:
    """Parse CompCert .light.c top-level declarations.

    Returns:
      - extern_funcs: list of (name, signature_snippet) for non-builtin extern functions
      - defined_funcs: set of top-level defined function names
      - has_indirect_call: heuristic indicator of function-pointer calls in .light.c
    """
    clean = _strip_c_comments_and_preproc(light_c_text)
    has_indirect_call = bool(re.search(r"\(\s*\*\s*\$?\w+\s*\)\s*\(", clean))

    # Split top-level items while tracking brace depth
    extern_funcs: list[tuple[str, str]] = []
    seen_ext: set[str] = set()
    defined_funcs: set[str] = set()

    n = len(clean)
    i = 0
    depth = 0
    buf: list[str] = []

    def _handle_decl(stmt: str, is_def: bool) -> None:
        s = " ".join(stmt.split()).strip()
        if not s:
            return
        if s.startswith(("struct ", "union ", "enum ", "typedef ")):
            # Only skip pure tag/typedef declarations (no function header)
            if "(" not in s:
                return
        # Skip function-pointer variable declarations like `extern void (*fp)(int)`
        if re.search(r"\(\s*\*\s*\w+\s*\)\s*\(", s):
            return
        # Match function name before top-level parameter list `(`
        # Handle attributes after parameters, e.g. `extern int foo(int) __attribute__((noreturn))`
        # Find the first `(` not belonging to `__attribute__`
        s_no_attr = re.sub(r"__attribute__?\s*\(\s*\([^)]*\)\s*\)", " ", s)
        m = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", s_no_attr)
        if not m:
            return
        fname = m.group(1)
        if fname in ("if", "while", "for", "switch", "return", "sizeof", "alignof", "_Alignof", "__alignof__"):
            return
        if is_def:
            defined_funcs.add(fname)
            return
        if not is_def and "=" in s:
            return
        if fname.startswith(("__compcert_", "__builtin_")):
            return
        if s.startswith("extern "):
            if fname not in seen_ext and fname not in defined_funcs:
                seen_ext.add(fname)
                extern_funcs.append((fname, s[:180]))

    while i < n:
        ch = clean[i]
        if ch == "{":
            if depth == 0:
                header = "".join(buf)
                buf.clear()
                if "(" in header and "=" not in header:
                    _handle_decl(header, is_def=True)
            depth += 1
        elif ch == "}":
            if depth > 0:
                depth -= 1
            if depth == 0:
                buf.clear()
        elif ch == ";" and depth == 0:
            decl = "".join(buf)
            buf.clear()
            _handle_decl(decl, is_def=False)
        else:
            if depth == 0:
                buf.append(ch)
        i += 1

    extern_funcs = [(nm, sig) for (nm, sig) in extern_funcs if nm not in defined_funcs]
    return extern_funcs, defined_funcs, has_indirect_call


def _classify_tu_role(path: pathlib.Path, realworld_work_dir: pathlib.Path) -> tuple[str, bool]:
    """Return (tu_role, uses_fc_builtin)."""
    p_posix = path.as_posix()
    try:
        txt = path.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        txt = ""
    uses_fc_builtin = bool(re.search(r"__fc_builtin\.h|Frama_C_[A-Za-z0-9_]+", txt))

    if "/share/frama-c/share/libc/" in p_posix:
        return "framac_share_libc", uses_fc_builtin

    try:
        path.relative_to(realworld_work_dir / "harnesses")
        return "eva_harness_or_stub", uses_fc_builtin
    except ValueError:
        pass

    name_low = path.name.lower()
    if name_low in ("fc_stubs.c", "stubs.c") or name_low.endswith("_driver.c"):
        return "eva_harness_or_stub", uses_fc_builtin

    if "/.frama-c/" in p_posix:
        return "eva_harness_or_stub", uses_fc_builtin

    is_test_or_example = bool(
        re.search(r"/(test|tests|example|examples)/", p_posix, flags=re.IGNORECASE)
        or name_low in ("test.c", "tests.c", "gx4-45_test.c")
        or name_low.startswith("test-")
    )
    if uses_fc_builtin:
        return "upstream_with_fc_builtin", True
    if is_test_or_example:
        return "upstream_test_or_example", False
    return "upstream_library", False


def _audit_single_tu(
    *,
    target_id: str,
    tu_path: pathlib.Path,
    tu_rel: str,
    tu_role: str,
    uses_fc_builtin: bool,
    ccomp_flags: list[str],
    fc_cpp_tokens: list[str],
    ccomp_bin: str,
    framac_bin: str,
    exporter_cmxs: pathlib.Path,
    validator_exe: pathlib.Path,
    timeout_s: int,
) -> dict[str, Any]:
    t0 = time.monotonic()
    rec: dict[str, Any] = {
        "target_id": target_id,
        "tu_rel": tu_rel,
        "tu_path": str(tu_path),
        "tu_role": tu_role,
        "uses_fc_builtin": uses_fc_builtin,
        "ccomp_ok": False,
        "ccomp_rc": -1,
        "ccomp_first_error": "",
        "ccomp_first_error_norm": "",
        "ccomp_category": "not_run",
        "export_cil_ok": False,
        "export_cil_status": "not_run",
        "export_cil_first_error": "",
        "export_cil_first_error_norm": "",
        "export_cil_category": "",
        "parse_clight_ok": False,
        "parse_clight_first_error": "",
        "parse_clight_first_error_norm": "",
        "parse_clight_category": "",
        "parse_clight_unsupported_attr": None,
        "validator_status": "not_run",
        "validator_error_kind": None,
        "validator_error_code": None,
        "validator_error_detail": None,
        "validator_glue_error": "",
        "validator_category": "",
        "validator_functions_ok": 0,
        "validator_functions_total": 0,
        "has_indirect_call_hint": False,
        "defined_funcs": [],
        "extern_funcs": [],
        "extern_func_sigs": {},
        "cil_import_funcs": [],
        "cil_export_funcs": [],
        "tier_a_blockers": [],
        "elapsed_seconds": 0.0,
    }

    with tempfile.TemporaryDirectory(prefix="certc_tu_audit_") as tmp_s:
        tmp = pathlib.Path(tmp_s)
        out_obj = tmp / f"{tu_path.stem}.o"
        light_c = tmp / f"{tu_path.stem}.light.c"

        # (a) Stock CompCert ccomp -dclight -c
        ccomp_cmd = [ccomp_bin, "-dclight", "-c", *ccomp_flags, str(tu_path), "-o", str(out_obj)]
        rc, out, err, timed_out = _run_cmd(ccomp_cmd, cwd=tmp, timeout=timeout_s)
        rec["ccomp_rc"] = rc
        if timed_out:
            rec["ccomp_first_error"] = "TIMEOUT"
            rec["ccomp_first_error_norm"] = "TIMEOUT"
            rec["ccomp_category"] = "timeout"
            rec["elapsed_seconds"] = round(time.monotonic() - t0, 3)
            return rec

        if rc == 0 and light_c.is_file() and out_obj.is_file():
            rec["ccomp_ok"] = True
            rec["ccomp_category"] = "ok"
        else:
            first_err = _first_meaningful_error_line(err, out)
            rec["ccomp_first_error"] = first_err
            rec["ccomp_first_error_norm"] = _normalize_ccomp_error(first_err)
            rec["ccomp_category"] = _categorize_ccomp_error(first_err, uses_fc_builtin=uses_fc_builtin)
            rec["elapsed_seconds"] = round(time.monotonic() - t0, 3)
            return rec

        # Extract extern/defined functions directly from .light.c
        light_txt = light_c.read_text(encoding="utf-8", errors="ignore")
        ext_pairs, def_funcs, has_indirect = _extract_clight_symbols(light_txt)
        rec["defined_funcs"] = sorted(def_funcs)
        rec["extern_funcs"] = [nm for nm, _ in ext_pairs]
        rec["extern_func_sigs"] = {nm: sig for nm, sig in ext_pairs}
        rec["has_indirect_call_hint"] = has_indirect

        # (b1) Frama-C + export_cil_sexp (no -eva, isolating CIL export)
        cil_json_path = tmp / f"{tu_path.stem}.cil.json"
        fc_cmd = [framac_bin, "-machdep", "gcc_x86_64"]
        if fc_cpp_tokens:
            cpp_joined = " ".join(shlex.quote(tok) for tok in fc_cpp_tokens)
            fc_cmd.append(f"-cpp-extra-args={cpp_joined}")
        fc_cmd.extend(["-load-module", str(exporter_cmxs), str(tu_path)])
        fc_env = os.environ.copy()
        fc_env["FC_CERTC_EXPORT_JSON"] = str(cil_json_path)
        fc_rc, fc_out, fc_err, fc_to = _run_cmd(fc_cmd, cwd=tmp, env=fc_env, timeout=timeout_s)
        if fc_to:
            rec["export_cil_status"] = "timeout"
            rec["export_cil_first_error"] = "TIMEOUT"
            rec["export_cil_first_error_norm"] = "TIMEOUT"
            rec["export_cil_category"] = "timeout"
        elif fc_rc == 0 and cil_json_path.is_file():
            rec["export_cil_ok"] = True
            rec["export_cil_status"] = "ok"
            rec["export_cil_category"] = "ok"
            try:
                cil_data = json.loads(cil_json_path.read_text(encoding="utf-8"))
                rec["cil_import_funcs"] = sorted(
                    {
                        str(imp["name"])
                        for imp in cil_data.get("imports", [])
                        if isinstance(imp, dict) and imp.get("is_func")
                    }
                )
                rec["cil_export_funcs"] = sorted(
                    {
                        str(exp["name"])
                        for exp in cil_data.get("exports", [])
                        if isinstance(exp, dict) and exp.get("is_func")
                    }
                )
            except Exception:
                pass
        else:
            combined_fc = "\n".join(p for p in (fc_err, fc_out) if p)
            m_exp = re.search(r"export_cil:[^\r\n\"]+", combined_fc)
            if m_exp:
                exp_err = m_exp.group(0).strip()
                rec["export_cil_status"] = "export_cil_error"
                rec["export_cil_first_error"] = exp_err
                rec["export_cil_first_error_norm"] = _normalize_bridge_error(exp_err)
                rec["export_cil_category"] = _categorize_bridge_error("export_cil", exp_err)
            else:
                first_fc = _first_meaningful_error_line(fc_err, fc_out)
                rec["export_cil_status"] = "framac_parse_error"
                rec["export_cil_first_error"] = first_fc
                rec["export_cil_first_error_norm"] = _normalize_ccomp_error(first_fc)
                rec["export_cil_category"] = "framac_parse_or_type_error"

        # (b2) parse_clight + cil_clight_validator
        # If export_cil succeeded, run full validator; otherwise run with dummy CIL JSON to audit parse_clight independently.
        verdict_path = tmp / "verdict.json"
        if rec["export_cil_ok"]:
            val_cil = cil_json_path
        else:
            val_cil = tmp / "dummy_cil.json"
            val_cil.write_text(json.dumps(DUMMY_X86_64_CIL_JSON), encoding="utf-8")

        val_cmd = [
            str(validator_exe),
            "--cil",
            str(val_cil),
            "--clight",
            str(light_c),
            "--target",
            "x86_64-linux",
            "--out",
            str(verdict_path),
        ]
        val_rc, val_out, val_err, val_to = _run_cmd(val_cmd, cwd=tmp, timeout=timeout_s)
        if val_to:
            rec["parse_clight_first_error"] = "TIMEOUT"
            rec["parse_clight_first_error_norm"] = "TIMEOUT"
            rec["parse_clight_category"] = "timeout"
            rec["validator_status"] = "timeout"
        else:
            verdict: dict[str, Any] | None = None
            if verdict_path.is_file():
                try:
                    loaded = json.loads(verdict_path.read_text(encoding="utf-8"))
                    if isinstance(loaded, dict):
                        verdict = loaded
                except Exception:
                    verdict = None

            err_kind = str(verdict.get("error_kind") or "") if verdict else ""
            parser_err = str(verdict.get("parser_error") or "") if verdict else ""
            glue_err = str(verdict.get("glue_error") or "") if verdict else ""

            if not parser_err and "parse_clight:" in (val_err + "\n" + val_out):
                m_p = re.search(r"parse_clight:[^\r\n\"]+", val_err + "\n" + val_out)
                if m_p:
                    parser_err = m_p.group(0).strip()
                    err_kind = "ParseClightError"

            if err_kind == "ParseClightError" or parser_err:
                rec["parse_clight_ok"] = False
                rec["parse_clight_first_error"] = parser_err or _first_meaningful_error_line(val_err, val_out)
                rec["parse_clight_first_error_norm"] = _normalize_bridge_error(rec["parse_clight_first_error"])
                rec["parse_clight_category"] = _categorize_bridge_error("parse_clight", rec["parse_clight_first_error"])
                rec["parse_clight_unsupported_attr"] = _extract_unsupported_attribute(rec["parse_clight_first_error"])
                if rec["export_cil_ok"]:
                    rec["validator_status"] = "parse_clight_error"
                    rec["validator_error_kind"] = "ParseClightError"
                    rec["validator_category"] = rec["parse_clight_category"]
            else:
                rec["parse_clight_ok"] = True
                rec["parse_clight_category"] = "ok"
                if rec["export_cil_ok"]:
                    if verdict is not None and verdict.get("status") == "ok" and val_rc == 0:
                        rec["validator_status"] = "ok"
                        rec["validator_category"] = "ok"
                    elif err_kind == "ValidateGlueError" or glue_err:
                        rec["validator_status"] = "validate_glue_error"
                        rec["validator_error_kind"] = "ValidateGlueError"
                        rec["validator_glue_error"] = glue_err or _first_meaningful_error_line(val_err, val_out)
                        rec["validator_category"] = _categorize_bridge_error(
                            "validate_glue", rec["validator_glue_error"]
                        )
                    else:
                        rec["validator_status"] = "validator_error"
                        rec["validator_error_kind"] = err_kind or "UnknownValidatorError"
                        rec["validator_error_code"] = verdict.get("error_code") if verdict else None
                        rec["validator_error_detail"] = verdict.get("error_detail") if verdict else None
                        rec["validator_category"] = _categorize_bridge_error(
                            "validator", "", validator_error_kind=rec["validator_error_kind"]
                        )
                    if verdict and isinstance(verdict.get("functions"), list):
                        fns = verdict["functions"]
                        rec["validator_functions_total"] = len(fns)
                        rec["validator_functions_ok"] = sum(
                            1 for f in fns if isinstance(f, dict) and f.get("status") == "ok"
                        )

    # Compute Tier A tags hit on this CompCert-eligible TU
    tier_a_tags: set[str] = set()
    for cat in (rec["export_cil_category"], rec["parse_clight_category"], rec["validator_category"]):
        tag = _tier_a_tag_of_category(str(cat))
        if tag:
            tier_a_tags.add(tag)
    rec["tier_a_blockers"] = sorted(tier_a_tags)
    rec["elapsed_seconds"] = round(time.monotonic() - t0, 3)
    return rec


def audit_realworld_benchmark(
    *,
    manifest_path: pathlib.Path,
    realworld_work_dir: pathlib.Path,
    ccomp_bin: str,
    framac_bin: str,
    exporter_cmxs: pathlib.Path,
    validator_exe: pathlib.Path,
    timeout_s: int,
    jobs: int,
) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    targets_raw: list[dict[str, Any]] = list(manifest["targets"])
    work_dir_str = str(realworld_work_dir)

    work_items: list[dict[str, Any]] = []
    target_meta: dict[str, dict[str, Any]] = {}

    for t in targets_raw:
        tid = str(t["id"])
        cwd = pathlib.Path(str(t["workdir"]).replace("{WORK_DIR}", work_dir_str))
        cpp_extra_raw = str(t.get("cpp_extra_args", "")).replace("{WORK_DIR}", work_dir_str).strip()
        fc_flags = [str(x).replace("{WORK_DIR}", work_dir_str) for x in t.get("fc_flags", [])]

        c_files: list[tuple[pathlib.Path, str]] = []
        extra_includes: list[str] = []
        for raw_src in t["sources_files"]:
            src_str = str(raw_src).replace("{WORK_DIR}", work_dir_str)
            p = pathlib.Path(src_str)
            if not p.is_absolute():
                p = (cwd / p).resolve()
            if p.suffix == ".h":
                extra_includes.extend(["-include", str(p)])
            else:
                c_files.append((p, str(raw_src)))

        ccomp_flags, fc_cpp_tokens = _resolve_target_cpp_flags(
            cwd=cwd,
            cpp_extra_raw=cpp_extra_raw,
            fc_flags=fc_flags,
            extra_includes=extra_includes,
        )

        target_meta[tid] = {
            "id": tid,
            "family": str(t.get("family", "")),
            "description": str(t.get("description", "")),
            "machdep": str(t.get("machdep", "")),
            "tu_count": len(c_files),
        }

        for tu_path, raw_src in c_files:
            role, uses_fc = _classify_tu_role(tu_path, realworld_work_dir)
            work_items.append(
                {
                    "target_id": tid,
                    "tu_path": tu_path,
                    "tu_rel": raw_src,
                    "tu_role": role,
                    "uses_fc_builtin": uses_fc,
                    "ccomp_flags": ccomp_flags,
                    "fc_cpp_tokens": fc_cpp_tokens,
                }
            )

    tu_results: list[dict[str, Any]] = []

    def _run_item(it: dict[str, Any]) -> dict[str, Any]:
        return _audit_single_tu(
            target_id=it["target_id"],
            tu_path=it["tu_path"],
            tu_rel=it["tu_rel"],
            tu_role=it["tu_role"],
            uses_fc_builtin=it["uses_fc_builtin"],
            ccomp_flags=it["ccomp_flags"],
            fc_cpp_tokens=it["fc_cpp_tokens"],
            ccomp_bin=ccomp_bin,
            framac_bin=framac_bin,
            exporter_cmxs=exporter_cmxs,
            validator_exe=validator_exe,
            timeout_s=timeout_s,
        )

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_item, it) for it in work_items]
        done_n = 0
        for fut in as_completed(futs):
            tu_results.append(fut.result())
            done_n += 1
            if done_n % 25 == 0 or done_n == len(work_items):
                print(f"[audit:realworld] progress: {done_n}/{len(work_items)} TUs", file=sys.stderr, flush=True)

    target_order = {str(t["id"]): idx for idx, t in enumerate(targets_raw)}
    tu_results.sort(key=lambda r: (target_order[str(r["target_id"])], str(r["tu_rel"])))

    # Aggregate defined functions per target so we distinguish intra-target vs external libc symbols
    defined_by_target: dict[str, set[str]] = defaultdict(set)
    for r in tu_results:
        tid = str(r["target_id"])
        defined_by_target[tid].update(r["defined_funcs"])
        defined_by_target[tid].update(r["cil_export_funcs"])

    # Compute summaries
    total_tus = len(tu_results)
    tu_role_counts: Counter[str] = Counter(str(r["tu_role"]) for r in tu_results)

    def _ceil(pred_rows: list[dict[str, Any]]) -> dict[str, Any]:
        tot = len(pred_rows)
        elig = sum(1 for r in pred_rows if r["ccomp_ok"])
        return {
            "eligible": elig,
            "total": tot,
            "rate_pct": round(100.0 * elig / tot, 1) if tot > 0 else 0.0,
        }

    upstream_lib_rows = [r for r in tu_results if r["tu_role"] == "upstream_library"]
    non_harness_rows = [r for r in tu_results if r["tu_role"] not in ("eva_harness_or_stub", "framac_share_libc")]
    non_fc_builtin_rows = [r for r in tu_results if not r["uses_fc_builtin"]]

    ccomp_elig = [r for r in tu_results if r["ccomp_ok"]]
    ccomp_rej = [r for r in tu_results if not r["ccomp_ok"]]

    ccomp_cats: Counter[str] = Counter(str(r["ccomp_category"]) for r in ccomp_rej)
    ccomp_err_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in ccomp_rej:
        ccomp_err_groups[str(r["ccomp_first_error_norm"])].append(r)

    ccomp_first_errors_ranked = [
        {
            "error_norm": err_norm,
            "count": len(rows),
            "category": rows[0]["ccomp_category"],
            "sample_raw": rows[0]["ccomp_first_error"],
            "sample_tus": [f"{x['target_id']}:{x['tu_rel']}" for x in rows[:8]],
        }
        for err_norm, rows in sorted(ccomp_err_groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    ]

    # Bridge pipeline stats on CompCert-eligible TUs
    export_ok_n = sum(1 for r in ccomp_elig if r["export_cil_ok"])
    export_err_n = sum(1 for r in ccomp_elig if r["export_cil_status"] == "export_cil_error")
    fc_parse_err_n = sum(1 for r in ccomp_elig if r["export_cil_status"] == "framac_parse_error")
    export_to_n = sum(1 for r in ccomp_elig if r["export_cil_status"] == "timeout")
    parse_ok_n = sum(1 for r in ccomp_elig if r["parse_clight_ok"])
    parse_err_n = sum(1 for r in ccomp_elig if not r["parse_clight_ok"])
    val_ok_n = sum(1 for r in ccomp_elig if r["validator_status"] == "ok")
    val_err_n = sum(1 for r in ccomp_elig if r["validator_status"] in ("validator_error", "validate_glue_error"))
    val_parse_err_n = sum(1 for r in ccomp_elig if r["validator_status"] == "parse_clight_error")
    val_not_run_n = sum(1 for r in ccomp_elig if r["validator_status"] == "not_run")
    upstream_bridge_ok_n = sum(1 for r in upstream_lib_rows if r["ccomp_ok"] and r["validator_status"] == "ok")
    upstream_ccomp_elig_n = sum(1 for r in upstream_lib_rows if r["ccomp_ok"])

    # Rank bridge first errors by stage and overall
    export_err_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    parse_err_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    val_err_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    combined_bridge_groups: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    bridge_cat_counts: Counter[str] = Counter()
    attr_counts: Counter[str] = Counter()

    for r in ccomp_elig:
        if not r["export_cil_ok"]:
            en = str(r["export_cil_first_error_norm"] or r["export_cil_status"])
            export_err_groups[en].append(r)
            combined_bridge_groups[("export_cil", en)].append(r)
            bridge_cat_counts[str(r["export_cil_category"])] += 1
        if not r["parse_clight_ok"]:
            pn = str(r["parse_clight_first_error_norm"] or "parse_clight_error")
            parse_err_groups[pn].append(r)
            combined_bridge_groups[("parse_clight", pn)].append(r)
            bridge_cat_counts[str(r["parse_clight_category"])] += 1
            if r["parse_clight_unsupported_attr"]:
                attr_counts[str(r["parse_clight_unsupported_attr"])] += 1
        if r["validator_status"] in ("validator_error", "validate_glue_error"):
            vn = (
                _normalize_bridge_error(str(r["validator_glue_error"]))
                if r["validator_status"] == "validate_glue_error"
                else f"validator:{r['validator_error_kind']}(code={r['validator_error_code']})"
            )
            val_err_groups[vn].append(r)
            combined_bridge_groups[("validator", vn)].append(r)
            bridge_cat_counts[str(r["validator_category"])] += 1

    def _format_groups(
        groups: dict[str, list[dict[str, Any]]],
        raw_field: str,
        cat_field: str,
    ) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for err_norm, rows in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0])):
            out.append(
                {
                    "error_norm": err_norm,
                    "count": len(rows),
                    "category": rows[0][cat_field],
                    "sample_raw": rows[0].get(raw_field) or err_norm,
                    "sample_tus": [f"{x['target_id']}:{x['tu_rel']}" for x in rows[:8]],
                }
            )
        return out

    combined_bridge_ranked = [
        {
            "stage": stage,
            "error_norm": err_norm,
            "count": len(rows),
            "category": (
                rows[0]["export_cil_category"]
                if stage == "export_cil"
                else (rows[0]["parse_clight_category"] if stage == "parse_clight" else rows[0]["validator_category"])
            ),
            "sample_tus": [f"{x['target_id']}:{x['tu_rel']}" for x in rows[:8]],
        }
        for (stage, err_norm), rows in sorted(
            combined_bridge_groups.items(), key=lambda kv: (-len(kv[1]), kv[0][0], kv[0][1])
        )
    ]

    unsupported_attrs_ranked = [
        {
            "attribute": attr,
            "tu_count": cnt,
            "classification": (
                "abi_altering"
                if attr in ABI_ALTERING_ATTRIBUTES
                else ("benign_non_abi" if attr in BENIGN_NON_ABI_ATTRIBUTES else "needs_review")
            ),
        }
        for attr, cnt in sorted(attr_counts.items(), key=lambda kv: (-kv[1], kv[0]))
    ]

    # Unlisted extern function analysis across CompCert-eligible TUs
    ext_tu_counts: Counter[str] = Counter()
    ext_targets: dict[str, set[str]] = defaultdict(set)
    ext_sig_sample: dict[str, str] = {}
    fc_builtin_ext_counts: Counter[str] = Counter()
    whitelisted_used: Counter[str] = Counter()
    intra_target_syms: set[str] = set()

    for r in ccomp_elig:
        tid = str(r["target_id"])
        t_defined = defined_by_target[tid]
        all_ext = set(r["extern_funcs"]) | set(r["cil_import_funcs"])
        unlisted_for_tu: list[str] = []
        for fn in sorted(all_ext):
            if fn in t_defined:
                intra_target_syms.add(f"{tid}:{fn}")
                continue
            if fn in CURRENT_WHITELISTED_EXTERNS:
                whitelisted_used[fn] += 1
                continue
            if fn.startswith(("Frama_C_", "__fc_", "__compcert_", "__builtin_")):
                fc_builtin_ext_counts[fn] += 1
                continue
            ext_tu_counts[fn] += 1
            ext_targets[fn].add(tid)
            if fn not in ext_sig_sample and fn in r["extern_func_sigs"]:
                ext_sig_sample[fn] = r["extern_func_sigs"][fn]
            unlisted_for_tu.append(fn)
        r["unlisted_external_funcs"] = unlisted_for_tu

    unlisted_externs_ranked = [
        {
            "name": fn,
            "tu_count": cnt,
            "target_count": len(ext_targets[fn]),
            "targets": sorted(ext_targets[fn]),
            "sample_signature": ext_sig_sample.get(fn, ""),
            "is_stage48_libc_candidate": fn in STAGE48_CANDIDATE_LIBC,
            "suggested_effect_class": STAGE48_CANDIDATE_LIBC[fn][0] if fn in STAGE48_CANDIDATE_LIBC else None,
        }
        for fn, cnt in sorted(ext_tu_counts.items(), key=lambda kv: (-kv[1], kv[0]))
    ]

    # Tier A blocker impact across CompCert-eligible TUs
    tier_a_realworld: dict[str, dict[str, Any]] = {}
    for tag in (
        "str_lit_expr",
        "global_ptr_offset_init",
        "union_init",
        "incomplete_extern_array",
        "benign_non_abi_attribute",
    ):
        hit_tus = [f"{r['target_id']}:{r['tu_rel']}" for r in ccomp_elig if tag in r["tier_a_blockers"]]
        tier_a_realworld[tag] = {
            "compcert_eligible_tus_blocked": len(hit_tus),
            "sample_tus": hit_tus[:15],
        }
    tus_needing_stage48_libc = [
        f"{r['target_id']}:{r['tu_rel']}"
        for r in ccomp_elig
        if any(fn in STAGE48_CANDIDATE_LIBC for fn in r.get("unlisted_external_funcs", []))
    ]
    tier_a_realworld["stage48_libc_externs"] = {
        "compcert_eligible_tus_referencing_candidate_libc": len(tus_needing_stage48_libc),
        "sample_tus": tus_needing_stage48_libc[:15],
    }

    # Per-target feasibility summary
    per_target: list[dict[str, Any]] = []
    rows_by_target: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in tu_results:
        rows_by_target[str(r["target_id"])].append(r)

    for t in targets_raw:
        tid = str(t["id"])
        meta = target_meta[tid]
        trows = rows_by_target[tid]
        lib_rows = [r for r in trows if r["tu_role"] == "upstream_library"]
        non_har_rows = [r for r in trows if r["tu_role"] not in ("eva_harness_or_stub", "framac_share_libc")]
        elig_all = [r for r in trows if r["ccomp_ok"]]
        elig_lib = [r for r in lib_rows if r["ccomp_ok"]]
        elig_non_har = [r for r in non_har_rows if r["ccomp_ok"]]

        lib_pct = round(100.0 * len(elig_lib) / len(lib_rows), 1) if lib_rows else 0.0
        non_har_pct = round(100.0 * len(elig_non_har) / len(non_har_rows), 1) if non_har_rows else 0.0
        all_pct = round(100.0 * len(elig_all) / len(trows), 1) if trows else 0.0

        t_ccomp_errs = Counter(r["ccomp_first_error_norm"] for r in trows if not r["ccomp_ok"])
        t_bridge_cats: Counter[str] = Counter()
        for r in elig_all:
            if not r["export_cil_ok"]:
                t_bridge_cats[f"export:{r['export_cil_category']}"] += 1
            if not r["parse_clight_ok"]:
                t_bridge_cats[f"parse:{r['parse_clight_category']}"] += 1
            if r["validator_status"] in ("validator_error", "validate_glue_error"):
                t_bridge_cats[f"val:{r['validator_category']}"] += 1

        t_unlisted_ext = sorted({fn for r in elig_all for fn in r.get("unlisted_external_funcs", [])})
        t_val_ok = sum(1 for r in elig_all if r["validator_status"] == "ok")
        t_export_ok = sum(1 for r in elig_all if r["export_cil_ok"])
        t_parse_ok = sum(1 for r in elig_all if r["parse_clight_ok"])
        has_indirect_any = any(r["has_indirect_call_hint"] for r in elig_lib or elig_all)

        # Feasibility classification for Wave 1 deterministic C99 entry harness
        effective_elig_pct = lib_pct if lib_rows else (non_har_pct if non_har_rows else all_pct)
        hard_ccomp_blockers = {
            r["ccomp_category"]
            for r in (lib_rows or non_har_rows or trows)
            if not r["ccomp_ok"] and r["ccomp_category"] != "ccomp_fc_builtin"
        }
        hard_bridge_blockers = {
            cat
            for r in (elig_lib or elig_all)
            for cat in (r["export_cil_category"], r["parse_clight_category"], r["validator_category"])
            if cat
            in ("variadic_or_va_list", "inline_asm", "int128_or_long_double", "bitfield", "abi_altering_attribute")
        }

        if len(elig_lib) > 0 and lib_pct >= 80.0 and not hard_bridge_blockers:
            feas = "high"
        elif (len(elig_lib) > 0 and lib_pct >= 50.0) or (
            not lib_rows and len(elig_all) > 0 and not hard_ccomp_blockers and not hard_bridge_blockers
        ):
            feas = "medium"
        elif (
            tid in ("musl_string", "oscs_2048", "oscs_khash", "oscs_jsmn", "oscs_x509_parser")
            and not hard_ccomp_blockers
        ):
            # Single-file or include-driven targets whose only blocker may be Frama_C_* calls in harness/main
            feas = "medium"
        else:
            feas = "low"

        per_target.append(
            {
                "id": tid,
                "family": meta["family"],
                "description": meta["description"],
                "manifest_machdep": meta["machdep"],
                "total_tus": len(trows),
                "upstream_library_tus": len(lib_rows),
                "eva_harness_or_stub_tus": sum(1 for r in trows if r["tu_role"] == "eva_harness_or_stub"),
                "framac_share_libc_tus": sum(1 for r in trows if r["tu_role"] == "framac_share_libc"),
                "fc_builtin_tus": sum(1 for r in trows if r["uses_fc_builtin"]),
                "ccomp_eligible_tus": len(elig_all),
                "ccomp_eligible_all_pct": all_pct,
                "ccomp_eligible_upstream_library_tus": len(elig_lib),
                "ccomp_eligible_upstream_library_pct": lib_pct,
                "ccomp_eligible_non_harness_tus": len(elig_non_har),
                "ccomp_eligible_non_harness_pct": non_har_pct,
                "export_cil_ok_tus": t_export_ok,
                "parse_clight_ok_tus": t_parse_ok,
                "validator_ok_tus": t_val_ok,
                "has_indirect_call_hint": has_indirect_any,
                "hard_ccomp_blockers": sorted(hard_ccomp_blockers),
                "hard_bridge_blockers": sorted(hard_bridge_blockers),
                "top_ccomp_errors": dict(t_ccomp_errs.most_common(5)),
                "top_bridge_blocker_categories": dict(t_bridge_cats.most_common(8)),
                "unlisted_external_funcs": t_unlisted_ext,
                "wave1_harness_feasibility": feas,
                "effective_ccomp_eligibility_pct": effective_elig_pct,
            }
        )

    feas_rank = {"high": 0, "medium": 1, "low": 2}
    wave1_candidates = sorted(
        per_target,
        key=lambda x: (
            feas_rank[str(x["wave1_harness_feasibility"])],
            -int(x["validator_ok_tus"]),
            -float(x["effective_ccomp_eligibility_pct"]),
            -int(x["ccomp_eligible_upstream_library_tus"]),
            str(x["id"]),
        ),
    )

    return {
        "source_manifest": "realworld-benchmark/corpus_manifest.json",
        "total_targets": len(targets_raw),
        "total_tus": total_tus,
        "tu_role_counts": dict(sorted(tu_role_counts.items())),
        "compcert_eligible_ceiling": {
            "all_tus": _ceil(tu_results),
            "upstream_library_tus": _ceil(upstream_lib_rows),
            "non_harness_tus": _ceil(non_harness_rows),
            "non_fc_builtin_tus": _ceil(non_fc_builtin_rows),
        },
        "bridge_pipeline_on_compcert_eligible": {
            "compcert_eligible_total": len(ccomp_elig),
            "export_cil_ok": export_ok_n,
            "export_cil_error": export_err_n,
            "framac_parse_error": fc_parse_err_n,
            "export_cil_timeout": export_to_n,
            "parse_clight_ok": parse_ok_n,
            "parse_clight_error": parse_err_n,
            "single_tu_validator_ok": val_ok_n,
            "single_tu_validator_error": val_err_n,
            "single_tu_validator_parse_clight_error": val_parse_err_n,
            "single_tu_validator_not_run": val_not_run_n,
            "upstream_library_validator_ok": upstream_bridge_ok_n,
            "upstream_library_validator_ok_pct_of_eligible": (
                round(100.0 * upstream_bridge_ok_n / upstream_ccomp_elig_n, 1) if upstream_ccomp_elig_n > 0 else 0.0
            ),
        },
        "ccomp_rejection_categories": dict(sorted(ccomp_cats.items(), key=lambda kv: (-kv[1], kv[0]))),
        "ccomp_first_errors_ranked": ccomp_first_errors_ranked,
        "bridge_blocker_categories": dict(sorted(bridge_cat_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "bridge_first_errors_ranked": {
            "combined": combined_bridge_ranked,
            "export_cil": _format_groups(export_err_groups, "export_cil_first_error", "export_cil_category"),
            "parse_clight": _format_groups(parse_err_groups, "parse_clight_first_error", "parse_clight_category"),
            "validator": _format_groups(val_err_groups, "validator_glue_error", "validator_category"),
        },
        "unsupported_attributes_ranked": unsupported_attrs_ranked,
        "unlisted_extern_functions": {
            "external_libc_or_os_ranked": unlisted_externs_ranked,
            "framac_builtin_externs_ranked": dict(
                sorted(fc_builtin_ext_counts.items(), key=lambda kv: (-kv[1], kv[0]))
            ),
            "already_whitelisted_used": dict(sorted(whitelisted_used.items(), key=lambda kv: (-kv[1], kv[0]))),
            "intra_target_cross_tu_distinct_count": len(intra_target_syms),
        },
        "tier_a_unlock_estimates": tier_a_realworld,
        "per_target_feasibility": per_target,
        "wave1_recommended_targets": [
            {
                "id": c["id"],
                "feasibility": c["wave1_harness_feasibility"],
                "upstream_library_ccomp_eligible": f"{c['ccomp_eligible_upstream_library_tus']}/{c['upstream_library_tus']}",
                "all_tus_ccomp_eligible": f"{c['ccomp_eligible_tus']}/{c['total_tus']}",
                "validator_ok_tus": c["validator_ok_tus"],
                "top_bridge_blockers": c["top_bridge_blocker_categories"],
                "unlisted_external_funcs": c["unlisted_external_funcs"][:12],
            }
            for c in wave1_candidates[:12]
        ],
        "tus": tu_results,
    }


def _classify_cert(cert: dict[str, Any] | None, *, timed_out: bool) -> tuple[str, str, str | None]:
    if timed_out:
        return "timeout", "timeout", None
    if cert is None:
        return "error", "driver_error", None
    if cert.get("status") == "certified":
        return "certified", "certified", None

    failed_gate = str(cert.get("failed_gate") or "")
    fc_ver = cert.get("framac_verification") or {}
    bridge = cert.get("bridge_validation") or {}
    error_kind = bridge.get("error_kind")
    error_kind_str = str(error_kind) if isinstance(error_kind, str) and error_kind else None

    if failed_gate == "ub_and_spec_gate":
        if fc_ver.get("error"):
            err_txt = str(fc_ver["error"])
            if "cannot find" in err_txt.lower() or "no such file" in err_txt.lower() or "cpp" in err_txt.lower():
                return "rejected", "framac_preprocess_or_include_error", None
            return "rejected", "framac_parse_or_analysis_error", None
        ub_gate = fc_ver.get("ub_and_spec_gate") or {}
        if int(ub_gate.get("alarms_unproved", 0)) > 0 or int(ub_gate.get("acsl_unproved", 0)) > 0:
            return "rejected", "ub_or_acsl_unproved", None
        return "rejected", "ub_and_spec_gate_other", None

    if failed_gate == "bridge_gate":
        if bridge.get("compcert_dclight_stderr"):
            return "rejected", "compcert_ccomp_unsupported", error_kind_str
        if error_kind_str == "ExportCilError":
            return "rejected", "export_cil_error", error_kind_str
        if error_kind_str == "ParseClightError":
            return "rejected", "parse_clight_error", error_kind_str
        if error_kind_str == "ValidateGlueError":
            return "rejected", "validate_glue_error", error_kind_str
        if error_kind_str:
            return "rejected", f"bridge_validator_{error_kind_str}", error_kind_str
        return "rejected", "bridge_gate_other", None

    if failed_gate in ("compile_gate", "elf_gate", "compcert_compilation"):
        return "rejected", "compile_or_link_error", error_kind_str

    return "rejected", f"other_{failed_gate or 'unknown'}", error_kind_str


def _audit_single_ptest(
    *,
    rel: str,
    fpath: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    ccomp_bin: str,
    validator_exe: pathlib.Path,
    timeout_s: int,
    slevel: int,
) -> dict[str, Any]:
    parent_inc = f"-I{fpath.parent}"
    with tempfile.TemporaryDirectory(prefix="certc_pt_audit_") as tmp_s:
        tmp = pathlib.Path(tmp_s)
        out_bin = tmp / "out.bin"
        cert_json = tmp / "out.cert.json"
        cmd = [
            sys.executable,
            str(fc_certc_py),
            "--target",
            "x86_64-linux",
            "--cert-eva",
            "--slevel",
            str(slevel),
            "--timeout",
            str(timeout_s),
            "--tools-dir",
            str(tools_dir),
            "--rocq-report",
            str(rocq_report),
            "--cert",
            str(cert_json),
            "-o",
            str(out_bin),
            f"--framac-extra=-cpp-extra-args={parent_inc}",
            f"--ccomp-extra={parent_inc}",
            str(fpath),
        ]
        _, _, stderr_txt, timed_out = _run_cmd(cmd, cwd=tmp, timeout=timeout_s + 5)

        cert: dict[str, Any] | None = None
        if cert_json.is_file():
            try:
                loaded = json.loads(cert_json.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    cert = loaded
            except Exception:
                cert = None
        if cert is None and not timed_out and "TimeoutExpired" in stderr_txt:
            timed_out = True

        outcome, reason, error_kind = _classify_cert(cert, timed_out=timed_out)
        rec: dict[str, Any] = {
            "file": rel,
            "outcome": outcome,
            "reason": reason,
            "error_kind": error_kind,
            "first_error": "",
            "first_error_norm": "",
            "category": "",
            "unsupported_attr": None,
            "ccomp_ok": None,
            "ccomp_first_error": "",
            "ccomp_first_error_norm": "",
            "ccomp_category": "",
            "independent_parse_clight_ok": None,
            "independent_parse_clight_error": "",
            "independent_parse_clight_category": "",
            "unlisted_externs": [],
            "extern_func_sigs": {},
            "ub_summary": None,
            "validator_error_code": None,
            "validator_error_detail": None,
            "tier_a_tags": [],
        }

        if outcome == "certified" or reason == "framac_preprocess_or_include_error":
            return rec

        fc_ver = (cert or {}).get("framac_verification") or {}
        bridge = (cert or {}).get("bridge_validation") or {}

        if reason == "parse_clight_error":
            raw = str(bridge.get("parser_error") or bridge.get("stderr") or "")
            first = _first_meaningful_error_line(raw, "")
            rec["first_error"] = first
            rec["first_error_norm"] = _normalize_bridge_error(first)
            rec["category"] = _categorize_bridge_error("parse_clight", first)
            rec["unsupported_attr"] = _extract_unsupported_attribute(first)
            rec["ccomp_ok"] = True
            rec["ccomp_category"] = "ok"
            rec["independent_parse_clight_ok"] = False
            rec["independent_parse_clight_error"] = first
            rec["independent_parse_clight_category"] = rec["category"]
        elif reason == "export_cil_error":
            raw = str(bridge.get("export_error") or fc_ver.get("export_error") or "")
            first = _first_meaningful_error_line(raw, "")
            rec["first_error"] = first
            rec["first_error_norm"] = _normalize_bridge_error(first)
            rec["category"] = _categorize_bridge_error("export_cil", first)
        elif reason == "validate_glue_error":
            raw = str(bridge.get("glue_error") or bridge.get("stderr") or "")
            first = _first_meaningful_error_line(raw, "")
            rec["first_error"] = first
            rec["first_error_norm"] = _normalize_bridge_error(first)
            rec["category"] = _categorize_bridge_error("validate_glue", first)
            rec["ccomp_ok"] = True
            rec["ccomp_category"] = "ok"
            rec["independent_parse_clight_ok"] = True
        elif reason == "compcert_ccomp_unsupported":
            raw = str(bridge.get("compcert_dclight_stderr") or "")
            first = _first_meaningful_error_line(raw, "")
            rec["first_error"] = first
            rec["first_error_norm"] = _normalize_ccomp_error(first)
            rec["category"] = _categorize_ccomp_error(first, uses_fc_builtin=False)
            rec["ccomp_ok"] = False
            rec["ccomp_first_error"] = first
            rec["ccomp_first_error_norm"] = rec["first_error_norm"]
            rec["ccomp_category"] = rec["category"]
        elif reason.startswith("bridge_validator_"):
            ek = str(error_kind or "")
            ec = bridge.get("error_code")
            ed = bridge.get("error_detail")
            rec["validator_error_code"] = ec
            rec["validator_error_detail"] = ed
            rec["first_error"] = f"{ek}(code={ec}, detail={ed})"
            rec["first_error_norm"] = f"{ek}(code={ec})"
            rec["category"] = _categorize_bridge_error("validator", "", validator_error_kind=ek)
            rec["ccomp_ok"] = True
            rec["ccomp_category"] = "ok"
            rec["independent_parse_clight_ok"] = True
        elif reason == "framac_parse_or_analysis_error":
            raw = str(fc_ver.get("error") or "")
            first = _first_meaningful_error_line(raw, "")
            rec["first_error"] = first
            rec["first_error_norm"] = _normalize_ccomp_error(first)
            rec["category"] = "framac_parse_or_type_error"
        elif reason == "ub_or_acsl_unproved":
            ub = fc_ver.get("ub_and_spec_gate") or {}
            failing = ub.get("failing_properties") or []
            statuses = Counter(str(p.get("status", "unknown")) for p in failing if isinstance(p, dict))
            kinds = Counter(str(p.get("kind", "other")) for p in failing if isinstance(p, dict))
            alarm_descs: Counter[str] = Counter()
            for p in failing:
                if isinstance(p, dict) and p.get("kind") == "alarm":
                    desc = " ".join(str(p.get("description") or "").split())
                    parts = [seg.strip() for seg in desc.split(":")]
                    head = ": ".join(parts[:2]) if len(parts) >= 2 else desc[:60]
                    alarm_descs[head or "alarm"] += 1
            rec["ub_summary"] = {
                "alarms_unproved": int(ub.get("alarms_unproved", 0)),
                "acsl_unproved": int(ub.get("acsl_unproved", 0)),
                "statuses": dict(statuses),
                "kinds": dict(kinds),
                "alarm_heads": dict(alarm_descs),
                "has_invalid": any(s in statuses for s in ("invalid", "invalid_under_hyp", "inconsistent")),
            }

        # For non-preprocess files that did not already fail ccomp, run ccomp -dclight -c
        # to extract extern symbols and (for export_cil_error / ub_or_acsl_unproved) check
        # CompCert eligibility + independent parse_clight readiness.
        if reason != "compcert_ccomp_unsupported" and reason != "framac_parse_or_analysis_error":
            cc_dir = tmp / "ccomp_probe"
            cc_dir.mkdir(parents=True, exist_ok=True)
            out_o = cc_dir / f"{fpath.stem}.o"
            light_c = cc_dir / f"{fpath.stem}.light.c"
            cc_rc, cc_out, cc_err, cc_to = _run_cmd(
                [ccomp_bin, "-dclight", "-c", parent_inc, str(fpath), "-o", str(out_o)],
                cwd=cc_dir,
                timeout=timeout_s,
            )
            if not cc_to and cc_rc == 0 and light_c.is_file():
                rec["ccomp_ok"] = True
                rec["ccomp_category"] = "ok"
                ltxt = light_c.read_text(encoding="utf-8", errors="ignore")
                ext_pairs, def_funcs, _ = _extract_clight_symbols(ltxt)
                unlisted: list[str] = []
                sigs: dict[str, str] = {}
                for fn, sig in ext_pairs:
                    if fn in def_funcs or fn in CURRENT_WHITELISTED_EXTERNS:
                        continue
                    if fn.startswith(("Frama_C_", "__fc_", "__compcert_", "__builtin_")):
                        continue
                    unlisted.append(fn)
                    sigs[fn] = sig
                rec["unlisted_externs"] = sorted(unlisted)
                rec["extern_func_sigs"] = sigs

                if rec["independent_parse_clight_ok"] is None:
                    dummy_cil = cc_dir / "dummy_cil.json"
                    dummy_cil.write_text(json.dumps(DUMMY_X86_64_CIL_JSON), encoding="utf-8")
                    v_out = cc_dir / "v.json"
                    _, vo, ve, vto = _run_cmd(
                        [
                            str(validator_exe),
                            "--cil",
                            str(dummy_cil),
                            "--clight",
                            str(light_c),
                            "--target",
                            "x86_64-linux",
                            "--out",
                            str(v_out),
                        ],
                        cwd=cc_dir,
                        timeout=timeout_s,
                    )
                    if not vto:
                        vdata: dict[str, Any] = {}
                        if v_out.is_file():
                            try:
                                vdata = json.loads(v_out.read_text(encoding="utf-8"))
                            except Exception:
                                vdata = {}
                        perr = str(vdata.get("parser_error") or "")
                        if vdata.get("error_kind") == "ParseClightError" or perr:
                            rec["independent_parse_clight_ok"] = False
                            rec["independent_parse_clight_error"] = perr or _first_meaningful_error_line(ve, vo)
                            rec["independent_parse_clight_category"] = _categorize_bridge_error(
                                "parse_clight", rec["independent_parse_clight_error"]
                            )
                            if rec["unsupported_attr"] is None:
                                rec["unsupported_attr"] = _extract_unsupported_attribute(
                                    rec["independent_parse_clight_error"]
                                )
                        else:
                            rec["independent_parse_clight_ok"] = True
                            rec["independent_parse_clight_category"] = "ok"
            else:
                rec["ccomp_ok"] = False
                c_first = "TIMEOUT" if cc_to else _first_meaningful_error_line(cc_err, cc_out)
                rec["ccomp_first_error"] = c_first
                rec["ccomp_first_error_norm"] = _normalize_ccomp_error(c_first)
                rec["ccomp_category"] = _categorize_ccomp_error(c_first, uses_fc_builtin=False)

        tags: set[str] = set()
        for cat in (rec["category"], rec["independent_parse_clight_category"]):
            t = _tier_a_tag_of_category(str(cat))
            if t:
                tags.add(t)
        if any(fn in STAGE48_CANDIDATE_LIBC for fn in rec["unlisted_externs"]):
            tags.add("stage48_libc_externs")
        rec["tier_a_tags"] = sorted(tags)
        return rec


def audit_ptests(
    *,
    ptests_root: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    ccomp_bin: str,
    validator_exe: pathlib.Path,
    timeout_s: int,
    jobs: int,
    slevel: int,
) -> dict[str, Any]:
    all_c = sorted(ptests_root.rglob("*.c"))
    items = [(p.relative_to(ptests_root).as_posix(), p) for p in all_c]

    results: list[dict[str, Any]] = []

    def _run_one(pair: tuple[str, pathlib.Path]) -> dict[str, Any]:
        rel, fpath = pair
        return _audit_single_ptest(
            rel=rel,
            fpath=fpath,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            ccomp_bin=ccomp_bin,
            validator_exe=validator_exe,
            timeout_s=timeout_s,
            slevel=slevel,
        )

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_one, it) for it in items]
        done_n = 0
        for fut in as_completed(futs):
            results.append(fut.result())
            done_n += 1
            if done_n % 100 == 0 or done_n == len(items):
                print(f"[audit:ptests] progress: {done_n}/{len(items)}", file=sys.stderr, flush=True)

    results.sort(key=lambda r: str(r["file"]))

    outcomes = Counter(str(r["outcome"]) for r in results)
    reasons = Counter(str(r["reason"]) for r in results if r["outcome"] != "certified")
    preprocess_err_n = reasons.get("framac_preprocess_or_include_error", 0)
    preprocess_clean = len(results) - preprocess_err_n
    non_preproc = [
        r for r in results if r["outcome"] != "certified" and r["reason"] != "framac_preprocess_or_include_error"
    ]

    def _rank_reason(filter_fn: Any) -> list[dict[str, Any]]:
        groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for r in non_preproc:
            if filter_fn(r):
                key = str(r["first_error_norm"] or r["first_error"] or r["reason"])
                groups[key].append(r)
        return [
            {
                "error_norm": err_norm,
                "count": len(rows),
                "category": rows[0]["category"],
                "sample_raw": rows[0]["first_error"] or err_norm,
                "files": [x["file"] for x in rows[:10]],
            }
            for err_norm, rows in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
        ]

    parse_ranked = _rank_reason(lambda r: r["reason"] == "parse_clight_error")
    export_ranked = _rank_reason(lambda r: r["reason"] == "export_cil_error")
    val_ranked = _rank_reason(
        lambda r: r["reason"].startswith("bridge_validator_") or r["reason"] == "validate_glue_error"
    )
    ccomp_ranked = _rank_reason(lambda r: r["reason"] == "compcert_ccomp_unsupported")
    fc_parse_ranked = _rank_reason(lambda r: r["reason"] == "framac_parse_or_analysis_error")[:30]

    # Unsupported attributes in ptests
    pt_attrs: Counter[str] = Counter()
    for r in non_preproc:
        if r["unsupported_attr"]:
            pt_attrs[str(r["unsupported_attr"])] += 1
    pt_attrs_ranked = [
        {
            "attribute": attr,
            "file_count": cnt,
            "classification": (
                "abi_altering"
                if attr in ABI_ALTERING_ATTRIBUTES
                else ("benign_non_abi" if attr in BENIGN_NON_ABI_ATTRIBUTES else "needs_review")
            ),
        }
        for attr, cnt in sorted(pt_attrs.items(), key=lambda kv: (-kv[1], kv[0]))
    ]

    # Unlisted externs in ptests
    pt_ext_counts: Counter[str] = Counter()
    pt_ext_sigs: dict[str, str] = {}
    pt_ext_files: dict[str, list[str]] = defaultdict(list)
    for r in non_preproc:
        for fn in r["unlisted_externs"]:
            pt_ext_counts[fn] += 1
            if fn not in pt_ext_sigs and fn in r["extern_func_sigs"]:
                pt_ext_sigs[fn] = r["extern_func_sigs"][fn]
            if len(pt_ext_files[fn]) < 6:
                pt_ext_files[fn].append(r["file"])
    pt_externs_ranked = [
        {
            "name": fn,
            "file_count": cnt,
            "sample_signature": pt_ext_sigs.get(fn, ""),
            "is_stage48_libc_candidate": fn in STAGE48_CANDIDATE_LIBC,
            "sample_files": pt_ext_files[fn],
        }
        for fn, cnt in sorted(pt_ext_counts.items(), key=lambda kv: (-kv[1], kv[0]))
    ]

    # UB / ACSL unproved deep analysis (all files)
    ub_rows = [r for r in non_preproc if r["reason"] == "ub_or_acsl_unproved"]
    ub_invalid_n = 0
    ub_unk_alarms_only: list[str] = []
    ub_unk_acsl_only: list[str] = []
    ub_unk_both: list[str] = []
    ub_alarm_heads: Counter[str] = Counter()
    ub_acsl_kinds: Counter[str] = Counter()
    ub_ccomp_ok_n = 0

    for r in ub_rows:
        if r["ccomp_ok"]:
            ub_ccomp_ok_n += 1
        u = r.get("ub_summary") or {}
        for k, v in (u.get("alarm_heads") or {}).items():
            ub_alarm_heads[str(k)] += int(v)
        for k, v in (u.get("kinds") or {}).items():
            if str(k).startswith("acsl_"):
                ub_acsl_kinds[str(k)] += int(v)
        if u.get("has_invalid"):
            ub_invalid_n += 1
        else:
            a_unp = int(u.get("alarms_unproved", 0))
            c_unp = int(u.get("acsl_unproved", 0))
            if a_unp > 0 and c_unp == 0:
                ub_unk_alarms_only.append(r["file"])
            elif c_unp > 0 and a_unp == 0:
                ub_unk_acsl_only.append(r["file"])
            elif a_unp > 0 and c_unp > 0:
                ub_unk_both.append(r["file"])

    # CompCert eligibility among checked non-preprocess ptests
    ccomp_checked = [r for r in non_preproc if r["ccomp_ok"] is not None]
    ccomp_ok_pt = sum(1 for r in ccomp_checked if r["ccomp_ok"])

    # Tier A unlock estimates on ptests
    bridge_fail_reasons = {
        "parse_clight_error",
        "export_cil_error",
        "validate_glue_error",
    }
    tier_a_ptests: dict[str, dict[str, Any]] = {}
    direct_unlock_union: set[str] = set()
    hard_cats = {"variadic_or_va_list", "inline_asm", "int128_or_long_double", "bitfield", "abi_altering_attribute"}

    for tag in (
        "str_lit_expr",
        "global_ptr_offset_init",
        "union_init",
        "incomplete_extern_array",
        "benign_non_abi_attribute",
    ):
        first_err_hits = [
            r
            for r in non_preproc
            if (r["reason"] in bridge_fail_reasons or r["reason"].startswith("bridge_validator_"))
            and _tier_a_tag_of_category(str(r["category"])) == tag
        ]
        ccomp_elig_hits = [r for r in first_err_hits if r["ccomp_ok"] is True]
        direct_hits = [r for r in ccomp_elig_hits if str(r["independent_parse_clight_category"]) not in hard_cats]
        indep_parse_hits = [
            r for r in non_preproc if _tier_a_tag_of_category(str(r["independent_parse_clight_category"])) == tag
        ]
        for r in direct_hits:
            direct_unlock_union.add(r["file"])
        tier_a_ptests[tag] = {
            "first_error_match_count": len(first_err_hits),
            "ccomp_eligible_match_count": len(ccomp_elig_hits),
            "estimated_direct_unlock_count": len(direct_hits),
            "independent_parse_clight_match_count": len(indep_parse_hits),
            "direct_unlock_files": [r["file"] for r in direct_hits],
        }

    # Stage 48 libc externs in ptests
    stage48_hits = [
        r
        for r in non_preproc
        if r["ccomp_ok"] is True and any(fn in STAGE48_CANDIDATE_LIBC for fn in r["unlisted_externs"])
    ]
    tier_a_ptests["stage48_libc_externs"] = {
        "ccomp_eligible_files_referencing_candidate_libc": len(stage48_hits),
        "sample_files": [r["file"] for r in stage48_hits[:15]],
    }

    baseline_cert = outcomes.get("certified", 0)
    compact_non_preproc = [
        {
            "file": r["file"],
            "reason": r["reason"],
            "category": r["category"],
            "first_error_norm": r["first_error_norm"],
            "ccomp_ok": r["ccomp_ok"],
            "independent_parse_clight_ok": r["independent_parse_clight_ok"],
            "independent_parse_clight_category": r["independent_parse_clight_category"],
            "unlisted_externs": r["unlisted_externs"],
            "tier_a_tags": r["tier_a_tags"],
            "ub_summary": r["ub_summary"],
        }
        for r in non_preproc
    ]

    return {
        "source_root": str(ptests_root),
        "total_files": len(results),
        "baseline_outcome_counts": dict(sorted(outcomes.items())),
        "baseline_rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "preprocess_clean_total": preprocess_clean,
        "preprocess_clean_certified_rate_pct": (
            round(100.0 * baseline_cert / preprocess_clean, 1) if preprocess_clean > 0 else 0.0
        ),
        "non_preprocess_failures_audited": len(non_preproc),
        "compcert_eligible_among_checked_non_preprocess": {
            "eligible": ccomp_ok_pt,
            "checked": len(ccomp_checked),
            "rate_pct": round(100.0 * ccomp_ok_pt / len(ccomp_checked), 1) if ccomp_checked else 0.0,
        },
        "first_errors_ranked_by_reason": {
            "parse_clight_error": parse_ranked,
            "export_cil_error": export_ranked,
            "bridge_validator": val_ranked,
            "compcert_ccomp_unsupported": ccomp_ranked,
            "framac_parse_or_analysis_error": fc_parse_ranked,
        },
        "ub_or_acsl_unproved_analysis": {
            "total_files": len(ub_rows),
            "ccomp_eligible_files": ub_ccomp_ok_n,
            "has_invalid_alarm_or_acsl_files": ub_invalid_n,
            "unknown_alarms_only_files": len(ub_unk_alarms_only),
            "unknown_acsl_only_files": len(ub_unk_acsl_only),
            "unknown_alarms_and_acsl_files": len(ub_unk_both),
            "top_alarm_heads": dict(ub_alarm_heads.most_common(15)),
            "acsl_kind_counts": dict(sorted(ub_acsl_kinds.items(), key=lambda kv: (-kv[1], kv[0]))),
            "sample_unknown_alarms_only_files": ub_unk_alarms_only[:20],
            "sample_unknown_acsl_only_files": ub_unk_acsl_only[:20],
        },
        "unsupported_attributes_ranked": pt_attrs_ranked,
        "unlisted_extern_functions_ranked": pt_externs_ranked,
        "tier_a_unlock_estimates": {
            "by_item": tier_a_ptests,
            "combined_tier_a_direct_unlock_count": len(direct_unlock_union),
            "combined_tier_a_direct_unlock_files": sorted(direct_unlock_union),
            "projected_ptests_certified_after_tier_a_only": baseline_cert + len(direct_unlock_union),
        },
        "non_preprocess_files": compact_non_preproc,
    }


def _build_recommendations(rw: dict[str, Any], pt: dict[str, Any]) -> dict[str, Any]:
    # Rank Tier A priorities by combined real-world + ptests impact
    rw_ta = rw["tier_a_unlock_estimates"]
    pt_ta = pt["tier_a_unlock_estimates"]["by_item"]

    priorities: list[dict[str, Any]] = []
    for tag, desc in (
        (
            "str_lit_expr",
            "Read-only string literal expressions (TStrLit / StrInit) in parse_clight, export_cil, and Rocq",
        ),
        ("benign_non_abi_attribute", "Benign non-ABI GNU attributes whitelist expansion in parse_clight"),
        (
            "incomplete_extern_array",
            "Incomplete extern array declarations (TArray without constant length) in export_cil/parse_clight",
        ),
        ("global_ptr_offset_init", "Non-zero-offset global pointer initializers in export_cil and Rocq"),
        ("union_init", "Union global initializers (CompoundInit / Clight union init) in export_cil and parse_clight"),
    ):
        rw_n = int(rw_ta.get(tag, {}).get("compcert_eligible_tus_blocked", 0))
        pt_n = int(pt_ta.get(tag, {}).get("estimated_direct_unlock_count", 0))
        pt_first = int(pt_ta.get(tag, {}).get("first_error_match_count", 0))
        priorities.append(
            {
                "item": tag,
                "description": desc,
                "realworld_compcert_eligible_tus_blocked": rw_n,
                "ptests_first_error_matches": pt_first,
                "ptests_estimated_direct_unlocks": pt_n,
                "combined_score": rw_n + pt_n,
            }
        )
    priorities.sort(key=lambda x: (-int(x["combined_score"]), -int(x["ptests_first_error_matches"]), str(x["item"])))

    # Combine observed candidate Stage 48 libc externs from realworld + ptests
    combined_libc: dict[str, dict[str, Any]] = {}
    for entry in rw["unlisted_extern_functions"]["external_libc_or_os_ranked"]:
        nm = str(entry["name"])
        if nm in STAGE48_CANDIDATE_LIBC:
            eff, sig = STAGE48_CANDIDATE_LIBC[nm]
            combined_libc[nm] = {
                "name": nm,
                "effect_class": eff,
                "signature": sig,
                "realworld_tu_count": int(entry["tu_count"]),
                "realworld_targets": list(entry["targets"]),
                "ptests_file_count": 0,
            }
    for entry in pt["unlisted_extern_functions_ranked"]:
        nm = str(entry["name"])
        if nm in STAGE48_CANDIDATE_LIBC:
            if nm not in combined_libc:
                eff, sig = STAGE48_CANDIDATE_LIBC[nm]
                combined_libc[nm] = {
                    "name": nm,
                    "effect_class": eff,
                    "signature": sig,
                    "realworld_tu_count": 0,
                    "realworld_targets": [],
                    "ptests_file_count": 0,
                }
            combined_libc[nm]["ptests_file_count"] = int(entry["file_count"])

    stage48_list = sorted(
        combined_libc.values(),
        key=lambda x: (-(int(x["realworld_tu_count"]) + int(x["ptests_file_count"])), str(x["name"])),
    )

    # Combine benign non-ABI attributes observed across realworld + ptests
    benign_attrs: Counter[str] = Counter()
    for a in rw["unsupported_attributes_ranked"]:
        if a["classification"] == "benign_non_abi":
            benign_attrs[str(a["attribute"])] += int(a["tu_count"])
    for a in pt["unsupported_attributes_ranked"]:
        if a["classification"] == "benign_non_abi":
            benign_attrs[str(a["attribute"])] += int(a["file_count"])

    return {
        "tier_a_priorities": priorities,
        "recommended_benign_attributes_to_add": [
            {"attribute": k, "total_occurrences": v}
            for k, v in sorted(benign_attrs.items(), key=lambda kv: (-kv[1], kv[0]))
        ],
        "recommended_stage48_libc_externs": stage48_list,
        "recommended_wave1_targets": rw["wave1_recommended_targets"][:10],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read-only per-TU and ptests blocker audit for fc-certc real-world C99 coverage"
    )
    parser.add_argument("--ptests-root", type=pathlib.Path, required=True)
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--realworld-work-dir", type=pathlib.Path, required=True)
    parser.add_argument("--fc-certc-py", type=pathlib.Path, required=True)
    parser.add_argument("--tools-dir", type=pathlib.Path, required=True)
    parser.add_argument("--rocq-report", type=pathlib.Path, required=True)
    parser.add_argument("--image", default="framac-certc:local")
    parser.add_argument("--image-digest", required=True)
    parser.add_argument("--realworld-image", default="framac-realworld-corpus:local")
    parser.add_argument("--realworld-image-digest", required=True)
    parser.add_argument("--tu-timeout", type=int, default=30)
    parser.add_argument("--ptests-timeout", type=int, default=15)
    parser.add_argument("--slevel", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args(argv)

    ccomp_bin = shutil.which("ccomp") or "ccomp"
    framac_bin = shutil.which("frama-c-verified") or "frama-c-verified"
    exporter_cmxs = args.tools_dir / "export_cil_sexp.cmxs"
    validator_exe = args.tools_dir / "cil_clight_validator.exe"
    if not exporter_cmxs.is_file() or not validator_exe.is_file():
        print(f"[audit] missing compiled tools in {args.tools_dir}", file=sys.stderr)
        return 2

    t_start = time.monotonic()
    rw = audit_realworld_benchmark(
        manifest_path=args.manifest,
        realworld_work_dir=args.realworld_work_dir,
        ccomp_bin=ccomp_bin,
        framac_bin=framac_bin,
        exporter_cmxs=exporter_cmxs,
        validator_exe=validator_exe,
        timeout_s=args.tu_timeout,
        jobs=args.jobs,
    )
    pt = audit_ptests(
        ptests_root=args.ptests_root,
        fc_certc_py=args.fc_certc_py,
        tools_dir=args.tools_dir,
        rocq_report=args.rocq_report,
        ccomp_bin=ccomp_bin,
        validator_exe=validator_exe,
        timeout_s=args.ptests_timeout,
        jobs=args.jobs,
        slevel=args.slevel,
    )
    recs = _build_recommendations(rw, pt)

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "date": dt.datetime.now(dt.UTC).strftime("%Y-%m-%d"),
        "image": args.image,
        "image_digest": args.image_digest,
        "realworld_corpus_image": args.realworld_image,
        "realworld_corpus_image_digest": args.realworld_image_digest,
        "arch": "x86_64",
        "target": "x86_64-linux",
        "current_whitelisted_externs": sorted(CURRENT_WHITELISTED_EXTERNS),
        "elapsed_seconds": round(time.monotonic() - t_start, 2),
        "realworld_benchmark": rw,
        "ptests": pt,
        "recommendations": recs,
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    all_ceil = rw["compcert_eligible_ceiling"]["all_tus"]
    lib_ceil = rw["compcert_eligible_ceiling"]["upstream_library_tus"]
    print(
        f"[audit_corpus_blockers] wrote {args.out} in {report['elapsed_seconds']}s: "
        f"realworld ccomp_eligible={all_ceil['eligible']}/{all_ceil['total']} "
        f"(upstream_lib={lib_ceil['eligible']}/{lib_ceil['total']}), "
        f"ptests non_preprocess_audited={pt['non_preprocess_failures_audited']}",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
