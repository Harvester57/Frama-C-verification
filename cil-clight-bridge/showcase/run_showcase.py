#!/usr/bin/env python3
"""Offline runner for the fc-certc v4 showcase, real-world corpus, Multi-TU projects,
3-architecture cross-compilation matrix, 59-case adversarial suite, and
positive glue/Tier B regression checks.

Runs strictly offline inside framac-certc:local (--network=none):
  - 5 flagship single-TU C99 modules (x86_64-linux, 4-way oracle parity)
  - 3 verbatim real-world open-source C modules (TweetNaCl, musl, OSCS)
  - 2 real Multi-TU C99 projects (FreeRTOS list+queue, ChaCha20+TLV pipeline)
  - 3-architecture embedded certification matrix (x86_64-linux, aarch64-linux,
    riscv64-linux) across 4 modules with ELF verification, QEMU user-mode
    execution, and bit-exact cross-architecture parity against native 4-way
    and cross-GCC oracles
  - 59 adversarial rejection cases (0 binaries emitted)
  - Positive `tmp_user` local-variable classification & Tier B certification checks
Writes cil-clight-bridge/reports/certc_report.json and Assurance Certificates.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

SHOWCASE_MODULES: list[dict[str, Any]] = [
    {
        "id": "01_chacha20_crypto",
        "sources": ["01_chacha20_crypto/chacha20.c"],
        "description": "RFC 8439 ChaCha20 block and quarter-round cryptographic core",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "02_tlv_packet_parser",
        "sources": ["02_tlv_packet_parser/tlv_parser.c"],
        "description": "Binary TLV network packet parser with bounds and endian decoding",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "03_flight_pid_controller",
        "sources": ["03_flight_pid_controller/flight_pid.c"],
        "description": "IEEE-754 flight/PID control loop with typedef float-to-int casts",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "04_ring_buffer_pool",
        "sources": ["04_ring_buffer_pool/ring_buffer.c"],
        "description": "Bounded ring buffer / fixed-pool allocator with Eva + WP contracts",
        "wp": True,
        "slevel": 64,
    },
    {
        "id": "05_c99_mem_primitives",
        "sources": ["05_c99_mem_primitives/mem_primitives.c"],
        "description": "Verified C99 memset/memmove/memcmp/strnlen routines with Eva + WP",
        "wp": True,
        "slevel": 64,
    },
]

REALWORLD_MODULES: list[dict[str, Any]] = [
    {
        "id": "06_tweetnacl_core",
        "sources": ["realworld/06_tweetnacl_core/tweetnacl_harness.c"],
        "description": "Verbatim TweetNaCl 20140427 Salsa20/HSalsa20/XSalsa20 stream core + constant-time verify",
        "upstream": "TweetNaCl 20140427",
        "wp": False,
        "slevel": 256,
    },
    {
        "id": "07_musl_string",
        "sources": ["realworld/07_musl_string/musl_string_harness.c"],
        "description": "Verbatim musl libc 1.2.5 memcmp, strcmp, and strncmp routines",
        "upstream": "musl 1.2.5",
        "wp": False,
        "slevel": 64,
    },
    {
        "id": "08_oscs_powerwindow",
        "sources": ["realworld/08_oscs_powerwindow/powerwindow_harness.c"],
        "description": "Verbatim OSCS TACLeBench automotive PowerWindow debounce controller + wcclib_memset",
        "upstream": "OSCS 774c7f6f9cb6",
        "wp": False,
        "slevel": 64,
    },
]

MULTITU_MODULES: list[dict[str, Any]] = [
    {
        "id": "09_multitu_freertos_queue",
        "sources": [
            "09_multitu_freertos_queue/list.c",
            "09_multitu_freertos_queue/queue.c",
            "09_multitu_freertos_queue/main.c",
        ],
        "header": "09_multitu_freertos_queue/freertos_queue.h",
        "description": "Multi-TU FreeRTOS-style circular doubly-linked list + bounded FIFO queue (3 TUs + shared header)",
        "wp": False,
        "slevel": 128,
    },
    {
        "id": "10_multitu_crypto_pipeline",
        "sources": [
            "10_multitu_crypto_pipeline/chacha20_core.c",
            "10_multitu_crypto_pipeline/tlv_framing.c",
            "10_multitu_crypto_pipeline/main.c",
        ],
        "header": "10_multitu_crypto_pipeline/crypto_pipeline.h",
        "description": "Multi-TU RFC 8439 ChaCha20 + authenticated binary TLV framing pipeline (3 TUs + shared header)",
        "wp": False,
        "slevel": 128,
    },
]

CROSS_ARCH_TARGETS: list[str] = ["x86_64-linux", "aarch64-linux", "riscv64-linux"]

CROSS_ARCH_MODULE_IDS: list[str] = [
    "01_chacha20_crypto",
    "03_flight_pid_controller",
    "06_tweetnacl_core",
    "10_multitu_crypto_pipeline",
]

CROSS_GCC_ORACLES: dict[str, tuple[list[str], list[str]]] = {
    "aarch64-linux": (
        ["aarch64-linux-gnu-gcc", "-std=c99", "-O2"],
        ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"],
    ),
    "riscv64-linux": (
        ["riscv64-linux-gnu-gcc", "-std=c99", "-O2"],
        ["qemu-riscv64", "-L", "/usr/riscv64-linux-gnu"],
    ),
}

ADVERSARIAL_CASES: list[dict[str, Any]] = [
    {
        "id": "ub_01_signed_overflow",
        "sources": ["adversarial/ub_01_signed_overflow.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_02_shift_oob",
        "sources": ["adversarial/ub_02_shift_oob.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_03_array_oob",
        "sources": ["adversarial/ub_03_array_oob.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_04_uninit_read",
        "sources": ["adversarial/ub_04_uninit_read.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_05_typedef_float_to_int_192",
        "sources": ["adversarial/ub_05_typedef_float_to_int_192.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_06_invalid_acsl_contract",
        "sources": ["adversarial/ub_06_invalid_acsl_contract.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": True,
    },
    {
        "id": "ub_07_rel_buffer_oob",
        "sources": ["adversarial/ub_07_rel_buffer_oob.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_08_null_ptr_deref",
        "sources": ["adversarial/ub_08_null_ptr_deref.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_09_non_nul_cstr",
        "sources": ["adversarial/ub_09_non_nul_cstr.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_10_dlist_null_deref",
        "sources": ["adversarial/ub_10_dlist_null_deref.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "ub_07_wp_unsound_postcondition",
        "sources": ["adversarial/ub_07_wp_unsound_postcondition.c"],
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": True,
    },
    {
        "id": "ub_08_wp_tampered_mlw_axiom",
        "sources": ["adversarial/ub_08_wp_tampered_mlw_axiom.c"],
        "mode": "tampered_mlw_dir",
        "category": "ub_gate",
        "expected_gate": "ub_and_spec_gate",
        "expected_diagnostic": None,
        "target": "x86_64-linux",
        "machdep": None,
        "wp": True,
    },
    {
        "id": "bridge_01_machdep_char_signedness",
        "sources": ["adversarial/bridge_01_machdep_char_signedness.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "aarch64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_02_packed_bitfield",
        "sources": ["adversarial/bridge_02_packed_bitfield.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "BitfieldUnsupported",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_03_dropped_volatile",
        "sources": ["adversarial/bridge_03_dropped_volatile.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "VolatileMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_04_eval_order_side_effect",
        "sources": ["adversarial/bridge_04_eval_order_side_effect.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "EvalOrderSideEffectHazard",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_05_inline_asm",
        "sources": ["adversarial/bridge_05_inline_asm.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "UnsupportedAsmOrGnuExt",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_06_float_literal_mismatch",
        "sources": ["adversarial/bridge_06_float_literal_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "FloatLiteralMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_07_signed_unsigned_mismatch",
        "sources": ["adversarial/bridge_07_signed_unsigned_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_08_extra_compcert_global",
        "sources": ["adversarial/bridge_08_extra_compcert_global.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_09_extra_compcert_func",
        "sources": ["adversarial/bridge_09_extra_compcert_func.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_10_extra_compcert_struct",
        "sources": ["adversarial/bridge_10_extra_compcert_struct.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_11_malformed_clight",
        "sources": ["adversarial/bridge_11_malformed_clight/valid.c"],
        "clight_fixture": "adversarial/bridge_11_malformed_clight/malformed.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ParseClightError",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_12_int128",
        "sources": ["adversarial/bridge_12_int128.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ExportCilError",
        "expected_error_substring": "export_cil: unsupported integer kind IInt128",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_13_long_double",
        "sources": ["adversarial/bridge_13_long_double.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ExportCilError",
        "expected_error_substring": "FLongDouble",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_14_strlit_clight",
        "sources": ["adversarial/bridge_14_strlit_clight/valid.c"],
        "clight_fixture": "adversarial/bridge_14_strlit_clight/strlit.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ParseClightError",
        "expected_error_substring": "parse_clight: unsupported string literal",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_15_undeclared_temp_clight",
        "sources": ["adversarial/bridge_15_undeclared_temp_clight/valid.c"],
        "clight_fixture": "adversarial/bridge_15_undeclared_temp_clight/undeclared_temp.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ParseClightError",
        "expected_error_substring": "parse_clight: undeclared temporary '$99'",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_16_unknown_cil_json_kind",
        "sources": ["adversarial/bridge_16_unknown_cil_json_kind/malformed_cil.json"],
        "cil_fixture": "adversarial/bridge_16_unknown_cil_json_kind/malformed_cil.json",
        "clight_fixture": "adversarial/bridge_16_unknown_cil_json_kind/valid.light.c",
        "mode": "malformed_cil_json",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ValidateGlueError",
        "expected_error_substring": "validate_glue: unknown CIL statement kind: bogus_stmt_kind",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_17_const_cast_truncation",
        "sources": ["adversarial/bridge_17_const_cast_truncation/valid.c"],
        "clight_fixture": "adversarial/bridge_17_const_cast_truncation/const_cast_truncation.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ImplicitCastMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_18_strlit_payload_mismatch",
        "sources": ["adversarial/bridge_18_strlit_payload_mismatch/valid.c"],
        "clight_fixture": "adversarial/bridge_18_strlit_payload_mismatch/strlit_mismatch.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_19_addrof_offset_mismatch",
        "sources": ["adversarial/bridge_19_addrof_offset_mismatch/valid.c"],
        "clight_fixture": "adversarial/bridge_19_addrof_offset_mismatch/addrof_mismatch.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_20_union_init_mismatch",
        "sources": ["adversarial/bridge_20_union_init_mismatch/valid.c"],
        "clight_fixture": "adversarial/bridge_20_union_init_mismatch/union_mismatch.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_21_incomplete_array_def",
        "sources": ["adversarial/bridge_21_incomplete_array_def/valid.c"],
        "clight_fixture": "adversarial/bridge_21_incomplete_array_def/incomplete_array_def.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_22_abi_attr_weak",
        "sources": ["adversarial/bridge_22_abi_attr_weak.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ExportCilError",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_23_fnptr_param_mismatch",
        "sources": ["adversarial/bridge_23_fnptr_param_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_24_fnptr_return_mismatch",
        "sources": ["adversarial/bridge_24_fnptr_return_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_25_struct_byval_field_swap",
        "sources": ["adversarial/bridge_25_struct_byval_field_swap.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_26_struct_byval_volatile_drop",
        "sources": ["adversarial/bridge_26_struct_byval_volatile_drop.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "VolatileMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_27_implicit_narrowing_cast",
        "sources": ["adversarial/bridge_27_implicit_narrowing_cast.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ImplicitCastMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_28_fnptr_abi_or_machdep_mismatch",
        "sources": ["adversarial/bridge_28_fnptr_abi_or_machdep_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_29_undeclared_goto_label",
        "sources": ["adversarial/bridge_29_undeclared_goto_label/valid.c"],
        "clight_fixture": "adversarial/bridge_29_undeclared_goto_label/undeclared_goto.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_30_float_1ulp_tamper",
        "sources": ["adversarial/bridge_30_float_1ulp_tamper/valid.c"],
        "clight_fixture": "adversarial/bridge_30_float_1ulp_tamper/float_1ulp_tamper.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "GlobalInitMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_31_vol_struct_field_drop",
        "sources": ["adversarial/bridge_31_vol_struct_field_drop/valid.c"],
        "clight_fixture": "adversarial/bridge_31_vol_struct_field_drop/vol_struct_field_drop.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "VolatileMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_32_referenced_extra_static_fn",
        "sources": ["adversarial/bridge_32_referenced_extra_static_fn/valid.c"],
        "clight_fixture": "adversarial/bridge_32_referenced_extra_static_fn/referenced_extra_static_fn.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_33_clight_temp_inline_aliased_write",
        "sources": ["adversarial/bridge_33_clight_temp_inline_aliased_write/valid.c"],
        "clight_fixture": "adversarial/bridge_33_clight_temp_inline_aliased_write/temp_inline_aliased_write.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_34_vol_lval_strip_nonbool_ne0",
        "sources": ["adversarial/bridge_34_vol_lval_strip_nonbool_ne0/valid.c"],
        "clight_fixture": "adversarial/bridge_34_vol_lval_strip_nonbool_ne0/nonbool_ne0_strip.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "TypeOrSignednessMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_35_dead_if_with_deref_or_div",
        "sources": ["adversarial/bridge_35_dead_if_with_deref_or_div/valid.c"],
        "clight_fixture": "adversarial/bridge_35_dead_if_with_deref_or_div/dead_if_deref.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_36_nonconst_void_cast_stmt",
        "sources": ["adversarial/bridge_36_nonconst_void_cast_stmt/valid.c"],
        "clight_fixture": "adversarial/bridge_36_nonconst_void_cast_stmt/nonconst_void_cast.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ParseClightError",
        "expected_error_substring": "parse_clight: unsupported/dropped statement",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_37_dual_volatile_unseq",
        "sources": ["adversarial/bridge_37_dual_volatile_unseq.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "EvalOrderSideEffectHazard",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_38_variadic_fail_closed",
        "sources": ["adversarial/bridge_38_variadic_fail_closed.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ExportCilError",
        "expected_error_substring": "export_cil: unsupported variadic function",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_39_dead_after_break_loop",
        "sources": ["adversarial/bridge_39_dead_after_break_loop/valid.c"],
        "clight_fixture": "adversarial/bridge_39_dead_after_break_loop/dead_after_break_loop.light.c",
        "mode": "malformed_clight",
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ControlFlowMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "bridge_bitfield_width_mismatch",
        "sources": ["adversarial/bridge_bitfield_width_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "BitfieldUnsupported",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_bitfield_signedness_mismatch",
        "sources": ["adversarial/bridge_bitfield_signedness_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "BitfieldUnsupported",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_vararg_def_rejected",
        "sources": ["adversarial/bridge_vararg_def_rejected.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "ExportCilError",
        "expected_error_substring": "export_cil: unsupported variadic function",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_vararg_unwhitelisted_extern",
        "sources": ["adversarial/bridge_vararg_unwhitelisted_extern.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "UnresolvedExtern",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_vararg_fixed_arg_mismatch",
        "sources": ["adversarial/bridge_vararg_fixed_arg_mismatch.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "CrossTuInterfaceMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_45_union_preinc_alias",
        "sources": ["adversarial/bridge_45_union_preinc_alias.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "EvalOrderSideEffectHazard",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "bridge_46_chained_const_alias",
        "sources": ["adversarial/bridge_46_chained_const_alias.c"],
        "category": "bridge_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "EvalOrderSideEffectHazard",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_01_extern_signedness",
        "sources": [
            "adversarial/multitu_01_extern_signedness/tu_def.c",
            "adversarial/multitu_01_extern_signedness/tu_use.c",
        ],
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "CrossTuInterfaceMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_02_struct_layout",
        "sources": [
            "adversarial/multitu_02_struct_layout/tu_a.c",
            "adversarial/multitu_02_struct_layout/tu_b.c",
        ],
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "CrossTuCompositeMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_03_dup_strong_symbol",
        "sources": [
            "adversarial/multitu_03_dup_strong_symbol/tu_a.c",
            "adversarial/multitu_03_dup_strong_symbol/tu_b.c",
        ],
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "DuplicateStrongSymbol",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_04_unresolved_extern",
        "sources": [
            "adversarial/multitu_04_unresolved_extern/tu_a.c",
            "adversarial/multitu_04_unresolved_extern/tu_b.c",
        ],
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "UnresolvedExtern",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_05_extern_contract_mismatch",
        "sources": [
            "adversarial/multitu_05_extern_contract_mismatch/tu_helper.c",
            "adversarial/multitu_05_extern_contract_mismatch/tu_main.c",
        ],
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "CrossTuInterfaceMismatch",
        "target": "x86_64-linux",
        "machdep": None,
        "wp": False,
    },
    {
        "id": "multitu_06_forged_id_bijection",
        "sources": [
            "adversarial/multitu_06_forged_id_bijection/tu_a.c",
            "adversarial/multitu_06_forged_id_bijection/tu_b.c",
        ],
        "symbol_table_fixture": "adversarial/multitu_06_forged_id_bijection/forged_id_collision.json",
        "mode": "forged_id_table",
        "category": "multitu_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "CrossTuInterfaceMismatch",
        "target": "x86_64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "cross_01_aarch64_wrong_machdep",
        "sources": ["adversarial/cross_01_aarch64_wrong_machdep.c"],
        "category": "cross_arch_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "aarch64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
    {
        "id": "cross_02_riscv64_wrong_machdep",
        "sources": ["adversarial/cross_02_riscv64_wrong_machdep.c"],
        "category": "cross_arch_gate",
        "expected_gate": "bridge_gate",
        "expected_diagnostic": "MachdepMismatch",
        "target": "riscv64-linux",
        "machdep": "gcc_x86_64",
        "wp": False,
    },
]

ORACLES: list[tuple[str, list[str]]] = [
    ("gcc_O0", ["gcc", "-std=c99", "-O0"]),
    ("gcc_O2", ["gcc", "-std=c99", "-O2"]),
    (
        "gcc_asan_ubsan",
        ["gcc", "-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"],
    ),
    ("clang_O2", ["clang", "-std=c99", "-O2"]),
]


def run_timed(cmd: list[str], repeats: int = 3) -> tuple[int, str, float]:
    times_ms: list[float] = []
    rc = 0
    stdout = ""
    for _ in range(repeats):
        t0 = time.perf_counter()
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=60, check=False)
        t1 = time.perf_counter()
        rc = res.returncode
        stdout = res.stdout.strip()
        times_ms.append((t1 - t0) * 1000.0)
    return rc, stdout, round(statistics.median(times_ms), 3)


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_realworld_provenance(realworld_dir: pathlib.Path) -> tuple[bool, list[str]]:
    sources_path = realworld_dir / "SOURCES.json"
    if not sources_path.is_file():
        return False, ["missing realworld/SOURCES.json"]
    data = json.loads(sources_path.read_text(encoding="utf-8"))
    errors: list[str] = []
    for mod_id, info in data.get("modules", {}).items():
        for entry in info.get("files", []):
            fpath = realworld_dir / str(entry["path"])
            if not fpath.is_file():
                errors.append(f"{mod_id}: missing file {entry['path']}")
                continue
            actual = sha256_file(fpath)
            expected = str(entry["sha256"])
            if actual != expected:
                errors.append(f"{mod_id}: sha256 mismatch on {entry['path']} ({actual} != {expected})")
    return len(errors) == 0, errors


def run_certified_module(
    mod: dict[str, Any],
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    certs_dir: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    mod_id = str(mod["id"])
    srcs = [showcase_dir / str(s) for s in mod["sources"]]
    out_bin = tmp / f"{mod_id}.ccomp.bin"
    cert_json = certs_dir / f"{mod_id}.cert.json"
    cert_html = certs_dir / f"{mod_id}.cert.html"

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        "x86_64-linux",
        "--cert-eva",
        "--slevel",
        str(mod["slevel"]),
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        "--html",
        str(cert_html),
    ]
    if mod["wp"]:
        cmd.append("--wp")
    cmd.extend(str(s) for s in srcs)

    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=180, check=False)
    elapsed_s = round(time.perf_counter() - t0, 3)

    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"

    oracle_outcomes: dict[str, Any] = {}
    ccomp_digest = ""
    ccomp_ms = 0.0
    ccomp_rc = -1
    parity_ok = False

    if certified:
        ccomp_rc, ccomp_digest, ccomp_ms = run_timed([str(out_bin)], repeats=3)
        parity_ok = ccomp_rc == 0 and len(ccomp_digest) > 0
        for oname, ocmd in ORACLES:
            obin = tmp / f"{mod_id}.{oname}.bin"
            comp = subprocess.run(
                [*ocmd, *(str(s) for s in srcs), "-o", str(obin)],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if comp.returncode != 0 or not obin.is_file():
                oracle_outcomes[oname] = {
                    "compiled": False,
                    "parity_ok": False,
                    "stderr": comp.stderr[-300:],
                }
                parity_ok = False
                continue
            orc, odigest, oms = run_timed([str(obin)], repeats=3)
            match = orc == 0 and odigest == ccomp_digest
            if not match:
                parity_ok = False
            oracle_outcomes[oname] = {
                "compiled": True,
                "exit_code": orc,
                "digest": odigest,
                "parity_ok": match,
                "median_ms": oms,
            }

    fc_ver = cert_data.get("framac_verification", {})
    ub_gate = fc_ver.get("ub_and_spec_gate", {})
    wp_pc = fc_ver.get("wp_proofcheck")
    wp_proofcheck_ok = True
    if mod["wp"]:
        wp_proofcheck_ok = (
            isinstance(wp_pc, dict)
            and wp_pc.get("ok") is True
            and wp_pc.get("mlw_preflight_passed") is True
            and int(wp_pc.get("uncertified_vcs", -1)) == 0
            and int(wp_pc.get("tier1_rocq_certified", -1)) + int(wp_pc.get("tier2_ethos_certified", -1))
            == int(wp_pc.get("vcs_emitted", -2))
        )
    br = cert_data.get("bridge_validation", {})
    cc = cert_data.get("compcert_compilation", {})
    gcc_ms = oracle_outcomes.get("gcc_O2", {}).get("median_ms", 0.0)
    clang_ms = oracle_outcomes.get("clang_O2", {}).get("median_ms", 0.0)
    mod_passed = certified and parity_ok and bool(cc.get("elf_arch_verified", False)) and wp_proofcheck_ok
    if not mod_passed:
        print(f"  [FAIL] {mod_id}: rc={res.returncode} wp_proofcheck_ok={wp_proofcheck_ok} stderr={res.stderr.strip()}")
    else:
        wp_note = ""
        if mod["wp"] and isinstance(wp_pc, dict):
            wp_note = (
                f" wp_vcs={wp_pc.get('tier1_rocq_certified', 0)}+{wp_pc.get('tier2_ethos_certified', 0)}"
                f"/{wp_pc.get('vcs_emitted', 0)}"
            )
        print(
            f"  [PASS] {mod_id}: tus={len(srcs)} digest={ccomp_digest} "
            f"ccomp={ccomp_ms}ms gcc-O2={gcc_ms}ms clang-O2={clang_ms}ms "
            f"fns={br.get('functions_checked', 0)} "
            f"cert_eva={br.get('certified_eva_functions', 0)}/{br.get('functions_checked', 0)}{wp_note}"
        )

    entry: dict[str, Any] = {
        "id": mod_id,
        "source": str(mod["sources"][0]),
        "sources": list(mod["sources"]),
        "tu_count": len(srcs),
        "description": str(mod["description"]),
        "wp_enabled": bool(mod["wp"]),
        "wp_proofcheck": wp_pc if mod["wp"] else None,
        "passed": mod_passed,
        "certified": certified,
        "pipeline_seconds": elapsed_s,
        "alarms_valid": ub_gate.get("alarms_valid", 0),
        "alarms_total": ub_gate.get("alarms_total", 0),
        "acsl_valid": ub_gate.get("acsl_valid", 0),
        "acsl_total": ub_gate.get("acsl_total", 0),
        "bridge_status": br.get("status", "error"),
        "multi_tu_link_validation": br.get("multi_tu_link_validation"),
        "functions_validated": br.get("functions_checked", 0),
        "certified_eva_functions": br.get("certified_eva_functions", 0),
        "certified_eva_results": br.get("certified_eva_results", []),
        "ccomp_exit_code": ccomp_rc,
        "ccomp_digest": ccomp_digest,
        "ccomp_median_ms": ccomp_ms,
        "gcc_o2_median_ms": gcc_ms,
        "clang_o2_median_ms": clang_ms,
        "ccomp_vs_gcc_o2_ratio": round(ccomp_ms / gcc_ms, 3) if gcc_ms > 0 else None,
        "ccomp_vs_clang_o2_ratio": round(ccomp_ms / clang_ms, 3) if clang_ms > 0 else None,
        "oracle_4way_parity_ok": parity_ok,
        "oracles": oracle_outcomes,
        "elf_machine_expected": cc.get("elf_machine_expected"),
        "elf_machine_observed": cc.get("elf_machine_observed"),
        "elf_arch_verified": cc.get("elf_arch_verified", False),
        "cert_json": f"certs/{mod_id}.cert.json",
        "cert_html": f"certs/{mod_id}.cert.html",
        "binary_sha256": cc.get("binary_sha256"),
    }
    if "upstream" in mod:
        entry["upstream"] = str(mod["upstream"])
    if "header" in mod:
        entry["header"] = str(mod["header"])
    return mod_passed, entry


def run_cross_arch_entry(
    mod: dict[str, Any],
    *,
    target: str,
    x86_ref_digest: str,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    certs_dir: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    mod_id = str(mod["id"])
    srcs = [showcase_dir / str(s) for s in mod["sources"]]
    out_bin = tmp / f"{mod_id}.{target}.ccomp.bin"
    cert_json = certs_dir / f"{mod_id}.{target}.cert.json"
    cert_html = certs_dir / f"{mod_id}.{target}.cert.html"

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        target,
        "--cert-eva",
        "--qemu-digest",
        "--slevel",
        str(mod["slevel"]),
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        "--html",
        str(cert_html),
    ]
    if mod["wp"]:
        cmd.append("--wp")
    cmd.extend(str(s) for s in srcs)

    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=180, check=False)
    elapsed_s = round(time.perf_counter() - t0, 3)

    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    cc = cert_data.get("compcert_compilation", {})
    br = cert_data.get("bridge_validation", {})
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"
    elf_ok = bool(cc.get("elf_arch_verified", False))

    gcc_cmd, qemu_cmd = CROSS_GCC_ORACLES[target]
    ccomp_rc = -1
    ccomp_digest = ""
    ccomp_ms = 0.0
    cross_gcc_ok = False
    cross_gcc_digest = ""
    cross_gcc_ms = 0.0

    if certified:
        ccomp_rc, ccomp_digest, ccomp_ms = run_timed([*qemu_cmd, str(out_bin)], repeats=3)
        gcc_bin = tmp / f"{mod_id}.{target}.gcc.bin"
        gcomp = subprocess.run(
            [*gcc_cmd, *(str(s) for s in srcs), "-o", str(gcc_bin)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if gcomp.returncode == 0 and gcc_bin.is_file():
            grc, cross_gcc_digest, cross_gcc_ms = run_timed([*qemu_cmd, str(gcc_bin)], repeats=3)
            cross_gcc_ok = grc == 0 and cross_gcc_digest == ccomp_digest

    x86_parity_ok = certified and ccomp_rc == 0 and ccomp_digest == x86_ref_digest and len(ccomp_digest) > 0
    entry_ok = certified and elf_ok and x86_parity_ok and cross_gcc_ok

    if not entry_ok:
        print(
            f"  [FAIL] {mod_id} [{target}]: rc={res.returncode} elf={elf_ok} "
            f"ccomp={ccomp_digest} cross_gcc={cross_gcc_digest} ref_x86={x86_ref_digest} "
            f"stderr={res.stderr.strip()}"
        )
    else:
        print(
            f"  [PASS] {mod_id} [{target}]: elf={cc.get('elf_machine_expected')} "
            f"digest={ccomp_digest} (== cross-gcc == x86_64) "
            f"qemu_ccomp={ccomp_ms}ms qemu_gcc={cross_gcc_ms}ms"
        )

    return entry_ok, {
        "module_id": mod_id,
        "target": target,
        "machdep": cert_data.get("machdep"),
        "tu_count": len(srcs),
        "passed": entry_ok,
        "certified": certified,
        "pipeline_seconds": elapsed_s,
        "bridge_status": br.get("status", "error"),
        "compiler": cc.get("compiler"),
        "elf_machine_expected": cc.get("elf_machine_expected"),
        "elf_machine_observed": cc.get("elf_machine_observed"),
        "elf_arch_verified": elf_ok,
        "file_description": cc.get("file_description"),
        "qemu_emulator": qemu_cmd[0],
        "ccomp_exit_code": ccomp_rc,
        "ccomp_digest": ccomp_digest,
        "ccomp_qemu_median_ms": ccomp_ms,
        "cross_gcc_compiler": gcc_cmd[0],
        "cross_gcc_digest": cross_gcc_digest,
        "cross_gcc_qemu_median_ms": cross_gcc_ms,
        "cross_gcc_parity_ok": cross_gcc_ok,
        "x86_64_parity_ok": x86_parity_ok,
        "cert_json": f"certs/{mod_id}.{target}.cert.json",
        "cert_html": f"certs/{mod_id}.{target}.cert.html",
        "binary_sha256": cc.get("binary_sha256"),
    }


def run_adversarial_case(
    case: dict[str, Any],
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    cid = str(case["id"])
    mode = str(case.get("mode", "fc_certc"))
    srcs = [showcase_dir / str(s) for s in case["sources"]]
    out_bin = tmp / f"{cid}.bin"
    exporter_cmxs = tools_dir / "export_cil_sexp.cmxs"
    validator_exe = tools_dir / "cil_clight_validator.exe"
    framac_bin = shutil.which("frama-c-verified") or "frama-c-verified"
    ccomp_bin = shutil.which("ccomp") or "ccomp"

    actual_gate: str | None = None
    actual_diag: str | None = None
    actual_error_detail: str | None = None
    mlw_preflight_passed: bool | None = None
    rc = 0
    stderr = ""

    if mode == "tampered_mlw_dir":
        case_dir = tmp / cid
        case_dir.mkdir(parents=True, exist_ok=True)
        cert_json = tmp / f"{cid}.cert.json"
        env_wp = os.environ.get("WP_WHY3_PROOFCHECK_ROOT", "").strip()
        wp_candidates = [
            pathlib.Path(env_wp) if env_wp else None,
            pathlib.Path("/opt/wp-why3-proofcheck"),
            showcase_dir.parent.parent / "wp-why3-proofcheck",
        ]
        wp_root = next(
            (p for p in wp_candidates if p is not None and (p / "mlw_sync" / "canonical_mlw").is_dir()),
            None,
        )
        if wp_root is None:
            rc = 1
            stderr = "wp-why3-proofcheck root not found for tampered_mlw_dir test"
        else:
            tampered_mlw = case_dir / "tampered_mlw"
            if tampered_mlw.exists():
                shutil.rmtree(tampered_mlw)
            shutil.copytree(wp_root / "mlw_sync" / "canonical_mlw", tampered_mlw)
            cint_path = tampered_mlw / "cint.mlw"
            cint_orig = cint_path.read_text(encoding="utf-8")
            cint_tampered = cint_orig.replace("end\n", "  axiom injected_unsound : false\nend\n", 1)
            if cint_tampered == cint_orig:
                raise RuntimeError("Failed to inject axiom into cint.mlw")
            cint_path.write_text(cint_tampered, encoding="utf-8", newline="\n")

            cmd = [
                sys.executable,
                str(fc_certc_py),
                "--target",
                str(case["target"]),
                "--tools-dir",
                str(tools_dir),
                "--rocq-report",
                str(rocq_report),
                "--wp",
                "--wp-proofcheck-root",
                str(wp_root),
                "--wp-mlw-dir",
                str(tampered_mlw),
                "-o",
                str(out_bin),
                "--cert",
                str(cert_json),
                *(str(s) for s in srcs),
            ]
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
            rc = res.returncode
            stderr = res.stderr.strip()
            cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
            actual_gate = cert_data.get("failed_gate")
            wp_pc = cert_data.get("framac_verification", {}).get("wp_proofcheck")
            if isinstance(wp_pc, dict):
                mlw_preflight_passed = wp_pc.get("mlw_preflight_passed")
                errs = wp_pc.get("errors") or []
                actual_error_detail = "; ".join(str(e) for e in errs) if errs else None
    elif mode == "malformed_clight":
        case_dir = tmp / cid
        case_dir.mkdir(parents=True, exist_ok=True)
        cil_json = case_dir / "cil.json"
        verdict_json = case_dir / "verdict.json"
        clight_path = showcase_dir / str(case["clight_fixture"])
        fc_env = os.environ.copy()
        fc_env["FC_CERTC_EXPORT_JSON"] = str(cil_json)
        fc_res = subprocess.run(
            [
                framac_bin,
                "-machdep",
                str(case["machdep"] or "gcc_x86_64"),
                "-load-module",
                str(exporter_cmxs),
                str(srcs[0]),
            ],
            cwd=str(case_dir),
            env=fc_env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if fc_res.returncode == 0 and cil_json.is_file():
            res = subprocess.run(
                [
                    str(validator_exe),
                    "--cil",
                    str(cil_json),
                    "--clight",
                    str(clight_path),
                    "--target",
                    str(case["target"]),
                    "--out",
                    str(verdict_json),
                ],
                cwd=str(case_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            rc = res.returncode
            stderr = (res.stderr or res.stdout or "").strip()
            if rc != 0:
                actual_gate = "bridge_gate"
                if verdict_json.is_file():
                    vdata = json.loads(verdict_json.read_text(encoding="utf-8"))
                    actual_diag = vdata.get("error_kind")
                    actual_error_detail = vdata.get("parser_error") or vdata.get("glue_error")
                elif "parse_clight:" in stderr:
                    actual_diag = "ParseClightError"
                    actual_error_detail = stderr
                elif "validate_glue:" in stderr:
                    actual_diag = "ValidateGlueError"
                    actual_error_detail = stderr
                else:
                    actual_diag = "ControlFlowMismatch"
        else:
            rc = fc_res.returncode
            stderr = (fc_res.stderr or fc_res.stdout or "").strip()
            actual_gate = "ub_and_spec_gate"
    elif mode == "malformed_cil_json":
        case_dir = tmp / cid
        case_dir.mkdir(parents=True, exist_ok=True)
        verdict_json = case_dir / "verdict.json"
        cil_fixture = showcase_dir / str(case["cil_fixture"])
        clight_path = showcase_dir / str(case["clight_fixture"])
        res = subprocess.run(
            [
                str(validator_exe),
                "--cil",
                str(cil_fixture),
                "--clight",
                str(clight_path),
                "--target",
                str(case["target"]),
                "--out",
                str(verdict_json),
            ],
            cwd=str(case_dir),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        rc = res.returncode
        stderr = (res.stderr or res.stdout or "").strip()
        if rc != 0:
            actual_gate = "bridge_gate"
            if verdict_json.is_file():
                vdata = json.loads(verdict_json.read_text(encoding="utf-8"))
                actual_diag = vdata.get("error_kind")
                actual_error_detail = vdata.get("glue_error") or vdata.get("parser_error")
            elif "validate_glue:" in stderr:
                actual_diag = "ValidateGlueError"
                actual_error_detail = stderr
            else:
                actual_diag = "ControlFlowMismatch"
    elif mode == "forged_id_table":
        case_dir = tmp / cid
        case_dir.mkdir(parents=True, exist_ok=True)
        verdict_json = case_dir / "verdict.json"
        sym_fixture = showcase_dir / str(case["symbol_table_fixture"])
        tu_args: list[str] = []
        prep_ok = True
        for idx, src in enumerate(srcs):
            tu_dir = case_dir / f"tu_{idx}"
            tu_dir.mkdir(parents=True, exist_ok=True)
            tu_cil = tu_dir / f"{src.stem}.cil.json"
            fc_env = os.environ.copy()
            fc_env["FC_CERTC_EXPORT_JSON"] = str(tu_cil)
            fc_res = subprocess.run(
                [
                    framac_bin,
                    "-machdep",
                    str(case["machdep"] or "gcc_x86_64"),
                    "-load-module",
                    str(exporter_cmxs),
                    str(src),
                ],
                cwd=str(tu_dir),
                env=fc_env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            dc_res = subprocess.run(
                [ccomp_bin, "-O2", "-dclight", "-c", str(src), "-o", str(tu_dir / f"{src.stem}.o")],
                cwd=str(tu_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            light_c = tu_dir / f"{src.stem}.light.c"
            if fc_res.returncode != 0 or dc_res.returncode != 0 or not tu_cil.is_file() or not light_c.is_file():
                prep_ok = False
                rc = fc_res.returncode or dc_res.returncode or 1
                stderr = (fc_res.stderr or dc_res.stderr or "").strip()
                break
            tu_args += ["--tu", f"{tu_cil}:{light_c}"]
        if prep_ok:
            res = subprocess.run(
                [
                    str(validator_exe),
                    "--multi-tu",
                    *tu_args,
                    "--symbol-table",
                    str(sym_fixture),
                    "--target",
                    str(case["target"]),
                    "--out",
                    str(verdict_json),
                ],
                cwd=str(case_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            rc = res.returncode
            stderr = (res.stderr or res.stdout or "").strip()
            if rc != 0:
                actual_gate = "bridge_gate"
                if verdict_json.is_file():
                    actual_diag = json.loads(verdict_json.read_text(encoding="utf-8")).get("error_kind")
    else:
        cert_json = tmp / f"{cid}.cert.json"
        cmd = [
            sys.executable,
            str(fc_certc_py),
            "--target",
            str(case["target"]),
            "--tools-dir",
            str(tools_dir),
            "--rocq-report",
            str(rocq_report),
            "-o",
            str(out_bin),
            "--cert",
            str(cert_json),
        ]
        if case["machdep"] is not None:
            cmd += ["--machdep", str(case["machdep"])]
        if case["wp"]:
            cmd.append("--wp")
        cmd.extend(str(s) for s in srcs)
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
        rc = res.returncode
        stderr = res.stderr.strip()
        cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
        actual_gate = cert_data.get("failed_gate")
        br_val = cert_data.get("bridge_validation", {})
        actual_diag = br_val.get("error_kind")
        actual_error_detail = (
            br_val.get("export_error")
            or br_val.get("glue_error")
            or br_val.get("parser_error")
            or cert_data.get("framac_verification", {}).get("export_error")
        )

    no_binary = not out_bin.exists()
    gate_match = actual_gate == case["expected_gate"]
    diag_match = case["expected_diagnostic"] is None or actual_diag == case["expected_diagnostic"]
    exp_sub = case.get("expected_error_substring")
    sub_match = exp_sub is None or (isinstance(actual_error_detail, str) and str(exp_sub) in actual_error_detail)
    tamper_match = mode != "tampered_mlw_dir" or (mlw_preflight_passed is False)
    case_passed = rc != 0 and no_binary and gate_match and diag_match and sub_match and tamper_match
    if not case_passed:
        print(
            f"  [FAIL] {cid}: rc={rc} no_bin={no_binary} "
            f"gate={actual_gate} (exp {case['expected_gate']}) "
            f"diag={actual_diag} (exp {case['expected_diagnostic']}) "
            f"mlw_preflight={mlw_preflight_passed} "
            f"detail={actual_error_detail} (exp_sub {exp_sub}) "
            f"stderr={stderr}"
        )
    else:
        print(f"  [REJECTED OK] {cid}: gate={actual_gate} diag={actual_diag or 'ub_alarm'} no_binary=True")

    result_entry: dict[str, Any] = {
        "id": cid,
        "source": str(case["sources"][0]),
        "sources": list(case["sources"]),
        "category": str(case["category"]),
        "expected_gate": case["expected_gate"],
        "actual_gate": actual_gate,
        "expected_diagnostic": case["expected_diagnostic"],
        "actual_diagnostic": actual_diag,
        "no_binary_produced": no_binary,
        "exit_code": rc,
        "passed": case_passed,
    }
    if mlw_preflight_passed is not None:
        result_entry["mlw_preflight_passed"] = mlw_preflight_passed
    if actual_error_detail is not None:
        result_entry["error_detail"] = actual_error_detail
    return case_passed, result_entry


def _collect_var_kinds(node: Any, target_names: set[str], found: dict[str, set[str]]) -> None:
    if isinstance(node, dict):
        nm = node.get("name")
        kd = node.get("kind")
        if isinstance(nm, str) and nm in target_names and isinstance(kd, str):
            found.setdefault(nm, set()).add(kd)
        for v in node.values():
            _collect_var_kinds(v, target_names, found)
    elif isinstance(node, list):
        for item in node:
            _collect_var_kinds(item, target_names, found)


def run_tmp_user_positive_check(
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    src = showcase_dir / "adversarial" / "positive_tmp_user.c"
    case_dir = tmp / "positive_tmp_user"
    case_dir.mkdir(parents=True, exist_ok=True)
    cil_json = case_dir / "tmp_user.cil.json"
    out_bin = case_dir / "tmp_user.bin"
    cert_json = case_dir / "tmp_user.cert.json"
    exporter_cmxs = tools_dir / "export_cil_sexp.cmxs"
    framac_bin = shutil.which("frama-c-verified") or "frama-c-verified"

    fc_env = os.environ.copy()
    fc_env["FC_CERTC_EXPORT_JSON"] = str(cil_json)
    fc_res = subprocess.run(
        [framac_bin, "-machdep", "gcc_x86_64", "-load-module", str(exporter_cmxs), str(src)],
        cwd=str(case_dir),
        env=fc_env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )

    checked_vars = ("tmp_user", "tmp")
    local_temp_flags: dict[str, bool | None] = {name: None for name in checked_vars}
    body_kinds: dict[str, set[str]] = {}
    export_ok = fc_res.returncode == 0 and cil_json.is_file()
    if export_ok:
        cil_data = json.loads(cil_json.read_text(encoding="utf-8"))
        for fn in cil_data.get("functions", []):
            if fn.get("name") == "compute_with_tmp_user":
                for loc in fn.get("locals", []):
                    lname = loc.get("name")
                    if lname in local_temp_flags:
                        local_temp_flags[str(lname)] = bool(loc.get("temp"))
                _collect_var_kinds(fn.get("body"), set(checked_vars), body_kinds)

    locals_not_temp = all(local_temp_flags[v] is False for v in checked_vars)
    refs_are_var = all(body_kinds.get(v) == {"var"} for v in checked_vars)

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        "x86_64-linux",
        "--cert-eva",
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        str(src),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"
    run_rc = -1
    if certified:
        exec_res = subprocess.run([str(out_bin)], capture_output=True, text=True, timeout=30, check=False)
        run_rc = exec_res.returncode

    body_kinds_sorted = {k: sorted(v) for k, v in sorted(body_kinds.items())}
    passed = export_ok and locals_not_temp and refs_are_var and certified and run_rc == 0
    if passed:
        print(
            "  [PASS] positive_tmp_user: "
            f"locals_temp={local_temp_flags} body_kinds={body_kinds_sorted} "
            f"certified=True run_rc={run_rc}"
        )
    else:
        print(
            "  [FAIL] positive_tmp_user: "
            f"export_ok={export_ok} locals_temp={local_temp_flags} "
            f"body_kinds={body_kinds_sorted} "
            f"certified={certified} run_rc={run_rc} stderr={res.stderr.strip()}"
        )

    return passed, {
        "id": "positive_tmp_user",
        "source": "adversarial/positive_tmp_user.c",
        "passed": passed,
        "export_ok": export_ok,
        "locals_temp_flags": local_temp_flags,
        "body_var_kinds": body_kinds_sorted,
        "certified": certified,
        "bridge_status": cert_data.get("bridge_validation", {}).get("status", "error"),
        "certified_eva_functions": cert_data.get("bridge_validation", {}).get("certified_eva_functions", 0),
        "run_exit_code": run_rc,
    }


def run_tier_b_positive_check(
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    src = showcase_dir / "adversarial" / "positive_tier_b_fnptr_struct.c"
    case_dir = tmp / "positive_tier_b_fnptr_struct"
    case_dir.mkdir(parents=True, exist_ok=True)
    out_bin = case_dir / "tier_b.bin"
    cert_json = case_dir / "tier_b.cert.json"

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        "x86_64-linux",
        "--cert-eva",
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        str(src),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"
    struct_passing_enabled = bool(cert_data.get("compcert_compilation", {}).get("struct_passing_enabled", False))
    run_rc = -1
    if certified:
        exec_res = subprocess.run([str(out_bin)], capture_output=True, text=True, timeout=30, check=False)
        run_rc = exec_res.returncode

    passed = certified and struct_passing_enabled and run_rc == 0
    if passed:
        print(
            "  [PASS] positive_tier_b_fnptr_struct: "
            f"certified=True struct_passing={struct_passing_enabled} run_rc={run_rc}"
        )
    else:
        print(
            "  [FAIL] positive_tier_b_fnptr_struct: "
            f"certified={certified} struct_passing={struct_passing_enabled} "
            f"run_rc={run_rc} stderr={res.stderr.strip()}"
        )

    return passed, {
        "id": "positive_tier_b_fnptr_struct",
        "source": "adversarial/positive_tier_b_fnptr_struct.c",
        "passed": passed,
        "certified": certified,
        "struct_passing_enabled": struct_passing_enabled,
        "bridge_status": cert_data.get("bridge_validation", {}).get("status", "error"),
        "functions_validated": cert_data.get("bridge_validation", {}).get("functions_checked", 0),
        "certified_eva_functions": cert_data.get("bridge_validation", {}).get("certified_eva_functions", 0),
        "run_exit_code": run_rc,
    }


def run_embedded_nul_strlit_positive_check(
    *,
    showcase_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    tmp: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    src = showcase_dir / "adversarial" / "positive_embedded_nul_strlit.c"
    case_dir = tmp / "positive_embedded_nul_strlit"
    case_dir.mkdir(parents=True, exist_ok=True)
    out_bin = case_dir / "embedded_nul_strlit.bin"
    cert_json = case_dir / "embedded_nul_strlit.cert.json"

    cmd = [
        sys.executable,
        str(fc_certc_py),
        "--target",
        "x86_64-linux",
        "--cert-eva",
        "--tools-dir",
        str(tools_dir),
        "--rocq-report",
        str(rocq_report),
        "-o",
        str(out_bin),
        "--cert",
        str(cert_json),
        str(src),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
    cert_data = json.loads(cert_json.read_text(encoding="utf-8")) if cert_json.is_file() else {}
    certified = res.returncode == 0 and out_bin.is_file() and cert_data.get("status") == "certified"
    bridge_status = str(cert_data.get("bridge_validation", {}).get("status", "error"))
    run_rc = -1
    if certified:
        exec_res = subprocess.run([str(out_bin)], capture_output=True, text=True, timeout=30, check=False)
        run_rc = exec_res.returncode

    # Also directly verify parse_clight.ml braced /* skip N */ forms for both
    # hoisted narrow __stringlit_* and non-hoisted byte array globals, and
    # confirm tampered payloads are still rejected fail-closed with GlobalInitMismatch.
    exporter_cmxs = tools_dir / "export_cil_sexp.cmxs"
    validator_exe = tools_dir / "cil_clight_validator.exe"
    framac_bin = shutil.which("frama-c-verified") or "frama-c-verified"
    ccomp_bin = shutil.which("ccomp") or "ccomp"
    cil_json = case_dir / "embedded_nul.cil.json"
    fc_env = os.environ.copy()
    fc_env["FC_CERTC_EXPORT_JSON"] = str(cil_json)
    fc_res = subprocess.run(
        [framac_bin, "-machdep", "gcc_x86_64", "-load-module", str(exporter_cmxs), str(src)],
        cwd=str(case_dir),
        env=fc_env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    cc_res = subprocess.run(
        [ccomp_bin, "-dclight", "-c", str(src), "-o", str(case_dir / "embedded_nul.o")],
        cwd=str(case_dir),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    light_c_path = case_dir / f"{src.stem}.light.c"
    braced_skip_ok = False
    tampered_strlit_rejected = False
    tampered_ranges2_rejected = False
    if fc_res.returncode == 0 and cc_res.returncode == 0 and cil_json.is_file() and light_c_path.is_file():
        raw_light = light_c_path.read_text(encoding="utf-8")
        strlit_pat = re.compile(r"signed char const __stringlit_1\[7\] = [^;]+;")
        ranges2_pat = re.compile(r"signed char const ranges2\[16\] = \{[^}]+\};")
        if strlit_pat.search(raw_light) and ranges2_pat.search(raw_light):
            braced_valid = strlit_pat.sub(
                "signed char const __stringlit_1[7] = { /* skip 3 */ 1, /* skip 1 */ 1, /* skip 1 */ };",
                raw_light,
                count=1,
            )
            braced_valid = ranges2_pat.sub(
                "signed char const ranges2[16] = { /* skip 1 */ 32, 127, 127, /* skip 12 */ };",
                braced_valid,
                count=1,
            )
            braced_path = case_dir / "braced_valid.light.c"
            braced_path.write_text(braced_valid, encoding="utf-8", newline="\n")
            v_valid_out = case_dir / "verdict_braced_valid.json"
            v_valid = subprocess.run(
                [
                    str(validator_exe),
                    "--cil",
                    str(cil_json),
                    "--clight",
                    str(braced_path),
                    "--target",
                    "x86_64-linux",
                    "--out",
                    str(v_valid_out),
                ],
                cwd=str(case_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if v_valid.returncode == 0 and v_valid_out.is_file():
                v_valid_data = json.loads(v_valid_out.read_text(encoding="utf-8"))
                braced_skip_ok = v_valid_data.get("status") == "ok"

            tampered_strlit = strlit_pat.sub(
                "signed char const __stringlit_1[7] = { /* skip 2 */ 1, /* skip 2 */ 1, /* skip 1 */ };",
                braced_valid,
                count=1,
            )
            tampered_strlit_path = case_dir / "tampered_strlit.light.c"
            tampered_strlit_path.write_text(tampered_strlit, encoding="utf-8", newline="\n")
            v_tstr_out = case_dir / "verdict_tampered_strlit.json"
            v_tstr = subprocess.run(
                [
                    str(validator_exe),
                    "--cil",
                    str(cil_json),
                    "--clight",
                    str(tampered_strlit_path),
                    "--target",
                    "x86_64-linux",
                    "--out",
                    str(v_tstr_out),
                ],
                cwd=str(case_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if v_tstr.returncode != 0 and v_tstr_out.is_file():
                v_tstr_data = json.loads(v_tstr_out.read_text(encoding="utf-8"))
                tampered_strlit_rejected = v_tstr_data.get("error_kind") == "GlobalInitMismatch"

            tampered_ranges2 = ranges2_pat.sub(
                "signed char const ranges2[16] = { /* skip 1 */ 33, 127, 127, /* skip 12 */ };",
                braced_valid,
                count=1,
            )
            tampered_ranges2_path = case_dir / "tampered_ranges2.light.c"
            tampered_ranges2_path.write_text(tampered_ranges2, encoding="utf-8", newline="\n")
            v_trng_out = case_dir / "verdict_tampered_ranges2.json"
            v_trng = subprocess.run(
                [
                    str(validator_exe),
                    "--cil",
                    str(cil_json),
                    "--clight",
                    str(tampered_ranges2_path),
                    "--target",
                    "x86_64-linux",
                    "--out",
                    str(v_trng_out),
                ],
                cwd=str(case_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if v_trng.returncode != 0 and v_trng_out.is_file():
                v_trng_data = json.loads(v_trng_out.read_text(encoding="utf-8"))
                tampered_ranges2_rejected = v_trng_data.get("error_kind") == "GlobalInitMismatch"

    passed = (
        certified
        and bridge_status == "ok"
        and run_rc == 0
        and braced_skip_ok
        and tampered_strlit_rejected
        and tampered_ranges2_rejected
    )
    if passed:
        print(
            "  [PASS] positive_embedded_nul_strlit: "
            f"certified=True bridge=OK braced_skip_ok={braced_skip_ok} "
            f"tampered_strlit_rej={tampered_strlit_rejected} "
            f"tampered_ranges2_rej={tampered_ranges2_rejected} run_rc={run_rc}"
        )
    else:
        print(
            "  [FAIL] positive_embedded_nul_strlit: "
            f"certified={certified} bridge={bridge_status} braced_skip_ok={braced_skip_ok} "
            f"tampered_strlit_rej={tampered_strlit_rejected} "
            f"tampered_ranges2_rej={tampered_ranges2_rejected} run_rc={run_rc} "
            f"stderr={res.stderr.strip()}"
        )

    return passed, {
        "id": "positive_embedded_nul_strlit",
        "source": "adversarial/positive_embedded_nul_strlit.c",
        "passed": passed,
        "certified": certified,
        "bridge_status": bridge_status,
        "braced_skip_validation_ok": braced_skip_ok,
        "tampered_strlit_skip_rejected_global_init_mismatch": tampered_strlit_rejected,
        "tampered_ranges2_skip_rejected_global_init_mismatch": tampered_ranges2_rejected,
        "functions_validated": cert_data.get("bridge_validation", {}).get("functions_checked", 0),
        "certified_eva_functions": cert_data.get("bridge_validation", {}).get("certified_eva_functions", 0),
        "run_exit_code": run_rc,
    }


def main() -> int:
    showcase_dir = pathlib.Path(__file__).resolve().parent
    root_dir = showcase_dir.parent
    fc_certc_py = root_dir / "fc_certc" / "fc_certc.py"
    tools_dir = root_dir / "fc_certc" / "_bin"
    rocq_report = root_dir / "rocq" / "rocq_report.json"
    reports_dir = root_dir / "reports"
    certs_dir = reports_dir / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)

    showcase_results: list[dict[str, Any]] = []
    realworld_results: list[dict[str, Any]] = []
    multitu_results: list[dict[str, Any]] = []
    cross_arch_results: list[dict[str, Any]] = []
    adversarial_results: list[dict[str, Any]] = []
    all_ok = True

    prov_ok, prov_errors = verify_realworld_provenance(showcase_dir / "realworld")
    if not prov_ok:
        all_ok = False
        print(f"[FAIL] realworld/SOURCES.json provenance errors: {prov_errors}")

    by_id: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}

    with tempfile.TemporaryDirectory(prefix="certc_showcase_") as tmp_s:
        tmp = pathlib.Path(tmp_s)

        print(f"=== Running {len(SHOWCASE_MODULES)} Certified Flagship Modules (50-Core Stack) ===")
        for mod in SHOWCASE_MODULES:
            mod_passed, entry = run_certified_module(
                mod,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                certs_dir=certs_dir,
                tmp=tmp,
            )
            if not mod_passed:
                all_ok = False
            showcase_results.append(entry)
            by_id[str(mod["id"])] = (mod, entry)

        print(f"\n=== Running {len(REALWORLD_MODULES)} Real-World Open-Source C Modules ===")
        for mod in REALWORLD_MODULES:
            mod_passed, entry = run_certified_module(
                mod,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                certs_dir=certs_dir,
                tmp=tmp,
            )
            if not mod_passed:
                all_ok = False
            realworld_results.append(entry)
            by_id[str(mod["id"])] = (mod, entry)

        print(f"\n=== Running {len(MULTITU_MODULES)} Multi-TU / Multi-File C99 Projects ===")
        for mod in MULTITU_MODULES:
            mod_passed, entry = run_certified_module(
                mod,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                certs_dir=certs_dir,
                tmp=tmp,
            )
            if not mod_passed:
                all_ok = False
            multitu_results.append(entry)
            by_id[str(mod["id"])] = (mod, entry)

        print(
            f"\n=== Running 3-Architecture Embedded Matrix ({len(CROSS_ARCH_MODULE_IDS)} modules x "
            f"{len(CROSS_ARCH_TARGETS)} targets) ==="
        )
        for mid in CROSS_ARCH_MODULE_IDS:
            mod, x86_entry = by_id[mid]
            x86_digest = str(x86_entry["ccomp_digest"])
            # Record x86_64-linux baseline entry in the matrix
            cross_arch_results.append(
                {
                    "module_id": mid,
                    "target": "x86_64-linux",
                    "machdep": "gcc_x86_64",
                    "tu_count": x86_entry["tu_count"],
                    "passed": bool(x86_entry["passed"]),
                    "certified": bool(x86_entry["certified"]),
                    "pipeline_seconds": x86_entry["pipeline_seconds"],
                    "bridge_status": x86_entry["bridge_status"],
                    "compiler": "ccomp",
                    "elf_machine_expected": x86_entry["elf_machine_expected"],
                    "elf_machine_observed": x86_entry["elf_machine_observed"],
                    "elf_arch_verified": bool(x86_entry["elf_arch_verified"]),
                    "qemu_emulator": None,
                    "ccomp_exit_code": x86_entry["ccomp_exit_code"],
                    "ccomp_digest": x86_digest,
                    "ccomp_median_ms": x86_entry["ccomp_median_ms"],
                    "oracle_4way_parity_ok": bool(x86_entry["oracle_4way_parity_ok"]),
                    "x86_64_parity_ok": bool(x86_entry["oracle_4way_parity_ok"]),
                    "cross_gcc_parity_ok": bool(x86_entry["oracle_4way_parity_ok"]),
                    "cert_json": x86_entry["cert_json"],
                    "cert_html": x86_entry["cert_html"],
                    "binary_sha256": x86_entry["binary_sha256"],
                }
            )
            for target in ("aarch64-linux", "riscv64-linux"):
                c_ok, c_entry = run_cross_arch_entry(
                    mod,
                    target=target,
                    x86_ref_digest=x86_digest,
                    showcase_dir=showcase_dir,
                    fc_certc_py=fc_certc_py,
                    tools_dir=tools_dir,
                    rocq_report=rocq_report,
                    certs_dir=certs_dir,
                    tmp=tmp,
                )
                if not c_ok:
                    all_ok = False
                cross_arch_results.append(c_entry)

        print(f"\n=== Running {len(ADVERSARIAL_CASES)} Adversarial Rejection Cases ===")
        for case in ADVERSARIAL_CASES:
            case_passed, adv_entry = run_adversarial_case(
                case,
                showcase_dir=showcase_dir,
                fc_certc_py=fc_certc_py,
                tools_dir=tools_dir,
                rocq_report=rocq_report,
                tmp=tmp,
            )
            if not case_passed:
                all_ok = False
            adversarial_results.append(adv_entry)

        print("\n=== Running Positive Glue Regression Checks (tmp_user) ===")
        tmp_user_ok, tmp_user_entry = run_tmp_user_positive_check(
            showcase_dir=showcase_dir,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            tmp=tmp,
        )
        if not tmp_user_ok:
            all_ok = False

        print("\n=== Running Positive Tier B Regression Check (fnptr + struct pass/return + goto) ===")
        tier_b_pos_ok, tier_b_pos_entry = run_tier_b_positive_check(
            showcase_dir=showcase_dir,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            tmp=tmp,
        )
        if not tier_b_pos_ok:
            all_ok = False

        print("\n=== Running Positive Embedded-NUL String Literal Regression Check (token_char_map + ranges2) ===")
        embedded_nul_pos_ok, embedded_nul_pos_entry = run_embedded_nul_strlit_positive_check(
            showcase_dir=showcase_dir,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            tmp=tmp,
        )
        if not embedded_nul_pos_ok:
            all_ok = False

    total_fns = sum(int(m["functions_validated"]) for m in showcase_results)
    total_cert_eva = sum(int(m["certified_eva_functions"]) for m in showcase_results)
    rw_total_fns = sum(int(m["functions_validated"]) for m in realworld_results)
    rw_total_cert_eva = sum(int(m["certified_eva_functions"]) for m in realworld_results)
    mt_total_fns = sum(int(m["functions_validated"]) for m in multitu_results)
    mt_total_cert_eva = sum(int(m["certified_eva_functions"]) for m in multitu_results)
    ub_cases = [c for c in adversarial_results if c["category"] == "ub_gate"]
    br_cases = [c for c in adversarial_results if c["category"] == "bridge_gate"]
    mt_cases = [c for c in adversarial_results if c["category"] == "multitu_gate"]
    xa_cases = [c for c in adversarial_results if c["category"] == "cross_arch_gate"]

    report: dict[str, Any] = {
        "schema_version": "2.0",
        "framac_stack": "50-Core Verified Frama-C Stack",
        "verified_cores": 50,
        "status": "passed" if all_ok else "failed",
        "showcase_total": len(showcase_results),
        "showcase_passed": sum(1 for m in showcase_results if m["passed"]),
        "oracle_4way_parity_all_ok": all(m["oracle_4way_parity_ok"] for m in showcase_results),
        "certified_eva_summary": {
            "total_functions_validated": total_fns,
            "certified_eva_functions": total_cert_eva,
            "tcb_reduced_function_names": [
                f"{m['id']}::{e['function']}"
                for m in showcase_results
                for e in m["certified_eva_results"]
                if e.get("status") == "certified"
            ],
        },
        "realworld_provenance_verified": prov_ok,
        "realworld_total": len(realworld_results),
        "realworld_passed": sum(1 for m in realworld_results if m["passed"]),
        "realworld_oracle_4way_parity_all_ok": all(m["oracle_4way_parity_ok"] for m in realworld_results),
        "realworld_certified_eva_summary": {
            "total_functions_validated": rw_total_fns,
            "certified_eva_functions": rw_total_cert_eva,
            "tcb_reduced_function_names": [
                f"{m['id']}::{e['function']}"
                for m in realworld_results
                for e in m["certified_eva_results"]
                if e.get("status") == "certified"
            ],
        },
        "multitu_total": len(multitu_results),
        "multitu_passed": sum(1 for m in multitu_results if m["passed"]),
        "multitu_oracle_4way_parity_all_ok": all(m["oracle_4way_parity_ok"] for m in multitu_results),
        "multitu_certified_eva_summary": {
            "total_functions_validated": mt_total_fns,
            "certified_eva_functions": mt_total_cert_eva,
            "tcb_reduced_function_names": [
                f"{m['id']}::{e['function']}"
                for m in multitu_results
                for e in m["certified_eva_results"]
                if e.get("status") == "certified"
            ],
        },
        "cross_arch_targets": CROSS_ARCH_TARGETS,
        "cross_arch_module_ids": CROSS_ARCH_MODULE_IDS,
        "cross_arch_matrix_total": len(cross_arch_results),
        "cross_arch_matrix_passed": sum(1 for r in cross_arch_results if r["passed"]),
        "cross_arch_parity_all_ok": all(
            r["passed"] and r["elf_arch_verified"] and r["x86_64_parity_ok"] and r["cross_gcc_parity_ok"]
            for r in cross_arch_results
        ),
        "adversarial_total": len(adversarial_results),
        "adversarial_passed": sum(1 for c in adversarial_results if c["passed"]),
        "adversarial_ub_gate_total": len(ub_cases),
        "adversarial_ub_gate_passed": sum(1 for c in ub_cases if c["passed"]),
        "adversarial_bridge_gate_total": len(br_cases),
        "adversarial_bridge_gate_passed": sum(1 for c in br_cases if c["passed"]),
        "adversarial_multitu_gate_total": len(mt_cases),
        "adversarial_multitu_gate_passed": sum(1 for c in mt_cases if c["passed"]),
        "adversarial_cross_arch_gate_total": len(xa_cases),
        "adversarial_cross_arch_gate_passed": sum(1 for c in xa_cases if c["passed"]),
        "tmp_user_positive_check": tmp_user_entry,
        "tier_b_positive_check": tier_b_pos_entry,
        "embedded_nul_strlit_positive_check": embedded_nul_pos_entry,
        "showcase_modules": showcase_results,
        "realworld_modules": realworld_results,
        "multitu_modules": multitu_results,
        "cross_arch_matrix": cross_arch_results,
        "adversarial_cases": adversarial_results,
    }

    report_path = reports_dir / "certc_report.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nWrote {report_path} (status={report['status']})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
