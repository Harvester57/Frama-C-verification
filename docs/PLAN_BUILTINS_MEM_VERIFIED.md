# Verification Plan: BuiltinsMem_core (Eva Cvalue Memory, String, and Dynamic Allocation Builtins)

## 1. Scope and Upstream Target

Target: Frama-C `34.0~beta` (`framac-analysis:latest`), Eva Cvalue domain builtins under `/home/opam/.opam/5.5/lib/frama-c-eva/core/domains/cvalue/`:

- `builtins_memory.ml` (659 LoC): `memcpy`, `memmove`, `memset` (precise and imprecise paths), `Frama_C_is_base_aligned`, `Frama_C_offset`, `Frama_C_interval_split`, `Frama_C_ungarble`.
- `builtins_string.ml` (441 LoC): generic search engine (`read_one_char`, `read_exact_char`, `check_limit`, `search_offsetmap_range`, `fold_offsm`, `search_offsm`, `do_search`) instantiated for `strlen`, `strnlen`, `memchr`, `rawmemchr`, `strchr`, `wcslen`, `wcschr`, `wmemchr`.
- `builtins_malloc.ml` (927 LoC): dynamic allocation state and heap bases (`alloc_fresh`, `alloc_by_stack`, `alloc_weakest_base`, `-eva-alloc-builtin`, `-eva-mlevel`, `-eva-alloc-returns-null`), `malloc`, `calloc`, `free`, `realloc`, `reallocarray`, `__fc_vla_alloc`, `__fc_vla_free`, `alloca`, `free_automatic_bases`, `Frama_C_check_leak`.

## 2. Theory Composition (Read-Only Sibling Dependencies)

`BuiltinsMemVerified` composes read-only on top of five verified sibling theories:

- `IvalVerified` ([ival-verified/rocq](../ival-verified/rocq))
- `FvalVerified` ([fval-verified/rocq](../fval-verified/rocq))
- `OffsetmapVerified` ([offsetmap-verified/rocq](../offsetmap-verified/rocq))
- `CvalueVerified` ([cvalue-verified/rocq](../cvalue-verified/rocq))
- `ModelVerified` ([model-verified/rocq](../model-verified/rocq): `ModelTypes`, `MemoryZone`, `LocationsSpec`, `LmapModel`, `ModelCompCertBridge`)

Unified Track B verification stack: `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`, built in [Dockerfile.rocq](../builtins-mem-verified/docker/Dockerfile.rocq) as `builtins-mem-rocq:local`.

## 3. Rocq Module Architecture

All files under [builtins-mem-verified/rocq/](../builtins-mem-verified/rocq/):

1. [BuiltinsMemTypes.v](../builtins-mem-verified/rocq/BuiltinsMemTypes.v) (frozen foundation):
   - Total `ival_in` and `addr_bits` helper operations (`ival_range`, `ival_add`, `ival_sub`, `ival_mul`, `ival_scale`, `ival_scale_div`, `ival_join`, `ival_narrow`, `ival_backward_*`, `ival_cast_int_to_int`, `ab_shift`, `ab_join`, `ab_project_ival`, `ab_inject_ival`) with WF and soundness lemmas.
   - Non-dependent result and heap-environment records (`mem_builtin_res`, `str_search_kind`, `str_search_res`, `str_builtin_res`, `alloc_region`, `alloc_mode`, `alloc_meta`, `heap_env`, `alloc_state`, `alloc_outcome`, `alloc_builtin_res`, `freeable_truth`).
   - Concrete semantics definitions (`cs_memcpy_bytes`, `cs_memset_bytes`, `concrete_char_scan`, `cheap_state`, `gamma_alloc_state`).
2. [BuiltinsMemory.v](../builtins-mem-verified/rocq/BuiltinsMemory.v):
   - Verified `memcpy` / `memmove` (exact minimum prefix + remaining imprecise range, overlapping and multi-base soundness, 0-byte preservation, garbled-mix safety).
   - Verified `memset` (endian-safe `(unsigned char)c` byte truncation `c mod 256`, exact prefix + guarded imprecise tail preserving reachability when `size_min` is valid, sure-zone weak-base guard, byte-order independence).
   - Verified `Frama_C_is_base_aligned` (guarded against `alignment <= 0`), `Frama_C_offset`, `Frama_C_interval_split`, `Frama_C_ungarble`.
3. [BuiltinsString.v](../builtins-mem-verified/rocq/BuiltinsString.v):
   - Verified character search engine with corrected `read_exact_char` (rounding UP to the next offset `>= max_from` rather than down via `Rle`), total `return_top` handling `ABTop`, limit checking (`strnlen`, `memchr`, `wmemchr`), NUL stopping (`strchr`, `wcschr`), wide-character width/signedness, and soundness theorems for all 8 C/wide string builtins (`strlen`, `strnlen`, `memchr`, `rawmemchr`, `strchr`, `wcslen`, `wcschr`, `wmemchr`).
4. [BuiltinsMalloc.v](../builtins-mem-verified/rocq/BuiltinsMalloc.v):
   - Verified dynamic heap state with strong/weak bases, variable validity widening, escaping/dangling address marking across all live bases, and allocation modes (`Fresh`, `FreshWeak`, `ByStack`, `Imprecise`).
   - Soundness theorems for `malloc`, `calloc` (exact `Z` multiplication overflow check + zero initialization), `free` (strong vs weak base safety, `NULL` no-op, total garbled-mix handling), `vla_free`/`free_automatic_bases` (weak-base safe!), `realloc` (shrinking/growing prefix preservation, `NULL` and size-0 cases, copying in `Imprecise` mode, dangling old pointers), `reallocarray` (overflow check + narrowing), and `check_leak`.
5. [BuiltinsCompCertBridge.v](../builtins-mem-verified/rocq/BuiltinsCompCertBridge.v):
   - Direct imports of upstream `coq-compcert.3.18` (`compcert.lib.Integers`, `compcert.common.{Values,Memdata,Memory}`) with zero manual mirrors.
   - End-to-end simulation theorems connecting `memcpy`/`memmove`/`memset` to `Mem.loadbytes`/`Mem.storebytes`, byte scans (`strlen`/`strnlen`/`memchr`/`strchr`) to `Mem.loadbytes`, and `malloc`/`calloc`/`free`/`realloc` to `Mem.alloc`/`Mem.free` and dangling-pointer soundness.
6. [BuiltinsMemApi.v](../builtins-mem-verified/rocq/BuiltinsMemApi.v):
   - Clean, non-dependent `api_*` extraction facade (`BUILTINS_MEM_CORE`) with single-source-of-truth `api_exported_ops`.
7. [NegativeWitnesses.v](../builtins-mem-verified/rocq/NegativeWitnesses.v):
   - Machine-checked refutations (`refute_buggy_*`) and verified-fix theorems (`fixed_*_satisfies_spec`) for every confirmed upstream Frama-C `34.0~beta` defect.
8. [Extract.v](../builtins-mem-verified/rocq/Extract.v) and [verify.sh](../builtins-mem-verified/rocq/verify.sh):
   - 6-gate offline verification producing [rocq_report.json](../builtins-mem-verified/rocq/rocq_report.json) and extracted `builtins_mem_core_rocq.{ml,mli}`.

## 4. Live Bug Hunt & 4-Way Differential Testing

Under [builtins-mem-verified/diff/](../builtins-mem-verified/diff/):

- Live Frama-C `34.0~beta` bug hunt comparing builtins enabled (`-eva -eva-builtins-auto`) vs disabled (`-eva -eva-no-builtins-auto`), across endiannesses (little-endian `x86_64` and big-endian `ppc_32`), and across `-eva-alloc-builtin {fresh,by_stack,imprecise}` and `-eva-mlevel`.
- 4-way C99 oracle [c99_builtins_mem_oracle.c](../builtins-mem-verified/diff/c99_builtins_mem_oracle.c) compiled with `gcc`/`clang` at `-O0`/`-O2` (`-std=c99 -Wall -Wextra -Werror`) and ASan+UBSan clean.
- OCaml differential harness [diff_probe.ml](../builtins-mem-verified/diff/diff_probe.ml) and [run_diff.sh](../builtins-mem-verified/diff/run_diff.sh) including Part E against extracted `builtins_mem_core_rocq.{ml,mli}`.
- Confirmed upstream defects are immediately tracked as GitHub issues on `Harvester57/Frama-C-verification`.

## 5. Quality, Documentation, and Test Gates

- [README.md](../builtins-mem-verified/README.md) and [TCB_AUDIT.md](../builtins-mem-verified/TCB_AUDIT.md).
- [test_builtins_mem_verified.py](../builtins-mem-verified/tests/test_builtins_mem_verified.py) passing `pytest`, `ruff check`, `ruff format --check`, and `mypy`.
- Strict zero edits outside `builtins-mem-verified/` and `docs/PLAN_BUILTINS_MEM_VERIFIED.md`.
