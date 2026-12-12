# builtins-mem-verified (`BuiltinsMem_core`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Memory copy, fill, character search and allocation operations over the abstract memory state of the sibling memory-model stage, with arguments given as abstract addresses. Allocation operations act on a state pairing that memory with a heap environment that records the metadata of dynamically allocated bases.
>
> **Central types:** `alloc_state` (record, `2` fields, [`BuiltinsMemTypes.v`](./rocq/BuiltinsMemTypes.v)); `heap_env` (record, `10` fields, [`BuiltinsMemTypes.v`](./rocq/BuiltinsMemTypes.v)); `str_search_kind` (record, `5` fields, [`BuiltinsMemTypes.v`](./rocq/BuiltinsMemTypes.v)); `model` (inductive type, `3` constructors, [`ModelTypes.v`](../model-verified/rocq/ModelTypes.v)).
>
> **Limits of the model:**
>
> - Builtin arguments are abstract addresses already evaluated; call syntax and argument expressions are not modelled. (`api_builtin_memcpy` in [`BuiltinsMemApi.v`](./rocq/BuiltinsMemApi.v))
> - The call stack of an allocation site is one integer supplied by the caller. (`api_builtin_malloc` in [`BuiltinsMemApi.v`](./rocq/BuiltinsMemApi.v))
> - Alignment of a base is a function field of the heap environment. (`heap_env` in [`BuiltinsMemTypes.v`](./rocq/BuiltinsMemTypes.v))
> - String and allocation results report alarms as one boolean flag; alarm kinds are not distinguished. (`str_builtin_res` in [`BuiltinsMemTypes.v`](./rocq/BuiltinsMemTypes.v))
>
> **Operations:** `49` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `6` class A1, `1` class B, `41` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal verification in Rocq 9.2 (Track B) of Frama-C `34.0~beta` Eva's Cvalue memory, string, and dynamic-allocation builtins:

- `builtins_memory.ml` (659 LoC): `memcpy`, `memmove`, `memset`, `Frama_C_is_base_aligned`, `Frama_C_offset`, `Frama_C_interval_split`, `Frama_C_ungarble`.
- `builtins_string.ml` (441 LoC): `strlen`, `strnlen`, `memchr`, `rawmemchr`, `strchr`, `wcslen`, `wcschr`, `wmemchr` (plus `memchr_off` and `wmemchr_off`).
- `builtins_malloc.ml` (927 LoC): `malloc`, `calloc`, `free`, `realloc`, `reallocarray`, `__fc_vla_alloc`, `__fc_vla_free`, `alloca`, `free_automatic_bases`, `Frama_C_check_leak`.

Composes read-only on top of five verified sibling theories: `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`. See the architecture plan in [PLAN_BUILTINS_MEM_VERIFIED.md](../docs/PLAN_BUILTINS_MEM_VERIFIED.md) and the full trust boundary audit in [TCB_AUDIT.md](./TCB_AUDIT.md).

## Verification Summary

Metrics from [rocq_report.json](./rocq/rocq_report.json) (clean offline Track B build in `builtins-mem-rocq:local`):

- **Rocq / OCaml stack:** Rocq 9.2.0, `rocq-stdlib 9.2.0`, `coq-flocq 4.2.2`, `coq-compcert 3.18`, OCaml `5.5.2`, `zarith 1.14`.
- **Proof corpus:** `14,287` LoC across 8 `.v` files; `148` top-level `Theorem`s + `273` `Lemma`s = `421` proved statements (+ `12` CompCert bridge `Corollary` statements = `433` total).
- **Zero proof holes / zero custom axioms:** `0` `Admitted`, `148/148` theorems `Closed under the global context` (`0` `Stdlib.Reals` axioms in the audited theorem set, `0` unexpected axioms).
- **Extracted OCaml (`BUILTINS_MEM_CORE`):** `48` exported `api_*` operations in [builtins_mem_core_rocq.ml](./rocq/extracted/builtins_mem_core_rocq.ml) (`5,292` LoC) and [builtins_mem_core_rocq.mli](./rocq/extracted/builtins_mem_core_rocq.mli) (`1,266` LoC), plus byte-identical [zarith_shim.ml](./rocq/zarith_shim.ml) (`121` LoC); `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable references.
- **CompCert 3.18 semantics bridge:** [BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v) imports upstream `coq-compcert.3.18` directly (zero manual mirrors) and proves `43` theorems + `33` lemmas (+ `12` corollaries) over `Mem.alloc`, `Mem.free`, `Mem.loadbytes`, `Mem.perm`, `Mem.storebytes`, and `Mem.valid_access` for both `big_endian` and `little_endian`.
- **Differential testing & Part E extraction check:** [diff_report.json](./diff/diff_report.json) passes end-to-end (`passed: true`): 6-way bit-identical C99 oracle (`13,968` trace lines, `gcc`/`clang` at `-O0`/`-O2` + 2x ASan/UBSan clean), `3,120` Frama-C OCaml plugin checks (`7` soundness failures, `0` unexplained), `24` random C CLI programs (`4` soundness failures, all `#49`), `8/8` live reproducers, and Part E on extracted `builtins_mem_core_rocq.{ml,mli}` exercising `48/48` `api_*` operations with `10,618` checks (`10,141` C99 oracle replay checks across `9,559` records), `8/8` regression witnesses fixed, `0` soundness failures, and `0` crashes.

## Confirmed Live Frama-C 34.0~beta Defects

All 8 defects below were confirmed live against Frama-C `34.0~beta` (`framac-analysis:latest`), filed on `Harvester57/Frama-C-verification` (`#49`..`#56`), reproduced by [run_live_reproducers.sh](./diff/live/run_live_reproducers.sh), and machine-refuted with verified-fix theorems in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v):

| Defect ID | GitHub Issue | Class | Upstream Location | Witness ID | Root Cause Summary |
| --- | --- | --- | --- | --- | --- |
| `BMEM-01` | `#49` | Soundness | `builtins_memory.ml:290-296` | `bug_memset_imprecise_extra_oob_bottom` | `frama_c_memset_imprecise` lacks `Model.is_reachable` guard on out-of-bounds `[size_min..size_max-1]` tail, collapsing valid `n = size_min` paths to `Bottom` / dead code. |
| `BMEM-02` | `#50` | Crash | `builtins_memory.ml:584-585` | `bug_is_base_aligned_div_by_zero` | `is_aligned_by` computes `Z.erem (alignof base) alignment` without guarding `alignment > 0`, raising uncaught `Division_by_zero` (exit 125). |
| `BMEM-03` | `#51` | Soundness | `builtins_string.ml:66-68` | `bug_string_read_exact_char_truncate` | `read_exact_char` truncates `offset <= max(from)` via `Rle` instead of rounding up to the first matching offset `>= max(from)`, dropping valid pointers and lengths in `strlen`/`strnlen`/`strchr`/`memchr`. |
| `BMEM-04` | `#52` | Soundness | `builtins_string.ml:298` | `bug_string_return_pointer_null_overwrite` | `return_pointer` uses `Cvalue.V.add Base.null Ival.zero` (strong overwrite) instead of `Cvalue.V.join`, erasing valid `-absolute-valid-range` matches on `Base.null`. |
| `BMEM-05` | `#53` | Crash | `builtins_string.ml:302-305,382-383` | `bug_string_return_top_crash` | `return_top ~length:false` calls `Cvalue.V.fold_bases` on `Cvalue.V.top` inside the `Error_Top` handler, re-raising uncaught `Abstract_interp.Error_Top`. |
| `BMEM-06` | `#54` | Soundness | `builtins_malloc.ml:665` | `bug_vla_free_strong_on_weak_base` | `frama_c_vla_free` ignores `_card_to_remove` and unconditionally calls `free_aux ~strong:true`, strongly freeing weak VLA bases and corrupting live outer VLAs under `-eva-alloc-builtin imprecise`. |
| `BMEM-07` | `#55` | Soundness | `builtins_malloc.ml:806-810` | `bug_realloc_imprecise_loses_data` | `realloc_imprecise_weakest` ignores `_bases` and allocates only `UNINITIALIZED` without copying prior bytes, turning valid post-`realloc` reads into dead code. |
| `BMEM-08` | `#56` | Crash + Soundness | `builtins_malloc.ml:502-503` | `bug_calloc_reallocarray_off_by_one_max_bytes` | `zero_to_max_bytes` uses `Bit_utils.max_byte_size ()` (`SIZE_MAX + 1`) instead of `SIZE_MAX`, crashing with `Cil.Not_representable` on 64-bit and missing overflow on 32-bit / `imprecise`. |

## Module Layout

- [docker/Dockerfile.rocq](./docker/Dockerfile.rocq): Track B Docker image (`builtins-mem-rocq:local`), sharing byte-identical `RUN` layers before `LABEL` with sibling domains.
- [rocq/BuiltinsMemTypes.v](./rocq/BuiltinsMemTypes.v): Frozen types, total `ival_in` / `addr_bits` helpers, dynamic heap environment, and concrete semantics.
- [rocq/BuiltinsMemory.v](./rocq/BuiltinsMemory.v): Verified `memcpy`, `memmove`, `memset`, `Frama_C_is_base_aligned`, `Frama_C_offset`, `Frama_C_interval_split`, `Frama_C_ungarble`.
- [rocq/BuiltinsString.v](./rocq/BuiltinsString.v): Verified generic character search engine and all 8 (+2) byte/wide string builtins.
- [rocq/BuiltinsMalloc.v](./rocq/BuiltinsMalloc.v): Verified dynamic heap allocator (`Fresh`, `FreshWeak`, `ByStack`, `Imprecise`), `malloc`, `calloc`, `free`, `vla_alloc`, `vla_free`, `alloca`, `free_automatic_bases`, `realloc`, `reallocarray`, `check_leak`.
- [rocq/BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v): Direct upstream `coq-compcert 3.18` C99 semantics bridge.
- [rocq/BuiltinsMemApi.v](./rocq/BuiltinsMemApi.v): Flat 48-operation OCaml extraction facade (`BUILTINS_MEM_CORE`).
- [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v): Machine-checked refutations and verified-fix theorems for `#49`..`#56`.
- [rocq/Extract.v](./rocq/Extract.v) and [rocq/verify.sh](./rocq/verify.sh): 6-gate offline verification and extraction driver writing [rocq/rocq_report.json](./rocq/rocq_report.json).
- [diff/c99_builtins_mem_oracle.c](./diff/c99_builtins_mem_oracle.c), [diff/diff_probe.ml](./diff/diff_probe.ml), [diff/part_e_rocq.ml](./diff/part_e_rocq.ml), [diff/run_diff.sh](./diff/run_diff.sh), [diff/live/](./diff/live/): 6-way C99 oracle (`gcc`/`clang` at `-O0`/`-O2` + ASan/UBSan), Frama-C plugin differential probe, CLI differential fuzzer, live defect reproducers, and Part E verification against extracted OCaml producing [diff/diff_report.json](./diff/diff_report.json).
- [tests/test_builtins_mem_verified.py](./tests/test_builtins_mem_verified.py): Host unit tests and offline Docker integration checks.

## Running Verification

Run the 6-gate Rocq verification offline (never using `-v` bind mounts on OneDrive):

```powershell
docker build -f builtins-mem-verified/docker/Dockerfile.rocq -t builtins-mem-rocq:local builtins-mem-verified/docker
```

Run host tests and linters:

```powershell
pytest builtins-mem-verified/tests/test_builtins_mem_verified.py
ruff check builtins-mem-verified/tests/test_builtins_mem_verified.py
ruff format --check builtins-mem-verified/tests/test_builtins_mem_verified.py
mypy builtins-mem-verified/tests/test_builtins_mem_verified.py
```
