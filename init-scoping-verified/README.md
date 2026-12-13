# Formally Verified `InitScoping_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 + Live Frama-C 34.0~beta)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract memory state as a list of blocks, each with a size, a default cell and per-byte cells, plus call frames and a set of clobbered bases. Operations build the initial state from global declarations with typed initializer trees, and enter and leave blocks and calls.
>
> **Central types:** `init_state` (record, `5` fields, [`InitScopingTypes.v`](./rocq/InitScopingTypes.v)); `block_mem` (record, `7` fields, [`InitScopingTypes.v`](./rocq/InitScopingTypes.v)); `glob_decl` (record, `9` fields, [`InitScopingTypes.v`](./rocq/InitScopingTypes.v)); `c_init` (inductive type, `9` constructors, [`InitScopingTypes.v`](./rocq/InitScopingTypes.v)).
>
> **Limits of the model:**
>
> - An initializer is a tree of evaluated items: zero, padding, integer, bitfield, pointer to a base, string bytes, compound, union or opaque cell; initializer expressions are not modelled. (`c_init` in [`InitScopingTypes.v`](./rocq/InitScopingTypes.v))
> - Block contents are a default cell and a list from byte offset to abstract cell. (`block_mem` in [`InitScopingTypes.v`](./rocq/InitScopingTypes.v))
> - Entering a block or a call takes a list of sizes and, for a call, a function identifier; statements and function bodies are not modelled. (`api_enter_block` in [`InitScopingApi.v`](./rocq/InitScopingApi.v))
> - Write operations store an abstract cell at a byte offset or over a byte range, or copy a byte range between bases. (`api_write_byte_strong` in [`InitScopingApi.v`](./rocq/InitScopingApi.v))
>
> **Operations:** `44` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `3` class A1, `10` class B, `25` class C; `6` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `8` of the operations that analyses call received the same arguments in every counted call. Analyses also call `3` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype covering Frama-C `34.0~beta` Eva's program initialization (`engine/initialization.ml`), Cvalue-level abstract initialization (`domains/cvalue/cvalue_init.ml`), and escaping-local scoping / `clobbered_set` tracking (`domains/cvalue/locals_scoping.ml` and scoping/call paths of `domains/cvalue/cvalue_domain.ml`).

The theory `InitScopingVerified` is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero axioms of its own**, composed read-only over the five sibling theories ([`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md), [`Cvalue_core`](../cvalue-verified/README.md), [`Model_core`](../model-verified/README.md)), and proved sound against upstream **CompCert `3.18`** (`Globalenvs.Genv.init_mem`, `Memory.Mem.{alloc,store,storebytes,loadbytes,free,free_list}`, `Memdata`, `Ctypes`, `Clight`, `ClightBigstep`) with zero manual CompCert mirrors. It is extracted to native **OCaml 5.5.2** using the three byte-identical audited shims from [`../fval-verified/rocq/`](../fval-verified/README.md), and validated offline against a 4-way `gcc`/`clang` (`-O2`/`-O0`) + ASan/UBSan C99 oracle and live **Frama-C 34.0~beta** Eva (default, `-lib-entry`, and Big-Endian `-machdep ppc_32`).

The audit uncovered **`6` live Frama-C defects** (`5` soundness bugs and `1` crash) on Frama-C `34.0~beta`, each reproduced live, tracked on GitHub (`#62` to `#67`), formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), and verified sound in the extracted `InitScoping_core`.

---

## File Index

- **Verification image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`init-scoping-rocq:local`; layers before `LABEL` byte-identical to [`../rich-engine-verified/docker/Dockerfile.rocq`](../rich-engine-verified/docker/Dockerfile.rocq) for Docker layer-cache sharing)
- **Rocq formalization and proofs** (`6,564` LoC in eight files, `237` proved statements = `109` Theorems + `128` Lemmas; exact figures in [`./rocq/rocq_report.json`](./rocq/rocq_report.json), generated by [`./rocq/verify.sh`](./rocq/verify.sh) and pinned by the host tests):
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `InitScopingVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified`
  - [`./rocq/InitScopingTypes.v`](./rocq/InitScopingTypes.v): global/formal/initializer ASTs, endianness (`ic_le`), padding and special-float modes, `V_Or_Uninitialized` abstract cells, block memories, call frames, `clobbered_set`, and concretization relations (`1,170` LoC, `14` Theorems, `40` Lemmas)
  - [`./rocq/GlobalInit.v`](./rocq/GlobalInit.v): global and compound initialization (LE/BE byte encoding, zero-fill, padding modes, structs/unions/arrays, bitfields, string literals, `const`/`volatile` overlay including non-first union members) (`923` LoC, `20` Theorems, `16` Lemmas)
  - [`./rocq/LibEntryInit.v`](./rocq/LibEntryInit.v): `-lib-entry` abstract global and formal argument construction (`-eva-context-depth`, `-eva-context-width`, `-eva-context-valid-pointers`, special-float modes `SFAll`/`SFNoNan`/`SFFinite`, non-aliasing bases, sound `const` union and `fc_mutable` handling) (`859` LoC, `16` Theorems, `11` Lemmas)
  - [`./rocq/LocalsScoping.v`](./rocq/LocalsScoping.v): `enter_block_scope`, `leave_block_scope`, `unwind_blocks`, `enter_call_frame`, `leave_call_frame`, `remember_bases_with_locals`, strong/weak/memset/copy byte writes, `top_addresses_of_locals`, and `finalize_recursive_call` copy-base reversion (`1,194` LoC, `10` Theorems, `13` Lemmas)
  - [`./rocq/InitScopingApi.v`](./rocq/InitScopingApi.v): non-dependent `INIT_SCOPING_CORE` OCaml-facing interface (`init_scoping_exported_ops := 43`) (`213` LoC, `4` Theorems, `0` Lemmas)
  - [`./rocq/InitScopingCompCertBridge.v`](./rocq/InitScopingCompCertBridge.v): direct soundness bridge against upstream `coq-compcert.3.18` covering LE/BE byte stores, `Genv.init_mem` / `Genv.store_init_data_list`, `-lib-entry` states, `Clight.alloc_variables` / `Mem.alloc`, `Mem.free_list` / `ClightBigstep.eval_funcall`, and the `clobbered_set` sound-cover invariant (`1,471` LoC, `28` Theorems, `48` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): `6` pairs of `refute_buggy_*` / `fixed_*` theorems (1-for-1 with the `6` live Frama-C defects `#62`-`#67`) plus `5` `trap_*` design-trap theorems (`341` LoC, `17` Theorems, `0` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v): one-per-line `Print Assumptions` audit on every `Theorem` (`109`/`109`) and OCaml extraction directives (`393` LoC)
- **Shims, extracted OCaml, and verification driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c): byte-identical to [`../fval-verified/rocq/`](../fval-verified/README.md)
  - [`./rocq/extracted/init_scoping_core_rocq.ml`](./rocq/extracted/init_scoping_core_rocq.ml) (`2,843` LoC), [`./rocq/extracted/init_scoping_core_rocq.mli`](./rocq/extracted/init_scoping_core_rocq.mli) (`706` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (6 gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential harness and C99 oracle:** [`./diff/c99_init_scoping_oracle.c`](./diff/c99_init_scoping_oracle.c) (`38` programs), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/part_e_rocq.ml`](./diff/part_e_rocq.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted computing base audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host and Docker test suite:** [`./tests/test_init_scoping_verified.py`](./tests/test_init_scoping_verified.py)
- **Architecture and verification plan:** [`../docs/PLAN_INIT_SCOPING_VERIFIED.md`](../docs/PLAN_INIT_SCOPING_VERIFIED.md)
- **Reference Frama-C container:** `framac-analysis:latest` (Frama-C `34.0~beta (Selenium)`, OCaml `5.5.2`)

---

## Scope (`INIT_SCOPING_CORE`, 43 Exported Operations)

- **Configuration and cell constructors (11):** `api_default_cfg`, `api_empty_state`, `api_encode_int_bytes`, `api_cell_byte`, `api_cell_zero`, `api_cell_uninit`, `api_cell_top_byte`, `api_cell_ptr`, `api_cell_garbled`, `api_bs_singleton`, `api_bs_of_list`
- **Global and `-lib-entry` initialization (8):** `api_init_global`, `api_init_program`, `api_lib_entry_global`, `api_lib_entry_program`, `api_lib_entry_float64`, `api_lib_entry_float32`, `api_float64_allows_nan`, `api_float64_allows_inf`
- **Local scoping, writes, and recursion (12):** `api_enter_block`, `api_leave_block`, `api_unwind_blocks`, `api_enter_call`, `api_leave_call`, `api_write_byte_strong`, `api_write_byte_weak`, `api_write_range_strong`, `api_memset_bytes`, `api_copy_bytes`, `api_top_addresses_of_locals`, `api_finalize_recursive_call`
- **State and cell observables (12):** `api_read_byte`, `api_read_raw`, `api_is_bottom`, `api_block_is_live`, `api_block_is_readonly`, `api_block_is_volatile`, `api_is_clobbered`, `api_cell_is_init`, `api_cell_is_escaping`, `api_cell_mentions_base`, `api_cell_singleton_byte`, `api_cell_is_top_byte`

---

## Summary of Verified Results

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 proof suite** | PASS | `109` Theorems and `128` Lemmas, `237` proved statements, `6,564` LoC; isolated dune build (`0` warnings) of the five sibling theories and `InitScopingVerified`; **`0` `Admitted`**, **`0` own axioms** |
| **`Print Assumptions` audit** | PASS | `109`/`109` Theorems audited: `103` `Closed under the global context`, `5` `Stdlib.Reals`-only (`Genv.init_mem` theorems), `1` `Stdlib.Reals` + CompCert `Events` parameters (`compcert_eval_funcall_internal_alloc_free`), `0` unexpected axioms |
| **Extraction and OCaml 5.5.2 build** | PASS | **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; fresh extraction byte-identical to committed `.ml`/`.mli`; `43`/`43` exported ops checked |
| **Part A: Default Eva vs 4-way C99 oracle** | PASS | `38` oracle programs (`gcc -O2/-O0`, `clang -O2/-O0`, `-std=c99 -Wall -Wextra -Werror`, `ubsan+asan`), `197` concrete oracle results (`0` misses) + `5`/`5` escaping-local dangling checks |
| **Part B: Live Eva `-lib-entry`** | PASS | `18`/`18` cases covering `-lib-entry`, `-eva-context-depth`, `-eva-context-width`, `-eva-context-valid-pointers`, `const`/`volatile`, `void*`/function pointers, and global padding modes |
| **Part C: Endianness and seeded snippets** | PASS | `8` LE (`x86_64`) + BE (`-machdep ppc_32`) programs (`78` checks, `0` misses) + `60` seeded snippets (`seed=42`, `996` snippet results, `0` misses) |
| **Part D: Confirmed Frama-C 34.0~beta defects** | 6 FOUND | `6` live Frama-C defects (`5` soundness, `1` crash; `#62` to `#67`), all reproduced live, formally refuted in Rocq, and sound in `InitScoping_core` |
| **Part E: Extracted OCaml core** | PASS | `193` Part E checks (`92` against the C99 oracle, `43`/`43` exported API ops exercised, `6`/`6` live defect witnesses sound, `0` failures) |

---

## Confirmed Frama-C 34.0~beta Defects (`6` Live Bugs)

Every defect below was reproduced live on `framac-analysis:latest` (`34.0~beta`), cross-checked against `gcc`/`clang` (`-O0`/`-O2` + ASan/UBSan) and the C99 standard, tracked in GitHub issues `#62` to `#67`, formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), and regression-checked in [`./diff/diff_report.json`](./diff/diff_report.json):

| Defect ID | `bug_id` | Issue | Category | Upstream Location | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `INIT-01` | `bug_union_volatile_init` | [#62](https://github.com/Harvester57/Frama-C-verification/issues/62) | Soundness | `plugins/eva/src/engine/initialization.ml:206-210,234` | `Cil.makeZeroInit` only emits an initializer for a union's first named field, skipping `volatile` members in non-first positions and initializing `u.i` to `{0}` instead of `Top`. |
| `INIT-02` | `bug_lib_entry_union_const_overwrite` | [#63](https://github.com/Harvester57/Frama-C-verification/issues/63) | Soundness | `plugins/eva/src/engine/initialization.ml:249-270,296-308` | Under `-lib-entry`, `apply_cil_const_initializer` overwrites a `const` union member over an overlapping mutable member, falsely proving `u.b == 42` valid. |
| `INIT-03` | `bug_lib_entry_fc_mutable_strinit_crash` | [#64](https://github.com/Harvester57/Frama-C-verification/issues/64) | Crash | `plugins/eva/src/engine/initialization.ml:301-305,371-374` | Under `-lib-entry`, a `const` char array with `fc_mutable` element type enters `initialize_var_lib_entry` with `is_const = true` and `StrInit`, aborting with `Self.fatal` (exit code `4`). |
| `INIT-04` | `bug_cvalue_init_float_ignores_special_float` | [#65](https://github.com/Harvester57/Frama-C-verification/issues/65) | Soundness | `plugins/eva/src/domains/cvalue/cvalue_init.ml:108-112` | `initialize_var_using_type` hardcodes `Fval.top_finite`, ignoring `-warn-special-float none` and `-warn-special-float nan` on `-lib-entry` float globals and `main` float formals. |
| `INIT-05` | `bug_recursion_clob_base_rename` | [#66](https://github.com/Harvester57/Frama-C-verification/issues/66) | Soundness | `plugins/eva/src/domains/cvalue/cvalue_domain.ml:179-196` | `finalize_recursive_call` / `finalize_call` fail to revert recursive copy bases (`\copy<p>[1] -> p`) in `post_clob`/`clob` before `replace_base`, causing false `NON TERMINATING` on direct recursion and missed `\dangling` marking on mutual recursion. |
| `INIT-06` | `bug_memset_drops_clobbered_locals` | [#67](https://github.com/Harvester57/Frama-C-verification/issues/67) | Soundness | `plugins/eva/src/domains/cvalue/builtins_memory.ml:572` | `frama_c_memset` writes garbled-mix local addresses into `dst` while hardcoding `c_clobbered = Base.SetLattice.bottom`, so `leave_scope` misses `ESCAPINGADDR` and falsely proves `!\dangling` valid. |

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) also proves `5` closed design-trap theorems (`trap_union_padding`, `trap_const_volatile_fold`, `trap_weak_write_clob_miss`, `trap_recursive_frame_aliasing`, `trap_be_le_byte_order`).

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (zero `-v` bind mounts).

### 1. Replay the 6-Gate Offline Rocq Verification

```powershell
$stage = Join-Path $env:TEMP "init-scoping-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse init-scoping-verified "$stage/init-scoping-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue", "model") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash init-scoping-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/init-scoping-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

### 2. Replay the 5-Part Differential Suite Offline

```powershell
$cid = docker create --network=none -e DIFF_OUT=/tmp/diff_report.json -e DIFF_SEED=42 `
  framac-analysis:latest "bash /tmp/work/init-scoping-verified/diff/run_diff.sh"
try {
  docker cp init-scoping-verified "${cid}:/tmp/work/init-scoping-verified"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters, and Type Checks

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest init-scoping-verified/tests
python -m ruff check init-scoping-verified/tests
python -m ruff format --check init-scoping-verified/tests
python -m mypy init-scoping-verified/tests
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete axiom partition, CompCert 3.18 bridge boundary, shim audit, and differential probe review.
