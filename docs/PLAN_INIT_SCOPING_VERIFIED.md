# Architecture & Verification Plan: Formally Verified `InitScoping_core` (`init-scoping-verified/`)

> **Status: COMPLETED (Shipped in [`../init-scoping-verified/`](../init-scoping-verified/README.md))**
>
> All phases below have been implemented, formally proved in Rocq `9.2.0` against upstream `coq-compcert.3.18`, extracted to OCaml `5.5.2`, and validated offline against live Frama-C `34.0~beta` Eva and a 4-way `gcc`/`clang` + ASan/UBSan C99 oracle. See [`../init-scoping-verified/README.md`](../init-scoping-verified/README.md) and [`../init-scoping-verified/TCB_AUDIT.md`](../init-scoping-verified/TCB_AUDIT.md) for the authoritative shipped metrics and TCB audit.

---

## 0. Goal

Formally verify Frama-C `34.0~beta` Eva's program initialization, `-lib-entry` abstract entry-state construction, and escaping-local scoping (`InitScoping_core` in [`../init-scoping-verified/`](../init-scoping-verified/README.md)), targeting four upstream OCaml modules inside `framac-analysis:latest` (`/home/opam/.opam/5.5/lib/frama-c-eva/core/`):

1. `engine/initialization.ml` (`467` LoC): global initialization, `const`/`volatile`/zero-initialization, compound struct/union/array initializers, bitfields, padding bytes, `-lib-entry` globals and formals, and `main` entry state construction.
2. `domains/cvalue/cvalue_init.ml` (`335` LoC): Cvalue-level `initialize_variable`, padding/uninitialized byte representation, `-eva-context-depth`, `-eva-context-width`, `-eva-context-valid-pointers`, and pointer graph generation.
3. `domains/cvalue/locals_scoping.ml` (`150` LoC) and scoping/call paths of `domains/cvalue/cvalue_domain.ml` (`466` LoC): `enter_scope`, `leave_scope`, `remember_bases_with_locals`, `top_addresses_of_locals`, `ESCAPINGADDR` marking, and recursive call local-variable scoping.

---

## 1. Architecture (`init-scoping-verified/`)

### 1.1 Stack and Read-Only Composition

- **Track B unified stack:** [`../init-scoping-verified/docker/Dockerfile.rocq`](../init-scoping-verified/docker/Dockerfile.rocq) shares byte-identical pre-`LABEL` layers with [`../rich-engine-verified/docker/Dockerfile.rocq`](../rich-engine-verified/docker/Dockerfile.rocq) (`rocq-core.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`).
- **Sibling composition:** [`../init-scoping-verified/rocq/dune`](../init-scoping-verified/rocq/dune) defines theory `InitScopingVerified` composing read-only over `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified` with zero edits to any sibling directory.
- **Byte-identical shims:** `zarith_shim.ml`, `float_shim.ml`, and `float_shim_stubs.c` are copied byte-for-byte from [`../fval-verified/rocq/`](../fval-verified/README.md).

### 1.2 Proof Modules

1. [`../init-scoping-verified/rocq/InitScopingTypes.v`](../init-scoping-verified/rocq/InitScopingTypes.v): `base_id := CvalTypes.base_id`, `abs_cell := CvalOffsetmapBridge.cval_or_uninit`, `block_mem`, `call_frame`, `init_state` (including `st_clob : base_set`), `init_cfg` (`ic_le`, `ic_ptr_size`, `ic_context_depth`, `ic_context_width`, `ic_valid_pointers`, `ic_alloc_returns_null`, `ic_padding_mode`, `ic_special_float`, `ic_initialized_locals`), and concretization relations (`conc_byte`, `gamma_cell`, `gamma_block`, `gamma_state`, `wf_clob_cover`, `wf_init_state`).
2. [`../init-scoping-verified/rocq/GlobalInit.v`](../init-scoping-verified/rocq/GlobalInit.v): executable LE/BE byte encoding (`encode_int_bytes`), bitfield writes (including `:0` zero-width bitfields), compound/designated/string/union initializers, padding preservation, and sound `volatile` overlay covering all union members (fixing `#62`).
3. [`../init-scoping-verified/rocq/LibEntryInit.v`](../init-scoping-verified/rocq/LibEntryInit.v): executable `-lib-entry` global and formal initialization with bounded pointer-graph generation (`context_depth`, `context_width`, `context_valid_pointers`), sound special-float modes (`SFAll`/`SFNoNan`/`SFFinite`, fixing `#65`), sound non-pinning of unions with mixed `const`/mutable members (fixing `#63`), and safe `fc_mutable` string initialization (fixing `#64`).
4. [`../init-scoping-verified/rocq/LocalsScoping.v`](../init-scoping-verified/rocq/LocalsScoping.v): `enter_block_scope`, `leave_block_scope`, `unwind_blocks` (`goto`), `enter_call_frame`, `leave_call_frame`, strong/weak/memset/copy byte writes maintaining `wf_clob_cover` (including garbled-mix `memset`, fixing `#67`), `top_addresses_of_locals`, and `finalize_recursive_call` reverting recursive copy bases in both memory and `clobbered_set` (fixing `#66`).
5. [`../init-scoping-verified/rocq/InitScopingApi.v`](../init-scoping-verified/rocq/InitScopingApi.v): clean `INIT_SCOPING_CORE` API exporting `43` operations (`init_scoping_exported_ops := 43`).
6. [`../init-scoping-verified/rocq/InitScopingCompCertBridge.v`](../init-scoping-verified/rocq/InitScopingCompCertBridge.v): direct upstream `coq-compcert.3.18` bridge proving soundness of LE/BE `Mem.storebytes` and `Mem.store` (using `Mem.store_mem_contents` to avoid `Axioms.proof_irr`), `Genv.store_init_data_list` and `Genv.init_mem`, `-lib-entry` abstract states, `Clight.alloc_variables` / `Mem.alloc`, `Mem.free_list` / `ClightBigstep.eval_funcall`, and the `clobbered_set` sound-cover and live-pointer preservation invariants.
7. [`../init-scoping-verified/rocq/NegativeWitnesses.v`](../init-scoping-verified/rocq/NegativeWitnesses.v): `6` pairs of `refute_buggy_*` / `fixed_*` theorems matched 1-for-1 against the `6` live defects (`#62`-`#67`) plus `5` `trap_*` design-trap theorems.
8. [`../init-scoping-verified/rocq/Extract.v`](../init-scoping-verified/rocq/Extract.v) and [`../init-scoping-verified/rocq/verify.sh`](../init-scoping-verified/rocq/verify.sh): `Print Assumptions` audit on every `Theorem` (`109`/`109`), OCaml extraction, and 6-gate offline verification.

---

## 2. Differential Validation and Defect Findings

[`../init-scoping-verified/diff/run_diff.sh`](../init-scoping-verified/diff/run_diff.sh) runs offline inside `framac-analysis:latest` across five parts:

- **Part A:** `38` C99 oracle programs compiled 4 ways (`gcc`/`clang` at `-O2`/`-O0`, `-std=c99 -Wall -Wextra -Werror`) + ASan/UBSan, cross-checked against live Frama-C `-eva` (`197` concrete checks, `0` misses; `5`/`5` escaping-local dangling checks).
- **Part B:** `18` live Frama-C `-lib-entry` tests covering `-eva-context-depth`, `-eva-context-width`, `-eva-context-valid-pointers`, `const`/`volatile`, `void*`/function pointers, and global padding flags.
- **Part C:** `8` LE (`x86_64`) + BE (`-machdep ppc_32`) layout checks (`78` checks, `0` misses) and `60` deterministic seeded snippets (`seed=42`, `996` checks, `0` misses).
- **Part D:** Live reproduction of all `6` confirmed Frama-C `34.0~beta` defects (`bug_union_volatile_init` `#62`, `bug_lib_entry_union_const_overwrite` `#63`, `bug_lib_entry_fc_mutable_strinit_crash` `#64`, `bug_cvalue_init_float_ignores_special_float` `#65`, `bug_recursion_clob_base_rename` `#66`, `bug_memset_drops_clobbered_locals` `#67`).
- **Part E:** Direct execution of the extracted OCaml module (`init_scoping_core_rocq.{ml,mli}`) via [`../init-scoping-verified/diff/part_e_rocq.ml`](../init-scoping-verified/diff/part_e_rocq.ml) exercising `43`/`43` exported ops (`193` checks, `92` against the C99 oracle, `6`/`6` live defect witnesses sound, `0` failures).

---

## 3. Exit Gates Achieved

- `6`/`6` gates passing in [`../init-scoping-verified/rocq/verify.sh`](../init-scoping-verified/rocq/verify.sh) (`109` Theorems, `128` Lemmas, `237` proved statements, `6,564` LoC, `0` warnings, `0` `Admitted`, `0` custom axioms, `103` `Closed under the global context`, `5` `Stdlib.Reals`-only, `1` `Stdlib.Reals` + CompCert `Events` parameters).
- `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, extraction byte-identical to committed `.ml`/`.mli`.
- `pytest`, `ruff check`, `ruff format --check`, and `mypy` all green on [`../init-scoping-verified/tests/test_init_scoping_verified.py`](../init-scoping-verified/tests/test_init_scoping_verified.py).
- Zero overlap with sibling `*-verified/` directories, root `README.md`, or root `pyproject.toml`.
