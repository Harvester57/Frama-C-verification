# Trusted Computing Base (TCB) Audit: `BuiltinsMem_core`

This document audits every assumption, tool, extraction boundary, and modeling boundary of [builtins-mem-verified](./README.md).

## 1. Proof Kernel and Axiom Audit

- **Kernel:** Rocq `9.2.0` (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`), `coq-flocq.4.2.2`, `coq-compcert.3.18`.
- **Forbidden declarations gate (Gate 1 of [verify.sh](./rocq/verify.sh)):** Strips nested Rocq comments across every `.v` file on disk (`BuiltinsMemTypes.v`, `BuiltinsMemory.v`, `BuiltinsString.v`, `BuiltinsMalloc.v`, `BuiltinsCompCertBridge.v`, `BuiltinsMemApi.v`, `NegativeWitnesses.v`, `Extract.v`) and enforces zero occurrences of `Admitted`, `Axiom`, `Axioms`, `Parameter`, `Parameters`, `Conjecture`, `Variable`, `Variables`, `Hypothesis`, `Hypotheses`, `Context`, and `Abort`, plus pure ASCII, LF line endings, and zero tabs.
- **Exhaustive `Print Assumptions` audit (Gate 3 of [verify.sh](./rocq/verify.sh)):** Verifies that [Extract.v](./rocq/Extract.v) contains a `Print Assumptions` directive for every top-level `Theorem` in the theory (`148/148`). All `148/148` theorems print `Closed under the global context` (`0` `Stdlib.Reals` axioms, `0` unexpected axioms).
- **CompCert `Mem.load`/`Mem.store` corollary note:** One non-`Theorem` corollary in [BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v) (`compcert_dangling_pointer_load_store_none`) goes through CompCert's `Mem.load`/`Mem.store` (`Memdata.decode_val` float branches) and depends only on the 4 standard `Stdlib.Reals` axioms; the core dangling-pointer theorem `compcert_dangling_pointer_sound` and all 43 `Theorem`s in [BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v) are completely closed (`0` axioms).

## 2. Sibling Theory Composition

`BuiltinsMemVerified` composes read-only on five verified sibling theories declared in [rocq/dune](./rocq/dune):

1. `IvalVerified` ([ival-verified/rocq](../ival-verified/rocq))
2. `FvalVerified` ([fval-verified/rocq](../fval-verified/rocq))
3. `OffsetmapVerified` ([offsetmap-verified/rocq](../offsetmap-verified/rocq))
4. `CvalueVerified` ([cvalue-verified/rocq](../cvalue-verified/rocq))
5. `ModelVerified` ([model-verified/rocq](../model-verified/rocq))

No sibling theory file is modified, and Gate 2 of [verify.sh](./rocq/verify.sh) compiles all six theories together from scratch inside an isolated temporary directory while checking for zero `.lia.cache`/`.nia.cache`/`.nra.cache` files across all source trees.

## 3. Upstream CompCert 3.18 Bridge Boundary

[BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v) imports upstream `coq-compcert.3.18` modules directly (`compcert.lib.{Coqlib,Maps,Integers,Zbits}`, `compcert.common.{AST,Values,Memdata,Memory}`) and reuses `OffsetmapVerified.OffsetmapCompCertBridge` and `ModelVerified.ModelCompCertBridge` with zero manual CompCert mirrors.

- **Covered CompCert operations:** `Mem.alloc`, `Mem.free`, `Mem.loadbytes`, `Mem.perm`, `Mem.storebytes`, `Mem.valid_access`.
- **Endianness coverage:** Both `little_endian` (`le = true`) and `big_endian` (`le = false`) are proved uniformly for `memcpy`, `memmove`, `memset`, byte scans, and heap operations.
- **Concrete-to-abstract coupling:** Positive bases `b > 0` correspond bijectively to CompCert blocks `Z.to_pos b`, while base `0` (`NULL`) has no CompCert block (every block-touching statement guards with `0 < b`).

## 4. OCaml Extraction and Zarith Shim Boundary

- **Extractor:** Rocq 9.2 OCaml extraction configured in [Extract.v](./rocq/Extract.v), outputting [builtins_mem_core_rocq.ml](./rocq/extracted/builtins_mem_core_rocq.ml) and [builtins_mem_core_rocq.mli](./rocq/extracted/builtins_mem_core_rocq.mli).
- **Extracted code hygiene (Gate 4):** Verified `0` `Obj.magic`, `0` `assert false`, `0` physical equality `==`, and `0` mutable references (`ref`, `:=`, `mutable`).
- **Zarith shim:** [zarith_shim.ml](./rocq/zarith_shim.ml) is verified byte-identical (`cmp -s`) to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml) and implements total `Z` semantics matching `Stdlib.ZArith.BinInt.Z` (including division/modulo by `0` and negative divisors).
- **Compiler & runtime:** OCaml `5.5.2` (`ocamlopt`), `zarith 1.14`, GMP (`libgmp-dev`). Gate 5 compiles and executes the `BUILTINS_MEM_CORE` signature check (`48` operations + `api_exported_ops`) and all 8 witness smoke checks natively.

## 5. Modeling Scope and Known Boundaries

- **Type-aware `memset_typ_offsm` fast path:** Upstream `builtins_memory.ml:361-527` builds a type-structured offsetmap when `sizeof(T)` matches a singleton target and falls back to `frama_c_memset_imprecise` otherwise. The verified model in [BuiltinsMemory.v](./rocq/BuiltinsMemory.v) verifies the general byte-level `compute_memset` path (which is sound for all C types and both endiannesses) and fixes the missing `is_reachable` guard (`BMEM-01`) and weak-base `sure_zone` guard.
- **Callstack abstraction in `BuiltinsMalloc.v`:** Upstream `Callstack.t` is modeled as an integer `stack_id : Z` indexing per-callsite allocation slots up to `he_mlevel`, preserving the exact `Fresh` / `FreshWeak` / `ByStack` / `Imprecise` semantics and weakness transitions.
- **Pointer-containing offsetmap values in `make_escaping_model`:** Because `OffsetmapVerified.VOrUninit.v_scalar` represents scalar integer/bit values without an embedded per-slice base-set map, `make_escaping_model` conservatively sets `v_esc = true` on non-bottom values, which is sound over-approximation for dangling pointers and matches `mem_escape` in [BuiltinsMalloc.v](./rocq/BuiltinsMalloc.v) and [BuiltinsCompCertBridge.v](./rocq/BuiltinsCompCertBridge.v).
- **Leak detection (`Frama_C_check_leak`):** Matches upstream conservative over-approximation (`check_if_base_is_leaked_sound` proves that any base reported leaked is not reachable via non-empty offsetmap values in other bases; cyclic self-only references remain conservatively unflagged, matching upstream's documented limitation at `builtins_malloc.ml:911`).

## 6. Differential Oracle Cross-Check

All modeling boundaries are independently cross-checked by [run_diff.sh](./diff/run_diff.sh) against:

1. A 6-way C99 oracle ([c99_builtins_mem_oracle.c](./diff/c99_builtins_mem_oracle.c)): `gcc -O0`, `gcc -O2`, `clang -O0`, `clang -O2`, `gcc -fsanitize=address,undefined`, and `clang -fsanitize=address,undefined` agreeing bit-for-bit on `13,968` trace lines.
2. Live Frama-C `34.0~beta` OCaml plugin probes ([diff_probe.ml](./diff/diff_probe.ml)), CLI random C program differential tests, and 8 standalone live reproducers ([diff/live/](./diff/live/)).
3. Part E execution of the extracted Rocq module [builtins_mem_core_rocq.ml](./rocq/extracted/builtins_mem_core_rocq.ml) via [part_e_rocq.ml](./diff/part_e_rocq.ml) recorded in [diff_report.json](./diff/diff_report.json).
