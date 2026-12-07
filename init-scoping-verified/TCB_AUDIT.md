# Trusted Computing Base (TCB) Audit (`InitScoping_core`)

Axiom, upstream CompCert `3.18` bridge, shim, extraction, and differential oracle audit for the formally verified `InitScoping_core` described in [`./README.md`](./README.md).

Proof counts, LoC, extraction SHA-256 digests, and `Print Assumptions` totals are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential oracle and live Frama-C `34.0~beta` results are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both reports are generated strictly offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and 6-Gate Verification Driver

- **Container image:** `init-scoping-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, and OCaml `5.5.2`. Every layer before `LABEL` is byte-identical to [`../rich-engine-verified/docker/Dockerfile.rocq`](../rich-engine-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_init_scoping_verified.py`](./tests/test_init_scoping_verified.py)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) stages unmodified copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` next to `InitScopingVerified` in a temporary workspace so no `.lia.cache` / `.nia.cache` / `.nra.cache` file or build artifact pollutes the repository.
- **Six mandatory gates:**
  1. `source_hygiene`: zero `Admitted`, `Axiom(s)`, `Parameter(s)`, `Conjecture`, `Variable(s)`, `Hypothesis`/`Hypotheses`, `Context`, or `Abort` on comment-stripped sources; pure ASCII, LF, zero tabs, zero solver caches.
  2. `clean_build`: clean offline dune build across all six theories with `0` compiler warnings in `InitScopingVerified`.
  3. `assumption_audit`: strict three-class `Print Assumptions` check on every top-level `Theorem` (`109`/`109`) with per-file upper bounds.
  4. `extraction_hygiene`: fresh OCaml extraction must be byte-identical to [`./rocq/extracted/init_scoping_core_rocq.ml`](./rocq/extracted/init_scoping_core_rocq.ml) and [`./rocq/extracted/init_scoping_core_rocq.mli`](./rocq/extracted/init_scoping_core_rocq.mli), LF-only, with zero `Obj.magic`, zero `assert false`, zero `==`, and zero mutable state.
  5. `ocaml_compile_and_smoke`: native `ocamlopt` build of the three audited shims plus the extracted module, interface check on all `43` API operations plus `init_scoping_exported_ops`, and executable smoke tests.
  6. `negative_witnesses_and_report`: 1-for-1 cross-check of `WITNESS` lines and `refute_buggy_*` / `fixed_*` theorems in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) against `known_bugs` in [`./diff/diff_report.json`](./diff/diff_report.json), emitting [`./rocq/rocq_report.json`](./rocq/rocq_report.json).

| Rocq Source File | LoC | Theorems | Lemmas | Closed | `Stdlib.Reals` only | plus CompCert parameters |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`./rocq/InitScopingTypes.v`](./rocq/InitScopingTypes.v) | 1,170 | 14 | 40 | 14 | 0 | 0 |
| [`./rocq/GlobalInit.v`](./rocq/GlobalInit.v) | 923 | 20 | 16 | 20 | 0 | 0 |
| [`./rocq/LibEntryInit.v`](./rocq/LibEntryInit.v) | 859 | 16 | 11 | 16 | 0 | 0 |
| [`./rocq/LocalsScoping.v`](./rocq/LocalsScoping.v) | 1,194 | 10 | 13 | 10 | 0 | 0 |
| [`./rocq/InitScopingApi.v`](./rocq/InitScopingApi.v) | 213 | 4 | 0 | 4 | 0 | 0 |
| [`./rocq/InitScopingCompCertBridge.v`](./rocq/InitScopingCompCertBridge.v) | 1,471 | 28 | 48 | 22 | 5 | 1 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 341 | 17 | 0 | 17 | 0 | 0 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 406 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **6,577** | **109** | **128** | **103** | **5** | **1** |

### Axiom Partition

`InitScopingVerified` declares zero custom axioms and zero custom parameters:

1. **`103` theorems print `Closed under the global context`:** every single `Theorem` in `InitScopingTypes.v` (`14`), `GlobalInit.v` (`20`), `LibEntryInit.v` (`16`), `LocalsScoping.v` (`10`), `InitScopingApi.v` (`4`), and `NegativeWitnesses.v` (`17`), plus `22` of the `28` theorems in `InitScopingCompCertBridge.v` (covering LE/BE `Mem.storebytes` and `Mem.store`, `Genv.store_init_data_list`, `-lib-entry` scalar/formal/pointer depth-limit soundness, `Clight.alloc_variables` / `Mem.alloc`, `Mem.free_list`, `goto` multi-block unwinding, weak/strong local pointer stores, and the `clobbered_set` sound-cover and live-pointer preservation theorems). Avoiding `Mem.store_storebytes` (in favor of `Mem.store_mem_contents` via `store_cm`) eliminates `compcert.lib.Axioms.proof_irr` completely.
2. **`5` theorems depend only on the 4 standard `Stdlib.Reals` axioms** (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`): `compcert_init_mem_global_sound`, `compcert_init_mem_global_live_sound`, `compcert_init_mem_volatile_global_sound`, `compcert_init_mem_program_sound`, and `compcert_lib_entry_const_global_sound` (all stated over upstream `Genv.init_mem`, which traverses `Mem.drop_perm` / `Genv.alloc_globals` in `coq-compcert.3.18`).
3. **`1` theorem depends on those 4 axioms plus CompCert's 2 upstream `Events` parameters** (`Events.external_functions_sem`, `Events.inline_assembly_sem`): `compcert_eval_funcall_internal_alloc_free`, which is stated directly over upstream `ClightBigstep.eval_funcall`.

### Upstream CompCert 3.18 Bridge

[`./rocq/InitScopingCompCertBridge.v`](./rocq/InitScopingCompCertBridge.v) imports `compcert.common.{AST,Values,Memdata,Memory,Globalenvs}`, `compcert.cfrontend.{Ctypes,Clight,ClightBigstep}`, and `compcert.lib.{Coqlib,Maps,Integers}` directly with zero manual mirrors (enforced by `test_no_manual_compcert_mirrors` in [`./tests/test_init_scoping_verified.py`](./tests/test_init_scoping_verified.py)).

### Scope and Modeling Caveats

- **`ClightBigstep.eval_funcall` decomposition:** `compcert_eval_funcall_internal_alloc_free` is a CompCert structural decomposition lemma extracting entry `alloc_variables`/`alloc_seq` and exit `Mem.free_list` from `ClightBigstep.eval_funcall` (intermediate statement execution is out of scope for this stage).
- **`finalize_recursive_call`:** Soundness is established via a concrete 2-variable witness theorem (`finalize_recursive_call_reverts_clob_and_ptr`) rather than a general arbitrary-substitution preservation theorem.
- **Bitfield initialization:** `write_bitfield` proves well-formedness (`write_bitfield_wf`) and zero-width no-op (`write_bitfield_zero_width`), with bit-exact behavior checked differentially in Parts A, C, and E.
- **Endianness:** `Genv.init_mem` bridge theorems require little-endian (`ic_le = true`, matching CompCert `x86_64`), while big-endian layout is bridged at `encode_int_bytes` and `Mem.storebytes`.
- **Coarse `-lib-entry` cases:** `CTFunPtr` initializes to `NULL` (matching Frama-C's default); `CTUnion` fills with `cell_top_byte` / `cell_garbled BSTop`; `apply_volatile_overlay` marks an entire `CTArray` as `cell_top_byte` if any element field is volatile (sound over-approximation); `CTPtr` at depth `0` falls back to `cell_garbled BSTop` unconditionally regardless of `ic_valid_pointers`.

---

## 2. OCaml Extraction and Shim Audit

- **Extracted artifacts:** [`./rocq/extracted/init_scoping_core_rocq.ml`](./rocq/extracted/init_scoping_core_rocq.ml) (`2,718` LoC, SHA-256 `beb34788df9d54cccfa7c3c9e6135865a13ff349b27ef93b045a71bce0415e8e`) and [`./rocq/extracted/init_scoping_core_rocq.mli`](./rocq/extracted/init_scoping_core_rocq.mli) (`706` LoC, SHA-256 `64708c04da1c949be0c26170b20f41e3766072a80f345fee8988a5b6aed695ee`).
- **Extraction hygiene:** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable`, `0` occurrences of float pruning stubs, and `0` references to `Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array`, or `Bytes`.
- **Byte-identical shims:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) are byte-identical copies of [`../fval-verified/rocq/`](../fval-verified/README.md) (audited in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md)).
- **Trusted toolchain:** Rocq `9.2.0` kernel and OCaml extractor, `coq-compcert.3.18`, `coq-flocq.4.2.2`, OCaml `5.5.2`, `zarith.1.14` / GMP, GCC / glibc for `float_shim_stubs.c`, and the five read-only sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`).

---

## 3. C99 Oracle and 5-Part Differential Probe Audit

[`./diff/run_diff.sh`](./diff/run_diff.sh) executes strictly offline inside `framac-analysis:latest` (`Frama-C 34.0~beta`, `DIFF_SEED=42`, `60` seeded snippets) and writes [`./diff/diff_report.json`](./diff/diff_report.json):

- **Ground-truth oracle (Part A):** [`./diff/c99_init_scoping_oracle.c`](./diff/c99_init_scoping_oracle.c) (`38` C99 programs, `193` concrete records) is compiled four ways (`gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`) plus a `clang -fsanitize=undefined,address` build; all five binaries must agree byte-for-byte. Live Frama-C `-eva` covers all `197` concrete oracle checks (`0` misses) and `5`/`5` escaping-local dangling checks.
- **Live `-lib-entry` and Endianness / Snippets (Parts B & C):** `18`/`18` `-lib-entry` cases exercising `-eva-context-depth`, `-eva-context-width`, `-eva-context-valid-pointers`, `const`/`volatile`, `void*`/function pointers, and padding flags; `8` LE (`x86_64`) and BE (`-machdep ppc_32`) layout programs (`78` checks, `0` misses); `60` deterministic seeded snippets (`996` checks, `0` misses).
- **Live Defect Reproducers (Part D):** All `6` confirmed Frama-C `34.0~beta` defects (`#62`-`#67`) are executed live against `frama-c -eva` to confirm live reproduction (`reproduced_live: true`) and cross-checked against `InitScoping_core` (`init_scoping_core_sound: true`).
- **Extracted Core Validation (Part E):** [`./diff/part_e_rocq.ml`](./diff/part_e_rocq.ml) compiles directly against the committed extracted `init_scoping_core_rocq.{ml,mli}` + shims, exercises `43`/`43` exported `api_*` operations across `193` checks (`92` compared directly to C99 oracle values plus all `6` live defect witnesses), with `0` failures.
- **Unverified test harness components:** [`./diff/diff_probe.ml`](./diff/diff_probe.ml) and [`./diff/part_e_rocq.ml`](./diff/part_e_rocq.ml) are testing code (not part of the verified Rocq kernel or extracted library). Soundness of the theorems does not depend on the probe.
