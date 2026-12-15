# Per-Core TCB Audit: `Eacsl_core` (`#182`--`#191`)

This note audits the live Frama-C wiring of [`../../../eacsl-verified/README.md`](../../../eacsl-verified/README.md) (`256` proved statements: `168` Theorems + `88` Lemmas, `0` `Admitted`, `0` custom axioms) inside [`../patches/eacsl_ocaml.patch`](../patches/eacsl_ocaml.patch) and [`../patches/eacsl_runtime.patch`](../patches/eacsl_runtime.patch).

## 1. OCaml Call-Site Routing (`patches/eacsl_ocaml.patch`)

Every OCaml E-ACSL defect in Stage 33 was routed through `Frama_c_verified_v5_cores.Eacsl_core_rocq` when this layer was built (`27` distinct Rocq symbols across `plugins/e-acsl/src/`). Since then the dummy-glue call sites that `ledger/wiring_audit.json` flags have been removed from the patch: each row lists the symbols the patch still uses, and a row whose symbols were all removed reads "none: fix informed by a verified model".

| Issue | Defect | Upstream file(s) | Routed `Eacsl_core_rocq` symbol(s) |
| :--- | :--- | :--- | :--- |
| `#182` | `bug_float_literal_trunc` | `plugins/e-acsl/src/code_generator/literal_observer.ml`, `translate_terms.ml` | `api_emit_literal`, `api_c_feq` |
| `#184` | `bug_tif_register_unguarded` | `plugins/e-acsl/src/code_generator/translate_terms.ml` | none: fix informed by a verified model |
| `#185` | `bug_range_size_stale_n2` | `plugins/e-acsl/src/code_generator/memory_translate.ml` | `CInt` |
| `#186` | `bug_quantif_guard_stale_bound` | `plugins/e-acsl/src/code_generator/loops.ml`, `translate_utils.ml`, `gmp.ml` | `type_of_itv` |
| `#187` | `bug_real_cast_arith_crash` | `plugins/e-acsl/src/code_generator/translate_terms.ml` | none: fix informed by a verified model |
| `#188` | `bug_ull_bitfield_gmp_crash` | `plugins/e-acsl/src/code_generator/gmp.ml` | `gmp_init_verified`, `LvBitfield`, `LvVar`, `LvField`, `ImportFromTemp`, `ImportFromAddress` |
| `#189` | `bug_rem_int_min_overflow` | `plugins/e-acsl/src/analyses/interval.ml`, `typing.ml` | `rem_type`, `type_of_itv` |
| `#191` | `bug_exists_conjunct_dropped` | `plugins/e-acsl/src/analyses/bound_variables.ml` | none: fix informed by a verified model |

## 2. C Runtime 1-to-1 Theorem Correspondence (`patches/eacsl_runtime.patch`)

Because the E-ACSL C memory-tracking runtime (`plugins/e-acsl/share/e-acsl/*`) is compiled directly into target C binaries by `gcc`/`clang`, its two Stage 33 fixes are audited in direct 1-to-1 correspondence with proved Rocq theorems in [`../../../eacsl-verified/rocq/`](../../../eacsl-verified/rocq/NegativeWitnesses.v):

| Issue | Runtime file(s) | Fix summary | Rocq theorem correspondence |
| :--- | :--- | :--- | :--- |
| `#183` | `share/e-acsl/observation_model/segment_model/e_acsl_segment_observation_model.c`, `bittree_model/e_acsl_bittree_observation_model.c` | Short-circuit `size == 0` to `return 1` in `eacsl_initialized` across both `segment` and `bittree` models, matching `eacsl_valid` and ACSL vacuous truth | `refute_buggy_initialized_empty_range`, `fixed_initialized_empty_range_satisfies_spec` |
| `#190` | `share/e-acsl/internals/e_acsl_bits.h`, `observation_model/segment_model/e_acsl_segment_tracking.c`, `e_acsl_segment_observation_model.c` | Replace unaligned `uint64_t *` / `uint32_t *` / `unsigned int *` shadow dereferences with byte-wise / `memcpy` load/store helpers, eliminating UBSan misaligned-address UB across both `segment` and `bittree` models | `refute_buggy_runtime_shadow_misaligned`, `fixed_runtime_shadow_misaligned_satisfies_spec` |

## 3. TCB Boundaries

- Thin OCaml adapters convert Frama-C CIL terms, intervals, and types to `Eacsl_core_rocq` algebraic inputs and translate verdicts back into CIL AST nodes.
- The C runtime headers and sources under `plugins/e-acsl/share/e-acsl/` are audited manually against their Rocq specs and validated live under `gcc`, `gcc -fsanitize=undefined`, and `clang` on both `segment` and `bittree` models.
