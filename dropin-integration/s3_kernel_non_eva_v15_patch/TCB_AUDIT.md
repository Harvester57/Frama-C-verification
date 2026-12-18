# TCB Audit: Layer 20 (`s3_kernel_non_eva_v15_patch`)

Additive Drop-In Layer 20 factors out pure result-constructor decoders on fully delegated S3 kernel and non-Eva adapters (`parser-verified`, `from-pdg-slicing-verified`), composed read-only on top of the 19-layer stack ([`../s2_eva_domains_v14_patch/README.md`](../s2_eva_domains_v14_patch/README.md)).

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) from fresh offline `wiring_audit.py fork` and `coverage_run.py` / `live_coverage.py` measurements after fork synchronization.

## 1. Provenance and Composition Guarantees

- **Zero vendored extracted code, zero `dune` edits, and zero adapter overlays**: Layer 20 adds no `src/verified_*_cores/` directory, no vendored `.ml`/`.mli` files, no Rocq source changes, and no Eva domain adapter edits. Both extracted cores remain linked read-only by earlier layers:
  - [`../../parser-verified/rocq/extracted/parser_core_rocq.ml`](../../parser-verified/rocq/extracted/parser_core_rocq.ml)
  - [`../../from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.ml`](../../from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq.ml)
- **Hardened static wiring audit**: [`../../tools/ledger/wiring_audit.ml`](../../tools/ledger/wiring_audit.ml) resolves locally-referenced pass-through forwarding wrappers into `core_values` so partial callers are audited directly. No wrapper-only hunk remains in Layer 20.
- **Pairwise-disjoint 2-patch partition**: The 2 unified diffs under [`./patches/`](./patches/) strictly partition 2 fork files, verified by [`./s3_kernel_non_eva_v15_report.py`](./s3_kernel_non_eva_v15_report.py) (`check-composition`) and [`../tests/test_s3_kernel_non_eva_v15_patch.py`](../tests/test_s3_kernel_non_eva_v15_patch.py).
- **Zero banned constructs**: `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs across both extracted cores; `0` ignored core calls, `0` `Obj.magic`, and `0` `dummy` identifiers on added patch lines.

## 2. Sub-Patch Partition and Refactored Operations

| Sub-Patch | Target Fork Files (2) | Core(s) | Refactored Operations (3) |
|---|---|---|---|
| [`parser_v15.patch`](./patches/parser_v15.patch) | `src/kernel/internals/parsing/logic_preprocess.mll` | `Parser_core_rocq` | `api_pp_decode_utf8` (`decode_pp_utf8` / `decode_utf8`) |
| [`slicing_specialized_v15.patch`](./patches/slicing_specialized_v15.patch) | `plugins/from/src/from_compute.ml` | `From_pdg_slicing_core_rocq` | `api_from_bind` (`is_assigned_from` / `rocq_eff_exact`), `api_from_prototype` (`is_assigned_from` / `rocq_proto_is_sure`) |

## 3. Remaining Class B Sites (Transparently Preserved)

The remaining S3 kernel and non-Eva call sites reside inside partial, multi-branch, unit-returning, or constant-argument callers whose untouched native branches cannot be honestly promoted without deeper upstream refactoring or Rocq model extensions. All wrapper-only hunks for these sites were removed:

- **`parser-verified`** (24 ops): `clexer.mll`, `cparser.mly`, `logic_lexer.mll`, `logic_parser.mly`, `logic_preprocess.mll` (`next_preprocessed`, `output_result`, `annot_comment`, `oneline_annot_comment`), and `parse_env.ml` (`scan_source_for_references`).
- **`kernel-stdlib-aux-verified`** (20 ops): `bit_utils.ml`, `exn_flow.ml`, `logic_deps.ml`, `undefined_sequence.ml`, `cil_printer.ml`, and `variadic/{format_parser,format_typer,generic,standard,translate}.ml`.
- **`cil-verified` / `cil-transform-verified` / `acsl-typing-verified`** (12 ops): `cabs2cil.ml`, `unfold_loops.ml`, `cil.ml`, `logic_typing.ml`, `logic_utils.ml`, `contract_special_float.ml`, and `typed_float.ml`.
- **`from-pdg-slicing-verified` / `specialized-plugins-verified`** (23 ops): `from_compute.ml` (`api_callwise_return`, `api_from_recursive`), `impact/{compute_impact,pdg_aux}.ml`, `pdg/{build,ctrlDpds,sets}.ml`, `scope/{datascope,zones}.ml`, `slicing/{fct_slice,slicingCmds}.ml`, `aorai/{aorai_utils,data_for_aorai}.ml`, `constant_propagation/src/api.ml`, `instantiate/{stdlib/basic_alloc,string/memcmp,string/memset,transform}.ml`, `loop_analysis/src/region_analysis.ml`, and `nonterm/src/nonterm_run.ml`.
- **`eacsl-verified` / `eacsl-ext-verified`** (4 ops): `translate_terms.ml`, `interlang_trans.ml`, and `memory_tracking.ml` (including `api_relevance_back_iter`, whose call passes constant arguments).
- **`wp-backend-verified` / `wp-gap-verified` / `wp-region-why3-verified` / `wp-vc-verified`** (9 Tier-3 ops): `ProofSession.ml`, `TacSplit.ml`, `Cvalues.ml`, `MemoryContext.ml`, `abstract_state.ml`, `annot.ml`, `MemZeroAlias.ml`, `LogicCompiler.ml`, and `TacCongruence.ml`.

## 4. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

1. **OCaml lexer/parser and plugin adapter boundary**: Marshaling between Frama-C OCaml data structures (`Lexing.lexbuf`, `Memory_zone`, `From` summary maps) and extracted core representations remains in the OCaml adapter layer.
2. **Ledger measurement prerequisite**: Layer 20 makes no unmeasured liveness claim here; post-sync `wiring_audit.py fork`, `coverage_run.py`, `live_coverage.py`, `ratchet.py --check`, `build_ledger.py`, and `render_docs.py` establish the authoritative counts in [`../../docs/TCB_AND_BRIDGES.md`](../../docs/TCB_AND_BRIDGES.md).
