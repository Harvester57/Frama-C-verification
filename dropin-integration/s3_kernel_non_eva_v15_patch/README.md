# Drop-In Layer 20 (`s3_kernel_non_eva_v15_patch`): S3 Kernel and Non-Eva Refactoring

Layer 20 is an additive drop-in patch layer composed read-only on top of the 19-layer stack ([`../s2_eva_domains_v14_patch/README.md`](../s2_eva_domains_v14_patch/README.md)). It refactors higher-order call wrappers, unfactored result decoders, local exception scopes, and multi-branch native fallbacks across 13 kernel and non-Eva verified stages (`parser-verified`, `kernel-stdlib-aux-verified`, `cil-verified`, `cil-transform-verified`, `acsl-typing-verified`, `from-pdg-slicing-verified`, `specialized-plugins-verified`, `eacsl-verified`, `eacsl-ext-verified`, `wp-backend-verified`, `wp-gap-verified`, `wp-region-why3-verified`, `wp-vc-verified`) with zero Rocq changes, zero vendored extracted files, zero `dune` edits, and zero adapter overlays.

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) after offline fork synchronization, `wiring_audit.py fork`, and `coverage_run.py` / `live_coverage.py`.

## Architecture

Layer 20 consists of 5 pairwise-disjoint unified diff patches under [`./patches/`](./patches/) partitioning 54 fork files across 13 stages and 13 read-only extracted cores:

1. [`./patches/parser_v15.patch`](./patches/parser_v15.patch) -- 6 files (`src/kernel/internals/parsing/{clexer.mll,cparser.mly,logic_lexer.mll,logic_parser.mly,logic_preprocess.mll,parse_env.ml}`; `Parser_core_rocq`)
2. [`./patches/kernel_aux_v15.patch`](./patches/kernel_aux_v15.patch) -- 10 files (`src/kernel/services/analysis/{bit_utils.ml,exn_flow.ml,logic_deps.ml,undefined_sequence.ml}`, `src/kernel/services/ast_printing/cil_printer.ml`, `src/kernel/services/ast_transformations/variadic/{format_parser.ml,format_typer.ml,generic.ml,standard.ml,translate.ml}`; `Kernel_stdlib_aux_core_rocq`)
3. [`./patches/cil_acsl_v15.patch`](./patches/cil_acsl_v15.patch) -- 7 files (`src/kernel/internals/typing/{cabs2cil.ml,unfold_loops.ml}`, `src/kernel/services/ast_queries/{cil.ml,logic_typing.ml,logic_utils.ml}`, `src/kernel/services/ast_transformations/contract_special_float.ml`, `src/lib/floating_point/typed_float.ml`; `Cil_core_rocq`, `Cil_transform_core_rocq`, `Acsl_typing_core_rocq`)
4. [`./patches/slicing_specialized_v15.patch`](./patches/slicing_specialized_v15.patch) -- 19 files (`plugins/aorai/src/{aorai_utils.ml,data_for_aorai.ml}`, `plugins/constant_propagation/src/api.ml`, `plugins/from/src/from_compute.ml`, `plugins/impact/src/{compute_impact.ml,pdg_aux.ml}`, `plugins/instantiate/src/stdlib/basic_alloc.ml`, `plugins/instantiate/src/string/{memcmp.ml,memset.ml}`, `plugins/instantiate/src/transform.ml`, `plugins/loop_analysis/src/region_analysis.ml`, `plugins/nonterm/src/nonterm_run.ml`, `plugins/pdg/src/{build.ml,ctrlDpds.ml,sets.ml}`, `plugins/scope/src/{datascope.ml,zones.ml}`, `plugins/slicing/src/{fct_slice.ml,slicingCmds.ml}`; `From_pdg_slicing_core_rocq`, `Specialized_plugins_core_rocq`)
5. [`./patches/eacsl_wp_v15.patch`](./patches/eacsl_wp_v15.patch) -- 12 files (`plugins/alias/src/abstract_state.ml`, `plugins/e-acsl/src/analyses/memory_tracking.ml`, `plugins/e-acsl/src/code_generator/translate_terms.ml`, `plugins/e-acsl/src/interlang/interlang_trans.ml`, `plugins/region/src/annot.ml`, `plugins/wp/src/{Cvalues.ml,LogicCompiler.ml,MemZeroAlias.ml,MemoryContext.ml,ProofSession.ml,TacCongruence.ml,TacSplit.ml}`; `Eacsl_core_rocq`, `Eacsl_ext_core_rocq`, `Wp_backend_core_rocq`, `Wp_gap_core_rocq`, `Wp_region_why3_core_rocq`, `Wp_vc_core_rocq`)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene guarantees, refactored operations, and explicit remaining adapter boundaries.

## Validation Summary

- **Offline Fork Sync, Manifest Audit, Assessment, Ptests, Saveload, Wiring Audit, Live Coverage, and Ratchet** (recorded in [`./s3_kernel_non_eva_v15_report.json`](./s3_kernel_non_eva_v15_report.json)):
  - Offline fork sync (`wire/s3-kernel-non-eva-v15` at `ba0ddbf23b`) and `audit_manifest.py`: `PASS` (`49` cores, `142` SHA-256 checksums, `364/364` patched upstream files, `0` hygiene/CRLF issues, `render_readme.py --check` current).
  - Non-Eva and WP/CIL/ACSL/E-ACSL/slicing/specialized harnesses: Non-Eva v3 `36/36`, v4 `144/144`, v5 `165/165`, v8a `45/45` + `45/45`, v8b `17/17` + `17/17` (`oracle_parity=True`), v9a `9/9` + `9/9`, v10b `6/6` + `2/2` + `3/3` (`0` crashes).
  - Upstream `ptests` (`72` suites, `3,317` cases): `PASS` (`3,045` identical, `129` soundness fixes, `113` precision diffs, `30` known unattributed, `0` unexpected; `152.42s`).
  - `tests/saveload` marshaling gate: `23/23` identical (`0` unexpected).
  - `wiring_audit.py fixtures` + `wiring_audit.py fork` + `coverage_run.py` + `live_coverage.py --import` + `build_ledger.py` + `ratchet.py --check --base-ref main`: `PASS` (`0` flagged sites, `0` blocking flags, `0` regressions, `0` Class D, `0` stale stages; S3 subtotal `136 A1 / 0 A2 / 0 B / 501 C`; repository Class A `624 -> 719` = `495 A1 + 224 A2`, `83 B`, `1,408 C`, `0 D`).

## Usage

Apply all 5 sub-patches on top of a Layer 1..19 Frama-C tree:

```bash
bash ./apply_s3_kernel_non_eva_v15_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Apply a single sub-patch (for example `parser_v15`):

```bash
bash ./apply_s3_kernel_non_eva_v15_patch.sh --only parser_v15 /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition and hygiene audit on host:

```bash
python ./s3_kernel_non_eva_v15_report.py check-composition --repo ../..
```

Run the full offline validation script inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_s3_kernel_non_eva_v15_dropin.sh /tmp/repo /home/opam/frama-c /tmp/s3_kernel_non_eva_v15_out
```
