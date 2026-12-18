# Drop-In Layer 21 (`s4_eva_ext_gap_v16_patch`): S4 Eva Extension and Gap Decoder Refactoring

Layer 21 is an additive drop-in patch layer composed read-only on top of the Layer 1..19 stack ([`../s2_eva_domains_v14_patch/README.md`](../s2_eva_domains_v14_patch/README.md)) and pairwise disjoint from Layer 20 (`s3_kernel_non_eva_v15_patch`). Following the pass-through wrapper integrity audit (`tools/ledger/wiring_audit.ml`), Layer 21 retains only genuine result-constructor decoder and boolean-simplification refactorings on fully delegated adapters across 10 S4 Eva extension and gap stages (`eva-gap-verified`, `logic-eval-verified`, `logic-eval-ext-verified`, `init-scoping-verified`, `builtins-mem-verified`, `numerors-verified`, `mthread-verified`, `traces-verified`, `eva-glue-verified`, `domain-product-verified`) with zero Rocq changes, zero vendored extracted files, zero adapter overlays, zero `eva_plugins/` edits, and zero `dune` edits. All wrapper-only hunks that previously isolated core calls out of partial or multi-branch callers (including `builtins_split.ml:api_aux_split` and partial `eva-gap`, `logic-eval`, `init-scoping`, `mthread`, `numerors`, and `memexec` callers) have been reverted.

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) after offline fork synchronization, `wiring_audit.py fork`, and `coverage_run.py` / `live_coverage.py`.

## Architecture

Layer 21 consists of four pairwise-disjoint unified diff patches under [`./patches/`](./patches/) covering 10 fork files:

1. [`./patches/eva_gap_engine_v16.patch`](./patches/eva_gap_engine_v16.patch) -- `plugins/eva/src/utils/widen_hints_ext.ml` and `src/lib/arithmetic/rational.ml` (`Eva_gap_core_rocq`: direct decoders for `api_glue_fix_71` and `api_rational_of_string`)
2. [`./patches/eva_gap_domains_v16.patch`](./patches/eva_gap_domains_v16.patch) -- `plugins/eva/src/domains/domain_mode.ml` (`Eva_gap_core_rocq`: direct decoder for `api_domain_mode_pretty`)
3. [`./patches/eva_ext_logic_init_v16.patch`](./patches/eva_ext_logic_init_v16.patch) -- `plugins/eva/src/utils/eva_ext_builtins_init.ml` and `plugins/eva/src/utils/eva_ext_logic_eval.ml` (`Builtins_mem_core_rocq`, `Init_scoping_core_rocq`, `Logic_eval_core_rocq`, `Logic_eval_ext_core_rocq`)
4. [`./patches/eva_ext_v7_v16.patch`](./patches/eva_ext_v7_v16.patch) -- `plugins/eva/src/utils/{eva_ext_mthread.ml,eva_ext_numerors.ml,eva_ext_traces.ml,eva_v7_domain_product.ml,eva_v7_glue_engine.ml}` (`Mthread_core_rocq`, `Numerors_core_rocq`, `Traces_core_rocq`, `Domain_product_core_rocq`, `Eva_glue_core_rocq`)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene guarantees, refactored operations, and the full list of remaining Class B sites left transparently in their partial callers, and [`./s4_eva_ext_gap_v16_report.py`](./s4_eva_ext_gap_v16_report.py) for the composition and reporting helper.

## Usage

Apply all four upstream sub-patches on top of a Layer 1..19 Frama-C tree:

```bash
bash ./apply_s4_eva_ext_gap_v16_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Apply a single upstream sub-patch (for example `eva_ext_v7_v16`):

```bash
bash ./apply_s4_eva_ext_gap_v16_patch.sh --only eva_ext_v7_v16 /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition and hygiene audit on host:

```bash
python ./s4_eva_ext_gap_v16_report.py check-composition --repo ../..
```

Run the full offline validation script inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_s4_eva_ext_gap_v16_dropin.sh /tmp/repo /home/opam/frama-c /tmp/s4_eva_ext_gap_v16_out
```
