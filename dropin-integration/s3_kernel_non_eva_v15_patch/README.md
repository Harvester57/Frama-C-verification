# Drop-In Layer 20 (`s3_kernel_non_eva_v15_patch`): S3 Kernel and Non-Eva Decoder Refactoring

Layer 20 is an additive drop-in patch layer composed read-only on top of the 19-layer stack ([`../s2_eva_domains_v14_patch/README.md`](../s2_eva_domains_v14_patch/README.md)). Following the pass-through wrapper integrity audit (`tools/ledger/wiring_audit.ml`), Layer 20 retains only genuine nullary/constructor result-decoder refactorings on fully delegated S3 kernel and non-Eva adapters (`parser-verified` and `from-pdg-slicing-verified`) with zero Rocq changes, zero vendored extracted files, zero `dune` edits, and zero adapter overlays. All wrapper-only hunks that previously isolated core calls out of partial or multi-branch callers across the S3 non-Eva stack have been reverted.

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) after offline fork synchronization, `wiring_audit.py fork`, and `coverage_run.py` / `live_coverage.py`.

## Architecture

Layer 20 consists of 2 pairwise-disjoint unified diff patches under [`./patches/`](./patches/) covering 2 fork files across 2 stages and 2 read-only extracted cores:

1. [`./patches/parser_v15.patch`](./patches/parser_v15.patch) -- `src/kernel/internals/parsing/logic_preprocess.mll` (`Parser_core_rocq.api_pp_decode_utf8`: factors `decode_pp_utf8` for the fully delegated `decode_utf8` adapter)
2. [`./patches/slicing_specialized_v15.patch`](./patches/slicing_specialized_v15.patch) -- `plugins/from/src/from_compute.ml` (`From_pdg_slicing_core_rocq.api_from_bind` and `api_from_prototype`: factors `is_assigned_from` for the fully delegated `rocq_eff_exact` and `rocq_proto_is_sure` adapters)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene guarantees, refactored operations, and the full list of remaining Class B sites left transparently in their partial callers.

## Usage

Apply both sub-patches on top of a Layer 1..19 Frama-C tree:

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
